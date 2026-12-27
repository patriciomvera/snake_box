import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 12483264570) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758931139) (lf 123710025113761)) (node (node (lf 9961593105864873607174) (lf 3440993) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 100344827939109294114947140) (lf 7449894987)) (node (node (lf 84628054252200188107210760) (lf 11275378728) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465954029718) (lf 52232775721043) (lf 132507192107217)) (node (node (lf 14966579351) (lf 12885426193) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 12839492372788972978204) (lf 3293443))) (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 14362280022) (lf 101716705222793) (lf 101716705222793)) (lf 15503909063) (lf 6913024035)) (node (node (lf 1187977) (lf 3457387) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 5302214727) (lf 8389500973)) (node (node (lf 10404224882845128286226) (lf 15436128358) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288604825) (lf 999917878962077846) (lf 811059)) (node (node (lf 123705863938201) (lf 1015825) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866527) (lf 69825498701911) (lf 3293453))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 15435874404) (lf 102816082649251) (lf 102816082649251)) (lf 15637979273) (lf 13208337187768711561254)) (node (node (lf 84672462880915) (lf 3424633) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849705) (lf 16040845519) (lf 69826572574823)) (node (node (lf 2214830101) (lf 425991) (lf 2214830101) (lf 2214830101)) (lf 103366643761306) (lf 1777817) (lf 2089087)) (node (node (lf 93469629776035) (lf 139648178307096) (lf 93469629776035) (lf 93469629776035)) (lf 106115691323553) (lf 123710025162959) (lf 3293463))) (node (node (node (lf 9887797121271134814212) (lf 3359063) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 120410416455883) (lf 66528037642343)) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579237) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 2214846487) (lf 16107044871) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 121510733373595) (lf 140203706269886)) (node (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 9371954918370892693662) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 31339370061861) (lf 123158187999296) (lf 31339370061861) (lf 31339370061861)) (lf 1630279) (lf 9445746397716005191888)) (node (node (lf 1302663) (lf 3391845) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 15906480331) (lf 1630363545496207402)) (node (node (lf 101715094446217) (lf 12483338298) (lf 101715094446217) (lf 101715094446217)) (lf 35737953542169) (lf 48934106488855) (lf 141303419363505)) (node (node (lf 53330676293663) (lf 14630469649) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405487) (lf 123709890977949) (lf 3449251))) (node (node (node (lf 73733) (lf 3440961) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 14630551642) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023109831) (lf 59930162520101)) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 7449731143) (lf 68727060930637)) (node (node (lf 120407060603027) (lf 1089656) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 53332287348761) (lf 206716307046488)) (node (node (lf 8265006124671624773776) (lf 92369177608216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 52232909938767) (lf 3244303))) (node (node (node (lf 1630343) (lf 3244363) (lf 1630343) (lf 1630343)) (node (lf 102266259726498) (lf 17046683748) (lf 102266259726498) (lf 102266259726498)) (lf 1044949476048404616) (lf 131407277777063)) (node (node (lf 10182728842672787832836) (lf 3539321) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607917) (lf 62128917192783) (lf 69826572574767)) (node (node (lf 6241361941) (lf 12885426183) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 52233044189211) (lf 210015244501054)) (node (node (lf 29140078338083) (lf 117659019165736) (lf 29140078338083) (lf 29140078338083)) (lf 141300197728433) (lf 140202833862815) (lf 3162395))) (node (node (node (lf 1286277) (lf 3490135) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 119860593524939) (lf 62129454227497)) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608782372) (lf 6107586627) (lf 1144046262788145326)) (node (node (lf 6375596059) (lf 1015815) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 122060556427418) (lf 141303419248833)) (node (node (lf 10846892702916925472774) (lf 16107044916) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5570650179) (lf 53332690051153) (lf 3227943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582280) (lf 12885884992) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12027664488512300269574) (lf 9445746397715736690848)) (node (node (lf 1695903) (lf 3359079) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 15906480325) (lf 1941613)) (node (node (lf 7969822186296669536392) (lf 14362386518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 12617969311018801217558) (lf 141303419314353)) (node (node (lf 53330676293657) (lf 819217) (lf 53330676293657) (lf 53330676293657)) (lf 12953575583) (lf 15101304989) (lf 3178761))) (node (node (node (lf 1122437) (lf 3539267) (lf 1122437) (lf 1122437)) (node (lf 25841543503907) (lf 14630748250) (lf 25841543503907) (lf 25841543503907)) (lf 13356277897) (lf 13134550210374361710628)) (node (node (lf 5570207763) (lf 3359091) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 14027448519) (lf 16108069068)) (node (node (lf 120409073901723) (lf 17046741118) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 15101272279) (lf 1693419987324829752)) (node (node (lf 2885984291) (lf 117657945423896) (lf 2885984291) (lf 2885984291)) (lf 35738222010417) (lf 69825364451359) (lf 3178773))) (node (node (node (lf 6198790635083801870468) (lf 3408207) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094009387) (lf 139653412798566) (lf 4094009387) (lf 4094009387)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 702645114753925252) (lf 3391869) (lf 702645114753925252) (lf 702645114753925252)) (lf 8855301943827497320592) (lf 14027448525) (lf 8523735119)) (node (node (lf 12684861595) (lf 14630469639) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 50033349713947) (lf 141304358887615)) (node (node (lf 55528894308389) (lf 126455112319016) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595545776) (lf 140202699612367) (lf 3522847))) (node (node (node (lf 1679517) (lf 3440987) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 6241755211) (lf 16175145191)) (node (node (lf 7895918115861830975622) (lf 1106053) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608667668) (lf 1810649) (lf 62129856913489)) (node (node (lf 10805829787) (lf 10200743953) (lf 10805829787) (lf 10805829787)) (lf 105565801250972) (lf 53332555817037) (lf 1157564758318907584)) (node (node (lf 127004935774371) (lf 105565599039546) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 53332555800657) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 123159664394326) (lf 97318121824393) (lf 97318121824393)) (lf 14430036163) (lf 6778806339)) (node (node (lf 139273) (lf 3178857) (lf 139273) (lf 139273)) (lf 16040452267) (lf 5436465227) (lf 8389501029)) (node (node (lf 32437673631771) (lf 15033475168) (lf 32437673631771) (lf 32437673631771)) (lf 66524279021593) (lf 122609976533143) (lf 9445818464107209818288)) (node (node (lf 106113677910169) (lf 16107044881) (lf 106113677910169) (lf 106113677910169)) (lf 12819325103) (lf 53332690034767) (lf 3178765))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833058) (lf 131956428636256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15638143175) (lf 61029942616135)) (node (node (lf 3422773267) (lf 3539315) (lf 3422773267) (lf 3422773267)) (lf 91882494649641645356941328) (lf 14966972619) (lf 7584211047)) (node (node (lf 1286173) (lf 10200743943) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 123709622509721) (lf 208915598639164)) (node (node (lf 87650737709102135901454371) (lf 126454038577176) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11806208975238779568160) (lf 123710025195735) (lf 3162391))) (node (node (node (lf 368645) (lf 3342673) (lf 368645) (lf 368645)) (node (lf 7315267629) (lf 1015928) (lf 7315267629) (lf 7315267629)) (lf 6107553867) (lf 1908841)) (node (node (lf 10256524826167014998022) (lf 3506557) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187603) (lf 15101206733) (lf 140203907735783)) (node (node (lf 12684861589) (lf 819207) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 12765561280206010400794) (lf 140754603065534)) (node (node (lf 95119098552483) (lf 139649252048936) (lf 95119098552483) (lf 95119098552483)) (lf 9445602263833815416992) (lf 9371954918371161194702) (lf 3293473))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 3288719403) (lf 7315529805) (lf 131957033582760)) (node (node (lf 48932092846103) (lf 1187973) (lf 48932092846103) (lf 48932092846103)) (lf 12819161239) (lf 1810581) (lf 13577312605488510795824)) (node (node (lf 10671579287) (lf 426001) (lf 10671579287) (lf 10671579287)) (lf 69823350956091) (lf 68725718605853) (lf 3195139)) (node (node (lf 11745419427) (lf 12483067962) (lf 11745419427) (lf 11745419427)) (lf 55530505150531) (lf 12986944728738332016672) (lf 3326251))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 139650460008506) (lf 1384489) (lf 1384489)) (lf 1614019) (lf 141302345490593)) (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 14027432139) (lf 7449894955)) (node (node (lf 84628054252200188107194376) (lf 425989) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12752044182) (lf 48934106587207) (lf 132507192107185)) (node (node (lf 14966841503) (lf 12886089792) (lf 14966841503) (lf 14966841503)) (lf 11732417495893935505438) (lf 12839492374438441746460) (lf 3326211))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 14362312790) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393151171) (lf 811075)) (node (node (lf 1319057) (lf 3506539) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 6375989323) (lf 68727060930661)) (node (node (lf 10404368998033204142098) (lf 16107044869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565532782744) (lf 122060220711062) (lf 679987)) (node (node (lf 123708011454621) (lf 1187964) (lf 123708011454621) (lf 123708011454621)) (lf 17114325167) (lf 53332690001951) (lf 3326221))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 95669055742114) (lf 16107044964) (lf 95669055742114) (lf 95669055742114)) (lf 15638143185) (lf 13208364209916567142438)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 4093911069) (lf 1105972) (lf 4093911069) (lf 4093911069)) (lf 104466155389082) (lf 15101272217) (lf 69826438225983)) (node (node (lf 1351717) (lf 11274715176) (lf 1351717) (lf 1351717)) (lf 141300197744817) (lf 140202833862871) (lf 3408153))) (node (node (node (lf 1286289) (lf 3408215) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (lf 33538661834789) (lf 6107619411) (lf 140203773452495)) (node (node (lf 4228128799) (lf 16107233392) (lf 4228128799) (lf 4228128799)) (lf 95507501207548606221221916) (lf 122610245001371) (lf 141304358904033)) (node (node (lf 56627600613411) (lf 15033172020) (lf 56627600613411) (lf 56627600613411)) (lf 6644342851) (lf 9371950412022486253726) (lf 3326245)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 12885721152) (lf 57727649128485) (lf 57727649128485)) (lf 56630151012419) (lf 8302034753247350751392)) (node (node (lf 1433735) (lf 3424613) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 14027432133) (lf 1630363545496010794)) (node (node (lf 6789122479188201341064) (lf 12885426181) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023605) (lf 52232641470535) (lf 141303419347177)) (node (node (lf 35736342732825) (lf 14630920282) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405471) (lf 14832853197) (lf 3482023))) (node (node (node (lf 172037) (lf 3522881) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 126458467762266) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489704943750) (lf 59930430971941)) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 7449862223) (lf 68727060930605)) (node (node (lf 120409073885339) (lf 1015813) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 66526426882073) (lf 206716307046456)) (node (node (lf 8265006124671624741008) (lf 10200973336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356260913) (lf 69825364451415) (lf 3260687))) (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (lf 1044953874094915720) (lf 131407143297191)) (node (node (lf 10182836931262867980292) (lf 3187075) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607913) (lf 62128917192781) (lf 8523735143)) (node (node (lf 6241624093) (lf 12886007872) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 51133398278219) (lf 1720444884026638398)) (node (node (lf 55528894275619) (lf 119858042454056) (lf 55528894275619) (lf 55528894275619)) (lf 141300197695649) (lf 122610245099727) (lf 3195163))) (node (node (node (lf 1417349) (lf 3178841) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 1679437) (lf 66527500738601)) (node (node (lf 118208171532435) (lf 57349) (lf 118208171532435) (lf 118208171532435)) (lf 11363464596172608782356) (lf 6107586579) (lf 1144045712428351662)) (node (node (lf 4228112407) (lf 1106044) (lf 4228112407) (lf 4228112407)) (lf 105565801365676) (lf 120960977551514) (lf 141304291786976)) (node (node (lf 10847144907794593103878) (lf 983092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6644392003) (lf 53332690051105) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 12885917760) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12027736546106338197510) (lf 9445746396616225063072)) (node (node (lf 1695919) (lf 3408231) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 15906611405) (lf 7584194661)) (node (node (lf 7969822190145161576584) (lf 14630469637) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953443865) (lf 12617996333166656798742) (lf 9445818464107210014928)) (node (node (lf 87045020344130017658339344) (lf 1187940) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 17114341567) (lf 1008927827197264028) (lf 3211529))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 139652607492186) (lf 3959791659) (lf 3959791659)) (lf 14564335815) (lf 13134568224772871192612)) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (lf 91880723694654925561987088) (lf 14966989007) (lf 16108069036)) (node (node (lf 120409073868947) (lf 1187847) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455803985946) (lf 1777879) (lf 68726792364093)) (node (node (lf 3422855203) (lf 119856968712216) (lf 3422855203) (lf 3422855203)) (lf 35738221944865) (lf 69825364418639) (lf 3195157))) (node (node (node (lf 237585) (lf 3490127) (lf 237585) (lf 237585)) (node (lf 7315234859) (lf 16107110512) (lf 7315234859) (lf 7315234859)) (lf 50033081294923) (lf 127558852591782)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (lf 8855301943827497287824) (lf 15101206735) (lf 8523735087)) (node (node (lf 14832345243) (lf 14630838362) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 12765570287955625001034) (lf 141304358756543)) (node (node (lf 55528894341157) (lf 131952670539816) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595545760) (lf 140202699612319) (lf 3178785))) (node (node (node (lf 1679533) (lf 3178845) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 7315497035) (lf 132506789404841)) (node (node (lf 1253401) (lf 139269) (lf 1253401) (lf 1253401)) (lf 12819308711) (lf 1777861) (lf 62129856913457)) (node (node (lf 10805829783) (lf 10201735192) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 68725987057755) (lf 141303352131776)) (node (node (lf 11745435815) (lf 117660227125306) (lf 11745435815) (lf 11745435815)) (lf 13624729795) (lf 12986944728738600517712) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3162431) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 14362116182) (lf 128104984289447) (lf 128104984289447)) (lf 15503777987) (lf 6778806307)) (node (node (lf 270353) (lf 3359083) (lf 270353) (lf 270353)) (lf 12819226791) (lf 5436465223) (lf 7315693645)) (node (node (lf 50031738724379) (lf 819205) (lf 50031738724379) (lf 50031738724379)) (lf 12953526441) (lf 122060287959238) (lf 9445818464106941382832)) (node (node (lf 123705863954585) (lf 16107315312) (lf 123705863954585) (lf 123705863954585)) (lf 12819325087) (lf 69825498701915) (lf 3195149))) (node (node (node (lf 73735) (lf 3342661) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 15033368672) (lf 96218878664867) (lf 96218878664867)) (lf 15638077637) (lf 61029808136231)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 16040714443) (lf 8523751535)) (node (node (lf 2214830107) (lf 10201653272) (lf 2214830107) (lf 2214830107)) (lf 104466222637226) (lf 14564384921) (lf 1711436585126035516)) (node (node (lf 11208532131) (lf 131951596797976) (lf 11208532131) (lf 11208532131)) (lf 11806208975238511067168) (lf 123710025195727) (lf 3211543))) (node (node (node (lf 368669) (lf 3227987) (lf 368669) (lf 368669)) (node (lf 4094009381) (lf 17046683768) (lf 4094009381) (lf 4094009381)) (lf 6107521091) (lf 62129454243941)) (node (node (lf 10256777031044682629126) (lf 3539325) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3959840803) (lf 16174948557) (lf 132507192058063)) (node (node (lf 14832607389) (lf 1106020) (lf 14832607389) (lf 14832607389)) (lf 68723839311917) (lf 12765570287405265141786) (lf 140754602934462)) (node (node (lf 92370051022980) (lf 12482723892) (lf 92370051022980) (lf 92370051022980)) (lf 1597507) (lf 8265145767599913156766) (lf 3359011))) (node (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (lf 3288719399) (lf 6241755205) (lf 7449976907)) (node (node (lf 48930482233365) (lf 10200743941) (lf 48930482233365) (lf 48930482233365)) (lf 12752191654) (lf 1613973) (lf 13577312605488242360368)) (node (node (lf 12819095707) (lf 1187892) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 68725987057741) (lf 3219847)) (node (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (lf 1459208065340948484) (lf 12986944727638820388896) (lf 3178801))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 117660629778496) (lf 26940786663461) (lf 26940786663461)) (lf 13758931139) (lf 141302345441441)) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 13758980293) (lf 6644391979)) (node (node (lf 101715094462613) (lf 1089588) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 52232775721031) (lf 141303419363561)) (node (node (lf 1318945) (lf 14362001425) (lf 1318945) (lf 1318945)) (lf 11732696719070832476190) (lf 15101305051) (lf 3350935))) (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486173379) (lf 811043)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (lf 35737416622121) (lf 7449731147) (lf 62129722662989)) (node (node (lf 87421711769747) (lf 16107217008) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 1777753) (lf 203416228479026)) (node (node (lf 123708011454617) (lf 17046683665) (lf 123708011454617) (lf 123708011454617)) (lf 17114325151) (lf 69825498701903) (lf 3162383))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 102266259734699) (lf 983140) (lf 102266259734699) (lf 102266259734699)) (lf 1044953874766020804) (lf 13208364209366475784230)) (node (node (lf 29138736029715) (lf 3473785) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 1712209) (lf 62129856897071)) (node (node (lf 6241394717) (lf 12482723847) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 1794139) (lf 210015244632158)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 141300197744801) (lf 123710025162911) (lf 3424537))) (node (node (node (lf 1417361) (lf 3424599) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 118208171548823) (lf 3473791) (lf 118208171548823) (lf 118208171548823)) (lf 29140480991253) (lf 5839151171) (lf 140203773452463)) (node (node (lf 6375612447) (lf 983047) (lf 6375612447) (lf 6375612447)) (lf 95509714830349899919622172) (lf 122060556427466) (lf 141304358904001)) (node (node (lf 56628003282983) (lf 819252) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 1843297) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582308) (lf 126456722931776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687883331) (lf 9445746397716005191840)) (node (node (lf 1695879) (lf 3457381) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 14832771277) (lf 1630362445313294378)) (node (node (lf 7969714099905612644488) (lf 12885991488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 12617996333166656897094) (lf 141303419347153)) (node (node (lf 53328528777241) (lf 15033171985) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 14832853149) (lf 3547567))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 131956025983066) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027382981) (lf 13134568226422340206660)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 100949364644900102929465414) (lf 68726792429645)) (node (node (lf 102815008776339) (lf 1089660) (lf 102815008776339) (lf 102815008776339)) (lf 32439015923739) (lf 66526963769369) (lf 206716306915384)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 35738356228145) (lf 52232909938719) (lf 3293455))) (node (node (node (lf 9740061023700435124228) (lf 3342667) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288703019) (lf 15436021862) (lf 3288703019) (lf 3288703019)) (lf 1044953874766020744) (lf 130857454854342)) (node (node (lf 10268876947) (lf 3219847) (lf 10268876947) (lf 10268876947)) (lf 7084346957107568115856) (lf 12396644407632502292496) (lf 7449927759)) (node (node (lf 10805813403) (lf 14362001415) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 52232909905995) (lf 1720444884026638398)) (node (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (lf 141300197630113) (lf 140202699612375) (lf 3244315))) (node (node (node (lf 1679493) (lf 3359067) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 5436448843) (lf 66528037642281)) (node (node (lf 14429642899) (lf 1105925) (lf 14429642899) (lf 14429642899)) (lf 11363446580124630417428) (lf 12470404365078690807826) (lf 1974385)) (node (node (lf 6375858207) (lf 17046683655) (lf 6375858207) (lf 6375858207)) (lf 105565801365660) (lf 122060489179290) (lf 141304291786944)) (node (node (lf 96218610196643) (lf 1015860) (lf 96218610196643) (lf 96218610196643)) (lf 97322144410151951708749891) (lf 53332690018385) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 139650862661696) (lf 101716168335525) (lf 101716168335525)) (lf 12027736550504384708614) (lf 6913040483)) (node (node (lf 927837191354318982) (lf 3424615) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 8707854109071898132676) (lf 8389533805)) (node (node (lf 7969822190145161560200) (lf 14630821978) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023593) (lf 12617996332616565440534) (lf 9445818464107210014896)) (node (node (lf 87046200935750735069642768) (lf 15435874321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117039) (lf 1826911) (lf 3227913))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 15033204832) (lf 3959808043) (lf 3959808043)) (lf 15638077639) (lf 13134568226422339960868)) (node (node (lf 3422740499) (lf 3424627) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 16040730831) (lf 15906472108)) (node (node (lf 837756402579759250) (lf 1105937) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 14564384921) (lf 208915598770268)) (node (node (lf 2886000675) (lf 123155503644696) (lf 2886000675) (lf 2886000675)) (lf 35737953509409) (lf 69825364418591) (lf 3227925))) (node (node (node (lf 368657) (lf 3178833) (lf 368657) (lf 368657)) (node (lf 3288703013) (lf 16107143280) (lf 3288703013) (lf 3288703013)) (lf 6107537483) (lf 1071984270166769830)) (node (node (lf 47830433718291) (lf 3441021) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 16174948559) (lf 69826438291535)) (node (node (lf 10805813397) (lf 15033171975) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 12765570287955625000986) (lf 140203773386943)) (node (node (lf 88253503491431971867082756) (lf 11275272232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602264933595480224) (lf 140202699579599) (lf 3211553))) (node (node (node (lf 918828892453732484) (lf 3277149) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 5436448837) (lf 15638257833)) (node (node (lf 18143619768341) (lf 1187845) (lf 18143619768341) (lf 18143619768341)) (lf 12819308695) (lf 1810629) (lf 13577312605488510992464)) (node (node (lf 12819112095) (lf 11274616849) (lf 12819112095) (lf 12819112095)) (lf 35738356244527) (lf 53332555816989) (lf 3162371)) (node (node (lf 127005338443943) (lf 119859250413626) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 12986944728738600517664) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3244351) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 126458199326806) (lf 128105521160359) (lf 128105521160359)) (lf 14430101703) (lf 843875)) (node (node (lf 401425) (lf 3391851) (lf 401425) (lf 401425)) (lf 16040452263) (lf 6376005711) (lf 7315693613)) (node (node (lf 50031738740763) (lf 1089636) (lf 50031738740763) (lf 50031738740763)) (lf 12953526425) (lf 122060287959190) (lf 9445818463007429755056)) (node (node (lf 123708011454623) (lf 983057) (lf 123708011454623) (lf 123708011454623)) (lf 17114325179) (lf 53332690034719) (lf 3244301))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 15033401440) (lf 102816082665643) (lf 102816082665643)) (lf 14027366537) (lf 13208364209916567371846)) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 14966972615) (lf 7584211023)) (node (node (lf 1946378261) (lf 11274616839) (lf 1946378261) (lf 1946378261)) (lf 104466222637210) (lf 1843417) (lf 1711436585126035516)) (node (node (lf 11476967587) (lf 10201530392) (lf 11476967587) (lf 11476967587)) (lf 11806208974138999439392) (lf 140202833862875) (lf 3227927))) (node (node (node (lf 630813) (lf 3277139) (lf 630813) (lf 630813)) (node (lf 7315234853) (lf 17046683772) (lf 7315234853) (lf 7315234853)) (lf 12175256455500821782594) (lf 66527500755045)) (node (node (lf 87421443301523) (lf 3359103) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 1302559) (lf 15435874311) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 122610379350219) (lf 1153061708313116862)) (node (node (lf 94569074278532) (lf 12885426228) (lf 94569074278532) (lf 94569074278532)) (lf 4765294659) (lf 9371954918371161194654) (lf 3178789))) (node (node (node (lf 647199) (lf 3375457) (lf 647199) (lf 647199)) (lf 4228259887) (lf 7315497029) (lf 7449976875)) (node (node (lf 84628054252200188107210772) (lf 10201636888) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12752191638) (lf 120960776175764) (lf 13577312604388730732592)) (node (node (lf 14966579355) (lf 12482723857) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 68725987057693) (lf 3227907)) (node (node (lf 15503515811) (lf 131953878499386) (lf 15503515811) (lf 15503515811)) (lf 1459221259480481796) (lf 141302345490653) (lf 3211569))))) (node (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 31339370061863) (lf 119859653066816) (lf 31339370061863) (lf 31339370061863)) (lf 1679557) (lf 141302345375905)) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 14832738507) (lf 1630363545496207434)) (node (node (lf 88520954912905) (lf 12482723845) (lf 88520954912905) (lf 88520954912905)) (lf 35737953542185) (lf 52232775720983) (lf 141303419363537)) (node (node (lf 53328528793625) (lf 14362484822) (lf 53328528793625) (lf 53328528793625)) (lf 12953575611) (lf 123709890977997) (lf 3416479))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 123159932829786) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023044291) (lf 57731139264549)) (node (node (lf 1712273) (lf 3375473) (lf 1712273) (lf 1712273)) (lf 62125695688745) (lf 6375989319) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 983045) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399019) (lf 66526963769431) (lf 66527500640313)) (node (node (lf 7084274890716363292816) (lf 17046839422) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588751483038) (lf 69825498701855) (lf 3211535))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (node (lf 102266125508770) (lf 1015908) (lf 102266125508770) (lf 102266125508770)) (lf 972891882010476680) (lf 131407277777095)) (node (node (lf 29139004497941) (lf 3506553) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 53331750412365) (lf 69826572574799)) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 52233044189259) (lf 210015244632126)) (node (node (lf 55528088969251) (lf 105564391079976) (lf 55528088969251) (lf 55528088969251)) (lf 141300197728441) (lf 140202833862863) (lf 3490073))) (node (node (node (lf 1679505) (lf 3473751) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 113263389532354) (lf 66528037642341)) (node (node (lf 14429659287) (lf 3506559) (lf 14429659287) (lf 14429659287)) (lf 33538930286629) (lf 5839151123) (lf 1080995317645164718)) (node (node (lf 4228112411) (lf 1106040) (lf 4228112411) (lf 4228112411)) (lf 106115557187757) (lf 999920078253801626) (lf 141304358772929)) (node (node (lf 56628003266595) (lf 15435874356) (lf 56628003266595) (lf 56628003266595)) (lf 5570617411) (lf 53332690051161) (lf 3211559)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 89464347826474012186542088) (lf 131954281152576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 1433759) (lf 3539301) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 14832738501) (lf 1630363544824922154)) (node (node (lf 7969822190145161576596) (lf 14362001413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 12617996333166656897046) (lf 141303419314385)) (node (node (lf 53330676293661) (lf 15033573472) (lf 53330676293661) (lf 53330676293661)) (lf 12953575599) (lf 15101305037) (lf 3383707))) (node (node (node (lf 565253) (lf 3490115) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 14630715482) (lf 1400875) (lf 1400875)) (lf 15637995717) (lf 13134568226422340206628)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 14027448523) (lf 68726792429613)) (node (node (lf 120407194820755) (lf 17046683653) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 1549291054346977304) (lf 1693419987324829752)) (node (node (lf 2617548835) (lf 105563317338136) (lf 2617548835) (lf 2617548835)) (lf 35738356228129) (lf 69825364451407) (lf 3326223))) (node (node (node (lf 11342651529) (lf 3457357) (lf 11342651529) (lf 11342651529)) (node (lf 3020251173) (lf 15436054630) (lf 3020251173) (lf 3020251173)) (lf 1044953874766004360) (lf 130857454854310)) (node (node (lf 10537345173) (lf 3375485) (lf 10537345173) (lf 10537345173)) (lf 8855234388183685070992) (lf 12396716465226540220432) (lf 7449927727)) (node (node (lf 10537361557) (lf 14362402902) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 52232909905947) (lf 141304358887647)) (node (node (lf 55528357437477) (lf 11275108392) (lf 55528357437477) (lf 55528357437477)) (lf 7121298999747529801888) (lf 122610245099679) (lf 3277083))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 5167996997) (lf 13282196226605860044840)) (node (node (lf 14429708439) (lf 1089543) (lf 14429708439) (lf 14429708439)) (lf 11363464594523139899412) (lf 14832836805) (lf 62129856946257)) (node (node (lf 86441664369572614550798358) (lf 17046757502) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916332482716) (lf 1810525) (lf 141304291655872)) (node (node (lf 11342766243) (lf 17046683700) (lf 11342766243) (lf 11342766243)) (lf 13356277955) (lf 53332690018337) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 101716705222823) (lf 119861129461846) (lf 101716705222823) (lf 101716705222823)) (lf 13893165251) (lf 827491)) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 1695823) (lf 7584194605)) (node (node (lf 1269787) (lf 15033171973) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 122610110881943) (lf 8892402629997261095088)) (node (node (lf 88521357631641) (lf 15436226662) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117023) (lf 53332690034775) (lf 3326217))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 126458870415456) (lf 3959775267) (lf 3959775267)) (lf 14027382921) (lf 1892455)) (node (node (lf 5570224147) (lf 3473779) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645491191824) (lf 13893198023) (lf 1957999)) (node (node (lf 981871590655615122) (lf 1187975) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559963) (lf 15101272279) (lf 208915598770236)) (node (node (lf 3422871587) (lf 10201366552) (lf 3422871587) (lf 3422871587)) (lf 11806208975238779568176) (lf 105784551419033653416149022) (lf 3277077))) (node (node (node (lf 630801) (lf 3211601) (lf 630801) (lf 630801)) (node (lf 4094042157) (lf 139654083887216) (lf 4094042157) (lf 4094042157)) (lf 5302214723) (lf 130857387475110)) (node (node (lf 47830836387863) (lf 3473789) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 132506252353743) (lf 69826438291503)) (node (node (lf 14832378013) (lf 15033491552) (lf 14832378013) (lf 14832378013)) (lf 35738221977629) (lf 12765570287955624935450) (lf 140754603065566)) (node (node (lf 88255274378863047984037892) (lf 11275305000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602264933327044768) (lf 140202699579551) (lf 3277089))) (node (node (node (lf 253969) (lf 3342685) (lf 253969) (lf 253969)) (lf 1433647) (lf 6241787981) (lf 16175145129)) (node (node (lf 48930482233367) (lf 1089553) (lf 48930482233367) (lf 48930482233367)) (lf 12416508055) (lf 14832672917) (lf 13577312605488510992432)) (node (node (lf 14966595743) (lf 11275477032) (lf 14966595743) (lf 14966595743)) (lf 35738356244511) (lf 68725718605901) (lf 3187075)) (node (node (lf 15503532199) (lf 123157785346106) (lf 15503532199) (lf 15503532199)) (lf 1613893) (lf 12986944728738600452128) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 131955757547606) (lf 128105521160357) (lf 128105521160357)) (lf 15503843527) (lf 6913024067)) (node (node (lf 663569) (lf 3441003) (lf 663569) (lf 663569)) (lf 16040583343) (lf 7449747535) (lf 8389501005)) (node (node (lf 50031738707987) (lf 15435874309) (lf 50031738707987) (lf 50031738707987)) (lf 12416524441) (lf 118761685827734) (lf 811091)) (node (node (lf 106113677893785) (lf 1187960) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866543) (lf 53332690001999) (lf 3260685))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 139653010145376) (lf 102815948431523) (lf 102815948431523)) (lf 15638143173) (lf 13208364209916567371814)) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 16040714439) (lf 7584210991)) (node (node (lf 6241361947) (lf 11275395112) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 15101272217) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 10201563160) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 123710025195679) (lf 3277079))) (node (node (node (lf 630829) (lf 3342675) (lf 630829) (lf 630829)) (lf 7315365933) (lf 113813212455107) (lf 57731273498665)) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (lf 33538930286643) (lf 16175079633) (lf 140203907735759)) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 122610379350171) (lf 1153061708313116862)) (node (node (lf 94569275629700) (lf 14362001460) (lf 94569275629700) (lf 94569275629700)) (lf 5033730115) (lf 9371954918371161129118) (lf 3227941))) (node (node (node (lf 647215) (lf 3408225) (lf 647215) (lf 647215)) (lf 7449485359) (lf 7315628109) (lf 7315677259)) (node (node (lf 84628054252196339615170568) (lf 11274616837) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12349390998) (lf 1761367) (lf 141303419363565)) (node (node (lf 12819095703) (lf 12483436602) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 12839366271999406604316) (lf 3252619)) (node (node (lf 15503581351) (lf 12483231802) (lf 15503581351) (lf 15503581351)) (lf 1459221259950268420) (lf 141302345490649) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2c4858305000223ec069804f02260f1417e4b69860a249c00088fb01a6044c0d2890b0616240a5b3c8ff15db0c3c4814a7392160e3c539830090f71b6c326460390f6249c481860301a600b4015872d117e1e1c40382f1158e241c5a88b6712152b2657780d3158e2b2243dc9271206180c00088fb005a00ac18e890b0fdf1cb43c5c8bf0f0e201c5b44607924e000447d80d30a6a21ec28e85950e9d180e4818927000223ec06988f511da009c2928603121e149c28489170f16013c5c28113022205540cd8607019a1fbc48f8675089e11341f78407083e009403a809503e20aec11547ef924e034c016802b104a1cac45e88bf0f1e1e1c448880705da1c845bf478b924e180c4878507120623fc5b8874f924e034c01680290e5622f445f88c50f1e1e1c3c588dd100e1fbc563820f120e07841818373073a2bb2301c5251206000447d80d30a3e147425e8acb11fe2e143a786030fe3013c089474f9206034c292851f0a3a12f456588ff170a249c00088fb11ea23b40138419009e044c088815502ee03340d48095004a0f141e681ed0456088c33b81bd12460a843f8874f125d2e16000831f11f52b2e49380d3005a00a443d872b117e23143c3878b100e1fbc563820f120e07845654b838d32246a5c0c04f02212dfe32081e105fd2df639a8b7b95be233a5bccb51120d2dde1b982fc9593241c56482fc96eb230c432486191be21825b9cab3110d2dae560891e8003249c000831112052b06569891a903f02041c187ab114a207a000c9270002034c5b5890b0e5a22fc3c3880712062b1c4838b51070e0c6c18188ff03c22b045b8c66b12352dbe1a48b6d8d2a1cda5b5c927000200b4015872d117e1e1c403890316d30bc45b3c35912552d261b98aba967b1ee446587d290f7199443d4b2d893a2cf2593c78d119121ee561891e8f5f21ec3c2c0810f0a1eba479c373169523ae1a78330903b2d8c3a2477f8f1e237407cc6bb0e8900065a4800081ef04cc1a14001921e03e429289270a5a245c07b88f311ea23b4069890f0a3a2adc25e85c5012a09dc210891f02d60dcc00088eb01b60c0c3de890303e61dfc47f881d0cca0e0c3958a95158d23ce0698b27125e03e4292851d156e108448f85950e9223743c788bd0e56209632e891a8fe32adc59684210d82247a07bc92701a6243c593892f0a5a245c07c80f70a4a1fc4495851d0b2a1d2446e878f104a0ee41ac89028fe3243c06988f511da23cc0168029000223ac1b9816b06f6036c3de877f156e147418187a9097a10842ca85c503c2020448f80950daa07cc3a288ff11d21994107878d0fe12b96572872a96cb1b543a24b6395be221a5b0cb5f0e712b4e017802d15a52d7e53a880896bb1b045adc6150c792d6630a864096af187431f4b558c2a1b0432d863e96a71a643194b51870e0bf25a7c1f70c9d2d361ce833c969716843a44b498a56249a3f6cb350fd92d1e210864c968b0c1417e47c3805a00ac014810305e22cec3e14b43853602523c4c78911012d0659d8826967f16942fc8b3d893e1d1259dc8d3100d2cb655b851d0842165448f8b2d0e892ce62dc851c966f14945924b3591a62222599c8c70f8f22143e34b3194da1b0457146458d961912597c78911812cb65708a6c96571fec3e4c8cb0f912ca646088c310512c9e2968af7122d2c96210851e96471b443a34b218102048c3d387cb919a1f2a58fc6a30cb62ac258ec5a116371b2c3a24b1995c21d2258bc50d09521d1258ac6c70e892c4e2d5878f11ba1d22588c2cb07ad2c3e1a48738961b1e2c3f74b0b8f1e23743a24b098db21d62583c739160b22fc581c8d311a12c063c388d10e712bfe0fb82fe95fb16543a44afb8b361d2257cc4df0c212bde29885c30a392b0601680291582083a57ac5850ad12bce3c6880e95e30b2c1154aef900e1e1c45f872c95db1d244974aeb917e234c40382ec95d322344054ae78e622b9645e878f11ba2aea571c74715c322f456fc8df11b92b7655988bc95b72a5c3974ad99182230c4554ad78b9a148a56ac5730e712b4e30a863095a30dcc1814acf91ba1e3c45e872c8fd322ec3f44acd865e20463c7881095970c0c564c8f511da0e6c1cc80948cab19c436c8654958f0b54562c02d00560bb2561c421156d2b063f7878b118a1cba55fc8c311c52af62108652908322ec4204abb8d961d1a2d4c4e30b52103c2864ab9881218f255bc5330a3d2a5654a8806956b0b541a782e89567237c4484ab18c2a18ba557c27904712ab642288cb10652a7e25f8a9e95571b9425f80949553185c3498688954f185c34c8686954b185c34c8a830d0e2a8e4678aa191be226a54fc29f01292a7630b868e953707840e04a998d7228da54bc889152b234c45f4a93915e225a53dca7b00212a460998568911b1e2c4464a8f8f4e2a36030877b8ef61e6a545c6b90c7d1dd63ba801095130044030877511961e62543c7a511962152542c6a315070d6439b4a818842146a53fc41714fb11941fa4a7b81021de446687a694f31e9c0404a778e6a29d63c488d494e707cc04a80a1014625cc538c31f022529be073851e94db19843954a6b884229a60fb865294cf199c3954a658cc21ca2531c9e70cc227a2530ca61148a293432d8a5294c3298452086611485298632e86671495297e50d85271469) (ReplayFast.packedGroup 6 0xc141878bab12ee17f44c785270e521964330884498332e8c4cd8c1911a21e1c45f897b0616311653389929833268c5d1899b0ade309a5d1c59518762e8c4cf8765130615bc2fe898f0f1e261c5fc89730a4e028c0508c1909e213e408a4c199346260c182872d12f622fc3c388d1171d2e8e61d878f130e15bc5d18983133e268c0528ae518823062621c39d0eb1306632c872b062a3062620c8bf0f0e234461f87349747268c05280a307260f5c1ea8305063a0d144cf89730a562e8a61fc699132530f633889970c2a264a61dc78f010e020c2f085850bc530be05380a5185d30e65338c378d462e7261acab3119d237646e88a791be229a619c66b132530c65bd8738985f1c7438d86910d6e30b639a8c1796f61d123c7cc2d1336305c4d1899f134e16542b780a7014a021c04184f109ea25ec6018bf50e5622f445f878f0f0e237446887450e921ce439a8b8f0d6e0dcc1a2834f0d22260c4bf87190ed20cf42af85de97eb029c0508bf4985b305c4d189a70b2a15bc6144c2b8efe1caa614c0f911ba1e3c4678c278d2a1cd2612c5f50e72308e581887e98431ae460fc61d0c7930763c487289837028c0508305062e25cc073853502251fbe07387ee983319dc4bb4bf98a5a2fe260bc06300ce170c2e68592982b07445584c138e323046348862c8eff1dfc45e4c0f91c6303646188949817028c0508c0981ce301e18e81129807028c05083050622300a602c0e712e5300e4b98c0181ce044a5ffc347066122c63c788b10e492ff61fb844697f7028c0508305062e044c4b94bf9862e064439685f50f131e244604bf783a20bc25fac659089d2fce43088bc97e3102422342f5821a0bd408a4bef85621bda5f6c6b70e2d2fae5b1862e97d3061c2fc4be7814a02841828b7897831964333865d17812f96539862e97c72a5c3174be183fa195a5efc1fd0ca52f76233856497b7119c2b64bd9814a028432c866b045a25da5ebc8e910570ee43c6c78d10552f56365863c97a716843a24bd194ea2efa5e7c2050ded2f3639e8a7594ea222a5e5c65d0e512ee632c866717712f2632c8728978f1b2c31f4bc583fa07025e1c4e50ee92f064cb8bb99772266a5dfc6990e6d2ef630b86930cce18b25ddc18b018e03f23bcc8cd0ef12a3e54780809773029c052806700ca1b6435a8716976f096c12a83bc976b1a3c344847308b92ece4c18bb18d322a0a5d7c691175b19dc38e4bab814a028c1858b9113052e9e06382ea91370c2c16a834705d11e663cc806091130e4c3ac4845970a265a3bbc8f5014a028404b808500ca268c29e898f133e264c4bd86170d322e9c45e88bf0f1e1e1c44d88dd1112234439a87370ae615ec2be834506be0d641a78061130625fc3cc87770f4a21145d5833b045e090c3468689037e06f4252845d07be18b432c866b044e25da5d5c933012e0dcc1c689a70e8e1d2436986d10b4e02025d4c387079d2e9e4bd899f0a4a15045cb8972974b0d641858ba38e722c143964ba18e5a2e7e34a8b9d94ee23025cdc38d07a92e6633a831912ed2e5e188872c8eeb1ddc3ba4b9591a22e4e34c873497230e4c1eb4b8f86b21ce25c6c233046e15542a9811b023e116c22a8a8886db232c422436b86da01bc1b54b8586362de60fb822a96ef1b745b8c1fb0c9d2da618d82fa90f710a443d4b6789261ad2593c4270c9a148c36e86db01de0252576c6dd0e352b960328067014e1ad438e4acb8a3a10cc2914ac982e605fc1ea4ac18e7a233c3c7889b11621a1c2a687248ebf0e54370875e900f1b7c26a871a8e9f0e4c3ad4601864206940894507924e180447f8aed0a0d181e2a186108c07107c32645078a0e249c48186071216000447d872d117e1e1c18e88070c05141e30088ff1592243c56085070e9e240a564c60111fe249c576860111fe034c55b841d1596240a3f7c5350a3d181e30088ff124e240c3038315005a00ac3f74607924e181c48789030c0223fc18a85070e9e2b065b889268c0f249c481860111fe0c5430348258ce2193a407c80f164e1caa300c00111f61504300478b86161cb2301c0d315c9180600088fb009e034c4818b850226249c016802b0c0618045b481a512161e2c39546018c06249c300890f122e149c4128675158129ce54b8728904b034c5c2800111f6013c08880cd104a100c539844a904b23b4013882494e7240c4938601121e2e1430189170a4e000447d804f01a6044c088815514e6242c0cc8ac91583247c39488bf0f0e22245604ae5958e2de2301c00111f6034c0278b850222033447680270cb2180c2258403104b2dfc01246039206249c00088fb009e034c300890f170a044c08881550c0629cc48581990cb22b24412891e8c07196400088fb01a6013c5c28113124e066c412891f0c062b2647a88ed083e02540fa822b0526193a539c92706160ea447a89170352149c0488ac88c07113426f8b668c03000447d804f01a623d4476853b170a044c28f851d083a05dc04a8a7311ea23b4069800111f614ec0278b85022604440aa851f083a14740bb80950842247c49389030c060ea418581a90c02170c4978b8d16ee2b925c6c6590cc2248c160871b053a08aa5c5c41d0a3d2dfe0f782fe96cf248c333891a8c07180c4938b67000223ec2a08b7e9713238c5c3cb2f0e512dfe30189271206)) (q (ReplayFast.packedGroup 6 0x1c923edc8b70e4913b642e84ec8fa3217c27647ad90b613b2256c85309591eae42884ac8903213c24043ed90620fb23d1c82f07d906e63ed81b882df1f440b740818f5a02023cfc7ab010101863d180608f3b1e7403047838f3e0182008c78300211e063c080108efb1df40084c358cb630d25b9c61516e52c9e00e8b26991718546454bbb86122eea572c0a515c9191630e8644991f01246474c89863a322260ac65f18291d7e3b2875e97570c145d5478b8a4e1e2a555c04915550ade04e82b6856b027415a42b9813a0ae20c9c09b0325065604d8194819300ac06440cb8056032a159c09d0565075601681d483af00b40eb40db807a036a06cc03d01b107a601f81e883d700fc0f544118082104220ac0410829104e020841287f700bc1fd43fd805e0ff2266c09f0999012e014804a899f027c267404d805201321ffc02f07fd098e1318cc499eb029467a442b809210aa270c0a709c1034601980d0859f029416742cd814a0b32169c0a505a5069e05181a68357028c0d5405180860142557c24d155d2a7e0248a9e81e3011407842d1814a0b420efc03503bd06a605181a88403011c10041dd806a07720edc03503b52e562428b9499eb09841684cf383220c241dc4cf180e60dc2677cb2f11c6314a676c4c109661c6a675c715096a1c72674c04f0899228645788a099cf14dc28d4ce5809e0452671cacf17a5334e17488099186202244ec689117e1e9e469889c8f37335c36880810f4e23343cd8cd30d421a7c0304ce18e5a234646888be99bf05f419e4cdd818a03f23d2c7a50101336e133824299b3170c3ad4cd78afa33561b0873899a71cdc39a836106be15ec0304cd18b4e1d22667c14905d51e8603088790f4133362d58ccb89c61432650cca10de930a62cd857318511de63bc8010907321e441c48b38ae6309a3bdc2b300c21dec3fe4897918a22bc44b88bf11a622cc30a863d0e4a0f9c2084cc987c2331e03083fb0f3a20de45d8836906b233441a4cc5837a0772661c1bf0675330646e86f6997f15cc39a4cbd8d2a03e465dcb7b0e6d234646988d10e6d32e635b8760996f13643054cb58b362c6a543c4cf150e0202659c52d020132c62ca851a995f07841114b3396660402656c3f7195713142234ca9845e0d0a653c3450e6d229e3518ca29123229c4484ca58ed2137c38d4ca38dee328639b86b3960622a2358c6b100e61aca64fc2b301021e943fd483d919620f264ec62f0c6a18641fd4c9b83ee0bea64cc66917dd325e0fe8302992b107c3294c938e5a2fcc2894c9191aa22042be8739028617d2647c39b153d32362cf85f9093614321dfc3c7077e0bea645c65d0e562b743204c898722038c17e4c8791661c925a1c047168531d6370839f0eb131c616086e10e352e7e0e88b9f18292ee64b380948f4b232c3d24b9f95d20ba25cac3f108cd2dce31e8b730c5921965dc8865188215bc5ca85851336268c4cf898f0a4e2e7a617c7610eae0e343b94b959772265c5ca89a71346267c62087870ade1b643b087570ec61d944c789830a4e1ca445f88d311a231c25dcc997172a269c4c98bb9133d2e564328c751346267c4cb8993188215bc2f285270b4230bc5ca8728985f268c4cf8741014a028432c86670cd6266c4bb8c2f170a1dba642c08101b21eac45287be99070b541744c81873a0c0a53bc2b10df9222e3168a77111531fe05380a117e131f632d862c98f7230c4454c7790d222144738744988331044cf47c591861f1261ac6a316ba30d439a4c41930e1e1c63b8c410e5231bc4cb8c798a662a02639c58510c9310662089a30ade22fc46988d10e720d1418280a50146306c4c183cf070e31ca620cc7718821cb263bc8650f0e149428e80e712e614b463ac585131d31064d1856f188131ce4bf8c1912f531c6587839d12fd31be32e899298db0dcc1ea4b9f973e1ca2635cb9f0e5531a619083ce98cf0dcc3a34c65814e028449b8087089a113c201842a98c71b2c630c72915c32b843a24c5198a21d2262fc72b1183230446188e31635302e365899697eb18543608abf8e4a1d1455f88b4912b303c3a24865933e268c3c380a70eee028c03180670b2618444c9856f17ea316c4cd86a30e6a23544618895014a02843338865130e306c4c187671816269c28d897308120c645ae8977132e317633a8b8490cb264c3bb806300ce164c3c380a7014618445fa8c5b1336199c4d1856f13161a8c39a88d51186230443283050142138c394852b12e6044c08a80d309ee111c4bd8409061614544c185ab0ece269a62dc7691306267c62cc30b12f52fd64cf8c590cb21e1c05387770146018c03385930c22262c4d18993014215bc5fa8c390cba13dc4cd8997089a1d8c2048421134e261c2d584e30d321cd446a88c310ca143428a852b01a604344b94c59933e264c4d1856f0e562e5645f88d31729315e582872a98ab1adc3a34c538d761d1a628cae10e55307e2048c1e915b22bc4564c4f86f21d1a626c6931897185c31747a98f5202025cecb9d0e512f9e18c8be712ed220e442888298932a8c3444c4788360fd2622c6a30c591e1e3c3899e9877034c2894ba38d2a1bda3c7c54102291e1e2b789a312f61e3c45f878711a22e8c613899a98330d3c39c484581a6143a3c7cc1913061e3c4c38ba3133630ec05280a1188a) (q (ReplayFast.packedGroup 6 0x249c562852715dd324e020803d12ca149c6494dc191c62f4c6dfc37f07021e6a6dec1c5151136de1a78db71442203c50d4dbb8e5a22fc59d8d55151a29e42d28db09b6f0de41b98dbb1b6e35644a44dbb9ab2242a6dcc2d51aaa0bac3c180ad0f9e048a6dbc38106fe238c6d38db58f361d12276c00b001e13b26d8c8e311021f546d88a789b672bbc6be4db1965a064c2fc4daf82c617d2566cd5504a62b344024b178b662c5a6d6c5f50e8a17cc0c2849f07a60f5c3d2826b0fa60dbc09c81929b2716946c94dab9a8e27b26d4c671168d369e2ca8d6e9b4b1b443a24da38842195a6d0c61b0c321de26a3cd47147902ce05980da990b0e046424d9f9162221c3174b258a762c926cec6cb1499366e35d8a528427026404e82129b330a145474d97965e20526cac53b0a39364e59685f29b131aec5214d4785aa25a44d0892b13ae297452c830f148e19ac407872b069a0d2c45f8b351a8e16542d385a50b42288c6c48d791b0d351e52c8a470cd6297449589a112d2351a6c8c17707a9363e00e8019008d3636175813d0661362e34484730d1d36263358a23117a2b7c4d089690e8e0dfc3c28843112e361e63c8a4e9b0b1a9426586f49af3074430a8c150dae35e26a4c6170da63522407c1d10cd6203c641487783a218d22c0c92b134217d42fc847700c221dc2c04b21850a2c826c1c4b9172936063688a789aff28dc3608a389afb0c3c6aac2d51aa935ee275877c98a30de418a8c509af318c453c847d151935de29689a91aeb039c5614d7387021d226a3c1d10c2e0c3c39588bf117a2cd459d8adf0c5e351c6414d71932a25745474d6f8a6a35b6073851c9ad7188c27488509ad3064c2fd4d6783ca078c53d4d6595c21caa6b1c4090fdd358663c8ac3168e13040c085de9abf0c3c3964d5d85620eda6adc30f0e55356618e8d5781ce0bf26aac34b1aa7073417441eb842608440d781ea9aa30ac41894d4f89d613a408e8a7a9a9b0db43cc4d4b8e8a03e45c6c6cb149521c640a8871171a0cba55fc61d0d962afa6a4c62f14f21a6c5464d478e921d14368869b0d3a0d346a2c38106fe2a3a6a1c0d305f9350608f8a889a7f03e44e94d3d8f6a1e7269dc09f013617e269cca351436165c514498b9316007400c801b10b92cf659e85549a6f18745204d358f720362699c2d510a134c64168aa1171a1a2268fcd1f024134be32f869d11a534b63108412990b0dfc6424d2b90a2238259ec1610236047c0c98b3d01b134a60c98d278f061f5a692c61d10a121263be88489a4727842cb89de9a431f4c0c94d1f8f9629e2340c6810aa53476271850e9a37346c18a830b1385346e4e3830f13b923b61a388ec9a3328ec2b98a2e9a2f17542eb801c9a2b12cc25e844c9a272734688c5271391343e26584c9151d34365828bbe9a1728fc2b98a329a13292433589d89a0f0a6414e81c09a0b07ec32b4b53948a185c5a94d03977e2912680c6710c9933fe25e84b907e933f602480450a3d33ee0c885f699f312f42154bc78c3a2f1a643cc8719ef1a645244cf58d721a1a662c17d0269321e4b78a48973f185c5aec6990c5925be30b862c8bbb1a5434c8a428bb3177404885d892d7023404485e092cf06040784963880e111a4afc403088d24ee4a7893a92b719a43368a44925b27544ff89eb125a29124a9ca350a5a26da4a7c94f143214ac4da48df91be254c39a495781da0bf24a9c737069e278c2b989e0929f149c29689b0929722d429388ba928f306439a89438d46279249fc64f0872195a49dca3b144214a44de4937806600dc27e493593c6277c29389ea925b0d3c35188ef122b2d7c39b48f98092011c32b48f18cda1caa477c1d11569237e46f873491db0b5418381d105d10c4e0c883130779237e4fb857313e9234e0e78ab0919b197c5cf48cb8cb62d72012c925004922ee48888ba9173243445c48b7925a22da45ac919116922be49488ae914b24c44524885920a221243cc8fd10f121be490886e90db24744364869920221a242fc90910bd217648a885c812b23e404a485b91f2216a429c8f710a5010e0188042807323bc01c4823804e208a131c03504c5230e1468cf480a300c4028404b8132012a026c0990099012e01d804a809b00ec026409591e2025200ec01d0129006e00d80948033006404a402592c6009245dc94f004922e64a58024916f25ac01248b592ae0092457c967004922964b78024910b250c012487992760092437c95f004921b64ad802490d324fc012485f928e009242ec9530049216e49b802490a724d4012408b81160092044c089004901260248024808f011c01240438086009201cc0390049208e4768024811b02340124045808a0092030c82300c1004641180109007208c40147f990461fe23f1c8230fc51e5e4118796810321e4040478190f21e02425c87910951f6643c87d88f8321e43e0479f914a1e7a3c1c8a50f051eb645d87ac8efb22ec3be47df91761f7a3dec8bb0f791ed645d87b48f2b22ec3ca4847919a211a3fac8cd0fe91ece46687b29037232c40d47f391961fca3f2c8cb0fc91ee646587b8905f230c417485191a6321a427c8d310dd204e46988128373237c0dc482d91be21b20b7c82d02dd205e4168816895b221425647a3910a1e8a418c88510d1120645784808e4b22e4392482f916a) (ReplayFast.packedGroup 6 0xcbc2bd82530f3a1ed43ef89d516430c144bb8d1b062226a459087290a4e27246b78d570b9e172c1c7801d0032320e00d88689643094c64180c905de06c45904c83801602b41778b218c56075a577c9d50bcf0c446da89a8849f23fc4ba82d5069e17ac2f3874911c623844048b031026320c60c832f049e06c42bd879d0fbe2efc0eb45e78bd624f44ba82d5069e169c2d285e711aa233c404881115be0bac198832f0e8e02b459045e78b4a169c2f5893d11fe25d41a78c190e6e15ec2f38acd0e5a2752566c2d5117e22f459d881315be320c197874704ba3662562c2d5069e0024187830d082a1d2447188e11012204c198832f16060b541a78c1919ae1cdc2bd82530f8b249c4ce879d0f6a29140e882ef015a03223d6c99f1ade355c2e785cb071e2ee2341c01b115d105620a89bc801300242f5c2d5069e363206dc52d172d00262a282d5069e17ac46a88cf0f8a20244088adf158a0bac198832f16961d1c3a480ad0b4e048c3e687b50f7a032406d8683105e1eb40048dc901360264659899c8bd7151416a834f18321cdc2bd8acd15de17ac3a488e311c2239c404881311062b1417588ef06622a343c180ad1b72215c3db807d02be032434a87c30a5a29123e1c4cf0bf117ae60c834f0b2a16842f385eb1a6a1f0c4878d6f11f534d660c85e71a6a371c39689649b1b335c46a88cf101220446c64dc98b4a169c16a834f1b8e2354467880910222b7c1758331065e1d1c0628b209b8f16942d382d5069e306439b857b159a2a3453c86d30e8e238c4708809102636e41984acd85aa2b3269ecd3d019134d616a834f117e22f45818b3b10262b7c60c8cd706621d242bd85a71b711efe6d587bf1a6a27526c0c8d9110617d269ac3730a8a00341828311135237044d48db506f2271c49e897506fe0e041b98325150e235446788d916ea2cbc56f88830e521d146d6857b0afa355c4e486f18de22cfc25481930a2614343e984e71a691bc61bc837f07021e7c3c287d710b2064c2fc86f1099d2a1e4d48db5127a23fc4ba82d5069e306466b87370af6371c3a288e311ce20245ba88831aae272454387b3151a09746c04a878f761f5453c8193150d371e49e88ff12ea1e6a6d8c7bb1b6229e45ba8dc58952370e289850d016e03626dac5950b4235bc4e4400d927a23fc4ba837906fe0e041b9834f1b7614b439688bf117a231c581881315be1f1c60c8cd70e6e15ec0068db49b77271c49e88ff12ea26a418e8dbb1b83149c6dfcd57139136ee1a7872d117e22f44638b0316762b7c4418c1919ae1cdc641857b04ba00a26c0c2ef0192337605584e70a1d00a6546802914f12a1e2fc8c8d0936139c06c85128f7f36ac003830d061e0dfc1c082d5069e249c4b2899d137a10545438cdd11aa233c46c8c7b1012204456f888316a615bc3df805d1b4a1e1441d8859148a074417781410bee133c4ad86a319392d4e2928a4503a20bbc06184fd07ee2d4a3dfc30f061a26f420a8745101226744b2837f07020b546d283fd05de07443df4d2985921c7266ec34f1a052a1e6d58325000e0c3c18689bd082a0de4508899d12ca0c141bf838106e60b541a784ad18f620245ba8685119e236456f88831b5a15bc2bd857d0f9e1504406c30f061a26f41828d570f7e28840e882ef018613f41fb82fd0c66034c38f850e8d0b0c3c18684ad16ea20244de841506f20dfc1c0837305aa0d3c60c8cd70e6e15ec3e7887d15be1a143a247cf861e0c344de899d12ca249c1828d5714421efc0e886af05de2a343c187d514f21edc0c980c909ce32323dfc30f14891a164ce8965124e36fa256c9bd082a26744b2892706fe0e0446a88e31b6910562ca85a11ade2882059c6d10f4900a62d28d93165a15ec69485f8800300ac014800101fd00361bf838105aa16942d085eb0f3e29e43e187cf0f7e2a341298335024602cc66e4007800e2354597800d133a1cb439585270a5a19944c289711aea2652006c34f05aa001c46a880905d623bc46c8883119e2b7c597837f070236ec522872b0a4e14b400686650cda01742be8141082a12b42fb8b2d150d12b629685270b2a286c6b78c79137112060738110801b2354597872b0a4e14b4332800d082b24e44a68d7512b900361a788d5101223bc16a82eb1aaa2b1446c8883119e2b7c40888d706fe0e04006857b0bce2a346c08744801b14b41bc837f0702003454687d514f2064c2d28b2d0bed0036296837f07020b541a7800d0e8a1b441fec79f0f6e032405880ad105e1a0c19a400d8a5a0dfc1c082d5069e16942f6879f0f0a1edc41d80c90d3e003405880ad07fa20bc19a86850901001e1bf838105aa0d3c60c8cd70e6e15ec577880d10122cbc5628d5505d623bc5468783107e1edc6dd85e70be2291429680c9001a02c4417800714f21cac2938665082a1e6c33f8745095a239a6ddc8ef0e5a29126dbc0c9137a02c405585350a1e2882577c34f133a203c4c8480d85aa2bbc6db802b0052249c0008ac50a5a20343e380fe9b6f2bbc4718815183215ec1a7873719ae0e042a282d51b6e00f401d89650a5a1cb445f88c716761f1c6dc8101066a17ac33e87449b6f238c1a78737183215ec66b837f070236d41bf83810b4a29e43508a8c95df0d3c5778db7137a203c4db4c9386f20dfc1c08dba95df0b542d08c931b82)))) (q (q (ReplayFast.packedGroup 6 0x2cbc44186f10e5100261f5834f0012238c4708809165e2c0c55a872b0e6e18ac4e783eb001223845818c190ae6238c59780071b99002612783eb0ede0ea4004800d139615cc6da8c1906e60e041bf88d5165e36ea006c93d11fe25d42a2800d16961d2459189c90b2a169c2f5872d01b614946b689a88bd717ac1a788bf1606306439b857b159900261f58dc90b36371c003c007001137261a7880f0e92001c6e38573183223545978dc89bd715d444b4de98c2e2912693c5f50be605840c984cb1a4d37961a38cf29aef1ca42938d7713910fae1f588e3165e275c52c830f1b8b1cac3358a469a43199c4e743eb87d628f2649c62310a1225e08d85548f731554238855a87d70fac52c458181b214521f5c897049e25a44d0892b13ae1dbc6f489bf063a16046b78a230a4e324c1f54581937e275c3a483731bca26fc3a483730a8a0fac6ab8a2287d70c3c4d089690e920de41bf83810e8a149c39683eb117e22f44638b3b10c2220c690858103261f4c3dc8dc50f4937a644b89d70a5a2e5c45f83eb0e921d141878b3b0f122cd449589a112d235261c08d49148d379e3658a4e9a931b446a44de59aae17626f1c17d0ad5324e187874906f20dfc1c08d5f117e231c5978b3b1106348464985710bea364c0c98de18f3e1f5a6efcb950ad537762fc84770be9376e0ff86569bb335b44dc4dad83f20bea6c3c14f017a0342690c74906f20dfc1c082d5069a333c69082ea912f225c52c4d799026209a44bc5a10b2a36b4188852d0e5a22fc59a8b3b158e1e244eb8a2307d6225c3a38d8713ae26844b485a50b4e19946bc8a46912f14b4188872d1342169c2d2896906fe1ea442087430b42288c4eb859505aa31e45278665112e291a6eac14f017a04d41f884851ba9375e6b789849bab02442334ccf85aa333a6e0cd6f136536ce35d8a2c9b5b16842ca89bf1ade288a6a4c1d10cd63522667c34d199d307623f8a8c974f0714176478985aa0d345d343eb861e36ca127cdab049e27bc1f589e313c215cc4e189eb0f12238c4708b2f16062c3c4ee8dcf0e521cac49a852d060a26ac46fcd0b1ade039c55b838f072212f46b4478993d6278c4f0859b0ae60c943a4838106fe0de43c488d511b22cbc4418dc113ba1d241b989791282278c4d5831d1a1636b23c4c9e313c2166c3a4837906fe0e041b989eb0ae625e44a08903064a237c39c825f06a6373c60e83190a5a1cac3c48dd2983b27744f589791282240c4f189ab183a0c74685425386a21cdc129832e98a30e041bf8a7887d7093c4f789e3138627ac1f588e3165e31444d58dc186323216296872c98a3278c4f58c851386373c62887290e56277449a83051b81372e1c78d689b83342c6b7838f0722172c6b44c85938616542d089df190a19946e54c858b42277c2ca87290a5a35bc4d543eb849e27ac6d589ef12f2250448189e31386370418c852d0e5a22fc4638b2f1606220c1f5874919220e041bf8dd30af632146d289ee9ba71d241bf83810e721cd42f98d9306a211e454743eb93860c64296872d117e204c581854512f2250448185950b4e16942d089df07d615ec2be8dd30e8e375453c87cb151a0d4439b825306670cbc19982dd0245374e4bc894112060dfc642cdd314f10fae2d089df0b4a169c2ca89c3063214b439688bf160625e44a089030e721cd41a88353190a1d1c1f58dd58dae372e63c89e6990b16942d389791282240c6424dc193d6278c4e189ab1b9623545978dc10e920dcc1bc89dd063a342c6e787289b9726ac4bc89411206278c6e5857b0afa37043a4874506e60e041bf837913ba0c746ab893513be36c46e9ca8d1ba30d4435087369b9726ac4f589791282240c4f189c30e721cd4587835106a627746e5874906e60e041bf831d1b9e3074685cd571269307660e8d0a9b9f19ac4f24dcb935637062ca85a11ade277a6dcc34903220ee26b4c97b0032007400d88849a5b1a644f24d0b9b261e9401487d308f235a2642c37f07d729e434f8a8c849f36ac12783eb13b236e44ec8d0b1832235440488ef14912bbe2938a2487d7093c1928dab15de0fac4e689cb0ae636d460c837307020dfc1bc88cf11b22b7c44189d5138e27344e5859b127a25d41828311135237046d643eb95de093c6d5830f07d628ec6da8a2e87d72bbc1878a3b15de0c14187830d1b56093c20a837f07020dcc16a8a2f1a32249c4b2899d137a306446a88cf16ea20b456f87451aae2884271882f0aa6155425283eb023e29e43d48c850ef22104696851495df093c6d58aef139a272c2b98db518320dcc1c0837f06f2235459789d51b772734396852d1b752bbe6d58dcb15dd152645f88bd10262b7c19885490e91372e1278dcb1b553736396872b0a4e19643328a171ac228aa690cd3b1b2617d43d281411a41372e6e38573183223544048b2f11de29146e4c72d0e56149c2968665136e286c6ba8a409b8f28bc1a7880f145136d62b9859b18322dec3a4424f849e27646da8db9861e296a6dac24f1b5627646598a5a9b3305b42cf8a789b1b185432f863099670d3c4078a48849f36ac1278cb3139934d6404881499672bbc1878a3a95df1efc51d4ac58afe1e0c43a47bf869e203c51a424f8a8a0b546d5834f0f7e2b144ba88ff049e2bbc3a488e311c220245978b031026306466b87370662) (ReplayFast.packedGroup 6 0x203c5234d49942626fc3b48d5c96430b2438c480d861e25a4495880d165e371254ac1a507a520361878dc511c622fc59a874506960d346a447438b0a28c2006c211001a1f3c4e9874310192a1e54a82ea8e872754543853d0e8616541bc89c713a60d3c5908311135235b44e485ab139606944e985850c161314705873711ae22b469086f49c171a544e94b2196420d3c39b86a3139d381e5f9872c964323545978a67139d24b634a8ca28f9f00341088b210a7a1f3c4068e068f9f381c3e78595125a0c344de8d6d144216ac70387cf061a26f434288d7115a0de450881a50e86165451785850c161314522895b1c131a8c37a492d9c0e1f3c192892c8f9f0d3c18788f10f9e22fa590c00d1642381e1a78a53061e203c5214e058aee15e46a24e03919e20b42a94e01902e236a6ffc1a50c191ebe3348c4c8b6f1ebc2db4dfd978e292a006c00d13ad37ee5de8df996c603e23edc88d0fb537de45686f4841f00ec01f895903a2083a6e6c09f013a1bea1bfc37f1b571b243a34d5d834a0c741e947879bee028c05387870c252ca60d28539181100360068de314aa284c6e6837916523572006c00d14aa2964108830f1b5623c26fbc0a3014e1842626c1d1189937d6020803d0a2137ce2668df180c221626f7c34507a537b6349862c9bc70c3c1838a109abb0d1c6ae4de191da28a26d5c8bf118a22f456f8c53115a16546d589bf0a8637846b68a229bc326fc18e8543034a1d0c1b9866d061e16542d58a310b0a182c52384c5101e1bec1a282a3079d36ae59d8d7d15262cd4336830f125626844b482d50f1237845278dab094e232c5234de1861e1e246be866d125626844b482d51bc236ae6288d451b56291a6f0c5950b66288c6e8c5371501003600688e3165e373652c8a55061e23c26d5c1d10d4a0bb431780c51b41307e31e871f0a192f3e2bd86a90e692c9e2be88df86a61ce23c8c8370f391dae1a8863b8d561cda127cb550d462f3c55842119b5632cc4f789e3049e1dbc3b5821111be16542d089df13d62c9c31d88bd15be1d1c3c88d4691bf08443a488e3165e373431dc9eb13861cac39483050632237a108c9eb13c6270c1b982110b2a16843a189df164e18ec4628a93183d373e12e87369a170d4439b4c1f964e1e444f38533183e146a3c8c97b0ce21e42593c97b1386196433289e70f2310845938bdf0a4603b4442421186e6270c6e6863b117a2b7c10887448c7727ac3958729060a0c6468589aa84230dfc1c08373075227ac4bc89411206278c1088305063226ac6858729117e231c5978b03110632446e9857b00520d4439b86af13c908461bf838106e61bb41d489eb12f225044f1872b117e231445e8b03161a21846e889ab063a373c36a87a50f521e443fd87bd009618ec108820f04aa0ada31dc9ab03c218ec18080e7126a370c4ef4dcf86fe0e0437683a912f2250448186d10f4a1ea43c887fb0fd2012c0f582b700b6017c6e74dd1920625e439588c711062504597852d192222fc5818dd30af61b446e7cdd11a8937364e18dcf13d5372e1c88dca9b9318840f1863e8d2f0ab434b86f691bf237c4d54dc7906a2a340e78c9c9b771d1c6a3c6cb13cd237e46f89349967001c4ec8d471966296a611cc230bed36066c08c189b6f061444185f699670c3c6594db5832203226d8c4cb08fa1bd26d2c18f029217d26bbc61514a134fe6f081949a1f20241754cbd899a1be25a9c6a90de92c861a78cbc901b314c1a7880c959b0acc37e4a87869e274c69f880d91c21f3e5818b6c8f8b2d7c60c47bf96be0baa3d6c4e50a191bc660c8c230be51a161a78b6c8d03027c68745eb8d5a0fea2f3c34f1832335c39b857b0d5e1e62256c111022605540d443fd86f2314a1f5c3790e91094e25884e0801b03e452a40099bc61592003c00913aa0fac003830d137a0c1451d82d5082a00345178d191b6a30641b988cf1aae20b456f8a210e8a138c34088b0801b00244ea83eb000e28ec186834f05aa003447188e110122c0c4098c1919ae15ec1fe82530f8a0cc21fec00907d62754003800d11c22c0c60c856f14760d3c471880918f60b545a98684801b00244ea83eb049e001c51d830d082a26744b2876b0dda0d3c16a87490e8a0e041bf800d1832235446788d9101220444418a4503a20bbc6d287a507fa215402e8141099e17da006c00913aa0fac1a782d50ade003468188d518f620245a9400d8012093c1f5876f13aa001c18689bd060a15bc3d68a21147615f42bd84150e920dfc1c083730e8a26744b2892707520d3c16a8685095a36c446c8c7b10122dd43d98a8d110607343e782ef1b6e2032003ca3b13aa001c68c8c1911aa20244778a4480130fac00489cd061e1efa004c00906220c3c4d4893d12ea0c1412783eb0ed61bb43b783a90bce00344e585731b6a30641b988cf11b2355c56f88831392149c2f5400d861e23fc4ba8311060a0d3c16a800d11c623844048b2f1606204c60c8cd70e6e15ec378825306620cbc3ce87b50fbe2c82378c9a906e60e041bf8d571a222a1a006c30f0bce0c4449e8975060a1bb43a2800d1832235446c8b2f110617ac3938d770d9627422f5c74906fe0e046c985f30bea1e943e9885503260174267400d8e920dfc1c083730e8a26a449e89750af615f46ab89c90a4e2a1c46a88d916ea)) (q (ReplayFast.packedGroup 6 0x23bc4824e61802e005400988b6806b24740188017002a004c01a82291cc207dc0f0802516aa21ba659c4e31965397629a8e5c9d870a8c38b4eb38812322a659c5ab0a1d243600b8013002a22bc486891c99570df45474bf38b561d22490c3cd123a1cc45e5866b1242326c480490d910a24341e6872d117e2c0c762478f89c6165c28743cd802e005400988af110a0f34185890c879b005c00a8013115e221418888fd0a82247400b8015002622bc659886f0cba2f2c4628a93060a221418789010c2a00c401a831111fa3acc1e6822303c2190420488c711062fcc48c80370066045449b81850ade32ac2fd43cd806600c41e6878e99670c1400b8015002622bc442830f12020c4447e8bf3006200d464d81f7072608a4659865917113ace00b8015002622bc442831111fa24745e588c7110615040098017002a22bc1828885061e240418888fd17e624640198031022a397449b8185122215bc2fa85950b421d3c4984bf38a7e2fca659c3871212246400a8013002e22147618cb29ce300547388eb29d8b2ec445b4ec3802e00540098373072624c45a587471176039c17f81f70d9621ba760c39319353a26744891882cb058c0b287489d7f12ec2334ebd85220b4275dc7610e0a1d6a75cc31d1d6f039c5a84b3981ce14e459c4b098eca2c2275ac1a70c213ace14e82009d630ac41ac8ca29d5f2c0c4134ead81a62d42444c76511113aae0b6881e9d53149400b8015002624444a5852b17e623f23f3c7e703d13a961438ea49d4f06dc0d782e89d4b09ec1db4d5386aa354a751c35505d209541db406980d200cc01885351d430434726851c9d3f129c31e4e718dc639c274ec56f0c193a6e1ac83b69b7b07346de4e998c321df2732c037006219dc7324e978e922c8c2db4e958d762aa2749c3e107f53a4635688771d1f11ec39a4e8d815a048270bc6171cc518ee1af863a959b11dc5664bf38642385a288c72d17e61442745c0370062137c29b844e9033133c2fd436586ca1e0c40c4e898a86385e01980311c2d3a1e34c8ce09d0b12946d7c3df08b9168e2d18dae986f199c61b872886c71e0c40c83629d07150408647db8cd21f6a72ac08f1ca93a0654988c514d939fe45888bc9cfb0a4c1674e7b8cea2d3a73cc38119a139de36385a50e8939d60fa8e73857e0a82738c6e5012939be1a78ce09cdb07cc1c783009cd7133c0c6c18d0bf539a639688ae96130e4c5844e678cee398601880351cc1399626f844e9cc719ac0e88be397c61caa730c2cb0459397e30c861b0ee9397601980310901396e72d8024922b24541754e5b849e21ba72cc115022205cc0d44e57806e00c403682538896094c2274e5581221b9a729c6171239394645888ce9c9f12e42b54e4d82ee06a2725c3190e59312e0e98c4a9c9301c403786b49c8f10342078a7a9c8b20bc721c8d50e6d390626f844c9c7f0fbc2154e3d89c620ba71dc34304ca0dc271cc33d04ca0d0a71bc6f515b21caa140c281036a08e271ac359060e074471947db8c2e1f6c6264dc7899a371c42b4df38e6e1cd41ae835b08ee37ca719cc7b101238c63178e2f8e420ba2716c177034d38ae1ce833a9c5311bc1fd4e278fb618b245ac98f0036006445a4e258ad215b40ad848700e930d61af86af0e6d224630d82d710a1093e35186150cb61b041278745112218f45b98c3511263034017847b166a2c0c4558ab10e6e373437a814b04b6018459685e910b21332448c6c1049e1d1c44887450cb6185435184a71c4a22ac4548c7b165e2c0c558862d15a61cd439b83dd08f6052c12d8e231c5220fc20885051c4d38a623d883507f5389e394899c9c4701047114e258d82093c3a284a700821d1c448816d0cb618543518dcd0dea1e943c2885510863894316888d11ae1cd423b85e90999389625383dd08ea10442d084cc849f1b0432d86150d46238c47088e518f6303458188ad156218b45698b55049e1cd439b8dcd0dee096c0d7847b04f6052c54687a10ffa1f841598a8303a9388e5468e1c91231b0432d86a3050e09f45aa88910ded38862ea86e30ec1387e3b38cd89c3b129c70dc16d14f1386606282d905d5384e027844a9b8b18745454d5d8cd61caa1a5c2110a7a0d2a406c01b003a01121a5c00d04220c941a5880d06d61da41a783731aba37147094d5d864a0d2c406836b001a35741084e17834a045270ac5af16c92036108853d1019384e4de89b7101f0c3c407480d86960d3c1bc880d1bc628444078a0a901b0d2c1a7837906e600341088769101a35763b4878701e6014407987690f0e0d3c26f8e1511aa238c60c87370ade1a443048613126e16540d1819d0e8a1adc38c82c3059201d4203896309fa12f400c80d0901b2034709880f1ab938561868809165e23bc522872b0e5a1964332852b089a29042108a1a9abb35744de4e13860a0c3c1e981a51379384625f86ea8697084429e834a9c1f19c43894e0d8b5e1d126e2c1a5063a0f5c135836f02b6137c3094d4989ba184a406ca0b1aba26da1a5ca59001a0844406830f069637123a1cc7914450d2e2ca830f06f20dcc16a8345069a0d2c4b4892b148e0744335872b117e231459a8b3b161a0bb41098a131a921da40628e0d0e8616bc6288d451b4218bc23e86309c1b137c304480d93422032705c8bf0e552036406830f1b8b) (q (ReplayFast.packedGroup 6 0x1ea276bc8610e82028c05083f718fe144c0698c070edd09760798993179622f4430874109fe02140418087131e178476b825d07ee31fc28684e31b0e15a44c5425d9796231c44188bd15be22fc59a8b2f0cba1854499809711ea18b4318825d13462f4c1278c910d5a00dc36b8edb80c22a3442c8a7902ca1f0a76bc993179622fc59a865d0c2a13f41fb8b5d1345168e2d08933012e23d45e588bf117a231c5978b0315be220c648873517a600dc5a586af0d5a1b5c2d18a8e97671d0427f80870106028c053860b0bc615142ca8ed5117a2b7c45f8b03166a3b5c4bd8bb313453b66318872105d93b5e29589730bca02940518097010a020c47a80870ed235a44d1899b0d4630d43a487370e6a0dcc1a28361079e2b141908e9112ed3b5605280a1010a020c043872b1ad20c2c187898318ba25da62dcc5b13463b5445f8b030ade2e4a76ac8bd15be029c051860b0b2a2c6a769c44d1c7e113a5d9c8bf16062eca767c7691d9d3b463f581e898b7197439587290a4e263c3c38c5b1d9f266c12789a29d9b0b2c38a4ecb8d261a1a764c78d076d3b1e2d087450a1a12a42094dab84fa36aa60fc7350e721aa41a9879895672acc4308c1e9af701442244d1f8926056c03a416789d235ea09fc55b0aa6059c09f8d1e9d8b137c29e86089d5319cc745c1f50c9d3a261a7835f10370e0c40d87989cff0e5c3ad4e718dca39a61ca87589ccf0b2c38e4e658e8e2c8c0b2827f14f1398626f87690c253976017802d0c6918a63148e2e9cb7299c54b8bbc9c9f393c2b4487992e6006c00e801910f1395e0ac80d09ca71d6c4b383029c4b0abc54747ad87ba1eb2009c0131c492036009880c9b1f004c6c7408b8026022a4b5c01312d502260098088808b004c022408d80260232023c013008d33f60098cfc8093004c02448f9802623e203ac01300e9388658188510e6a335c1f0857b198d37de6fb88c49c3716ac3a24cc98cea194a653ce7f0e5124de30e882e9253092413a491d8d462ac248cc5ab15c1243624e8e1a920b0c1418049018b4217ca47ec3590e7d12060e781c7151101a618d8387193500d60098047008a0b54640885e8067072c16b82ec80630e4c013c31b0601005e07782fc802b0e4c70f4013920a009c01a8929060a14940198031002e0054009830b061e0c4445c890111fa120475440359252004c00a8017004e22dc29289370ade247401a873511aa2cbc6ae890100d230e401247c58b8631e2034c0690a4a3992034c017002a004c48c88af129614b447e8e5d01ce0c7403443cd8f8a2ad201ac90d1239009e48e8017002a004c1e68035004e23f418f88af110a21a430b8e630d3222da013c02712092486357835b0e6d009e013892111aa247400b8015002630d445b4921806a0f3448e8017002a004c597892111720c6c45788690cd61cc2490c013002e00544904a8b82f203c2013c013002e00544908026926316ac07c4921924222da492c7010c1d248648e8359124223545df4921879a005c00a8013165e39a2488c6670e6123de3398b4e804f0f3400b8015002600d445c88af123a0c6c434866b0e6222fc59d8b3503a223dc013891105da031c490871f0c5e18c423e8cc892430f3400b8015002600d445c88af123a0c6c434866b0e6222fc729885092230f3400b8015002600d445c88af123a0c6c434866b0e6222fc59a81d10e4218bc486c6991cc121761aa81d305e11e461a382d5119908361ae85790e710256077830280db0fec063879080d70d8406382f0806f16cc5b24035921a005c00a8013006a24c41c982fd05f608344578921117a218403580370eb21d6c0c08e70806f07841c983cd123a00dc0188017002a01b400987650ece025443782011916024c204885c812b395c48c8037006201b40ff80950ec2192c371885d89c2112204ac0d3002e005400981810a2e217404a406b921a00d44988393002e0054009820d115e248445e886105fa034c17d806b0eca1d9c33c891903fe19243b08181012a388442ec5d112221e3c42e406b921a00d44988393002e00540098e61041a22bc49088bf16060bec03589250ce22a2a035c39305f6247403586ed0d4619e40ff82cf194e0f42545c201053a1d62106c929123a005c0098015121a00d44988393193621bc73380250cb6185417d81e1124223145498a8a806b2474730890d079a005c00a8013041a22bc39688c5152600d433b86751cb524261278024841b24a400b8015002621a448e820d004a19a473086a3079a23dc01387311872338445f814b166a2c0c4428c351d22398c43b80610c320ade41d83fa841b005c00a801310d2398448683a9079a2474376820d0cb219c4457886f0e62185445f88c5117a2c0c59d8adf110a23bc731885f0d220e1c17d81e104020adc14e828f12321da426f8718841b08344628e891d8e2422744c90d070e2484494420d8dda398448683a9079a005c00a8013041a22bc762872d10be22fc45e838716062b7c17d888503c20adc744420d961a1bb4730890d07520f3448e8017002a004c763885f070e2d4417d81e1115e19ac49088bf117a2c0c56f888503a20adc106891905463a2c3b480f1033a0f5a15bc91d0cd62c3444688f7004e07447488c3519ae08343d08801056e09fc13e87469d8f24a4762ce61123a0f3439688bf1676) (ReplayFast.packedGroup 6 0xfec1ee81e90c81019e03689a70f0e263c0428083010e267c2968067014207dc4bb866b1ad22b6c0e8861700da269c05380a5189a18bc4cd86910db230123bbc61b035e18ba2f3c39316d102861828319062e25dc760898280cf267c5cc8787131e01b44d3807d1336267c29685e7117e22f44648b3510c21e34050806701a60c0c1b9839d072625fc4c18de512f5028603689a700fa266c05380a10eee2ff45de40678c6e21943c3898f010a020c04380670812108420d89870a261e3c2ca8bdd1315179e296891084bb199c30b8ed480fb1b64412406d94d62f6445f8b3b010e02140418d69133e1e1c4c7809711ea09744b9852d062201f44bb81d10bce1c7c3918e631a560ba4176825f08fa0f8403645e7810e02140418d6900fa25dc4cf825d12e60c444d185e70e421a6473145e791ea025c4cf8087010a020c6b48787131e09744b9831117b222fc58189a3186a335c59a807d12ee3a443ce889103a22cec49982ed10a2031474c407d97b222f456f88c5152622fc5818087010a020c6b48787131e302c4c18933012e23d403e8e7910362ea44d185e718821e925d4c9971816260c05280a118b9206e3c3898f014a02842d28b650e8a265c3638b850ce6266a03ec087010a020c6b4899f04ba25cc3c3898f0a5a2f644638883117a2b7c45f8b031816025c47a897f1346335c61a8ba900fa01fc5918d930af6206a5d4c99f010e02140418d690f0e263c12e89730a5a2f6445f8b03134630d466b88c7110622f456f88c51526302c4c18933012e23d46018ba90d5a0184546885906360e1c64d8997188229e40c385a70f85310636b8747050e31ca5d4c787131e0c442968ba89807267c0438085010635a43c3898f0a5a0c444d18c0b13061a8c5d4cce1068a0294051831b175109762a0899f1816260c05180a104ba30244c34bd9810e02140418d69133e1e1c4c780db12e62f64394872b17cf14942938c03130d2f664cf8c0b1306019432c866b12ee0c845f38bd8987f30c43a34c0b988230fc6054ef984b2097c1de4ef788fe11e42fd4ef58b2a31e2767c257056930fe4cf8c410d6e3b3c5fd88bf160602140418087134635a461f8a829daf185c5f24ecf8cb219ac76b4c41988229ae5358987133e1ddc12e4c5996062ec2535ca6b133d2f9e5f381dc94d71964335865d12ee29ac4cb4c418f0e263c4cf8bfb117a2b7c5e9899f17f622f456f87450f0e263c62c837912fe267c5fd88bf06e631043d383a9010a020c04385950b36262c2b284511d9e0cec1178a9c9d9f0194031837098e7185431f4c6f83fa077c0e04c59933e2b8c5fdc787131e1cac39485250a4e2fea61ec3151ab9306e3538798980b19c438b4be7814a028411681bb04552d76116822b037607723c3c99f014631cc053853d0c161e1c0508083010e31644d38c050bc6264c5ae8c1b13063b3c594899712e62e665cc8be696bb14f463980a3014e182c62c80870106269c60285e3132616545ae84090a3210844cb8c6f19161cac0f088bd15be2b443a44b5d9dea266c29e80a71326268c0508447089a0fdc32c8c3d16ba1caa77ac53d18e6028c053860b18b2269c4c985950efe299a62cc9a3014e14f43c380a1010a020c04387630ece266c4c18c591dea113c32c872b117e2c0c6b48a8513253bd63c38767130631643b1899b07ee396c4c94ef3828a0ee2778c5790aee2a32777c7491ddb05ac2874eeb8a86182a712c2a91c493ba635582af0ded3b9e1b98c549dcb06fc1a14eb18d2a3ac2771c31b19352c5e4308adf162d3b861bd86d70e8d3b7e1a487369dbb127425586f48f0f1ddc3c34c05814e028c602860a9daf2d3c4bb4c058b7209744c34bfb97f60c5c60289869dab1a4c5f2421d8606087417e4df18d721a4c5b94d2b8e5232be54b863098ff1a643174c659be2133a62dc857099d222e351888a96bb22fc59a8b5c98673abc1dc4c13826615aa5d9c0a501462e6a5d3c3d7071a0dba559c3870675168e2718d2b17e5097612e89970b4614ac2938973131e1e1c4c98865176619646198977014a0284544c1f7063e08aa42dc2d7174d168e12e89970b46196476a88bd15be265c338899b10ca216c07c45a384ba219442d8993132e24cc05380a50142025c47a844d089e10241f783f70b461cb445f88bd166a2b7c430850d0a261c7c27384e501a61d143a486b706e60a2c0b5830303ee25dc335862d0c621a440e387170ef2266c3638a7890b7029c05185950b42182c4c745a3814a028c05080850106021c1828be712e6044c08a80bb10b607f46b4822b061e25da12eca891326097462d856f131e168c4d14a898a4e263c62d89928ee31614305425d9326316c4c785a11326316c4c78527179622f443088c5152622fc59d8b35165e021c041865d0c2a028c050808504ba25cc3b88a89018635a460980d302260c140198ab318fe0fdc31881d1063e25da609cc5b131e149c5e588bd10c222fc59a865d0c2a029c052851318c231fc35b86c107ee304c4cd4a899266028c0508097010a020c47a8087021a13f406983f70a1e35a44d1862d0c62139c2728c910d5e1ab40e58a888ee3185476b863112f6070c31b874109fe029405081d112ee319433b899b0ee22d541908cae9567218456f8933012e23d428685130c822acc27384e505121b545a5877d02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x13c6448d1a9c2f0c144a189ef13d635a448e8291071e346c0278bd5045627a44f289ed0cea3a225eac67717a921ee4f5872910f62d3e78089e8901b0384406487b969e0a7c73d89df13d61ca432c872d1dfa35a443d8e169dfb27ac0c1817f0a3a3bf429d89aa9dfb0c5c1c889dc9b9726ac18b8dcb13b939ee4f58729169e39ec77e8f018cce279277ec94313de0dcc35b89e71dfa278c3a388e116060a7c4f486db1ad2060c0ba89e513da2e4c2b7853d09be182a77ec9ed13d6250c4f783730d6e16843a588e116060a7c4f28667172627a42b785730db627846b4818302f615a25a7c9eb0e5a1ca470b865913d63bf45a74b1393c22c4c4674efd8cb2193c1c88f05123939ee5b789ea9c2f279c5b7cbcb13c92d3e5a78d1a928727ac03287550ea6250c2e385d5096624d45b78e170e521964723871314c5385e4f28065128617444f088bf0b8e278c6c7cb031b1e1a644f64b6f80ca250c2e889e10b8e278c3488b6f117e2c0c6c7ccbf13d92dbe4f58065128617542e389350eaa1ca477e89e48fcb07540f487e50fb9212611b884892870e9470b406593da363c4f4839d074a0e4c1d189db1ad2277403286e31e0a2dbc4f5872b1cf6346a032c39313ba0e8c1d28d69073a276c6c789e913da27ac4f38a631286224c45f8a6d1e021ca468d83170a4a26ac269804f13ca18543518edf11aa31ec0324f0b881230824a1c9e91606250c76f4f09984e27a2781c1a50c212dbe45f8b0316dd363e6c783a5074635a478189eb1e0a3c1e4f3865d13c93c1632c86029e073c0c4f24e8d8ab2154c0b48e8c9e071d5c3b289dd0ec627b41ce89db06923434780c9eb0e561ca418b8525126a35b44d54eff8dbe1d5a77ec9eb0cb2197472389e69df717042e28d6881d703ac0444ed583361842110c0630442014206ec0dd01113b2e12789e89d830604754c18305f93a660f98b689d13093c4f34e73845e1a22736cc4f16f63b7a731cadf189d305e60b8b929c97182430684d302ea35a2723c1830c9e193425e891c9c6327a435d89ee9c5306ec73981de9c3b07fc3274e17874635a26e3cb7b07d5363e37086df074a35a26b8c29b074a23426b3ce510e69354e4fc81d11389349e2b6856502a604d264fc44507e610aa63ec0bf02693176031875b17ba1d5a626c06300322032625c6e70ec1302e30a8c7c980b27a435c89e6980710c421b84949703121c2334483895e120c27041ab83e60bea0aac1a9035605545c0415982b20dc25fec29f0dcd2fee031801b003a006445b4be7883a146a5eec17f153d2f66027822c97ab013c1154bc1853a23425d9c0ef0a39234603188d0975702fc1814b0b86b22c2a3e7c2030f9d00363a0800c97531a746254ba780c6053c03a4b99813e371a5a1cd3b1a4d2c2e1b08e888697080c1a547cf8e821f3a240c02d09012b960208e46800f1d040034adb807e359a55cc30f1cc52a2e48f8d7094d7185c7654791860e1e424d3c3071aa5268e2958e4a91a7197c469499f8c3a2f524cdc6dd1d51243604f890c932f010470e4993863639b24c7c3df1c5112c622584b1089d261e031801b0032007443748b980c6006c00c801d1171260e301897a92ff02fc545497b80c6006400e801b11f125de0c0830292e727540fb8a4c92670334060491d80c62d0a468c01b1b1d018e03189928f0f22f43608b0a814f0e7417d40a5951a2432051c34f1229025e2d28b64810f235459780da810b0d3c39b408391a21caa036c88d11ae2e4a033c5270f1d019631683f70d722ae42234063812e267c03389730f0e021404180871346247437686a30ee635a403183050642385c4bb4063812e1e1c48e86ed0ee6268c351806d134e02940518063071a0f3c1a288d1010e02140418d69123a029c4cf8787131e1ca45f38a6680c7025c3c3891d0dda1dcc03689a7014a028c032806306de0e4c1e7491d9336268c03689a7012e1d944c1899f014e2fec45f8b03010a020c0438bb11ad124462a084fc814f267c0368bc1134d025e4cf80a70cb2199c04b40a7933e268c34c80850106021c6b480a713060d644688bfa91fb0d6471a8e42814f01b44d38087010a020c6b48bab1346019c4b988fd064225dc0538e0a91fb0294051806500c62e9c1ec40a796762c0c34c806d134e23bc053873691eb07bc17d4865966a2cec718409795ca266a033c787131e019c4cb8097111a23144cf881b8a5a2f2a13ec3b9077a09f415a40a1871a1d6204bc9a3012e266c03689a70f0e263c0428083010e1a644cf8d690a5a0c447378ce112fe0d141ac89830eca2eca04bc067132e18544d186a30cb618b448e8787131e1bb44998097010a020c043899f1ad214b440d8bcb182a074c3b988c5118e0ea44568883014236c4265847b0d8a1b0c2fd86fd030e327a40dc067132e1e1c4c789a30a5a196c39488bf16061a8c0428083010e35a440d88fd0af6028240dc787131e021c04280831ad2268c03389970a5a196c39488bf16061a8c30a862d00da269c4c180a108f6251c39f80a792fe0d145d940a18f0e263c4d18067132e14b432d8729117e2c0c66b8c35118a2a4c30a86a30c5a025c47a80611076028431e83dd07f502864d186a300ce265c60a8787131e14b432d8729117e2c0c66b88f5012e30d4030883b0f321f9448e81cb118a2a4c30a862d0d8a) (ReplayFast.packedGroup 6 0x3e0e52a8a5d14b237ec5234f8184ae2b127bfc7350dea3df623b8ac4921324244364f7b82fe05e41a14f038ed23c0a7bcc65d18e62b743954f778d2a1ae430e86610c7a1a243d388929eeb0794367c6cf0c7d3d0600d8f409a931da46a44f738d462f927b8c2bf1edf0e3c1eb4ddf9c9e377a7b6c6671ed70c2c62b8a848c0f137c3034f6989c6165c293850c9a83146c28e842901ca31321c2c8210709046e08d8d409e5f10847974f6798f22b0c2eb85d518992f8e25e8d0084cb05f41a18be304ca090a700c1ff06063d3428c8d0499b30d3c0428e010661148607385390a4233643ab83a5153d1f263e481209bb314942968dd89ec73d8c1a14f6581ce0c741804f63852a0c0a7b0c53317cd3d7e400827c9ebb07cc1814f5b83961dd27acc1f306013bf63718efc9eaf07dc55e4f55874a3d4e07183009ea303bc7954f4d812a0c0c4a38f2b1e9a011204ac3a501293d0e1ac83b89e7f3cfc7a14f4f9782194a7a6c4270cad3d2e1c3833c9e9307dc18d86731e8f2f747714f4585221c627a1c18309820a7c7a0c019003a229279fc4c103060a7c00d4f3d8e361c4c13682cc9e771f7c3ce4f398bae03bc32585229d933b2446d4f378562328a45dc01d0032006c45d4f358ee61d6a168c22b045209a41684f33960632fa798c64f03fe260a797c6750ca13cb61d182fa9e571b8c3728c4c8c0b1dcc3ab410b8222042c0a681a90c0a1d5a794c39d0ec13c9e14782ce81671b4c0594f25863a2d42791cc750eb21b7c6264b29809e2ca2778c09300ea307416986b104e93076388870b04e909661ac882911aa238c74d83b915062e3c12c8e65028a307274ec359105223541dc8b8f030a3a725a0c3b716820ba2716c6131c5a1822702c1f70bcd307e1d1887a912b19b471b476b8d9622545e34549917e2c0c1a782d50a9230621c0c8bf117a2c0c56f837f1de20e043638e0c87030e043b58e050f4a307a778c8bd15be0dfc45f8b030ed61d2459185b10f4a29e47788c1e9ca7394c17d4f218cfe154a78fc3a300353c7637287589e371c3c3064f198732006a78bc36906ce01d278ac617177e1a646244e53863a24ec3b38e529e270e1c17d4f119e22273c3328a409e23197433589d09a3f291c33589d680c7018c68f4d7b80c635ea009c0630025006e031801a8033018c00c401d80c6007268bc0631a2d323e0318c8e9557018c555405180c6014254fc063153d01d603180749e1f097c1b14f0d85d20bb4318814708fa1e72782c65d03a62ac412f82e89e0319c436d8efd883e194277dc06311a2006400e801b00921942744c6d900fa193420f891c9cf7185432e862c98030c7c6004e4b80c616342c580749c8f0c2c5364c7f8c2e31fa70cc26f03b9385e57b85c30a6203b407787610a3612fc6268c7d05320d0c0a881369b970c7c6ab4dbb86123862341c063003a1a0a5dcc0630ba2174c5dc4da380c6368c2eb85d50031368e03185d70baa006c68b88ae99ff1d645e0830299cf2fcc2958ace8fab1ecc3ea49258dfe2492641c063003a320a5eec06305fe194c5ee864e8d671acc37a4ad7897615b456b856519bf054c4064c7d873e0cec14c876097c7060c66f4b4980c6163c2c88074964b1d2c6078c729627199c5f14afd80c6006c00c801d10bd2af633a8abc928f03b4181487b8dca1d82406c17918f9168e4a189ef0b4622f456f83730e9216544068abb13ce21ec4f08bf30b36277c4f1842919cd21ee4a189ef06e6168c45e8adf13da1d1c35d89e91576279c3a485950d6e203445f8b0313ca2e4c2b78565096e3402412c69513d120362d188bd15be250c4f78373101a277c5f989e110f6278c4a3858515fa1d1c0bd891d15761aec4f3882513d12bf62b485a3117a2b7c4a189ef06e62bf24a3c5a3117a2b7c4a18ee713dd23ce095834090f7168c45e8adf128623cc4f7480d90f635a40c1817f0a46108440689e690f7168c45e8adf128627bc1b9829f0536368c6dd480d928627bc2d188bd15be2d222d1c9eb10f614942d1872b0cb220344d5852d0a56385c4f189df164a0a7c4f28b470cba279a406c94713d621ec2d1872b0cb21494589880d1e0d2e2e1488716964b35a477d817f0a3920360318b4715022c9414f818310192c4e4a389eb10f6168c39586590a4a24d44f28a671aba19744f489c313ce137c027899b089e35a427d817f02ea04324a3c9eb10f6168c39586590a4a251c5f3893509a627946ae865d1386279c027841f0899251e4f5887b0b461cac32c852509823454723804f13ce19944e145a380c6372c04989430b4627ac68d8e1713560c1429289ef1716013c49a84d313ca27b44a38b13083e279c12789e90cee113c27d8407022a04440d082f900ea0b1c1154b1392861134223867709ea1db4725494793ca27ac2ca84bd1a2a111c33b83f71bf627a22d1c38713b627ac6e58e1713560c14292894313de0dcc5c589df126a069426989e513da251c25e85a305f233fa4a3c6110c161da42b7858513d22c4c4a345a3928627bc1b985950b7613043a489e10cae238427189e71606213c30a824f0b4627a4730856f0e720ca42aa4cff89a60694087811305fe033427d84f9009e11143058e610cf233fc0fe808c9717039c5c54e178a4a14b429589e313be17045f34dcb93d6372c182852513d6385c0bf81750226)) (q (ReplayFast.packedGroup 6 0x346c395496b93fe27ac16a8330920f27cc00689de8003000447d44238d2a27f21f8c69514ad0e9e16a8bfe85632b1c483410b95762832032c10b00ca377c099829b0aca0ac432c83a6878b252c39443a78b2a0dcc1fb8399073a0e9c2dd8f41003a3e3a1d3c3f7074e100c4b543a78b2a0dcc2e5891d189a0f1417f429b972a0fc4046410b80ca042c14d8423074d0f161828338874f0ac41fb838f074e16541e285bb1fa50f161d382b1078a0dcc1fb8e869e33354c4ed4e878cb23f0c7dd43c5871e3a1c78c43a7874e10fc2b28b95095e0f121d3c38f05620dcc1fb86591fbe0e9c7ddcbc516c63eb47dd88e318f62cbc6f687290bba18b452f4fdf98f20fdc32c8fc39f5a3ec433a82109f6327e44f989ff13ee27f42d08dfa8847108c14d810b056201941b983f70cb20e3c7d885950b763d0400e80191f1f2fec43686170d323e3a7d8c29b1f62108e14d810b056201941b983f7071e108c21f8fc29d0f14941c785cb0a6a007400c8afd17f635a443c886d0d060d3c1888e869f8716543388f19178a19647d68b630e92238c59787290cee3ed449a4f198b96007400c8cfc88470ac41b983f70cb2108c7d68671178a2d8c2d186771f69108e1c783a7887e147428d8c4d01da108c024429b82160ac41b983a7053e0a6c7ef85951e3210bc1fb86591f06195c5e28fc29e33042c1fb86710cb20dcc78c42b181220ac27efc093172a15927eece5b13c93f3e05f80f091d7231446b87291dbe2842085c06506e60fdc32c8ddf022e05ec08585d10746007400c8afd17f621b434c86170c5a221c40885a3006a23aa085cddf00ca15945ca848509760fc42578093096e0234124843f088202fc09480750eae3f6c0bd8fa70726181430581a702160bcc7e74fdb8e2219dc3b281db06d609d27ecc1db04e93f5e00c80249fab23843a44fd39e82007400c868310da37ec0124f9f808a22bc023886d004a0bfc1828e5a86730ce47e3874911c62cbc3958f9e9fa3292452b8bbd14b53e9e05e8fa69f9f0c7c32b86789f9b02fc0788fa7022937b65238ded14a93f2e2ee87369f93093c5294f198cee3c627e3cc8714b93c665b18bc51a363e7439588bf117a2cd459d8adf0e8e3ea45cf821f940227b450988ed13ad019610f806505623c627e1c5dd1f4a1d2447188e118f62c0c31687371f6f282c1ac89e49f4b29244f78a57142a321c53a8a849f4731ec5cf421f80ca0ac410f801a8563060c0bd8fc2848b0ac4505421f811e0a6c14b843f0382070c00f8065172a349c7e3824506e60fdc32c8ddf026a3e9c0a6806f03be087c67285951f4616e47db4fa396c62f147d187491f4a238c4a98c7b0c613e8e51f8fa30a5a27027e3c29f085e34127dec5dd1f7a291a7e2c73713f20d3c4f24fa39492185c7d1424580ca09127e1cb950acd3f0612081c09f7f0e7c1d0801a9f7b1a4c52a4c3d939230f45024fbb8e921d1c69b86c11f0d3ee63e789ea9e3f1da438c4b6396c6296a19cc887111a2b7c46287490e56296a122c3a51e3d01961fb833900ca10fc217843b0122024c1d3801f06e6196472781351f4e01bc0a682450b4631bc5e28fbb0b9616ec7dc4fbb978a007c28d860b1f733eb45b18fb503de0c6c6728fb781e20bfa7dac007140227147d989f898df19d46374fb18ed23b127d3c14f026936e61088a0080cb0ce40498091003e0fdc2e885651c9e12dc25d84af022e04d4037814f029a10fc220851b0c1601943ab8be11b7218127d0ca47177a29526dccbc5048a0dcc32c86770eca077c0e082f91d0624ec6dc8a59148e3e844eb4db99f5e209c45f8fa713aa27fc51d89bd1422378c6dc4faf966a204c5cf89f91f570b5447543c58c120f143054ef1946e27ec50689e71bca26e2302c3930c092e2621f84fb885e146a19ccb890cee393c7788b89073a172c2dd84b3098204ac19c838709f53e7e5228b9f14b113ee04983f70cb23e7c220867109f63eba778cb891c9e0cdc1ce812b06720dcc1fb86590aca118425d84af087e110433886771f6218243b48ef103862f147ce8b631a362f147d54fb38d322ae27d8c07507ee3d8427d83871f5f3eb404883730ede06a438c826903820be4741893b16c63e9c45f88bd166a2b7c7d78abb149d3ebe3a38b9f1f512d8e5228a4d14b22aec5b18b9e9f5b296c52e8aef0e522a5c6434fab8e5622fc45e8b3515be18c47d487469f4b2f147d28fa91a5636727d4c6cb14813e9e68d87309f4b1d1c4718c7b165e18c43948a449f3b3e7452e4fa394b634ac5244fa183a234aa7cfc2cd0ede1c627ceca5b13b2292467b8ab913dd3e6e52e8a230b4228f27c4cf8914353e1e51b85a1143934de52b8a1f0b4228e25e2c6171a6d2e267278339066e2e2425b8461025601d425d8f8717893e6651085a114753e5e4e98a4314a627a47c8c61715712e26727833702560ce41ce83f70aca16542e585bb080e01d47c183730b2a19642ee8f9117122f1633c81d904ea086c0e04b898bba16541b9865917122f140e18aef0e92238c63d86351f1b297c5224aef947e2bbc52d4b899f2e070c7c68c870c6a29145c487489f2f09d41518f8d190e1d247cac8e5115a3e4e35d86f69f23295c52186171f1f1d245b1862c9f1b221c4468adf118a1ca46298a5a9f1709745234f898b4228d27c3cbc50376195a7c2c6171a55) (q (ReplayFast.packedGroup 6 0x29645e88a44853737ec19c80650cb20a6c2ca8d83182622bc43789051f3e317c4524f9f86720a6c6c18c1301160fdc32c85cd0b7a3fa2242c5650ad212140958074920b011402389049bf719c46fd4f859f0a25bc34c90049bf70ce40328ddf026204cc7cf90371bf53e567ca80f8a07312f42608656a06f377c095840700ea08fc19d826f03fa40d26fdc3f7053616546fd4f9f87ee2d8c2e8842f1f3e006c37288f89f833f040fd801a9bf722bc43680251bf6229281ac23f0381312634a8c4916d93ffe457888510da3ffc4345005a00a275a819ca4713ae3e444f650318f4e1a22817c35916d940b634c8a0aa05707e4150502996063f2a811ca5913ae293c50986cb2045409e52289cf14163ea48115025803607e47e04f378d723cda7e0cfc10035408e18a8d649f9f3f3c0784909811602340448908a04307fc17d4dd5903a37546ef4dc79b8e2c3a7d1cfeb1f46276a80fc0e31899407617d81050605406e4688c4d060140464fe800d13d13e0634a8b6d184e1aec37b86f5029611dc7c04ffb817e01127e7c1811f9d3f6e7cc8a5a9f9f05e42b34fb1808a011c0134fad93de0c2c50a4fa58ad215ac2e88b949f470d644f8421b84360f3a79dc1f90605341669d898c92f73cec0ea4245848a273a47cc97b1a0a23e2543ca870e5502ee05d80449aef0764111490980322422622ca491aee3112484cbfb130e006c4848f409b5b07640e047119d06044419081a88dd304bc04443cb8d46021219cc71100ca13d437483cb067216fc2dd85b9172a15ac5c4cc6f1fb50ce61fb8fcf079616547c184f51f7a19642798ddf085e19d45e28fa306723eb47d88f8d126a18b453a8084867305f455b85cb189a02fc02281ed0b2a3e0c6d68b69060a0ce47d243cb9f9e13d41fb8659171215942b4843f087619d422883cb1f462f147de8fad1f1a2e34316888715421a1a7e7c4f507ee19645b18ddf0ba616f42e68c6f1fd13e8e5e28fc5148a29647dc8fa311a93f167de8729117e2cd45818fa10c5a3f12637c1f305f60c0c18f8fce8dd31c44217843f0cf201941fb86592036377c80e817d1ff640442dd86e903fe3f1c32b880d017e0a640378c6f00893fee5618ffb101a02fc037804503be341c682501d887610bc21f83f70cb2146c80883cb9f6a182c3b681a30795406e1fb8b630b7a3fd47f486e51bb52d8e3b090150ac90ce619c8b62a033093c5075017810a278a80ac4bb17290f2e40683cb05f940467d682111f61403e0ce8e60866b0d3c19a4ed79a36359260eca971b1920762b2856b02fa3e9a388c71100ca196460e8ed7087e10ec338867707ee403c2ca9011148a29645268b9f0d962072808c5850b7e16ec8078595080e40443b48e61034601d459086b717821d144718b2f0e560c14180880d1bbd40461fb9010a027069473050119a360ce619c872b201a22fc45e8b3515be2e7c6f38744a01f2f147ce4fc783fe0c0a76bcc1d0e22019432c843f085e19c433b8bc50b2a0fdc7ce8ed71f8e08444ff4ed79f3a3b5c6d6c5cb0b9e147c4ab8c4d1b5a33f27e3c3050e5622fc45e8b3515be1d147e38fa897a32f445cf500b91ae2efa7e3c6cb173e293a60ec711183a19c433b8fc70ed216147da4fc7978a402a036ca4914ba01b47e3500b885e10fc1fb86590a363b5c7d64fb5887e10ec3044ed79dae08447da89fe983b402c2c285650ad22e5424284af087e19dc04880931d8a182c0a6836b00ea04d400f81db04923072806c9f906f2282a805c671178a19dc217843f0e220fdc32c851b1f5a2d8c7da8ed6a013203410e500794020de45094b6393fe28441bc8b62a00b07444f6500385861c627f4c5d10ba63fa2800c01902693f9e2de87630b0a1822388c0651d76174c2e8871111121b845e088ea9fb72344475cc4d06051c460328ebb0b7a19c421f842f1fea19dc5e283f70cb21c445238a5913ae27b40e88ff08e23019475d85d10b7a174c21f842f1fea0fdc32c8fe700ca196421f842f1fea0fdc75d85bd09ea377c08b84070dc21d6438888eb011602fc094830300ea0a547ed48eb9b5a07e418282a1045e23ac49a8f8d173e1a6444688c511ae1cac04289fe91d723ac4fc8a4513ca0b547f587291b2e0cd2475c699173e223446288eb0e5227fa7ffc1d11f093ff65c98f44971b1aec5c64fdf948a185c7ef4c459492295c6228a5c9ff731e456185cb1899019627a80649fc3060c7f04ff98b9a3fd454f87569fef2f147e94ff58b9a146a483c90714493fce4ff8c1913d516262c4807488473c2421187349e1330647844c07834a301a758c9d514a627ac7588a109fe3291c51e8a230a4e34aa7f6cfed00493fbe0bf817b018202227f6c94b186d3fae1a7834913b93d164fc8b0f14153c6614f8f449daf24d410889f9140227fc78c86991dad3fa65fd8fe7977229ce00e801b003221b44a5869914e625ba7f2c65717893f4e7de8fdf1fa622fc3948a5f0c5a223446b87351fc728f42938a229fa73ef47e94fe1812205ec5ca856c9fbf291452c888b14a53f4e59a8b030e6a37b27e4c15302f604d27e1ca4514b629647e48a4c9f77303c55d429b95220a6c2b24fb993fe2964529868513d53e3e16a8cd88dd31ba44bd4e8793fe296c7dc89d497ff27fc52989eb05aa1a5466c4add95ba37123e7ca0114ba275c3e789ec958f) (ReplayFast.packedGroup 6 0x292452886150cee3e7240cc799151a1e9442b8189103142362598494871704ac2b584b9071536460c18d9087170e2c19e48f391e604ac14bc2970679422e16a88b0a11308f419d48b5803a22d2083c677020d421e18d88f512ae3ec2842c34706160eda841c9f305aa277a83dc09f013617ea831c14504f9408e3578be504b61cda7ccc9db07d627727afc359171e0df45628081028a3d7a755cba914ea30d2685c57b0d5a1cd2253c6af1a1510be04684668217215c83d41078216275452286590a8a29647558595020e0ea421789ff20460842217c5451d5616542538a4c820f151432c8eab0b2a29343658dfb1126418c2178f990812041a755ca4d0d9626744938d4d0e8a303c21744a78d9618541928dfb149a26744b2889311c210bc7ba8abb094e3aaa840c1650bed2fa60308a8d10b22fa283fc6d5081e18f25f4ca79099e2fa21c5c3890716162283ec39b0732162283dca79099e06242fb50799d72276a83bc8bf118a22f45818e8f15262b7c4908c4120e13ffe2ca8fff1f35320e00c8c82a0eb126c31e507390aa133a77bc8c7110622fc59a81910a5a3bdc2fd84751cf539ae42a8e6aa0e316942d38a79151a41be2be835d0e7141b623f862c9de723243c688bf16060d7477987389d1f2c0c59a86ad1d1e39ea608c041007e1902032c65907ee3044032506b894636ba6a6c74511c21e9c58188e318f6305c63f8b9f177e2a9c23d825b029612846a68dae9b1722fc46288bd166a2c0c5498adf18fe2e7c5c98bbf133e310455d825b08f6052c711483f9b160f94208845d108e20fa834c4a70a160f9e1f38410a0cf1da4303c1a50c0d41960b8814d034d3ece26f85370c112b4e140868e8217196408583a915a625a44d08a4f148e275c6f389ed061e1cac6b28f79118a22f40f28a9315be3ecc4cf4ad382160ea432c8ad2a0471da476bc5851d892b4e5e28ed7178a151436590230d322b4c44988bf11c2418c4cf87290e8a14144e48ab913bd2b4e59a8b030f4e2e7c63f8ad317262efc553847b04b6052c4c7883310760db4030807b1b5d418e365889311c2267c3a284090b2a3ffa830c699166a2c0c5d48b9f18fe2e4c5df847b02960b8c7108ac4a0471b2c4c88959139e2794187872b1aca231445e8a9315be267c7ba8fb39576129c0b6834b103d3b5e4e889e71f662902306c3870c192a760e88c7e82172f1432c854502162b1c45f88c5166a1e9c5498ed71342293c52390071426275c8118de713da2f1c4cf9005064a0dec5d48ab9094e265c318869b0fea211c1ee828108ba2a7276bc659158e231454988bf1606417c365899f1dae10242ca8fff0b2a041c6fd8f889fff14cc28d4dfb8f4e2c0c5c98fff154d041e57a84df0a7a16147628dfb0e1605c40a6829b034e111c08384fca0bf279c5068bb11481417682388bea0b72284472505981be011282bc61f0c7922ae76e84a7115630344cf50558a4610e428e505385661bea828c34f05aa0cba827c30f063226aa826c47f1589412e78b8f4aa0932e343a34fcf86060bec18e8fce84cf0d9c133833aa08f1e9c343504596062a0a821c12b06e141061fa808aa07f174477f503d8dbe1c6281dc343054204c400d4b7d96fa1d1a81bc5690aca04ac2318074a04f308452a4fff8ade11442b24fa5860a0bea53fc1331f4a2a42306c22f0675004e71c80130679110e30784430c191a0e53f808c8b13006434145878b0e16227fbc4650039042e68d8ac7117a2cbc56f810a89f72c5c545410b82161d1c6a38abb132a257448f8259149d123e6618274887f09bc1b8442f933e293214dc4f505350ce6508835913d509d613a820080db1d9c3a7406585361614277856f07ee1964036842f1fea3fdc0368065204e3aea036c29b0b0a13bc813856f07ee1964036842f178a146c7e9406d80da409c14d84ef09f501b6201848f05361614725856f00ca0fdc32c83390cee2f140368e39026610fc11f833b068a229481e8ac71f1222fc59a903a891f100c14d85851c96123c03283f70cb20ce433b8f17067a0cec099823f1ffe252c45750359e2e0cfa13ac29504e9409e201829b00ca0ce47f3c55f1f4b38e47254f9fa05e282a78dc23d00e9086e18d821b16d130761658c1c9bf73c6c3054c5f86460bf260ec31b079d09d61478274910b07cc150429b88060a6a437c2610675121625984c10e3107b615f81ec887f22bc442886d10de21a456381d1183907b60f682a08537317c33b843f067212146c1856b025637ec14d80650cb23e945e28f9d0b2a0fdc1a28f9f204e40f45e88a589f3f360c2b5812b06ce3e7a242cc5f1bf610fc19c829b178a01941fb86590aca121433b8451047e0cec13783671f3a40dc5638fe703c240d281ecac7117e2cd45e2902720772e7c8028630a06f27ac52c8a11148a29343658aa49fcf2f147ce88bf118a2cd45498bc71b5b293c5cf8a4098bf37ec21f83390536019432c8c5f1b0615ac0958dac9f072e345704dad8b2a0fdc7c18dad1f960d147d2c33b047e3e7e20380749b5b23544678c7b15be352c6434c5f890a08fc33c81ef1b5910fe62f83390536019432c843f085e10ec7fa8f9f1fce3e9409583f71fd21b84120833b20060dc415e902aa0071b843b290029f3f01945b14c5f86723e940988dfb00ca19e421f842f1fea2d8c2e88b88914b)))) (q (q (ReplayFast.packedGroup 6 0x292452e86a314a224bc4d286590a8a2cd46228065163d095e32c8fad0e5506360138a4914a222fc59a8a5d020e295c58f8659188a1794351892f134a15144f7806583a62c0c39b873506c211ec5624027820e3f0c32c8065004e290c52086c1031a3e2452f8c60831b01940138a35179e041c7e186790cb227940c687290a4a0e244a9418d948e290c52086c112b2264448d83a90406196445f88c5117a2c0c4568adf0c76335c3a28e770b4e06346d58ba2831b0204340880120a5009e03281071f861964013818d04ae1ca419b824f2126149c51e4337946e149c50e4257917e22f412b8b0315be218412786a3132a247c51b89e71f0e28743a287491cee1cd466b8c350a4e1b242bd8799151620f40b5850f0a2613942094257949e3e6c3c3418d9332248c4b08a55149628e469b8a1f0c2a149c39488bf118a22f44638b2f16063a3c5498adf11063244811907f18823b6a013c10700ca2f3c7e186790cb2063419b80270e52095c12782e5947a14b44df4257946e14b44dc40278cb213fc0c6877f04ae1854360824f147a26fc4f685a50b4e0c4429680db1ef222fc46288bd118e2a4c56f87c711962cd44d0896904061d1c14380270f521e54420804d082241a407f83dd10a20b943184337820e19e47e18bcf00ca063432c853b1b4e0cdc6b680e70b96173c4c98bfa866f093c51b83370e52376407385cb0b9e264c4c3418d8cb228e44f4857f031a26ec7c180da8aff14ec1c4c04f1ada039c60481770b96147c4c980190832006c0244257949e28dc4dc86a30b4a169c2968729186e22fc46285e90af615f458188ad0dfa1bd439b827f04ae2a2a0c6c9991246258452a8a4b147226ec30a85a50b4e14b440d88bf118a22f44638b031d1e2a4c56f8883204631043d288550f32133c2be818c814b093c51c4065820e19642a285e500ca246c4c88a431482291c36080a507121d12052c065020e19e47e18bcf014a291c5208a431322246c2f286590a8a279443989b7062215fc3954873948e1b044c8891b0bca19642a28873071323841c488e490e70c840278543034a044c2ca874706e6038c2c2860b09a6406c6378af48aff22fc4628389960622b47c040a58a6e16e45208a430d8219644f28b39136e0c4439588bd15be1d1c1b9851b08320c6c4ab88f5121101962f28bcf020e3f0c33c86590a8a01944ca891f1496293c35180a513ce2e343a288e111ca2c0c45687350e6e30d40a58f7e866f1dfc52540a5949e292c2f283a9040619642a285951566287405287290e561494295858513720c140d2804f0226182c26980e315ea3f344c38b89066e0e22052ca1d0b6a16cc351891f12ba265445f88c5117a2c0c4568adf0e6a1cdc0a580a50d921e943fd88730afe017c5664ab38cb22acc39589e706222ce44dc4ab3949e292c351891f12ba265432c88bf118a22f458188ad15be1cd439b8b8d014b052c37b86f50e8e095c6d5847701490e2615f81a5009e04541e783891f4d01965e781071f8619e432c8615195629543608ab31a9a1ca43958525060a362c849852b137e0694027811301c61d144718c7b181a01944658b55081207842238b6909a60e3c6264d8b967226fc18889ec9a9b1e1c52a402786e6078406980269567041c6558a55179e3f0c33c86590b2a161429e8ab30e560c144f68311137e06940278b390226182c07184d3189a2bd41c78c6e95673a7429e85850c2a22fc4628b35152601945aa84fd03c22bd40a78ba71b0e0b1419081a5009e088c089826304de2acc4064cab8c2a041c7e186590a8a093c4cc892319562e343a288e3181a353431e4cab849e185432c859519561ca43958b8d1b16424c28285010c7a224c581885113d20b7c7e54e9d8a7a161420384d909fa182c57a81a51b0d362e4f483111ade26ea655c24f1246266432c8d8a979f041c7e186591d3a32ac5218a4114161b045e78d651dd30c2c4f24bcf8d8228d452389591322246c5e78e4713c92f3e45f88c5117a2c0c4568adf1dd21d1c1bd8bcf20e132ae32c8cab1496293c5068a371ebe3dac3958fff8616279a7b5c6a3117e22f45818adf12421cd43a28e770e9215ec2be86c906fa2a2a7afca37149e247c4ae89950b2a3e1c7af8dd90e513d7e35188bf118a2c0c45689210e6a17a42bd86f50d9241c2655ccab14aa284c36089ed1c8e231445e8a9315be232c2048fff0e8932ae32c824f1332248c4b08a0f147227a4185872b117e231445e8b2f20ee2c0c7478a9315be09645b2892119ae31046554e9d820e1db47e186790cb23a742ca8f6b0cb23d7c5218a0b213227927afc5e5040619642a28f5f14aa284c4f690998d820c2c6b24f5f849e26644918961141e27a4185872b1aca22fc4648b2f0daa1b5c5818e8f0f1a09644908f5e9d3b14f42c286591f6a110c30484fd098a10d42698af50186146c0b88f6b1d3a246c4c889591486291c50589e514361b041858e4706b235944628b2f150e16d454982590e420b5c16c863d06f62b9274ece9d14aa284c4f686c106163ef471b4e9d849e283c4f4830b0e562cbc74e837317113dae5258a41149e279c7b58a0ca12f0c2c4d55095901a10645ed4b0f935a26bc58789bea127287c1278a22a12302c4064508f971e15bc27e4f9d8a5a2fe40c8857b0afa17e45468857099e127c83a4107820e) (q (ReplayFast.packedGroup 6 0x110c0b888ec82a7253c5278a470c2a07143a880270cb218140a9875b053e2b320a9c6b7147a28045238969125629542a28091092e3d8425d8a231f7a15b42b2852702a604d42b7872901523f4c45f88c50f4e22b434386891b0a36bc1ef88488c0b1d440e280270c0a1d724a7c027038a1d443ad87570cf22ff456b8659096a12fc25d86b11f7a159414d856f0e6a13c446a8447165e013c4a7872895af0a7c5959055153e2b5c6264bf181de3132484c17502fe044a340c68105651d4648481c5004e1ac414d875115ea23b4047817b18951d460e286b105362f1448480270cb21dcc3a88a55149e291c63086b90ec21b9c0478bf10ad215947d3845109fa29ac2928b87970e227a5f8ca3d148e29547de86590a8a15bc5f88a231fa6149c39488bf118a1e9c45686870dea361424c898f155a36ba5f8c58b0b1a14cc6554751838a1ac414d8fbd178a242433c80270cb21d4435b86e7011e2fc42b485651f4e114427e852520ba1ca25f8c6b105363ef45e286590ade16342c5873509c223546068b2f0e5214946558337129e2fc431e4caba0aa42547fa4751838a009c3a8876098c30e541cb8bfa988b0b141e74bf1809e2fc25edc6050ec12f3e7c58a5492130714358829b0cf2009c4848761097615942b6858d2011242604888ed0ea31d4430248ed8b0a2bd429e8fa709f91c2e094801908c201d2247cd69069e2bf20e2c8ed038a009c3858bb9091e1d9463a448f838a284452c8a450d3219644f58a8311aa38d4247470b804e1c2c4764705966a2c0c3d3870491db071401388ed12123aec6228bb8921323b41c980268e1f1d8c38748ed838a296452289ff14220d245df88d5101219dc4ea88ed13d5123e33b89d4878b1d943a741c5804e123c3b28bcf178a0f14523870f14361d9451a8f8d038a24244fc41c58cb21ca445f8b0312b2264448d8765164e19dc4e7874f0b2a279439488bd10c222fc59d8b03061e02141a782d51afa2ad434f81c5150d0f16013848f0eca1c3c013848f0eca0f14484c9090e9d0f1633b8027091e1d945e7865917b622fc394872b126a0f14187869913ad0f163b2874f111240fc2e986e107892f6e013848f0eca19dc5e78bc50cb22cd45ed8a4f140228f451189d70a4e34bc4eb89a112562cec59a8f8513da40141878ab905aa3c3434d8851106e13941fd4bdb804e123c3b28bcf0cb21a645ed85d10ba60f140138c458eca30de3708e6897b737ec35b875692870c3c477470f8b7a3b5a247c027091e250c38789098ba2174c475c39d1e4633fa3a9c01b003a21b2387c02712861c2e1ce8eba8e0b2e4c5cf8bbf0d3231fc017847b068a052c12d833b0f3208bc1b686891d0a1a32247c0270e0a1d4c385829b0e1e1d8c4a18bc50dda196448488bf118a22f44638b2f166a2c0c59d8a9310c2220c33b8d1b0b9a1654247891b1322256452089cf148e282c51a8a1b1f1a27941ac8a83171e3244350869f0ade1e747ce89b70a8213f4061901d10b60bac0f082d90c8210343be448f9a3617342ca848f125626845098a3d13da288c4eb90051752149c55c8ff10d361eb41fd883b00c20d5c6d282f0891f174c2e88bbf18fe2e4c1a281c30ade0cf471585630256125403a848f047a23aa382c0270e0a3ca44a14ab3a00200745ed4943804e250c2de8ab31dad303e3708a5f87461d624a1cab3004e19645e78943148e284c5008a3d1446149c3948a5f117d2b361d28bfa928724244a18595004e2acc5e78545117e2c0c5664943804e24244a188be97af1adc553494396063ff42b7881312852f3e2e68ebb165614cc7fc4b2b8b9a05fc82a4ab3921222fc5818ab31402284c5238a5f9676297a559c027156617342ca87630a8a2b367fe8bc50cb219dc5638d1b117e22f459d8861159a246c4c88959139e282c4fc8a3514363e344f28d7d068e226c66b857b05aa0bac0e2c1c50f32214466e8bc2959b2cac59a8b9f005e276c4be90609567009c48488bf1606204c5598acc96571a644394acd8ad2045c4a18a13140227b41d383731d75250e2b481171d760dcc4a18fab13f22ec44f84ab396762c0c2b78ffd148e284c5008a5f93da23b433b89d69213196433b8ac6878b2fec57e8019003a35a400d8085160a0f12439cfeb0e6d1f9e0918b2b0569038607080448f2b2a4c45686c518e609ec37b47879b5e1a0642588008bd32f5c55d457f93c614b44d5442b93b60c444d64413981e232a1c4cc0d178d088e137826b044506367ff8a0c820f1184231842a80cb13842234027820e19647e18027134a24bc5288a4914ae297430a86a300ca28fc4f7818d13820c4406d8b13117e074c59a8257188906360138659020e3f0c0328679031a15041c4872915de35b407385cb0b9e264c7a04389804e19640838a4914ae2974528861500ca28fc4f786a3125e269445f8b35188a2c7c0e9825796061cdc1718e20831b009c0838a57149229743518a511f8628544f78e47208a22fa032c02714ba041c52b8a4914a23f0c33c82030cb215142f2818d0e521cac292830504ae27bc18889c1034a013c59c8115144a019444983050d4618544b6892f0712235463d8b1f03960b84417850309ce13945ac863d0ef21b143f34389925e26940428c350e6e1cd4501834506c22b141c38f4b08d60cec1e78261174d01964f785e514ae) (ReplayFast.packedGroup 6 0x3442b5810720820d0c1e3829505f50a364f48b6d13d90776066891081a30e7c85d807303ba101c3ac90230d62174c2e885cd0b2a158c09980d107ea409404540d1880e1254262807114c22f147de8409086a300c21984fd01a242f419b828d06760d141e381ab1f2e416c853428d9f7a08bc14a828d044e3e5c7bb90a6a17b29845e28729118a22f454988611e4a407406981e10a26190450e50bb873e42e63b98758a0470e7c2e985d10eb21dcc32b902308ce3c5c85c50238ee601cc0ee8fc1011604cc07b8297052a0efa32bc4030836195c1fa8295204542e66098fbf011542de52589e713f60f2c52050b5858e1c5a6ffc53f1bfd35e63b38f8291db31f447641059e520e7425d901517820bec5c483030646041429f84fc92d727ac4b58d7919e542ce1ce90b297db13145f650b39e5238e437086df0262320284cc8131f1e3eac39983b713e1365e51e8a23142642646cb878aa1632f2c54b8e7aa08317442e98fbf073e0a5c099833d0676158c8208242a15f0b1c11682710e2d3efe00d82411f7e0cea856c9e7069e293a855c3a30df142a651e8a01142637944f650a7948e27b455c89d6a14b04bc5c048f98dc6425455588f8a14729543338a46a14329544eb8bef1425427e00f836b049121ee372887b0eae0e543b9421f96762c0c7fe821f148d427614d8ddf1c9204d26a9c87313e227e44e28e8913b5312e0428d531895405e80b89f69bef1a4c6fb8728a1372ffc52c4f8f9606204c84c8a831f1e27c284cca01074e284a84aca7d003940d61cf8fe6847b392c2c5855f047a40d43b94b87855e16245fd8b87154d31a60cc8c68a127291434c8a58a11328ec4f18ab9139941de0fa86509fb30e8c78e424984923f62836cd271fee2f842174e3f9c7e122a835c97f060541a62e885d30039418663d8b1ea0bb006400e8042a0b71ae4650505783962f0a82ac6691115414e5ee8c9a9df71b6477d50458dca022c20d864ca0870e7c43d503f891a138281dc08f05252dde5bb801a986330c43a250238ac6118c81a501b897a13043264f358e721a8c7db42939e6a0d0a147c293051e193a80cc2950532193a804c131170136266c48a4899e301c46784fff9fea247454f864e9ff31a1c82d874694fb109453e4be1897612dc5f04f4f812602447fb856491f33d3c47c4ff58ca62f043264ff19e2e0f4a7f5c4b708893f7e81d833b068609ac8214f8b9f1626fa7afcf5f06753f5e30e8688997732ec3a44fd3859a0984135833a9f9b422403a4fbb8b0e40da7dac9f913f6280c4fe824f14013e764bf85689daf3b5c50e4f8b937226ec12789b69d8f3b1c5064f8582ca0ee279bcfbd1e6e290a7c1c38d0eb53b2e4f389ef13da3b2c4f24523923625644c88a8e808b012402285229f03077c6834f7f85820d060f9822a852f0a5c1a04b01868a2c02245c44d0896122c2704b818ada2e042b441ab873206aa7bacfbb133d3dce66c89e89ee309bc0ef4f6b87320e6c46882fe9ebf09cc1b84b7f81ce2dfa3dfc7bf0e713d662d08d4a9e7f263c3194f379482282c4e78a470cc63cda640c8d1189a320279ace3904853c8e206905687c710341f1863c9e1b07846e24edb95be2c6a5bdcb7b177d3b5e8498a1a9d8f40645054ebb91c22c7237cc31f1eb11276255849d0df133a62a184df19d1394e35381d31561095e01682568f371b4c3cd4e298726394a388c04f0e21077671481dc9c030e8c70040078bca001a132c18304c9374e69d8dd297d334ec5f44b999cba2e6274ec5271d8d37ce04f8df287170da41c547118a821c42744c66b11f9399604e8e64993b397464e406580860192714c2631c510d2e3a0834a8f2b196c3ca4c6f811e31ba700c6e51c01099604782649d0b19746204dd589ee3752728c61d1ee938d63338f729c2f0e7470b4e218ce23a22051c2d501451d462e48750866b0b5419a4dd986363dc26d7c65d0e5d14862e1852090b70c3c42d446f88de41aa6d3c46f1b5d36963aa8f3e80c709cc0314bd986422f626c5c09b013a0ef23a5c37b0dae1d2a6bece511ff935363b082fd0dc21b7c80f4d0f896e11325e1c4e7178524de49b88d499eb2f144284487803200746938ebf00e2121c09a8568814b28f451a8a37014a28fa66fcd0f04b1337632f8c7e99b31a4c4f24c9993ca270c64c89dc9957008475f856c914f08444fd47e398f62ac23c3c8cf0e791d4e52a86c114b91b16044808d01162aca032c049011a0192359c01b1fad0dde3598734855f00643a942a99a8e27ba0eacfa91491054e2b28cdf0ad904660a98a4d038a196433c81d502a607142a2865914a627fc33c8203023228420eaca590752291452986b913fe080c2a28dfb115207542b7856508a22a9c45088d71f71075652986b9148a1a4c37b86f514b23f7c613847511aa235c63d88a1163e05c455482550f0d04665228693149a1ae430a899d12ca249c52c8edf0692229c46a88d7114a312415482af18f622b44508237163e1bd40b8847507be12646d7884d0fc601843c2801103aa0ddc08c82d919b10aa615486c5114d31861fd84cb0df91e1e24c82350f0e0aca625c9f904ba27f2595c3a30ec12b5e2078c20959b11ec836494f93ca18544f348ed89761b9a3a8c7671cfd18160d0860a88870e946448f3482e3187467a41538ea2054c2c28af51f6a))) (q (ReplayFast.packedGroup 6 0xe42b28569152211440988c2f1f7a12ec80a83e31b0e13f4292842314c21b9c5fe872918fa1d6c45f83450ee62c0c78b84630116341c0e18737179d108e35b904311f219645c343e3807215a40988c2f0aca12ec5e090150906150427e82bb17fa40721c5c68715463f2a15dd0431556006c82e844684df06446c0423d873a3f9a0f6ca5513d20d3c4fe40f7a15a27ea01cc039148a294c3498617177203dc1fb81ed0ade392c52c86b111161cd414d905514c223544ea86e518f60aec0fa86330ca2070c218822683db03dc6c1840708060fdc01c8a4513d6294c34986170b9a288451d8965124e15146ef81ed13fe0b5411e8a61149a18b471386b916e6221c59a84e709ca103c55088a902e23f5c6c2884908b908f601c80f707ee100c2038d831bbe07b44ff811713d629145298bb90dca29647dc909b11aa233c1b98c7b10223c743d783350ee627541178e7483db29142e985d1182604ac45780751f7e0d141378a591f8229845e840f7807229144f58a3b14a62ee42e680f70ade29645c988d511ae233c63d8c0d115a1ebc4ea81ed13fe08f4372843883db40d45dc40f7807229144f58a5314762ee42e680f713fe29647dc88d511ae233c63d8c0d115a1ebc4ea823d0dca07b211ec34f148a294c3498617144225944938a61149a2f4431786b91b620f8c1fd8c4b106507b621c8bb881ef00e44f58a4514a6185c2e68a2114762ee44ce8545064a0e7c52c80f70d6e1b9414c8a61149a3aac382833b112622a41a28f2318e636145e88f1507f60a043fc883a81ef2914529869317720e7c52c80f7047a298485c8a4d0d7229143498bb9073e03dc30b899d0ba617442a2838b115e1c141208fbf03da224c7b88a9b18e50e2e52686b90d26185c4ce854507161c1444988a918e618f437b81e108120a8c1fa82a108c63c6a11ecbb9073e174c2e88759047a195c3b940f78c2e03dc6098133045e114419e868d068a2284805423d915e10e47df8f711f8100e62e985d10b9a151401c86b7047a41a445a801900360abc012894b0cce37dc5c38fe9099209764c78aad1b4d08f601c86e514c22f147de86b10ba617445e087550d6e17342ca8545047a15bc2c584e104ba0fdc277829b1c7e40d457e891084bb15bc5308bc51f7a16542a28fe71222149449d8f8d066e09747d2872a84bb22fc12e8b35160610243178423088e013c802423d80720a6437287550d6e174c2e685950a8a08f407b8911127603340ee83f71bbe04a405f8711086908f601c86e514c22f1435887550d6e174c2e885cd0b2a151411e83f70806101c6ef829b011623cc4888cc50a4a24ec0378e3f009e3e02479cfbf068a3c5c47988bf17122b1a479cfbd166a2c0c3168fa1051a3e7c521423d80721b9435b85cd0b2a151411e89110a4a24ec27e881d090619e4479491194c22f141f087291f8a22fc462847b16062a4c488863d07ba0fec419836d1a2612846d34d138f4e3ef4343423d80721b9453085d30ba22f043aa85cd047a149449d901d09f908f614c875506760d0c09585630dca2f142e985d117821adc2e685950a8a1ca445f88c5118e2a4c4418d0501a218f420483f50116341c7e7843e81a329043828a4e807300e42e8855f0ade174c2e6859501a2006481a8d13047a0f82689c93b019a24fe06f80c0847b3ef41d181ff1fb20bec3b98305063608f2068c0390ade174c2e885cd01a241a400d82af1fda2fea068c0390b9a034449f4afd92763e340278f971116429a49fcfbd0ade16541d187590ee624fc5e283e11f1a24d47148ab903e6344a49fcfc720420c744b3443383fe24fa1f0ca611f7a1ca445f8b030e6a28044f682d50865097645f88c516062a4c39a9026847b1cb445f8b030e6a40ca068c39f047a1d6201cc5d30ba217342ca80d107c241a445a8019003622ec57e82af004a208c01c894b0d26199c30b825d0e5222fc45e88c7166a2184441862d0f5a11d41fd88331ad2312e30b9057211519e61f98cf888eb11ec23a85f2887319d474543e181a2173433c83e107ee377c05f8435074631ba21acfbd1f2e10e421a8f8d0cce299c54b896e88730c1468d839505f910d67de872d117e2cd45818fa118963f721f0c6790152008400f8fbd01a217342ca81dd127610e45e28a6119f21ca41f088bf118a22f43918b0315260e8c48887590ee635ec21a81e103e618fc6258c04886b0c0c2f3897f086a120c2b54d7b9402422c4f6443987463f1c0ff8ddb0176193c21c84fc9aa7185c52343e18e52231c44188bf16063f141f0847b08ea108c688c5f3147919e67de80d10ba617442e6867907ee100c279909d01162dc45e28a611c7e3f1449d8f8d126a013c601cab91a22422233ccfbd01a2173433c893b12ce0e8c1818fc703c207cc5308f970e5222fc4628b03152637144884433978a1ca445f885114aa28f4511843309ce132c1f04911a16e293a33cc0d10a8213f440e8483074640740ff81f303f2011c33c83f3088923ce2228447009e19e21f0cfbd0e523f1445f88c7005e2c0c428888307c234141fd8833106e23cc2118fcb202e15f43ce835106be276a479cbcf12d2291c7ad89ec892b2c0c6a944358cf235ea068c5d30ba20344640443394aa293c52386b91bed034685d839f01a23c5c083c8f31f9903461cf87592176408c2e68073080e) (q (ReplayFast.packedGroup 6 0x26da10cc07100de392423384d5096e1c5c2248221059a086417f41df8a8213f40ef80cf1f4e20340bd851d0eb61d8438386d9193d08ee0238039078a011c01c823b03b6011c2b2856902623fdc1238ebf097601cc678801b048638aa123c0471e5108ee8598e4a83bf13547f541db8072011c3708b2a821f150470940d184ea01f68498246808f01f427a8046817f07d40278226808f00e42e885d3008e006437080d1007217442e98047003201f46ef8129047602fc6c1881d0dc23934279810f03b5071633881c4821f101c03a82bd1d06043c3888441086210f41828ddb0e2e2f1434882471e22429c0ef872a848f27ac4ff8a45142229343c889d483bf125445f41dd9a361cb203ec0390ba2174c02380190dc2034401c85d10ba6011c00c81dd1c960af401090350ade1b842e6859509e2091c49d83a300fa071467c844b088a014426281f3052e077c182872d147627ac4ff86f114b101f60ff807c848f011c0ee855f09f224fa0eec0390ba2174c02380190dc203442e880470ba6006411d81dd00721b84010801f0b9a0e8c0ed897f017615ac27e8467086601cc26d81c519f2091c22482d300a1076e1d181da8477008401c813318260e7c19e846709b612248018cf083bf22fc4638b0311063ff468840478ba617442e68039008e0fdc0ef8bb917f629cc15786590cba3bec4c341df808e100c01c86e10116077c72582bd04760e8c81541df80721b8406880470806022c2e681df12ce07ee1d18f3a83f319745cf41df808e377c08b8403011600e437083f70ba607ec84e8cc516e201bc11e81f903be0704117826f13aa291452c8339149a197c452426f9e222b1c45f8b35102636b41378b9f13ca0cd44fc426f948e401408c41fb80721b842e8839f048207e47ef40478ba617442e685950072011c5dc9069116a2fec00d894b055e006c82e80491ad2185c34c8ab910d219dc22584490a82131443c8b970622231c6708883068a123c1ac85f9117206143b282cb1735011e01c86e101a200e4023855d071607142e6856f0b2a07ec1508a3b13d627fc5228a5921262844526879113aa08f449d826f13790a861c5856f04ea08f44b3806484eb3c44563821f117d08f618f804f1efd07ee11e804780721b8402380d18eca39a2023c03903f60714068803906d61b842e683a30eb2011c4b381db80ca317a023c54109fa2074067901d0cf207e402381f3088a076c231870d04ea01d214bc22504c60a820fdc07d0ce207ec82240d181a213f42e6854112ce0e7c7b185cd01a213f42a08967073e174c2e88b8918bd03460688d871cae0a5a068c39f019e034471d829681a3033c2e985d10072158c1c580d101163efc21f902481a317341cf83e10ac603441fa43e193d6291452c9093067229345df88d518f6305463789d481a310245e285cd073e174c2e88545171240747888d1b03c21cac45f88c5152619044ca80d08717311c03e81fb01150b4e1608884829f013c76941358cd6274a08cca471b1a275a082ca4716b6293a032c3a31eb900e601c85850b7a14f457a85650d6201942039015172a0a6c048809309a612dc304860b089a1d9c0a681a700ea013c1698f29213e04d2032c0390b7a16142b28af50a7a13f40a78d8700ca3e9c406819b087205ec305876109b23afc20d901d05fa1924084844a80cb00e42c285bd0a7a159427e8af51b0e04c46bc8d6f020900e603284f50071041e21886528073019401c8565202a2f6a05ecd9713d901960838545071615bc7de80bd14a629144f58a5913fe3ee41a788d7114201945308a4d0d7205c482d849907c502f61c5856f020e00e42a28065023202f42418561085e1114292853309920f82217c4b707e62e0205ec065178a0e2c7de858d0ade041c01c85450ada054c217812f017a2f6c35b84f10a3a0f8449d8f8d126a1c4460143e194c22f141f087291f8a22fc689846f155a263a217c107007201946938e5517b501961c5858b0072019421a838b007201942b6887b020e162c217802308ce0244836442f871613c401c80650ada120c43d81070b161634341842f1566106c4af84450cea110c028443599562f6a032c03910f610d41c58561188e13c42c68107101a162c7e48c9700c910d609780190dc62f6a1c5c107007215942b48451022e3ef421a8a4513d629644ff8bff0c2e0d3c1b98cb9071510d601c85690aca11440838435178a298421c8fa709fa149439488bf1a26132635b8bda887339540bd8760886b00e42b2887b086a01cc21c90951d7e2f6a21cc0390ad2041c21a806f101a01cc2b28483012205ec233875b0ec2106c3b98ee3060632240288649089110d601c856910f6159421a812f0e1510d601c856910f615940838127004610d45f08466886b041c01c85650ad221ec0938071026a20340bd8c9688470c843f841278d06108c03a842f024e0072211c07108c6022409a42bb95d61caa083c0390a8a041c5298a3b148a185c3498a590576298452686b91bf622a437a84c907c615bc2b2845107160d144768c2e87c7185c613888b11ae228412e8aa6857729645299043185e1adc3718589026215a42b6856f08a2309c5518aa6820f00e41f18e4b0b1613c427a8c2f08460aec1ce8a7f0eb61dcc78b81071c561b9c11f868285771b8c27082ba88470e840988e3887c7) (ReplayFast.packedGroup 6 0x3324385470f89be19dc29e844c8e17261c00e801b003200942c4831914ca22f456f801d003600643858aba8e1b0b2c33b8ca48e170dcc7d8470998ce0c0a382ccb30b5631da1bbc377195a222a378c39306011b1606781a10219180626c89628633006c00c801d0a4a33f42c4801b003200742928043189a22ec4a5852b10f2301c45c8589117614ac43c801b003a006418c86f1004a1c14300831f190635a439588bf166a1ebc43646018b1222ec29588790036007400c83190e0a14940218c4d11a2044c180818506e635a439588c90f1a3d0c45b431986321b1445c43198a4a006c00e80190092313418c88690a3e149400e801b0032010c62688bb129614ac300887886330c14292801b003a00640248043189a0c6443c81130a3e06944a546f18b12149400d801d0032012462687090a3e1bc2384c70b0b12149400e801b00321c2467e894a8e13149400d801d00320124021870909be111a384c98707ee007400d80191ad219dc4368c83061e07446c6888d118a1c22385c5890a4a006c00e80190092010c22684df116a252c29687ef10f11c1638589870e0a1622385c01911a2006c00e80490cb2194a384c72b0e0b197415746cd8e5a1bfc36688b88dff1ca432c8305003a006c00c804311a21bfc4c38a650cca0e2c57888688dff0c1400e801b0032313437f8aff10d11bfe6af8d688de3006c00e80190092010c4a584df0ce21132366c72d0d8b0c2c6b446b389ca324a022c01d003600643a48b4b0b2a011445d46b18b1e32da341c51903023fd233cc2f310262cec1b9889b068e0b540e1832f05d608bc32bc0c303823fba324c6c115c22992301c6090c22055c0d3445988b21b3434345db960e1caa2e9c66b0e5e2a5c63f45d189663d3a2e6c989007226922dece331c85168e2ae80390a39167e03785928adb07f432745639e0231322b0ca19144615cc50b455f93f22efc500455d99ee297228eca290d3228c227ac28f15d913ce2e1860889e307cc2f341599c72056419e44ef8d4a306a102cab10dee1ddc12a820512f513866b682ff05fa17142e0891c89930d6466f44c3830212ea224c04f05962e12200c401003a105c22444bb8bb600e42f04495833e3392243ca531b8a2932241c417088d009e01c802686830afc1a0446183ea0afc115444989a21122221ca2d14721e3c50f44419dae289221fc41b14d110f664d81f717b910d618882d9018a0bb2219cb3518fe072c5d48b030c2e2e4c5df8acd05c60d84428879d02ce2b12217c4b5098218421f1c9f5010a27821f0c9ff014627aa1cfc26d04e60f521c5c01d0d650dd63fb8238866b057c09d8d3e85f32f2c50542f5873a1d6a169c4bb0ac90af626682b310062162150c8bf118a38dc5818a9315ae37ca14bc237065d025679c809484eb07842f3426f81ca3652123ca550cc22d5a11dcfbd14c22e7210cc7650ead07e63338617194d077e11c868c826b07745298135148507764ad8d2113a9076e21e8226838b28dc3308a3882a727c484589dc82532f2c45f865d0e09049e1a3880e81a327f430b908a817b19d483b4047946a278c3d789cc807300e4387804680fb3c443954047808e00e41e28127080e100c0238039047601f436c90150dc21b7c2b2856d02a615bc2c6900101a2076c7f086c503de0c0a03ec23b024e101c01c8047038a1bb403e856f0b1a392c12580bd16561d841b98fe1043209bc5598f6112760a8410a81dc817b049c03e84ef0b1a15bc11d8dd5080e011c01c81c50ec23f840d483a305ea2acc218843d009e130c06885611dfa41b417c893280fb049c11d803908060fdc02381c50aca15a45ca84b7022e024c26a8f6100fa24ec4bf8b6306e602f40ef860304ea22fc4648219166a2c0c3c6905f048e01bc72481290e2e023415182cd03de0bfc182909903f22792123c373022e101c03a84f30b4611347c780510d2242d20efc247147502f605e8a5880fb011c0938565172a3d8401c84d5012602442b48117096e08ec1fb81c50a821134027898316c601f478883730b46346c05e872b1f5e22fa093c04700720f1409341dba14a2aca093c1df024e392c125858b0b1a15bc11d81db008e00e437682970ec21adc36c86df15660af42998bb2857b0344101893b0542249c4b28a3b13d627fc5228a591442284419c89bd1fe637ec1848191119e209c1e6827d18961fea150c275117e231c10c8b031676220c5878ffd125626844b48a3d148e280451189ed1426293c5fc831106ea3bdc2cf8789103109d613a872c852f08ec093856f03be162c2c681db0072011c0e28373074a2acc7b0893b043209bc39681dd042a09d60c6822116dd09be51d89eb13fe296450889bd1fe63abc6f24219917e2324581878d161e3ff4854421583ee3bf20efc541024e162c2c6856f0476076c0238039038a35bc0ef8ab3074a1d843ad86d90e0e053c06841df89aa113c222804f083e0342097c42f0ad9049e11d803906d6076c02381c50aca15a40ef8d8709fa14cc4bf82190dbe121c097817b0eb60c0c17e86ff0e120c8c0f782151252049a10cc0470ad200e40e2823b0aca077c6c384fd0a6625fc292811703b61d841b983a50b4638847fb82192002135423084b700ea112402882c70e2e1a447c78827117e3bc41108a3b14b2091e508833912d626f2110cbcb172e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27143d5858b1e2d1eae2c58d1b059e270c01c8211138a0e1c7a5812b01be275c2b789cd13b20c1418889a91aae27242d0852700ea0b241e781850bea21fc5818b93139d037e16789cd060a346c4e183111352205c01c89d90f5608444e28d571392168429389d30c9227448108c891e4a0bec00c80df03fa24142018a7c902f270c3d58d57139a272c4e485970a4e270c3d5881710de275a442c1c10eb121ee06f82fc90df235444085730bea1ce460c8185068a20544e248178a4e2dd41b4cd430f1d0b3e4e18d1b060a0c4416789d70ed2274c3b389d9001a27143d589a9034a20541a2836706d2322479282fb01be078440b813716da23544678c0d15be03e42ca8fbb011207f44e886611b89205e1a181bf052a0a4a40ac3cf10de19e679382fa859f26a40d289c30cf21eac1eb83d305461eac13582cf1cfa20543ac89d8902b0d143d589d32042275c4e886610d8224b23d5c393070e276400689c48cf326a40d286530cae14fc5a482c907b20f5c03183910032135c24286108caf150c809465385863dba21fc74f0ea210fa327c8890dbe130c17e4551834a150c309443f8b8e006211ac9df1a46168401c89ee82f7171c0bd41c1898212ea0bdc5c9003104be25e81810031004e33981f710f20c1418f89c100260c0c0698a5b0ca6193c20480e901de05e40c08a250a561444271812e802710fc43c831b142a296c1828a4913de185c0fb867306e6194c3278c951ffe1adc6478da502f6280c16a83470cf2195c11a889b05d6070c0618fef038208bc197881711b62efc00942358812185c4d2896d125e202c40288a110220cc41978237046608d42a8812f825e28ca2a8cd4f09d2153c2a887ab023611e43434657868e0b541b9882f11622054402832f11360bac11781c30cad19e6182867890f307dc3399052887f19cc21f486d863e3d4a081ce1918d1032e3fd827c8157040408180ab019505d60ba8173060521a670187348d87196c36190750de90fe63bc83f91519217e0c180188d4f0c6c5a842058cb6394c353820490a740fc76948498d82386a2ebc5d70031208e2cd8c2c800f0e5c1ca8006903b106c40cc403088920364dd852b143d1fe621387f18a361704341c51f0d06146a3c8c1730c151b7680d8ff48117022c514408d9cba246a045c66714590226044808d01160062323c1a50a86108a074c6dd0db60062009c1f701d2191c64d8303063e004c7ab80f08027191c64d831f137e07dc1818ee313da296435b80ef02f20604511852b0fe229743c88b97200e2b8400985ab14611fc63238c9b063e26fc52c81f7060603bc511852b02f227b435b80390db228c452a8b9709c622fc45e87a7148e354c5548ca91af51e4652c852b14ba2b8c5cb464793da29640fb86b706e6191c1c883a502fe0e6c5098a5d05fe28041858747063e0b541a388e311d226fc4048b2f0f1a0bac39680fb0771191e0fb8a9f199103a64f681f71992008452c81f70d6e12fc32387f11dc6326c181894714260c1418f80e9144626fc00c8aab0a56406452e872d0f2222f47318a008fe329640fb83731ffe2f741cd8391074a0c145008a1314ba1d1c33c88e08f23323c5d583428f13107c680470b8ece39c2366c5d50bae108405e80188cab13cc57b85c30b2203bc75a45898a86013c38745498396002c01982e9028e34f21d1ca150072281a10ac3a3074a085400c4155809e35b40738c0102ee05521c5c74505161d22157c3211621010e29385f4806314ac3964025940e37844e5401d89c6155200dc6a3197d0066157838b1e82006c00c801d0092009438580430062320c2c483190e5e22fc59a87af1ad101261c58f410036007400c80490a92261c46886548717162418c86cd117a2b7c00c88d10036007462685490716261a384c66b15391bc6350835f0e6d0d9634f873485db0bb4174814704be0d921c5c0490e121adc35d86510ce20e2a2a4cc4d11a22b442c480311906001c45c83150cca0c6401a8ae71e81001e00c801d0036001c45b448f8e420b5c16c877d15b61ea436b863e800f007400c801b0de20c642c480311906199401a8f410e5222fc4098b3b1606214c4118c4d11a235a418787910e421e2442f848f000e0d2c2a48fab1aaa30647378a87027a41323c8cd3310be1e261c383028dff14f472046f18b120c640188c830cca1ca44628a93117a2b7c01a8f410062320c2c486650036007400c8049189a2c6c4cf850b0f11010e0188c830b1231344688315008622e201acbfb1902162418c86cd117e00e44c58c4d0de22bdc45d84e3003a006400d8d69006a3492378c58906321b3445f8b030072262c45a848f15a9010e18286f080630abc0218f410036007400c8bfb006222e42c483190d9a22fc58187911dbe1bfa3c8c69917f51e2655b88ba8dff320442f404586160962021cc4d11a22b4400d8019003a010c0128cef0089010e62688d115a2011445e8adf0086011445e8adf0036007400c804911a219cc62a8650808b162418c86cc8063162418c804500621bfa022c58906321cb4018c8bd15be00c2021cabb130d00c602188b500623d0400e801b00323ec41b980448063313446880308e1f137c33b844c80873134468804300623d02385c5890036007400c804911a219643308653130d010e00d801d0032012402188d10e1e) (ReplayFast.packedGroup 6 0x138c430851d0a2600e42ca855d173a2d1a5bbc0e316ee41625cec5dd09be19c4271851d0a7a1614305817316ee3fec57a4ae1886e05fc58885dd0ce22e7407180510c9a1adc36c8afd162a177433886ff0aba2d945a3852915c21cb48494b9d8bba03a468044378bba109e338842117be2b0c077842682ff05fc7ab8b1482ff17745ce86d90aba1adc348843702ba05fc18d902d212634b418f8afd060a14ac0188ba5117a231c23f8adf0f8e1d1c3a2837306f616cc53e8b6301a62eea5cec8f70bb910de0bf831b03ee3c04338801901d20b0438b87151e5e137c3b784bb183d05fe0fb8f010ce2326c57f817f003203a41488f7f017a10dc38b4acb8eca40f2081c9930bba0b2c01c86912126009c5c887170ed2040c5ce8b9b15952e765b28afd0a5a157458a8b47173a2e5c6964b9d8a5a22f44638b2f15be21844418699030d040e2ee86910596264c013871706362f645ea84d503de2c3c08180189737173c2e5801897231c5467586ea97131a645204b8796223c442ed4b858cb2399c7884b818e5a2cbc5b288c7110622f44308adf030d168e2d08d39007215720c3c69f0d42264448d85dd0dda3244030879910b2061c267849b165a3da42d14187932225642f985f90ae6061c28e80390aba02cc5e94b7385922d22213c0e9084e03b25b8c31f01ce2bfa5b2c69914692d8e35086990a452d1e27f8b4696c31e2400c4b478d323e2259ec56f0cad2cae2da8eee962b1a6450d4b11962a0d9c5888d2c962b275c4f68b11861e424a587c38f0722006257ec699136d2bc60bd875c81431d9436c80a095db2bb40bc801e95db3fec0bc802095d71d9c5c843c9833a0f22573d00302f52b761638bac816302c46da4adb96ca1b5474f4ad797ba0bea568c675004d2ace29c8a6e955b16c41be8748955716c458d443f8ece13c421f4aa38c2a2cd45818851163e2a7e1718736950306943b482ae89c30c7c27042cf968e10841678a80926710844994a9b8a56338254bc1f71dc60c6c5ee4a918b662c5228ac0d30a292a3e0d2831d07ad29fe33b8c7094fb07dc18144ab895609fc3d24a7387260c6c1e840cb828a032a538ce8f1d0a2a3a4c3c6c912d70dec3a3496794ce2c14542495f803627f24abc191167d252e2d38b1a8beb169c0b285f4928f0c7c29d8154927f3684317862d03960fe2499c5370fe124b62048cb0925314e46b6420580be0812361c6150d8510e60be843888b3187422c465b825a40ea09bc65b1ca5049601c8e1681130494044412d825a0222076c0ed011103360668088826704cc04440a981520222010c021026d007e00f813681e3007c07849118cc21cac3308adc920b29b4395866513a523e60278a7091e728c451e8597144523b668b851a917706141de48b9947a284c0c889be916f28dc06d89b8916b255c47a8088854f0dfc1538cc0915f346c7d18ce0914b0694775449389260f4c1e8815704da01d2437c4ff0bca165c4378d3690f737743e141438286052c02144e181ce1382437c0391459208e2b9882290970bf408981111212033c0d4481796c20ba23ecc25906b2334a3ebc1831ffd1eae419883b0fe61e943ba8061155e16742758dea8e0b28dc3658a3e895f2e54257804f1a1d1a0e07486508bc307dc3284427884e19321d0c3a1003117467638a128b173e2c4e044898baa3bfa235c1f11579118e048808f0dd51016503837913e90306060808887b3185c4f243c9872e0f521b4ca0305aa27ba167c4c10d050a6e25182390fee212c04085b108dd099e50589f9201a3d141a48ec8832706943b483d88253303c21f40df859e270c18889a90616346c18281291396037c4e28211072636fc4e6852713ae138c2cb85731b02306446a88cf16ea20b459e878e81bf04a44e582cf139a270c18889a91a360c141c38d571392149c2cb84e301be275c2b9819310c60da20c9cb03109e1ce42aa8345022e0cfa06fc2cf139a346c1c3830513860c444d48d571392149c09489cb01be21ec0c9902119123c9417d801901d2034c0fe878f120a20c421288c7179219320c9c30513860c444d48d1b070e0b3c4e68d571392149c09489cb13a20a6c13381bf0325099e68d838702520b3c4e1831113520c14133429b852a064a133c9d1139a272c6ab89c90a4e08040c9c301014e034c4ec86cb0e0904a616789c3062226a468d8305007208444e2838710f60b3c4e6803913b2346c4e18211138a0e1c18283111352355c4e485a10a4e151406f858b03263d2c19d81310252099c81083c9059208fc00c80e9120a425414d85d10e2d099e01c89d913a23c446314129870e25d413389d7139e185c1e4812913a10f2681082fb03fa090a0c9c58b059e273401c89d91a36270c10889c5070e0c1418889a91aae27242d0852701be0d1478b89d703260d9c39b88d5119e23645978adf11061ca45e985f90cb21adc26283c9091215940048f1117c612ea1e4c71707921c4a1b3c699139d064e4e18311059e273401c89d91a3608444e28387060a26a46ab89c90a4e0d144eb8f1708d60d9c2c585a1061623fc4ba893d0f56238c4708b7516061cdc66b86910de21e643c187d7032605740b0850f178606b44828463206e101484685e08f5716845e98b4b071605941c188210f821f640408193095232445ba8dc28b170b3c01c8d1b0422)) (q (ReplayFast.packedGroup 6 0x302411e8d15020705dc00c40d984be15740d18b6507520b340008bc517061a7c45f88c5117a2c0c5498adf1822025c34c89910d422c6c5e38abb133e169c1438e23164e207a021c25f0aba068c5b282cd00022f145c1869f0bba1bb42938b4700861ca446288bd118e2cbc5498adf1106324483f838b17a634ec5b18fa902ca1abc63285f88087068c12f855d168e2d9429382cd00022e0c34f85dd0dda3c4432e82cb132207543508b1b02d6239c182888301b20d1439981431202010c546818510ae0f3c2678497161d036600081a31e220b3412f855d16ca2d1c58d88e116061774165865909fe1a4439c856f0ae6147406c871708c6070408182d30dd5040e11e8f9d132503665c182cd0cba1a8434f899103462d9412f855d168e2c6c4708b030e7215f454687990ae614740008f1103aa05ac47188e71106204c5ba830512b2196429385dd0d22131426a84db0bf20614130870702062c3c60e80d31e2e143c28980d90e462f0c2078c51052d09861658ecd17220a7c1eb425f83462d941668001178a2e0c34f85dd0d2200e43b2851d0ae6097c58a85270b2e02d4394872d1e222e1418282cb098a13542f9800710fe2c041e840b58b2e15cc05a425f8bba1d9412f84890bba1d9416680070eb5097e0d18b65007214742b985dd0eca0b3400086910b2a097c26284b3000e098458a816105861b8438a86590cee2c445c3872b068a231c6db83d484c3165427f8527097617cc0bb888110fe2cbc581872d0e720c146f7425f8b2a068c5b280390a3a15cc2ee876500022f145c1869f0d222e148018161162a149c39480b5917e22f44638b0310c2220c39c825f016905862ea85d6816b213c29384e30a1e050c021907b10a215540b080b50f320ca43e441a38bba1a4415784df15ce1a442ee80010ed2137c5c2848116221cac45e8adf04c2014415785950aba1d1435b8f1f16420b0c5a4853d0c26403c0d1801900ea12f44b142af855e1774094c769025112063b482cb067d0abe2ee876907520b340008bc50d221574157836716223c4439588bf118a22f45818a9315be304456d84df090a0b24590871d0d6e009c6b287470c7e147424081e5086e014c2bc88df103d12162ee876906d51206348816d0b621d1c28e86b7004e1c4a21bc2cd0d3e39445b1436b96923b1219fc4df17590abe2ee84df055d0bce2bc8cd4859b00045c442af8bba0b2c3b48bae84c317743b486070bba1a44157826102f50abe34885dd00021da40d282cd0b2a14fc2ae82af1622359435b84df0c262c845a442af8d2217743b481a505960abc2428b0e859b19647888b85055e3b3425a829f0eaa1baa133cb491bfd098626f90028493135c565421f8ec631d40bd8756830f0d743a38c3f11d20514415417f8b8231e206cc69913f1022633985e08003177400086db0f11000600085dd083619c432686d90aba1adc21b8b1502fe2c44849808915fa05ac06c8b6482d7149c67140d98bba19c426f8543103902262ee841b0ce2193436c855d212610dc58a86b702fe2c44079803100a222f456f8bd30dfe2d92000c00102fe02240288afd0bba19c484986ff086e05fc588869916ca2c5429585a3170102de1cd865a8153246401840898bba1444054867117be10dc58a817f16220d9c3488d2d016e0bf4181831d03fe0dac849801901b2137c2a1819b088a1134084816b117e357420380c102fa0224308860b00ea1d8c2b782490aba0a8c133416b843e15bc305817d018103668168b650a4e2e942b9851d019a1ba406040b7886e2c540bf85dd0ce20dcc587816b1f462d9405b83a50aba2d2c10888e11606157a05bc0e9123a1942054c0a91ed60bf2054c67117be02a418181ff0cb60062054c2f307361a0a000c511086e2c540bf8b1106ce177433886910812000405b84df01b20c74696816b192e0c0c05481ff0c96006438987170ec60a8c166855d04c209ac0c3812d067d061e34c902d06b2256448d899113f24034133869f04b20b5474d88091682209c66786b31b7905ae2ee90930a86137c0bf86710d22061c1cd816a830f03a45c5801882d70dcc8168d2d06b22c441b3819b03060e94305855d0ade3ff42ed8c3f119e19ac40889f90cfa414206cc5dd081202dc849854309be14440bf8b1106ce19c434882fd05fe2c3c325891d1ae21c5c3eb819b07361574151860b0ade099c7d1866b0bb502de21b8b1502fe2c441b38b6501e6424c293872d117e22f45978b3b15be21847b4851d007215745a38b4b1922144c286803d016e141c0b580d909ca1eec3d987791a5a032442d4001881210dc58a817f16220d9c57e877116ca14a48498031117a231c5978adf10c21f1c4418f690002147401c855d168e3244289850d030e341401e80b70e3e139435786ad0cd6120403082b71a551dc657e8771212616542ee84df0812144421b8b1502fe2c4433886910a562b8438987630062157445e8adf10c21d24286837309c60c0c28e81ff0b7e00623b8c5dd09be05fc57e8511086e2c5458886710d22424c57087130e2e1da43b182a3006240b42ae88c90f1a14f43b8837318bd1dc667383bb0a3a06143b84ae18a2210dc58a817f1622177435b86d90c961574181837315c600c2288c437162a05fc58885dd0ce22b84204841f08362ddc57e909301a614ac0188511117a) (q (ReplayFast.packedGroup 6 0x157e52e8a570d462c0c4f78b3514b6199c4d2892f0b46074c2af45a986c215f439f45a397ca18d439a87370c3215f42bd835f198d157e59a8a5d14ae1a8c52d8667134a3f4463f861704ad09561018a5d0d462c0c4f78b3514b6199c1d489a5125e1cd466b8c7f0af617c412a410394b6199c51f872914ce14942968aef138227bc1878d6f01ce1fbc4ec841d009e30044c981028013002425d85648a731ca4294cad90df9144652b8a5d14b6292450a89ef1f5a259a229c0e7060607fc22980188a0f408480f82fc88a714e4231411f8c32047c08d8da108a629e2279c01b20c2235226ec4dd0b1e38b2263c33b07360e6400c44858126023c2f144578d9a31e221bc753149d10b621684fc8817004c52b43ff8d7629aa1f6c35f1b9e38ba1e9cb0f003231140f98222879f19d45bc426b87260c740d28a8f07a609ac33c43a1955a1e940598e0c82b3361c0ac42558dea1bf412a827f0ef50d9e2cb85a107450cfe36385af1ac90ca65838728859b16642b884c70be508360bd80d883af3a5452a418789a6180a0aac75714be05ea0a2cb35153903661d0875a8197424c000c20d01e601ac2ae80d90bba0004292852d0a562d9458a84df0ec61952000c20d000205140eb88bd10c2032c035855d00721474166869f0bba05545b284df0ec614f40c3856f0c1213cc0bd8b1504ee16a45b180d789c616b406b850e841b2bf42a0800101b240b40a281d711921e3445f8b03162201ac2ae85dd0d2208345b284df0ec634b41ac8b8f0ade1824309817b030a1b84169c3bd05461c62106c00101b240b40a281d7117e2c0c035855d007214742b98b8f1a590516035855d0bba19dc0a28b65041a14b42938afd162a08f4137c1611ec209bc00c420d80d6157401c851d028a2d942b9818781b240b45d28d2c82ab01ac2ae80390a3a15cc06c902d17f21674035855d007214742b980cb01b240b45c1869f0bba1bb418b819117f21cb42cc88c711922d8c441878d00f217ec77c8c64828b177433b806b0aba1a4426f876318e22b740bd836a819701ac2ae80390a3a036481680010bba1a441ae85790e72235446d8b2f0f1a075c33b81870e5a149406584df0ec631c419f817b054622ec30840cb81b240b4035855d00720d7428e85790e72235459781870e5a149416680cb0cba00040aa81d681970364816806b0aba00e41ae851d0af21ce446a8b2f05a501ae06c902d059a00045e285dd00d622fc46288bd16062a4c56f80cb0cb2009c33b8adb0a3a0d9c556820d086d032e2ee832916ca137c03588c90f1a22f456f88c51526036481682cd00022f1434880cb06ce2c44788814515b610dc1be81650e8e0eec35b8ec2828b00040658f11162217741948b6509be01ac464878d118a2a4c45f8b0301b240b41668bc50d220d7439c856f0af2051429e851d077a0a8c38b86b71aca18f42ca84090aca405422240cb830e032a194c2cd01b240b403588bd15be3b8445f8b030d3e025c18c906f16c50c661be8cd081970b3406c902d00d622f456f8ee1118a2a4c45f87a700022f145c1869f019619744c88fa90d422aec58d8c4f06fa0c643cc8b631c461fcc2518ad30c890c662ee80d9205a1a7c5c182cd019619743508959132201ac45e8adf1dc222fc5818b1b20e22d9426f859506ba1ce42b785790a7a182c28e8af5079e4192065c203019634b2144c35d0afa176a065c06b117a2b7c06c902d118a2a4c0008bc5059a2b6c6088ee111921e3445f8b03165e2e0c34f85dd0dda0d645c78d8b008a0df45b187a500b6032a0ebcb1100f9061e06c8289205901ae06c902d00d60a24396406b8652149400082cd0cba3c4406c806b02ab254c7c68139863e0552035c727059a197433280011e22196429285dd09be0f3c57e852b162a069c35080011f5226444ac80d9205a0b345c1869f0d2234b47db8463090a0c6413b82c103e61c5c14f818706fa0de4181813900d6070c68380ec834f106440c406b95fa177426f85e50d4203641668b830d3e0ba440b806b100a2b145b18adf1c2904e657e85dd09be1a840008fa91322256406c902d059a2f145c1869f0dda1c8c16b82d907da075c0358b630f3201843f98775107608e422b840b07fe1a3c3d188a280d704e403581a7100a202456f88d516361ce42ca856f0c150fb63ee87e10fbe1e943ba88390f421ffc22b840b07fe062c13e878d07d9061e02285e9030e202407d879d05d60bc43ef82d703ad12162e08f6088c717145d943cf8bba137c027844f0806101c18f83cf019e033403a81ef058e2f521e7c5dd19d2013c26f8741000233940d08075215e08f4708432981b240b4169c72b05130c2c69642618c820a2431e425f86fa3e120d1cc330e710366849804383462d941668001178a097c2ae804301b219744ac899103aa098445f88c5117a231c3d38a9315be220c04b8b1b1576166c2d382d315fa254c19482870506191441f868e86531a7c2ee86ed16c61e942be8e6a85a703640008f110cb2010c58a81430bb90abe0668110852f1064201810e84c3000406c8f110cb2010c58a82cd0bba09840a182211a59050e29d814284c30b3406c865d00023c4432c8043162a068c2ee852512a6013c6b7823d181234540bb831881b3010c58a81a316ca177406c872b0e522c44292852d0cee2bf40a1c04f1ade) (ReplayFast.packedGroup 6 0xf402085130f1e16842ea896c87070c741c98d5684ab00ec01e852d03222ccc396403f807e259210fc5c1125100fe4ac8383043e253401f83050fde10746ab8b0f04a900fe020803f19150e0e49c803f008225041888c8b12b10cc629b84e0843f259410f865d12b1087e10f896484470e541cf421f843e2544271822311262a4c46289590c2a0cc44b48b030e561cdc42882df12810cc60008968844700fc0208b5912b1087e4b2822312aa149c01c896d008200f42d08513007e087a111c53d12d200e44b686cb044625844b2803912da00fc02084df12b219745ad8c8b1526231447287290e8a14ac2ca89391e0609564a4823586162502111c03912da093c4ac421f90ce2a4c322421b8ce213d2109c6cb1eea0f947fc420d846a278a0d5cf350e69064e0b08d4080a7014c4ce41398d6e1c0449286130b2a14945678744822b135c67686088177163c6a4409d8cce1a4c71b40998cee137c638817b0e1a120416586df003206741e480630c1d01ee3b1821f18ea1b7c1064077859601da03cc6b70e1901de1908bd480af0c8454a4053813226044bc80bb00a6064a02ac2fb07da0c0a029c099130225e405d8115042625d402989850a5625c418f80bb0e56196402a843d1329015632e899080a704e404c8981017601ec03c807700ae014c02a809d10522cbc39586590a4624cc32e8a8a813b02744bc41398132084c4ba898d03561494296852712e204e44c241ab813226044bc80bb03271cb408ac8c90f1a02763aa89a08133015402b807700f201ec02985230132263408a81930356266404e89a083571494109897506362a044b8852b130a19dc26f81a71169064e02a805700ee01e403d80530a4625e405d838712fa06ac545865d0326382a0d5c393134a0dcc05d821312ea3d244cc821b028733bc395411580aa015c03b807900f6014c29180bb042625d408a872f1b5e086c4ca8f491331045602a805700ee01e403d80530a4604544d28099131a25e445f8143070e25f40c9c6031341050e02a805700ee01e403d80530a46084c4ba831b13420e0c0a187691331050e02a805700ee01e403d80530a4602ec10989750706266416583d1068a01ac6704115813226341098975063625e405d807b00f201dc02b805300aa1d9c1c984f102f63e0c64d897d1516268430188bf1b5d026604c89a0813f039c6e58ab71ade026e25e8b0e8133084c4ba831b12f202ec04c809b013a266404f897101b614b445f88c70bba1f1c4be8ead0201027e05d809b013e050c0c9872d134a231c44182230bf1027605d809d013e086c53386a30a5102ee0d589a104aa266405d898d060a084c4ba8979062225c410d81150a4a149c4c280e716fe29bc0278419055d045608a87290b9a0cc446243838cce1782198c8ad0d76373212ac9a112f20c444b880bb131a064c4d28223017626344bc831112e2064c4d281430136027c12a85f88287084c4ba86770285095605d898d062225c41d48305042625d403d807900ee015c0298055110221fc43e8b75165e180c56f897d0e921d140348eb707062a2c4c288210a4e1f0439486391b85050e10989750a4e050c4c242238b2a16846eb4193842625d4165809b013e1d043b2874f14e617342ca83450ae6308c39c41158ae61dc439440bb817604544b840bb8176084c4ba8979061626040d281931332086c39488c5115a373435b86bb134a1d9c1c98dd915e1086e333899083270c1405d897906162604109897500f601e403b805700a6015416587691502064c2eb8373070e2c3c1a289a512fa19e416a86590ce6095439485231516262445f88bd0c2a204c56f8d330662153c3a440bb817606ae4c0830b12f102ee05d8985042625d408a8b2912e10456188897881771c9c2928305042625d427f852b12e2013c0d28647022a033c0718551017606ac5a483d309a6120a0d5c21312ea013c32381a5022a038c4bc809d00f601e403b805700a6027c02a86831332088c29189a10d461bf445485e912fa0e1c19e81ab043631142008ba68177154405d81ef0f1201d435884d90c02113c33a8cf88f130b146bb4551880e100c03a80bb077f0b140f78d76844706943418999042625d40278115019e25e41df821312ea01ec03c807700ae014c02a8f1700ea26844be82c5044617a457583cf03c2224c4d28a8b16aa148a1dfc647034a013c35884d90c02154409781f3077d1dc6463888320f5194e3a7817b034a194a3aac3591b15084e4bc899d1342264418781d10cd61c243f682128bc3027404f85e08e7f0c3c6ae471d9b560aca38cca5d1bce0412383c31100611bfe301830f1c151ba637485790aee1e82374c7390e6a0d7435687a08d670fdc27e46858902018c341c53d1cc119f635b8ca48cf306940c984d719d61c6c6768063124912d60ad84b50c1d19462e1853115ee317428d46418c2a286a31ac965124e29ea303c7590eae0e540bd46039606032c04245dd8bba26722f4cb030d09178635185388bbb2c0c00080848baf0c3c188897512e20b2c1c98a8e8bab00e44a845a385861da40d2819307ae018c78c455f98ae1cd2288c37303450fb618f897e84ab19cc013410394ae14445248103118a22b445f8b3b16062cd452e86a314b6199c51f89a5125e27bc2d4855f04aa276443b8ab9061e18641f68e91198d)))) (q (q (ReplayFast.packedGroup 6 0x13c18f82af003207cc11582bf0522407472c41979276013c18f85251212038c53e886d0226044450e81e103de066450d80cd140a24d4201830b1d66112a011c93b009e0c7c292819715a206a4157802300320d0607188f8855f013c18f834100ea12c4201826903de41641574269845209a41154341880e134422741a983e608ac14882fa80472b44292893b032e013c18f802300320d040d440238a4a24ec18f804f00722894487802301c606644f98111140a0de406189352106288c18584c882ef345426184bb02ee044a0cbc58d019e1f740a681970ad2393c25d47dd863e33923d0c6710db2086c79e42a78d920a9a363c6c709e917c6049808f0975043627087e903d103760cd80dd021917b641a84f48b3f018441d449986da0f4a236c27b0ee10ec6039859e85ef0e748358b4c857b21bc50f4251908e13d2085ccfb08da12641f6810a81830bdc06042138a621952103cf9913dd010e51185311479001633080050c3a1b04455874511c6238460687a70c7a12840b840058cc21b0410983b101f2001444f88a10f4e2cbc46b88a90e521cd437a85ed0085001633087a1057a05b427087e909ae213427a86c102e23f5c00288d511ae303459788ad178e1cac37b81b5040e07a2002c7370e6a052c12884710a8e0fb4002845c8763198447188e111ca2cbc58187a7115a1ca439a81710dea11c42f884cc84270af433087a10d82215442c821309b2200c3a28d650ed63e541be88e1040e2c0c3d382b30e6e09447eb42bd8cc21e8430e86c10e8e2df47ba8b311ff2238c47088e508e212846068b2f16061e9c4568bc70e521cdc7eb86f70dea17c412883b1040e0af2109c61d107a13640b685b51eea084c20847a18c3a1b043ee88e518a636ac14187a117451f7636088ad15261bdc13d8bc68fb326e42958a1c8faf26dc2958a1a8f9311ec32dc14b0ba9008e32d80230262023c1cd82928f833c442af47bb81961cd232dc0912012060c09883430cb606fc4bb47ab9a0629623d4c0e72156368a3d2ca3b14423f6c2cb8039145d1e8681888a88ab7156c2ab81670aea10023cfc54f09c11e764ef84e313c119063208a1c8f3714a41e946e989b20f4a31ac5951d89014e02986e8823f014c31a403b8076014c08f479980a63df23c4c03b00a63a5a1d0c03b00a60e823c2c03b00a61eaa3c1c053007624fa255c053007612aa3c0c03b00a6207a3bec053007629c23bdc05300761f6214dc03b00a60a6a102c053040913be02984ee87f3014c01d83f88a93014c2a4448f80a600ec247404580a600ec02244c98076014c264443380a600ec21942ed80a60bb219ac03b00a60cd23bcc05312f51dd601d8bc28ee3014c3bd475f8076014c712436380a60d8a12bc05304ad042e01d805302151d5601d8be88b6f014c01d85b6823700ec029811a84b3014c01d82588e9f00ec72f40b38076014c059438180a600ec1c0468580a63c3a09fc03b00a604fa33cc03b00a634c20b3c03b02cd194e0298b0a8c0300ec73245e3807624322f0c053132d17760298ae48baf014c01d8d448bab014c56240298076014c01445cd8076374a2e2c03b00a636622e0c03b0f01004601d80108b4700ec3bc458f80a600ec43845518076014c6a7454f80761df2294c03b0ee913d601d805314f1138601d80530f511366029803b0f49135e01d80530f09120e01d80530f3d020601d8053010111160298782885b014c3d0406180a60182200c0530f390fb60298a8c87a7014c3cc439580a600ec3cd436794120d9c50242558982178a10ac9d5148a29648498a4d179a3372107c677088900fe0d2853b007e3982080c7650912083a021c477099901063b38652807f137c78185a3007b17042e28018807700f4182803b1292259401f895d12820c3c49e867503ee3d1a01ec043007e257410a894d18f216542108969007a255402088bd15be231458688bf160632fc4a88039173625b43a286b7017a040449e4215807a255402088bd10c225942938394807b085401e893c820304044a0404392d200ec4a4804312c908564b283d312c225643338215128108d621087f08083259411a8255127a01044aa83d312c2199c4ac43d38a7a00ec4a4803f12ba0b2c3b484df0e1a03a40ce8685073f3644308404184aa24f44b2872d0a5a010449c4255846a25943358958846b1cac4b2421592ca25a401d8949007e257439588bf0c0601a44a2420f8ebe00620c9c001197d01064b2803f12ba149c020410192b22594335820e80832dc44a6403b92ca08d40208939007625b401f895d007a24f40fb831f0cea03fe10a82fa808300ec4b6803912a201044a684e312ca0c5c2958e071be9010601d896d12ca01044aa80ff12720c5c12a40ff807e257429a8d6f1c02064a020c03b12da00fc3e2895c807700ec020893c807b00f44b2404192ca0c5401ec9591aba19ac4628b0d041e250201dc03f12ba07dc33a839f07a6107c01d803d12720c7c5ee8506807b25344b2803d008203cc18b82550a5625fc4aa872d117a21842898ccd0b2a2bd44a8403b873e253401f895d12ca00ec01e804114fa2bfc4a08373060a0c7c49c82550a562e5c6738955117a231c4a8853d10c21f1c2c2851301fe04042ca80c3030a10b430543d3807e257433a8a68879332240748f30873f00fc7ab895c872b) (q (ReplayFast.packedGroup 6 0xad4295805b032906161a382d51676204c175832f074e03ec142833482bf0d1c16a830b11c623844748809165e204c3c6889b05d61cac19783a707723a8c1db820b028209e40af80ad0fcd00965168325145e0c2c0c28595004a289c3b185c302f6285c288872b0cb217a426f82c10436272c2fdc6651455061651685fb030a0c94517830b1462180c45f872d0a4a17bc513876315f117be2f780248bf70d1c1928a2f0616130c39586591462180c41383bd054617a450b8325145e17ec51380250b2a130c06d8dc08bf70ea42fac7630a622bdc07384df0ca917a6517830b0a221e2c3968a270a4a14ac3b189b309be201c38d86e102f63b5400c45cd8ff60ad2012c9f5145e009450b84c30f15009651789f506160ea428880db0e5626cc012880515be0fac519826f0dc236a42e2c58f145500965178a29004a19745b88a2a8a2327d4261c8bf0c0628c20e0c39d0dbe0704261817d0a21163e32e8a288b1b28bc39584a586162782246ca2900722922244c339057907c60c08790817f013c11380bf03e2006406680dc8243231c44181211b261e021c2c08107090b7642882dd091902d645f884f160615cc65f8f2101690f3630a8b5904c2043215fcb8f16be0d6440b83cd05e21c8c16b85550aa630c409e84a5091105c60e5817108b2116c15f4539910223544718c910be61cd439c85cd08f21a1228fc82f0b1d14461328ee50605058e1db81630779143629b84210ce21fc227bc7f901da147a26dc8bf0bd20e044f04337946e14b419b894713710a9652682031e2213dc5208a4f08fe0c1c6ae88c90f1a22f443088bf16762cd40e8856f123e0d6435782e91c5e0bc439182d705b218c4061814907ee0fe420084fd0f6a153c29280c907ba136c2998a37143a33cc189850d054a171227cc0cb150513de5208203075213dc27c8b3b117e2b1c52644f983a20c1c7178ab9149913de1ac8a4e859b017c1668d850d4a132c2b885390be617ec13f859d03220acc04088008493137c29e900302f60dac30882c9033a092400c44db8bca2904188891f09a31cac24ac433117d021e5278a37010e32fa0e4c2af047a0062090c8c7110622f456f85f4821711243d987cb171e236444188cf105a2354404874906fa0e2c1ac848900160b5c09082eb05d2155c06481c9021512265c788cf105a1d241be838b06b2112427087cb02ce155424a87bf05b204821b2c57b06c9044e0cd80e30225036663a848902c20362258ce0102c112be3ad8ec111091256056813d0241048e09187cb09e90d4e1a985d6891b2a8445886870d120b6c119c45b08aa08cc3cd446789a60062224caad071613d2209c0b307a50fce59684d920e50ec6266806110b10dde2098744857b29645298a4d0c3a1ae462442bb8fea13d215bc2bd1471094e0a88aec833f033c0cf422998f210842e786dc82ef1f5c72d880c822315bc06186b2821f1c8416b82d90c62008e00882b68013002449a80230a4e3f8c51a80011f2101de18782ba8013008c29385251276273403b8407001201d451a83f7019e067c49a8a090616043c20186170cee28d4027831f022221e482c8a3703de1974114872b038632ba087ce5b147101de01185270a4a273403b8a35001224ec027893509fa033c03a82531472043c504830b14ce22fc581902f1fc5043e01185270a4a273403b8a351276013c00484fd019e01d41298a390cce24d448b8fe3000210cc755889302ee013c08784b108122c3c6108ee3146d094e33b84db089d067e190849482ef2b440cf8a268013008c29389cd1fc601cc1258525146a24ec02789350012289c27180010c2e067c0bb83b11472094c33383768763013c1638a8882ef00040378073146a013c1d882c7146a28dc32e804f122e10cc44988bf0e560c141858bd502ee28240f082af18e62c3c6a68704876328dc32e86171472094c1bbc3f71c4e396c16f8bd0833f185c4e689170cb219dc33a8a39146e2a642198893115222fc6108b571746391c204827b05660ddc3fe85770af20fb2004c07300ee24ec2928ad1033e00242338b9507e6043a0cfc04f09623454257856480ef24ec18f856f1276013c49a80230a4e149426880771c9601d45138fe3080e1234271844f0cb219dc33a8a35147228dc30a8c390d461cd46b388d505c21f8a03bc4f90a4a24ec2688077033e112456883b08893013c1578852833f0b1402783ce80ef13e449d86770892008c29384f9127619dc51a804f0a22070c03b81e10a4a134451b865d1fc6163420184f7033d163651b8a35021e10245ac8893166a2d9455844f98a4a24ec268804f09f23962288c677058e08b2268c0cf02ae3392264c42d1001112e20f84d508990aee33581d10575008e011893513920c3c50d8a230cd60efe6ae8145828a22fa0cbc35905e238bc061863107ee423a011c1971436286433b8a1f0cea190450e86590046285c101890f126a0efc1d48a230ac21a8c00d84f31872222c46a88d703a6072c170882f115a1e540b384e909d61ffc29482b3106631821dfca1b1432287c50b8a051c8e22fc581801b14450afe35c81711fae361437b8785131d067e18f81111cb20efc82c4197833e24ec29281970351067e011893b009e0c7c29280cf0fba04440c28157033e24d427e8a050616100c82c8a230ac223d41ac85108353) (ReplayFast.packedGroup 6 0x241ce81fd052605e417e83050e6222fc59a87af145101ae0f08f788093032c76f4025945228c451780251456179432e8615145e093c39588bf16062cd448987bb18fe10145df4025804a01245038a2f18f2285c1488a31049e01ac28e80c111aa2cbc01889b3063e21e2060ca8313c101ae1488a31049e01245148a070bca28bc4e5809d0bde357451988bf166a2c0c4908a2f1452244c03587bb177e1f244b7409d89be1d8c3d04025809204e404e8291004a0e5c515867109be12140c1853d103a340425e812f0032325c18182fd14fa05f406080cd06450e5e5188025146616544608315849e28bc2c7872a804b0a443b185c90b8e012450388eb00490a464f08049140e28b4518902f160a0a4212ac1e10ed502762ca803d0b8628cc5188255145a1dfc516824f145e1cac4788a6d0782027212ac255007a060c18a8a2f1eba0c0c4e581ff0bf50c5612a81390a320a7c5144285898e094e129834284ab170c5198a2f1462093c2ca8d650d960a120c1c25503050a86517866b0cba272c7978a2a84ab01245038399004b27d401289e08307060c1b981390b2a01245038a2f02f6262c51984bd04aa28b4514829f0542272c18a8b191ab90a860248a07146604e42ca858d011222f476d8a2a853f28bc335865d139602245154255945e1654376829f0116095214fc049140e12945174255945e30ac5194139898204e435b8049140e1794517891304aa28cc2e1817b142e1b843728a2d14561984518824f0d2a0a84395425584aa272c0248a07145e0c5435b85950bd2359212aca2f0d6e1654518824f1aca09542e281f712ee03a212ac08b145d04e614f885e813b28b4517866d0cc2272c55e8a2a80930e5c0248a2d145e04e4515809d0d6e27841d48a290c2e09521d3c4e710a1095653688bf166a04dc4628a93115a1e9c33087af0d26396c34386f70d861e543408da6827304e42ea8a32827301245168a310d2a04e20a1c31d0a0d04e60248a2d145e027435b89e107521794045824f145e157c39588bf118a22f458188ad15be18ec39b83610285012604e8a2f13c21794489876904aa1a443808a31049e01242b781390c1e18240ce83a70a4a03a43958a2919c228ac45f8e8f1d56196a09cc09d0b2a04e451986e102f504e604e8255146201242b7824f0ed21adc5178139074e3592024c24f013a095438087030d221da4517855f0e6a2354597872d0a4a0e9c309842f0c22018c6c883d5053e01221d3c09d145e067407485c484ab12044e585ef04aa15bc51883a7117e2c0c3dd43a7945e27842408d5b1395095651789e10902272c18783e30e561da4518809d13c222fc30189f5074e09243418ec5033a09521d3c3e3145e278424089cb061e137c3b4809d0d6e14dc1d386090b2a35921f1c4810bde272a1e1c747028b0a0c1e1409d94520f8c04e8a2d1462278438689cb028a278439f8a2e87c702745168a2f0cd61c344e5409d813a28c20a1ca2f049e244c3a2874702860fb41f1885700fe36ac65e4143945e1bb423b808b0de902764f08143052222fc581863b16da0d8404e43e382da0f4c1f684d90ffa178c24e88950e390f0e344868b0c4611c4251849908b9050e0a183c314650276517824f0dda179448982911b6622fc5818c270f32027451443c38ece1d62148c24f0dda0a421e0ca2b03ea272a0a1c143072f093c518414382860e5c1c98a3306e61bb41e1414387c60e4c5198143145a0f0414843e3872628cc1b98769145a0f0e6778290878328c448984db0c81050e5178a3102863c7c38d86910cb20f8c395439789be28b2148ca2f01161caa0a1c29102860f041cb8466878328cc0a184c509be0a8c5178a2d01161cac46288ad1b661bea0a1c3c306e628bc1e0808b02850f8e45f8b03070e0f8a0a1c1430c0e28ca0a1ca2d028628ba32ac6031fa90f061e0829102f628cc2ca82cb13960dcc4f08a2f14522c6439f43c18596272c1e083c3145e278430885251462357c45f86030c830e1c4fa45ef945e17a63358a288bab1d9c38587510c0e1b8c00c440582960d0612d8acd0ba90a162868a2a849f28bc4f0830b061e0c444e589b3080a289c50389e1145e15040cf83410a2228b40d486590cea28ac5148285049e28cc2f4800901ce264c13745e98d461ca48588e35117e074c12b41a98a82067c1a081a88a23150433b81c8868306641a04405945e0c2c5038305061e272c18889b3080a180c4fa8387193628ac5408a2d0cc22c0c59a828514521a8c261c62f05ce1cda202cb29034a23842618405090a1d9c6ec44c38a7e06942618a2b20ce067c3588a29145a01d412782c515d628ca261c1f70a7e06940278675033e1ac41348074880b16540bd8a330e8a1d241b98a811b650ede01e8928874f28cc3b180d8866b05ec3b9432f8d46309c63f896f0c2e1afc23d83d30fe60db46d3868d036208e2160c6f71b621dc2142c615145109e6129833a804b130c0124185944e28bc004852d128e26ca012c025145e0c2c0b4ca67145100961928511145e00945198325075210140af8c4f068e0c2c1f58b2302460ee43968185101e28a2091c34705aa20a4413880910260bac19783a7050a05a4056813d02450616517802514660c941d4840502be2c8c1f58c4f145a0d1c18581650bde061441383b7095609fc3e987fb0f12))) (q (ReplayFast.packedGroup 6 0x3f2c1a28e731c5501966068b2f0e56121a010cbc5073a0bf418283030072023c0e081fb00ca0a7414a8f2906760d0c1a283c702a20c8c6788021019a07c42f8807b0bfa17fc7de8a611e6e13f41fb862d03722234462807c83e300e43f785350b863a842c9843109f9076e4df8a3d17f2284c3b285e71f7a429a0e0c08f01260e7401c8c4319fe0a6414241b994b2291419c8bd0835b2f1444e807c8347296478a8a44832307c427e843b03b501be149806f04f105561ce82fd0d4e0c0c0f781a3042e087403d819104ca05840e081550975068e7248cdb1ebd0646353807b073a0bf418f830303ee0c141928039004a3ca435b86df0032057403580cb053e235459781a3067206420d1c72d0e56254c32e833680d7291c0358a4e832300e4012874114b229148498a4d142228ec68c89bd0e6e3c540c888d70346228414184590709064e52c8a4513aa28ec4f588b314ea2a720bccbc500fa3c4445f88c516062a4c31f8a4f032628da0aac4b30e2d01be149824300de2bb206bcf7b003d02e601c839d04a6029c18281ad01a602e439688bf117a2c0c3d3886102aa158406b41558d6e034c01c80251a3a1e3c06b85470d1e1a2c30e8695146e1b6422140d781a600e439c8c27068a110c5a686df02f2006205cc039004a249c5108d190f4a28ec2718d1d10c62dd44278f330aaa154c350867f10a2324405c818481ab00e401280090e5a22f44308d1d140a277c2b08ba481571adc52c839d06060bf40f08bc1060a1b7c3718a55149e3a04123401f8676007c1a1406b8d6e296417e8303060a01aa045c759066a1d82026ca3d117221ea01aca5904061bb44df8a13062e288c295892b007200942718035147a22e4479872d17f222f446388c90aea15c443087c711061e3406b850f191a3da42fc80d508120554527840d0116133c5db885510ae216426c85290f661e5c31081e7046206e402682d70155055636c8088806b1d8c1b88a4f09be0e5c0aa8a7f0dbe00d21cbc763074a17243ad4157809e0c7c26f854302f6044c308860902ae14421b8c6d911ed03fe0fb80fe86670e4c257875b06660bec14e81608077186c01d43338eae297c0b0432f8b36371a160c03900490aee2ad85710aad0a8615d823882b7056c1b84253837e094c661429f997e1cdc4f1835914110a466fc8a9c82170d645c78c31184a233c36a818f15be042c1d7874884b306241be83b8849f00ac01682f0830b116c22a879a828f1fcc1b682391b4e1a2a04ac1d1157201dc174814709dd022e1f68c5a804b2784518808b140e28bc04a8025144e244c0608a290a3a061474489ca81830d641858ba50e5a33842be857b117a2cbc3508adf04b20fb418c837b018109362ee82d9074d06d60f481b5001e2ed210cc3790c020ecc3e583ed049a0cca04ac09513c1004600887d082d311d41fd4095812a28c209cc2d90a9d02560458a0706b228cc04a8a2b145228bc32e8bbf160a0862045ca3113c228bc12782911456022c09c872d117e180c4fa8b3500d2272c3848a28818307d42d284f48117022c0608a32811700943a085d9011606040ae859514620a4451589e1144e244c0fa8b3702d107d645f88bd16062b7c1ca8744811700941488a2b145e0e5c06085df0852130451481f5053e022a0fac291145628c44f08219117e2cd430189f500d22a744e540c1852228ac1cb81610dca28c44f08a2f14520304301834f117e203c10c89cb03ea0a82060ca29052228ac1cb816104ee0094518824f145e27841d48a27122627d40508a2d0116299c35188bf118a2cd458187a7115a16a406087091d560b0435e832e872f00941488a2b012a17621a4c3731dc50c5631f86430c3e1042148ca3113c20a444fa8603117e0c52148c025145e2784513891305220d245198315117e231445e88c716062a4c56f888319ae025c5148d0b186a1df41f685a702ca215c1cb87c287330a1c3c04397804a289c517852d00123ae44d94349852228b40808765004a22240e082f485230d24101829086eb132c5a94291945e2784127802514da231454988ad117e2c0c33083a9144e244c6e286b905222e8c31d8cd708d90d2651789e1049e009453688c5115a22fc3d38b030cc20c94513891313960d240f181e50d720a4434a86971fae335c2168374869328bc1278910852315ec34f855e82031d940808c3702c104063b28e7f02010866517824f0e5505a6517824f0e5905161458144803f054400f4139804a28bc63c8008818328bc514800112dd02560128095096217c406089f5073a04e40b489b3063a3c940a180a7025e12e40fe90590307100c1fa4169804a289c51881690af615f406089f50272028451689e1073a3b8c4e5824f145e02542588009122628a439688bf16762c0c61a81d107a610d43a78e3482d328bc06089f5027202845168025012a12c40048a31049e2e8209cc095096228bc0128009140e27845188359049e1cb445f8b03177e28a2060c025146228bc04a84b10012093c39688bf0c06278204ac09513ea030451686d9043228c45038a29049e0d246868025145e357439681851395030604a89f5145e28c44f0824f0c0622fc0b44095804a410c1ce82f51e521b8c36c8019012a029c1818179169a0f1c3b9409593c228bc79486d9145a07dc4e5866d004a410c3718019012a) (q (ReplayFast.packedGroup 6 0x28142a0811a8127013c134822b128e0d9c5028009141e0b4475e8a6501261be445e80d310c2144c20485410915049e68d830513ba278c18b89ab029e277c106812d024e013c0aa800082af19244f441558cea2bfc0328f7f0ac503fe33a80fe829f277418b89ab128e346a096cd1b03ee0002093c30b062e26ac07183051eaa0c04093818d0a4e0c2c1cd820711c62cbc5b7412786160c5c4d580e31a360c1457f411b809e19dc01a844d0122102461d84ac81172d9c304406583ee0f3c1348ebd193500064ee83171356346c032833100010196093802513ba045c18b89ab031a346c032894713be24d40964065824e277408b83171356063468d80651f5a251c0454065804a023c00e806510c6251c7fe88cf105a276c4f180250c3a240c4ef879d041a3da46be86790aaa103416d869f0d42046a096c08f13c60aa400e80651f46218c19486391ed1000609389dd062e26ac68d8001055205446024127822e063401c8127029a3eb2000c9df13ba045c18b89ab031a346c012879d025a27bc00e89db1f46053c4498b03000221ca0a7c317135604b44f7801d13b6080c0a781518cee08f43b18156829f187453189e9051a2094650863d16ae328c62488d511b6126c13d83ad076a08dc597882f021a1ca419685ad0a1205ba096ce1b11c62dd4606804f0a8604b4204870f029b27a44128004825b16ac6658727133d049e4ee83171356063468d830500723eb4093808b004e013c67484df0a863b4c08985bb096e12fc85785870ace182c0a681c88117277c49a89e3163a238c597808a824f2ce44a3411793da29641858a1281fb039c18f82fe81db198431f40d794aa29643248a4e81ab1cac396865d116e15fa05cc993042102ae18c838b09b1023e4f6857313c5022e3968bcb1dd101be7888ac680d729645008a47024e275a032cb03007200947d18ad513ee180c4f14047862e321201ac677029d007e33b804f0a863b4a00ec01d073a00e400f8fbd006a01bc12980d7014e08bc182804714b2291c6a98a55214e299c5b488bf01161e9c35b8688808f00e41ce801d006a01bc12980a7060a007c7de806500d6179c0238f9680d7019401c839d003a00d403780d7045e094c05381bd047e007c7de88c30116023c18f806b1caa1b9c07884c1024a1dcc17a406b814e0c7c1ce806b060a3cac7a8818105ee0bd41a2815b0ee633842928190811f1adc1828323035a038c7954047807200942f38073026a1cac2af88bf0ae62cd4023406580720e7400e803500de035c1178253003e00946f48a5300ca179c0398135032501ce0bd806c80cb294c04583390d6e312201ac1c1007200741ce8093050a0a6479480350be21d9c2ff85fd052a029c120801f1f7a01ac27e83f700e6416418f83ef026a376c7f281b900ca429a039c1c1007200741ce8093050a0a6479480350be217fc2fe82950ece01ac27e83f7014e0c14117801f1f7a0bdc191834500e6019415e8a47149e05dc85840738cea4062035d01d02b101960e08039003a0e74049828505323ca401a85f10ece17fc2fe8295014e0c14117801f1f7a2f1453084890e5622fc59a8b030e6e0d147db82f70c5a40743594035807200741ce8093050a0a54053830505323ca4120822f0382007c7de80251e9a170c5e287730bce01948538f97035a1f042b98a98803f007403d839d007200d4035806f01ae08bc00f86df0032038c077893b0171007e01c839d003a00d4035806f04a6029c18280cb003e01ec06980251e5222242ca818102c2008407880d511aa0c7c5228a4d13aa27ac63d8c1480d7032c00f8bc500f60e7401c80250126070437082850eca3ca41178241004217c446b80ed0a3222843468451030500d600e801f00f6034c1ce8039004a24ac52c8a471aa627b451e8a4f0cba00d404981c10dc20a143b28f29052a090450985950be20c2c07680e70a2e1cac1ed8159137e22e40ed88bf118e14b42b785750ae22cd43e384fd175203f41fb83d3018a34ac0e58528806b2964523801d003e293c32e807b01a60e7401c806f04a6029c182872b117a21840358f2905ea1b7c3b2801901c603bc01a832280d7296401c80250b2a05840048d1d1445007e03d839d00721b647948181096217c425d806f04a640e200ec39d0606007c64b81ff003a1b64794826516c10086065829e803b007c1ce830303fe007464b829303ee0bf418280391f7a04d439588bf118a2cd458188ad00d63ca417a86b70c961b8c00c812d00421d9c8508fcb068a38ac121807308d20fd41fb896f1f6d008600f839d0606007417e830503ee04d439588bf16062cd47de803900420092035c01f073a0c0c0ff801d05fa0c140fb81350e5622fc5818b351f7a00e4012817b00433e5c0238cbf206500761ce8303003e07dc8498a5903fe325c1498117003a04d40108f2905ea1adc03287671d61019652981350072064c0124021803e0e7418181ff192e0a4c08b8a592126007452981f7026a00e4012817b0325007601c802500f61b6451d8d191e5232fc2ca8161119e2884416801c803f0e7417e83050606078401c8025004206fc66181ef0686007c1a2817d08723ca403d86b700d605e45228d1913aa27ac0e88214804300845e2839d05fa0c1418181e10526080435381551f7a10e40458a610d6e02ac032889f11aa) (ReplayFast.packedGroup 6 0xfca14fcadf162e02aa14ec45104f5095612a8f12852b1d1c3698319164613d2102c269040a0062146c30d137908f60b384008313063c0c486e8847727ac6f188f713a9019e4da80671361070634a8a5281ff01640e089e301fe27a403681a186e2027207fc9e513d601b44ee81c10cce336407f8a67117e231458188ad0342270c64c8a77093e240c6f989ec834327ac0d080ff14ce22fc5818cd90382278c02c89eb03ee08ec17d831f135614ac3e289de847701b44ee839d047503fe02c806d13d60c1407f8d1a8477276c76f89ec834327ac3338729117e27b4581806d0dda00740d041c180da27ac2f28027038227a4160808f13da30e44f241c180da01644f585e5004e1b640d788bf16060b0401089ec835f27ac2f2872d1b5224d202cc9eb13ce279432e806d13ba0b0411d805913da0704065855f00f6023a02cc9eb13ce279432e894f13d230147b98a671ef22c4c45f88c5035e2cd4456879500b22fbc3f2423b93d601b400041c193d6279c32e89ed00023e8c62b8bbe82ef187475286ce80db01b40bb89e913d6070411d80090e5a08f40368177078a27a211dc06d02ee04044f441c1858201b40bb89e913da04044f189eb1206277c10680b480db17543b3806d02f607044ed81290b86277c14682c109c6279c30e8c0501be27a44f589030e5222fc45e89ed19b20b742bc823a8447088c0bd428d8ece27ac29589ab034a0804039cdd900e505de1c986ed13d6278c146817713ca0a7439482950e550a7616088bf1606006c4f6428d93d6278c1608009051a22fc58188b313d90a364f586ed0e520a3432c866d01be0c1414cc43d13850a560a983051aad0a3639689ea847b27ac01383050726193a05ac4e3117e02d434f8f3283b30c440aa8603137d06867d18fca823707f456b40dd8dee11e437d40cf940a284429280090a56137c4d7804f089e101c05f80750342033c3ee40bf8b12107c02784df103a0b1c05f827103b21c5c06680dd01d100de4ee80271a360c444d78037023628140c683b68237009c68d811b13ba0c444d78037060a13fc33b804f0b12150c26f8ed3097e105c67c90af042e2d2430241138a86085c01cc2430c0900de4ee8311135e346c08d8027060a00dc01c8113076e2812089c543009e044c00c823d07ee283450786611be2282a11ec4ff09a6111c25f8417096e33e414684e304790a365068a0b0c2a283c1468a151e5227c4509908b0d460a464678084851b28345058a0f11962a4c4728849047b090c13d4037804e277418889af0a860c1468d804f0226046c5068a0f08122acc502828d047a111c269803700310a3628184e30a1619241d1423d82362834505861507ee2774507823d1816221c44688d7142622c416f8736847b1a4c507411d8e3a0ae202cc05b00b100ee08e803a80070b5c0014231870e08f2109c521042505860b08230800b1a5400242858a8a177a012c56b004909ee2b2802484f315a4012413382660092135c465004904ae0958024826304c401242698b9e0092132c5bf0049094e2dd8024848f16e401242438b0a0092102c5cb0049016602c8204848319a414840038006152211fce5d0f0508f618e88148463354c6f6422b8ae60cba114c35106a508761148d60842f150415742158ce20f22038c07109b9081e8538a5884031d9c13541ff805e0fe20fdc02d0ef107c661e8a2083b70e3c74c4143961e050a0cfc541033d0726338844a838b19d454b40998eca02620d3c533034d06fe0318492837b14f435841918a7e1b120c6c6770479060e1728a5883031f5c522417d8fb229320bccfe314b105de5a789ea82df071451d4161a14629620aac42b13fd054e2bf89ea829f347c52c41279a12296a07ec9531489037e53189ea814f037c4ea4039941e00de68d81f313ba0c444d78039081200dc07e8a04806f046c0c6866118422a4c4628a6511ca224c68d81f304ee0c14796811b031a187401b89dc8073046c0c6861d04ee19844ee8311135e009c68d83051566281401c8c2111262a4c46288e514ca049c01bcfad1eea2c6c01b816d0a0234cc3c040399a36009c4ee8311135e2acc502811b031a18740f982770cc20c140a78a65117a055450a8039004a029c271815282ab2b7c207861d16362aec2da850b21161e020a7cd1b004e277418889af1566281413b811b031a242c1018305024e3eb4282876b081a140c2828abf05b20b5c096c5c11da1049e0f98f2c8237277418889af004e346c1828091809e150c0898090812703a447b409183ee013c0aa40279a360c14093830b062226bc0138a0d01220196027867500c9024668d81270616009c50681f7062226bc47b8b710db203a41b38fad10da04b408b40278c6e049c1858311135e346c1828947009e0024502836701221964013802509c61ca445e88610a1e034c2a0884a8123346c093830b062226bc4a38305012607cc04880d301c631341b38a05001218dc504811b141e299445e886102c21e3c1d14091824e0c2c68d8311135e013c182814f01221504256414f8126346c0f9814f11a105863248a0e829f346c093830b062226bc08b814f117e180c5a2839b13e1053e4a3800905f104b61b9839b0caa27c2049c12706160c444d783051a360bfc049823d128e002431b80e3189a046e26a811b1062231c17c411b86ce))))) (q (q (q (ReplayFast.packedGroup 6 0x27b401686a31872299c2b788bf117a2c0c3d38adf0e6e052c023829d117a2b7c46288ad117e2c0c333890313da0e042bb89db00d227744908987155a0fb4252404793da240c4f289ef005a270c0238c3914ce22fc45e8adf0f4e01262b7829c808f30e43518a67117e2c0c39b814b117a2b7c333833f0702006c2bb804706c60f4c4c38aad09b1011e53388c5115a22fc59a8667055a2e6437e402d93de279448189ed13d200b44ee804b0cd6270c0fb8f0107b2032c0a381af13c6011c45f8b03124201243dd8bbf1a16276c0a5834507a606c411784c6808f278c023872d135635d449a41b1917e22f43d38adf0d120c6405941af93da032c1ec81f71e02277448185e50a1a02444ef89ab0a5600c467088bf068a0d6c7d18b030f4e1eec263865b045e11c4346414793da032c0a389e30042208c46a86b7165e06ba0a3c50d0122277c4d584e30b5614ac0188ce7117a0dcc430884514f9012e01689dd13de279448189ed0e5622fc45e8b3516061e9c490804b04060f6406587bb18fe2efc566814b07a607ec1b6800f036606c445882250a961a32025c02d13ba27bc4f2804b0422278c0f5848913da1cac45f8b031a16240c490855f0afa100441b89c3166a32740e389ed0e5622fc58189211a16240c2af857d07a60fb445e8adf06321e9c59a896f07220a54059837b028d07ae39589e31b1e22fa025c72b118a2c3445f8b03166a22f401689ef13ca240c4f685e50912157c39b804b07b20b0a025c14b13da270c4ee892113d2240c2bb805307da1fac3c98adf0c6e14344ef84e317e616ac1bd83ab089207ac58b852b009500b64f281c5138619ac39588bf16062cd41d489e5120627b44e184b70422278c68584890abe1cdc2be802d06c512de4f489ed0912157c1a0c56f03910b0e0a583410c5d0726338853d0cae403c02880e9039232941618018896b137c70744b39bd2121445844b180d227fa257c35f03a638ca252c4f507462cb4704449f88ce22fa06ec4b50dcd01fe03f8dab01b912760e283308937354c1034499838a2752249c9b51d7227da245cb2b0f01122669689ec807b0b2c386876906360b340cc81f3178200f45f3422d845a1202243c769070e120438682cb06362da40df82cd022a2f02242c2d5057111e61c389fe845b0b2c190822c88ef0d7c0e985bc84f3091c6b7827888eb0d842ed8149150d11b607f82d508d300744fc44679606117213cc2470a6e137c7d9860b04f21da483244658c2a2b6c3be421b83ee024c47b8ee710d9022e3b186d90ce2150c26f821b0e361c4c0bd826d0115024618f81c50121114e22989d488bb282c27c8a4688a71da4165831b059a024a226ca5d149227640e885d287af197c1d6c42714990e462d286d11ac90aee27484eb0b4615440c283ad05750b360ce839107ad07e629e844e804714b43338d6b059a07e42758022889713b40864447961e005a221c675035110f6587850688472134211443b83a221dc23a8c9c887326ec2968a38886b413c05344319eae04d2217c2471ba10a7607c83ff0b2a0a721f9c69307e510ae0e582e8875b16641d641cf82722142016c6170d3a00b2017c8bd15be0e2c1d088550e8a1b44463888310f500b60e7862e805700bc015802d1db2240a211c7a7166a108c5de442996e226da211cda707fd108650d81d51c35107e4ef82a91c35106e35b88f6882f0c1401b8d1b15fe038c049440f83e2286a202c13104ca09e2201c45b023d0fd61238928816f38743268983083602da1ccc16d07310f8e53083f502690eee1dd8ecf07710ec650883091bc60f8c4de40dd81ba0ec21f1c06513a906de0db81e8812b299c45f8b3b166a136404a810d0eee0f8c75340bd884202f401e8dd087f301944db43f5884214dc235867509ed0fce45f88c5117a2cd43d38891115a2b7c5d483ce825704ac03a43ef8ebe13bc37b43b187621bea1e7c0f918a61aec76e816d079d04e616b81388163063c05843e386ae13ba18bc13f0da21a1a01bc037062e425a032c31f00c90f561ea8a6703021cb21eac9e9137620345cb430b861600da1e7c2a115510f260e78c9c878f37f452b43c5931e1a32012c0251b0609e21b3c7230ab109ae13583668177069429f80ba8783195c5b98a8e876f31ec597882f0c5e0b8439543b58aba2a0c52e43b382da3bb21d7c59b1ac90eb62ce84f4874f31e47b386e50d990cae391832b0aa908ce84989270d0e08cc344421f843e41f4229409b9ade355c04d87ee874b111443a42fb870e07f417d8303063a03c2112c68d0d121b4422e41998cee0892072c19901c90e8e36486c6873b335c2be8c22872f165413d40e181c20334388438f8e8a2fb42f9422d809e19dc5ae827104590ace36482b2870b072c14d4371966a2c0c26140e581ca14ec211436784a609ea1a9c8bd15be231445688bf0f4e2cd435d874701f216540b68c791f12185c349862d07fe2aa476e898f050617b21a8c6630cc2275219aca4b1f0e03e2198c30f014d0cbe106864881bf1ca406f8b97065226e2196ca21062226c2194c31114ca26ea17fc2d505fb007450042f991c2352a00bd021002d0bde1c583a085eb1d8c3ae42e5889a12fc7694017802e006216ec19d01d10b6e3d48d6e83cf18745e3907f03ce06d2150c28305410b464708cb4857300744ff42af8716) (ReplayFast.packedGroup 6 0x4034842820b113502f6031802d017a29544e98a0f019b032c74440bd80c600bc0168637019a04240658427017904260178063021203340904109805a018c01780cd0ede0844500814f0e5622f445f8b35118e220c0048a231f362b7c3a286b7147a2d2c1b98a1313ae053c0848691040e10ec38f829f106504263388715051e3f4a066c42f005a033406582430ce2137c29e881d00a20424012c025026204cc074856c821322bc7d1873711aa233c5978adf0e7e07c430b89c7138a422c28083ea819b090c0a7872b117e2cd4802814f00a20fdc6a9863080a319c429e84df103a04bc27e80510212046c0664063838a018a07ac1cb054101ae39583d50cb2038a031c02f005a018c5238a43139e01ac0658427146a291c48d8a1b1f1200240b5872d19c222fc45e88c706be0d845818b3b15be21844418735071615ec0b483d3088a1dd427387b710b603243aa8b3f095203d42894183948e1cac45f8b030e6e0d7c45e8adf0f4e157c2be857b12360e440fa83950786148a0b4c86115be2cac58b852280d7090c0e44063805a018c09a8a55077e274a031c06300d60486338821c80d7018c017802d0c6e01ac06580bd80121cb445f8b030e6e1cd40a58c35118e220c45e886115be2cd405e866b11fe27244e680911a160f4c41e80fb0c661c7c30c8e9c81f7072c31380cf85c61dd442840bd80121cb445f8b030e6e1cd40a58c3516762cd401580bd13920744748859f193902f639688bf16061cdc39a8c35118e220c45e886115be2cd404888770c5a273438f8d0b169605ac595828b0ca502460a5847b0cb610042d088370f5a05a2035c06300121cb445e886115be22fc59d8211005a40145118f9b0e8a0e2c3a4806b0c2e081a035c92b07521a6c36882ed0e46122a031c02f048607242f2802d026a295449184d0805f00b4035802f148e292405e8a0b012228d403185730b362fe421440919486012c24f872d01220602031ca350b36291c48d8a1b001202d4396402f80d6102c0c1872b0e5a19640c8806303061cb4395806b005e0f8c051c065101900be035804b0bca018c0c1872d0a4a1cac32c802f00d6080c01680cf06b206bc02eca8311aa31ec40481b11506233c56f8aad06b22354404824f11b61e3441688d71142185c09087d30ff6062c13e805d08aa0654553868d01f61b4c36880a300660ad41508e9a835f032c017406383061cac32c872d005e01ac0318191843a002209dcb710871018e39685250e56196403180e3059e0f52071c321033e191c027846101c6085c00c4063819604ec4678adf0ed20b2c3868481008e1adc07480630e8e06746364183805e01ac01688bf117a2c0c05e8191030600820c8ca0f06b23f2a0c1c04b160619cc61a82f310c22b7c0658a830e6a242c50280cf0aee138c70d8bf30766104a0a4c8c7110622f456f88bf160632fc2b98691071d04ee39a856f008d03ae0158432805f01ac52a80bd005e1cb407581791aea060a075c04b144614ac04889be805f284c52a88bd01d6288c6ba804b18f222e40c18a3d0b2a00ba075c86115be138c2d58e1b17e61adc1b981f701120c0c2048514817b0714035404b8ce614f426f881d08d6012c05e406b805a01ac5238a49139e02b40758fb719c204ec09ec0091aea03f209dca4714162a0c46a8b2f119e2b7c55688db0f1a20b44048a430bca04f427185ab1346052409d857708aa21a20a4c05b039a0aac4d382f1077a0b640ca87d5019104f62868a1a82771cac5058a471236138c2d5813d0af20afc2aa820b02760ef209ec91b02420f4a075ca43148e03ac32c813d029228d209eca470ed207240a3856f1692018c39a82c9119e329456f86b701d2386c5648ac3143503ae5218a470abe15bc2b981c9146902b60658a4680d700b4035812714ba0efc4ec406b805a01ac05680eb0cb204d433588ff0322179429e813d138e0d645418ce111aa233c46d8c7b10122cbc56f882d0f1a2ab40d787d30ff606c413e818b00ba0654383850d081d06c612581d310ba2d2471780c30d6618ca0d7c121138d062e3fd886b07a609f42bc818b027614bc27185ab0aa904865568120832327340a4ccbf1046235435b8141965e1cb46d48008827b1da40e481470ade2d2403187350592233c6528adf0d6e03a470d8ac915862722075c72b0abe22fc2b980af966a397421940ad893601ae06580eb005a24ac0a789d7200a284c395806b117e22f44638325166a2cec4278adf11062ab4056869d029201d40c780bf0b360abc2fb40ad80ba11f423f84730c623b6438f861b0c323a342ac87cd015a153a03ac72b117a2b7c55688c90f1a22fc4278b3b166a24ac03a814906ae18a45fb82e90c6202bc09e81410e460b5c1b383b90aaa0f7c1bd85af0f3d0526556892b07a60486059896b074101d649580bf00e903ae07580cb029d03ae01680cb0e5622f456f83a901d605241088a3d1402166c57d838b024205e475c81828293295434881478ed219c40e484df1a522d22097c67109be07e2075d00514aa1cac45f8b35167600ac45e8adf109e0ea423f8341042228f4176859b075e2bec39182d90716166c1c8867b027d02fe0a4814b05e101d61d28582807314f426f8673009e02fc2c4844f080e01d401c8191133604ba025cac301d603a2023c68305ba1c32016c9ef13ca)) (q (ReplayFast.packedGroup 6 0x10e0068a4f0c2a197452e89ed0056080c2f2872b118a22f45498adf1882293c52e872b117a2b7c4628a93117e24ac6f387191aca1d1c204859502da1784423804d1446010c28d404d95b613843f487a71c36079c126402b805600342f28051009901a60b387fe80c70f4c0c287f303bd01460658bc51e2201f455c88bf11fe10ca026c0cb001a3c444f789e71386351c3958f791aca06b445f88bd03ca078c59a8b030f4e2b7c73d88d30e6e2a9c3a38327053500e65278c150d3636344958a930e320f74087402b801a293c30a900513ae27b478885e500fa081c45f88c5117a2a4c56f8a4f166a363423e861514ba2b6c620892b1bce1c646b287471b9234bc0b6834b0f02093403a85b6804727244f988ef15d21c22009c53d0ce2137c0e48147169209cc136871b01d206741cf400d801a0b040098a47004628d42b987bb11aa2cbc09e872c8047004c523800d01fe032c0118a43007200ac45f87c500a100e60ee872b117e00ae58185d508b9008e523807b13f239bc04587c50301004e00680ff058200e43338a67117e2cd45818b3b0056004c00d8432802700e43338a67117e2cd459d802b001a03fc0268a3d0026080c53388c71106231445688bf166a199c37682c11f7a354c0b0862f008e072c39184e30046288c5b889be809b00e4533800d01fe0b046a9804709c61f145114039801a0b0401c8063009a01a451c80cb197e2354597872d08722dc40044069801a1b6403488d5165e1cb422b8008809b00e400680ff0582013406587c5143e138c035c01d13fa0344148404d801a00e4026865900c61b6403d8763019601ac46a8b2f0e5a149404c84df011612d4038871b058e1ad2035c73701323e8a026c5e50099018e01c800d00c601ac09a86d900d2050446a406b80c600e400680ff0e5622fc59a8b0300d22a744e940698582032c0108cbf0142405a031c00d00c604d42ea809c80c7179401c800d009b03fc39588bf166a2cec0754039801a03fc1608a550db2354c009803908ae288c0bc84e30e5a011e45e908b05f900e66a982c100f6280401c84e3211622f4396852b011626fa01cc763005b19445114013801a03fc4eb801305fa0d344074013803a24ac6a982070d361a742008837029e03fc80289d71aba22fc59a86310582280416a8d6b07f500360168013001a292452e8a67117e24bc33386ed020600be2f28432801b004c016800d005e00e402686ed008e28d46c4816b143619d410e40478dda3ef43338c3914ce011c2bd88bf117a15f459a8b0315be023431d8e7700c2108a026c5e5007200bc00680130dda00b4023842f009a238c4708b2f160601ac22e404d805a004c006802f0072179402386ed1b1210bc50d8fbd048603e46298a910b2a16d4026832504f6114403188bf16061e9c343868b0c4a18ec150406380261bb4028c3d500d60192026c1c52019011e3768fbd0cce299c05788be807300e400981dd06a61caa01cc02f001a004c01685e503ba1cac45f8b030c762cd43768fbd1f961eec04683610cb61e6423d8e3712de3622017c00d0026291c53388bf117a2cd43d38adf148e1bb40b081d707fe03e46298283094611bc0b68250801b004c016800d005e00e40238c291469011e7b686a31872299c2b988bf14122c0c03490168073077439588bf16060bcc31d80390e56231c44188bd15be22fc023891b146a0fb42b9859b075e3ccc1d186ef210100e600d8038808f1aa42bb855e801b004c016800d005e01342f280390dda011c1fc404d805a004c2f2802f0072003433a80e3136e011e33a853d0dda36240548235143500e63338038805f004c5238a67117a2b7c07c89310b2a1d0a006c5e500261bb401681dd001a1cac19f88bf117a23245818adf0f1a00bc179863b0072011c12281ab14163edc0b18577130e148a023c72b117e2c0c31d82f3067e17941d4891b117a2b7c46288ad0dda362407c8c5300fe16c43c040398e5622fc581863b05e623144568b35067e3db43518c391cba15dc21683ed0802200442b8837099a327470486fd03a20aca017ca470026077439588bf166a00b43d789d68027013452b8013009a00bc51f892f1492297401689d9024e07446ae88bf166a2c0c61a8cd71d22100441b80cb193900be0178243009a295c52e842f144a014401c8047017a032c4e08fa3153501460178243009a292452b8a5d005a27640e480cd14290136017802d00c601440268a430126109c51a8a0b1436127c3c5404d80a2018c017802d009a028c52a8a0f06b23ef4048813b19c1028e017842f14aa00b40318a0f06b201447de80a319c101360288063005e00b40268093084e0246004872d117e2c0c61a88c7110622f44308b3501961eec6708a8306c2242c5028a090122342c30b896f0c6603ec1e940938a7a137c12181f7012609940ba860a809b0144031802d015a28f4509842714463e6c0bc878b117a231c56f888306322d2c3a283730da202cc64d8855063e0132056c02d005e018c0288203015a02f61218405012502b6509892b1402401c16a834702be313c1f58b230246421412f83b904fe12ac3fd82b500b6017c7518d3504310146031802f005a02f45238a43139e282c7db80ad1506338446a88db0a4a2024597878d0e561964084813d004b137c40e8243004a0142084ca0b13f2) (q (ReplayFast.packedGroup 6 0x3a4c643407380e614b403eceb9138101d6356857b0abd01ce1c3865d0e5622fc59a8b6b080204e41ed90870899014e32e872b117e185459a8b0300e200345b588bd15be2314549805319ae018e4a5846480a7197426840518cba185456d8e8f13c62cd45818071041a24d4648846500c2059442c87c28087001c4f180030cba003439588bf166a2dac5818023008615f43dd404393c627bc32e86150e5622fc59a8b0300e222f456f88c5152611942d382a91ac9000e01186ed000e00344f38a510072000c45f80d50e5601f4190865905962f5414b80e5033e2f640dd80e08007010c00680070dda279c01c8a3700a23c4400188e3165e014a001c00d000e1bb44f38039146e010c02885331e22180c4fd80030716017618d83871962106445a4003801a001c37689e7007213fc5818c35123e28dc6858cd7088a010c59d840100a2196478882cb000613b430183d306da1fcc3d382390e3e1a6434683e90449000e2cd81670006036c296814880a32c0c61a8b350e3e1a645cf825718fd010e00680070dda279c01c8a3700a23c4402188bf00a7027c06a404380a23c4448f8b030c06342c66b8c3513f6010c2004051923e1cac45f8b030c06342c66b8c3513f610041df89d1008733d448f813907b60c6c1c388b48073247c51b8f870012287439688bf117a231c5978b3516062cec56f88831922342c61a838b08020f4c41b80390e3e1c8c27287750396000c174875507f6364c39986328073218456f8b2b09f5008e003800d14ba008c0218039149d010e5008a4f0cba1cac45e8adf0c2a23145498c41147a39e445f82030f4e293c56d84e10fd2135c4268de7196a06d45e34041949e197439588bf0c2a34cc500803986363c4c0f08de71ef100ae58e8a2280470034527865d000e1cac4628615117e2cec59a89ed12560ea44eb9005040e084408c847d00720bb2003c00d0bca00ac16080ff0086197400380230e5622fc59a8b0316762dac02082f300c6014461a8a0f00a62a0c3f586ad080201740408125143d017632e81d10a7a065a020c00d005603fc021865d000e1cac4628a930082170c298851b0812409a020c65d0e5618541608a2309c6011a011c007001a00ac07f80430cba17943b380230082170c7c18e0b00a3197459a860316d601444fe40418056003407f80430cba382c011802b000e003407f80430cba0b042f28b3516d6014450f84e30081014632e80628083197459a86151f7a18bc07f8b0310a20b8c7e5402380561d9c003800d01fe010c17f80230ca21d9c30a82c11446138c42888bf1b5e14ac4df802d834a01ca011c0ff0ece0bfc52a82c113ae00b43ed4007801a00ac07f80430cba1d8c00380230196014406c804080a3197407f82c11c16185432e8b3516062ac454f885109c62ec450240419f46020a011c00700561d8c00680ff0086008c32887630c2a0b0451184e3008e36bc292852b137e137c33b804f14fe0b9438d817b058e0daa011c7630582008c016c4e30059008e30a865d01fe011c56340078056003407f80510132032c021865d00ba224c45f8daf0a4a008c2e1851b08122d6c35b82f51ec2001a011c041003a008a020c01d00ba22fc6d7852b0582138c03a89ad063a010203ac61505aa0d3c41788cd11aa26a459e873c80bb2cd43018c15003a2712028c02b013200ac00680ff00a222fc03e405193ae1d8c0218b35182a1a4412440438bca293c48f804314c21342021ca4f0bca1d8c0658043141a0d64541805119c223542928b2f0e56196426f8a7f02f60dac30882c7100e00640cd817315ee05f2021c099149e2744384888f15e6250c00e89fa80570034021802b00ba3b2a031c6150e5622fc5818c35166a1a8c61c8aa3163e1cdc56681cb029608f432d405d8bca298439588bf166a2dac219402b808600ac006806300ba197439588bf166a2c0c5b58075011727bc1da8a148103197439588c5152622fc30a84e31122214409c840d191609840f440758cba1cac45f86ed0406179403a807b8cba1cac45e8adf118a2a4c62088bf1d1e185459a8b0300e223243c6807b02ca0df477984c9077501ee32e861515b63104232808106ba200483185da80eb10cc4ee405d80c6010c015800d00ea22fc395872d0cb20174121827909be14940be803504a6044a02ec00d00c6010c5288075117e28344f3872d0dda00ac101852506b21794065805c80eb00344f38c59141901c6357873704b618ba031c043019600345e285e500c619742af872b117e231445e8b3516062a4c56f8b6b15622b3439b825b0cb6052c03d865d15561192031c0710ed201340068a5113ce247c038853100560b2c3b4804300c622fc470872b0cb2329424086b70e8a1d1c2ca83731d8a0c6c0df4063978a1da42f28b030f4e10cc3dd86590ade329408a86b70dd62a9c13b854b00c501c602180cb001a2f142f280710cba157c39588bf117a2cd45818adf16d62ac4566873704b6196c03a807b886627ba03ac65d0866107a038c02b0596010c006891f13ce294450e807b117e22f403a8adf0b560e2c038407b801a1cb4116817c80eb032c2f28b030f4e10cc61a87bb0e6e196432d8ca508e22f5a038cbc509c6018c45f88e10e56386c32c867c80c7032c58187a70c0622444288c350f760bcc16c857700c5013612182471d89) (ReplayFast.packedGroup 6 0x28ec4f58a59124e18dc30a90931b3a3aac003802311aa235c4678c7b181a228456f8b9f0c5e2a9c7eb8c41070a1d12011c8231d5618546858b9319ae15bc21683ed0fee008c2ca85a50b4e09ec27a84511ff22a9c1438389113d008e58d876b11c20a0481840078c2a0b54301834f119a224c47085bd15b62f1c6208e7903960432001c0230006291c4f2800d1482001c5218a6d117e180c23440238006291c0068a41000e290c0028a48800f003400189e5148e001c160846d178a032c0158a0b1f6e2a0c67088d5105e138c50d85f5058211b45e289e5148e032c5058a8311aa20bc2718a1b165e008c037402b8006291c00380cb001a2f1423682c10062286c271882f11aa00e401582c1148e032c50d84e3105e235401c8851117e1d9439781810492069405d906704461ad201cca47197e28d2018c101000d00ae04c8f10801719dc0d44007801a000c52089e5148e2924003800b005607545e280cb08ba235c46788a115be1a1c2108b1b08a2090c1cb402b8006291c0058fb71416001c2f28a49001a29044f2891b09fe07545e280cb08ba235c46788db11422b7c3c686871dc22c6c12f84a309c216dc22d854d027222c2005c003148e29244f2891b001a002c01581d5178a108401888e08057002c0038003148e29240068a4113ca246c0ea8bc5019600ac32c8f1109be069c01888e1157600ce1b990868063032c58187a705e61eec37886870aee100422d854b039d00ae3958d650abe22fc2a390468017001c3b480031492003452082430016286c0158f11045a3b144db8595118200c2015c2430ed229240ea86351ac9002e3b4804c800f000c5238a490dda003452089e5123628d40058a0b1f6e001c2cd85730456042c5c785db00122c0c0158f10800f000c523800b141628d4524800d13ca246c00380090181001e51a80071e22119c015c8bf0e5a008e4a380fc8017000c51a8a471492003400586591e220b2c0d480fd0e5a008c2cd81488047000c0068a350016196478881a901fa1cb44f28a49148e290445e8adf012e22fc5818cd70f4e246c0ea87bb01961d143a383650de2169c0a285228017000c524800d14821cac45e8adf196a000c00689e5000f291c52481d5019635942d38182800700340038003058203fc0058a4f146e15cc61c8a4b0f76032c46a80870f822cbc4dc872d00120634137400b800603fc1608007001a008c0058a3d0cba1cac45f8b3514aa04dc5b588c5115a1e9c42786151f7a05843ca81711625002e32e800d0e5622fc59a8b6b000603fc00582c08047000c37686150cba03fc1608007001a1cac45f88c511922cd459d8a930f1a2dac0058a3d008e2ea43918023142600ac1ab818f02ee0ba41de81d1039601a415a402b858219743958615008e22fc59a8ba911921e344628a930f4e213c59d82fd0cba0d1c44d817703960aec0b384590d361002011c003058203fc32e872b117e003459a8b6b0016185402384e30202288a005cb03019632fc2194003800e0034001810314c2029439588bf117a2c0c3d38adf0016293c5258c3900360122005c00d00062984003872b117e2cd45b588c90f1a22f456f88c5152622b476580a50206185456d8c410016174418c84d909c21fa4011875314aa35946c280ed07de16547cd809506ae35bc0db8d510b15008e5818c3519ae1df2005c0070006040c0068a610e5622f456f88c51526310430a8adb1d9602941d4800b0ea635943a385a700460c943c04023800e00340018a610e56231454988bd15be040c30a8adb18820294765800b0ea635942d384830b420ebc52a80ed1b72080c22580408017040c530872b117a2b7c4628a93117e2cd45b58b03014a30d466b846514c21cac45e8adf0b4e352a001c007001a1bb4001800b149e279c5288a0d0072008c788802b117e251c06a402b949e2c0c27c4023949e28341ac891f146e1cac03a85db117e22f44638b2f054a15f45818adf110601144e88c3506320dcc1bd83371b962a2c4ab89b88017000c003800d0cba1cac45f8b3516062dac045865d0e5622f456f88c5152622fc5818b350c2a002c4f689e313ba01c418c828908c9002e32e872b117a2b7c3768023147a284c019800b005500ce32e872b117a2b7c4628a931882185456d831909b21fec27088c90f1a22fc59d8b3500b60d5c0c7827d03a23634174813907ba267a005c65d0e5622f456f88c51526310430a8adb063213d43d988c90f1a22fc59d8b3500160d540e98f0510ba219416c8db51df1002e32e872b117a2b7c4628a931882185456d831909ea1ecc45f8b3b166a0fb45668ef70086002c0648032808726fc32e872b117a2b7c4628a931882185456d84f50f66138446388bf00861c8c84880771ac60f32021c3ed166a214416c8139047e07fc3f7847308121e8a011c6ed0046197439588bf16762c0c66b83611412176c03d81d1017d008e32e872b117e2c0c30a8b3500e222f456f88c515262cbc232802314120df402240238cba1cac45f8b030c2a2cd403888bd15be231454980628007001c00680230006197430a872b117e2cd45818b6b00e2010c0298a3f19ae01d41e98073144a157431787370103072c06740738cba01d439588bf1606335c3018a030c2a2cd40388b6b00e6185432e872b117e214459a8b0300e2335c03a8401106e)))) (q (q (ReplayFast.packedGroup 6 0x2a0c2de843311aa235c46781cb104e238440488a1105a097c10d89bd1b7602f42d584e317e6386c1c586d108060c5a00bc53102fe087c231907d002e00644cd8322809b000c52d802b124e296452289eb14220ce43768053009900d626f8677009e00d410b8d150c0901360018a4d14b20ce450880070bca27ac5228927212636740dc84770b7a10cc55281a30396209c44988e102ee013202ec9d5212623f2029c2d50c060de441388e10e923a6c3a3877b04be12ac13f81d103a61732025c387034a02ec18e8ff0808b10140f981ef00320a4c135813280830b2c18d8b0f151e066418083d1059a03c470c402b8752000c52d80070bca27ac5228a59124e00ac510909308ee10cc45488e10082294c6cd893101f22a4437b82430b6a36ac26c87fb023a1ebc4438aa10539010600189eb124e001c2f28a4514b210cc470909308ee37a402285ab09c62fcc70d838b1b3a1b4402081c513aa074454e85bd1b3e221c1b082d705b220b40c2813e808b001c3b4800313d6249c2f28a4514b210cc470909308ee37a41218045009627fc0e289d503a22a742de8887111a0d1455088d71726196c238860d0d19012e3b48635008101165268635163501064f58a59069e32ec1a584528057000c52d80070bca27ac5228a59124e10cc470802b14a601147e1402b8006001c52287690056004c0258006805727ac49385e514b210cc47088930a6229344cf892d1635001e00382c1000628ec4f58a4514b200ac529801b119e010409a8a61074e012651084e3096501060018a59148a27ac0158a531476001c160801b119e010452684b30326138c1d38a20808329643518a3b0582006c46a84af119e20b446b88a1115a31ec4938795163e05c4605402b800628ec52c8007058215cc4f58a45124e1bb48498de9090a1eec6b388db09c613ac274878d144204045088339122a205c0e881d30396059c29487ff0f6202c413e4007800629140038a1113d629640158a53150a233c56f8fc314b6010432c821d009101065088a59067227ac0208a5280931e946cd87448083296452d86a30b7a072c54288d5095e233c56f8a3b11ae22844568053079d00ae003800314b20ce402e8003148a296c003802b0092296419c8a11147627ac493831900821e9451083eb07161d148498a8311aa235c46d8c7b10122dd4450878d1bd21b4405984f509c220cc44c87f50f7a016c4ea81d10c660ba44c7872305ae0b6409c868d155e0f74189858080b718dc37682030cdd010652d8ef500b60102024c6ed14b20ce45088a3b13d6249c526865f0092238c47088e910122c0c3c68c351a16335c39b8031088a18ac3fe87b705d20bc413e82d91b6901265088a3b0632293404b861514b20ce44f5805321262a0c46a8c7b1b3a32d455d8aa51e2a0dec12e84f50c661fd40e981cb047100ae003876f0006296419c8a1114b628ec4f58a45124e00ac3d28a210092018c02ec05d11c1018e5268a210f4a284452d8a3b14b22f4c5a586b706e6424c47e8a8313aa25cc46a8c9b01120c0c5ba831f0812034c49d85128093185402488e311c223a46068b030f1a41fc018825909ea0dec36b8ea51649012630a86ed012e0c641c580490156138447e8a830b7a1fec46a88db03a6072c15a8c0d0f1a0f341de840d0bba062409c84e70af6359a02ecb030f55016e20d874480a72964301837907d6209c6f28414809b0a6c58d40498d5a1abc3488319012e1d2c3a280ab031213d435b83d300620e7446d84c50f1a0b4a008c011096100c661a8d0b19ae0fb2008ca59069e0d2465d4007800e000c0088a21147627ac5228a59124e00c401189ff212637a402488e311c231ec58187a70f5630d46858cd7068a01841e9883b01f618cc1c3833b045e0f12024c00314b600443d289eb000e00c4011874907161d1435b86d113fe19641d4878102ba0bec05b403194421e9452d8a3b148a29644938a4d0c2a424c6ce8b1d182e238c470857b0afa31ec58187a70f5630d455383d300c203ec41d8f3e800f000c0088a210f4a296c51d89eb148a2964003802313fe00c4021ca4513d629645108eab1bd2249c3d58d0b19ae0f4c02188e311c231ec0408c7e808729645228d0b13d6424c755892719ae0f4c1b68cbf0f560d146f487490e8a0dcc1ca815d038a3d2c17d89d5067604cc54e822f07b6221c550822480470714108400793d629644938a4d000e0c948498d9d163a23845818022800f27ac52c89ff0d32001a008c00300223f0c2188003002227ac5228a3b1f8629645298a5b1bd2010c022cef501f1010e75586a311c623845f58c7b04ae25ba020c3d713a900460018a4500560eb432c8a5b147627ac52c86370c2a197c4ea85330352424c6ce801110460c9402088d511ae233c63d88a115be3f5c553809716362aec12e85a70c66074c07a4041864a13fc52c8927186a342c66b842d00c21fdc421804111c6238460687a71fae2a9c140864509420f94208404180ba2c6a01cc039210e13540d34011937a197c4ea82cb0c2a27ac52c892713fe0f8416a8603010a031447088d5012e39e4404882f156a070c0e5831b033207cc008859b09d20e2c08f401189fe004410283db210e3d84587403394b2180c47080330e9100e635381db17e100ae0018a4500560eb2018c8d518f62a7424c402b94b6) (q (ReplayFast.packedGroup 6 0x4004872d117a2b7c15b8d4a8043000408180172022229c3608b3102d60dcc6ac8906802f005c160806d013e007400480010042293c5008a5514460b5433084e3194e18545234021801200045308729117e2c0c30189f912be27da00bc0010206005c4f389e9013e007e004832e802f000408180a514c2005c39488bf117a2b7c00f86031f6a3ae47ac8440803f0004081801701ae027c7cd4017813e0022005c12b2095000600b80010c6e002c08b801f13d6284411d8de306121adc36c80e913aa25cc4de909314b621b41cd8e6d13fd007e00b800b082e0002009d04f051a27aa005c0010026000431b80170016009c08b8a11067208ec4f5830706121b6407489d512e626f48498a5b10da2dc41b987a51975002e0008b090016296c00b8001038a029c4f5830d137a28ec52c8305148a10540e8802313fe3ae40a18f131e4a1b6c0fe9059084a193432c8c7f14ea010a005c0170002071410a84348003005c00080ff0016007c1858de31422275418481511379007e00581290001002e00080ff0582005c5e2800b004e045c6f18a11004212144ea830911aa26f416d8e3d1441002e00b80010eca0c141994001801600ac00f8001149a296c522861513d6005c4de830914221da418689d5059628844938a59060a1c34240853d0cee01340aa82d5069e00c408a856f048606fc27185ab06e6147a018c017060a1da416582cd0081007e01589eb002e00c46f1801f13a900c600587690056296c4f58a59009627fc30188e10ed20f0483383730b2a36743a6402b802e002c01880370ed2000401589df135614ac4f789e713ca2f2c45e8adf00722c6a018c0170062346c00fc001001614fc00f8677042e164401a403180161da4000802b13be27bc01885950b56090c6ff40318056279400589ef13da195c2b782a9182d00ae0058001002e0c44198830b045a26e44e0801706220cc4185822d13621da44db865d006200ac01cc5950b56090c7624031862223ec01789be8057238403c87448017000400b802b13d6002c4de83091422293452d8a5900622c0c3d3860313fe424c6ce87371fae0d143064031944228ec75d8a5a801700040158a4d148a288451d8a5b14b2002c19c8b7b1639002e52286151476296c4f58a59002e002c053865f16220dc475d402b800200ac4f386ed13de27944f6890300122f2c45f88c5117a231c5978a9315be220c028402b802e0cc418880010012009c00589bf137226dc11086150cba22fc06583708003005c018800114b227ac52d803914220ce4184802b07ea26f201cc9eb002e0c1401f89bd061a00e44ea40018062005c0008017060a00fc21a80398a62137c240805d007a083c24882710d690006185800080670cc4594830a806300c451d8a5b13d6005c02789bd061a0c244ea8a1100c6166c019867700ba14cc0d38ab70a36135401c4033a10e00cc23c406393d6005c4de830914220c344ea805d0a66146c0ed8204809f0c140738d6f0fde12f40278ea90509013e6b7853501ce0c14134820500c6378c256804f13a9018e0738eb9017227fa02ec419083a2c3c8434031802e009c1d4805d0062018c48189ef13ca27b44f189e7011e26ac0a9859b0a722cbc40d40638062005c02e8027060a0c444db89c1136a26e42cd865d04aa0c444da89c103b20b4201cc0ef050900c602e8017004e0ea4018890313de27944f6894f1e0e278c4f389ab103622fc46288bd166a2c0c5498adf00e2025c0128b03164e39e4232403180ba005c0138311136e27044da89b9002e10d427f867700620e1c01c40318cba185418888fb137e413c0aa81d905aa224c4708e85012e39e427084f50906210401888d5105e13b41f383cc80bb005c01383050135011e1608a23149e138c30e804680b70d3c722405380121cb445f8b3b0c060ac44fb89f30b2e02d2015ca4d124e29648498d9d0c3a2a0c46b88cf11422b7c7eb84590d0e2ab458d8abb0506116c2a384e102722b0200fc4df003d009655d8b1b07322f1a00bc007002e00ac0d0800314b227ac5228017000e1d8c6f49093149a00944ea802b0672424c3b182c114b219dc26f853d18e2084c0bd8a210c12138c2b784b30f0d00ae0018017000e00ac2ea8a4c8057000c00b90931bd227ac0038763148a009404c89d4804b12141608a5903a2233432f8d9f069e138c4ff80d91441005e01586ed003219640018a5b000e27ac5228a59124e0174508833900a627fc00b805b144227540e8853d004a16ac8498de9150623544678c7b10122b7c416863317ee044415f405b8006249c52c8a4513d6017450886ed0672014c4ff8007002e02f48498a21150616ac4678adf05ee226402d405d800e004e0e28769002501065e080408057001c0018019148a293429e865f13aa196452d89eb14b200ac4ff804d14220ce48498d9d03462a0c55288d5119e236c63d880915be1e340d8825f0e8a2aec25182a105ae10aa026c53d090d00ae26f86ed14b2249c301834f11c2014c50887690e1a120418d86b70e8a1d1c2ca8373037e182200cc00314b600ac00c8003148a27ac5088a590672294c35185bd03962a144678adf11ae22b423b88a107fa0f3a00cc00314b229144f5802b1422017400180070056249c52c8a4513d6296c50883390dda014c4ff804d002e28842f290931bd2) (ReplayFast.packedGroup 6 0x3400589eb14b6003c3d28015002600444ea4015800a003c3d28a5b148a002c0008a5313d62964221824113a9003e005800d000a3d5c6ba801313a9002e0028a3b14b2002c1608a4d0002003452989eb148a185400d84f3119e0b840078a2109c622c2007c00513d629140008a530582296452684f303a227540068393060a22d42998030801b003400785d5000d003e0028a4d001a000452989eb000e291453082b914b21a8c30a82c105aa180c1a78893001e2884271882f1c4e1c9446a83f715e61cec175856f018614f427e400f8b8614c4785851a801b00140008a53003207740e2800b800a00260008fc2800b001400585d50011002e002800d001627b2006c005001e003424e89ee801b003c006801513be005c4f28009086a0694053800113d2240c0028305003e276c010cb511e26050c11881fd1e2e4164203845f188d007e0028009060a00842d584e30d4619b4153802311522384548801f17e6129441a802511aa233c63d882d005600a42bc88968057017c1e4402987da15dc3dc832b1ace00ec2a9402580023c2439b85770451008e0028009060a0084351866d0bca000459a8b03094e3c242bc857707da018421e88571076125c2668c9d0bae08245f988dd0df90086121843d04a6134c4524017838a0012006c00f060a0014004817f088d002e24e800e8013002403680051c0a0cc40064009800200544f4800f060a002c0048005002e1ca432c866d0531005e005801513be278c0008103117a2b7c7188bd2802b003c24e80048017002c108800f066241e421a400f801a0012005cf57000b00144f68021001e007400783250002001452a89ed00160cc401188bd15be23145498a4f0cc20ea452e8eb914462a44012400f80020014005801704021f3a005c0050002295400b89ed000600cc511800b003a10dc52e8015148e293c330800f179600a444988e1020a14143a240298c2a000459a885105c23ef4317400f803a297419283f28017001450080050016288c1908017034a00a43b38aeb1bb20b140074029949e291c30a89ed05aa000452a8661086e297400a8bf5194e34cc2828893119500565238a4f0cc200545e585030a020dda00ac8c5117a2a4c56f81050a161d12005cb29002d001600b800100060c1400289e706620c444dc81a5001629443b3839315d6007402b8dd9058a05ec57880dd06dd002e00280170006279c19883111372002c0008a611482005459483a9064a1a8c50e891f0bca2e3421988a911c21bdc5488d4b209236ac2da8780802b002c0028a410d46005c00189e7062226e429f800114c20cc45948a1d034a0c3c1d489fb01ee0b5430183cb1152238446a8a9106fe007c40484d90fba1fec06182ef03a604747c94005801600a40058003002e0c440178015000a00ac00e8a2509c6292433086150d460edc46a873705be0b9c6cf402b805601f200ac0170016000c0028015005e0cc4000802d09c610fc501836914921854351805a805b0cc4220832d0ece00b200ac33116520c4400a89c0805f005c001802f06620e1c1828243008a3c4a017c2c100060c44187800b0cc2005c0028a0306d224bc4e08603112622fc39483f5144a123430a86a3010a235446b8c7b105e1e5458f850309ca139c0e5812d16b10016002800a80570e3470f402980b200144f7402391e229b44e8400b800227a40058923002e17945308729092a290a007c17b04cd002e00089e900160cc4001400b800227a400b8003062226ec5218033143e002c16084e31f7a01aa005c001002e000c4f48311137600cc50f8a4b1486185452b800b09c6003c0118850801f16ac17c400b8002295c00b89e900060c444dd81a50a4a00cc50f87dd01861c9c182800f070e00a42ca81bd1e2e311400540298006000400b8a430e4e352c4708001124600bc4f4402385be0004814400f8002295c5258a430c2a27a47da81ed05aa180c44988e120fe3a1400f84e1106e008c00781cb05de202c446862f0bd618c2011c203021a0f1a00fc5b51ae5005e00f89ed002e00864df83110005007e00b8001003e01b401a802102de273437f802a80430b040108029004210d4160857300450086000801d004100d600f806d0582005c00083a900060c444dd89b9136a23ec2b9803512760cb41948597117e22f44638b2f19223ccc43088830d562d0c0334035872601b400b8001210e00740ec88bf01be1494018c05d09e223b2015c01d13ed00a64dc8695010d007e0008103003e009e0a689e6803f0004081801700060c444dd80051371005e0008017003e27b41988a4f120a23145498a55004e0e4c0238a4f06a23c347b24027802e000400f8a55149e0d444f68331020610dc3e78d651d723e6a011c35118d5007e00f801d002e007c036833105820e0c0294021949627f44e986650dfd007e00b80010422040c010833113ce27a44ed8eb9003d00860008103002e084407983a90042278c48b8d7f146e28e40b78493139a35944828b31143216d445f88c5117a16cc3c08b03115a2a4c56f863b1e46123c23a807e8043000408180211d720024011820d02ae279a011c0011d72002439688bf1606335c45e8adf01e60ea400b80230c760cd439688bd15be39dc4638883118a2a4c45683510d8219240b583750b4e243c4e4802900c2079442183148047))) (q (ReplayFast.packedGroup 4 0x2a144678adf0a7a28843a0876d001218dc0328973001e0dcc83e839b17e6094c0c3400f80120004002806502b2015419e83431c72056c461826309fa041c113400b800a000c508800114a627ac52c8a45150a236c3c686a30e8200641bc800b1cd900360068009000210c2006c7410031000e0048001000a000c68d8065006d002e3798e9a80130024160800b001a28842718a4d00b20004242801d126e3ee2006c005001628440048059001a378c18489d505b626f2006c00b149a00045298a59000a0ce400480590582001c09285c313fe35bc4de81c1057a3ee41f0861d0d7208dc46b80c5018e2284119400b801200140058058801300240008005001a29744f78a5114ae285472388bf16060fc4541400d800a003408b8002801b0004013800500170c2c001400580020014006800b001e004470289d50402004a008c005001e0034008801309310046000800d001e002c1828005034a00440108e8680230714007c00d000a00047e1800f0026275452c89eb003a27fc301889314a6293453082751b89003e0028a5913d6002c0008fc3003a27fc1a78a53149a1ae43b38393148a1a8c5308a8f0546328a005c00b000a28ec0008a5314b2291400782c10036235463d8e050002294c52289eb0f5e2752007c00514b200045298a450d46) (q (ReplayFast.packedGroup 1 0x233c0058a5b0582012400180070016296c3e280088017000c00687410002294c003801912b6196409a800b13fe00140018a110002294c4f58a59148a) (ReplayFast.packedGroup 0 0x80050012000c4f583b1000a000c508800114a627ac52c8a45150a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h53 h58 h59 h61 h64 h91 h100 h106 h122
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z947,(R Z4088 u126 126),Z947,Z947⟩,(R u100 Z1720 100),Z2470⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3760,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1122 7),Z1926,(R u53 Z2712 53)⟩,⟨⟨Z552,Z3906,Z552,Z552⟩,(R (R u91 Z1373 91) u123 123),Z2171,Z2888⟩,⟨⟨(R u71 Z730 71),Z3989,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,(R Z2354 u42 42),Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z994,(R Z4129 u124 124),Z994,Z994⟩,(R u100 Z1780 100),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3806,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,(R u7 Z1971 7),(R u53 Z2762 53)⟩,⟨⟨(R Z601 u5 5),Z3928,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1418,(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨⟨Z778,(R Z4011 u126 126),Z778,Z778⟩,Z1576,Z2388,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z4147 u114 114),Z1041,Z1041⟩,(R u100 Z1841 100),(R Z2618 u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3860,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1196,(R u71 Z2004 71),Z2811⟩,⟨⟨(R u6 Z644 6),(R Z3947 u90 90),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1479 u89 89) u125 125),(R u106 (R u100 Z2264 100) 106),Z3211⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4031,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1621,Z2413,Z3428⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3716,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),Z1880,Z2652⟩,⟨⟨Z504,Z3882,Z504,Z504⟩,Z1271,Z2061,Z2841⟩,⟨⟨(R u7 Z691 7),Z3971,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,Z2311,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z898,(R Z4054 u90 90),Z898,Z898⟩,(R u1 Z1649 1),Z2433,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z962,Z4094,Z962,Z962⟩,Z1746,Z2482⟩,⟨⟨(R u71 Z308 71),Z3776,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R u70 Z1941 70),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z567,Z3912,Z567,Z567⟩,Z1387,Z2179,Z2894⟩,⟨⟨Z749,Z3997,Z749,Z749⟩,Z1562,Z2359,Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3616,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,(R Z4133 u114 114),Z1001,Z1001⟩,Z1789,Z2548⟩,⟨⟨Z368,Z3827,Z368,Z368⟩,Z1172,(R u7 Z1977 7),Z2767⟩,⟨⟨Z613,(R Z3934 u124 124),Z613,Z613⟩,Z1434,Z2230,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z789,Z4015,Z789,Z789⟩,Z1587,Z2393,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1056 u69 69) u117 117),(R Z4152 u114 114),(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1848 100),Z2627⟩,⟨⟨(R Z443 u42 42),Z3864,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1204,Z2019,Z2815⟩,⟨⟨(R u6 Z651 6),Z3953,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2280,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z850,Z4038,Z850,Z850⟩,Z1628,Z2418,Z3441⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3722,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),(R (R Z1902 u69 69) u117 117),Z2660⟩,⟨⟨(R u91 Z512 91),Z3886,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1291 u58 58),(R u57 Z2081 57),(R Z2856 u117 117)⟩,⟨⟨(R u7 Z701 7),(R Z3975 u126 126),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1510,(R (R Z2325 u105 105) u125 125),Z3310⟩,⟨⟨(R Z919 u27 27),(R Z4059 u90 90),(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1658 1),Z2437,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z976,(R Z4099 u124 124),Z976,Z976⟩,(R Z1768 u36 36),Z2486⟩,⟨⟨(R u71 Z312 71),Z3784,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2753⟩,⟨⟨Z577,Z3920,Z577,Z577⟩,Z1391,(R Z2194 u59 59),Z2903⟩,⟨⟨Z758,(R Z4001 u114 114),Z758,Z758⟩,(R u91 Z1566 91),(R u106 Z2368 106),Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3631,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1005,(R Z4138 u126 126),Z1005,Z1005⟩,(R u100 Z1829 100),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3833,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1181,(R u71 Z1991 71),(R (R (R Z2800 u114 114) u117 117) u126 126)⟩,⟨⟨Z622,Z3938,Z622,Z622⟩,(R Z1451 u61 61),(R u106 Z2250 106),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4022,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1598,Z2398,Z3412⟩⟩,⟨⟨⟨Z188,Z3682,Z188,Z188⟩,⟨(R u6 Z1065 6),Z4157,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1852,(R Z2643 u113 113)⟩,⟨⟨(R Z468 u90 90),Z3874,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1213,(R u100 Z2038 100),(R u53 Z2820 53)⟩,⟨⟨(R u70 Z667 70),Z3961,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,Z2294,Z3246⟩,⟨⟨Z860,Z4042,Z860,Z860⟩,Z1635,Z2422,Z3467⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3737,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u6 Z1914 6),(R u100 Z2679 100)⟩,⟨⟨Z522,Z3898,Z522,Z522⟩,(R Z1295 u58 58),(R u122 (R u106 Z2155 106) 122),Z2865⟩,⟨⟨(R u71 Z714 71),Z3979,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1533 u90 90) u126 126),Z2331,(R Z3315 u124 124)⟩,⟨⟨Z928,Z4077,Z928,Z928⟩,(R u65 Z1673 65),Z2446,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z4124,Z983,Z983⟩,(R u100 Z1774 100),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3793,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u7 Z1962 7),(R u53 Z2758 53)⟩,⟨⟨Z583,Z3924,Z583,Z583⟩,Z1395,Z2214,Z2909⟩,⟨⟨Z771,Z4007,Z771,Z771⟩,(R u91 Z1571 91),Z2384,Z3372⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R Z1025 u5 5),Z4143,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1833 100),Z2600⟩,⟨⟨(R u1 Z385 1),Z3841,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1189,(R u71 Z1999 71),(R u53 Z2807 53)⟩,⟨⟨Z633,Z3943,Z633,Z633⟩,Z1468,Z2256,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z814,Z4026,Z814,Z814⟩,(R Z1610 u64 64),Z2409,Z3422⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3696,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1073 6),(R (R Z4165 u124 124) u126 126),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u53 Z1866 53),Z2647⟩,⟨⟨(R Z495 u27 27),Z3878,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u57 Z1226 57),(R u100 Z2048 100),Z2837⟩,⟨⟨(R u70 Z676 70),(R Z3965 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1494,(R Z2301 u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z872,Z4047,Z872,Z872⟩,Z1639,Z2429,Z3473⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1113 7),(R u6 Z1921 6),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z537,Z3902,Z537,Z537⟩,(R u91 Z1365 91),(R u122 (R u106 Z2162 106) 122),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z3983 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1538,Z2339,Z3319⟩,⟨⟨(R u91 Z935 91),(R Z4083 u114 114),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1699,(R Z2460 u64 64),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z951,Z4089,Z951,Z951⟩,(R u106 (R u100 Z1721 100) 106),Z2471⟩,⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1124 7),(R u70 Z1935 70),(R u53 Z2713 53)⟩,⟨⟨Z553,(R Z3907 u90 90),Z553,Z553⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2172,Z2889⟩,⟨⟨(R u71 Z732 71),Z3990,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1555 u27 27),(R Z2355 u42 42),Z3327⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,(R Z4130 u126 126),Z998,Z998⟩,Z1783,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3808,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R u7 Z1973 7),Z2764⟩,⟨⟨(R Z602 u5 5),Z3931,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1427 u90 90) u124 124),(R (R Z2222 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z781,(R Z4012 u126 126),Z781,Z781⟩,(R u91 Z1578 91),Z2389,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1053 u69 69) u117 117),(R Z4149 u114 114),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1842 100),(R Z2619 u59 59)⟩,⟨⟨Z421,Z3861,Z421,Z421⟩,Z1198,Z2005,Z2812⟩,⟨⟨(R u6 Z647 6),(R Z3948 u90 90),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1480 u89 89) u125 125),(R u100 Z2267 100),Z3231⟩,⟨⟨Z845,(R Z4032 u90 90),Z845,Z845⟩,Z1622,Z2414,Z3433⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3718,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),Z1883,Z2654⟩,⟨⟨(R u91 Z506 91),Z3883,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1274,(R u57 Z2076 57),Z2849⟩,⟨⟨(R u7 Z694 7),Z3972,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1502,Z2317,Z3298⟩,⟨⟨Z902,(R Z4055 u90 90),Z902,Z902⟩,(R u1 Z1650 1),Z2434,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,(R Z4095 u114 114),Z964,Z964⟩,Z1758,Z2483⟩,⟨⟨(R u71 Z309 71),Z3778,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R u70 Z1944 70),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z574,Z3913,Z574,Z574⟩,Z1388,Z2181,Z2896⟩,⟨⟨Z751,Z3998,Z751,Z751⟩,Z1563,(R u106 Z2360 106),Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3619,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,Z4134,Z1002,Z1002⟩,Z1798,Z2554⟩,⟨⟨(R u1 Z370 1),Z3828,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1174,(R u7 Z1978 7),Z2768⟩,⟨⟨Z616,(R Z3935 u126 126),Z616,Z616⟩,Z1440,Z2233,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z790,(R Z4016 u90 90),Z790,Z790⟩,Z1589,Z2394,Z3386⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3668,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1057,Z4154,Z1057,Z1057⟩,(R u100 Z1849 100),Z2639⟩,⟨⟨(R Z446 u42 42),Z3866,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1207,Z2025,(R u53 Z2817 53)⟩,⟨⟨(R u6 Z653 6),Z3954,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2281,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z854,Z4039,Z854,Z854⟩,Z1632,Z2419,Z3443⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3725,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),Z1905,Z2662⟩,⟨⟨Z513,Z3895,Z513,Z513⟩,(R Z1292 u58 58),(R u57 Z2083 57),(R Z2858 u117 117)⟩,⟨⟨(R u7 Z703 7),(R Z3976 u126 126),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1529 u90 90) u126 126),(R (R Z2327 u105 105) u125 125),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R Z924 u27 27),(R (R Z4060 u90 90) u124 124),(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1659 1),Z2439,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,(R Z4100 u126 126),Z977,Z977⟩,(R Z1769 u36 36),Z2487⟩,⟨⟨(R u71 Z313 71),Z3786,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u70 Z1951 70),(R u53 Z2754 53)⟩,⟨⟨Z578,Z3921,Z578,Z578⟩,Z1392,(R Z2195 u59 59),Z2906⟩,⟨⟨Z760,(R Z4002 u114 114),Z760,Z760⟩,(R u91 Z1567 91),(R Z2379 u126 126),Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u53 Z1013 53),Z4139,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1830 100),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3835,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1184,(R u71 Z1993 71),(R (R (R Z2801 u114 114) u117 117) u126 126)⟩,⟨⟨Z625,Z3940,Z625,Z625⟩,(R Z1452 u61 61),(R u106 (R u100 Z2251 100) 106),Z3178⟩,⟨⟨(R u1 Z800 1),Z4023,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1601,Z2399,Z3413⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3686,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1067 6),(R Z4162 u124 124),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1854,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,Z1214,(R u100 Z2042 100),(R u53 Z2821 53)⟩,⟨⟨(R u70 Z668 70),Z3962,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,(R Z2297 u61 61),Z3247⟩,⟨⟨Z863,Z4044,Z863,Z863⟩,Z1636,Z2424,Z3469⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3742,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u6 Z1915 6),Z2680⟩,⟨⟨Z527,Z3899,Z527,Z527⟩,(R u91 Z1353 91),(R u122 (R u106 Z2157 106) 122),Z2866⟩,⟨⟨(R u71 Z717 71),Z3980,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2332,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u91 Z929 91),Z4080,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1679 65),(R Z2456 u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3606,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z4125 u114 114),Z984,Z984⟩,(R u100 Z1775 100),(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3801,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R u53 Z2759 53)⟩,⟨⟨Z590,(R Z3925 u114 114),Z590,Z590⟩,(R u91 Z1406 91),(R (R Z2217 u105 105) u123 123),Z2910⟩,⟨⟨Z772,Z4008,Z772,Z772⟩,(R u91 Z1572 91),Z2385,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1031,(R Z4144 u124 124),Z1031,Z1031⟩,(R u100 Z1837 100),Z2613⟩,⟨⟨(R u65 Z396 65),Z3854,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1190,(R u71 Z2000 71),(R u53 Z2808 53)⟩,⟨⟨(R u6 Z635 6),Z3944,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1476 u89 89) u125 125),(R u100 Z2258 100),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4028,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1612 u64 64),Z2410,Z3424⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3701,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1074 6),(R Z4166 u124 124),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u53 Z1869 53),Z2648⟩,⟨⟨(R Z500 u27 27),Z3879,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 Z1234 57),(R u100 Z2049 100),Z2838⟩,⟨⟨(R u70 Z679 70),(R Z3966 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1496,(R Z2302 u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z895 u90 90) u114 114),(R Z4049 u90 90),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1640,Z2430,Z3477⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3757,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),(R u6 Z1923 6),(R u53 Z2703 53)⟩,⟨⟨Z540,Z3903,Z540,Z540⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u122 (R u106 Z2163 106) 122),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z3984 u90 90),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,Z2343,Z3320⟩,⟨⟨Z937,Z4084,Z937,Z937⟩,(R (R Z1715 u36 36) u42 42),(R Z2461 u64 64),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z952,Z4092,Z952,Z952⟩,(R u106 Z1724 106),Z2480⟩,⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1126 7),(R u70 Z1938 70),(R u53 Z2719 53)⟩,⟨⟨Z556,(R Z3908 u90 90),Z556,Z556⟩,Z1375,Z2175,Z2890⟩,⟨⟨Z739,Z3995,Z739,Z739⟩,(R Z1560 u27 27),(R u106 Z2356 106),Z3328⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,Z4131,Z999,Z999⟩,Z1784,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3823,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1168,(R u7 Z1974 7),Z2765⟩,⟨⟨Z607,Z3932,Z607,Z607⟩,Z1428,Z2223,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z784,Z4013,Z784,Z784⟩,(R u91 Z1579 91),Z2390,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1054 u69 69) u117 117),(R (R Z4150 u114 114) u124 124),(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1846 100),(R Z2620 u59 59)⟩,⟨⟨Z424,Z3862,Z424,Z424⟩,Z1200,Z2011,Z2813⟩,⟨⟨(R u6 Z648 6),Z3951,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,Z2276,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,Z1623,Z2415,Z3434⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3719,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),Z1889,Z2656⟩,⟨⟨Z507,Z3884,Z507,Z507⟩,Z1277,(R u57 Z2078 57),Z2850⟩,⟨⟨(R u7 Z695 7),(R Z3973 u124 124),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1505,(R (R Z2323 u105 105) u125 125),Z3299⟩,⟨⟨Z905,(R (R Z4056 u90 90) u114 114),Z905,Z905⟩,(R u1 Z1653 1),Z2435,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,Z4096,Z973,Z973⟩,Z1760,Z2484⟩,⟨⟨(R u71 Z310 71),Z3780,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),(R u70 Z1946 70),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z575,Z3914,Z575,Z575⟩,Z1389,(R Z2191 u59 59),Z2899⟩,⟨⟨Z752,Z3999,Z752,Z752⟩,Z1564,(R u106 Z2362 106),Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3620,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,Z4136,Z1003,Z1003⟩,(R u100 Z1826 100),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3829,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1176,Z1979,Z2770⟩,⟨⟨Z618,(R Z3936 u126 126),Z618,Z618⟩,Z1445,Z2242,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,Z1592,Z2395,Z3388⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3670,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u6 Z1060 6),(R Z4155 u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1850 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u106 Z451 106),Z3868,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1210,(R Z2033 u36 36),(R u53 Z2818 53)⟩,⟨⟨(R u70 Z661 70),Z3959,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,Z2287,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z856,Z4040,Z856,Z856⟩,Z1633,Z2420,Z3445⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3733,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),(R u6 Z1909 6),Z2665⟩,⟨⟨(R u91 Z516 91),Z3896,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1293 u58 58),(R Z2086 u42 42),Z2859⟩,⟨⟨(R u7 Z706 7),Z3977,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1530 u90 90) u126 126),(R (R Z2328 u105 105) u125 125),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z925,(R (R Z4061 u90 90) u126 126),Z925,Z925⟩,Z1661,Z2440,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4101,Z979,Z979⟩,(R Z1770 u36 36),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3787,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),Z1952,(R u53 Z2755 53)⟩,⟨⟨Z579,Z3922,Z579,Z579⟩,Z1393,(R Z2196 u59 59),Z2907⟩,⟨⟨Z761,Z4003,Z761,Z761⟩,Z1569,Z2382,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3633,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u53 Z1019 53),(R Z4140 u114 114),(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1831 100),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z382 1),Z3837,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1186,(R u71 Z1994 71),(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨(R Z627 u69 69),Z3941,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),(R u106 Z2253 106),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4024,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1604,Z2401,Z3415⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3689,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1069 6),(R Z4163 u126 126),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u53 Z1860 53),(R Z2645 u123 123)⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,(R u57 Z1223 57),(R u100 Z2043 100),Z2823⟩,⟨⟨(R u70 Z670 70),Z3963,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,(R Z2299 u61 61),Z3257⟩,⟨⟨Z866,(R Z4045 u124 124),Z866,Z866⟩,Z1637,Z2425,Z3470⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3746,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,(R u6 Z1918 6),(R u100 Z2683 100)⟩,⟨⟨Z528,Z3900,Z528,Z528⟩,(R u91 Z1354 91),(R u122 (R u106 Z2160 106) 122),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3981,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1536,Z2333,Z3317⟩,⟨⟨Z931,Z4081,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),(R Z2458 u64 64),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3609,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z4126,Z986,Z986⟩,(R u100 Z1777 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3803,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u7 Z1967 7),(R u53 Z2760 53)⟩,⟨⟨Z596,(R Z3926 u114 114),Z596,Z596⟩,(R u91 Z1407 91),(R (R Z2219 u105 105) u123 123),Z2911⟩,⟨⟨Z775,(R Z4009 u124 124),Z775,Z775⟩,(R u91 Z1573 91),Z2386,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z4145 u126 126),Z1032,Z1032⟩,(R u100 Z1838 100),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3858,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1193,(R u71 Z2002 71),(R u53 Z2809 53)⟩,⟨⟨(R u6 Z638 6),Z3945,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1477 u89 89) u125 125),(R u106 (R u100 Z2260 100) 106),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z824 65),(R Z4029 u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1613 u64 64),Z2411,Z3425⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3703,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1076 6),(R Z4167 u126 126),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1874 u5 5),Z2649⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,(R u57 Z1235 57),Z2051,Z2839⟩,⟨⟨Z686,Z3967,Z686,Z686⟩,Z1497,Z2304,(R Z3261 u125 125)⟩,⟨⟨(R (R Z896 u90 90) u114 114),(R Z4050 u90 90),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R u1 Z1644 1),Z2431,Z3488⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3758,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1118 7),(R u6 Z1924 6),(R u53 Z2704 53)⟩,⟨⟨Z550,Z3904,Z550,Z550⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u106 (R Z2165 u105 105) 106),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3987,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1544,Z2345,Z3321⟩,⟨⟨(R u91 Z939 91),Z4086,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R Z1717 u36 36) u42 42),Z2464,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z4093,Z956,Z956⟩,(R u106 (R u100 Z1730 100) 106),Z2481⟩,⟨⟨(R u71 Z303 71),Z3775,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),(R u70 Z1940 70),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z564,Z3911,Z564,Z564⟩,Z1386,Z2177,Z2893⟩,⟨⟨Z746,Z3996,Z746,Z746⟩,(R u91 Z1561 91),Z2357,Z3331⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z1000,Z4132,Z1000,Z1000⟩,Z1786,Z2545⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3826,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1170,(R u7 Z1976 7),Z2766⟩,⟨⟨Z610,(R Z3933 u124 124),Z610,Z610⟩,Z1430,Z2229,Z3072⟩,⟨⟨Z786,Z4014,Z786,Z786⟩,Z1584,Z2392,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1055 u69 69) u117 117),(R (R Z4151 u114 114) u126 126),(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u100 Z1847 100),Z2626⟩,⟨⟨Z433,Z3863,Z433,Z433⟩,Z1202,Z2013,Z2814⟩,⟨⟨(R u6 Z650 6),Z3952,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,Z2278,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z849,Z4035,Z849,Z849⟩,Z1626,Z2416,Z3437⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3721,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R (R Z1901 u69 69) u117 117),Z2658⟩,⟨⟨(R u91 Z510 91),Z3885,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1280,(R u57 Z2080 57),(R Z2855 u117 117)⟩,⟨⟨(R u7 Z700 7),(R Z3974 u124 124),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1509,(R Z2324 u105 105),Z3300⟩,⟨⟨Z911,(R Z4057 u90 90),Z911,Z911⟩,(R u1 Z1655 1),Z2436,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,Z4098,Z975,Z975⟩,Z1763,Z2485⟩,⟨⟨(R u71 Z311 71),Z3783,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u70 Z1949 70),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z576,Z3919,Z576,Z576⟩,Z1390,(R Z2193 u59 59),Z2902⟩,⟨⟨Z755,Z4000,Z755,Z755⟩,(R u91 Z1565 91),(R u106 Z2366 106),Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3629,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,(R Z4137 u124 124),Z1004,Z1004⟩,(R u100 Z1828 100),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3830,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1178,(R u71 Z1988 71),Z2771⟩,⟨⟨Z619,Z3937,Z619,Z619⟩,(R Z1450 u61 61),(R (R Z2245 u36 36) u42 42),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z4019,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1593,Z2396,Z3390⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3675,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u6 Z1063 6),(R Z4156 u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1851 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u106 Z460 106),Z3873,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1212,(R Z2034 u36 36),(R u53 Z2819 53)⟩,⟨⟨(R u70 Z664 70),Z3960,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2289,Z3245⟩,⟨⟨Z858,(R Z4041 u114 114),Z858,Z858⟩,Z1634,Z2421,Z3446⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u6 Z1912 6),(R Z2672 u36 36)⟩,⟨⟨(R u91 Z519 91),Z3897,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1294 u58 58),(R u106 Z2154 106),Z2862⟩,⟨⟨Z709,Z3978,Z709,Z709⟩,(R (R Z1532 u90 90) u126 126),Z2329,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u91 Z926 91),(R Z4062 u90 90),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1670 65),Z2442,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z4123,Z982,Z982⟩,(R u100 Z1773 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z315,Z3789,Z315,Z315⟩,(R u71 Z1150 71),Z1958,(R u53 Z2757 53)⟩,⟨⟨Z580,Z3923,Z580,Z580⟩,Z1394,Z2203,Z2908⟩,⟨⟨Z766,Z4004,Z766,Z766⟩,Z1570,Z2383,Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3635,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u53 Z1022 53),Z4141,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1832 100),Z2594⟩,⟨⟨(R u1 Z383 1),Z3839,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1187,(R u71 Z1997 71),Z2806⟩,⟨⟨(R Z628 u69 69),Z3942,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1457,(R u100 Z2254 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),(R Z4025 u114 114),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1609 u64 64),Z2404,Z3417⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3690,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1071 6),Z4164,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u53 Z1864 53),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z481,Z3877,Z481,Z481⟩,(R u57 Z1225 57),Z2045,Z2824⟩,⟨⟨(R u70 Z674 70),Z3964,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1493,(R Z2300 u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z868,(R Z4046 u126 126),Z868,Z868⟩,Z1638,Z2427,Z3472⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3749,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R u6 Z1920 6),(R u100 Z2692 100)⟩,⟨⟨Z534,Z3901,Z534,Z534⟩,(R u91 Z1356 91),(R u106 Z2161 106),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3982,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1537,Z2337,Z3318⟩,⟨⟨(R u91 Z933 91),Z4082,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1693,(R Z2459 u64 64),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4128,Z992,Z992⟩,(R u100 Z1778 100),(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3805,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),(R u7 Z1968 7),(R u53 Z2761 53)⟩,⟨⟨Z599,Z3927,Z599,Z599⟩,(R u91 Z1409 91),(R (R Z2220 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨Z777,(R Z4010 u124 124),Z777,Z777⟩,Z1575,Z2387,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1035,Z4146,Z1035,Z1035⟩,(R u100 Z1839 100),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3859,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1194,(R u71 Z2003 71),(R u53 Z2810 53)⟩,⟨⟨(R u6 Z642 6),Z3946,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1478 u125 125),(R u106 Z2262 106),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4030 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,Z2412,Z3427⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3706,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),Z1879,Z2651⟩,⟨⟨(R u91 Z503 91),Z3881,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1270,(R u100 Z2054 100),Z2840⟩,⟨⟨(R u7 Z688 7),Z3968,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1499,Z2306,(R Z3262 u123 123)⟩,⟨⟨(R (R Z897 u90 90) u114 114),(R Z4053 u90 90),(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,(R u1 Z1647 1),Z2432,Z3491⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3759,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1120 7),(R u6 Z1925 6),(R u53 Z2706 53)⟩,⟨⟨Z551,Z3905,Z551,Z551⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2170,Z2887⟩,⟨⟨(R u71 Z729 71),Z3988,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,(R Z2351 u42 42),Z3322⟩,⟨⟨(R u91 Z942 91),(R Z4087 u124 124),(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R Z1719 u36 36) u42 42),Z2467,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
