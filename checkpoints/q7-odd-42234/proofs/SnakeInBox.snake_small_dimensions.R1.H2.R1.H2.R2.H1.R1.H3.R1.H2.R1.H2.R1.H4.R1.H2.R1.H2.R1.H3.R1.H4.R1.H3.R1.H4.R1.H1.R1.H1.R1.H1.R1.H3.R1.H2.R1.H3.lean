import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 11437260579116744491030) (lf 52232641470487) (lf 7852564533)) (node (node (lf 155037179559963) (lf 126458467762266) (lf 155037179559963) (lf 155037179559963)) (lf 106115557138605) (lf 6376054815) (lf 3211543)) (node (lf 810742502202319010) (lf 13356277955) (lf 127558852591782) (lf 3178833)) (node (lf 3288719399) (lf 1053962173398221003) (lf 9298226494919463764140) (lf 3441021))) (node (node (node (lf 13825851550) (lf 138550679928886) (lf 13825851550) (lf 13825851550)) (lf 31339772715033) (lf 1761481) (lf 68726792364093)) (node (node (lf 12684861589) (lf 131957099724906) (lf 12684861589) (lf 12684861589)) (lf 4228341815) (lf 1585320401457348688) (lf 3260711)) (node (lf 127005875298467) (lf 1026937276964864197) (lf 128108608659657) (lf 3490139)) (node (lf 16040452263) (lf 7449731147) (lf 132507192090831) (lf 1572928))) (node (node (node (lf 47830836387863) (lf 123158187999296) (lf 47830836387863) (lf 47830836387863)) (lf 12953526453) (lf 12765570287955625000986) (lf 25636356158)) (node (lf 12819095707) (lf 35738356260897) (lf 7181475939) (lf 3473717)) (node (lf 101716705222823) (lf 1035941177416278210) (lf 1925227) (lf 3539301)) (node (lf 864788446912544936) (lf 53331750412361) (lf 62129722499121) (lf 109961363914776))) (node (node (node (lf 963870386419851410) (lf 119860995244116) (lf 963870386419851410) (lf 963870386419851410)) (lf 32439015923739) (lf 139103322218653) (lf 3252619)) (node (lf 123708011454621) (lf 106115691389089) (lf 129757741613220) (lf 3408193)) (node (lf 1053937981860438178) (lf 128107132035269) (lf 132507057873125) (lf 3457393)) (node (lf 103915996881045) (lf 5839167571) (lf 9445818464107210014896) (lf 117659019165736)))) (node (node (node (node (lf 11275534473) (lf 138550545711156) (lf 11275534473) (lf 11275534473)) (lf 105015642742935) (lf 1540282755446358038) (lf 2105529)) (node (node (lf 102814874558611) (lf 125359358771296) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472861) (lf 123710025195679) (lf 3408153)) (node (lf 1368103) (lf 117111478853827) (lf 62129454243941) (lf 3473749)) (node (lf 4228243495) (lf 15906480331) (lf 7584211051) (lf 3359103))) (node (node (node (lf 84672462880915) (lf 117660227125306) (lf 84672462880915) (lf 84672462880915)) (lf 35737953443865) (lf 1745049) (lf 1711436585126035516)) (node (lf 2214846491) (lf 4228309023) (lf 15101321425) (lf 3457321)) (node (lf 1035927981128999074) (lf 56630687899719) (lf 132506789404841) (lf 3375457)) (node (lf 62125695688745) (lf 14027448523) (lf 131407411994831) (lf 1785946))) (node (node (node (lf 87421443301523) (lf 131954281152576) (lf 87421443301523) (lf 87421443301523)) (lf 106115288604825) (lf 999920078253801626) (lf 17249050849)) (node (lf 8191210140627843104918) (lf 35738221944865) (lf 13134604257418583777378) (lf 3408183)) (node (lf 6789194545579406164104) (lf 1477237857751474246) (lf 13355938164705535475786) (lf 3457383)) (node (lf 3959857203) (lf 1513262256791076936) (lf 13577312605488510795824) (lf 123155503644696))) (node (node (node (lf 153935386189846) (lf 128657088397396) (lf 153935386189846) (lf 153935386189846)) (lf 855787295844155546) (lf 9298167940976408625308) (lf 3449251)) (node (lf 1008911880453062808) (lf 106115557171377) (lf 57731273252903) (lf 3522881)) (node (lf 97318390292645) (lf 8560226109437932765320) (lf 130307900350669) (lf 3391859)) (node (lf 103366241058964) (lf 1531287651155091538) (lf 9445818463007429755056) (lf 126455112319016)))) (node (node (node (node (lf 1679517) (lf 116560447045686) (lf 1679517) (lf 1679517)) (lf 855785096552431766) (lf 14967038151) (lf 2072795)) (node (node (lf 837756402579759250) (lf 138553498501216) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401697964) (lf 1008928926708973726) (lf 3522841)) (node (lf 1324087980348211239) (lf 125908377182403) (lf 62129454243881) (lf 3408215)) (node (lf 11879702699) (lf 15906480325) (lf 7584210991) (lf 3473791))) (node (node (node (lf 117110136283283) (lf 126456320278586) (lf 117110136283283) (lf 117110136283283)) (lf 12416639157) (lf 1008923978503880856) (lf 17249050813)) (node (lf 6375596059) (lf 106115691372703) (lf 141302345490593) (lf 3195179)) (node (lf 1333096279248805926) (lf 1468229559387799623) (lf 16175145189) (lf 3490145)) (node (lf 97318524526761) (lf 13893198023) (lf 1080995317913600174) (lf 1917034))) (node (node (node (lf 100615985488019) (lf 119860189937736) (lf 100615985488019) (lf 100615985488019)) (lf 7084382990303170461848) (lf 68725718605909) (lf 141304224555201)) (node (lf 1297071879269629976) (lf 11806208975238779502624) (lf 1603345246266916965) (lf 3522871)) (node (lf 8560118009301034123400) (lf 1477237857751474246) (lf 131407546245291) (lf 3391851)) (node (lf 11363716799950966136882) (lf 132506252353743) (lf 132507192107217) (lf 131951596797976))) (node (node (node (lf 10805780631) (lf 123159664394326) (lf 10805780631) (lf 10805780631)) (lf 68723570860085) (lf 6510338139) (lf 3383707)) (node (lf 93469629776035) (lf 106115288670369) (lf 13208364209916567142438) (lf 3375433)) (node (lf 11879686309) (lf 113813212455107) (lf 132507057823917) (lf 3539315)) (node (lf 31339772698647) (lf 1531287651155091538) (lf 811091) (lf 100067638165556)))) (node (node (node (node (lf 148439304618014) (lf 125356540198966) (lf 148439304618014) (lf 148439304618014)) (lf 31339772813353) (lf 122060220711062) (lf 1794235)) (node (node (lf 12684861595) (lf 138553766936676) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 53332690051153) (lf 3178785)) (node (lf 100617059377319) (lf 954875284611965122) (lf 57731139051561) (lf 3539287)) (node (lf 11745452199) (lf 5436465223) (lf 7449927759) (lf 1376296))) (node (node (node (lf 810733705035423890) (lf 109964048269376) (lf 810733705035423890) (lf 810733705035423890)) (lf 12416639145) (lf 51133398212635) (lf 1153060608667254972)) (node (lf 10805829783) (lf 864796144299327646) (lf 17248821457) (lf 3260721)) (node (lf 1333122668064800809) (lf 127007486173379) (lf 16175145161) (lf 3391845)) (node (lf 106114751766697) (lf 16040714439) (lf 62129856946257) (lf 98966247473176))) (node (node (node (lf 819742003801809042) (lf 128656283091016) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638710399003) (lf 123709890977949) (lf 141303419248833)) (node (lf 123705863954589) (lf 106115691421873) (lf 130307497435301) (lf 3522875)) (node (lf 163834346455083) (lf 14027399367) (lf 62129722712165) (lf 3342703)) (node (lf 1387172460931514421) (lf 1080978823360118984) (lf 132507057856689) (lf 102265856147496))) (node (node (node (lf 6789122479188201341064) (lf 131955757547606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187757) (lf 52232909938767) (lf 3260687)) (node (lf 125906229436579) (lf 9445602264933595545760) (lf 128108608413863) (lf 3490121)) (node (lf 15906218149) (lf 120410416439491) (lf 139104127590573) (lf 3219847)) (node (lf 11437260579666835947558) (lf 14295802005) (lf 8389566565) (lf 116560312827956))))) (node (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 105015777091751) (lf 47834326425623) (lf 7852433461)) (node (node (lf 87421711769747) (lf 128657491050586) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138589) (lf 105784551419033653416149022) (lf 3227927)) (node (lf 1026915284316102818) (lf 13624713411) (lf 1071984270166769830) (lf 3375445)) (node (lf 4228259887) (lf 14027432139) (lf 9298240007367613317292) (lf 3473789))) (node (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 35737953542185) (lf 1761433) (lf 1711436585663037532)) (node (node (lf 14832345237) (lf 138554169589866) (lf 14832345237) (lf 14832345237)) (lf 4228341807) (lf 1585320401457348640) (lf 3375401)) (node (lf 127005875364007) (lf 1630279) (lf 128108608659625) (lf 3178845)) (node (lf 16040583343) (lf 6375989319) (lf 132507192090799) (lf 1638472))) (node (node (node (lf 47832447000599) (lf 125357211287616) (lf 47832447000599) (lf 47832447000599)) (lf 101716973658265) (lf 12765570287405265141786) (lf 210014103650366)) (node (lf 12819095703) (lf 35738356228129) (lf 7181492323) (lf 3506485)) (node (lf 128105521160359) (lf 1035945575462789314) (lf 61030211084363) (lf 3359079)) (node (lf 1080961229026328744) (lf 62127843434569) (lf 62129454063665) (lf 116558433779736))) (node (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 11584834534455804051498) (lf 139103053717709) (lf 3285391)) (node (lf 123708011454617) (lf 141300197744825) (lf 1062977070777794724) (lf 3440961)) (node (lf 1053944579064430763) (lf 15638012101) (lf 132507057873101) (lf 3482023)) (node (lf 103366442524836) (lf 6107603027) (lf 8892402629997261095088) (lf 119858042454056)))) (node (node (node (node (lf 13423018121) (lf 102266795671606) (lf 13423018121) (lf 13423018121)) (lf 104465954168998) (lf 1540278906820018198) (lf 1908921)) (node (node (lf 120407060603027) (lf 126458870415456) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 122610245099727) (lf 3424537)) (node (lf 30239724216359) (lf 125907571876035) (lf 57731273498697) (lf 3490133)) (node (lf 7449468967) (lf 14027432133) (lf 62129856929871) (lf 3383707))) (node (node (node (lf 99516071190675) (lf 119859250413626) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719541) (lf 1843401) (lf 14020088509751603462204)) (node (lf 2214846487) (lf 96111964126363120197550110) (lf 17248821471) (lf 3506473)) (node (lf 1035927981531652258) (lf 56630687948871) (lf 15638257865) (lf 3408225)) (node (lf 62126769446959) (lf 14027448519) (lf 131407411994799) (lf 1835104))) (node (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 12953526441) (lf 1810525) (lf 17249050817)) (node (lf 1318945) (lf 35737953509409) (lf 1603340847951945826) (lf 3424567)) (node (lf 8560118009301034123428) (lf 180325276262470) (lf 13355938164705535475754) (lf 3506535)) (node (lf 3959873587) (lf 1513271052884099144) (lf 13577312605488242360368) (lf 125354526933016))) (node (node (node (lf 1261038684137005078) (lf 131955623329876) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 1548349) (lf 1826911) (lf 3482023)) (node (lf 11208532131) (lf 106115557105825) (lf 13208364209916567371846) (lf 3547567)) (node (lf 11879686315) (lf 1663051) (lf 130307900350637) (lf 3424627)) (node (lf 846777897163456660) (lf 186923151433810) (lf 958563) (lf 128654135607336)))) (node (node (node (node (lf 1679533) (lf 117659958689846) (lf 1679533) (lf 1679533)) (lf 104465886920854) (lf 14967038103) (lf 2072763)) (node (node (lf 981871590655615122) (lf 126459138850916) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401697948) (lf 1008928926440472734) (lf 3162395)) (node (lf 1324114369164197927) (lf 125907840344261) (lf 57731273269289) (lf 3424599)) (node (lf 11879702695) (lf 15906611405) (lf 7449960551) (lf 3506559))) (node (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719529) (lf 1794139) (lf 16980484285)) (node (lf 6375596055) (lf 105015911309487) (lf 15101305041) (lf 3260715)) (node (lf 1333122667527872550) (lf 127007083520195) (lf 132506789388457) (lf 3514795)) (node (lf 106114751783081) (lf 14966972619) (lf 1076488969238724782) (lf 1966192))) (node (node (node (lf 118208171532435) (lf 123158724870216) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 68725987057749) (lf 17248952545)) (node (lf 1297089471455674392) (lf 11806208975238511067168) (lf 130307766132933) (lf 3359035)) (node (lf 8560118009301034107016) (lf 180326886932553) (lf 15906726091) (lf 3457387)) (node (lf 11363716799950966136882) (lf 132506252353741) (lf 132507192074417) (lf 138548666662936))) (node (node (node (lf 10805780629) (lf 125358687682646) (lf 10805780629) (lf 10805780629)) (lf 68723839311925) (lf 6510338135) (lf 3162383)) (node (lf 99517145063587) (lf 141300197630113) (lf 13208364209366475784230) (lf 3408201)) (node (lf 12685025453) (lf 120410416455883) (lf 139104396091597) (lf 3252619)) (node (lf 34638307680279) (lf 186924762103893) (lf 811059) (lf 102266661453876)))) (node (node (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 31339772813337) (lf 1761493) (lf 138554170359994)) (node (node (lf 10805813397) (lf 128658296356966) (lf 10805813397) (lf 10805813397)) (lf 35738356244535) (lf 53332690051105) (lf 3277089)) (node (lf 127005338443943) (lf 1026932878649893058) (lf 62129453998121) (lf 3359067)) (node (lf 12819226795) (lf 6376005711) (lf 7449927727) (lf 1474612))) (node (node (node (lf 954848893111279762) (lf 116561118134336) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416639129) (lf 52232909905947) (lf 7449862207)) (node (lf 12819112095) (lf 864796144299262110) (lf 15101206689) (lf 3375413)) (node (lf 97318121824421) (lf 127008023044291) (lf 16175145129) (lf 3424613)) (node (lf 132503030833321) (lf 16040845519) (lf 62129856946225) (lf 100065759117336))) (node (node (node (lf 963857191877664914) (lf 131954818023496) (lf 963857191877664914) (lf 963857191877664914)) (lf 33539064487979) (lf 121510733455565) (lf 1157563658807279808)) (node (lf 106113677910169) (lf 106115691421857) (lf 129757943210180) (lf 3178813)) (node (lf 163834346553387) (lf 128107132035271) (lf 68727060930667) (lf 3375473)) (node (lf 103916265447589) (lf 1080987069898670284) (lf 141303419314385) (lf 105564391079976))) (node (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 6376087639) (lf 3293455)) (node (lf 99517413531813) (lf 9445602264933595480224) (lf 131407143297191) (lf 3539273)) (node (lf 15906349229) (lf 129206509461699) (lf 9298240007368016167116) (lf 3375485)) (node (lf 11437260579666835947542) (lf 121510330671253) (lf 8389566549) (lf 117659824472116))))) (node (node (node (node (node (lf 1597603) (lf 128654940913716) (lf 1597603) (lf 1597603)) (lf 105015777091735) (lf 52232641372183) (lf 2105577)) (node (node (lf 102815008792731) (lf 131956025983066) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 123710025195735) (lf 3277079)) (node (lf 1026919682631049378) (lf 13624729795) (lf 130857387475110) (lf 3391829)) (node (lf 7449485359) (lf 13758980293) (lf 1957999) (lf 3506557))) (node (node (node (lf 10403094675) (lf 109963645616186) (lf 10403094675) (lf 10403094675)) (lf 35737953542169) (lf 1843413) (lf 1711436585663037500)) (node (node (lf 14832607389) (lf 138554572243056) (lf 14832607389) (lf 14832607389)) (lf 4228341791) (lf 1585320401457250336) (lf 3408169)) (node (lf 819750800968704162) (lf 47834058006599) (lf 16175145191) (lf 3318163)) (node (lf 8781505959783715651750) (lf 7449731143) (lf 132507192058063) (lf 1736788))) (node (node (node (lf 1252047977422454807) (lf 126456722931776) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 12416622761) (lf 14967087323) (lf 210014103650366)) (node (lf 14966579351) (lf 35738356162593) (lf 1876069) (lf 3522869)) (node (lf 101716705222821) (lf 1646665) (lf 61030211084331) (lf 3408231)) (node (lf 1080969475564880044) (lf 62128917192783) (lf 13577312605488510992464) (lf 117657945423896))) (node (node (node (lf 31338296188951) (lf 125358553464916) (lf 31338296188951) (lf 31338296188951)) (lf 11584834534455804051482) (lf 139103053717661) (lf 3350935)) (node (lf 1008894837821505688) (lf 106115691323553) (lf 1892455) (lf 3473729)) (node (lf 1053944578930204834) (lf 13490495625) (lf 132507057873069) (lf 3506545)) (node (lf 103366442524820) (lf 6107619411) (lf 9445818464107209818288) (lf 123156577386536)))) (node (node (node (node (lf 13423149193) (lf 105565330604086) (lf 13423149193) (lf 13423149193)) (lf 104465954168982) (lf 1540282755446259734) (lf 17181769912)) (node (node (lf 102815008776339) (lf 128657893703776) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971869) (lf 122610245099679) (lf 3473689)) (node (lf 56628003282983) (lf 117111747289283) (lf 57731273498665) (lf 3539285)) (node (lf 7449600047) (lf 15906513101) (lf 7584211047) (lf 3408255))) (node (node (node (lf 99516339626131) (lf 123157785346106) (lf 99516339626131) (lf 99516339626131)) (lf 101717107974313) (lf 1843353) (lf 17249050861)) (node (lf 2080595991) (lf 106115691405495) (lf 15101321377) (lf 3522857)) (node (lf 1384489) (lf 1468220762757857351) (lf 15638257833) (lf 3440993)) (node (lf 62126769446953) (lf 14966989007) (lf 1080995317913796814) (lf 1867876))) (node (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 12953526425) (lf 53332555817045) (lf 141304224686305)) (node (lf 53328528793625) (lf 11806208975238779568176) (lf 1603345245998456930) (lf 3473719)) (node (lf 8560081976655523119240) (lf 1477237857751474246) (lf 13355929156955920744490) (lf 3539303)) (node (lf 1482805) (lf 1513271053890756686) (lf 13577312604388730732592) (lf 126454038577176))) (node (node (node (lf 153935386247193) (lf 138552693194836) (lf 153935386247193) (lf 153935386247193)) (lf 35738222026805) (lf 53332690034775) (lf 3514795)) (node (lf 11476967587) (lf 141300197728433) (lf 13208364209916567371814) (lf 3227975)) (node (lf 11611234469) (lf 181426532761675) (lf 139104396091621) (lf 3473779)) (node (lf 1499191) (lf 1531287651155091538) (lf 958547) (lf 131952670539816)))) (node (node (node (node (lf 13691617436) (lf 119858981978166) (lf 13691617436) (lf 13691617436)) (lf 1515577) (lf 14430036119) (lf 1925339)) (node (node (lf 10805813403) (lf 128658162139236) (lf 10805813403) (lf 10805813403)) (lf 9298023808194401632412) (lf 1004422578034032798) (lf 3195163)) (node (lf 100616656707747) (lf 125908377215173) (lf 62129454227529) (lf 3473751)) (node (lf 12819243183) (lf 8707854109071898132676) (lf 61030076833871) (lf 3539327))) (node (node (node (lf 117110136316053) (lf 131953878499386) (lf 117110136316053) (lf 117110136316053)) (lf 106115288719513) (lf 52233044189259) (lf 16980353213)) (node (lf 6375858207) (lf 105015911309471) (lf 17248821469) (lf 3457327)) (node (lf 1333122668064743462) (lf 127007486189767) (lf 15638241481) (lf 3539297)) (node (lf 132503030849705) (lf 16040714443) (lf 1974385) (lf 2064508))) (node (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 34638710399027) (lf 1567305453124927572) (lf 17248952513)) (node (lf 1297089473536073758) (lf 11806208974138999439392) (lf 130307766132901) (lf 3391803)) (node (lf 58827831894059) (lf 13490512069) (lf 1071986469458493610) (lf 3285391)) (node (lf 1387172460663054386) (lf 132506252353737) (lf 141303419363505) (lf 98967321215016))) (node (node (node (lf 10268876937) (lf 126458199326806) (lf 10268876937) (lf 10268876937)) (lf 1423205656064114740) (lf 6510338127) (lf 3211535)) (node (lf 125905424130211) (lf 7121298999747529801888) (lf 131407277777095) (lf 3424585)) (node (lf 15906250925) (lf 120410282221763) (lf 139104396091565) (lf 3449251)) (node (lf 30239992635415) (lf 14832804037) (lf 679987) (lf 105565196386356)))) (node (node (node (node (lf 1695903) (lf 128655075131446) (lf 1695903) (lf 1695903)) (lf 35737953558569) (lf 14430150809) (lf 2072701)) (node (node (lf 12684894365) (lf 131956831289446) (lf 12684894365) (lf 12684894365)) (lf 4362592315) (lf 53332689952801) (lf 3211559)) (node (lf 127005875314855) (lf 1026937276696404162) (lf 132506789404901) (lf 3391835)) (node (lf 16040452267) (lf 7449747535) (lf 110620845065368920025317422) (lf 1490998))) (node (node (node (lf 954862087519273109) (lf 117660629778496) (lf 954862087519273109) (lf 954862087519273109)) (lf 106115288703145) (lf 50033349713947) (lf 25636487262)) (node (lf 14966595743) (lf 860289795624386718) (lf 9445746397716005126304) (lf 3391797)) (node (lf 101716168335525) (lf 127008023109831) (lf 15638012073) (lf 3457381)) (node (lf 132504104607917) (lf 8781650092566125297862) (lf 62129856913489) (lf 102264782405656))) (node (node (node (lf 963870386017198226) (lf 138551887888456) (lf 963870386017198226) (lf 963870386017198226)) (lf 33539064422427) (lf 121510733455517) (lf 3187075)) (node (lf 123708011454623) (lf 141300197744829) (lf 129757943210148) (lf 3277119)) (node (lf 102815948431523) (lf 13490512009) (lf 68726792478821) (lf 3408241)) (node (lf 103916265447573) (lf 1080987069898670280) (lf 132506789224625) (lf 109962437656616))) (node (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 103916399665325) (lf 6376087631) (lf 3326223)) (node (lf 125906229469349) (lf 9445602264933327044768) (lf 130857454854342) (lf 3195211)) (node (lf 8707709976289488486564) (lf 981897982156300482) (lf 9298240007368016167084) (lf 3391869)) (node (lf 11437233557518980268054) (lf 120960574849172) (lf 8389566517) (lf 119858847760436))))) (node (node (node (node (node (lf 13020446866) (lf 131953475846196) (lf 13020446866) (lf 13020446866)) (lf 101717107859607) (lf 1540282755446358086) (lf 17248886969)) (node (node (lf 120407194837147) (lf 138553095848026) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 123710025195727) (lf 3375385)) (node (lf 1026919682631073957) (lf 111063963566275) (lf 1908841) (lf 3424597)) (node (lf 3154468903) (lf 14832738507) (lf 62129856929895) (lf 3539325))) (node (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 31339638497305) (lf 1745097) (lf 1711436585662906428)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 1585320401323032608) (lf 3424553)) (node (lf 1035923583082487970) (lf 56630151028807) (lf 132506789404873) (lf 3342687)) (node (lf 1450033) (lf 7449862223) (lf 132507192058031) (lf 1753174))) (node (node (node (lf 1252047979033116695) (lf 128655746220096) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 12416622745) (lf 14967070875) (lf 17249050865)) (node (lf 14966841503) (lf 35738222010417) (lf 13134604257418583777378) (lf 3359031)) (node (lf 128104984289445) (lf 57729796874311) (lf 61030076801099) (lf 3424615)) (node (lf 3691421747) (lf 62128917192777) (lf 13577312605488510992432) (lf 119856968712216))) (node (node (node (lf 1261038684137005078) (lf 126458065109076) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 12819341499) (lf 8265136760400524181660) (lf 3416479)) (node (lf 1008911880453079196) (lf 141300197744817) (lf 61029942616103) (lf 3506497)) (node (lf 1053944579064422562) (lf 14027399305) (lf 139104127639781) (lf 3359091)) (node (lf 101167217803412) (lf 1744981) (lf 9445818464106941382832) (lf 125355600674856)))) (node (node (node (node (lf 1417373) (lf 109963377180726) (lf 1417373) (lf 1417373)) (lf 101167352037526) (lf 12617996332616565440534) (lf 2072811)) (node (node (lf 120407194820755) (lf 131956428636256) (lf 120407194820755) (lf 120407194820755)) (lf 7084401006900703232156) (lf 1008928926708973774) (lf 3490073)) (node (lf 56628540153895) (lf 125907840311491) (lf 62129454243913) (lf 3359063)) (node (lf 91277957943850287122169894) (lf 14832738501) (lf 7584211023) (lf 3441023))) (node (node (node (lf 117108525670547) (lf 125356808634426) (lf 117108525670547) (lf 117108525670547)) (lf 101717107974297) (lf 1646745) (lf 17249050845)) (node (lf 4228112411) (lf 106115691372719) (lf 123710025113761) (lf 3162411)) (node (lf 57727649128487) (lf 1468229558850879559) (lf 128108608430249) (lf 3473761)) (node (lf 1369155863667154990) (lf 16040730831) (lf 1080995317913796782) (lf 1884262))) (node (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 12416524441) (lf 68725987057755) (lf 141304224686273)) (node (lf 53330676293657) (lf 11806208975238779568160) (lf 1603345246266892386) (lf 3506487)) (node (lf 8560118005452542083208) (lf 180326886875206) (lf 16040960235) (lf 3359083)) (node (lf 1387141674337476658) (lf 132505178595533) (lf 141303419363565) (lf 128653061865496))) (node (node (node (lf 10268893333) (lf 119861129461846) (lf 10268893333) (lf 10268893333)) (lf 68723839311931) (lf 53332690034767) (lf 3547567)) (node (lf 11476983971) (lf 141300197728417) (lf 13208337187768711561254) (lf 3260743)) (node (lf 12684992683) (lf 1486246157188972619) (lf 132507057823949) (lf 3506547)) (node (lf 34638441930775) (lf 186924762046546) (lf 958515) (lf 138549740404776)))) (node (node (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (lf 35737953558581) (lf 122609976533143) (lf 1925307)) (node (node (lf 10537361557) (lf 131956697071716) (lf 10537361557) (lf 10537361557)) (lf 9298010295745849426076) (lf 1843297) (lf 3277083)) (node (lf 127004935774371) (lf 125908377247941) (lf 62129454227497) (lf 3490135)) (node (lf 16040468655) (lf 1695823) (lf 61030076833839) (lf 1245208))) (node (node (node (lf 117110136348821) (lf 138550948364346) (lf 117110136348821) (lf 117110136348821)) (lf 12953526455) (lf 52233044189211) (lf 141304224653501)) (node (lf 10805829787) (lf 864796144299327662) (lf 15101304993) (lf 3178801)) (node (lf 10920940896786848227366) (lf 127008023060679) (lf 15638241449) (lf 3375461)) (node (lf 132504104607919) (lf 14966972615) (lf 62129856946281) (lf 92369177608216))) (node (node (node (lf 118209782210711) (lf 126457259802696) (lf 118209782210711) (lf 118209782210711)) (lf 34638710399019) (lf 123709890977997) (lf 17248821441)) (node (lf 88521357631641) (lf 106115691421881) (lf 128108474179749) (lf 3440955)) (node (lf 163831125229611) (lf 128106595147973) (lf 1941613) (lf 3309935)) (node (lf 1387172460931489842) (lf 1008921229322191048) (lf 132507191877809) (lf 100066832859176))) (node (node (node (lf 12416393365) (lf 128657222615126) (lf 12416393365) (lf 12416393365)) (lf 106115557187765) (lf 6510338079) (lf 3244303)) (node (lf 99517413499043) (lf 9445602264933595545776) (lf 131407277777063) (lf 3457353)) (node (lf 12684992677) (lf 129207314784459) (lf 139104127590605) (lf 3187075)) (node (lf 34638307581975) (lf 14832803989) (lf 1666395640378834994) (lf 109963242962996)))) (node (node (node (node (lf 1695919) (lf 131953610063926) (lf 1695919) (lf 1695919)) (lf 35737953558553) (lf 1843415) (lf 68727329366077)) (node (node (lf 14832378013) (lf 138553901154406) (lf 14832378013) (lf 14832378013)) (lf 4362592311) (lf 53332555735073) (lf 3227943)) (node (lf 127005338427555) (lf 1026937276964839618) (lf 15638257893) (lf 3440987)) (node (lf 12819226791) (lf 5302214727) (lf 132507192090855) (lf 1523770))) (node (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (lf 106115288703129) (lf 12765570287955625001034) (lf 25636487230)) (node (lf 10671579287) (lf 1581121) (lf 6913040483) (lf 3424565)) (node (lf 128104447402149) (lf 963883583378350274) (lf 8855486620552901755048) (lf 3506533)) (node (lf 132504104607913) (lf 1712209) (lf 62129856913457) (lf 105563317338136))) (node (node (node (lf 963870386419859607) (lf 117661971955796) (lf 963870386419859607) (lf 963870386419859607)) (lf 34638576050203) (lf 139103322218701) (lf 3219847)) (node (lf 106113677893785) (lf 106115691389105) (lf 127558718357668) (lf 3375425)) (node (lf 837765199746654370) (lf 14027399365) (lf 68727060930661) (lf 3441009)) (node (lf 101716973625493) (lf 1080987069898653896) (lf 9445818464107210014928) (lf 116559507521576))) (node (node (node (lf 155035032076315) (lf 125358956118106) (lf 155035032076315) (lf 155035032076315)) (lf 103916399665309) (lf 6376054863) (lf 3162391)) (node (lf 125906229502117) (lf 9445602263833815416992) (lf 130857454854310) (lf 3342667)) (node (lf 3288719403) (lf 1053955576194228418) (lf 9298240007368015970476) (lf 3416479)) (node (lf 11437260579666835849238) (lf 1761367) (lf 7852564565) (lf 123157382692916))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ce37989318efe1c12497c60d0a020b9c19e841101920082496c60d083e108432a87ab0f461ecc1e3892b8b1a0d4c494c63f124f242c378492591961b02485c78b0f11098607e81e282af113c313412f8f5a042e25f84cc802f042403280ad007e055c1308507025e005c021879d02160e5c08489050f36242c3cf807f0d2a083c109865f046e0a6433a87a10032062c31f87890ce21aec0e782731243184c3da490b920a1e6c48481c90d7619c4369890b0f4209b414e8262921724143cd81c9046e084414c860d04c6192c13887b4821724143cd891f12421e843cf826d12121af433386e1053a0b3200bc2610a0e055c0848065015a00fc3d3810b0f3a011c48286810d061a143cd865f0cc2198c34a86770d4201fc0e484e70d7619c4369801700320624131827104da1ed43d083cd8c96044e11b860c802f005c08983c18a2607d621087a282170424283806503ea07dc087810b0f5e10843d1851b0f66140427f83230b0a18fc3c486710d761bc41a583c1003219cc32e8701079a033c3d086550d3b1a7430643318c060752130c15702120194056803f0662010c3ce826102721a8c35286710cce1e2435e89090f3e01fc490869504260e5c32f82990cea00640c5863e839f073c2f781d8921324143cd81c9039e09b43d08237041d0986084879d12120604482879b04c2006433a865f0d2a01fc0e488ff1216098c491c6710da509861cb892104c21e7a490c913042509861cb891f0f420b2416289050f360724485878b04c1247e11b8211123b0ac448dc2af0041244e15a82b300410cc60ab810900ca02b401f87a706621e7402386810d06197c33086950cee01fc482879b09ce1af433386a5122604e2273c1c909cd244e08489050f3607240c0801911fe242c338826112130a641628211046e1e8247fc1a7019609ac16482710f421ed411b864b05fd09860d380cb0da61e24131826b05921e8411b826105fd1bb61a7859584ba1aaa198c7a702ae019405681f503ee043c085859508420cc43d1469f8e0a0e661f7832a86631e9c1cc80190ce619d433b865d0cbe198434c86950dda01fc0408331069e1bc437986710cce1b4c3c4870504c60b2421d4399834e032c1cc86f10de619c433386d30f121af434f8263039e1e7c3cd89030f42098413b824105fd1a7e0d380cb04d60b243d0826105fe1a76120879b09cf075423cc6030657106c3d242618caa1ecc2c7863e84bf0d3c12ec66d0df1055e0848065015a00fc0c3815704be098412e832b08f2043c3ce869d09ce24143cd81cf0d7619c43c4863e8d3b1e74056815704ba0984032803f121111e619580ad030e055c12e826104be0424032803f0f5e244c3ce81130d3a1a7c350865f0cc2198c34a86770d0a020400c804708f20f944848507120a1e6c0e786bb0ce21c3c47f4919880e245e32289158e261dd43c7490982721a9433386bd1211244e3d7810900ca010c3d385950a0e10843d1851b0f6613fc2808585064618fc3c486710d761bc40e7834b0f360f0400c86730cba1c041e680cf0f4223ee12086af8caa18321e0c3c1120116563d381390d5619b437c84210f460e641a7801906620f0e33b87730dd90cae056818702ae0974130810900ca00fc097859501020f0c3ce86af0f4e0f9447d890b0ce21c3c3b3832b003219d432f86b102b2130c2fb89050f36073c30186bd0f4a199c3798911884e243e3d1890d86520d3a195c3e508f20cac203490b8d7624260e789050f3523ee1f2879d030e04243d781130d3e198433b801908f224143cd81cf0d761af433886670e1e1bcc47d852b11ff101c47ec3230a011ae630087ac8d5f1e740c38109007e0ffc02386830cc219dc00c89050f36073c35e86670de623f21e1c0ad030e055c130825d0b2a02040978043021e0f0a237c3e307dd0f0e3d3815704be10843d183c3003219cc33b865d0cc21a643768331069e1bc437986710cce1e24382890308770354320849b0876106c1f587a487870e6437886710f120f0c48181590d5e197434c80d508de19021e1c90307861ae4331869b01aa0f0423783530de2162e33887890c810f0e0d783c30b1516560978187021200fc34986950d2e197432f86630cea1a0434e86b3003205642ca879b11fe241e3ce89058462083a47fc6b70d3204bc02187a708421e8c47f8903819e240620f87aa91ff03540d783c50b170d4c37886710f1206bc2c588b48b2b01940e786bb0d7a19c433387430de6165402187a711fb108447dc7a307330d3c1cc83528b2b011c089832b09861654275415780fe055c47cc6970eaa1aca47bc1c904e2074247ac78b0e8523ce1c7801491e317fc26648ef897e1322476c281002923ae1f185f691d3071c473c7890ce222fa472c4df09ba0e442b8801491c7137c26e8391063123561dc88d491c313042ac854a91bf045c296850091bb068c46dc5a500412366260855d0a91235e3bd874f8f161d3a46ac1a3004122c62fe88b091a7161c44548d18f161a8a467c6cd119b1d8c3a448cb8cd61cf2464c04303f5231e08781f8918b1c3c461c6710e05230627084db0a6e040245fc6bb03a522f61c480149177161c27648b98f161b1a45bc6730eee1c0245ac2a10c7d22ce2af88b184e61892457c379060d22b633a8018915719a43c048a9823a1402453c0f303cd) (q (ReplayFast.packedGroup 6 0x25e63da87238bf61c8a4b7c401019e1eac0b480430f3a005c03280ad007e25bc3da897912ee1e6c4b6897d84e6073a4bdc1350f3125e63d586530f6625ac13782c90f3e01fc48986190c2e1a4c1cb87a90f6219741f2847b0b12156c38086410f121e3c33886690eb61c4c2e385c9080e0d1c1e445bb84e6073c35d86bd0b761afa4b5c6530f6625e44b546e58d520b3433586e492f31c0c38287070b7719c433386690f121b843c0863f059a16ec312496f807e25b44bc879b03aa07244b749798c9225de48282310c1a109421585070f4a1e8c1f083ef0e0a199c35286f3026a25d61a78799065204743d74401819e1eac0b480430f3a00fc200895912e71e6c4b8c6030e4710943d24455862e0052200c169007e0194021879d019e1eac05689590f3625c43da8273039e1aec35e86bf0d8619c433386690cda1e2437087810e1618fc32082cd0c4e100423f847b030a0fbc00c84550ce61ddc3914971807e25643cd896d039e09b44b7c6130f3d25b6361866d0e1625ae21289698f4a256e1f083ee92b308c4106492d84de189a33fc5fd0f35139e360813508f319ac354432b8bee1aec3c5876682d31e9c065807b007e0cac14c867f09ce1e840b4879f05421e744a7847882d305a43cd85fd1241247e2bc80148cff0cac14c87a7007e139c3d0867f12071e743bec237041919fe3d08299002e019406580ad00f607cc33f87af05420a9c3cf807f02d21a4c34a879b0cba197c0ea86990d6e19d435d86bd01aa0064338866708ea1e2435286ef0d421e640988135035e146c0fa46ef8caa18f42c787b28d4314b4342c24b0c1919fe3d08299019601ec15082a70f3e01fc34986950cba197c34c867501aa00642cc847502d21e6c0ea86bb0ce21e2431e4169848209dc17a826903c6185c0b481910cc303b40b044e7815a0a7414f807f008e1a543bc8680865b1dfc3be432b8f4e005c032803f065617bc19687af09ce07e43ce89030f42198423cc4790f351986482894f02460ac4010833d0832106c1dd87a50bfe1eb42dfc51f09f9139e27387990d8e1b2c33886690d461e3c0988135034e240c28387a10c7e256c2c285bf0f361ecc30085fd0caa17843d6856d0f69139e296841f0f56033c3d0824b0c1a192c20d83c18f6a17ec3d2432d865617bc2f587a7002e01940568063007e13941e0879d008e19fc34086830d0a197432f86610cc61a6434a86770dde01fc04086a1083e1eac06784710f4208dc4b2832d0f36166427386450e93242c35d46a18f4e17ac11c89030f420354238832d072e166448f864502321e24010867105621aec4a785b789ce1e6a196c0190b3619143c786690e8e13b42798507065a18342878958878307e436386710d4616dc3cc83c1026916de0fc86cd0cd61d2436386710e6e1bc435084ed12061e84125892d0a7a14dc29d87a30f5a1ecc1a985b909950cae3d3801700ca02b401f85b70f3a011c33f86810d06197432f86610d321adc34a867700fe0cac040496784722582195c32b0f32259c3d789030f42035423889690f3607240ea86bb0d7a19c433387890d4a191409881350b7e06140d74969920a253c09182b100420e5c00c841b0f4a11bc38187050ce2199c3c486a50c8a061409849678f32018c272841f0f56033c23887a112ca1e6c0e481d50d761af433886670f121a9432281310b1a166c0d74965846e24144a7819f024e000407581e303ce0a0c20d803a92c723443c4432b84720cac3d78961823a083a195c9030f420354238832b0f3607240ea86bb0ce21e24322892f8b3224ba195c905129e04641588021072e00642cd86450f1219c4381846f0655257e0e481d492bb194c31f869f8b1a1eca2dbc9570f3616dc3cc895b03f217d448187a104821a7c283860d084219543d1851b0f651a7e09a86a50cce1a7a4adc6c70d9619c433486a30f1e04c409a89030a0e1e8431f82410b7e18344acc6550f65250e120860c873317d41cc45b792ae1e6c4a187af0a5a0914306841f083610843d587a50f46033c3d086550c961ecc3da83c708a60fcc38187050e0e19c433386690f121bcc3c0863f06a616dc3114957838e07540fc895591721aea4a1c41f0f56033c3d0824b12aa17cc0e381cb0f361e7c13b86a103c624b407e853d0a761eb43d189430f65255620f87ab03f21b1c365841b0ce219a43d287030f1e0fcc24d864092a7199c3a2495188e219024a7c22b0419252e246841882230a743d04017807e005c0888043129525362c2863e92971e743cc81090472083a497c59b00311b1633786c4822304443d380170f3201ec01f850702121a8449787ae926b092c0df8150925f018c210800b0196240c3d0824b125d1a8628389030f42092c306865508421ecc28787a288770a1c00a41118f4e005c3cc810900ca02b401f89350f3a011c33f86810d0a197432f86630d321a54350807f010204440c4818712961e6c0e484e70d761b0c338866d0da61e24385826304da10ea4a5c22d041d24d63d380170f32042403d803f03ee24d429e85370a7614b44a4c7a30f5a1ecc3d784bf128624024a3c3ef128b19b43854943878e0d4c37986670e7223c41954941899a24fe1f7893d8e7a1d8c384493b87de24e60ea870b126f1ccc36149358196018c48187a1049624b43d78421001624be0a881b3125d) (ReplayFast.packedGroup 6 0x1e6c2cd877d0f41197e45586be8b3708940f7825904e61006490879e84bf085411282290f361e64482811d0c1a1ebc283853d0f46166c19481ab84be1d2a099c5fb08a610044ad40ad91561c1a03fc03f015a005c02380430f3a268c10a806300fe06ac3d084d10ce21d0c3c481330f36089c3cc865d8c1a1a84283853d0a7614dc3d787a30f661eb419485c18b1a12fc2754133815a00fc482895902120abc30685070b361e642e087af0a5604cc3d1416982f2040a099c0ad0c8205a420286ed026517063cc8109058e1be433686ab02d204ca2cdc5070212047429e85370f5e1e8c3d6832909e712fc27744d1842a018c37883c50f36089c3cc84cb84ea18321e2c7370de21a8c482895902120abc306850704ea1e6409982c70f5e14ac28f85250f461eb43d983530b820e5e26585eb09a10b1e2728127000203ac0f181e70506244401d42758a0e1a8429e890f0f5d06ae10a822504521e6c3cc8905023a18343d785070a7a14ec3d187b306521634494834e80ff01fc0c7c7a10cae192c32a87ab0f6a1ecc23986410f1219c439484a509460f1c22987a3084e1e9203fc9a3044a08a43cd8799120a256408e87af00fe19044ae84730f5501fe08e87af02121e6c10a87890f1a1e3c33886670cd21b7c39486d50e8e01fc13a82d1031e1ed432486470f561ecc23981ab0b1a12941e285c3003213b433a85f30986197c13186b102b1063e3c486710e0604743d78109031e10943d285fb12b5063e3c786690e8e1c4c3c486710e521eac23984a308a6113c3d28081084e1a543d1865f065219d40c7427584d609bc0f187b501fa191c3d687b302b712fc2c6850909d901fe3c786690e8e1c4c3c486710e521b7c3cf807f12261a4c34a8697072e197432f86630db61c0433a86b30032166c0ad82d103561ecc32987ab08e612941e58329031f101c2f884f282b71e4433586b50f1219c439b879b042a09ac163827503c6063c07e815b0f5a130c2ae85f9099d268e036868d0cd61aa434386710f12268a4d2c2ad0419268e32081690c7e11fc23d858501021a5432f86750032062c2cd859102621ebc3d987990a4a25ee08e84fe92eb241411881090c1a141c4bd813512ea1e8a4c0c90512b204244c08976830b11cc32041698c8218fc23f847b030a05a24d0c98d0d49267e1dc85e6933b0cdc27e499b8c7a1a06485872883df01b40e789890d11011e05681ef03da011c340865f0d2a02043d38017083e106c3d587a5089a0fac38286670e56266623884a2932f067c01048c387d60f1c38384a70ddf19a439644018e16189c33687848733230c3c441f793121b820f7c7a7002e02b43ce84010f420e640f781f703e61bbc4cb439d873a18f24cbc7a100da1a2434686670cd61af435486f70d3a141c4bd81350f461e641a9853b0f66107c1e387aa92f7141c29e897a93131dfc35e46ef8cae1eac15382a100fe1a5432f8675003211d437787890ce21a1c0364399802e02b41cc81f100da1a1c3388789131116562838595132b0d4c4c9c3c70f6526264c48900929307543cd492f92da07521ccc92f002e0e6410a82210f32183435085070a7a14dc29d894893230f1c2ff898f897e0d4c26686f3131b1dfc39c498b8aea00524c4c6410c7e11d4238818b02d124be00b892e8d1f1ccc347492f8cae192c32a87ab0f6a1ecc20d87a508a617ec1f587030e0a1c1c33886670cd21e2439587810c7e129c2dc8622873301b434386890ce2199c3638705073113ce49784f2880310043d349878b2613ca391c6c70f161b7a34cc5fb07e11656292853b0f5e043c3cc44018f3a087c00b840100d90fce30887a887d70fac2f683f288031a2433387050d0e19c43638401053e0e660fc85ef0731100605681f70d1619a437186870ce21e2420f87ab05a6190431f8181074e11c40b4c019010219d43bc8694802f02b401f8065002e05a402184010f421e7406586990f561c8c14c82af055a1e7c23982370b2a1ed432087890f1e19c433486a30d761bc438187370e26260c4c285f90c1a1eb4283853712f526164ad860d0f4a141c21381350f461e641a783290d421eba4c1c23708e60ab43cf82af0562008432a82dd0f66260c2f685fd0bf217ec203879b0f5a1e9419181e503c603e407f8031006e0054003830d06e20c1a4c1c8f712b61e6c3d2890503c625bc3cc81350a3625c621387a292df047407e87af0f5a157c28488ee8b2b08dc325860d0a0e23743cd81c912da075430186010f4a1eb421385370a621e8c3cc87b3078e04d42ca835292db162c35d49038a761eca46ec2370c961834142890503c60bfc075813f02e2070c29881028e47240c3d046998f421e74065849701aa1a6432e869300fe25c432b88dd0f6a1c8c4b6897711ee1e6a46ec8dd0f3610940e487a50c0625ba46ec651055e0ac4010828504560bfc0f1820f02e203ac09d81030386049c2b683d10a3a23742ef49718f421e7411b865712b20be43cd826b039e25c44b64979850a08ac17c496f92da0752200c16900861e7400b8065007e100416282c112dd25ce098879892df0a644ac879b039e1af433386a502621e6411c820c8803033c3d5816900861e74031803f080225bc4bf897912e626064828231033e183421287a50bfe1eb428f8537024e000407581e303ce0a3401d497f8c92))) (q (ReplayFast.packedGroup 6 0x1eac03286da8d53231420346a38f161c3a32ec65d0f42134400b87970cae192c32a87ab0d1b1ed43d9866588e6199233ec3990c791996214842f0f4a1e8c4ad84530b2b0f1c38386ef0941019638287090cce19ac2ca80650f39197626880170f2e00fc26585c3885210b43d287ab12b60e640c244d1802e1e5c21187a689970a6414f89590f3912760d68138880b23d439b412f8a0e1494298812f0f5d0aae00c82ab0cf21d5436e439d865213aa164c39b073909d613b81e284bf1c9c0c7c0190cca19f2032c6a90dee25d200bc49d00861e7401f8017042a01940c7825f0f420b243cd82270f32183413a86a10a0e14dc37987af0f5a199c25f86010e721332164c03f093a010c3ce8017042a01940c7825f0f42134433887890e862564482860d055e197420287ab05921ed414288dd03c612dc075863909aa05a2164c03f093a010c3ce8017042a01940c7825f0f4213443388789080a1eac21587a3084a1e944ac860d0a0e0a642fd895b0e0a199c37982c8880b1df44ac418f842a063c3cd82250f42195c3258655134a1eac3da87b30f3e17f423981c904e204cc0eb87a50d7a109c33387a30e5610061e384a4831f25644828299031e067c08482990c0a085403182bf04521e6408e87af08021eac32484250f6a1e94202895d0732256a200c2bf0532181420085eb080a1ed432387b30b1a11cc0c285b70f121e3c3d186710cd2109c36f87290e8e1e9425284ed0bfe170c3d682d104d60982202c5fb0bf21e943d6842701fa002c0f381e302a60fe401b817309c600542b781c488030a6420087b50c8e1ecc0c285b70f121e8c33884270e0625a2200c2990c0a10043cf826f02661e94213800b0f460ca420286710f120612202c6df0de20b441a781a70a16054c07e87ac88030a6423981850f1219c439484a3089e0f1630c87a8858f076431e41318e861e2c3784017807e1274021879d002e04c420087a1046e26943cf868d00da0b1c3cd81c9078a1eac21287a507c2180c49d43c5846e183428389a50f3e0f142f586030c021e943d684270a62147c3d187b30f5e0f1c19483530de21bcc33886670e861af4277810912110f1611b89a50f3e0724306850703aa1aec35e86c30ce2199c33686d30d4a1bcc3858985099604243cc821102720a6447f8264858f1274021879d007e005c09884010f4208dc306850700c6253c48283c505320abc08486710e8619743cc81350d5619b437c82c70f5e14ac20287a28d1b1a2434686670cd61af435486f712ea1e6c0e481d50c1a180c30085070f4a1eb421384250a621e8c4ca87aa8803018c35180cf0f5610943d286b50f36180c4ad870b0cda1b0c0e7827308011ad6482898102121ed42fd89768d4701b4346866b0d521bdc4ba879b03de230c200c26d0801101635186ab0ce219b43c486f905931904202834e82631e7435a87ab0cae192432987a10f6a1ecc481890f0f362564482823105320424212897f0f4a25ac4ad826b05921c1438481e30cce19ac352873d026225bc3cc490f84e617f40e785bb0d7a0a6416286670d4a08341098239021225ca481c06d0d12199c382842512fe25a2461c27303dd1ad63ce86091186033c3d0864b134a1ed43cf86b50f36253c4828299021206143c4878f0ce219a435186bb0e061cdc3898982918701b434386710f1208343bec29903091ad62fe81c904e223dc35d86710da60994353c299041912763d3803f093a0194353877d0f4210843d1841b0f4a107c3d582150c1a141c35a879b044e180c3cc86a10a7614dc3d787b30f5a0f1c4c746b5842a1834283877d0f4210843d1841b0f4a107c3d580630d6a0fac38286670de60d4c1e387b30a7614943cc896504421e723bec4210f46106c3d2841f0f56085410f82290f3a1e644b3860d0f5e141c29d85370f6626443d646a7883e106c21087ab0f4a1e8c3be87a1043e0894353879d0f360a644ac477d8c9619543be46a7883e1eac20d87a508421e8c3028215043e0894114879d0f361e6448289670d4e1eba3bec7b50f66114c46146ed8e0a1dfc39546a78b6e1ecc32387b50bf6114c1f587030e0a1c1c33886670cd21e2439587810c7e129c31386230b0a0efc13585570bc61a5e09d81e28b6f0f1c287892a893b1e9c01f86a7083e106c21087ab0f4a1e8c24e82990b6e1bb43d045b78db61c1438586670cda1b0c34b879d046e26944ac85b70f3d1bb614c80cf053e01b43ce868912b2199c3cd86bd0e0a180c34ec1d50bea0fba34bc5950c1a1a7412086968b2b1bcc35285070b2a04d41a98799078e240a34bc1c70f35127620f87ab08361e9421087a30dda1ad41f587030e0a19c433387890de61904235849d0d2e0d2a376c06d0d12199c38286db87d61ad6229844d07e61ed2359c30106811ac614c829f041a1e72356c45307d516662cc863c8d4f1e9c01f86ad0f42195c32586550f561ed43d9841b08421e943d18453078e0fac38286670de61cac1a586a709411ab63d3803f083e106c21087ab0f4a1e8c067806d0d121a2c34686670cd219ac382872d0dee0fac22987b50c8e1ecc1e384a506961a9e23586978646106234ac3c706a51a4e09a89a1021519d62b780148cc719bc356459b8eea1a9a0ecc90b0e6d01fe0ec865f0c4d011e2b9898a802f005c02380430f3a00fc03f829912b2) (q (ReplayFast.packedGroup 6 0x7e2523c53b13451da63b485f6948b0fa4499834e94870f8c1f44a418132005251fc70b07d128f60e481c7101526d6301860110c923ae47584c711961db24b5c4bf0982226a3bbc96b136a1c3a339c7770ce528ee181837e9473109c428440589d610142634a378bee26d42034a3587d224f42664a33838e2322518c55d0c4517360d685cc8e771dd439d84c6945f17ec2af8a2d9252188a383c7750e0d28ae2fc85151453188c513c8ab099128963ba873a94471e3c345c7750d15286e50d8790944312fc28684cc8deb1dd437a4a1f8f021b2c0fd4a1d80620792368c6eb0da1286e46684ea9433000c19d80590831092612482f4942f101c2758a15919a1c52509c9bb0c79284614c820a941f147c27f4a0d84e617f43134a0b8ec61d82504c3c7069124de07e852309bd1c2e385893703a5281e14e863e940b15644fc4a038b1a0ca4500c6d30c7927fe021821f0e1e0a7c4fec9b703f527ee0e481d293f3130426446778cee00624fbc51d09b527d62c285e493e71a0425147318e661cc24f8c55b0c4519a633486bf03a513d618884db09ea0c1a4f7c0cf0e1e27b64f384a293d709c431349e9807e00a24f3c6a30e5123462fb813511a21d9a4f2c58d0c79278e47a877a93c3189c4efc7870d8a07424eec5c50f131e244edc78b0eb52766268862693af134431e49d58946189c4e9c32d0e5527462c389cf898613aa4e6c1c703a119b63368730939700c40f449c98b0a18f21e1c3c30031271e06784a2938b043c27649c3878e12824a9c10f0bee13b44a9876893830a7c35589bf83f226f63c786cb8eea1b2a4ddc78f13731dd43a3497f8bfe074449288f09227244c3c9466d92fe19b43b249b78e2e1ccc36749b58e221dfc3b449b387c20ca4354c6a912ad26c60d68136935f180c4ab470f80861022338c703008619c43878408935726ac0e949ad835a171a4d5c6a30d7526a62c4863c934f13042ac82c78b120b1c26449a3848a18324d0c1210a09265609085008803033c20046e98f2a0b3c337c66f0dd1264e19489918b2613aa4c7c4730c7918ae1f0845307da02b4315498b819e08a40364985839607ea455c8ab0e75260e11881e293030f1c2e2497f878e17324bbc59309d925d614d81fa92e71574312496f8a4a191c30646c780d61b1c3c5868692d7072c2fb49698086102a4b3c04303f904c6098834892cb071c0fd495d88d612f24abc3e107d924ee49f84c692570ca420349298f0a244e4a283ec863f131c49e83e885270c0c1c2831e85230a4c0078290922303ac10381e6921f189c3bd86710f1222d221dc11d02a10a26144843a92130e341c584da920f169c08f84fe920708cc105465d867a197247fc087089123761c7831891b70cec39e84fd0832169c2d288c380ae008239ec00506761ce627e87278a02169c09247139112107c43947058e0a214c20f884e8e0b108421588708de71bcc38287dd0a2e2152382c51b0a2a1f9a37cc5a70bcd1bce37988968def089c03646f390b614643f646ef8dbe215c28c87e88dbf142c28687dc8d630a140f2469d866a13f2346c5a711b519ae08481348ccf17a40cb85de8ccb1d8c37b465d8b4a13f22e4c46d0945170e191850489970a840c2434b8f6215743d641f1853e18fa099c10909fd01fe123860c80cb019403f81330bd6085400b8797007e18342838429085e10b421187a50f461eac3d386030bfe1e6c3d685310a3e1ecc3d783c706520d4c37886710e8613bc08481f1120d073e33887890c8904ce00b8797039e04ca165c109041d073e2838429085e10b421187a50f461eac3d3866b12b504ce10a860c80ff019403f8605002e1e5c01f8429085e10b421187a50f461eac3d386030bf617fc3cd87b50f5a191c32587b30f420f1c26585b708e606143d787890ce21bc4394875b06a60d2c252851b06460b2c3cc84fd01fa16140e784dc80ff019403f80170f2e04cc3d086570c9619543d587b50f66172433287a6858713443114133802e1e5c2e487a7085210bc216868d0f4a1e8c3d587050cce1cac09987b50c8e1ecc1e385c308e60b0c252413384e604ca268c90b0ef501fe32e879a80cb005c3cb80650f3601fc26880170f2e01943cd85c90f4e1a743068507085e10b434687a30f5619ae38287090cce19ac379873d0dbe0d4a34ec23b0f3a071c0ea86c30cda1c2c346c42912d1172600b84230f2d16ee2af87b280ff01943cd80170f2e01fc268c60308521e920e7c5570b9101fe032879b007e1344377807f0f56195c32486530f421ed43d986b10b7501fe00b879700fe1e8432586550d1901fe032879b002e1e5c214842f0f4a1e8c4ad869d00fe1c2c33387b50cda1cac32386c30f66073c1e385c308e60b0425246ef80ca1e6c00b87970476093412786070f3a1e843cc81c703aa1aec3388789053e255c31f8109021e161427f87ae8d7b11cc355469d8d7a1c1434e407f84e6114c03f46df825e264a36ec1d9099d1aae14f864080cb134435580648db711cc0c286d3922a101a35ac7750e251aae35585ef09a2005c3cb803f085210bc21686050f4a1e8c3d585fb0f6a191c32587b30f420f1c23984cb0c8216dc3c4878f0f5e19c433486f10d960d4c1a5851b06461e642808109023a07e43ce46ab89a21974032c0170f2e091c306803f085210bc21687a50f46) (ReplayFast.packedGroup 6 0x2c8e30788830eae1e3c36586b513722c8c2f88b251102147c3068429042a08dc40a878b164f0a840fd4b258fc6164c59284eb0a2628e2592c32914712c8e58d84091102147c3068429046e1e2a068c0d10f312c6e26185930e660e963c6863c81a3034414e822304da06143c7832f8d7e27ea068c0d1065e147c3068429084e0e942b68b1b09b60c4418b83f50c720a240bb8251020203ac4ca84ff16430ee419f43a58a820f941d284070e2e1e4c4d48add046e21221d2c3e5064616fc2c283a50c792c76387881e865f0cbc26187ae81a3034458f856d0a62136c18b83f50c72183c144884681a30f941d286410c7a03442c2858d163a147c2df860d064608dc213840710721c5428d83c715490cbe1f281c9065d2c7e30788a0963b183c44d4b1b8ada2c6629884dc961715b426d468386220c1a00cc7ad0d062bec3d380190f511d5e56b863d135220542c98885046e220437fc5250c19110e0e58b0c80330f9458c80190f350f0e01f820c80331e6400c83e5030a0e963c786b5161100660e483e500320cbe3b68717161100663da83c313121c743b884c1097e0f9400c84070e2a1994197860f108d0cbe06882370c1a109c3078507113621642928a09114100662608771097e0f9400c8b0881a30a84307881c80330a8c15287170d461e4c394863d074a0cbc00c818f0cf21d5c37f869b0b3a0db41e38443094a0964068822713f50f0e1f28b0a865f0a8c31e83a507860cba58cc8910fca1ffc4b681c91082183c44684c10e6628dc3c689a9111e2c6456b8816963308dc306842710a60ca4292888a962f2224439846d10fd2c5638d870307d91d560d68754962707243994b118f1e11be383846e960f08ec3064683960e1e9233bc6830ced2c1e58387a8961f2b5c586c7330f192c1e57d87a707c62c1c585c711161301942044b07926211ba582c7fd08da1fea581c86310c211b442f4b018f921f1c22684a109460b2457fc6790d36034257ec7070e3d25b614e896d0ee309b43b84afb95f221f423d887095f311c4239886e95ef072c0fc4af5853609bc1664af3806e0a0c0f24af180861032577c81d0aba2062576c0bd01c92bae0ce81a101e12ba608f850487670edc1d9830695cf1f443e68a530f812b961d683dc95c721c43e4870f102d25de261897695c32234227888295b3298c56c4adf853a0a844064a638c822b5c5314add95ae207c4d4881c95b725ac2ae84c695b3208c355880a959f2b3c450855d112d2b5e15086408923006c249448f892200742474ad5818a016a469c8d311192b4e56887d7043e1eda568c229043a1eea567c55b0abe2252475c8f70fe11e2e3e3804310291dd600087748cbf09c42af88f70cbe18923bfc0110121100e20181fc8ed303b43b44779903208ec3e5477580621dce0f381e502ee040a3b8c1c9044607423b7c29b043a0b323b5c0cf04520b523b4c16d02011d560e5829b043a043c0fc872305991c962ff88ea863f17fc18f45c18a12170200cc725003119e63aa86788d071dcc34146fd8ef21bf23b3c7750ed51cce3bf87688e3b1dfc38e46d58efe1b5238dc78b0ecd1bae3c5871a8db31bac36c46918dd61a42390c7330e411c5e39987168bef1dc42fb476d8ede17da3b5c76b0bed1d9e3b385f68cf71db42fb40198cf6006233cc679003123ae26088ea91d3086c474497f8a3225fa515c55f145528d62ff8a34880b12fc202431f8a160c7a315c5fb0c5526ce2ff89b2916717e445949738bf225ca4c3c4c3130d2b3629b8684959708d452749eb8bfa27aa47bc5fd11ed2b26120827494770e1451d4ac7819e08941674ac5801605440a980eb02552b0e3c4863e9583038417f4abf87760eb42f34abd8bc20ebc2f44abb860214023b1c68109491d4e3b1875291fb042447e46bf8eea1afa3a8c77f0ea12ae604a82f889c70c4c27145658ac6159400a46738ce600624e7c329139d062e0c6818b03f10aa615484770c812ade23d83e5080d2ad604680069567156c3124ab1889e2182557c4bb0bd12ab62f0838d0bcd27761e389dd131d2aae0d381528ec31d843b1872e955302f417e4aa7838e010c10d81fd136e1032552c66506a12a8e19687108e77171439d875e94df29bc2e24aa193522a7e26889f0953b1e0454dc7750d7e075a54cc4bf10c92a5e2fa870e952b13fc4334a938ab221a2548c585064613f2547c7890b8d2a3622786229517010c3e14a8993be1892543c001004e09a430b8160950b04240fe4a83871215fa45bc5930c790f2e1e588b700312a062ad886894ff1a1c0354a7d816e02540724a7394e613aa53dc42b0016054a53cc5370c19276e1c783208e87276c3a14a7785fa0bdc04e80e494eb0f944304a738be2102a538c5c714df1894536c32d0eb919d618984da8afb15c433a457b8af6004c2be4a6b823a082a534c5171359299e0e582a104c9299645a863f14c70a7440649fd8242084a15cc5ef0bda010c4fe8968856f0ae400d82b694c3277445a4a5f8be6286e50d863e94bb13c43a3c7470eea1e3c31f4a5b867e0eac1dc85e294b309a430b819d02c1118e23284630029295e22f846100290a3e0088013051d295606382ba94a70f1c2c3850f0ab61712528c1e703c6028401d4a4f856201341064a4d906609bc4234a4b871a0f5a18fc4bf063d292610e81cb0536)))) (q (q (ReplayFast.packedGroup 6 0x14242af85f903121e3a604c3290b1a14242af8c090b8a0f1c3d58c0b883e1e9a604c5090abe17e4477c75f0313289447741838b1a14242af81890306056c3a185c6980f180c1388451147d016605f8058980b047411c814e975719545d54c0395e623b245dc4c31175166626a84d7072911f623e85989803167c27f49f7862e27da5ffc47b10e52ff638d86bb03a90bee0de82fa97f72fe43cc4a0188f61f822c7c58f064a28025fcc1c9176610b43cb8bf7844e2e6a5fac78117e728941cb45458dae1e3c2a24bf183922e6e03281d517361e5a5f7c6910e31151613185450c7d2fb63bd86eb087d1b6636c878697d725143b64be9844a074a5f3c3e10fbd120e28b8a0484bf097c2414be5916a1e725f1c9b90d6a2f5a5f0c63d1352163444d4bdf84ae18fa5eec8cb0cf50a8e15185910c7d247e2bb891e97b7130c3994bd98ab2131a197c32f0dc52f5e19484eb0be2101a5eac229177d2f4e3c78bbb8e0e255a5d9c0190f352ec63718baf8dea0d4a169c229019e0b4a5cbc10f15ed2d0e181838506352a7614e8bba95370ca41a4466997a20d2200cc0190f55034e33c80d283df0cb436440198f3219a400c81ee925f137427085350631107611381d283df09c40e48a9d13d6044622987a4803319a413881c90032044423981ef153610744ef892e883b088c20e4a9b844e2eba24dc271153907be14e841b1079044613881c90222126c32040198cd200640f78bb089372a6c3c741ef844e07245a1822704e2126c0f7495f93d6274c2504019803219a44af8bb3172d2f4635186f0972f0afc32a87b3172e18f42c7864105460a94138872d0f0218942dc8aff0949257e113895f0d861a3c00b4bc1844a2f02334c799003219a43da4bcf87c2101a5e6c3c70b1a1712334c1c90c96191c3d987a1053a09b411181ad0cd20b325e5c29d164b09b45924bc98b0a13fa5e3c29d0c812f162b084da8d370f1c34d4bc3853a2b1e1368ac68d37146c1a945c38212170a33cc6790d3510763df841d10792676290899c978307245b5401980321e6a593c1cb164d2efe14e8bbd84de2eee06782ce9563114c5584bb9889e11c44f58bb789a219025dac6bf11ed2d0e5a189ea97672e5c3c74bb188e62ea25d7c1c9125e2d0e5a18780925f072449789eb093611cc13881ef1751006600c8798974f1e1439884a2803300645d387a5044e2e925d6c8ab0c492eae29881129753106c21487c4974f257c361868f174e005e00b8068974f1e945d2c4290f2d2e8e3e18ba18846217a5cdc6c30d1e01a200cc01917361eaa5cfc8cd0cf52e7629a84309737114c4f58b998f022e5e35f81c904e2075a5cac78117271c1c3564b7b88ea2dea5c8c4c110092e3e403858d10052e364028589100d2e2e37e88ac971311cc5b44b879116164c446449f911e1624446418b8d861a3c4a286c10cca232c0c586f7093e0d4a5c2c5bf0676238a5c1c0ef02bd246e245891a96d709b45b54b818e362dfe39b84c896fb19dc20c848b004119de19e8020831714641f485f111e101160fd818b0cee01125bdc2c909412de639589c291f321dc21187ce82b316344224081810223e40ac4b77912e162444a4b75908e16244244b73898221da5b8c24d046e1eea5b7c10912ed2db6298860c96d719a45634b6987c210225b3c0430f6d2d9628e84dc8033006430887b48cd319a43714b5d88461f0a00cc0190f352d2e08789c08d6f167c27e401996961adc431887d07c61f9400c8b5d12be2d8e4a386c296c3162445a4b5f8db21e525aec22708461f22580c51f0a621d5e445858d111d1ade5a580190f321ed435b8b5d0c820a74580883f0eae183c4414b018c820a7415182a503921e941f1844d1601151e2a3843e9603108c5af8b2d16012d7e113893992720fb25aec4710f511ade35b87a896b7270c3e846b78f1e1c1c35b822708461f0c5a2c3e316611ade5a2878e835f1adc0d74b59878e16242e24b57931a13325aac26d03a52d4e26f84db02f204025a8c90907ad2d3e0d682cc969b013c1064b4b883600625a4c1ad0ed52d1e0878976968b07245a1c6bf03a92d0641c8237101d2c2645083c710b1034628f853116460f1c44e40198032034458487b496771cc42504b2f89862c52584cb090f4d266e2c6899b13852c2657d8b2f0c1e2bec59d8b090f552cee430888307c22cec59fc78f167b1c1c1f74b3b8c821d5c14e883e96130f9457d8b090e221c5c49887930c822b5c14e8b3b02262cc44084b3b966220ea584c3e516112ce60928b37800a03ac4714b2f8a6a147c2988b2f10c221444428881166b0f845014b33922a18f2597c5350a3e14c41f28b2f111e222c5018852965f0f942988b2f16121c4438b89310f2618f42c6886b166311341f64b2f87ca147c29888671646227422689c3165b1cb4594c70707d9034600c8afb01a2221c448880910f60f945948b2d10422b5c3c786b50e1e10a43e94b2d8226212c214829d04da1f4c0c28ac7165719bc3ca4b298a62147c29a88a5113e280c42e48bf8e3622fa068c0d10f352b8e1948a1681a32bec0e480d10fca21f443883e515c625b44204ae38c1e223458d888b0a3e044c214881715ae24545714b25835a088c1664b238a3e14d442b40d195f603443d348e78432231a068c1c901a21f8c591883f053a088c13688e70309) (q (ReplayFast.packedGroup 6 0x2b6a2d7c21b1465120e30084828b5b16b400f85ae945312fc5144d4b8a2a1cea5b1c51916c5062e28c818a9833087460c4d498c0630ba5fdc1cd17f524e6301893899c7161c6714bdd83922f7250fc217143d231630188c49357086c4d54bc18c062f025c2c99d17092b6e2fc8ada9977130465d4c4d844a31324fbc56f13ed351e30183ec883b180c20e499189862642518c5f91461335e2878c349943130466b4c5b8b2618fa5c1c5a719411dc62fd8c5a846718043b84211846608421a0c1991705057e1d8834081db03b40af4059804e016234ec69d004131fe0138c7e9a8b21b45c4887a9a870404270470d8d221c326a0c2990c7d34fe1508af69a7b000407c8a5080d71a2c2cd806b059604d269dc5fd04e6273610b89cc95772aec18c4d398a663032493c92706a534de238844f094134d649889569a6703ac2804d3188e626a2697c40d1a5b24540c244e7800200e20eac60309ce0752695ca5119c200046594d2980060242693cce9131d349629888fa96b3146c5ac4d2384e22a22690c21b03a5347e137876e8487090c0f34d1d8bfa09c4312440388061c3a68dc68f00d91d36603874c999f12fc6674d1981da040a4c2c29b1309345e00080eb14a134560e381fc9a27001419f4d119376190a687c9d90c7d343622986228903146411480cf035a0f1c25284810e59342e23983e108a6101c551862298ef089463b4d0988e218f2683c5f91a0b15744fc4d0381d6040a286c29f097e1434087874709d934063c786b516d12b0e2c48ac314d133fe22782c319fb11c43554341860a0d0267dc6b519f31e3c35e4cf788e623244db8af099eb0f9423d892a94e70ca45394cf38a3e1832678c03f12b133be10f85fb04e6071c6228ce48903166c09c4041808212042044ced846629aa675c51b093b08a424e4ce98bf6244a673c26f0c490e6e1cd83a70b89339614f88c89153148c45442d5835a0b52671c50f09862b8a670c1e7004629420a1c2130286083266fc27303a533764668791131d336e1f08ae299b3033c4f94cd78bfe14545ec4cd58a1e2602669c5fb14a6114c668c75d065a27c239dc3c70e75333e2298a298bf228a2666c4511469332e0e58b9e99931ccc36488c88b230f945868c74854f0a9c2c88642998f04242804cc58aae178a661c2990c811986156822b001e330404b809b04d20bd430b81910cc2078a660c22b03c932fe137880a997b14ec11c860c997715642a444038bea100a65cc80b168e20ca65bc795196b19bc1664cb3841e319c1064cb181462374001803a9957079c0f180a1195532be13e827f002932b60f381e309ba137c0508391195705ec00a4ca9848a091c00447218e421e4a653c1a3057a00742d84ca58726029400a465f8bf2197a04ac4490c3202dc04a8090994718e41fe84d903d132862948c9f823613fa64ec655037a0bda64dc4ff09fa0ccc09080069933071c10b81f8992f030c02d4c958fee201c3fd850f0652285c649c587100932465cb81f903f6043c02187cc972f21d45cb8828991f11ec31e4c8d870a0df2645c1730389322604c809082bf05b40af42e1850a0b8404d81e4813f027c0724c8783ca07a41228102990b0f1c5304c8387c227fa4aec4730941019e204895d00cd3206021806698ff02fc02d4c7d88f626a249fc6010a3224fc5b14c7b83260bf263cc3e518f12d8e5b185f311e10b2e01f82ca98f311ec2044c7788a631342fa83ec8d4f00fc3534c7588f61902639c3e508da1022638c45312ad31be325860c980b14b46024c6d832a0712635c1270036016a634ca150815319e0cf812698cb17f40d6827314e1318e19686e098c326dc2054c5f8d921b3436789310cca1a3c38b895706a601ac5b4844b077e2576065895c98bb17ec228862698b70f8c22883ec98b306b462bc3c70b95315622989ea98a7114423d8bb71419314613982cc989f162431f4c4d84e617f422981d30d7e1e04506470b8c061c2a338c3e30c06255c23d86708317180c0c54c11821e3042625c10f18930ca45534b638a322d8a544c5fd1511311e0928504988b25540e942d783ce0b5c0f44c078da207f25eec3e3180d254e28b8bdc8b1f161c261895288ff11fc2c74c4388da270a108c119055e0842620c29f03f130fe49883e8987b12fc0878af70d921b344c684790cca2334263813706a613b42ab81a7077e27d20c5c18b03a930ee0a78153032607125b1c60311e207542f88b62987316345384c378c0a12f23b7c1ad0edd30d619489d09357180c1f089ab0e1d30ce23d89fe98631a044e14c2f819e255c616c6ed094530ae38d877a918b0f8438788c507d930a62618a16984f11cc56c4c258ad615a400a4c23848e308601a81e4983f00440078580983b102c60dca1509dd306608780430652144c4b487150e3211e434886d1026e01ac16281fe982f0a2c1468014982b1b442fb470b87c21c2c1f74c138b0a1782608c74509d9303e1378754981b03f426e4a1f853e071c50f88b09813145c2608589098e29a44c6875c97bb1804502c4c117ba2812508c0fd11df15ac2b481e303ce028400a47018c7e0f260848a108307157c2fc85090b1a1014284855f0bf223bc0c141898462082a0c1c58d031218f41d18c090c7e060c05a8509097e157c2fc85c50ce61c0426388cb0f06188c24c83c88313) (ReplayFast.packedGroup 6 0x3c048844907620ed44d04115803a186400f82bd057638f400280010a0e0c6c0088013070a0e2c04884490c2a1844235848b090e0eec6ec816305be391429f8e5b022a03cc07842df8532141c16f853b0caa179421482d900b60fe410781e50212399c44c87ef1012227c3e98601044e1a4a73fcacf1a3a0e5c4174e6b90061fec4028cd70fed38f60028e3d09ae39ac1b9892e9cfb1fa44188845164a200a73dc4c309d939e641a8849100e223c5e087d09cef21ac1f088789ceb21a426188669cdb37443f24e6b9c7a135c30c801f003a001415e82bb1cd614c44978237002639b4235848b090e18540b180f10212184429a85370a62141c7228e411cee078c73a85fb176620944148831106639bc6714e779c8a0a641358e410c821e3c3c68707065a39d42fd83ef15660f8443b4e7590d2284c4334e7391da39c611581e29cdf20a41f088269cdb007400280010c2a11242d6809100220c641ab8361077939ae26b801f000a18542908121063203c400981629cd3131c3118e319c622192733ce631ccb38dc51289b91cbe17e42664e638f1e1902730ca251372398472f499390ba21ec4518993113d398671b8ddf0999397e44a887311262154171c32913210b7e17182df0bc9397644a8593112537a61228de89c8b217472288a49cb738dc5678e5717c21e3c51289b91bbe131c44a88731126335c42a4e59848a078a72bcacf113a228444b88791c7e164c2fc84049cab21ec23988909ca739440c18e339c6621ca728c88b08e621d2727c87908e6223a726c97709e22164725c32910ed3926422888b10ea1fa444d87cd1a62391e5958dea9c8b21ec4518891113e36c466b4e4390f230a644e88a11c7e164c6144e41913a284c4504e3f913a0ca442d4e3d800a38ee1b1831c9c73229443d88a3113221b444885590bfe131c0ec8d309c6f25ac44a84c3112538d62c489dc9c6711cc4444e3188a62222717c5f90bf62192716c1c703f138ae407881f103a206c52988169c53114c4204e2786be0e2c18c4e25913e11444404e2386520f841a4825d0ed938860088013052d165e07e823d03d50436086859709d9274626189d09c3f0abc17e493b8bfe24ea201c7110d92100a70ec95707d20f8c4374d63802a23b46b14d7b81e635ea70dc0530831386629180f581ea238a70bc52309fd385614983689c27156c6324e1184e2347436cc6d904c9383e2268d4697bb208c5ee884a9c1b0cec0034c2d985a0fb2705c055083138262d3802086a3179c2ef8175038104de23c8665026e0d440d383bf0bcd381e2be85e2996b32d43c34e05845a29aa701c1ad14e1258611689609b0f156c6c34e0186e20ef41c583069bff028c01d4dfd82a2053c0b881c49bf7294401d800f020537e60b881c29bef0eac19f4df581f2079a6f9c0ff195613820dac5a3036a178a6f8c3e1146d37be0c981c2846b08d44d24d6380660792476c28311d92cb62268b2d1ac537b62958c6e9427164c50989769bd706b41694de981e6078a6f3ca9d165633f26f2c2330c0212fc1954b2189fe2c84280425b8f1e1e343a8876704b6152a13dc59310e909e613d82790029378e194847b10a1378623d8ae29bbf17e42fe88008b4316842d180208a4f149c2d283350a05117622e845b002937761f2846d1255376e0bb81049bb30edc1dd89a0945315745144dd788c615fa6eac0fd181a137c1c88caa9ba70a7c4244dd1902e043c4454dcf8bde0a7c0fd4a1b8bd616342878a1a9b9b17f45fd4dcb82ee372605282949b8f2efc6e2cc6319cd370e2298a309b8314ac1b4842f001134362fd8d0c9aa3083c2808d5109fd36fe07e81e69b7b29b42e24dbb853e0a844258ac9106d36e60d081249b6f19a42054db58002241411880230ee534462c68d1102b536ce14f86429b6323343c8858d131d36be2398a029b5b043c28984ee9b570ca466b8da9942a10326d3c3b1060a0df26d2c52d09fd368e02a821295d703d45754da18006016a6adc0bf1ab5367e2ad88049b3b147427f4d9b88a2188a6ccc5931009365e0638d6c9b2b069c0a84d93837a0bfa6c8c5e10bbe06f41e98a57051218e26c7c557077e177a6c6cc631259362e15081cb040136261f08a2e9b0f282c2e34d8593ae188a6c1cbb30fe5360631184d10d5535fe0c18806895f12bc07085650bc935f650384d119cd35ee08b814e9af3014c04780289aef048c27f4d758e661e343224d7393ae28c26b8c6570ffd35be1948593080935b624380209ad7339c456c4d1178d1bf62c9850c86db22b437e836c9ad3048c11b820a9acf0ca428584049acb1fcc0e587f09ac711b42504d6187c230ac3114d5f801e11a26aec8350abe20ba6adc027012135663fa87f10f721fcc6abc21f05362ef2504c51514113556285850910b5324e4038c9310050ea6558886308a221f21c1c3a907060f6a4e8cb9f13a1354e0678c2d1a8d046608c820a826304c42754067838e0f84021821b11921b2436789310d1e1c5c1f6844b00cd311662288c8939b28343c086bf1399354606188d49a9f06840104d4d989a1f126a5c04d004128a62858a2899cb17fc6a5458f8a22163a5fcc12d17f125b6300896c999f142c667418b844e062a604c5591811309e15f8c268033073400c4c77843e33925c2c60318ed26ae0e389aa95b7147c5c24a338a82))) (q (ReplayFast.packedGroup 6 0xc4017829102fa005259ac04f08d6081415d819f056e0a4c26b82990a0e14c428f85370a6a3a9c59a8e7d106e21b4404860317f539f674685fb0c823b543c7879507c230a435a89b90cde101c7358e7d06522fec4124ed5905237343fd4b35920a08c401f81e304d63b54436887b114a217459a889e9dab3b54746440f90f238fc2074e8d90d2209c41d884d10d6217c433832914363a3276ac5fb0c821e3c3c687070d6a0cb41f78b690c4a39dc769c55b10ed3a9e0cf82b7090a3a9c4828e669da32f043e94eb1805a00a2027c2050576007c51d819f056e11243088eb1009d005e00b87969d9f20cc2ad88349d7b39bc41188291016209441887d918321ef275bc86910be204442688670f8636ac4354e87907a20e44228cd71091081600e8a3b1d09013e15b8293020e0aec00f819f1476112402780270c16083a0a4c1c904da0992027c2bb003e28ec2248163032a067c0d184d7000e0254048830106160c3c04c850503d2013c29889a107b230da027c505056e1064102804f001605242988e7f883e399e733883710da20243018bb29ccf311c6e6882710662094418883519a620b2623c80710061fdc3ff880519a61fe2149c61905252b3e2c98644852718441498e871d7a311c56782bd1cfe10947438acf1d6e0af2567c425159e11ac74382990a0e246c1b18ecf0a5a399c7224ecf9d2e190475ac78f0f2228945058eb49d9b2ecc75fcddf1d7d3ad61cb8c6790aa22543f3888916b2225a567c4251d0e0a642838c671c6e106c11b836307f214fc7228b43159e11247488eb10f1e04fc51289b903ce397c6ef84c698cf0abc743852b16861124758802109f213dc1de838b07bd311e7438c4718ce0af40d181951d6a39fa6cccd99100535be2ae8d6e9d9716bc4de8644880b0ca42024ec984561dca623cebd1d0e319c15e801f0346065462386550bc93b1e011800698cf0a4c08382990a0e319c23583630836149473388a310f6227c42e8ec58b261914761cbe30f1d3b0611388f69d7f2264300880898cf3a1c29c853b0a4a2d0c6338eb108913af61498e87057639fc75dc4251d6d3ae601880069d6f007c20d8492981318046044eb5895212ac2f24c85990a2f1a743c01d1d0d39fe1498299003e006c0d1819f032a28ec2248e7f1d6a109451d844906c6141c20d84290c0a182c53e82ff01320244001833f0a0a39147488e650f1d3ad675882b69d670c0419f4eb1883610a43058eaf841e009c02d4e7f852606540d1801f084a39fa74dc8a30b26227a73fcc470c0a1792623c36107160f5a303c52d188d0d5e08788ba8527186430886071d4a0d5c1498e7f0182111c3bf8021077a14e429585ac9cff0d8c30382930892031c15d82bd020e08dc2358e2f1d4a0a6428383210042004c245848707763a6c71c8ead0c8214b43c7878d020628941968e7f1d3209ac0f18d829c73226445184c11c713a6e11b8e2f0532141c32a853b0a4a179408182d903c63a6a755c3291be13a6e5d98e67106d058e01281629d17072c1f0858e8c0f06540cf81a300360d5c14c86110a0a181c74582af1c5e141c755846b1d3614f41258ead0cae1214256842d05fe3a7c1358e991cca1e02756ce371c5e19043c7878d144a0cb45ec8acf1cd13aae149844906c61dfa754ce371c72393c0c18e509d170d8c7454bd997b2226274ccacf0c493a2e28386111c5e0adc1ab819f0346141471b801b05260a6429f877f04721124107846b1d4e121474586410f1e26e474c8e5e97b3228c5ec88a49d4f006c00f84130925181e3088e2f033e068c0ca801b003e3a941498107053214e429d85e506421dfc32a86530c0e004c7518449056e083c081846b0926078c027864117661e3c4138823106e20b43f987bd0e0e2e123bfc31d0642000c3bf4ea586c20e2c1904ea38022004c14a435786ae0c0418e41078c32041a750c84304e6200208ac1d91a0d041e08a8e870042066c4cb810709ae03c274fc85d1146227c43d88a50fa636ac4104c4b913a1fb442d881f0fa2312c43c4dab808636aa74ec411067d3a1e06380c10892185451d41078c2a0d8c0834993835a210a083c107022a28ec00d8e87000a000418d80110122264c2244e83884a124a4c9c46b0c2238dc14c8507083619043c789b91cca264a642cb2b17a92ba6067841780d61e3a083c1a3020e0d5c5744107822a28ec0cf81a30036001400082990a0e0c6c00880131d060244224861108d62ba419f8485082e14942968107120a321474bcacf1d2e2262642ce8b072e20bc44b8819112a222442a858919093a6e71b8e950c821e3c5128e99898e2b3c74bc8a30ab2229274ac7e71126225440c8c5b1d2726ec5a34e918c8218fc727858d1ca13a1e08a83631d0d3a3e32c85e49d1b156c6b54e8b8b161cda717ce2f113217fc4364e898cde37aa743c005063a0c6426b83851d073a0c742c0c701821122741c021132e066c078411586c6045271ecddf176620bc41881831069058e04b8090822b007430c801f057a0aec71e811509ae0c5c739861102c53a0630a89a18a0e14c429b89a082c7185400e801f057a058c6ecc507083614c429b84251343391434985fd176620944148831106620b441a83291b622642349c8030ff61ffc4038db11cd50b7e4858c5a82c7007c00e80010c2a04840788dd902c6) (q (ReplayFast.packedGroup 6 0x3a7c6d58f0d1d6e3b7456e82a10f1e203c40d8be310253ec63c787911372282c65c82a11c553eb61208fad1a553ebe751860b03c53eb612081e700de25626d5c825106236ac41a4c4b9896201a7d5c85906ae1f726d5c8290f7a202c6d588329f530f8451a4933904a20dc4168831104e20d449988289f4f3d3c4334fa59eaa21ea7d1c8a508a6223a7a7cf4f113d3e860f481e3048e00ea456c8ad12593e7e49684d1140d3e762c68a069493043c5244f9b8c4e3b9c3f98a0d10453e667738f630fe53e5e3138623149a156c41a892d10913e565e381590c793c9676c89bb1e493e4e4dd88b49f2320cc451888d108e1fac5ea87ce9f1f2d346954f8d904a0a7441c4f8b914621dc4468c7110d13e263208f190b263de27c3c55b14c13e162ad85c69f0723b411e81e29e5f2b7479788329f0320d45fd88069eff20cc5fd8804804f009c0034d9f9b3e201a7bec25d0ec93dee41b882d08a6209a7bcc831053a21127b9c0c51ee53dde14f88229eeb263c4164f73817e11227b7c4891ede11227b8cf490c793cbe4d488349d9f3cbc5038ecf10593dbe05b84bc82b305644244e4b845a078a1a4c89b10b22c2472583489edb222c1ce88529ed721d438787cc9ed321dc38787ce9ecf1f0c3ef8b49107524ce1e3832918e224cc1a44f6590523d544f54f6384e6208a54dc80f102e204c1e38a9a9573026455c4f61919a36b27afc3291b593d764148813107a0a6c59a4f5b901e24ac40d4a9b901e2a6c40d4f5990ce217c495884c9ea73d4c4134f57911a22ec4454f5590e2114c42f4f5384e21fe27a8cf511021264e4c987e69ea30a6c41d4f4f88a6222a7a6c23d03cd3d2e41788b510313d267a3858d103e2b5c41a4f4790622b5c40d4f4590f6256c4364f43906a27ac4034f41811e001a79fc0fb03c53cf640c8183103d3cee0c188489e7307647904f3787c22e0279ac3b5147535b62448d6c9e67208c14f880a9e632d7c1314f2f907a263c420402f805e001a796c16303d1359651e8d649e5711cc5094f2990ee223478c81849e4f0a844084f23906e0a844104f219e420a847914f25906e227c45188210b2622d2791cf23105d3c8679088189e4734144194f21903a2bbc4fc4f1f905e20cc26084cc9e3b20bc14e88429e3720dc14e884a9e3320cc14e88469e2f00040814f158536210a789cee30c4e28c45264f119ab21ffa027c619009d3c3e786863f13763c3a786cf0d0b1a162444d4f0f8c7e1e4450585cb113a216c43c89cf11413c3644e859311413c2e12081e49e1314c429c831a9e0f21dc239888c96e72dcc4394f0190f6202441085af0fa53bce40e855b103d013e30a804e9de3201c40187f71e021fea624c82d10161f643f98825106220a43de810f08e63122767c98f1051272e22c801492373bfc767862285af21b41f0887a809f272c26b804f071e112c14c85071de2000c18583110c223bcc28f853705ae39fc7458ed712363c164138bfb0ff1246e76a89570e061c1c48588f50f0239ac77f891b10650b5e22582991df60b5c15b8231045e34ac135842304f709ec78185fb10ba21ec44f8f0111493c0e426886b10be219c780c329143509ee13d8627114621b442e887b113e22942c9832907c2297c4e8427b8f021dec383890b1dfa0fc41f0863f04f621da77ecefd10d13bfe4f5880713e22012117c1e903c608bc01d42d785ae23b401d823f03c53bf662d88669df7028c05281e89de3013c1fa8ef0857b007415e4ef994da294a77bc82900861ef2735ce6b100d3bd6451885d10f6227c66b88a49de714c44e54ef19396135c027838f125d3bbe0e5858e9ddb08bc0f34eeb84de20ea774c4731b093b9e138826f0fe93b9601480069dc720bc49688429397013c1fa89ca9dc323b40f242bd803e0af23aac8371042212c44f88a50eaa1fba4e5c04f071e0c561b183208527072c5c0404f8c2a013a102ccaf03d1013e30c804e820f26ec62d404f8c22013c14984d7020e08141888315062e001c4e58dd98a3e37624e5c8ed1395300e1158c0303c53b7e42c889b121a21da48dcc5b1062072413885451a390816027829309ae041c283891b0a62147c29b8535040a3b7c7458e67090a384276fc46b053209040f1826b11da0c3c00382d700563b6c2428eb71d3e3b762fd86410f1e1e34383832d07de1894769ce7707c23b4a76dc6410f1e1e343c889b9065a282c2238ed91c561acc2fd886910ce2d1c3ef4ed99146208444f8b470fdd1ace313845310d22acc4354205840a0af400f86b3147611240b182d700b23abe7088e8b9d1621b430188089d1717f42fd87f89c233a2c70887fa9d1728f45fd88331cde202c41887d90b1e20d2708c8070fe61fc440287f90faa3a2c4014d978392384202cc4190846016265cc83119721f6248dc04f055e081414984d7020e147c29b8535024e3a9c757891b1db2365c4d04ed9846e2414695806f03cd3abe28f8537024e14c42d682370a6a135c224816303ce3b644d0842d1d5d3b662248021083e32cc6ad841500220f7e1ef83bc9daf20dc5fd88089d4f0e1418183189d1b20c42c688349d07356c2244b9782c6112259ac813172e1f82223c88f1116223440b83570fc9066e47681e8809f184402782050576007c083819503360a4c26b8b3506220c5c0038e8d088e00a42098e829d1b) (ReplayFast.packedGroup 6 0x3fd429f860708522b544ac8fbc8e7f106c2838ff7002a1cfc2968e5301f63e0a39fcff50a7e1cfc3034e359d7e3a5c5d98ed51efe3e044128e3510593fde7fa85070e7e181c729853f047a2bca7fac3bb0b613fce0f28fbc9fe3217443687ef113222440c587d29d0f3a1c4234fe58472046278fc81708a62042734c8a310ba21b444c8fe511212c8e30582f886930c0400286070a0e3f3c3c7878d0f2628944dc832d0e623b641a48e971c5e38dc73443498a0e26e4223830b0692227459188671e9e270a762ce371f9e1e3c730ca251372131c72f4c4990b21fac43b880510d20f8449f425d8c22097239fc2370852106c56a820c84bb29f418186150c32097429c853b0a4a14c423580050006013c283873f189238bc190801100263a8c0818fa11f122ecc3c78a251e3d31260278a7d00060014181861504ba186439f85250a7614e4298846b0a0e10a420d8ad51e9a25647628e610f1e3e2239fc5250a7614e4298865518920c84305873f041a082c7b98413024e007c249473f8c16004c08180111c5e38dc23585071e4a1cfc7d08a5104d6108c5768faf1ade3efc0f9887695db20cc7df882e8e7f00442358e210e7e0be42118aec989310a420d860b07f22b543b9820d1d7e312239fce2f1c6e39843c0878f0c7a39746b784cd0e7e25147c585931b86222a12ec61114fa1854027861904b93b16451885d113e21ec78d8ec484bb00140018525090a14ec29c853108d6141c21283210026182c216810315aa29441068d6504b93b7e512812e9adf35bc434425d9c5e38dc75584cd0e6e1cfc47a871b04ba3b7c6b783e10fc221d45a388129d57215443288731d56224a0f9c3e107de1c0c48586a30e3619045b481f31eb53fbe31e85931fb13fb64768f2d03d2078c043823f00753cb66448f2c9fd7130451389729fd3242c7c449679022259c3e14f159e2a20ba7c4cf890c793f9e2ac8fe5898216246724fe3832605f27f0c6411fb226a46e94fdf90861aac40c4d6f90da217c4268d6f10cd3f761f0892a9fb70eb41dd85e49fb3211c355881c9faf071c5c04a7d8c3229f27eac873112e397c6d888889fa7226c42c8877111a22847868db107392f6671b8f0d0c7a1e3c3c68a25065a3a645ec4fd1903a21dc4d587ce9f9f3c3431e4fcd903a0a7c4234a8f93521624547415d82ba03c27e5cf0d13ad392644e8fc91c91163e0e3858e9b5f21644508daf1119374e6e9881e9f93211414f881a9f473e8c4354fc784e62aca7e2cf5b10253a5640c8843053e3a527e1c60b085a294203bc1e900ee078a7e0c7ab08a621a27dfca33115625ca37ec8750fc220f443b86fd10253ede43387df107621a437e88109c773c34781863f0bf61e3c4dc8ef4968720442fd882094fb1844497804f1c763edc53e852b0a4a14b418d801100262d0c71086050852182c7df82f705f2070c00d80e49f7f3afc30a8c089f7b3afc604cbb31efe3e0441787d90fe630244114b438a562d0c18d8011071e004c292852d0a0e0fe4302860b03ce1dd47de8d030312185474b8fbf08d639927dfc449012a024417e801b03853c265ac88949ccb3ad47974e5b9ee6016a53ecfb71c7624bc02785071cb614e429d8f09168600441c78e651c421814214841b0c163cac53e82f89e57185475f8f4d1766082c4168831106620a40848f2a98932ecc6244fb98f1e26e465c4cf99d7e3c945d98e61105a208c4058cf91051124600f84909ccb14e478480130a76141c7dc824107f210a420d81e503ce09ac68181890c2a399441b889f10ba1fbc4108f2310f61f4c4488329169b072c5a64e659cca1e3c3c08e371f7e17e426689730e7e097476f4fbf9cba3d2a7dccea307f2182c0f24f4d9f723b3c7948ad90b26394272dcfb71c7624bc027850706c63d3420d86151ca7391472b8e531cb53d365a1831b00220e3c29f82451f7a0fe430284291e9a051c17e8a7d95da29f42244fbd9d463eee1fc81e49f733c943c78795144a26e43378cb91f2228cc7d74fb7884a38ea7dacf2f1efe1e3c5128f1f13f22fec4004fb38246082a7d8c2710e1538ee4978e3a9f5f20641508e949f5b340c75181e2925f18444974a9b9e1a29943c787950cde0d2444e87e9108a1dbc40d43498dea26e42238349132225dc54d8e3f10f12a6e4dc86f515363eac08783290fc13b764f189f09bb3373440388030faa1ee43f8810f0b1a2b9e11082a1137e22d256ece451e1a3b3c3c7878d0f221e5436589b9065a282c3378f5d088e32e47cb8e2b1f222b7c2f78adc925f24bc57386151bb139fe3ea89c50fe139f600e81629bb314d46ec4e138fb220c441a87f3104620cc2c68e12969b088467b4ae789ae24bc1fc860b03cd2b764648ae6925f14d429b851f0a62135c027892f11ba3a9c00880130c2a2b747108e7d169a399c20f851f0a6e14c47574b4d8a6a14dc28f8531046e082c1068def1ab60bd417b84490cae26845a68aec9cfb3a2c29a85370a3e14c473e8e7f1c2139f62988e8b0a6a14dc28f85070c16082c10681091ab6112423584131dae39f47bf8a131ef12b761c58013002214d475388dd0a6e147c29884d70a0e3ebc12081e303ce09ac7d686051dba00ec012844908d62b7420f8edb1e5e3ec47924add95ba10c276ec02b00e60bf40e18191032603c40034add885a3dbc0b1844908d6))))) (q (q (q (ReplayFast.packedGroup 6 0x21027fbc847111a1f3c40e8ff3819e3202757cee70c49272e00789ca9c4321747108eae9fcb128c7f24ff190f63e9441e892d10513fb6438887b10522ef441e4fe5908224b441646e98dd2316a7f1c3e11f872c4c1d24fbd8ea232ea7dac183111d3e76452884b1f3a20da7c7c09b013a07927c5c7bd0f7e24b43e94f8390d6060c4364f7d90f2060c43d4f7383921c6a257c1b70b4612ba7b7c6d103fd3d361f088109e7315d414386389e5b000401d4f2b90ae22dc42c4f09905207243fd4f07905a07243ff4edb909e11cc4294ec58fe62f1c3fa437787a60dda75dc80504e220ca058c0b104bd3ad6418892d10893abe412892d1071158e1148a9c86ef158c0a1856306ee115c1ca4d1982da3462756c98d1a0d3aae2c987810ef626e4485892f8e0239ea12dc78d04b624ba6c3ca07035a361c3c84ea9923a08326f9c0131be53a964188593106539ae01883fc9cd322844468b090b89399641a88b5103d39863a987909caf11cc41e4e0384de380a729c0fd14221382720c04b000d23be26a88ee874700cc0f5439b87360e8c3af89b91321272e01b89ca809f134c0274e3d84e2243a71cc6410c7a374c2c68fc89c6b282c5294e219be22172277c329125613bc1f08cf89c230c1c0034df1909a114c4294d6390ba0ca443d4d5f9216162c7288c5b1e0d2a6e22589e3858618fa4e5c45d07f924be1968ab28ce708fc6b1448588ae272a0d7c673035d11a62c98a168643004c6af43158fca22345a388168287050c1c7804f07ea0c8213dc2410ee509567be8352809f09540a1838f062a184402741f388e6217a027c53702860e3c12a8a9b0c3224bc18580050006135c0278df10c2a09ec23481f3090a278c4768fa093c714dc75744858cae08dc10584b718f6049a13dc4591df612120f9c5070896388400a81f31f4209ac0c4810904f6278c78d85fb10760a7441349e39e1a3c6c7bc8f191f2e278c73d41f385223a2c70881f30c16082a0f9c1f3024d38867928e211f2e38ec2fd8adf104d388678687810ef626e44858e87140e32e26f8c41f08d2182c05180a503d6185424242fb88b212dc25a82fb002936a63f0887510ee204c0878e7a9adf218c1e3884c9ad332bc7d04cf98fbe043c4084c098fd23f246484b23897e0e7255cc55d10850c8628f852b06412a6e2988539064129f64e187f6929721ac40386031f01181e3f6889d103e043c72043d9914a17e444b43638fce215478488888613273c1948da884bb26d43fc85ff100109561fa8142845f20943ee8857101e292441c41f383323f8a0a1c04f14fa000c0028303060218543088255089218640f9825d061208bc1b185070efe007400d8f7317b216c44a583d90a5a050c6b48ea91c650f66283853f1c6a2564303422f86020c0c001850709ae0c2c28f8537061e12142d68f2d1fda006c0438f731f42252c4ac826b1c8a08bc54d8e4f1ca220cc4128361905a334c41343098c32112404a8c37083e0d841c583d91d4a007400f84d70a3e14dc79681271d163844109820b0476396a12ec1f30606001430c844900060c0428383110612106c186842504ba14b4729824502c6021c00a80fb12670fe40f341638122058c644800f190d097629f825d003a006c7b985b10c0e182c106425d889202440b18c890c0a182c55c8ff283e70c0c00286190892000c04a83010a0e14c429c853b0a4a09743bf83211d4a006c0438f730026049c4a5810304260d240f98ea31f4233e20f9c5070a6214e429d85250caa24cc7d0826b03e52bb641b885d113e21ec448882110da0ca423981cb1be107ce7178e371e4a2bb47d78d6f1f7e21dc446847303e524ce7108b228e7f3fc440443498ca63dba12ec5250a7614c418180050c32112400180950a0e106c186842504ba0d2400d8f73024e084c2148f4c8693149429d85310892141c04881631912003c64384290c163caa12ec6550c162ae417c82fd02e6005212ac61904ba11ac53e8615000a000c0278255003e006c39f8349092624cc1b18507064230242968fe51ad32f647178ead1e723f3a604c013002238bc283853f020635a47518fa1181135a674b8d691cc92f6674b8e69114924ce28384d70616147c29b830f090a2f6449982311f1d24ce7928f2f0f1e1e444dc8a0b088e32e456f8edb149a09bc424884514a620e2242c51f0a6e399a1a4c73f04aa11ac0028003090a24cc1b18e2f1d2e141c19083490a5a3b12709ce371cc10d26009853f020600442838e131d463e841a4860b1f65384e2838d691f860d22499c73f0006135c185830f0a6e121423585070a3e3f3c3c789b912663f0c77a8e8b1cd62fec7094933890a11ac4998bd991da268612081e29267147c7e7878f13723bd429b8e8b1daa39ac7c08f051b9a0f844128a0310611cfe12a801b1d750d2675f8e971f69095623585071ada3fd439f8f7f134238e4717822f0a7a14b471b8f0d1f9e395c5ec89331fa63ab43c6825504ae1d444708eaa845f141c4d08e39000a000c1a4822f0a56049c0c48e3c845f38bc71c8e97064238d40088013020608bc75a826b0c4a1e0451287071f1626a44fc88969eff122c24680209343001429b851f024e0c2c1a4818913411cfe6b6846b06020014001850706220c24186841b0e7e3dfc2968e371c8a3f3c7e9878f144a26e45198e5e9eff) (q (ReplayFast.packedGroup 6 0x2f7e118832917be20cc73784c313a240cc14c8a5e97bf1ec42a5c4c319ae1d14466832d0ea21e445598bdf0a9541b62ad87b0a06b3c341188879114221ac73b885b1c7e273c26185fb20661d1414c9034a0d734f46594a739e1a30a46d7855b117600fc5398853109a213c4c784d11a1929ce2ad8f0d14e617ec43189dd10bd22ee482895902120a6408388ba94e7156c786906b13e236f43c083c70d6a26e45398870a0d7156c7868fa513ba1eaa6d7cfd310ee17c46d74c2990f239dc7278c28a0d320a473787d910161ef4194810f12d228542784f038bf63c9c7814edb9db637c46c24f2184623c82833cec70ee541960c18f8310b6333c447506382e205cc0f4503392b200fc8194dbd9b7a188a830c7df1c0620ea82dd05b0f69417e01f8109120a2082469c7e51082234c701501190d21f7c41d85871c0518ae43c886b0c56223a608c7ed103e4044608505d90d61f7c4088c0f1075416e3809056953f225c44a88891c6221cc54f8d30a0b3060c6e188a0a0af1eb40c187b2a0ab255c0568eb4a0a71c1c1f5505188e63212380c6150e013dbe4b4804304423dbc38c504f8d7608ca826c329097e413461e879ca09b1efc80687baa0930f84824504b844e25fa824cbeb12b5411e38d90458e6e23c2821c0eb000d41064218e33115940fe41c8df11db622b281ed03d053a1e9c36dc3290db540f641d883d08a626ca7d4c829104e20944168f7b136513be29c87a3207a14ec2988e2f097e4094283903f0e2213bc7d28fa8a07b14c4717903d0e8940963f2887110c6205c19483e1204913be23984ee9f5312fc3d38fa90f4940fe2988e2f207b2634097503b937636b25f3cbe70fc140de5d9879e8e0318143805031819e01b2605c77b1216300e79485931d9d1c063d787010f6922ae1ce8ead0e891c063d885390f46164c28385390a6214ec6058701115638dc20d90311ee9116e2148c0308b6112472d809101822562818c5931d9a3ab46e18745164636a27bac829073a23343c88f749b873ab43a2878d12ee316c497c10905320622455c895083638cc72f89bb116d1c0660585310a0e38bc38088931116226c433889f0aba370c45589f88e0314c46058e370a0e1c0479b892f1146226478d8fbf98b61e3c51288f09e43108c695492f8a6238bc7fc8edf0f011c0660585311c6e14ec29c85070e0220dc451886d10ba3a6c4978e551467336c43d492f90ba22643f78e2f125e208461e84230fa524be44c886d046e23c439b890b11ea24ba380c5310f5a141c298853b181638bc3808a330f6130f61508221187928ce2ae8a3311961e0c68687aa8e03209c43488650fbe40b45d982411d5a1d143c68b4712ee1c0440844058f4a101442c88551be240bc76d8d72880b38dc20288731cba38cc66d4405880a21dc4469003136711cc4d944059c5e15742c98e13080a1e047d286229817109460585310a0e3c8441888931136227c422826f1f7d3c862988c0b0a72141c20f87b51c5e40c442c8839104a3c8442a50319e6e38bc71b903110e6397472f8f1d07c20ca43a2903594be1cca818ce2f0f621574818883d105240e46be503194661cdc47a82e29e6f38bc436883b104e21a4432902d19393c868178c9d8aba35f2605cc0b0a62109471b8507206e0ffc29d85310a72141c64e8f37053214e481a85852061327671b90371c6e38bc7908237193a20dc451886d10ba3a6c4e783e106521d148198b13007e25644044c9d846e38dc81d8859109a209442a83e1207a0724106820b0fee10b46708d030502327281dc2371c6e0ca481d839d0e8a1d2c4c68717207e0f841e1840aa07f21a46838864a0770ca471b902d07c20f0c819cc1d0212082a790ce2f1c6e40cc81d8ccb1e460e743a2898d1e413c9e7938826a06b14c428390350f453cde7178e371e6e21d443d887710e640e42ae84c70e6e23d448e8da89e6f0a641ff891d20663cda81ec55d170140ce71b8e2f207640cc665c7dd10b22134412880f07c2332c5a3503ba05a40bc752859307c20ca43f59025103940e62c98876a06f224c44d8867113e15741f0893a96af2d5c3c650359c6e40ce3a3839ca06310941e885311c6e141c81683e11cba28d422584bd05ca3a3c2ab893aa05f164c42c502d8b2621a2814c6cb137240a2815c83710ba1fbc425900f10413cde7178e371062226c79b889ea0530e74117502790762134408900f0fbd3cde449886710ea206c2ae81cb1e6d40960e58b9f1b59408e0e4860313a1408636588c88e9f1d3c3ad4d6188a6358236cc1cb04de339c14d86d8a03f20d43ec89ad1045407641d83310fe9406e1da837ea0332274424881f14921fb280bc89b108e207452487eaa02b21dc46487ce9dc7223406787ce948305dc520417f85362322040c2cd059e05fc05480809c230ee41da8e109ca708f47294d5d9dc6188c3138d5d0abe09bc4244ee1847a3b82809c89d11263e9c2af8622a02339dc804881ea01f0ca4806ca49119e36b27a7c8671e9e3ad2805c82719f22bdc408500983961cca803c85f10e2370c43d5005a002215207bc3fd0ee6079c07b845ca0073f044514ff390962244410887b1fe61f4a7fbcff710ed400644988651fba21ca7ffc83110522094737892a9ffb219c42f8b2310993fee0e582649ff33c4c7bd8e311f821574673883b1b86) (ReplayFast.packedGroup 6 0xa6c0e98821131208e437082d50fdd40d60af8866a023142c4784fe390763d448288810989b31343de4fd39062219c4458845100641943e64fb5897e1eb20adc86511b221a2088c11102b62b7644888891f6a222a0adc7af02b61ed2455c87b1caa3f8a0adc15b022222ac56e415b822238bc8088fd3106e21b444c887b1caa22942a584bf07c218f43c786b513721d9c6a2815b0396417a808c1111c5e108430a85989fab2f4c4c74fd38222415a7c1cf8310c93efe10a8fa7084641827bac4530f4224b43c087870d9619bc5df87bb14921eda79bd05d104d044608887aa9c47072c39986c918ed2906229906892ab0f845e386af96261e32088c7af0d5e044421086151c6e3cdc4aa88991e362174451850b1f7d25567178ff90f021c1c3568f368e7f00940f281e71d462902088c7b502221abc71790350c2a2e5478946af9c5e3dd43578215049608dc1268e3b0e7e224441687ff102e39b447b82a112aa2bda39fcd651c463f4c210873f08a64042711cfd30f6a114c7ea4d8f87c212fc33d88cb0a162c8c71184c70b0a363a357c04f0d5d00960128097007541be30a8f36a0cb07246264d4da08207246a69064a0831fec40490290fe940fe30a8ff8a07b40fc81e9040a06b40d4413506d815a2e12768c84b1e363b42834cb951f35419643d8e55109635243e94d4d9f361e043b383e11a9a20f2830c831113e222c4228f790f9a3ad46318bbca0bb21b47a887df0f8620ec805872317a9416e72a87d3109641660e58c82a0a3087c5de503590da217c41d902988e622b2812c86d0fbe217c3e1905110753ea67d4882e9367203c40989b3103125fe138897ea0233b346d7c82f0dbe36ba7eacd651fa63b3473789390fe53f4e76688269f27183412684309eeb013c47d4f43900215644024e799cf221aa027c611009d015602a8cb294372ecc76d8a1b0ff6180c42f4a1b8bda280c194847314360a744204edb909a180c3fb4e9390d6374c73c4e81908620bc400886511121f2c732c29d1781391e5958bc29c772ecc4184daf9b5e12fc5d98d83104e1f64412882d0f7a062c2fa8a349c6b20bc40089b5003136be30085ff0ff12cfe59f81849b0f17fc0854cf197e61e3a665c3e10db530a62ff89409383072c087821d1381013e02787ae98230a646784c0f9b52233c59a4bdf8432089c3dd4a8195024182027c04f08362f7a027d05b0a6a013c5ef84251d012f7e82d8537009e3a2c76b804f20b61e6c3cf85371b992bfe5cf839c8b3316647d18bd9030638c256ec86b1f463d0c469d0530f0122ae0c187ac8e03373440045999d2e2f6431190650f06225c42a88891c6a22522a5c58d1149116e2c6889686c3195c17b4131906e21b404ac8910fa6212c4048f1b178102464dc90291b51013e098845b009e10944e585370a6a1c041b08e6b0c1618146f980150a96112404a8091052a00740f183dd0b31152e1c484e101f20dd40034095812a1124048801b0182070c17e43618a0e0d8422d85370e0204c402784250c2a14d4225845d1be60854120824708362b7222dc45b0a7a04c438085070c2a109420d8e371faa3f4c7228f0d0f4622ac7be445b82621c04213853e86c304c41188361009e14dc4e58df308ba005420d8e6b0852116c14a81e301f232cc00383751cb5116e1188df308ba10a4735841b139600542a580f909c20e2422d454b846232cc278805a86c304c4380842706c113c600d82b10737049c0c443618c2a10942838361083639121b0c41b20b23f52152c32907c2097e0878f6e84031f9440b8c0f1081057e82e88268263416c29b85070c2a057c792861502be228c2618701114a163482d85370fde14d442e825f009e141c11884231e421f4c69e80ff19660154003841f11220f1c0988323054a212c78d8e471f39057e12f861520b614dc29a87010a0e057c059c41f0f463c341cd80b306c2156c786820119a6205c7c98446840320446b78a6081670e6c41987eb10d2400c446881d0bf63e7c58482a1039622d4087878f0f221e4c36589b914161cc41008af709e2172c4e184a70166088419381a915fd0e6e45087ed103e3a4c732415f84be107c380861520b608c429a85070f66057c42688591be217ec1bcceab13e1057e283870120b614d429b86150462097c78687b3084634f46598055000e3c8407f804f02be17ac2fd882710d21f7c6b78d87107604c419182a482bf141c380905b0a6a14dc30a823104be1ecc2118d3d196601540038f2101fe013c3d8855b1d561894311826b08963dec0f2803b012e11240af82a511a6334c80842a584620c1c302837906ea247400a88ed1f1e0be212fc61520b614d4380850704be2294436887b10ba228c77a8e4507c20ca43a58717081600fc45d882112d20a8e21687d284bf185482d85370a6a1c04283843305460a94781825f109e21642618cca84bf3c3412f842d20d1097e786839b092e30442a588771b5226ec12f454b8652152c3f58869103a043c1f0842d05422f7a608c55b1de61fac43488770542043c1f08329085a2f7e7b787ce873720d4450886b098617ec60842a598523c347818daf0986156c76d8f75204a152c669885e85471e8c81a8f0d20da0a8c2f585ed0bf638ec434885f053222ec1948189007e042460e42a397be1e9a12fc63d0c7e0a8c1cd82a504bd))) (q (ReplayFast.packedGroup 6 0x3dbc36685f11ec131163da87a7188a3c0e3d286151e1a1eac1f084531a4d3bd616e80fd1c953af607c8cac9c7b24542654df3981e223a622c04f035623ec0e9c7b50f4e06ac027811103a6044c32b8bab1d1631143fc87ff171e114c7ea4c458356013c08881d30226195c5d58c451062209c4168f7b1cde20d42398d470b1a19f2622c1ab009e04440e981130cae2eac7458c450c2a38f46f987b29c7b3e9c6494df387c209c40e48c931f82130c6158ab2992727ac05689ae854b1f2415287ce988b09c4433886310d611cc2c6863d0f1a0cb4151c6150d65074e74581ab02220a8c3da842d0cae359430a8c451052204c3fd87c5054209c410d81d30d7622e45668b34988b10b46b28c45106239bc3f9880b10661ef45ed821b00861a240344c45885a3594649880310361f3413882a11889324e21687a507c2359464987f1100a1ee45ed80430e22102c194842b0fed324e1f082711926207426186c58bee1b140eb4c9384e20f842168657054231143e784c317b61d1421587c106522b346d687b6988b086c62242a38f6a0a8c6498827105a303c4144c9385463a2c64988751f4a21e440987fb0b1a38f2649c2a30f4a1eac607c3e108a611cc6748f49131d302645a8816980721d443c87e10a22303a151c61505461eba58dc8630ff2204479387c3099626f42d742a39aca3a2c151882d105239bc41982a588e62c6a151c11103563a2c5d98655159906ae088804f180606ac41b889f10da21ec42583e105460a942a58a070f1e26e421586151de90a96425887b113e194c2158755085a217441087d31a9a30643f742a3980606ac4048e8b10f621b444f8615109620dc13683e120fe0a8a0d5cc030222013c0d582a5181208c43aa842d0e7e10ac25a84491d4e18546f98a8309b530263cf87a1009e044460181ab054a324c30a8c08992710ac7814c09a102420c6048e771da616346be4c09a1063c345038d7d0f1e155c77981cb181a41e2152c04f0ca610ac3aa8615085a353475e80918eaa353456f82a5012217ec433902710bd0a96422883b107a20343df8839054a1f6a048c7551a9a2b4c60986cb1eba324c1f080911036072c6044d4d81fa0914656409195a6353460986cb20f205fc80b822f0be61f5c2c985130121304e14e826f0dc61e043c782cd19ce18fc0d38557182535363e787bb0f821edc261900e9927219c523902683571e7c7458c030f4e06ac6498845109220ec3fa83e1039210ac41c83290a1e274430a88469927300c0d586151dce3a2c8408c931a9a3b4c7868d7c9a9b07248418f0d140e1e3c3c6842d0d7e2f6c5f487ce9927201c6498d4d1009420e44d889d1e1a3532840c86710d621a48168d4d8ab635f20d5ce8b1806013c329842b1a9a2c1c65e86150f4e1ebc74581ab104620ec41c87f5108e1f6c1f085130392130c52fc59315fd06ae52f882510661f6419485130356264252fce8b0f4a0f84773879720fe1fdc40287d51b320ca4289829d0986297c57f507f83922fa435d871b09861ec26a6c04f0f4e35343d750279cea409a83bd051043e1ee26a6cd650ca6183410a842d0c2a3534411883b0fea3b9c3854d4d9aca353441387f320ab202c67787bc9a9b3b9c3d2879d07c21e5c0bf86c913122f6c5f488048d8f033c021821f0d8e05fa601c7b51806219c7d388750bf64152601cd4d0c2a41dc416882908e6300c48a8ffea0ef18543d287ab0bf6114c83b883d20723e7a83bc3e108a641da638c5fb08a641cc638892d10261e0460586cb0ac2292460687e098e3114c2fd907318e224b2520ca410f5541f62248ea709b531c63c0870718e141ee383895aa0f31b2c3b384c3202d41d607c88e2a04b093c3064d4d8f3e013c0888d4d204a1eac229861520ea20f41f0907799d2300a83ac4530bf6302c496507388a620f440683e119d2132a838c615111940962178863104e2ef48128fb1846237526a6cd4d104e20b47bd882910461fcc2398d49085e1ef26a6c42f1d1641743d584531a9a17c47d850698f921efc3e2902988a640a282ec86310be20ec3fc904d8f860a745e18b2b03093ec62fd89291f352ef67a8881110761f0c10f886310be20ec40887c3177a2e7e391817e92ff0f8425f8b9e82231ed43d7811120ad1d56118860c82ff072c10f817e8dbf060c73b4111822238bc3aa82150f4a1b7c11b842b0482092c126841f1aca25fc41788731f6220024bfcd651b1e25fc73787f30fb21ef4832882492ff12fc826884f0ff625fc3f0504d897e1bbc1f0871b0e6e042a6c7c87510061fa43e6906910ad1b7e088841f02221d543d286df046208e411d8d8f105e39bc3f987d90f7a41948264d8f8eaa1b7c118823b1c5e08545f8879a8dbf38bc08887a50dbe39bc405842d105220c43de8d8f209b10ac4124d8f865225a4388893112b51b7e3d787ad02221d543d2804f0f4e38bc329842b085a417410a8adf1b1e35940e58245101e1f5c36f904c9b1f0f8425f87330d921d144648d8f101d41a61f09065844e24fa82fd04b0fc141260e49048955f06fc0a8815301d6376c08282ff02f22aba82ec7bb039612fc3e087c507c22e7e5cf8d8e8eab04440278754a0a3085c10d87be8eab194c306465f90ca1fe432f886a85ab22944258891106e09b416a87d3049e08ec3aa42d584da072410a80cf1782) (q (ReplayFast.packedGroup 6 0x1b1458d8ba70c22349e41a882d0b1a0f8441b8f7b1a4d2e9e58d86c508d618441f08603174e4224845888e974f152c4554b1b8d8a11ac413886b10c6163431e878d065a1844151c1cd1d1621b413882a293932e9c31146c5839a1844745846b0d8a20a47378827105a3dec4e487bd085e3ffc7d48711175628f439949c99a8e2314381880b12161a8c11b81850d4e2da2362c1cd0d8a09343088e8b0caa2ecc0df853b157e124c063908c8d8b07343088e8b0caa11ac58d86c510e221ec7d28f6512be2ecc3bd83bf037e14ec48589c90bcd1b160e481cd1d160f8484e889104e21b1284ec3e10392073474590890e361c0c22b508987c2422284dc4d115ad2c6e745865510be2c6c65e8bb29da31e7c04a8ed10f4a11ac3d3860307c21abe3578f94a13308943dd5097849e29e2848c58710d13b463cf80950f4a180c848846b039a2ecc768902512ab180c425895510f53b463088ed11121425613681c9096208cc3db50258c8e14ec8125093871a0f6a848c79f0bfa11ac0e487a5211e0f843b390890f1e2f1c420508f8c3a3e94456883c9a43180c690508d81b60bf2845c58d1f8541f630189fa84b7156c12d40678c06019a561c5591585342e2fd8d0a80ab000402a4b238a162c8a83dc51106ad198613f86609157180c4554f458c0641ea4bfc5ff12fd2abe32c8aae9ac317ec6b04b2d87c22cb25fcc22b20f9115e7458f4483ab089c0ea42fb88ae0bea5f4c1cd17f112c63018be8895f12c42574ed387ce3b4a70cc0051c310436261810c9b3717ec6cd4d918cb23642691c1c91a45309e1298c2696fb048c5be507787c6383a6ebc3931bad3ce615f90768c9f193c79c4e9d84561ac2658c3b71d3932361fd8cb086070c0c6464ca582f63292844c1c90c06114c61589eaa10f30ac7cd40958c220252842cf8d10a620e43fb8bc10f81420642988390fee2f0c3e04f378d6a3cda4adc60312b536366c68834a0ff222c44e889b16d6215a5afc29d140e2d7c0a45035885e2132813c6031625138e31b84e3182d3f4e2d7881c963b39dc43c87d11c9e2c727b5cf6b10353efe42f883b0f8605fc4084f8780de32ca79bc06517113c860e48b149d4f21044238b6b10713636424829d1cf1360e3c7868b002d339644b88070fa2216c0c587ec96d715646724a8b8bd22af41eb42558fe2205c5b587ba83572a2c42f40958356107c12a8095046e06ac1258241042a10845df4c13919e2d1a5dfce8b1c7635946c18bb3104e209440587d9021e144c0ea409584aa182404a4aab937a2c9a088c92d18c62efa059cf3710c5025612a8095048a08c40d5842102221854059889f201e3c92059c09503561084088861504aa0914118903501662aaa088c1ab0842095404a824504621854088889f0dd3217479285130fdd04460278111012a095411881ab084218545298245048e08543748867155717ec7df4a539046363441246e98dd2218c4208ef90bf61b2c60946e99e6e114c2fd872285ab3a2c43682d510111ace7e98a41104e218c41d87c310d23b9c14e80cf0dd109560d58111009e1084306842300161acc75e8aab0caa185412a889f114a2174451850f1d4e41f445d8f2100aa105400380ff14a62a0e26d8a83060d3a9e7c38f2484ab06ac088804f0c1a2aac32a861508423c3435984230016095441888671f4e222c44e889b10ae17ec4f8855b078e1dec6de890b0a3622d43f4907d1035095608881ab0842013c3068aab0caa18543598ebd0846002c1ff8255204e218c382888f111a41f42fd850f1e42015407f8eab06f22acc225826b03ca009401d844900223a9c2bf84da84ab06ac088804f0c1a2aac32a86b31d7a108c210800b1e1a409c83e8f21201e015407f80070f6609542fd845306f22c246de855709b6294e753830f11da00540f280970146112212ac84d10d235bc12a8a52a0fb03f4725907985da054a813c60d0caa108c210800b1f0e02ce059900fa01e144c28787eca01f216c28887dc9f0f3af407e8153029e06cc0954c45909a21ac4348811078e143c7c34aab8d6606ac088804f0846108430a8aab106e227c448884b0fa6217474d80cf140e1e3c365900f1baa31143f7500f913e35347dcc82114921fba555c04f022206ac21086b30c2a108c0058b990bf62aac416888b108222342c98f9f1afa112c2ab873f20f93be64458d4d1d6b205c52487e495572aac3cf4d8d906620c46a6880b0fb20a7c2898fb918b52aae02781110356108c210800b0d6618545cc84530bf636344228f790f9a418475a826f019e08a43c387e90cde2aaa6c6c04f022206ac211842100161acc30a8b9908a617ec6ea8ef9108e36347c84ef988a617ec2c98f9f0f411c8e6a68ef9202e1c8c7c84ef995be130c2c98c5b1f3e1e3c41c880d0fb626e428989c4988b144c114806a9733209c433886310761f0c434902d04de0a7450380cf0dd21e54114866f0fbe2aae16880fd15551ace3da81ab009e183404a86550842185435987ab03a72e640e988309733114c7458c471732246a359c04f012a06ac30686551d161084413886710c61fe442682710c2a21ac4348ef90d6502560d584230f4a290404a883694833a2c52041d3906a20cc66988248357013c0d581d3188a3f5632b89429ec3209c433885f0f862044793884d0fbe33e402183291b16) (ReplayFast.packedGroup 6 0x222c4338875113e1abc49886ac8d5f1c443c68b891e8e10166088640817b0f0c15180bd0c22130c20286151145101620282a3078602f422184bf0dbe1abc5d586151c6d1b7e692882e8d5f0a8c1e180bd088612fc2f8809508d63494439881911120a840c286db0f1e215435a842f0e1e1f2a277cd350e21110e05e86110be202543f987fb0ff21ffc357880908a633a45c7898e817b025423580bd10ce21d41f08611113e17ec1d68f030c22227c43385fb10ea0f8432a8bab0226224c2838940875b20c440d84431e8d02f636f8611017a0eb44148d27104d0eb630880bd012a11ac1d68405112222942a5863d0f1e1ad44dc8d45007e256448282990212344427688990a2229cc77a87ee880b0254308846b0f4a17ec78188791f4a163431e878d065a27c476843ad8c221ed43d38095017a11ac3d283e10bf637cc2c6863d0f1e303c3b381cb102d02f63cf86550c22025423587a5017a2eac08985070a721854202885d1d3628ca05ec095017a124c1dd83ad0f4a1954308846b1a4a2704438887b102621cc56b84ef0f1a177c19685571a19270630880951a4a38bc3d2846b07c2286c69287a50bf60f8447d85390f56114c4d981cb0eda251435640bd8f4a19543088241012a11ac06380c5017a256417c826b1a4a38bc4e0887b1f4a204c84d8626938338bc04a846b07c2270450dc82115da1ddc21787d2938317ec1f087ab08a624a431349ab8e8a36b236fc09508d61fcc3ff86af100e163431e878f0c221c1c3fc86ad10111abe3088e8b176614ec55443c38f5e1e7c1e182a313561abc3088095097e17ac235865b0f4a270436f8a7314362104607884a94e71d5428385350c2a29cc7224a1b898641c43da85eb04de114c5ca8626935712fc2f5809508d6124452a86af0c221e9436f8531135608c40c48ebd1baa049a4e0d08f10f526ae4d5884120e6212a4d5c5eb097e1b7c29884c31356303450d881713821f9250dc53118e21ed24d5c5eb0aae15846b588a28dbf2264421888908a622b2357c7f90c2226aa1e1c7af0f3e025423582a30f4a1abc2488a550dbe0f0c3fd883d10f206245e3858d02121e3c4dc84ed0a0e1d54308865a878702542488a550d5e11ac7b283c3143606244ac8127000224440378ad494371ffc3fa87d5053a3b1450d8795085e19bc6f587b887871abc04a849114aa0f0c4ac803f07c211ac20486b50f1e3e521e1c49114aa08e423587ff1d8a1e3c35a83c317113d964038849111e256414e8185007e3cde3c78eed8d6a2e22714cf370f1d332e3ed907b10191b7e3d286110dbe0252662c2450a7a18325b4c7cb10322abe38789b702fd2a8e4e989c28d5f0254308849114aa11ac4d586df12b200fc0628021075a0eec357887b11223c6c6968d448d5f256401f8189046217ec84783e10d5e1024388832d1c420ca481985070a163ea42188ebd00de049c07e8eec8d5f0f842fd803f0a7210bc2048ce10e2203ac19681270d5e04ec66246df88d62abc2178adf0dbe21ec4488ccb10b91b7e2fd908f0dbe072c5514aaf955e21ec425882120b21f4a557c5fb20d2423c1f087771547203478f88ac93571ffc4048e8b08a641023a1d02b10f51abe6738e290c4510762848a690e862712151c09505461abc3cf85eb090e12242358aa30c22107443388750042227c13889ab113a2fec5578ab3157f185444d4aaf8f021dec35a890b16d23d1c01f82109357008443a88670cae11ac21681b70f9a26ac40d823717560abc71b84af05f9107630885f30bd612fc26187a50856107455f8aae9927195c5664abf8cae2b345fd4aaf897e17c46498872883b10b420e8bab0c2a2afa20ec00b039a226443988550f9609c47ee87111312107455787e69e5710b43e64c93912e280c42a4aa38f5e11ac3d284c30856185478c887715462162605cf1d10e62154551c64112ff24547ee46af8f5e1abc3cf47498b1a1d22357c6110d5d1d26287839c8dbf0f843b687330e2e1e347ee8aa28d5f025415187b5039a1224243846b0d5e1e94745874918161b7c5fd85370a7a25fc4394c0b8cae10b45fd824b095a10ac005802103660bf44cb815092ff07241f08a37211638fa36fc1c90dbe1c6c3bd85bb1a391d2613881cd0d5e1e9474581c9085a25fc3a4842b18151d260e487c510e62eac4098ad70e923482605c3e10e6628dc3c683290c2a3caa4bfc271039225fc29d853920921f143f0904b109d25fe2628271039207344bf87c50856213c005895520bd25fe32b81c912fe10ac3d14aaf8a7625561258aae8d5f073474587a50f4e0f840e481cd12aa1db438d87330e2e1dec3c68fdd1d5e00842ab8aa30d5e199e329853907aa199a551cbc710711b1642184b10f950a8e04a86c50f5e18443cf85eb097e302c551846b054621e443d858d13ae3d92151cc0b0bd612fc2618aa3054641c43da845319250a8e235886310d6163431e878d065a0a8a551c1cd154614e47e84aa38c2211ac0e68aa30a623f465548bb295472264718900504e22a8c3134abf914609c47e84aa98caa092c0df8abf0926031c5544c0b98161e7a768c61510ed302e26185f10c22073476886151816228c62a888c9f532264718903d11113b46413883b10be218c82e829d085e1b6c4264ba78bce292c2f046c58d8a1eba58dc78d178d1b1604a8ed10f4e)))) (q (q (ReplayFast.packedGroup 6 0x2b643c786cb1c421e4c398878d065a3d3c4118841101a1efc3ed82211ee93d3e7108f4f1e93114c7a48f8a9e9f3ad44164f49819e3f92710c8371f72212a0dad01902be1acc30880bd0c320254246848b08d614ec21182450842002c1e18e2f15b206d43c7878d144a0cb47fc8e21202221b20dacad90f2a19bc0da88630f8621b47f18826836b002c1e18e2f15b21e341968e210f1e28948088f4f036a210440b8889097e3d220dacad90f261cc43c6832d0369404644f8899097e404280cc6b3017a186404a848d0916404e2099044948321143f487cd1f4e08a483046b3817a18643088615084604c452086b310761f0c11287f89f6f3edc432406d8d1601b27f7c5e90bbe065c0e0450d8a1a21527bbc88b0fca144c18a450d90ae40bc3ee850d101d28362298a0c9e9738bc3138625200615747184f498d561e3c3c68793144a0cb439881b51112404442941b588a634342508557077e06d40104ccf9032205c4078aef199d28368368a0c9e4b1f043e78a290f953a4e3238cbc99a73fbc7e4864088b7208450687f085ab17540a8415f85aa40f405e8619012a11ac22d878f0d96361c210861905aa415c04a846b207a116c3ca866f02be334a100d01f0b8a0f1c100889099a7222c4228f790fd237ac3e6415f8c3240f416a809508d6116c3c786cb045e403c4dc86110c2a3c942238cb9202e334c0af4d87a03220d253cc843103229243f342d5817a108416a41fb83f62c9c7bb45b7905a218c42087c90ffe09b4258445b9e92298c799864285ab184405e8619012a11ac81e842300160b546388e2f15ba196c71c878f0f1a28941968e2108b616dc122860d14f2404c44f4a798a0e361a2dbc45b1d2640cc28a85b685ab196c82c8a791d16085416a8e390f1e1e343ca86bf065a19bc7cd8f1111ee3dea22dc89308b6225c7a587caa0bf20ec3e1821f1021416629b824507854126842882496132c244234f4b908621547a580cf078e1d8a819d033108916de824882310722b7c2db5049a092421414e85b6a0af108c05e504b9112223c4298ca1111941262c68825078e2ebc162503d817a108482486110c32025423580bd0846104c30a8599207a08c483550498c22196c05e8d35084218542cc5045a096241281ed045207a218c3ff86032091411641d87f50c06411281ecd8d20ae219c81e8868a0af3c348078fcf0f221e54505866f20ae2ecc840860318b21f5282bc82518b21f62825c99712b141265d9882ca08b2ecc41150339ef21f344018bc11061403e807889d0fd2146c42b46078c0e3b6422990328b3338bc2cc4d35847229e22cccc711c6e34d42cc8f0d20fd40f63e18d6f019e40f2584c88d1dc62c2425242b3911a228442c87cf09021faa08cc2b30231041e08389909d4f2124753884292cb085c4b25041903220742ac881ea07b129434088b6a067270c7d58856a057065c0a849bf937e18fa6a3cbeb1a8d3fa632a853902253f4632a81129f530a647684f838caa14ec3424f7d98e22b747178893113a227c7d3855f1ecb255c0568d0c9e7b116c4c74f3b8f6a415c3d74f0399f2284a77ac90b1ddb11cc7e74ed18bf6114c2398bd30c8137ce38389ae9a9b03f472c4d458aba3602315c62b114934d644b88931112226442a8cd31129349e15a805112b131ee1f086a8809300ac024802898e33e0c4334c578ade19d2608c011001e15fa607c00f01fe2392605c5371a992c3e2878c5695db11cc6d94aa990b2144c3f54a738a622f12162c78f0ebe1cb42528643058a172a05ec619017928ce776872c8e931eac3d08453172a2832257c85f10c620ec43688110d7a0eb62688a0c81c702542448487095a1844120865708d638bc1d68021095e219c43a8893113e206c44e83e10abe3d1c3c7878d0d6a0cb438786250f9a09ac07182ff032a0be2257c611095e1d0e7be8872895f15047c18e2f07c212ba2a0cf3d104112be7da8442875b184471780950912121c25682410cae11ac257886710ea00841f083771c6e0eb2257c0950912121c25684af0f4912b61208657123a082c2568c7b004112be2a087a686ef06dc2d184af05fe23b41bb8aac8a83025421586111c5e11ac2a046af91da0bfa2a0c541097e215440c8fdd0ccf245456b454187c2110c40c880f0a1630a2048c79f0f361abc308874310ce211444f85fb0122185484140918c221d0c422809508d6227c43385fb1ad6155c24484870042194c29887490cce10b42a080908e870254235874309861d247ca878f0f1a1ad4196842b14e628cc7ee8ed094e710ac2f8885f10d6280c42647498ca614c4216842b0c2a02444514743812a11ac3a18f950f1e1e3435a89b9065a10ac3a48a331fba20f443d88790bf609bc5598ed09467216c42e88390bf609bc559861510b11d2642f886b0e92213250dc53718191d0e3298531085a1d542158615012235343a146af8f5e1e6c308809508d638bc357883d10f621cc6b586df8aba3b42357cfb51c5e025423586af0f6a3e543c6832d0dbe270679d88428dbf09bc30a8e988d5f1abc04a8487091211ac32986df0eaa141c29c861518163fa482246df9c5e2b7c1f0864108861e3c406802110421ad46b58fdd0aae199c40746af8c2241ba221c1cb161d0f0e07e8ebd0257054c0a78193025502f6151809508d60f0c3088443017a) (q (ReplayFast.packedGroup 6 0x1ad40fc85c3179d42866b7886a986b217c435884d186a219a84fc88b10c6214c7ee8870a097412c431509d90c6255c4385099844a348a3b5c89711121f2c3f389930ed6210a78acf15100141fe83f884291af235c46c4c81819e087c64043578f9a1eec1ab87b69f73228c26088989ebf0ccc1834f1590323c547dc4191900a201c559880881db06440764b2390e22c8c4444c11821213ca51dc00d00f1092612488088e87226c43b88591ebe1faa269c3b11476136c60887428287134c0a1508f914a228c65d8898849320dc0a4884a81b7036c124508d860a13f23a7c74f1975422e19f84fc9aaf22946ab8848a113088c3db49cd84e6273260cc4bf183140ae0108d4f205542163c0832d0d6a100c57850838bf221ca6abc7d1103e223c43c8835173f2e7c6ab4cdf9aca1e043c386bf0cde337c7884c198e9a17d460c507f91121f2c40c882f0d8e21ca839c8450f7e20f441c87db0e9a20324f0c5fd13c1327e3a683290be225a23a6c329021e0884021874d1b5916ae2d58c9ea0e30cfc623506f91c62d4c0808013063141b608e82391aa229aa835c87b02fe1f4a82ac7f3104e415441150698b12362443b506187620c1462350578a5a047411c8da50a0223545354dfb9bf61dca81ec5fb1ad540ce4148e6f10161c3c3de4129825220ea817c4ab0c19407e2ab84db1d2d406615988469f4f3e9c4005013848a3482073cf8f01cd2dae2608b6aa023264c1664e8990721f7474487c0a017241c01049d993b218f27f2c84b053e20821ddc8130d66101a1dbc3b7077613f2750c6230c4e157c7504fcb832e064c27f419d8332067427f4fb990e620642d787ca9cef201c4358e771f5f225c3e887ed20ca216a4b3c96710bd3e9e4328ea70d893e2e420881719321ffa7c2c4c11275116e40688211e3e116a4cbcc47132e235427f4e61834616c22a4c5491cc218fa7bac85f10c620ec35e88109e9f3954448887b1096208467d84069e9b13042674f47866a3702457c339115d3c96125811b0366052a781c64b0d413ba644688771146400c7744ef9909e214c42d8d3110b13a9e40081c7103112be25787f89ccf140427e81a10b6138ae296811b0a013396672888e9b5f21ac2c488689b1f0a7c4df46d388e61b4a690c35d02a1333e41d8aed9086211c2608ea68da71b4c5764c4990ca21cc7198bce988f14046a784fc988b0cfc46f800697df0c1400343b1876a0ec427e43b989fe0ee42804bbf9e724262586d02f10ad046611c8118812302cc20f8090957315043e94a8f97de3202048c0b3085602422f3c5111359121e1ba839486ef043c4df42a3838e2c32094c83d101a1efc071c3e10e1d02562c689be812302cc09486530c320a8c04a80910f3611ac24384890482349407188291062209c4128021105e142c25f83771d4a336a172c3d1090e179c0de82e5090a12f2538c87310aa224c40c8f5f0fcd25566248894917b14ec4aa842d00151bbe37787ac8b5b190426886248a1b2bbc7e6829f157112b6286883886c305e4082428180861efa0d2c00516a505963a88710825302cc30c82a3012a024424384890f3612b409480e30c2220bc4188835030620da094c0b3054602443cd8241012a11ac308842d001634f482c900f1ec218547868d6d1d3e04a40b281a706c20a64322878f0d6a26e46d483e1117a3d6c3878f6b168e1eda0b2c16510f221dc2ad8a8e82cb3c341f08e4317c21e3c3c886b514163e1445e41299ec217ec78685ad201e04a4135828102ca29c40d381a5053219143c7878d0d6a26e41968da907c222f45598e4294e317ec538887510f221dc2ad8c3894e317ec78683e11c862f84538878f0ab61ad445e4b9983ca0054514c09b05fd27066c78892917b21a444d8fdd10b11d0e0da88bd09b51ace7a688128c0f1d0c43a4599838e34822a0c7cd0fa2060c3e5425f8652097a108c9c11089074e786863e836b137c0bc84da817b150440d40b3817a108430a80bd0c32025423580b3036a19543088f830846074c1088daf11f6141c77c86b31c5e16647d3900308a639b450945998b32181c44d8f4709a228c2303c599199e3c943d18a29106630f43f545999f5e20ba108c0b3036a02f432a84230c320254246848b046e2e620e9c0b3036a19547c186110c322eac2988d250c1a08545df41b58c2a06d43088598836b186430a80bd012a11ac30882110c0e3cbc3c7879108461afc505800b20b206d4786886710c621b46228826836b35940da8c471c56074c41687c904e23482108c0b30c22185405e8619012a123424582112026399a108c4130422008277cce2f113e20dc3f788211132217461e87d29b5f38bc71d8bb31ef636ba5c9cb930f1d35fe40188091afe200276cc21b137d2e660108a77836e0abc53b4a5393722712520cfcb0c451ba681688668c0f403c7e7878f0f221e4c4dc8a0b0e62111c76c8e2b0c0e1ace4338f0310d106d64048821038e202441087d302bf086c19840b38c320254235815f017a1acc3089019036a290430a84230166222c42287e90f9a20c4642889e81672e6410a80b308421ba2391c9bd15b11ba62988a530e461ba25ccc0090a62108452986e917321c8e2fd853115b21c8c3c784530d963be44204a418846290275ac82d1d6a2102520ce2f14822b643c786cb1e9e3c9c82f900a9e9f) (ReplayFast.packedGroup 6 0x15b42ab81db03be29cc19c830506660c8c39e807f181e23ec218856309fe169c2e8802101b2029c2c286d90109029e22c8348810b186c40a888710c220fc04285fb053e2a6c05346d98b0a10cc30d808514b2029c14c844b0db211ec1f289188db321ec42f90f91331158e02f852513461d5427a833300fe1cf4218860d0602137c26d857d0ada155c0ed81df0646085447d8109024a13ec25984bb014e01ec2b186190f4e1b6440a88610fc620fc3e390f9053e3dba36cc47b07ca101c38886b50e3a1e3c22086d70d56204422888208daf212c228883a8ac703a43ce808d0dae1e3c4b28ad90c76026457b8a670d9e1c5c2b1840b00861efc13787d28ac717b41f0883b0db221b2074c87b10be17ec88040998f7a20a43ec8e6f1edd023636586b501061ef44148e6f12d1020e56f8af680bf1494605808d00be1d5427a8099084e10ac1aa8b0b010502666fb833f09f604941dc40838a4a001c605805f0eaa13d4191860d042a01fc0468c0f11f610c462b8015005a0d5419a835909be136c0ed855709f600841a880830b0a03a401f80c301722a1c053844b1c0e3b3c3c786cb164e026441644fb9f961be227ac7272191104641d80cf0f850df63e987ef1096158c41b40e7848e10bc0738a3a833f19043c7878d0d6a0cb4203862910f5026641488271a1620da02fc08d0a4a001c605805f003a006c04c80e900a2049427f85010b9e0cfc1aa84da8133017c00d801d0c8e023429280071816303c2be801509b60c4c1c2833f0d6e14040928d2711e6186a02fc08d0a4a302c60788fb0116026402f857d002a136c1898eb314b6007c0e0409989fe0ee4704408ba1921694857405f8a4a001c01680110c8e023460584fb013208c4123812500be007c0ce80290112022c1be861b0ac2155204cc4fb005a00443238c0b0a4a303c47d81e5195e02646e48029082210bc34e805f033e3eca208c33f1962007c1d884490382186c2b08a5a811b1494003865d011a104462380211a9e0cdc7e584f50afa00b420f8ba70c1210540f280990051381e40b880d10422d0c3dd81111015267613f826889eb178c2f0865316a11046292865d1816303c47d801b00a6070427a841f01d226745a88e06811b149400388fb09fe14042c285a70cee014c482841f01d215f470d808c81d3020c758408d8a4a136c19b865d0846302c60788fb16a23fbc3238053083618242088319002203a4064808d0e7d386e2118299056e106c3098619083e444446d8863112221f41f1899999d218fa46dc63f0f1e1e4c383873107d620ec43087c3019e266227ac05309f604948988e1a809b167c29284db1e6a169c2d28c0d181e0c04185830f004214040068015024a08c47c7804d09ea236c02b9131818e2562026c04d2261035e02680d7226300cc03c44f589ea0c2c21848f380a2023c4ac80291d0a00b4479512f948e173c606512d89fe178c7e58124a2571fdc69188249ec7152c31e4a899a463d8c5445129902e11c440a5127a24e205a0fdcd6503f525965328f330c7d07ee4b281fb224f1fc43dd880d1786202a4b2c7ff1082205c14f8964a24b0f1c2ac85c4a2472204238888a9e7f3cfc00a5121905a20944e18834958f2cac563511f808631ca88ec0ff0029446e32390e9151618e43068171028a0ba40e05119800a445e0758b20a22b136c3028638a227219443f844d111144461d4888711221134436510f900221fc44483e3089a354a886c52d0c19442e388910992621dc2883c52d20d92446037818912221dca882c5f919cd440e4d6878914c9440640988290db220f287fc3b106fd03160628492a1fb05440a781b9020943ee4bd88a9056223521b4c33306160da233ac015123e19d22e4c86d10f6221c22685c8a1e343e487883eca1f30f8c1f0886ea1ef046c0d98150a1eb04ec28050f38e0e3872878c3a9089a221a877ca6b023a3542290c52109b543b61208af2a1d343ac26d801f032e43a42ef50eb89b62af42f490e986be2d42798cf3114c5439e56c84d11f3543964058d1d0fe1438e20d8090a1c3122c2088e66a1bf203442187bf0396433286ed05103f1436e6738e030f021fac3f387dd144a3282540ca8110d5436607f84dc81a7148c60640a98152034a2ccc7bd0b321fca099c13303f1435e77387f29857130461550d58982210a626c82d189a1fca32fc65f104d434e29689a2a16b20ec42088471046210c26090b495032a0443650d19c5e21b443588652142213428a8dbca19b20f442390cd1191433e4388817111a21043e48889039605fc2ff90cd89823052630c85f104e20440d58c611f7d432e38b840a84930cb436a8ff90491432628e84fca18f211442b8c590fd13d467a890c49d6b3ad44454a09941220d2862c86310761fe456387c2a18720740e58832a18321745b58898a17f03f42718e4a82db05b40b050bd823a385a14dc8330536207285dce15106542e606787c0a16f045c1dc4c8199021f0a85ac84b101a072c6b0883ca16742cc41644f3919a13ca859c891102e223442088890aba1b62504c82d105e28244124e15904a3284417438387063852858c4c1146d42be28f8c46852f208478f892c813b0bdc17e827911da05ec04e8296a15b208c7b987f4a157209c854cbbd10d9429e3db8aaf0fad42960e58a36a14717fc3d645c38d96))) (q (ReplayFast.packedGroup 6 0x854212842b085a013447d805d0b3e13fc08481251f9617842ab86150c2e122463081db011a20344098815101611ec81e408d891223940ed8c61011a07fc04c87810d9e1c5c04d8873220a20f204dc40b1b361e2a02ec04d0a4a194c2128e2f00c2001430682150856268c3aa841f085a23ec06b861911ca021c02e8e6f05ae026c0bd886910ca3efc0f7897282f739bc472817b07c217442c28873193a21da04dc9071dd5021e51d809a80bb1494329842511f61d544d18061000a1ce419180d70c3210b420f8c61009a10ac0ed82b71c5e020c19c830500060174306821502f616142d380210b9e01ec043827d04d63e820bdc8e50e720c8c27f8109024a023404c8fcb0f02241c2f085570c49035e292841f0ca61d5402684251c5e020c4d18061000a1ce419180030c1a0854215842d11f612240ed80d711e6161427f8109024a3f2c27d8aad0bc20efc2ab8c1f1ad223946308999013613d431240d7809a194c292842d083e1d544d1842b084a01840028739064612240418003092e23ec06b86d90b0a13fc0928fcb155a17842c08c1f02f63e8206bc81110321f5c407845901ad1b6624481db1c5e1c9c48c87131086296414f86d892332464388878d14b207c441e4a5992d22f3c23d87c6923326344988e1d08a2158c26741db90ba1f4c3f7882110f622644b4851917a20d3a041c0610a4a194c3aa89a3000a1ce419c8323085a107c001805d0c1a0854212842b092e013447d81db03be040c83181790bc217a42c285a70b3e0efc25484b30976008431c8e2f0106186424488f314b221743e987ef104221ec44c8043123129662448e2f14b21c9c53a871310861f2c43f847b053e245c4b4472790760a7c3934a7594ea21bc42887e30f16246253ac45114ea213c41c885908f6351253ace1d146a1c0c28c86a30f6e25a43f04a59902220643eb880f102a146466648f391e62064260881c91e72dcc2f989f711e618fc3c786cb202a31dc26087ca93ef3f3414f90d491e71efc866884281070adc47280c900f6020c2f88fb918c223cc4ccce2f1476241c4cc408391ca020c47989f71477203465f882093ef38bc4cc85d1120e1f4c43d899d87c2388a4ccc82f104a20a43ec8e6f1dee246628c8db6920f09bc2e848f384fa026a041c83b10da2044413826f04f9018629286530856268c20f88fb00c2020c69985250ca61d544d188fb083e10ac39c8061867e37dc00f80608107149432989a30eaa020c39c47279022217c0d5886118f21b6648a863e8ba320f41f090de89131b6487c885e85271464149427d84fa1e344b2427d865a1b545338726813738bc40c881d0fae203c41084590a323faa041c5250d6e194c3068215084a268c3aa841f085a013447d800100ba13f428085850b4a353c08480ef01060364717827d0912186415b809b03d209ac75190ff0b9e01ec2e888e595be3cca2e8c5d111ca20344108d7d101523960ff86c9065a1b547fd8727905e20dc4b988328ba311640ff86cb0f1e25922e7c489089212dc064445995de20820ffcaf71dee07fa04dc0250076026c064427d809a1494329842511f610b44d1860d00020364717841f0eaa085430d827d004a00ec4ce829908b218fa2b1c87f110e157444144618f1621ba22cc78f0e0e1b2c22c83ef102206ac0ff44598bea43e44b3443588a2278a0adc87f10c21f8c441815b10a109f60f4820504fa10d206cc0d903d20a2c60b843587a63fba06cc1dd010b00ec05186388107161429286530c1a0854212842b13461d5420f842d009a23ec2ab85d1010a184c308804708c2036425e846b010620ec408885f0f86209c0e586d913fd020e87c837d15be19143c786cb0106206440e87d702b6203a1bec82f104a1f64419815b8982035e28c893a810b155c0008c1f1f4209ac0bd82950c3238bc042885d0fa61fbc410886d1b7621ec44c85190086317c0ff40858c4a1e043c1877b0e0e1d4c485863f0c7a017c23d80851c3a217a042c451086a056a02fc815053e20fa026c525009a001407c805f08561094471405f80be4324292804d1d7a08c400280f916ca02142b685610b0a15bc87f88e50aae091c10a8efb09be302c47d87ab01ae0fe41028d8312c9035e06b802501ce0df4235844915f10df631e878f0f1a1a2c35a832d025234344088c8110bd039e4108dbb1caa3fcc2c5868681af07a4102826b215625943c68795065a19bc686837c810b106c21088e280bf017c292804d01f2137c6058907000a23ec1aa88e3083637dc19f80618b4a0d4202fc04d0a4a182475e404d8a4a017c00180850ca61164030823120da01342df8d9d19360cec1808339024610c400684db0042035c2be404d810a194c02f85cf0099018602f80e70676017c073830100c113d6046878081cf1494864912f09e9018604286530a4a017c2b184590862000c47d893709b615f42e780331b3a049400d806101cd1be64858ad88db343e453a456386160ccc49b84f488b3021402f8525181e27dc188801509b600dc304834987fa32940f2408580be149447d87551346183403f873d09ea0c8c18083330672137c26d81df0afa021421283fd13962d4422584fb06a2161457d863d0f1e1e4c35a8731014e101c20683e50f15029e3e28871138e20f2042c05f0a4a268c3aa84f50c1a0c0426f84db0afa) (q (ReplayFast.packedGroup 6 0xb544068819102620842fc8473089e205430c880b1ad6185422c42d58a4a23ec02e8045048a25bc3d582d50aea16042e1884b089e186441f45818fa6113c30c87c68aeb21ec227861910dd13d672a84f50d550b5629288fb00ba0114122896f0f560b547d290ab1ef6114c82d42d58a4a291c122896f009a23ec213800b05aa16043e287cb0fa61ef423985f9089e35ac3e3855d0ae916062c088290b8711cc2c5c4f50d79160610f86c710e621ec2fc844f1b8e1b7c43742d58f7e20f441184730086132c3c786cb0d6a362c578810906460b5428145758c2a1f3a2b9c7d31122212c410888710f6033c547911e89eb1e3c36586b507ad0c6e3df87bd04de0c6a1c5c5f910ee157488041dd9f22186444140458a4a23ec02e844b008a0774214841b0716039c3d5844f083610a427a87bf101a1f6c41e883f0442010c239861915b22aac41144f5889e106c2148ad309ea204c3eb87bb102a11cc6428619101513d620d84290f4e11de6c186bc87af2a5c63b438b808a106c21384290a4a23ec02e844b03ba013423b80050e72040c19183050672004c0bc83d7225a16142cf87ab07161f4c425882110f6087c369829f0bea33da1c5c42908361eac227838b15f602321c5c42908361eac227844b0c3241fc2fc84f500f61124235838b0c42293476784c10db913d62fc8ecf0f1e1e343ca86b5065a19bc7c8855d12e6440451d8473081a2bc477b826f0f7d11de5908d0301d605c40bc8a5b0e7111d60028b208717106c214808d0c321854472907f063717e432085ad0f2a15743378f90811b20543e3883f00be087c04640e78fa6212c410821f01cd0776026852511f625bc323842703b20a2c0ee8633182e3fbc1c583fc83b3191c31c8575008e15cc01b83fd190e001418d408d90de1f1c41f878b0b16033c53f404588960174026852511f6023402281db084618444b786470c26183c8898215084219740ec863904d60a2c7f783bf06a211343e3883f10561f8c4288a9d0a322ec21a8c83b10221f0c4138de710c107662ab8a4b09f60d442c287a50bfe113440a882b0fc62144441851913f2076445a434da19e20b215bc04503b6013430986110a4a108c02e88fb069a0adc3d5434d908620343ed883b107e208c2ff83e3039611d458a86b70982211a15bc2b70f761f0c3e587c719fa17fc1f18912856f033c13e834d102109f63d480cf056e17fc13e8818856f0f8c06784711859076e29280450846017447d808d03b6444414b852511f60adc3d0447586460cdc41c851914890ade02e9111009a38bc21182b70f761f2c3e3847119fe22b42ae87bd06fb185c3e742b788462b4c02e9111009a38bc08880cf056e44a440584a30e560cb4311861708b10ade06782b7069b09f443042b7972633f43d442978fa6212c41088870527033c13ec47113e633f20edc08d0a4a23ec0268e2f008a108c30c81db0c2a09f43c08f130f6909f63da8e2f20a607fe41d87c320be044441341db8a4a23ec30c808d00ba013402284231ef6076c34581ff08a605ec41d86e104de0cb430a8f4a83ff023429288fb008a108c3e987ef10962b4481841ef8d6e3ee422141db8dc61ed40bdc4531fc61f0a04dc3e910c5011602e804d0a4a23ec022861915f6184c7179111013621c4420881710c62f4c355409b808a1864026861300ba444429288fb1c5e122457d87a10136217c40989130d55026e29288fb008a186402e8afb0c261e843ce86bd0f1a0cb43c786b50e0e0174888804d1c5e1224292840706461adc1f7886d010f219451888688107033c25187291216020c3558812810727bc3ce404580ba013429288fb008a020c21780870c2225bc57d82150136036443881339082205c557882c81b3026c57d88e502b603640bd8133108617fc41d417b90e617fc42f415b9052209c4058823105611344f740d981b2203441e90df03961adc1918cf681b32bec06c8133955e035c40840d99026072c22186ab16e61e3c2cf86cb0265035e0678aaf102a309c22689f281372bec47287bb0f7a1f243df87c30f961f143e381cb0d7a17fc2c8878f0982170c2cf87ce810f149447d804d00ba0114041842f1c5e42ac04680870f7a1efc3e290290fa5023602e87aa810f38bc472808708e606143c7878d0d6a0cb481981290e1e0a5a043c87b1eaa20f44148ad30221011647285ed0d662f9c2448e6f0c220b5c040804500c6088485483e108a6044441e408190e20f84431404585ae12242198e6f0d6617d42f680451076217c7ba886504de0874239878d0f2a35ac79886d50cde15740408264808b0b5c73785f50bda0f84229883d1fe23e7c456821d0f0211d423b86cb0089020e02e804d0a4a23ec041824712de02343d58e2f11ca11cc0c2878f0f1a1ad4196840706461adc0438ff91f72110c41b408d9c5e21ec7aa885f12523fc2041c05d086101862398185122a2f3a02ec04d0a4a23ec329842d083e1d544d1860d0856109410a80610006001439c83230106017430986110c1e239424480d918c2155c0ad837d011a026a04cc4c117d5023639c832308f6026435a878f0c8a161427f8109024a02341df84fa813721cc3f08813109e2dcc2ff8292813311ec5e7408d8e2a1c6433286d103fe20643eb880f0a320d3202ec525083e194c3aa89a300c2001439c83230c1a) (ReplayFast.packedGroup 6 0x242c35186eb11961cac5e38bcf094220dc19183470c321adc4438fb9114618f421f8543098d02c629288fb009a017403580830f560ffc05887810ef61c1c485818505321ab47ba895914d62442058c52511f60134024806b12de38bc0588f130d6e0c8c06088ad18f620ea060c3ff104e39bc35440b18a4a0124026896f00d638bc30b808712ae31ec381832312160b52041c3ff009a25bc0358e2f0a4a012402e88fb0182020c42088ad105a02c43c08707213902c602e804d1112012451885648107149447d87a10a4a23ec02e804912de01ac05883ff02321acc04187ba8233149447d804d00ba01244b7806b01820ffc2188e2f02de128c06787c3115a1ef4249817b1c0a047408c82b50a4e0082249c1211aa2082a0bdc1ef1f5225620b7c06b009a25bc71780490e52242c395832d0c4e0614135829903c629ac0c4895901d607ba060ce2f0fa622444258c2f10d902c61ff80b10fa613d442540b18f561e840f6816f0b161c1c35687c280d701743d5806b0a4a106c4b7804900ba013447d80b115f639542398873107a204c5d485f9043e044430c8828816301ac20d84290a4a25bc024805d11f602c406080f782f61f4a060c52511f601740248429083601ac058804d0182128c07b878f0f1a1ad4196831b0f4224b406787bd0f9628c430b8ee2863717b42fc84090f96010c40c40f795b2061407b861900bd03de3d08cfd01ed0306024804d0a4a23ec3958729065a242c56c8fdf030a28c430b8fcc816320f440980a70d021aaa035c0c10836109c214852512de012402e804d11f602c457d831b00d621043f28889112221c4429887d0bf21464456882d09261c4475685658c2e2232249c3e50eea31e4203803f064625644ca82b5000e1dcc830847787f20c1a035c52511f6013402e80490852109c20d80b106362bec23b8873107a1f845d4884f014e08a4067851900d511de29288fb0f42149447d804d00ba01244b78429084e106c058831b15f611dc25180cf0f961f4c3e087c70f6e17e428c83e509261e043c7862705821902249c5f90946289435a840706461adc6828ee288ef1cb4394868b0d6a242c320829912b200fc63c848c882708a406784a300d701ac396431b8f562bec046831b107a204c053868119f90c6e57d83e50f422b4c0b786b5080e0c8c16a87930e62128c06784770f750b5631e858509f905be396878f09461af407bc0cf0f75039e57d8ad90f1e1e343c986cb0d6a0cb439880a701ce023425183e5080e0c8c35b80f71096210c2fc8f1281ef239457d8ad3019e15cc18d87ca81cf210440b87c902fe20b2058c4290a4a25bc024805d009a23ec05880f70b0a16942d3859f01ce00140b7802082f7212c27a882082df1dd420d877307ee18641a088e520fe18fc3c7878d0f2a1a2c196866f082628c47c840e7884e106c3ba80071642048488c861901ce078c472907f04d617e468740f78eea106c21380f709fe13f48218cb1067e078c00e81e70c3232241fb844881ef106c00284fd09fe0c0419c816f09261dd407b83f70c32058c224416f8eea106c00d812506820fdc07b40b18836109c29280b1211a0ec484540b1809a0dac214852512de017447d85850b3e18642b2404980ba013429288fb089602c4118896f009210a420d817b0eea0b540b786190c2a0d041b585750b0a159620d85648aeb13fc27e812117dd1596767878f0f1a1e5434587510cde3e4420988d91112210c3e587e717aa20ba209c7d30fde22444c5884a8683396c742895882df02c4118804d009205ec3ba82d50a4a106c214896f00ba23ec57d83a70826354415a8121000e1dcc01b861b0d6e167c2b283050aaa34641a0816f03c5104e4ac803f08261a1c48586a30c7a2a442064413891a153422787d30fde104c425454d90821f9420987c8891b1f1c41f87e3082708a403443a790e221ec227886e85ab02c4118804d009205ec3ba8525083610a402d9045041e16940908007067213f20bdc0b1018314948364049816208c44b7852500ba013447d817b20da444430c823105aa01bc10789590092048c06082ba85ab10bc211823103ce44643b9404988463e9488886191c5e08c4225820f12b2048c090829914aa0aec22480490c2a0dac003830509fa161416a889110da0b5c59f42d5a00638bc71888d71ff105ee02e80b1046225bc88886190a4a013447d90ef05aa05ec209848d16fa083a16ac52500ba112c058823112de444430c88fb0e7e43bc02684490c2a0ec416a820f024237ec00190ff00263eb216ac231009a14940f7900b0242030c0c441ef8ee6008c6fd417b8462124452a818912b20484833800315a902c602e804d0a4a23ec022824512de07bc211841b1c5e444422c86191ef60b54058909b207d02c671891110c323dec2198e2f07fe112c235873f089218541b590031ff213042ae87830f0e1d4c33788d90a9a05ec1d38155016242ca16ac045048a25bc3da41ef808a09144b7852500ba013447d82d5085238bc88886191ef611642ba82d71e9e395419181ee8aeb149402282d50852013402e8e31048a25bc88886191ef611640e58e2f11f615d40408615200630ac7fc4575808a09144b7852505aa10a402e91110c3223ec0268e2f08a63dd43c6832d207d116678f882085ab0114122896f00ba013429288fb0f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc09d82bd89fe0ee42d8414b81760af44cb40f385fe0be409d8ca709fd00d657c803481e3192c4a1403595fe0e441c98e6b126e08f401a811701e603c40a5857b0aa236920a5c529037e052a01ac66715fe0e441c480071ebe2b1401a81e100162c2e11e852d20f2250a333c23d03ca078c01880f3000e14b411e81e301e607940188c2115fe0e4449b83890aae0c1c1918e0d161615ec212906d0c2e185457d866710e621ec4148871102621e4437909b11ad199e59f87c9102e20b43338af0967f2cfc1f284070d6a1e043c786411e462cec5464b3f8f16205441582a11a5d2cee2fc831b103238f44174b0b847a01aa57fc23d15e623b479f4af98a5a08f46374ac5847a07947708ca507220ff2543c219038e0cc44928b62947b14ec2148cbd158926d623d888682531e744da8a3d150e04a43cb4a87a0a2122451e8bfc8253320c3078b7281b3122457d8a31136a28f40e68ad90f1e1e5435f86b50ece19bc2db8129206612fc89386a91e722a1c06c4aeb9062211440d817f0f992b7e3e287e1109e217c832887295a3222428b87e4957708c41208a30955b20a40e58812937f04244df4a9b936e31e254bc56d1a712a4e075812491ab31d448a8c7885a342f4168811d11522354061820e951f08e429b90ee831b18f40c68640950f14b45fd4a7f847e0a1417c4a75878e113c6de4a6b87ca2bfa52cc3e31bc123f63c7859b093911a623d846888f3146c23c8665136223f41a74a3b901a28ec4728cb712c9294e26e84db027a0fd41c78aba949b1fac11c881c84bb073412e8b549497073412e883b07c20cac80e4a45a12221aa518c87310862da44174a2790ee2b0c3f049f7846207924f9c7cf110620744e4c3e513dd2666430886b102206ac2c686d88d531f3443a886710361aa444548db9102219c4458f0d089a236a4cac7cd113a222c2008856926b17fc48cc3c7165924464f28874920f17fc22686ed93861bb4521469184821efc118880d042a04a441e871900861a4403448f3903a328440c48d9904a213c3e08aaf101d235e2fc855f1519129e06784a691a711c45e348c390aa156442c47539526219239cc10f1c59161e2c385e68e4f148c28046fb889a0f8c49c46f994ae18e236fc78f0be6294a36ec1c91bc91b6663c847b16651b4e1f2847b14051b1e38387708d53010c67d8b888b9f0f8c4898cfc8b8314ec49a45a5821e08640e38043193e26dc68a458b848a01aa2c0c89122220a5a2bac3291b62170207bc0f710f515ce52188868acb1fdc41c84970f82412430c885107c611342388d5283eb1eb422685ff07c607d41f4893108e22de22b1c2410312253c09081ee8a4f11c44e142b780d6012411882b689eb0f1c28b848106a61bec37a866f0ebe37ac31d8c58898f13d443f85271102158c4428515098d158e43f8613110e17e404145278a16131a27acc0b0fc613d4442851b098d13d63f1804d1102144c263c42110a1124e6e28af4868f16fc16acdb90a010b46454833b023a148c1dc90bd1b46001c4fe8aeb11850a4e0e582930fc22d2c43a4293839627fc8538b4b0f9907fe59d879283b71634287817b08e617c4501417b99ba0e72073cad90c2e3f62041c06b048a08c430e81db084e01743d5852511f60134024806b0462091430e81db01061864123805d01cd05be13589d881cf185c0bd816f0f7e1f1c3dd80e70f9d05be0b7880d22522bbc06789c882df05ec30e816f107e158c6c081f388362bea0b7c47102de33f43208fd910721f6c28689f714621464513416f8f1a1e4c1968731146205bc251417b90861f2c43f82931031046688f87ca81cf157467f408380d60914118861d03b6085402e852511f6020c3d580e70092013429288fb0c2a3c4a073c8e50ef61e1c485866f030a2ea4472861d08363fb2041c61d0105030623888ac810f1be43bd408380d6091411881db048e012402e804d0a4a23ec20d80e680d7017429288fb12de020c04387ab00d62bec0588471107e05ec415406b92de1ed4026896f00d638bc29288fb0092021c06086151e261e04383811882f701344b7806b1c5e1494024892d0f021c1c47d8087023301743d584230842002c1f5883b10da209c0ff87c3125a0a741378111019e1e1c114866f0fbe0b4408e8d948183017403580830f5607cc043896f00ba020c29288fb009a012403587ab1c5e11cc4698ff0810f020c035896f0092017402686190c2e021c448811910c5021e71780870162188c3c0870708e20fac43040b188e2221a043c4710ac5020e026896f00d638bc292804900ba23ec04180b110c620ec436885f08461f0c06784a30e560cb449680870c2e209a058c083009a25bc0358e2f0a4a012402e88fb016203044208119115a20b208cc05d009a22244b7806b1c5e012430c861710fa22341f18a31015a026a060c52511f6013402e804912de01ac04180b11c5e030449887070e561e0425181191fe2108c7a487a08233149447d804d00ba01244b7806b010602c438387810232108c30b816f14621eb20b7cee3108d0466383878110e6401c30b8876818301241f540b19c5e2244425887b08461f4c06784a30e5a1ca4383890b07d22f1c1f188370c32221a041c04d12de01ac71785250092017447d83ff010610bc0588891109621b444c82d710ba255c38187091262) (q (ReplayFast.packedGroup 6 0x1404333817109ee040222fc7a50c0618443fe85310c8e15b476d845f09ba136c306873d051e0e3c46e8a53000a25bc080800f08cd0a3e39e86470a6218342b684db09ba184c31c828f22360c644b78301027a1c9a39ec6470a6218342b684db022631843428be721d61cf417488dd0c71117e30188030c8e14c430788050ada17bc2f6861309ba18346cc87f308be1fd452c87d51d2605143f890eb083e30cc3fd4a598c0614c4323856d09ba17ac096851314b21fec20f90eb152f43a40e0c1710381117e30682150bde044c7c187f10faa0a8408788c70a26233c73d423f919e231a0cdc28508be295c07f819b09c2078c11f8c8c8c9b2a5c2b68d250c8e14c4607864d21d643a40e046f98ca208ac0f184d501fe1be2636c60f205919363268a571fde18e41e98c1698d300b400345798af24362630c5250ada1374323811311f63e0c6c8841f0856169c54981a492df14942b684dd085a191c215841f00ba25bc12881a5024204040bb81710c7212cc2f44c5f96a61834128842f068e41bc19c8eb298b3146c62c4c57864622a2623c2990ac63c9a617cd310f122d62616c5d905fd30ae7458e2f0a621d52610c78913512ff6215841f109a1b4c42f46e58c962b321edc51b045206b4137829d0dca12721d7c473007e34ba1b4c36906660f6c1d785be9633158458c4bef85f2070e17f819503852fb662c8789140d26ee3c4863c8ceb14d433a439d8bd60e744dd8c8e97d72ebc39645498bd615224cfc33f1bee267a4e9d0cb0ed90c0e4e98c4281db177c2f083d1060603b42aa41a5877214045908eb3034913de0028001208613dc26e4be78a3e3e4a5e8c0bb0172084a297c52f047218345e7c42b0cb52ec63e8881f10f2010c46a4b998ffa1fd43f887fb0ff211ec2288d8096fb1e2c41f8a1f10292de6213885495ef072c60a8af696d318fc2688eae839f073c3bd42a385461aaa15dc01d003e0aea281c06b085e14f44b08e05023a338406180fb057631b40d190130a051bb644985ff0dd904fe296853b0a6e04fc30783ff084a0244244842d16d2225c42a88930f96225440c832919ae010c6344b69884a0244216850716f20ffc5b48eb696f338dc1ff8489185104fe212842d048a2df4670813f16f12df629683ff0a6e109404884890a76141c4ac82990c1e3c345b486450f1e1c1c35a89b9200a3ff42ff83ee96f30ffc2968091091214ec0c48905053200fc3078b6316d311ec3d44b6388123c3448b4b5593861eca237c46f0e592d2e42d885d10aa060c42b49c7938e1ee259fc42100152be6498872b138610842b246ed913a1bb442b4ac58b1a323a541c1c7173528463e5910f108528263838a42932f1d842504919900e1ee43ff87f50fee129e1e384a68b571cc44e1455388e23612294c09110ce220433886131c49057e0e3815e898f3d8c44f44558d6a1c1c244909f21e23d621c0c86310c2428469b41dd89b6155c1188ebd01fa0e6c65980ff0eaa016c003841f0842106c20a8091060e18b41b5855307122a0c1c08d25003e049c10582990a52131c0ee87df0fde11543f144c790a2217422a884c83bb024430d823103ba131c289889f0b07219c2a8cd9b015b02b43b841dd83ba220444f886708ab11c41f185fb08a907762a881dd1cea40b42a488688aa33a6c45184c30a91077668687810f0e3aac383866f0ee20772294c7e51116214c431887d112222342898eab1b350e6e1188cb30036030c1cd44f18a36166c21187c909e2127442044f188461f2428f812d0b3616d415788171cda14a2157c4230c16106c69e851f0122181402a8d2b09e232cc00380ff09ae10541838371055e06246f782fc86e33e3c07242af855a2474157837b06e237e430d8c17173114a6110813488ab113c5f68a8c877737f400d902a847b137426d80ff08a905e62c487ce81b71f1c36c87c4806b185c30a852d1286195c57c803501b615a471791110a5a155c836817910c221b441388631022188c238909a82f338bc88887a907c60fb4381870712161e043118837112220842388ad681b7036c57c823d03c628440bc858281b7036c57c80350aae0a0c61286151c5e14b44a182dd1c0a09dc135865722220eec21085290ae61ea42d58551120f11c443145ab88e2214a2b9c88908e221fa2a8c7a907c60fa4384870711961e041cb86250a2a2292294d1110a5238bc2a886250f021e14383873122422b5c40a857307c620422b9cac501351546452885d1132221c4368907112114a6717878f0f1a1c1c19686250ae621b21ddd11109122bec1dd87d310f622444108f231a5a1c3a1ddc6250f021dec35a890b20660eec19184fd0b0a276206dcaf9006a155c2178529184a38bc06d826b04ee14b44a18423085a0b74702861509122bec88885510b0a13f4191819f1e4618943c0877b0dea1ad44858a0907772b5c1dd4551a2222bec71790d10aa216ac452885d110e246444845ab95f627622a8c9d910f5153e1cb87ac81b7154401580db1bd2001a06dc997006a10bc57c8529184a0cec19c8e590a9e185429684891c5e16ac27f80210276036c14c842d15f64444320878f0f261c1c398909d158b0fb485084a0932f153c29684fc8ccf051c87a459788a221ba2a8c23d03c914a6008800f050600cc2cb85828297383427e8e111ccd03ce079814b05ee) (ReplayFast.packedGroup 6 0x11342388fe107463a243ca419b8056041c21083570c1e1844122841f0c2607042da84d503be066c1a384151c1a00a403d84d709e321043e4882d10a61f9440b849f0a3612744b188b489af07042da87a50bda07ac22684711fc21c8422041eb905620fc42888830fc616240e1c51b17d9066e0e085b50f4a403c0f58f0d033611340e144d58056041c21083570c1e18441228215083e184c47184df06020d1c0e085b5201e07ac3d285ef11ca074c0cd88db0f1e11343658815088f231c3f14357800a41d2083c1070c1634f20f5ceb5119e111a083c60b0056107c083419b91ca07aa083c19b020d07ae0e085b50bd63c340e9878f0f221e4c36589b914161cc475a822f218e270c1ab89c52251041e29b85350a3e141c01586130c1e07ac142864b0d62078c26a8639010a112c01181c10b6a3c342f781070f92205c41687e51ba22b9a083c091038216d43ce81071e5e0e8c3c7885713723eaa083c46b08e21064415888111060c8c1508106874716d46188f2e86af07043f487e30fba0c3e238899a83d7183c28f80910a6e14d42838613038216d43d288e503a63c343c787910f261b2c4dc8a0b0e623ad41178cb9218e405c5878357199606b4253844d0fc5066e015851f012214dc29a85070c2607042da8055196634ac00384d70c1e0abc20a830706d63c340cd8841105a214c3f28a0709e21e3a0cdc1c10b6a3c343d2819b038720ac41f885117da1f8a0cdc5ed089a11c47c48721087d02160f08084806742e441c402b833600ac5ce81c3046200ac69e819b038216d43aa8431217e32b400480ff0cea004414681e5006600b426c800706d20772019c4db0cea0c2c634402b838608c40f58ebd074600cc015891f000e15e426d830f00290e8e11887550c6207920f5c1c3033607ac11886130bda147c29b809115f617246fa8cb3007e0e8a2e4c6130336070c0f5842f0a3e14dc0488afb0a0e07042da85eb0c1e3e24786878f0f2201bc35a89b91416241484f810909da431a1d1c60f1f121e3c35a84090f4d07ae11882850c96044c74e8acd03c6147c29a80f91f0e10c20e1c1c10b6a172412381eb00ef0a1432580f10a6e079403b807301fe070c53f41eb83d61724217819b107a210441c87a508e6184c47281850f261cc40e089c3089a184441f41eb8c2623940cd81c10b6a1e942f683a301223a4457d878f0f261b2c35a873103d614d429b8fc5213e3ffc11789c3089a1f8c524888083d7066c0e085b50c262394748879114161e3c4dc86b50d96024457d85c9048e10bc307909f1e1a1a4407e9097078601d40f5863714351a460e085b50f4a17ac807822f218e336c6d443a38b92091c0cd86130382147c217807f1d7a183c1d1834706461a443088afa8d2317b456c878f0f221ad4505840710e2213c43b87e10b123162333c5850b7d17263d3819b0c2607042da85ed0c22183c57d85c9093e1f2440b882d0542245c38745c995f607042da87a51c523cba1d1c0fd01a6247c31b83a285271f643ed87e308da429a0cdcc0b0c92183c30981c105261f8441488770b12066c28f842b12861834427883d042a281c23c879083370704307829310ee1624309882918161f8443a85110336204c6d482a1119a1e44627419b8526302c3f081c110ea1444324860f10ee16243098829085a1d543e2819b107a23f450342939816183c30981c10b6a17b42f585c90a0e147c29a866708f6066c348842d1a7a0a4c659803f16c63de47c68f19065211a2149c42d0b92066c333847b0a6a147c605860f0c2607042da85ef0bda17ac3ce8dab20e62b4c14946918b92066c333847b0a6a147c605860f0c2607042da85ef0bda17ac10a8231048e1e746d5829320e5066e29a864904820a140f184d5033618e2333c60f038216d42e4851f1e1a14d430886130bda20ac428888311020ca466b874b119a1c5c3c8840b140e20fc142842d0df211822e4c6490c1e184430981c10bde10b43aa89430c1a10ac47282150b9211ec41f882b1106118440a8c4f137a25d22e4cc0b0c2617b434888d90c821e3c36586b5038217b45018aeb080e0c8c2df8501068e0684549800511c5117e29b89a2882709046f64405909233645e341c18f66070414b43c9850a011c2ec8a2903c90a5e85187a48383070414b842b1d1614c447d87a50bf60f2414b8e8b009a0244217858087931e942fd8891052e3a2c0268091110e2eac217884b08421f4c43d8e55019e172439687290d6a242c2028c78852f1e942fd8e8b009a227c048853110ba117c3298655112244440588297181608c475e884b113e1fbc2898cb3007e0f2443d842308261f4a1e4c5ed0bd60ca436d83c918390a5e3d285fb109617b45a18297053e108c36d887a88bf1e942fd885d1d16013444f80910a6217bc2f58c2b168601fc3e9800b20b21fbc3a6887b083e34942c041c18ada1934323853108be13743069025085a43ac874824d0381117e3d286030c2214c432387b908be10843338e930fe210ac3d286030f721fec2f785ed0ffe2c1434289ff0fe9199e2b687a50c061ee422f85310856136c22f87a50c06108430885310ada1ffc58284dd0a6215b4323835f0bd2183410a87d509ee200c21087fb0bde17b40b88fef0c26044c3f987f105421c3c4db88c689ef14c45b2852108560d7c1aa90eb0bbe))) (q (ReplayFast.packedGroup 6 0xcac3f288530f9241943ff432b8ada25bc226851914690266015860d042a1a1465e8d650bd202643e187c70f9e1f241f182a5898209562268b148133239412a809905460a941f1887d107e2f0441542a59076218c413826d06a10a8e3fe83e30ff102662f4802b01321ff43ff87f30e4e11c422140999aca00ac1518841108e20ec41f809920ed0a8e6b2802b025209b415188db09821aec48584f6854700ac3b3871b0dc61aec5e185b6825320b4415883308e2130415140d981b2184424486470056183410a860f0c2607441528685197a3594472835f0e7a04a4195882916e609b445f432b891200ac195847b13fe1e72195c883102a1b3c41541298c2618443e187c50f8e11ec09442a581b2184424480170056191c30682150c1e184c0e88955054a1ee43e187cb0f6e1f042d984c10a32411a152c1d1002e184424480d9118a191c30682150c1e2554015861302b60a9415f82371aca0cac36786a910311b3e1a680430d921b3c3998717098231e443f48c595be1fea354c7f10fae4194408434d85422322195c855109e21445a084c108f61dda152c1d10c26191c3068215002e184424480d902b6183c4aa802b054a21543fb884d1072130419542a583a21eb40e886130c8e183410a80170c22122406c815b054a1f6c3ea894904da2512152c6470c1a085406c81d10c1e005c4aa84c10c261844244815b005624e415287f91ee6413a152c61109120364832879a826f13fc27e81090646101c09b871482b71fcc413882f0fb224fc41240d98c22122400b8647086200ac30682150c1e184c0e8823100ba291c3ce824111ca38dc377873d01ae0364414882f0fb2209460c883081b3072c71187330d923d7206bc7bd0f8a1f3c3e087cd0396297a00bc02b0c8e183410a860f0c2618440e884210856122457d80170462291c12082b7157623947db873d0d520d3406b86fd0f7a1eec0e582a481af12240ad80d70df9005e323842b0842183430786130c22074400b842b08421a1465e80d8802f2bec244821512ea08dc462802b1aca005a462c48916e61c9c4d984c110ca20643e59113118926ce40e88330fd60f043e74975805638d44a8897492f31e7c0158bb292eb25d40158bb315f61fcc4138829105a20ac3de844d1a9125d63fa883d10460724525496fa09221324a8c72709820064419432ba12a072419549498fb207243ea49458fbe1f8438587d492731efc3fa90651075245e444818510e524263ec851910491de6444882f0ef22f0c42142e38fd61f7417187e091fb1b2c73148dd805635944a448db8e4e3e9c26088470f9e12c443442558056359440682551015233e78a86010ff61fd40bf87b88b33202c2cc88268e7b437c41147279722200206cc48901b20d7a00bc7330d12005a347c81b1366205a326ce3700562c522fbc68f002d17a62b98a1110c916ce0e4882720ca1ef2028c051000d15b63ed87d50fb21edc73287de888f1fc440c87d7102e2dc4407818b1021026e71b88e500561db42fb89450da2026c2b684712252111c440456d9c6e00ac3b3878f15b114a629487cc89ef2074423888d19fa220a1fac2a1159d0a3e43a847b1101084e5ff887e83a3084c0e885310ada13740b884db0c8e184430786130c9a183410a814502021c9c0028237049a0ba46b2863908960fd401588dd084213dc57d8489051e169c58a8939100a130c40145a78056209c42f88111cea1dda147c02b0f861f3c59787cc84270744298856d09ba05c426d8647084a295c31c864d0c1a051417481011fde001471341d18ada14c4323860f0bd21784147801b0b4e068c0d0861109b62424309864d0c1a0854875841f084a10b4259802b0912389c31c800304d60a2402d82131aca0d7c0e886bb0d861c6c4a283ef1ce90d7e3dc87f50ffa1fcc3fd87f108f62aba147c56d0c8e14c455e85e10bd2183c26d864d0b660d7c875842509660a3a393d0eb152e1372390cbf30ebd1be61378cb48d23006c53b416b841a25e405c837080970bd4348800f02d609a430c8acb046a012c04946919bde082a336ca57050e364a333c63905b23f6a328c1b71c3d18de6358cb28c17062464b890485ab0b5427e42d3853a234c59582d28c0719b425345c988da27ba2a6cc430ec23162278c22106ed135e14286510c71135601f88ba83ff07fc5e3429791a611c422681fe805700ac14b448d853e1fd223cc4730ff500ae3d2860300561e6a1e0c04304421c3c4db8b2683d73cdc69841c18646199a0bac0430db1034e12280fd01a6054c0ba84d68337166c67541078c1a107c32d402b878200ac0cd8423020d066e26a802b038216d4211800b01e2066c11881eb01fa392c14584d683d711e4048819b046200ac07884d506ae108c3d2841f0c26183c659803f03d61e3c383868b07d61534226848c83d707042da81eb093e17220f5c1c103d611c45f04479833600ac07884d508461e9420f86130c1e0704836861108f213c414c8959082a13f42c285c91a1207aa2e4c841140e20b2278c1c10b6a13c424f863e89e307044a881ea88f31e3c3c8870707d611e422681ea88f321043e488530fca0e8e1148478833700ac07884d50846002c30981c10b6a066c2bc84d70c220e8a26bc0fd18750e8e307841f038216d41d184f089ab108401543a391ca07042da87a503d6) (q (ReplayFast.packedGroup 6 0x15401d407981ba056c11b8611002e14e4292853b084601bc2478cb3077a00141a1400d82b608dc32382f90532005c24a863908960374307861307ce0a8c30885390a76003429281d11d3a0bf4211807915f600fc32685b304f90bf671b83e700560bf42d9ce3707ce00ac6cc8f211d4912563198c2c81bb056c11b80170c8e037402386330bb22b0206ec64702b608dc2b6841f085a184400b85250a7618e414483d301ba194461b82eb0562199c24a42eb841a082c2d98ad481bb0bac16d80dd1d1e0834105805b034216ce00081268adb12dc33642fd85fa15cc58a89491e0e11c41a8c8510b661ff217ec3e70056244c32242df87ce00ac01f807105fa0a646ba827d8c8a34047844223949e00820adc0170a721e8c1f3815b04460f9c01582a3002e149428381d10c1e38dc4a0425d8c1e2232111c61300560a8c00b85250a76074442188931e3a0974111842d0846222436d887284470744309882f0c2221fc00b853b0a72149428382230426400438a860f119a397a12ec893105e206453c81cb0d92183c152422387fe1f9c3e5822904621aac389415b87ce00ac15180170a72149429d81d105be108c1a888010fce210c3e582230c26056c0e4827d04b90d4616f84230546005c292853b06a213de40187e920ca1f321a8c017054614ec1f3802b097e0d441f787030e36184c4a4435185460f9c16f842312721e6c83286dd0c261ef216fc2a30c22005c292853b03a20b7c198c3e7005621fc43787e311021ff483287c7144210b439b8afb0d4624aa16fc613002e14941f382a30a7214ec28381d1026e11ec198842d1c6a0b7c40188450fd225b4418433185be270212ec1c9044a097216fc92b0e2a199448642a38c220d4424484230d520f8c15180170a7218441a885250a760744323861304650a8e00b85250c220d442f481d10ada14ec2a384890a0e108c27b867b06620a8c11886131a56015420f8dfb01d60624307829905be218441d882710c608a4355cae911a50b7e2f883e311e2220c16f8736866318441a88489084613dc00b81d10ada14ec2a385f50be2141c11386a911e2249419846a986a21e9233dc61106a2191c244842309ee005c29d85470a4a17d42f6823700aa02145fb82a28c9f241c43045e991020f8c43345cf90a20f8c426456d90fe0f8c43245478fc60f8c3ef44f78f860f8c3e344f38026003c233864e810b3a741e4808514a10d4620d8350888f21d4509887686a318443d383e50f510cae41e88130fc221d44148a490d9a23344e2860f207107661fb81d883f3005c29281c703f2180429c853b0a0e0744195860f0c2638dc15286c90e8a10a465c81c701ae0a8410d834d16690cae00b8525038e07e430085390a76141c0e886130c1e38dc152867b0e8a1e344658cb90e860fd44788866854b38dc39942938fba1f8449587e883f307444008ea71032074400b8525112614ec3f38219021e0a4c0fc82a10c2620ba149c1d1002e141c29288930a761f9c36688cd168e183c44a427d8d761c6c128c60f1c6d08ee2798714826f21cc41487fb107a1f8436e8874826721543fb88250fba20e436e88568253219441387df10ce1fe436e883a81371fc43eb88110f764194407409986562052022c09b1765005e0e886470c22184c307860d042a005c20d842508522bec0228685197a291c06c8d6511ca023404c87f1103a205430084c10b21026657d808d11ca036456c8d650f1e1e54365866f03f6405477b878b0982233c2c8408d91ca20a443887c50ff620f44098ac70d5501163088647002e106c2128afb0852109c306860f0c26074404c8231048203640468129107a204c37e86ab008a1e4c39880a682530f9409481330f9104a61f2829307ca2394094880d0f76203c40580cf184e1b6c3c9881b0e62011425141298252208c3de8cfd122a447a094c3e507821e5a046cafb011a21f206cc87314620f9443f40998c22191c00b841b084a2bec214860d0c26074404c8237026e03643f3882f10e620643e5812910fd04de3ea87fd0ff61fc43f987b902530f941e040d98c02191c00b84290c1a026411b8613042a35945cd40998c8e005c2148425084e106c30682150c26074404c825103da026c4008f1d0ef22cac48b409b8c021e6a04cc60f0c26184457d809b01322ecc417409b976620a41f2882a81332ecc4a888290fb220944848b571f1218f42c28136802f191c306860f0c2618440e8802b002e10b4123824d084608ec8128e3509122ecc3f9880b0252208a00bc6470c1a085430786130c22074400b80d9083e02641188a4704820adc7db82b70466026c3dd880d102e113413e409b8056026c411882d089a173a04dc3e31c6e23940158af7039639b4226809a84671bbc015887f10a21f8c3e3882b102a30f444040998c8e036420f80170c1a183c309861103a2026411982a3042a00ac2fa8b9a846700ac10a8233046e3594223832b054a3c9c431886510d2209c23884c11aea2bdc2c2902d02122a52152c32b0056056c15082a51112200444a91130ae641dc6a3870312161bac2a38644854b0a941a887ff0e4e0952152c7eb054a1f921a8ca870df6214a195c87f10a21f8c3fe8a8710c108ce01585e912a207dc195887d10a21f8c3fe87c70b66062a0fbc7f91076218c3ef88270f8608cc0fb8bc28657) (ReplayFast.packedGroup 6 0x417c0204029801a106c29b8423066e0cec47180fd00520cf4507800b0776085411c88dd0bee1b0a020c02b10761fe4413826d065e3d42014c337083614dc19d88e301fa38640038423083e0034084811d023604f433b910d18de014c30886130c6218bc31688e51aca39e43d09115002e0c6449889890daa00442db803d008200a4022807b02921fe2022c04120920f1c14b87c70ffa057c40a40419056209c83b87f2802f1b2437091271e723102006c5b503a2005c283853b0a4a14e430882a3008a0afc0238613001a183c214841b084a38dc57d806d1126215c3f487cd10ea20c4401889b0c02089c0e480df162642c438b86a5064a010409c8135030206ba036c611001a106c2128afb002e184c30781d1008e0a8c29c87a30a4a38dc283808500da01bc4398e5d15c501b60368828810b1fec6cc8ae280df18040e4812e801b00343d24047808e011411b86470c22005c29d81d11d3a037414283c90c72260c2b684f31a0624146da806f01090116023800d0c22005c29d8507008a108c04f86130462106c20f87df1076209c3e188630c9e0a7411480cf082e190204fc613008a003415180170a4a14ec0e8841b0251011630980450f3d01b67528ae2808b027c00682a30c22005c292850703a20114432886110ce12fc42f8c6d1bc1011604f82a30c22005c292853b03a201b4022887f0fc6220441f86dd0ff9011600b8525008a1eba06fc60103921db2022c1d1002e14ec29282a3013e01b409b842519ea1ad43c780451e3a245a036c04708520a8c30880170a4a14ec28381d104621dd4212860f0c162bec71b81090c6e03ac4c1826b00da035c223406d8fd21f34422888b04522a74067806d0dc5035e1948c1b1255027e023800d0546184400b85390a4a14ec28381d110ae2134214813304621dd4212860f0c162bec42c8109142501e623d87e2808f01e4023800d0c22005c29c853b03a2108c2148865109a21843ef881110be12fc1948dad0e961c5c6ee842d10c501e600680170a4a219c2148047808e005c29287ae808f1e74023807901ba005c292860f0c2614e429d8507013e08bc3ee8c1310b1027e02380790c26037447280170a4a07443078e370546184429c853b0a0e027c06b85ef20e60cac569832905721edc80687bc81bb005c29c81d104820a140ec86b081af38dc06e810f1c6e035c11080df065220a41508af681bf38dc6d687450e960a9438b8969155903763f187e10fb20ca423d90a4813f106c03cc613001a0a8c00b853b03a200ac43287df10221f0c4138cf9097e08847938af6808f184c00682a30c22005c29280471006206c433841b051e07e2023cd65008e003415180170a76141c25f807900561f7c3e187f919f2089c4684079808e12fc6b282a30c22005c29c841b00f2203c40a88130fe20ca4300847b146d01e600b85390836011c25f8d65054614ec03c87dd0fc21f543db8329008618044e94079802e14e420d8047097e3594151810f00f2213c3fb87c10086180410c8c1503f901e620d8047097e359403c87b901331d343fd4079802e011c25f8d650546141c3008219021e2342023c00d002e14e4292853b03a220043f388551126219440c87cb08361694439400d8546184400b85390a4a14ec28381d107ce00ac006804700f2184c3078d65054a1d1404f8099083e015471b83e7118a29c4171847b13662d1c04d409f885a01e602380170a4a00341f3802b0546184429c853b0a0e074432386130c1e359471b87330e8a01e4211823300aa095418a4079802e14ec00686130a0e183c29281d11c6e0f9c01582a3008e3594399874519721e3438886110a722bec7e281f90e860fd44014047802e1494006815b07ce00ac15186110a7214ec28381d10c8e184c120860f050a0f2471b863903ca112c0f1856d07da13cc381810311ea1c6c0008cb91bfe072c211868e801b056c1f38611002e14ec0e8823701ba13cc0068047050a3a740f18f8f00e63c5c01d404781ba183c30982a30c22005c29c85250a76074403c82df008d01e600680dd002e14940e8860f1c6e184c0ad8647046e0f9c01582a30c2214e429d850707fe108c03c810904162f4414c82db013e0bf431c911304fa155c5c04047801a037400b852503a2183c71b861302b6191c11b83e700560a8c30885390a76141c57d843101be01c4023820d041e0a6416d81090c8a18e41c3878f08962824198400d81ba005c29281d10c1e38dc309815b0c8e08dc1f3802b0546184429c853b0a0e194424a800d05120a1431a818b0846088c57d83cf05b204240938005063a0e541b582df06860d441c3c857104a1fdc27690270e890d461f3802b066211345218afd087d0d0e429887d1e0e222c535887085bf2bec71b83e7161a366475285b30662409c2268711213d0b66105820f05b227d416f418b8c220f9c0ad80dd002e14ec0e8800d050a184c30782370a4a38dc01582a30a72141c21883ff00f20424105829905fa444c13e812f8e361cdc097407980aa0f9c71b802b00f2444c13e87330e8a13b44bb8b0d1b3223e43f5818b111909f61f389491e0e11341a840799c6e0f9c01585b309da30fc3a24055912613dc42b400d8c8e005c0ad8237092a194406e83e70c2214e4292853b0c720be417f82b10bba174c010800d0146119c1c380790862)))) (q (q (ReplayFast.packedGroup 6 0x108420f8e0b00b101060d980410cae0bcc17380290046024429686190c22441c04f842121c201647338021082a023c06440598c220a5c5ec8e9701221864015833d076213f402c85850892112c48d89e321a21e041508a25217620d204fc02b03ce027c7dc88370fa60a54410409f813e3aea020c6a1012100a630c809102c605cc6d2810900463594308802911461f4c45288211e4620242c48ed88053186402080910052052c0b1852d0c223a5c01180a1028200ee01588e516d200ea050c0230c223a5c2bd80910a5a01040508029029600140b181731b4a186427e8333023635b40b380e9001600ac5c680f302a6069c0a088e516ea22c45df8c6318a1050632b868481e72e346b2852d1bb605045ba865701e505064588273177e277a074c61900561844125813d02820a44472817d090a112403d80e920aa2da46cb8b8c82e7024402080290296058c30c80231aca184474b852d005616140b98e2b02363f2c199800b02a2085412588e512ca1e3c3c686bf0d960cb480e8f011d3222c486b4173812214b405086191ada16c400e88af0856276c3bf844882c70244296905712f6007400d85b0805300142968e0d042238ac280811d0051052e30880410122008c296861902960ccc218409f9aca027c0f3414b9d2e00ac28084fd023a16146b281e71dd2027c08bcfb910da20dc4558808813f3a5c0158a9f09823d4c04f82710ffe35843fd409f80561fcc7bd8e6f1a8d010604886111d2e008c2968619000e42dc08b88df09fe16c40cb8e610036052c020833700b627f40f3809f0496348204fcd65216a42ac0988ee71899010630880910a5a42dc08b84ff0b62065c2c280230c32002c5ec815120da08541258d650082027c6c68e8105b63f020a5c41f012214b400390b70856311201dd0551051008e048852d0b160914011817300760edc8708e6708620d741998d7b000d00ee011803b0c2202442c5852d134605cc32d82450c32058c2248dff0446001487781e51dc209ac1c7814b03cd00ee048858b0a5a07e405080110076088a0b1c023004a058c111c223000d058e012802302e6024429682450b161864308800521de07940b1826b003a079c7068e6682e70914048852d1346162c30c8611095610ac25a8657001635ec00380a10e7e1122050c37503f1008e12280910a5a268c2c586190c22000c01184ab085612d432b841f0e7e11241d8833f1ccd008e048817300020284643802312c2162c30c861105fa0b7c419882d106a20bc41b8f7b098216246b98a2b08e62094210882885fb02442c586111042116440f881d102e206414b85890842204c2398d7285bf02440b980010142321c01189610c22162c74b861900560b7c21082ef144a1c1c35a8b1d05fa0c547dc87d3052b395414a43158f1a0cb474b802b153e188c7a68fc085fb0a8401588b5189e36bc801895710ed0bbe3c0878f1e5e22d472a8daf1a1a127a16fc6111d2e00ac5ec82df0f021e3c31188b51f4616247e042df8c222f6474b802b144a412c16f878d065a188c68682a51f450b7e512904b0e0e22d43568dae81431844048858b0a5a268c32d80a11d2e091430c802b04d6078417682dd1c0a079c210800b17b2054431281090f021dec51286cb12460a5c16f8833104e385441a42df94ce362c03d89e883cf3a5c16f81e71c9d0b7e0158f2f0f1e1e3435a832d20663a647dc87d310420a5616b877710f5079e0158e550c4a1dec48581e708e6127c604882c83cf00ac409887710523e942c4890e814305cc048852d134618442c5857b1d2e091430c802b1cb233840f3826b12c200940508295002a195c5858f2505ba0bbc005835d06ce10841b282df08d63954064862500421e041b98707072a0ef42258585213a278c2398813054220a216fce970c5615ec01582df1e5e0dac3c7878d072a0cb42258e9910da2eec43d42df9e5e1e3419687511d32423c2c488a282e70914048852d1346162c308801301f63964476817314f6196a16dc58920922dac65089250b6d0b16427887310e20b1443b42d9878e07fa162cfe710f10a5e14b881c854b21343a988650a2a08ca151d0c3052e072c413882d106a20bc7f38824852f2064408881f102e3f9c407427d989e3ca212ac5d1104508ce43590a1102236bc5304223848a229a0fcc1f9211a43fa108c33b09f907e61da85b12036006c83041d997c60b120e8c24f221906be25289e70e1d062e01584971766252c412830f105506062c68d8e81eb14dc07a415f85422ee20adc211109504e67ce889e826f04dc3df90890f7104de09b8227044a1f6a09bc7f504521f52099c7b91b9a1ef2097c02b1e09011e023888c825320ec3fa8bdd107d037640b87e5111a163c447409f80560104576809f114a228c8608890813f337c7cb4047808e21a2029c5651099005e210841b0f4a106c00b809100a60f8c3d4405380a6106c037c02b07dd014e20f87ab0836005c04887a912621cac211800d089a014c3e885270f81014e372800d0846302c498872b083e1134029891880db3ce482887f480a700341f1844d08e2354c57c8848808f220c83b8804808b22044458e0f1005005e309801680533fd42d8801d1431005e37285370846107c20d800d0052140445481090842002c06987a11aca184447280171cf224c44c485b7008a) (q (ReplayFast.packedGroup 6 0xf4308800f15ba09ac74b80290836181c02988971126076c5bc40538bf2189477a877a807b184400780290836229444c889f0a12228c56e8e970c0e33c4698400f8052184429684290836109c212800b001e162c4d182451af63a5c2bd865b21ee00ec01e815300a609ac13b805911462264452889110ba208441b8589078e1454530405980b201842fc86250ef6242c77c8f2f0a2a393a030c88910e638cc40c882f16760a842d640598102016444b888916ee01ea02cc3970bf22eb2029ca1d01f6001c0f2845d006e0fe400a88af07ba121a01ec2ed0d2e0af201dc43b05ce3812007c0290852109c005841b0a5a003c125803b023a14b4014841b084e10a4005800f049600ec0848f830836184474b8ebf084a109c029803d00c2023c04f85150f82213c4078ef90436016204fc7cb16ee21cc7198819043618f402cc04300b1023e45087d1112e393c43c881f043613045538403131a133a030c425084e106c040806111421f4444b8e4f10f2207c10d8d07154e2634201408190aa216408a8ef880c3106c21287b10b120184444807b93ba21ca030c5891a0e1cdc465898d12161e0c3ae89a90c46171424c87aa80a73a5c45188991f72229472a885d0a2a0b1a01ec807171a20043fb87fb01021ffa01dc47521f9003e0148429084e002c212841b0a5a18440298475007a0184304800f00f6003c005814d0376117407b8ebf013e155c047850d08ba01b400a84ff164214042c2868d060a18fc47f878f0f1a1864235868b065a00ec83f8ff70c4225ca04fc00b029a069c75f84ff0b0a1864472806d14762da477b87f3143e208a047c4ff1642175c186848680f7051401cc361020a004c545400f88ea002c03d814d020a003c01c40818a2a277201cc0f71d7e13fc59085010b0a000c180803907fa112c74b86230ef6242c3c08a2513c63be431e8dd31f9a38cc28a8d0680f701ec7e581c480f706c415e40618a5a4434030865a807b14b411c803c80a700a4214811d084a106c3ce807b00a61fd203dc61100da1e7475f8a8280db01b43dd87f1044a2032030c151029e11d40dd810480b326f468a40538f721fec2e187fe8083205c2398812807723940e78f9a8053008c21780910a5a00ec020897b0051010608d8da4805301ec048852d00420edc048852d0046010430c807b004210b4014858b0c22239401d802b0cba0ee427e83b100a60424191806080a7239401590b300a61e3402c891680f7008c21680910046108c01d80410a5a186401586110052162c03d846b15b21e341968ff908b63ee441b82d7088501ee00e88e5005613fc27e810906460cfc182808f00c301ec224844b095e02043c7878d0d960cb47c580611fe102066b288e500563ca448b8ad9098239547fc90870aba1e043598081216a1b2c64c8478811f239401590b300a61c443c68c4900b32b640c2838b1ca9014e01582488077010401180910c3218442c28053085a162c01d8423005625943c6832d1ff2045a029c0410046093c0488611221a10b432d40298c32184421180288083008c2118023085e008c7c1842d0122184430c8029004600ee127803a80532f640158a9f1d2e00a426088a1200621a48348ee8807714b4877402980560a8c14b802910d60a944134029858a35841f0849f105a223c446825b1169008e0148f830076108430c8091004600ec88388e51aca00ac308800b00a6069c0208215083e04c47fc87810f0e1c1c35f866f0b6e3c4462886ad1075014e00580530c32008c048803b220e3594296802b0c22054410a841f02623fe43c08cdf0d7e4072029c6190122008c01d910711ca3594015861100a5010630c8091004600ec88388e51aca14b401586110082053c029c109083e04c47fc87810f0e1b2c337912721ba3c42020c029012204ec6d285d50dfd00f66028041087500ee01180910a5a1864308803b001600f411c811d180a10ec23a804182e2041201ec7a5005600f43fa87f30f721c9c3fd899d0fe100f6472802b007a1e946b28041177e1e5c0298aef1511014e13984b119de2a2435f88770a8a20a2020c80d20a2095201dc61100461864215803a807b01643e9403b80563a040988ff90f021dec4858f290982157401d803d20ba209a01ec03d10e220f450687fa807b242c38383e10ece42b47838b8508e63b1201dc7c30f7a1f243dc87c503923582014c023012218643088029007a0104297802b1d2e014c01d805980563ee441b82d710f6212c711882080773594015805900762dd41128a8880a71f4404787d2808300f401486111d2e008c04886190056010402c809f0142014c04787d080a7014c424909910690286015883b104e36bc14e8b68813f210c5bb8d7d105d023e0bc87bd1afa1efa029c08f0a2a014a047c839044a44aa02cc7f5171a35f43f9405380a620f484c882880a70f844ad893b0e06130445c9107108e0a6c7e940419d2e22647dc886d114a0b5c42e8515127500f60148023083e184474b861900563634740813108423fe43c08783144a282c8258053078e14542e28daf171a05e45068b74805300a4048852d0496010404f808f00b200f459f8152807b092c0008023012214b4082800f007a108400590f71af2008204fc6570d41023e1258023012214b430c861121de027a02cc02900460244296848b067a) (ReplayFast.packedGroup 6 0x2d680780b50bfa0b6a05acbb31c7605047c0409d8056159c016809d0c2e3b5a04ec02b0266159c30a802d0ad215842ab80b5100e1ff44018b8f0faa1fe42288d9b13c614443c1877b0532282c48585e70b8e18f43fa81a708e208dc6b8809c816b00ac30a85670ac2155c05a8179031605f46e68885036606a20c5c02b0bd222040d8818a82fb18542b3858d1b9a05f40d9c3e30c2e20aa0d4c451031724a46cd417d884210ac57d911119d218f20bcc02d0c2e04ba05ac02b02661854016856b184a15a42b08557201e02d44358867025e21843ef884d0b1a319453a883b10c608dc32b80e104f22fba05ac561201e00ac09985670c2a155c0bc817d031611446cd87830ef6282c4858f2b1b9a1ecc05a86170fb102d62c681ed18ca171c0d48f2b08fa37344f1863d016a0aaa0c5c42d0f8d05f62ab8615005a15443f182270c2e097a0bcc02b2222188c3c087830e0e282c3b88885110206cc43e40958f821f2404a8b5a826705f421385570ac218540168567026605f40c5842b084205e20bec1330ace185401685610aae05f40c5842503ce06ec2c1888083cf00ac3fe8b8f086a1fe20ddc69f084a18fc3c7878d0d960cb40f3842d17be1ce43ce417d8266159c016856102fa062e404889f10421fbc2a582a482fb15848078133005a05f42f585fd10062e3c3a38e7e82fb159c2b0900f02661854016855702fa062c320878f0f1a1e44365832d141606ec3ff888b102e1f940e388e683772a34442888103672f34428418b8c2a07ca0bed1110376278c3118b8f0f021dec365890b0c8244a40e38219118e448a099c5670c2a00b42b082c702fa04cc30b818a82670b7c163802d0c2a159c2b0841f0c2e3c9c09981b2831700ac8888bb31c76062c41642df858e159c30a802d0ac210b4211911115f6122430b802b1e4e3b5c6748f7082fb10bc30b82c70c2a159c2b08557085610840be41339aca37640998ed50fe6202c41584510ce105f60be81b2858f109c16342d785421e7a163c561084a00b430a85670aae403c16388a5113e221c2a5885d05ae2242163d00f058e0b6e40387fd171e1fdc3ff82d788e226ec4c042c7a01e1ecc2fe87ab05870b0c42b88510b1a03a2161c2c3089e22040ed841b10dd0b0e1e386231b7a1e1431d85aa857b109442042a5838e08641bb42a3891a1fc214dc81b0fd221143b78830852f20fc1f1883a852b224442580cf0fa50a464c089ad1071097e3fe8d231055096e42988510f82203c41c844f0b9109567b58f5b081224ac02187c0849f2b4c3df87db04422032124c82d102e21043e48aaf10e108be429884f0f8220e44f7880e8447211441e87bf0fb6203412f8838840311ec409829f107907e630484bc83cf1fbc3ef8d9b0fc50776015889f103621144338e25051e3602016c617184a00b4876802d0c2a159c2b081dd046223bc212865b0c1907762ab88e5084a196c22f84270852403c0e7841b1d22355c3c787910b1a1b2c5058201045d073e44e883111021fa43e68845111607160d682d283771fa43f287ed0fba266c09cc7e508e21f8a04ac7c908e21f1a016c5670c2a15ac61285690ac2155c605809511de32ac30684d9027223b4339865703ca00b40ee81b3222200ac311877b12161e044dc870702fa3dc4210864f2252403c1f687710be2151c2f488850b1a27120d9c837113e1fbc3e98f231042072c2a584f08273302c04a860d020e196c215813902b3229443d889f110e1b4c42e413998160254306865b0856403c216810709123af4015813903ba32cc016803f03ca09ac31287810d6a05640d98a01052506ce63c887510f230e463c81ad1079056644287e30f8e20ac41f83db10a104e6807802b11ca3d840ac84510366389204ac02b042a090411888e5027205640d8809508a222143f185110365025667c8094836722143f1882b107e163488141b19c4a219a0acc62313c61e043c381590d9619bc6c3858d1062206c68f87e8832f16341474195906e208443d87ef07821f4a0bed11115f612240bc8f7119d23c9a08ac2ff022a0be20bcc02b1d2244441614139913e38844de813882e72ec444241679a3a34343fc41639d821f7a0a6c02b105a1ffc4488f07093634720a5c3b90775051621480908283209441681db105104c675e8c6903c90256413886b1e4e204443381cb0129046e2128090822f00842d4869c822b06546fc40fb88f625fc63a40f386520f942618bdb135503a6227855280ff147c58390970a3e10bc214807f18be2cdc0d240c985060bd2050c0310a7d027e29d824b0caa06fc2138a3d003e2e9a047c5930f610206446889b10b205ec43b407b9d3617e472e4061a10621ea018c00f005200c4283853d0c22109456e80590836181a02cce971c6e3c345a5817b13ba2272018c029084a18440078031048a3afc014841b00b100c63088029001e014c20d80311d7e016621386110c0e2b7474b8f0d1dda2d2c3c78e13007a225c6b3889c807b076c28a889280631844007802900a600f46f480310eaa10a42138058806300f46f486110052014c20d857b001e196c213842900b2260c07d81e515fe11741fc8031000e0dd42438e5b06822b944d28b9680b3002c2bd812b01f611747dd8e6b07fa272c003801506ea121c57283dd0c3239f42244053884a00a201ec029084a))) (q (ReplayFast.packedGroup 6 0x1e7c01180491f4604ec7e0855b0b12059c0fb87e50a36380c420814d003b08dc064801d00ae3aa2064c23701660dc4064891d1f660082064c2370c32007c245833d083233846fc80c9071e0ed422480251ab60a0c4fb40c9846e18642b180c90a3e134c7414167804608cc22987aa8277107c20d847c8093106c20f83a9016601242108423004618644bc4023875218643cf80b3089614b48838f1f0542008c0b38f830c2a003c07a865d16a204ec2c288b50f1e1e5435f866f0586114c862413b8c2a003c5c1852d0cba00847bf8d9d04222b6c7a0813b0892178c2b790fe82cf18741d480230c321e7c05991071e3e0a847d1847d075218643cf861d1f82156c627814d09a2059a23ec6150751008e6058615004508ce1d486190f3e02cc6f8802b0fbe2ecc049886b0a3618547e0855b046507de229841f08360ea405984211be2108c88387df03ee0e1c435851b08fa38c42af86151f823ab43ae8b5888fb114c20d8423083e0ea405991070fbe10846f8838710d6146c850844b0c3a00ac30a851f21c23f042698daf0ab61124537802504d627da0fbc4530fbe1f0c1d486190f3e37c401587f903ee09c411386151f8211f43d990a11b5e146c2ad8a6e88fb2eac41d8bc3176a1b8a0fbc4530fbe1f0c3fc82270c3a444430c80b31c62197c0fb85251fa111d62c48cba822b0a1408a81e288cb1bcc02c446386522bc21fdc0430646331c6c5428b88c60a2c23180ff03d2118c07f8465123e0fec2704469802615dc6a144678c321e7a0e9c1d3101a1f5c40d881d1de633442c341d383a63f2414f8fcd1dba332a0e9cf0d03a6278c3c7855b0d9626e4423889b0fd608741ae445b8abe1eb222cc7e110f206b424944558fb620fc406883d108e0f94777443b8bf2157c67340998fe21fdc3dc80990fa910d625f80df928e037a20ec55b0b0d01be383806e882f11444964415a012203a201c86710d221342878c3487eb2f7c3dc82210fe1047e0d283f5003e006c08f9071215e0c045a943f5967206921e7c805098632521e4d0d306ae0b521ddc55d1c3a24f44fc43b79d7e1e7c5fd879a87632fec3fa43a3935a1e24647439d8f3a10947e884271f06141c292841b1c6e02fc1ce87e50fd21fac3ee83910fc102fe71b88931cba215405f8888873b1ec43ce8fd10a4a106c32a8237085210943488f830a0e08dc1ce87cd111621d472883a31d5a1c443c68641053206244ac82eb024e03ac01f8ac918e6013c44043a38bf208dc4018e3b1a0e089c15687410416198c335439d8bf208dc6e18bb31a0e1e7c39b82ad11ea2dbc10543918b2605ea1c7c2090a090e2e55a8268870f08c4035427584f205b64de84ca81df24c417640bf82f621ca013c65911da0be417b80e1037a0052000c2770cc208ac15689a504160004134819901de05b413a4001804e02fc0004027804e02fc001437784e63172168c23905a1052e08e814b12f50dd625383a30e5d030e118820b120a030c6d0437384620484105890506cf030c02d43658ab630ba1b0c70d00d10d7628888c70be627121a8c8b70f1e1ad44dc840d0596261a1a6c44f08da27b46ee4343892229541754341889a0f8c4898ac48677048402843378a4643ec6764331984a08f2197c3910afd0cae2ad858908e230844c04325897e035a18ec891078e229218cc51f01a2222a042c08510050c560158ee8861b18047eb42fd80561152179c4270a050abe20f82ae85db0f9c87841fb80da07ea0eed00f03b909561ff825485cf11cc69742df898611a216dc4bf08390b1e015909c85873c1c2db42b78bfa2732152c5ff165903d600280f484f3072c1a640358b1600d212fc5ff1485024e2c582b6811317f47e340078112001a001c00301250006000809280b7000402d406f87c20f9c03741dd8fd21f3444e849d108906ee0158867104e291454041b38fba08a44d841a98dae20fa0bec7d10f7e1edc59287bc80cf185461285690ace15842ab802d013a05f40d481b300ce227c443886d10f6152c23d8c8f0f1e1ad47ee842b10b9019e216842b00ce34d432b81bb10d6219c5fe88608377079c2a887fd107e22c4099cf450f01019e244802b0376019c32b87b317320774099883d0b1a1f14409829f04e623a431f41bb90ce266442f406780ce06ec0f3c55110dd06ee14c8489005604cc12580e105f209ac13c86250f021afc35a859904aa0a8423d881480cf05cc0f380670f8a1f043e680fb0f8d019e2a8888110de20544288067038e086c464850f06520efc55286cc836744440158afb0f6a188c3bd890b037606cc3d241bb922221e20d9c7810e0e444401589568353159c0d487b4836302c426341a98ace18540be841f0ac2155c888802b0c461e043c187850e0e282c398842107021dc4442888110fa21442c68cd482fb106c21284270c2a15840be888f10fa222c42986d310e105f62b085670c2a109c0ac8afb005a155c0c5844f02fa1e043bd87850d6a242c39884a1084e00b430a85610aae3a4431e8b8f0bfa06a444e885b19ea21e20d4c5bd0585062e442888110a2076c437417d951a17f40bcc80710061fdc36987fa8283143c5eb4133826611ec5be87fc826738e43c786b504a902d631e8f951d1902762b08567013a00b430a8557084a109c8078617083602d444f88870a963b5c42e839d10f5) (q (ReplayFast.packedGroup 6 0xbdc23880b103062202077c2410c9610bc071c0bb013b0a1408a81e306e2006c6fc40898f66181c57d8f7d01c62792012c04701e20904210802b085e00940488c711572122404482b1031212644ac408995f6181c56e80bd01de1c3a012c42f0842009402380f101121e3c38386b5013a16a409d8615026504ee48e856282671e3c35a8b1d01c74444244878d065a1e3c383802b07da0b1c436886111ae219204ec42101e200ac27e83230c2a122457d9111080e0fb442f4089885e03c4210802b0112161427e832306aa0d6419d861515f6444430b86410f3e311c1508c7b1025022631e861515f50096119804701e20904044842f1286002404e86190f3e04cc2358e5501c61e3445a804106e6158c76481ef123a0b740128905066a078c681838306421122099c2330c7a1e343da80e38ea20cb474b823300562a7c7a5862320063e947d188e11d5a095c56885171da21f7a04ec0471d2e00ac2448afb22220274516830a813b00ac3f78899114a228c28b89a68113024457d802b1d2e31c456e86072222290445288870682227a023c02b0a6a073c044809d085e011c12084211d7a07ac24481330856444457d8fcf0f1e1e3435a832d01c60e6c0008cb31b4200fc7638409027621ea071cafb22221224071802b1f9e1e3c3c686b5065a2c744f88f691039038e3f788a510da228c3e9888710f6227c410847b01c6285483d41338112011c120842103d6122429a8ebd039e0274119802b085604cc8888afb068e18f419183550f1e1e3480f86b5065a101c311887a83d714d4023808904823af421081cf013a10bc11980910c3210ac3cf8133068e0c8c1aa901f062a0a3441088a510da1f4c43d8891008607aa146c28d059a342c3ef87c31e4e2d3440842cd902e1f943e481cb05420bbc1109020851b00ac4098f550542278a099c535048232b407f82cd0a420cec1c6857e808f00ac14681cf013a1084099842b2222011a185c02b10d62a84434404784662bec023863c85ef2214238888e808f00ac3c7878d0e0e0cb402389f10f650a3630c8368813b0224146853504823af417b809d09ba136c07f8313061623b4249801485ef14d41208ebd05ee0d1c1998355092a148217bc535048232b407f8fd5059a148419d8359212616a42df42cd8a6a090475e8313061623b400a8c6913ed0a36015828d09390226210842f059a04dc0e7802b076208cc17b86190266022440387f90ff61ff46cf880518fa0b862688d9a8267221c452887b114631f43c7870708ad022601583f1011221ac44282e11091022604481a9107e20ec42389af073231f2044c273011221a4430855b07d231f2044c13304e6022462e888287e31224015885f107a21bc13983f118b90bde119879f1dae0bdc3d943b18c2a0b340e7802b0c2e1e7c76b83b1025e3b545fd87fd08a211ec45643f18f021c1c7a2859707e10fa6015878f0f1a0cb4312886d1e8a21ea166c42f039e14d40158411049e126c11983e90c3210843cf88e514ca1e3c3c687950d960cb433782010f420b348358820859b09bc55982cd035a1faa100c7d11092207c0bf887880bf080402f41739ba605ca1f4c49b039e10bc29a8411085608cc01591110b0210842448afb1fc21e3c3c687070d6a0cb41f48b1d13e2223224dc535039e1044217842b0842185424d849d8c2e1e7a24dc0f7177a444457d848919d2298a208cbcf0ea90bde1d88ee705ed073e30981ce87d300ac31e87930e62128c1f4841088ab1fb43e8881f078221e20e7c02b039e0da63cf828d88562eca13ec619206d073e30885350c26183c3cf842f005615e433a828d039e260c0f1824111ca10ac210848902e609f43c787070d960fbc7df41cf8a6a15e433a801109360c2c26d85570a6a184c30782330f3e10bc004802b0c5a03c4215875506d2093c4728421039e300c0b9848915f6115485385112205126e30985350af2183c07c8675051a10bc6348f0b03ca27dc10a842b11ca10840b98d8304f903be07787108933345c0f742b184820ac424d8da10931126e120820f1966109c68b449980b6419a246c48d0f3d12562b48c2511da124e6348f0a891b09c44f0448b8cae2eca17bc29d140e2fec3ca87d50cde2d3a170c27308a2039623d89d881bb037444540bb8c96090414282f705fe02ec17080e4890f08a43b2448584521b9a23ec01f1d650cee11b8dc11e8e0ccc48e8fb30416083419d802088db21ec42f8a2f10e5106643986010ff508a611480cf1a350fae26f80eb16a50ed64238859111a129c3e743a988da27221c7ce4711a50cf64ae85b91ec90c36442858911050b4642d885110b2215442788c3101e1fdc157c3e5055d0b0e43e888d1112205c3ff83e50ab20abe260830c82d705ac08a82b106e108ce11987b08507113c3118471154508ce2c487b284230f9438741f7944a153a0b3c54b113d04ee3cf86271f2e09ac7858efe803b0124048842105a2240400e87810e0e1bd409d414d8a3e136a09dc7b30f461a6c1f587de803b106c30c879f083e187401584230842189c311826b0aae18547cb8eff1d2e00744fb82af191a136a02bc0570f5103262ad8b5880af2404024841b083e10843d1802b00ae428443587df0702146c5f5405787c60fa4498872b08e22d52024c61d083600ac20f84230842112c6f883a90c32) (ReplayFast.packedGroup 6 0x3afc015841b084e018401d86ef070e1bca01dc5f90056141c21388550852002c3e584250eaa08c41a688970a1e224c01d814a869b17e444485ed0b163e0c4498843019e1b6c1a68f1d0c3221fa28bc3290571005600a8c0b0cfe1ed2286c58521790ea601584290f72033c2f687fb08f20ea425187f10e5a109c35a87f71bba101c62b880289b71ffc3fd880708f20f1c38786b50e5a1e3c69b898f02661ff226cc429084e002c56684b917f2416200ac7b50bfa141c1b5802b084e109420d8429002a0fd4288900f0a0a0cc423e845d0fc111f61208ebd128600ac2f68473131e1e3c35a840708120c8c01f8683068e3ae44a782dd19810cc6015824104662bcc198445d909e146c43c43f58bde17b42f588fb1fa21f543ff87fb0f721fc41fa809908f2010c38788030e3206943688a8484b708bc28d825b109d08be3e88879110a08bc40f427f8f9a220440d822f889e0ea207cc8390fea09fc3ed4015805610a420d8425084e1ed42fe801501f208bc41c87f504ff144c0268844845f00ac2fe8427084a106c21480f90f36141c2f6804d03be081423981b504aa1ad43c78ad90c2e334a0dac04d005608c475e839b1966368475c81b503c90816286885283bf213c2898874836b08c40268cb3007e00ac2f6847308121ad43c78bc70f3e067e13f849281f31f6c3f287d50fba1edc3f0804d019e11cc2e187e90fae0ca41a682310fc60d4430a8aa8802b00ac214841b084a109c2fe85070a22141432d8755002a1f6c3db87d70b861f8200ac5070056109c20d900f0bfa1414212865b0eaa03e400a815d9072146c42440f98056136c26e831101f22c8416a847d15250056283802b084a196c30685fd084e14143aa900f0a22106c2f68557002a137c0ae80f903be08cc16a83fd0c2e1854191844b0f3e239457d826f033d005601584290a0e17f42138505084a196c3aa824f08360c5c18883f909b2081400a851b1aad057601584250cb618343aa84290836109c2f684df036a077c1fe844b1bae117430b8afb0f3e355c0e1822e802b00ac2f787c10fba216c4078839035a0a7c28b8205006e3ae41988015046626fc0ae4517907200ac3cf8af50dc6106c365817f109d144642987e50a36223a286c513111514163ea87f70a36201a281cf8310f622442f682391caa1b6c78d861706a2228a280c3dd20b1081e1038ee489ef1bdc511863c897303f41228933126d0f762998fb08757447473940ff81fe0666015828b03310d6e015828b06b50c362198471061a18f21cac65d0d1a35dc010435b8c72066648f802b006e066207fc02b05160ff401b823d09c203fc07c81e1002a3ae431c83950d06176c1ad84b907560f720ccc19909b20ff20ccc0370331023e04787ae89e7010c420829f11a913c642185c31111134603286d8899f2bac43a44cd837e213a263c7fb07ca1ff225eca9910cd0b1e163887489571fec3fb835d0f7104b6096900f1896163424d435d8a2612aa10ec897001a22620c0c29f008633bc46a87fc81f7163407d87e1021e08740c086df0c7d03ee07d858d021e087452e8de31b661e3c36589b906b903ee3f187dd01f61f7a03cc7e100f21f543db87dd0b5e26dc23144af8ff61ff467a87f689570ca40878043044225a460e87190be6301a253c87b10ba1f4c2d28808893f1f843f187e90fda1b4c3ee41f783ee1e3a0bac875110205d43e6438d871a3a7a24dc10f0c7a1e3c35a89b909da17c412a87a68613227c43d885d1d36228c3e98043061112662e187b8892b395c42041bf9072170c3e0409f8caa027c12581bf0b46109c51e416f8b0a05ba249c5310afa08f21b3cd0706cd115e1a5862286cf22647dc84cc841f083c1b3820a882324140c4842d06cd0c36797847106190fc66278e4f0c810fa63b4855481db108c118841b1a55019e329806714e62c6430b80ec84b3110412c864087ab217c2268870845b0474702822d1aa10f4623c87fe87630a7c7f28d8910850e660eb878c872f1c1c176438d936a21ea020c8b5008218f201cc8bd00710e162af8282859b0e1441041a99d4206a445982cc80bf017c30c89648603137c18088e2870b28bc40c438390823e0c44741e98ab224ea0ccc28b07fa0c5c60b81e8812f0a147384003930627dc0c4895901d6049c1cd8ec7033209a430c809700050da61188cac86b3195437f4355850a268219dc561178a167c30a8555070a369c35b4335910a2adc43c43218c92183218ac3ef0e12232c1cb430b8a6e375217bc09305df196c8694039849619540df853b0b82291c0a980eb00710b36432845110fd0b1e25f88728563177c2f084ff09fa0f441ea8fcb1a260492146c44f0f55095e0e683f50fae086c3db41eb84362aac56b416382c61f0a0ebc1c9131209c42fe81d6830718e46518037123d04ee7d98d4b041903be503896319d5022634985fd1c89021e210842b01de00940238087082214ac044408781de10ac57d9111004a011c015842f0b02021c30b82331d2e2a7c6b98314810f021c6ae40ef804a10ac02380910c3214ac21784210822355c07781338c2a08ca02fc63d00be18fa077c0ef049e18643cf88e512ca1e343ca832d0cde1e8421d826f202103be42587d31fca208443d863f00861e3c36c86cb110e05fc23340258856011c012852b01de3cea058cadd0ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc07386130f3e0a84006860f04661844015809f084a1ffc57d8eca813f0034015809f084a192c05d824106aa03c40a3809c81cf17bc63b89bd140d027e15e802a810b1e7404f8473092e159400a85ed01ce021404487d301ee1c3c12086b50f1e132c31e879f0c2e0c24035823281cf11cc2f6800d0c1e184c119879f054219143c786b50e1e1e5a04fc5650f4d02262b28089010a17e404f84cd0bde17b42f584730266302c073824f009a0954839854b073e15b438c413389e213aa073cc0b049e039c3db87bf0f660d9435e87cf0f1e185c36581990f3d039e23985ed0b861c3c42487db0d6a0d943c780e6813f17bc2f688890f92214c43884f31082302c021887d15a60a7c6e789ff0c2a145c3658e51111a1e3c02683f0811317e42b280850bda0904044809f181604cc3e4885310e21f94021822106ba222c28f8ebd06620b5436c832310fa0ae430c82d682671594099884f10f20f1c18d872d0f1e34dc43786150c3208cc45a879e863700545d7413398160dac2f6847302661e3c35a82550a3e0cc423e4133931e132c24e8232813f17e41ec80610b2e38cc42a83c706361ad4396878f1a6e263c099887e811309040e68f831a4a01ac2bb8578810b1ed40a5858f1d7e021428f85870aca17b42fe85690a8a136c1538f8307e902160158089085200ac75f84250a8a159400a84a7010a148430a809f0a660ea407b40898b0e1594015856f0852163c044879f05423bc42fe821b113e145c43d408980563afc21486190c2e0e3404485fd19260a8c778456f8aca00ac2908429094f15bc2fe84a7113d08fe150823e8b4721742fc885489d713ac3e945978b2e22422ccc3d9063a0f1c2cbc5f9111108a61ec82290f6906c61a986f10cca242c3978d370361163e3e985fd0f71161e42e85fd0fed0b4e45185fd100906b63d081ad0f2e1eac16987a88b0700343d945818bda17ac23986db125e035a042c5450bda17ac04285fd113e217443d8e9b1caa2b8a042c5ed0bd60212281c02b084a227c42e8d630a050ea62fe844f07521fd22bfc02b109e2c3436c8a3888f3266c3d940858fee11e4042457b9d720e6c6d042a78bfa0a9c3fa454b8af600ac212854b001614043db87db0fc2170c3f2457b83da00ac030842501ee17e424a45798fde17e43f34577805617b421385650ade34941b687cb00c20d7442a456f8bda12ac40141f18ab626b43ad890b03e115b63688c4089d717e43e5439f83da043c6e887cd0b8621d21b6c8930bf2227a132c7f507461fea0c3c00d0f261cc420d84271ca2265203ec0150bde17ac3c7878d13721b5427684eb04c609941cf818700fa0db211fc23f20f515ae3b089808aa7224c4398b170aa621522b4c425005507de00a8afb03ee3f3a2b3c5eb1eda21c22b2c41b005515762c683a28aa717b42f58ae28a9f20143008894832b01842f6879f0a9e17e472a81948a9f1f2c3f388191c660f02114c5f910aa210c3f387cb083e222411483c70eca1b9c2e6861f0ed5152e213802a8a8b22442fe87fe8a67221c2fe87fc8a5f007c00d90708a4f00ac21384970bda17f422785270fea11e43fd8407064616fc2c2863d0f261cc425180cf08521ee2293c02b0852106c1fa45218fde17f43ea44df914a17f440344998fce18043ea449589e21f2a230c7fd0c0221fa22ac873144e20f2200c1ad0c050dbe3d9835f878e265c4c0435b8f1e1e443658a0b13020802124c06511a907ee3e2883d0802213a0d7c8890c021ffa0ccc2790f2d046643f8119103104c63ff804186be1fd201dc02b11da0c5c26f81e107f9005601d80150a0e0dac0158041033203fc18b8311182e08f41ad860902610106015842706de1e7c124802b002a141c212803b00821b940d78429083600342f6860f0c2208cc57d863d0f1e1e343c987950d961ad436a87310cde420430481fb08aa43bc4ca44558a1e24ac43c436f8c2600521afc7f1054f12643fd424980560054212803b00821b940d7842908360034308860f1a6a2bec7f0878f0f1a1e4c3ca86cb0daa1cc4337861303f72bec2f6879f11ca02341af824903f61ecc840814908c210e462141af8dca00ac20d8507084a0034424883d092a20e428788450fea00ac21487bf0bda2a3c036880d00861c3c38c86b50da21e3c68a863d02122f22020c02b002a141c212800d007617b40d782bf0c220f34214860f18de109c20d8233042a403c0d281090c261e7c57d845500821e3c3658d3f1682146c3eb41af80560054212800d0296109c28885050c1e08cc308815d08362bec31e87950cde184c0bec79f053a2f0c0be415d82ba1f6a0a5c429005500ee00a803b0f5a00ac0068601100e145421387f680770054015841b0a0e03c40158425001a00ec21384291aaa1bcc0058245019a06bc28a888f109221e444e85c30296207a0d7c8531072213c42b85c30296203a066c7c10a2a1eca01dc8730a0e03c4421802b084a222430e821d0c261e7c213842910aa1f2c1e380cf08e61d8c5e3401580561ed42fc8015007620642908427083610a442a842500c21f2c0668f8309e103362fc88890bda225c1e3847308fe1c3c0d786b5019a1cb43c78d371a620a9c5c5836e8a47109c37945219d7e148401d82478bf2091c3e58241103200ac21284f1083621ca290c02b084e1bbc03586f28077) (q (ReplayFast.packedGroup 6 0x1f3c3e880cd0392281206fc7a30c221ea41f1802b098a183c32481770d4238dc06f879a82ef18443d4800d0c1e10b420f84c50de60f8c73b879b039241943f585590e4905c63aa83c8829f18640828087076d041630a802881ef08e41ff820f01ee053c082890503120a641d7416d85920f2a06ac67901a9056630b861902b105ae0b68b2682cf0dec70083de82b31ea411986d882a71cb439486b512162adc0e08c8e82a32eac19b8127884e011a075c0eb024d052e5668bb2828f01ac02682470105050e30e82a70a89050600a854882671eac095c4730f4d040614889810fb903fe4298b23111503de0a7817102a103d6118805d084a10b469540a58caa269401283b6806b090421086550c9614dc07e842300162fe40a983c3037224dc6068035065d01d607a80fd01a6002c03a8242811714c4213804d16ca1da4052861b0116106c063408b809a2d943b4810102ee05c404582b50715022e298808b072a296a069c0fd0a6e09140a781530326034c64589830255035e4dc86b50281031e88b84dc814b147419d40a19ca60c5c57f40898442231a008c02b00220c5c23484e707f902161108279137a2d82040c32905bd00560158427002901f629883f48077156c1af4021901e1f044278853173e20e200ac56506d600ac0428089046201f488380150a3e10a41b987731d72030c27c8476802b021403e910701120e1c1188565005610a43aa8373084a020432d8af300420b74106803f18fe005413d823d194a00ea00ac01506d600ac2f683f707f23ae401d80c7060e01842d1832308121664334402186e6441c1c3823106d600ac7858e7107f23ae418380c30672048c754891d004237e405c82f4810302140448755005610942b2807d08520dcc1c3823106d617b4307861101e218c41198afb03ca18f41fc8eb90f1e1e4c18386b50e620c8c19a840703f621c203ec085011208c42b2801506d600ac2f6807d08521d542128081001a183c308861301e218c457d879f1f2a0794721878f0f260fe44dc873101fe397c584855903ed0206042808900fa1d540158425085208c42b2801501423af40408c0b073632cc32d8da11d8e2bcc1d581e5047a0e4c01d4081810a0224118807d002a1594015842501423af4214836b1fa20f742498011006e32cc0f28caf007e31fc052879f018e0344040884f10a606d441c40d1913e222c3e687e9190a2112063c46b08922bea040c02b084a10a404087c510e220f443d8c850fc102062f685eb01021022050c5ed0bd6028203ec0850112159400a85ed0bd603dc2b4807d0a620286030859706da11cc2d1892b01031ad406b878f0212330c0c4407d8ad203dc04280890462159400a802b0bda17ac03e84290c2a1864027823301423914040846b0922111431e8c0b02860bac1fe878f0f22031c52a891d1372282c72183b30ace156c75c898100b622ec42b407d8ad203dc04480850aca0054099807d1602062c068885b0b1a215a068c1b106320f1c2c0887880fb15942b480f700560054099842902b22bec31e878f0f2626e439885670316113c03e887501a2257203ec78d065a1e3c4dc86b5010a02241188565002a17b42f584ed0212062448280c3041e0a6401f8ec7081e27dc13582670c521e7c2ad807c826717ac030859707b20db45a5858d02f503de0158425005610a42b2861115f6184c3cf800d0c1e08cc0428089002a00ac2f685eb013e3e543c787930d6a26e439885671d0e1ecc0c384ed0212241401f857f125607ea04fc00d0462025c32580bb028e05aa044c0850aca00540a58089001a183c30886130466027c07b856915f61a4c0b38133109e21644288857046e284c16586d882cf03dc04f8089001a183c11986130c22052c0428565002a17b42f58afb0d26180409985531c86059c4388ae31115059e3258237001a183c1198015005618f41e387910f26282c39889810b9612942ab81a701960bfc1448287062e230427080eb041d04ce300879f04663e543c78795137219bc2b38e871cbe14dc0be40f7813e0224309879f001a183c1198611029602142b28015005610941e68afb0d263e543c787930f2a26e4398866f0ace3a1c84087b313862f0c5af84390f8d027e0429107010a022430886130ad21e7c0a5809f0f6e12643ea87e50fc6147c1c783cd0fb5027e04280890c1e184430985690f3e00340a58565013e147c1e681ad0b05027e119841909a21182044c14b010a159400a802b0bda161c75f808901ee16142df8323026617f43fd834f0de21a8c2038473013d04ce00a802b0bda21ec1a786f10d4604cc20340f79d7e147c83685210b1e005401580f71012109472a816717560c74493863c82cf0a5427b40f79d7e147c83685210b1e00542fe87fb0ad215144c7878f0f2a1bd435a866f06a60f1c26f8bab0a4e1fd42998bd508cd022604485870aca005401585ed0bd603dc43d889f15c604ce2128e5481ef02242c38565002a00ac2f585fd0ff6200c0bd809f884a1512044c0850aca0dac04f85fd1b3218540448532813f161475f81671d36158458c850307d102262c28ebf005617f45c78d99084a158458c8bab0aaa15141d48768810b052c2b287a7010a15943ce809f0056109404440e780861b2c35a8c7718f220fa044c79d010a0224448409f8f2e184c3cf800d0c1e) (ReplayFast.packedGroup 6 0x18742fd804b0cb62c1c2188047029e1ecc75083970f01012e0c3861d07ce00740c582370416048409181130096011c0a780a50f5200fc0388051066613f42c286d910f2079c2af887280e31a7408b858506961b640f3404b830e0f9c3d5801d006a114c099818b046e082c09085fb08622ecc3cf8235027639040388339009605bc27e418b8c3a08e408e910d0cb6240c296811d0772247201ac187006a062c296822c831700743d5861d08a617ec0c5878f0f1a1c1c196862307da0bb430a8ed2831700741f3861d010e00d40c3823102661eac2fd84310c8218f414c8585046625640c4813b0242185472087a9091e0dec19c83bd077e11bc69b4035830e007409987ab0c3a0f9c2298035010e06b40c587b2835b0f9c04881330c3a0bf43c7418b9d2218f414c858d12b2215c43a803f1466270a01ac18704620c2c00e87ab08a617ec30e860717a61eac30e8607030e114c2fd8e910532256401f84ef171100760c387ab0c3a0f9c229818b003a02443d48471035a108401a8b4b08f21bb201acd35006a01d20d6c09100ad00760c39107035a015c0c383e70842441c3d584530c2a08cc00e86f306961ecc1af87a2835b061c1f387ab08a617ec23887a90c2a00745ca845683171eac22985fb035a06c43c087850e0e1cc4210827d031506c60d687ab08a6015c2fd86190c2a246a0d6c1870f560f9c210910701221ea423881ad10ae216c3fb858d0cfa41da0d6c7ab07ce02443d4847107c6114c3d989c30e5a1c1c4cd80448333266c449418b8f521ecc238907714f9061e1f387ab030e1ea430c879f0122114c2fd818b01262ecc7c190e71f363e6409987810f0e108c35f866f00da41f46ac418b8f56061c3d48615046618643cf8b9317c9061e0c3878f0e0e062a0c3c7ab030e11c41f184530bf61c0c38386eb0f02188c3138193887e18f412c85430f3e185c3d8418b8f56061e22983e30d3105ee2fd81778f1e1c1c5a241698466275c22b41558c2e115a0a4d0f30f1d04fe2ab855081f717ec58840ef8c2e0eda073c6170695037e0328c7281ab098449b831311d902a632a8b6c812f1f1442787e10a361002040c7b508560204490809701aa10943cf829d0c92125c01580a90fee183c30888590f52173c06f88570986316c3c684150eaa1c1428384d511a9037e324860f0c22173c3d488590f3e0a74216849721a61f7456188550a3e107c3aa870508f62362054c79b0f3e0a742168649001a183c11986110f5202a4118841f01be117c69e8cf3196600fc46a80db01de1f8206fc6490c1e184420f84890eaa0034119802b053a281c3c78b3d10ca21a442f8ac3027e1f7a054c6490c1e18443d4800d046600ac3cf82bf085a037c3068507083e122402f878f144a1b2c35a8fbf0292072c3b380fb0152039c5b940fb8f3e0a7415f845f19e603ec2674149902623cc23d8cf31eb5037e3ce82150c1e0034119879f116a1e3c3658065130902a63e787c319421f2a04bc92101021ed4215800d012e1ecc308879f04da072414e82bf085a192424b800d084a00ac06f8489021a183c1908233042a281c5af8bfb0f1e1e343ca8d350d7e1b2c36a866f1f7e12c413182cf0f821f3c3e2815508fe02a2086c53717f5037e015879f002e2fea04bc08112421ed421580d5084a1e7c13681c9039a0a7415f842d0c92125c01580df0f96215443286c5044a1aec4c4890b1172248c370814917961f9c04b87a90236441c20f8f14812f0f8c04b8a3f086e3f7a06fc79f001a183c11986110f52037c71b802b0392281c5af878f0f1a1d9c3a883e3087a11d443440df8c221ea401581c9053a0afc216864901be164463a8bfb17d213043c7910d0f9e039c52640df81be107c42f40df8c221ea41f1841f109e145443b8b7303d103562c187b4812f08e488688930da61c4a040c7b50c26107c3da86110102109424440818f6a10ac3cf87a101be025c30887a9085a02046b280d510021f2c4398819043609e40218a9a81ab18443d4800d0c1e08cc2168c930156035423d8c4b02d20a84322810d0f1d05a640e880f19c6206a086c6110f5211ec21686b504a903563fd887710f2204c3f0887504ae08fa055cc930a3e109408f40818f6a10ac3cf87a101be025c308860f085a192424b800d02261094283802b0f5a324c28f8081109e1fec43b88791e121f143f08875044e27445ed83270d121d1437b8069021a02ac06a40818a3e00ac28387a908f605ec3d1816902ee1f3c04087cc82f70f3c401417783922fda0b4c7eb01021fa204bc6110f52183c2168649001a10947ea841f0482141c244817b10aa21cc44a8177010204fc04b8169112505ee1208649001a324c08a84b701c2247c26b4177885a20643e5887304260f0409f87e681bf18443d4860f0f3e003426280df084a3f5420f802b0a0e12240bd817703962044820831482f71094308841f09123f542838241098a183c2168649001a025c0bd813f0a7e05a608a8373096e05a426b417b898a05ea0bbc507098a05dc0bdcb731852217a0bbc50700560034119879f085a11ec09f89b3098205da06fc42501bd05de2628b811aea0a8482040df8c221e7c06f87f9039205dc20f848882ef183c43484c1001a21ac015864912a61ccc3ef87450d42107c20140df805618443d4860f085a00341f180df0f72))) (q (ReplayFast.packedGroup 6 0xc3298a4700ba1bbc1f380910f5211442fd801b009616142d081a10346115c0c487810ef626e44858c8f083e36a2025c3e7000a000c02e80910f52194c0258241036e016c09f85e480b712ec1e986ae8097000c20f801b003e000c0028653085a291c1f3804b00e208c4822805b03dd01c6001800500ba03b43298a470dde0f9c04887a900aa1e3c03882131fbd01c61f18c29097e0b1c7e48c7480ab17ec76f404b87ce0014001805d01221ea422883e30ca610b452380ed0bf618343aa8215005215442ab85e1034e185c3cf88e504461be449640298dde17ec1a584ad1d2a0c7c1dd889a800b1e6c00287a908a20f8c052802900961e02014c7a908a217ec0148456800b015400280030ca632f405280ed0bf60f9c04886190a4a1bfc3cf841f01de085430a834b12aa3abc3c08a250d7e23dc40087d50fee14644fc4055814a187402a80710c320eda038c7a908a20f8c02a810d000a07b405280ed0006125c04d8faf00e228bc15f841f0e021c4c1098128813711441f18801145e201a038c5fb07ce18747d789290351015600280a50bf60f9c30e8105220e1ea46bf83e308a215441f7834b0e0e1e04014c9eb09390016001842d000600a432b80a501da0f9c30e800500aa1a840488541169602f46bf841f0f521ecc10d81c70c0e114424686d30a5101560028003014a1e6c6e6879f0c32107c0384005800a1ea405680a5005203b400188bd000a1ea422883e30cae17ec22b8d9b0aae0464057879b0bf60f9c3d6809b038e1c6c39b86ef0216015208cc003000a1ea46cd8557014a11442fd845707c600a407688bd0cae02bc7da8054815f14942cf841f0561001607680a507ce000c01488bd0cae187404886190dfe1e7c20f82150c2a04640578585000904661a58d650bf6347487287270f721fec15083e1199102be3c0877b0d7e242c45a88ea800b195c292841f0c2a1bfc27e84ff0562307c0578005060a049400d84fb1a5212a42598448815f107c32b8cb1067e37dc4cf82e505d20bc417d81f88053000c014810d083e02bc08bc6150f51043621680028053000c21680a507ce04ec05787a90c3200a408c40a58006107c05240cb88a20f8c2fd871f0f021e3c09e40a5814a032c3d4845107c603b41f380030bf6043408b842d023e11ec12a87110d6a0cb438e878f18ba04f60c98622823f000c21683e701da029406587a9021a045c3fd88130fc221d43e281c7021e077c0ea410d8006324c21680ae814b032c3d480ed023e147c298813b02f2000c08f851f027614dc29880cb0f5203b42fd810d0f3e02943d9842d0f8a1f0436987cc814b07b43d4845107c603b42fd8063093e089c0528237134a00fc1b083ec8277107c001411f8006107c00180ef085a07b406587a901da04ec69a86530f6604f408f8a8f107220f43698844827b000c69a86530f6603b43fb87fb0da641b4401413b819604dc3cd80a58f5211441f180a5023e20f423d8129935e00d4381411f88a20f8c2fd892906ed02963d483e70c3a094c77381d702521e3414e80a518ea1f12065c0cb0c3204663cf8dcd0f35045e28f811e8157147c20f80ab01df195c08940cb8006324c1f386190f3e024407680ef0ca610b420f8cbd0dfe045c2c280cb14c9045e28f8e170b7e04f418040ef87ce18640018c931f321e7c30a8091046603bc3c68a8f12c903be2fd861d065a075c0c840ed8856000a065c78f0f1a1b2c0eb87f50ff61ee40bf87f0815f10cc05787f50ff61ee40c087f0815f02bc3e287bf0f760a7c62940af88a202bc1bb82b70f0237cc40940af907a19c440640a58392089438587a680e31ea422885fb0f661b1c3c086230abe21cc40c86710f95012e2fd8b28801300246548dbe808b0464439401d8a5a147c119845714da141c28f834b0201000e00e818703da1eac1f384530bf6000c15f8fd117563e0c29280910f520f8c238804517661e7c01a877b02a901163d583e7003a061c0018fd10a4a02443d4847107c63e0c32a823708a617ec23784a30196194402280eb03120a644898640808b1eac1f3801d030e3f4429280910f5211c429c8f830c3a260c076826b18ba0bf43c04003803a061c3d584530bf61e8402287a908e222b43cf804b000611c422985fb17261904052872b09460b0403840a588a617ec196815480070e1c1f1845319d2114c2fd8471115a1e7c3208299000609ac038c07118b9000e6a6800280e30f8c49440518c7a185c6cc404b8e921e6a022c01d030e1eac22985fb07ce024430c80930f3e2ecc7cf850d020900d648586eb0c8218f40c6843f088202bc1d082aa803b01443d5801d026600d402583e7012212247e7863d171e01c41f380910f021c1c3d9858d008901c662a849c80a30f9c00e804b012212243d5845319d1012e01a801d030e17ec1f3861d0316012c02880470a3e069410182090c1a196c4d2903680a3012c14c87ab08a6061c00e8133006a062c30e85fb076e0ab432d87b300a22c1c750877b0f0a242c3988185014d012e0c3801d006a062c30e804b0a3e14ac1db86190f52014411b89a5007e01c411986d9058901c602581870c3a00d40c5851f01dd01463d5851f003a04cc1f381870c3a114c01a818b076e18643d4817b091217ec3d98ea108da18f43c287310679012e1f387ab08a6061c00e80350316) (q (ReplayFast.packedGroup 6 0x14620d87a9201e00bc2388fcf0f1e26e44c887911416127c743841d00bd00be4478841111a222c3f2855b0aba106c438401f815a023c21387ab0f5211c42278007011e00bc1ee841b003d00be047841b011e14c42148007005e08c475e8cb30af6067c0f2404b8f1e1e4c35a873118e6029a017c0070f5211c4227801f805e1e841d6801e805f200c0288915095d001e056861d0f52023c02e84270a3e10a48368617017a02941c380af0266069409083eb0622022c2ab85710afa00bc00387ab040e3b94227803f0096015413586290f021e14065c6b50e6231e405340a58c3a1ea432d82330eaa106c3d980a5089e2b841d385110fca21042ad83a2817b023c213851f0c2e41b411b8359134a08cc20d803f0db221c443c87e110ee213c22e832a80bb02b404780e700ba377c05e823706b22694213803f0c2e08cc06540db8de6377c54687810f061ecc5128a0b14ea39a41b187f709061f72065c7a908361b64438884f050621e205ec7a9015a039c02e8ddf01721e14398877b0f021afc0478429220e07b412980af02661eac01ac137089e02f441e83e5006902f6227897d138d02e654686250ffe09cc42040af8836023a02ec0e7015a18740478387084e000432d84290836017486981330c2e08cc057803f12b20a64321878d0f22282c7348ead18cd02be3d480db0db221c441e88730fc2213c2408878815b109404740a5815e0294282851b08ba17f40568858814b02bc0528847107a1fd423d85fd1541029630e80a50ab6367c43b82d304e60392057c61d0fd61f8429080ad88f62a82052cc6504c9015e02b87b480df01bc22680a681471cb439486b512162adc548863c813721e4438887310be0f54427859504bd023e3098075800a1ed2038c44d08e210bc2108341014d01be22683e700562f4c64740678006248202fce3f083621e202ec5070c1a08e429140018c2e000202dc22b123a0bd41b880b91d510156134819d02c1014e75e8eb90691012e1048d50805337343ea4027911610bc214809110ae219c4408003089a11c444f8613001a20c416c889c803f023c31e401b83ae2c6a009c425000b1e94001c005000617ec1f3801b0482195c20f801319e602443d4848908a224a41f38005003609040018657002633cc04887a9083e31743d383e7000a000c00d82410cae004c67980910f5211ec36380ca80271eb4001841f00260f9c2fd801f0f52122422889290b76366a00fc01b00261854119800500063f54283834b17e60f9c30c879f000a000c32b80910d423f54283841f085a1e3c45a801f103a1acc2608c28803f35042b1401b8006107c00d801301da007c43c883d10e6213c014855f0a2a1ea45fa8d9a803f004c3d983e1000a007c118801b002603b41f380270532083401f804b0f52186408280291e3a185437988470abe3e12025d10b18f1009e00d8027108600a43d480fb18e900a600d801301da17ec1f38619020a1e7c30a86f3069608cc86d402780360f9c2af80290f521864082801b01da004c379879f0c2a009a014c2e118e9009e00985fb046618fc6be878d1d5a211a00fc003085a007c00d861d07ce17ec01387a90912114423682cd08f60ec40a48640804f007c001801b002617ec30c879f11ca18541a5823300a611546be824f07c21cf200fc0130f65006e001841f0f4e006c009801f0f52186430a879f04662994037878e803f000c00d80ed000a009c216851f07ce004c03a8357068e093c00f401b800610b400282310036187407683e7002601d400184970052147c8178107096a01543d4848922121a940258879107a1c143e28ceb0fc1015628f82310c32185439f84d30891012e002823108a2442423d8ce90e2219043538c788053004c3d987a107ce02443d49109000a0f9c076801300ea403c35287450f1a07742c6863f140e0a643cf8189021200a44bb837c805303b4009900f03660f9c04887a908a2001411880ed0026403c2fd8ceb06f2185c3f5401b800a03b41f3801300ea000c216801b0a3e02443d48027046234f420f839b1966127c6d0803f1d8e27dc1358c5d0f02166c35a8c7910f220f43e28ceb109d009e3d080130f660f9c04887a908a20014076801300ea17ec0e986170f3e105c1378f9f0f0e1634337829a8037000c002842d01da0f9c00980750bf618343aa841f042a006c0b8801f0f52186430a879f11ca08cc02f878f0f1a1b2c1968201004e072c80a855b19ce1efc464883c804f203c3dd87d707b6203200fc3e7000a03b41ab801300ea17ec1f1845119d2017c2c28233141e049400f86171d661e7c472814d18ea155c41e84591025006e00983e701221ea40b9848908a233a471c819700bd004e00283e70006194c02e80910f520f8c22880131a4a14c420f875519d2017c2c2806719a611ec81c828e80270f9c002800300ba02443d4845107c6194c2168a470036250c12085510aae0d2c02a871f0f021e3c62e826b00260794014810303c5004e00981bd004e016c14c894d1d1d00a613586530c2e3cb43cf80e10146096417f846b0bba30da00dc01b00060014329842d148e01741f3841f005203d411880eb120a10440f740298006001402e841f07ce02443d4845107c6194c2168a4701da17ec12780290c2e1e7c4728223125a22b43c0847b0d963d7200dc0ed000a) (ReplayFast.packedGroup 6 0xd2c2fc80ad007625ac000879d0a160a7c02a4035885202bc21282bf00021e742138034818f109405787a7000e02b42628617018e00c43d9850901961ea401d896b000202bc1f286130f6a17e4099842716fe1a8c21482548197001c26286170195031e30b8007098a031c065c6131d2d031e30b82330f6602b400380010f3a0b6c3cc40ad884a00ec057887500021e7444585c308521f32013c7111bb9001e00389208013109c349400780021e7414f82bf018e1e3c35f8005000e34ec00082bf015e10940654007800a109c15f80010f3a0a7c063878f000e001430b834b085226e401d80af0016416412780090466403c2128da9026602b2004c0010c2e001c1a5803b057e1e740028429001641640578425006a186415f80010f3a0a7c063878f137200ec00380050c2e0d2c2128f77085202bc3d4800904fe21d2004c9b90076109400086171eee10a435a80af0f3a009c6ee9039001100d62668852804f26e435a851301d63dda003c0030f4a185c15f80010f3a0a7c06380270f1e26e4057803b000e109c72f4007884a0afc000879d053e031c3c68617065a22c401a80270f22282c3c789b90c3a00ec05780db08520024213865b1cd2001c266845f003e273c72440db80020afc05780cb8ffe10a40204009857e00ec00080af0c2e1e742148037001241642138da9000e170c0df80cb139e1f3201ac003015e00ec30b86e9084a04cc5c380350789031e001803b000202bc30b8efd19a61094099402780021e7414f803b015e185c3c786cb018e17bc0138063043e31dc80a887520720502013c02b00021e7414f803b0c2e032c0a085690b26009c3e640cb88521f3a063c0030f4a1e34196862504d622c43c785070c3a00043ce82bf015e1e6c6118425084e04cc063860d03ca196c01b849510e500de01b8492818f02bc01d80010f3a085412280ad0173077c3f040ad8d6a1b2c14f825507ae17d43db88c70f99022e006807480db00c43d4861704661ed41a5803b01da2b72022c00d039d00ee000808f00da00ec02285570116109c28f814d0622106c06381a50a5e0492045c0450c2e0d2c49040458c2e02b430c87a9008a08cc30987b501da1eaa022c08f0836023c022851f00da00ec06587a9001a1ed421380ad034a0424214813300021e740a1808b0171032e3d4800d0f6a0114047851f084e02b401d806d00021e74214835908362bec10a81a50212032c3dc87fb0ffe01f48428a8c819700043ce81c70bfa2e6a022c3c50c2e00ec065800d1d7e1ed406d86230f022894056806d011e011400687b5111a1f944448d07084e1464429404581f600ec065800d1d7e1ed406d86230f0a1cc43bd890b0f021ad451284330b6a01b404784e500021e7423880e90552063420d804501d634dc5bd818f0eb216740b685191a0d036e065800d0f6a02b414640cb8c2e036c30880af046602b401d806d011e00043ce8afb0c7a1e4450584270f521bcc16880f51302032a06dc08f084e01b437980af015a1ed430b803b046600043ce86190f5203d406d80ca81eb201c45080f510f103ee214808e81eb0abc44b40ef8f52084c43982110f9500ee04784250c261ed4000808f0852185c3ce803b21da09041ac82330c321ea404b80ed0f9203bc0f9863c81df1e3c35a841b01c103b623880350749025e2ab834b0a3e08f201dc6130f6a0004036808f0c2e1e740a38233084e025c01d83c4812f223444788410fca14440f8403b8866023c30987b50002051c213806d0852106c2278617046600043ce8133007608bc04b855b13e621da04bc22f089e00d404b87110eba0f94075825b020100ee0ae8839108e00ec42440eb8f6e447c3f040e182660844438406d8c2e023c03684b9001e1ea430987b5084a106c099858b04660d2c21480010f3a18f43c6803510e21f24021815880db023c03684251e063e0c20d807b8c32185c3da8133046618f43c6832d0f5201ec43b87fb10f20e9c2fe89f080f7000403d879c80db023c20d806c8067128425183c7006501b6047842900021e7430987b5084a050c03680e10261039e35a80e681171e04365800100da1e745db808b038e0a8a073c3e5223e1d9c26087ce81cb21dc43c8873109e07ec2ac85150ad50386047842900022a0c3ce40cb858621c2041c02b010502f60028080816320ec2268840814b00ac0368b9a811731040fe8281107901ee36c80431749017e1f287a680bb106c09940018c32000202acd5f16fd00be3da84eb00c20d342d1401f8fc2213c62c8878800300044904007911a222c43884c31ed9000600f8237011e000400380a9015a269401f86170466109c30e87a908361b64099887110ea21e41d3899b109d000600f808f03da000430b839c8003007c0008ddf000e02b430e87a901622b74227861702d1007e00f80ad000e023c12986170852106c0174035865a1c7401a402f86961ea4099802f0f1e1e344dc832d0e3a00d45c3842701fd00d62278a8d0bda005421f402f82660d2c30e87a90c7a19045c3807b0532113c311802f0f021e1401f80ca805f04cc1a581ed12b208346ef823901721e043bd87850d7e242c398863d006a2e1a00fc6170c3a02b400387a9011e007c213865b1a6a403c0178051113a226c195885680a31ea4807802f08e2113c2148fcf0f261cc402883b51141)))) (q (q (ReplayFast.packedGroup 6 0x43cf84290c2a00ac3d48471002e0074004802d143610a421780b700021e7c00687b30066219c2c68056806700043cf80b7001200742178429005a286c30a800d0f6600cc3d48471016a1e3c383802b166100ce14b85cf0a8e01b42f4401d816e00240a287a908e210bc00980010f3e108c214802b0912007400680178f6a44440018016803b004c01580b708e200043d980b501361e3c35a8f59089a0d043764017915a20ea004c01d0012003430782328013002400e800d009a005c21184210c22106c05b87a908e2004c000879f0c7a1e4c3988057089a0254019840480af015c435404d803a00343d980090846013202bc83b109a070c3ef404d80ae002400e842100de01fc30887a9001a02dc00980010f3e333c14e84710c861e24026407f803a01bc30887a9001200342108057016e004c000879f220e1e7466788b508e21e4c39880cb0066033c22687c280df183c00e405788360022026c6f30202230c1e385cb1326156480c400980121e9a00ec009016e004c000879f0f6a000c026801d10be20f40998429015e09bc3e2887903f61cac39a832d0cde10ec5a4887309721f8200ec04d00de01fc283852d0a3e108c11487b5000602dc02b841b009221ac30a801c80ff01bc009808305de01fa041c06f0026196c3aa407f8846093c3da8003016e00043cf841b009200ac41d81110f8501be3da8387028d013621087b500060024213885e801302dc00980010f3e0024015808f0f5201bc3da91110006020c41d886b125a1e143988c43109a10bc026406f801a1ecc1ff800900fe023c24487a9016e11cc000879f012601bc3e1883b155e1e7411882f3038a1f7a037c093011e1ea41ff800900fe122401580b7089a14ac23983ff002613bc051806f1522101a049c3ff0012004c218807f87fe024c03f800d0f6610bc04787a9001202dc0668843107224d441d40cd87fe024c03f81d1001a1ecc2178009011e1ea405b860f04661e943d1844d078e153415287e68127023c3d480010126239412440cb894a128c2268d6e812700343078001011e1ea41198c8f0db21e3c01f86b512b22adc15d83231cc2181427e408f801202dc23983ff0126023c30887b30056004c000879f0f6a196c001807f107621942af8d6a811f1844026c00901260ffc00982f7010e10c2010c06502d50026057802100120ffc30a8013016e00043cf80310c223a5c11987b51d9e109c3c687910de60cb4505810110920f6467340218012000421483ff016e004c3cf84b9009a185428f84270466184476787b50cb61e3c3ca87550d9619bc3ce824f1aae008413c8f9106ca1eda004c0090f3a1ea40008429016e1e7c265878f0d6a447c3cb4009811e1ea40008429016e11cc009879f04620e1c21391070c1e1ed432d844f19e600242fc88ad10920e1441c408f885202dc000879f01b6023c8838387084e08cc06587bf0f661edc0e187c0819708cc05b80cb10861f9c44b8855090e3162065c6f3046602dc239801301960acc3d985590e420402065c0b70fb6211c42488390ab230ba047c0db0f5202dc23983ff00021e7c3ce80d9011e162c06582330199023e06d808e819b0f9488f8aaf0e22211c4248751018d023e00080b708e60ffc06c80af0f3a1ea41f280b708e60ffc11980cd0e1e3da407587bf011e1eca06dc7a9016e013411980df019b02dc2398b32815f02bc035408f80021e7c0e585b50ab208cc534875f0eba023c07340cb8f9e00043cf87a9016e162c21382330f661f04066855906b60c32063c3e5098232ec00a8776816f004c3d540af801a1ed41188146815b147c59080c3034902663b9857b1965023e00a8fbc80f701543d987a10026108c3d780010f3e01ec3ee87b7078e033c2c68a070f261cc42528139083602ca03dc42300ce1e5a036c58d0385019e000879f053a37aa02ac00d0f6a106c001801300021e7c015883b10c61f7c0488ab1125a1e04345842313161f0a01dc8d30f41002642188890fce1f2c2b98c84800f00043cf879d039632445938b671eb90006000879d0c2e00ec0578013000e184c3da80030266002442f88750fc2109c08781df088d0026003879900761ebc00480010f3a086430987b50bfa000c0e3803b015e185c08780550c3212243d488691cea1ccc07986c9109a10bc4b3405580aa185c213842900ce1f3c3e084c30a260e42033c42700021e740878009043201540e3803b0c2e010c2d281fd0d961e3c586898e80ab184c3da8003000e004c000879d0012071c057803b0c2e21c4445888d10c61f9426184270852214c3a687c8800f023c0098009039a001c05786130f423e0c03d40098026002201ac4250ff1004e00980808013002400687b5000600ec00080af0c2e1e7402a8f83006a201440187f90faa130c2138429095617d404c40358caa3e0c00687b5015e00ec30b8ac904ee090469288fb1e1638dc1a58d190a0e14e405f85f909921cdc6af829905f209a405b803480ab001c3d04009800e1e84309861700122b2402a80fd00d901563da8003015e00ec30b805518e22b74303842708c9015609386190c2e02bc01d87b502663f3c3c98731000608cc000879d070210a424f8175201e126a01ac07306e100263da8003015e00ec30b80090ff1001e03387a5006a02bc0638425001a1ed430b8007098a) (q (ReplayFast.packedGroup 6 0x74046402180121e7405b801b042e0004010879e803b00043cf8429005627ea00bc0070f36000400380091aca106c21180a48013005c21080170846005c00e80090059007600b801d0842441c2118009000e02dc00980010f3e00cc01b80410fea1fdc3ea880109ea1ee2020c0010f3e001c00e80170846441c1f3813700562fc201bc80703923392019c0170846441c00e842100061ed400486110f521ecc05b844d0a3e001c01987f50fee1f541ba87b88067001c09b83e7005600045f8879e803b005c00380b700021e7c01b8033003a1fe441d886704da108c88384210f863d9c3ef884d03361b8a01bc017000e139405b80010f3e106c3fc883b01221ea41c78b5c806700243d9401d8836005e0048013002e00cc0488489003a1ecc01b885f160640d45018866806f1e9c00b803301221ea405b800900021e7c0158473089a2f4c7ca401d802e004c000879f006602443d4801b001202dc57d801d1f2a1134032804a8067005c0159107000e004c017c001206d007641d904d10bd006e003879a802f002400380b70026006c2139107003a005c3fa87fb100e0f443fb850f078e2e3c0ec401780121ecc214801d0036441c213801707e600043cf8009016e11c402b87c1071e20e200ec01b220e1eba00dc009000e02dc00084270852006c3fd87c5107a1f84242817c803702dc000879f002600240038bb300361fd441c815d109217f41e383530f6a1bc4307861112163ca463e87a8803702dc2398009000e004c000879f178e1e3c3ca86f50cde05f484085050d2a201a004c00d0f6a00043cf80070026002433f8bb2801300343da800300021e7c00380b700121fe441d81d7053a1b843c68bc3030a2e8a004c009220e10a4006801b0f69002600680170011006e20d8007016e004c000879f026601041cc8a62802f004c00387b5083604cc3cd80010f3e006c3d04009801a1ed400180b7002600043cf802b0122444441d80c10f51001e05b801300021e7c0048007002e003421787b5003a000c01580912222219c426883b125a1ea43c086b51bba2e8200bc007085e005c11980070f66002405b8013003a02443d4802f089a219c4268e750a1e108c426848910be2c0c571402f8f46002400e80910f521ecc05b830f00dd00762148007801200cc003801d005b106c03f401d800e002400980010f3e003420d87b5009200ac04880031076193c4564007800e00cc00580170012004c000879f00763e243c786b513720074006853b0f6a14041a5802f1ad6013441e401d802e0024000800700763e243c987310f1e26e435a8033016e004c1198e87005a1ea401b804510ae21544278d55003901160728cf5132900de00382450066002c29b8ebd01a500b6122830b0061007e3a78980803b38dc23983e5142e0ca43d14007803e1ed400980090066011402a8133002e073405b80010f3e001c7c4801d01a21e543378f91005a1bbc07c80b906a20ca43e08bd50fb900b600480170066007c3da804500aa004c003800102663e243c6878f13721e543378f91009e1e7c0688593005a02cc7268ead021202fc4828189018600dc1b48c7f057627dc0628dcb1d460dfc224404f8a0e14c47568e5e808b007c3da80030066005c0048001201e06ec20d806f0026007c32d800900021ed400180170066403c0dd8007046201443aa8343009d007e00487af016e005c30887a908e200cc004800d201e08cc000879f0f423e543c787910f2a1ad44dc8a0b0cde01ec171801f1bba1ecc03387c0806700240198071084e0244022806c80e300cc29a8009048a109c662826101fa0244271806c80df00243d7403380121ebc03787a90066000c3da800d07ce00ac3d480b70012004c000842115f602d43c9873100e21eca037c0090026109c0594033806608c421980170012004c000879f084e1084434883b10ca01b442f8b03001a1ba436c835110d60a74688803f09d222ea019c433002e00240098001084e10843e184891606169a00bc0010f3e002401980910f5200ac00b80b7002601bc00687b52222000c41d87c304de033c23889d480df01bc0048033002e01fe04887a9016e004c000879f00fe11c422680b10f8621ac14e80cf01961a04320407f816e02443d48471002600043cf802b00fe05dc05a407f907621ac6b781fe80df00240198091002e183c036c0130f6a4444210802b0026000c000879f107624b43c28731016e1f0c0678133094500ce2138032800f004c09980068067183c01940578b1a02d43c7879301ae1cc40fd403b825602da019c013083604cc01d8001002e002405b803308be291c0ad8607016a2d2c3c987310f66076c4ca403b883600ec02b883c8077002400981330cb6005c00580330a0200ec3c789b90d6a14ec026805780021e7c3da826f0012004c099865b002e002c019850100761e3419680b7005e055c08b404d801602dc42287bf1072210c23183290a161e7460880f680770024000879f178e2b643208845107a20e442182990652142c4ac8189007e042411d840c806700043cf8017016e18543d4803b005b1ed405b87a9001200043cf8013026603443ca866f0f261cc43c786b5089e029c1f28ddd05261f045ea8838800f0004472824f000d0076000800900260854122823100aa239409980078e46001a00bc0b70026) (ReplayFast.packedGroup 6 0xc2118afb0026004488980191111005e003800b00ea0a1432580030482005c08a40138006001c03a842300221ecc05e800510c6219442f857510ce3c0c30787df0ea630bc4344011800601d4003800b048201da001c0bd000e002c12087a500061ed4006864b01760044372809c802302f400283450f4a000c3da84310c221ea40068011112e07d44444011801602f400387a500061ed407886110f520f8c00283450862141c61484c1002207d40068b1e802302f412e400b8002002c040801b0006001c32b80110d4204ba005c0070016004400d8f03005600ba005c00b003600141a280010f3e1ed400187f910d6075c395878d002604cc1c089a90c2a21a2009c0010f3e1ed400d80030ff2072400283450022004c211910700461f0c3ce821b0919004e00d87b500060004097400b801600440038359049a004a005c011000a0d1400380ab003600343da80030022149421687c3000a002c3ef87f9044e00043cf81d70d4a00ac43281630a3204d43608109119630041b38868801700141a28007085a002c64980388027006c00687b50006004400386550ff2004c67980010f3e09c40e48005068a002c3e18039086201243ef822713c1004e00380010f3e092c009401d81c21f2200dc41b0022001c00d84290a5a441c78184250f3a00843da401b803600043cf801f001a007200fc7b3003600041db8425003600141a286f30c1e08cc0128015035e153c35c800510023d0c00f4025884a00ba00dc41b000e006c32587b50022147c2148005068a02ac000879f00421e740128545220e122a012c011000e147c0028345015610a400d864b0f6a00843ce81330caa00043cf80250ff621e40eb83c70eba257c1d3861520da21dc0648028804b0044003851f000a0d1405584290036192c3da80210f3a1954000879f220e00a46e687b306ca0f1c40286150f52054c69b402182660044000879f15ae1e3c3c686cb0d6a075c3fd87b907f62bc200dc0070022147c0898acd000a0d1420d81a502121e746798215015600043cf82a11a7e04cc47e4011800a0d1400380010f3e004430880910f6a006c7c1842921c60084212801300fa2eca010c0070022024400d8f830c2200043cf801d884a3b3200dc0110c2a0044048811b0836004400d86110f6a00043cf87ff0266075c3c68fce8037004430887b5000a0d14000879f092e006c00e8fcf07321a4a00ed0e30021006e008849700ba0242008c01b0f4a106c00e87a9000a00043cf80110f3a0a8401087b502be1fec40184c70db50086000879f00221e74150841b0f5200742388005068a001c006860f08521ecc11983c70c7a05d4096878f0da6143c03c86b510ee2984372855901dd00460038021079a141c0028345003a125c006841b0c1e1a4c11987a908e200043cf8fcf0f1e1e444dc8a0b00221b9472f8e370c023f0c1f28879224a21da008c0070042183c00687a9003a11c47e7879114161e3438e83cd0a0e08cc3258429092e00141a280010f3e2ecc29f85ed002a1ecc21f89810896155c31c80110511008600382370836007424b80010f3e1ed40108655197a02a47664021803a1ea42278471000a00043cf8021004a0f1c0ed895f0ff5009600280010f3e201c43c81d7004d00863d4801d089e0014000879f100621d444e81d70e56310a00ec01b003a107c20d8862803b006c01087a9003a00144458871111a0f9419482df111600141a28007057e081428783830fc9007600d801d004300d400d8021084a219a010c7a900360084000879f0102075c3888cf500090086212885e803b1ea400280010f3e1ffc44588710c1e0f943da813303ae1c44495401b8f520014000879f00060f8c3da8081001a006c44787ff1116143c00e88710652408c12e401d800a000c04087b5001a006c447888b0a1e000478387ff000e192c1f3802b0f520f8c3cf84230f9210d44448acd0c1e1f9406e888d044e08dc2618f7317b61a1c3a2806905963d5a00dc7a9089a001c00187b50c9602041f3802b00021e7c238801b0296006200dc471000a113400187b5001a097c498872b16a9006600180050332087200bc07303c900163d189710056001c000879f000a10ac00b879d0032011c6928bb2803300043cf82a1000e10ac217824b0dca10843da80030266217c3e181ab11aa07ac3d487f901aa02ca00bc0070a6a00043cf823702a22eac1e684210122011c3da87a90006217c433886b158a1e346ea81d70ff100164b88005003a008400380010f3e005c1e6842b1d99005e00d8021005600043cf85390032187400b4021800e00747f48024803b006c003853d1f060f3400c401b800e08dc2958ded003601ac11680868037001c11b8ded0f6a000c21588630842217c000879f0ff23b340eb811d0f1a1df4481400592e2006c00e87b512e2001200ec9710056001c000879f08563c0c2098bb280371e74210801b003210ac128809115f61224000879f0f3a00ac221401b88420244244802b00021e7c006842b0f6a2bec00184bd088500663da800318e1005e0408bb2802717f400c4009800e08dc57983590a3e02b41d58369047a048c18b8df906920e2402981e10d060ce402d40078f4200243ce80010f3e004c56b80070f1d004e00b803a800f00243ce801b042e001c00086bf00421e7c13680170026))) (q (q (ReplayFast.packedGroup 5 0x1ea2008c00500061094008888b001a22741e380010f3e0094449851500521ed43078429003208cc44d879d0ab22982014c011004a224c0118875001a2274001842511160014227830311ad0096008802310ea001c0058003084a222c002800d113a0f1c1a2801f0036403c3da844f17d6310a010c011004621d4006889d000e002c00184251116001430887b50042007c3f48365157d0086008800d0c22000c0028345004621d444e8425111600f430a80588037000c00580070c960a14145818280230014008851309ca00340018425083604cc00d80210eae3b0c31e4021800a006c00680208037000c20d87a68023000c0088ba9002200343d98003084a001421481db0f9100463cc801100c61394003800b0006007c01280230035009e00687b2804b139400580070006007c0068425000a0f943d4861115ba00860ed87b28037003400d86068023000c272801100c6006c20d80208047106c0014021801a000c00580070fc2181c00fc53709b1006e00680070016000c2128005068a00043cf860f01e202ec00c841b0a0e069c3ce887910e20a841e38f0e8027000c212805c8023001c0058003084a090400280010f3e0ffc194801105320a843ce8189041a042401f840b0d6a1e3c099800d000610940028a03111e004c28583248033001c0058003084a027c078401389ca0034003800b000600140ed8f3d1f9e02843f64011800a0ffc0068003084a004444781331405004636d8004801b001c0058003084a0014000879f0caa106c523801105420064009801b001a1f8436d87e4803700640098003000a00043cf8011054210a420d84250f921b6c3e2400d802200640878013000a002c0038655148e3494001842900020034212841b03da06543cf82a1048201ac110835d058e2bda00cc0110006001c005824100d610a432a8a4708361094000879f0f9a1fa44458875044209d2009c003000a00043cf80110542001c00584290caa291c20d842500261f843db87e50652005e02182e6802717c4001800500021e7c00882a10852106c21280130f921f14194903b0309004e2fa800300021e7c00882a10836109409988fd01110046008800d0f6a001c0058d25000618541ce40118006106c3d4805f000e002c120806b0f5e000c20d87a70f52001c00588fb0a0e000c212841b026609040358005085219545238d2519ea1ad43c780110f3a02641078109064a1eb2008c00308361094099800115ae1e7a001c08b000602f4003800b000a0d1400880750c2203c421187a90912141c0098afb002e14b400c8c29097e222c22686ec8033001c005807501e2005c29680bd0c22) (ReplayFast.packedGroup 4 0x1ea400180170c1e1ed4227800b002210a40118005068a441c006842500121bcc009836e802f0044005801b21a6006c00c8005068a005c0068233001e1ea400986f3003e1ed474b844f06dd007e00580030852003400384250482038a00dc019002e0034119800f0f52001c32587b51d2e03b200cc00f0002006c30d40178016000c00080110852008c0068007084a00141a2879f111e1f24438888d002e007c00487e5010a1e7200bc003084a2234011887108521f24006888f0466222400c80170f39006600787a907ca004c000879f018e05943874017801e000c00084290032186a007c00b0006000400884290046004c0068425000a0d143cf86110f6a005c44787c910e21854119888d0c7a1e343c88a0b001e14443f280850f3a00247568024801f18540088003001612e40074017801a1ecc00386110f6a000c0028345001600442148023001a109401080170c2a43b41198097220e002443986f313b9005e0108005078e002c0018001002210a40118007002609043cf879d05422b5c3c88a0b0c2a009400f851f1d7a0b541918aa50a361f8400b87b6804b18443da800d00061094002834500620d2c1b140218c2a008430887b50abe001428a8023001a08cc4ee8876804318443da85f90abe001428a858909821cea008c0110042)) (q (ReplayFast.packedGroup 3 0xc00787a9000210a40118013084a1e7c15086410f1e1ad400e80070f3a003400b860f002600043cf82a10c821e4c39887b5001e1ea4002844f16a9001e00180170c1e1ed4008800f0f52002c2148023001a10940028345220e002405b800710f221cc0308384800f003c3d480170c1e1ed405b844f0002004c3cf83e5000e1c4435a832d0e3a1e3c12c843f002a055a003c00b000600442148023000a0d1400c858506e6001c1208017220e109400487731d72003c24787a9001a2adc63c8323007e059c7544019800610943d580170022000c00584290046441c0028345084a002430787b50032116c0134019801e) (ReplayFast.packedGroup 0 0x70f3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h59 h60 h63 h64 h108 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1348 u59 59),Z2183,(R u57 Z2955 57)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z4134,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,Z1518,(R u63 Z2401 63),Z3424⟩,⟨(R Z892 u66 66),(R u65 Z1670 65),(R (R Z2644 u113 113) u123 123),Z3689⟩,⟨(R u7 Z1116 7),(R Z1902 u69 69),Z2804,Z3876⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4075,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1383,(R u124 (R u108 Z2257 108) 124),Z3178⟩,⟨⟨(R u70 Z676 70),Z4158,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u63 Z1547 63),(R (R Z2456 u44 44) u64 64),Z3503⟩,⟨Z939,(R Z1745 u66 66),Z2676,Z3739⟩,⟨(R u71 Z1155 71),(R u7 Z1974 7),Z2835,(R u2 Z3913 2)⟩⟩,⟨⟨⟨Z481,Z4094,Z481,Z481⟩,(R u124 Z1414 124),(R Z2299 u61 61),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u71 Z726 71),Z1590,(R u57 Z2493 57),Z3568⟩,⟨Z982,(R Z1795 u67 67),Z2700,Z3783⟩,⟨(R Z1210 u72 72),Z2016,Z2875,Z4020⟩⟩,⟨⟨⟨(R Z526 u67 67),Z4114,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1445,Z2371,Z3322⟩,⟨Z781,Z1619,(R (R Z2592 u113 113) u122 122),Z3615⟩,⟨(R Z1053 u69 69),Z1837,Z2780,Z3829⟩,⟨Z1312,(R u57 Z2067 57),Z2907,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4061,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1365,(R (R Z2193 u44 44) u59 59),(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,Z1523,Z2412,Z3433⟩,⟨Z898,Z1721,Z2648,Z3712⟩,⟨(R u7 Z1127 7),(R u70 Z1941 70),(R u63 Z2808 63),Z3880⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4080,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1392,(R u124 (R u108 Z2265 108) 124),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u7 Z688 7),(R u63 Z1553 63),(R u108 Z2466 108),Z3512⟩,⟨(R Z948 u67 67),Z1754,Z2680,Z3758⟩,⟨Z1170,(R u71 Z1988 71),Z2844,(R u2 Z3921 2)⟩⟩,⟨⟨⟨Z501,Z4098,Z501,Z501⟩,Z1418,(R Z2324 u105 105),(R u124 Z3302 124)⟩,⟨Z735,Z1601,(R Z2563 u18 18),Z3574⟩,⟨Z998,(R (R Z1820 u34 34) u44 44),(R Z2721 u61 61),Z3789⟩,⟨(R u57 Z1223 57),(R (R Z2033 u8 8) u38 38),(R Z2883 u64 64),Z4024⟩⟩,⟨⟨⟨(R (R (R Z551 u4 4) u10 10) u44 44),Z4118,(R (R (R Z551 u4 4) u10 10) u44 44),(R (R (R Z551 u4 4) u10 10) u44 44)⟩,(R Z1475 u89 89),Z2381,Z3333⟩,⟨(R Z791 u72 72),Z1624,Z2604,Z3619⟩,⟨Z1084,Z1848,Z2785,Z3835⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2138 u34 34) u44 44),Z2911,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4066,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1373 u123 123),(R u108 Z2201 108),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R Z627 u69 69),Z4145,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1529,(R Z2431 u127 127),Z3439⟩,⟨(R (R Z919 u3 3) u17 17),Z1727,Z2654,Z3718⟩,⟨(R u71 Z1139 71),(R u70 Z1950 70),(R u63 Z2815 63),Z3884⟩⟩,⟨⟨⟨Z457,Z4084,Z457,Z457⟩,(R u124 Z1405 124),(R u108 Z2271 108),(R u125 Z3188 125)⟩,⟨(R u7 Z701 7),Z1566,Z2471,Z3519⟩,⟨(R (R Z972 u4 4) u18 18),(R (R Z1772 u3 3) u33 33),(R u124 Z2684 124),Z3762⟩,⟨Z1190,(R u71 Z1997 71),(R Z2856 u127 127),(R u2 Z3929 2)⟩⟩,⟨⟨⟨Z512,Z4104,Z512,Z512⟩,Z1422,Z2335,Z3306⟩,⟨(R (R Z760 u8 8) u14 14),(R Z1611 u64 64),(R (R Z2567 u18 18) u34 34),Z3579⟩,⟨Z1002,(R (R Z1824 u4 4) u44 44),Z2730,Z3803⟩,⟨(R Z1291 u18 18),Z2045,Z2888,Z4028⟩⟩,⟨⟨⟨(R u108 Z560 108),Z4124,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1488,(R u63 Z2385 63),Z3341⟩,⟨(R (R Z840 u89 89) u113 113),Z1630,(R Z2619 u59 59),Z3652⟩,⟨(R u70 Z1095 70),Z1879,Z2792,Z3841⟩,⟨Z1330,(R (R Z2142 u10 10) u34 34),(R u57 Z2926 57),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4070,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1377,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z667 70),Z4151,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,Z2437,Z3469⟩,⟨Z929,(R Z1741 u66 66),Z2663,Z3724⟩,⟨(R u71 Z1148 71),(R u7 Z1965 7),(R u63 Z2823 63),(R u2 Z3905 2)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4090,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u124 Z1410 124),Z2285,(R Z3210 u122 122)⟩,⟨(R u71 Z717 71),(R Z1583 u127 127),(R u108 Z2478 108),Z3548⟩,⟨(R (R Z977 u4 4) u18 18),Z1784,(R u124 Z2690 124),Z3776⟩,⟨Z1200,(R u71 Z2003 71),Z2862,Z4016⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4108,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1431,Z2359,Z3310⟩,⟨Z769,Z1615,Z2586,Z3596⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),(R u108 Z1830 108),Z2754,Z3825⟩,⟨(R (R Z1295 u10 10) u18 18),(R Z2060 u72 72),Z2898,Z4034⟩⟩,⟨⟨⟨Z574,Z4128,Z574,Z574⟩,Z1509,Z2393,Z3386⟩,⟨Z880,Z1636,Z2630,Z3658⟩,⟨(R u70 Z1102 70),Z1889,Z2797,Z3868⟩,⟨(R Z1344 u59 59),(R u108 Z2158 108),(R u57 Z2951 57),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1353,Z2185,(R u57 Z2956 57)⟩,⟨⟨Z607,Z4135,Z607,Z607⟩,Z1519,Z2404,Z3425⟩,⟨(R Z894 u66 66),(R u65 Z1673 65),(R Z2645 u123 123),Z3707⟩,⟨(R u7 Z1118 7),(R u70 Z1935 70),Z2805,Z3877⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4077,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1386,(R u124 (R u108 Z2259 108) 124),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4160,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u63 Z1549 63),(R (R Z2458 u44 44) u64 64),Z3508⟩,⟨Z942,Z1746,Z2677,Z3742⟩,⟨(R u71 Z1156 71),(R u7 Z1976 7),Z2836,(R u2 Z3915 2)⟩⟩,⟨⟨⟨Z484,Z4095,Z484,Z484⟩,Z1415,(R Z2302 u61 61),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u71 Z729 71),Z1593,(R u57 Z2499 57),Z3569⟩,⟨Z986,(R Z1796 u67 67),Z2703,Z3784⟩,⟨(R Z1212 u72 72),Z2017,Z2878,Z4021⟩⟩,⟨⟨⟨Z527,Z4115,Z527,Z527⟩,(R Z1450 u61 61),Z2372,Z3324⟩,⟨Z784,Z1620,(R Z2593 u122 122),Z3616⟩,⟨(R Z1054 u69 69),(R u108 Z1839 108),Z2782,Z3830⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 Z2070 57),Z2908,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4063,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2194 u44 44) u59 59),(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z613,Z4141,Z613,Z613⟩,Z1525,Z2419,Z3434⟩,⟨Z903,Z1722,Z2650,Z3713⟩,⟨(R u7 Z1129 7),(R u70 Z1944 70),Z2809,Z3881⟩⟩,⟨⟨⟨Z450,Z4081,Z450,Z450⟩,Z1402,(R u124 (R u108 Z2266 108) 124),(R Z3183 u61 61)⟩,⟨(R u7 Z691 7),Z1555,(R u108 Z2467 108),Z3514⟩,⟨(R Z950 u67 67),Z1763,(R u124 Z2681 124),Z3759⟩,⟨Z1172,(R u71 Z1991 71),Z2845,(R u2 Z3923 2)⟩⟩,⟨⟨⟨Z503,Z4100,Z503,Z503⟩,(R u124 Z1419 124),Z2329,(R u124 Z3303 124)⟩,⟨Z739,Z1604,(R (R Z2564 u18 18) u34 34),Z3575⟩,⟨Z999,(R (R (R Z1821 u4 4) u34 34) u44 44),(R Z2722 u61 61),Z3791⟩,⟨(R u57 Z1229 57),(R (R Z2034 u8 8) u38 38),(R Z2884 u64 64),Z4025⟩⟩,⟨⟨⟨(R (R Z552 u4 4) u44 44),Z4119,(R (R Z552 u4 4) u44 44),(R (R Z552 u4 4) u44 44)⟩,Z1481,Z2382,Z3335⟩,⟨(R u65 Z821 65),Z1627,(R Z2615 u59 59),Z3620⟩,⟨(R u70 Z1086 70),Z1852,Z2786,Z3837⟩,⟨(R Z1321 u122 122),(R (R (R Z2139 u10 10) u34 34) u44 44),(R u57 Z2916 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4067,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1374 u89 89) u123 123),(R u108 Z2203 108),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R Z628 u69 69),Z4147,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1530,(R Z2433 u127 127),Z3441⟩,⟨(R (R Z924 u3 3) u17 17),Z1731,Z2657,Z3719⟩,⟨(R u71 Z1142 71),(R u70 Z1951 70),(R u63 Z2817 63),Z3885⟩⟩,⟨⟨⟨Z459,Z4085,Z459,Z459⟩,Z1406,Z2276,(R u125 Z3193 125)⟩,⟨(R u7 Z704 7),Z1571,(R u108 Z2472 108),Z3522⟩,⟨(R (R Z974 u4 4) u18 18),Z1775,Z2686,Z3763⟩,⟨Z1194,(R u71 Z1999 71),(R Z2858 u127 127),(R u2 Z3931 2)⟩⟩,⟨⟨⟨Z513,Z4105,Z513,Z513⟩,Z1428,Z2341,(R u124 Z3307 124)⟩,⟨(R (R Z761 u8 8) u14 14),(R Z1612 u64 64),Z2579,Z3589⟩,⟨Z1003,(R (R (R Z1825 u4 4) u34 34) u44 44),(R u125 Z2734 125),Z3806⟩,⟨(R Z1292 u10 10),Z2051,Z2892,Z4030⟩⟩,⟨⟨⟨(R u108 Z566 108),Z4125,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1494,(R u63 Z2388 63),Z3382⟩,⟨Z873,Z1633,(R Z2620 u59 59),Z3653⟩,⟨(R u70 Z1097 70),Z1880,Z2793,Z3854⟩,⟨Z1334,(R (R (R Z2143 u10 10) u34 34) u44 44),(R u57 Z2927 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4071,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1378,(R u124 (R u108 Z2252 108) 124),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u70 Z670 70),Z4153,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1535,Z2439,Z3472⟩,⟨Z931,(R Z1742 u66 66),Z2666,Z3733⟩,⟨(R u71 Z1150 71),(R u7 Z1967 7),(R u63 Z2824 63),(R u2 Z3907 2)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4091,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u124 Z1411 124),Z2289,(R u63 Z3231 63)⟩,⟨(R u71 Z720 71),(R Z1584 u127 127),(R u108 Z2479 108),Z3563⟩,⟨Z978,Z1786,(R u124 Z2691 124),Z3778⟩,⟨Z1202,(R u71 Z2004 71),Z2863,Z4017⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4109,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1433,Z2360,(R Z3314 u127 127)⟩,⟨Z771,Z1616,(R (R Z2588 u113 113) u122 122),Z3598⟩,⟨(R (R (R Z1029 u5 5) u17 17) u22 22),Z1831,Z2755,Z3826⟩,⟨Z1306,(R Z2061 u72 72),Z2902,Z4035⟩⟩,⟨⟨⟨Z580,Z4130,Z580,Z580⟩,Z1510,(R u63 Z2394 63),Z3388⟩,⟨Z882,Z1637,Z2639,Z3660⟩,⟨(R u70 Z1103 70),Z1890,Z2800,Z3873⟩,⟨(R Z1345 u59 59),Z2161,(R u57 Z2952 57),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1354,Z2188,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z609,Z4136,Z609,Z609⟩,Z1520,Z2409,Z3427⟩,⟨(R Z896 u66 66),(R u65 Z1679 65),(R (R Z2646 u113 113) u123 123),Z3708⟩,⟨(R u7 Z1120 7),(R u70 Z1938 70),Z2806,Z3878⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4078,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1387,(R u124 (R u108 Z2261 108) 124),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4163,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u63 Z1550 63),(R (R Z2460 u44 44) u64 64),Z3509⟩,⟨(R Z945 u67 67),Z1751,(R u124 Z2678 124),Z3756⟩,⟨Z1158,(R u7 Z1977 7),Z2838,(R u2 Z3917 2)⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u9 9),Z4096,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,(R u124 Z1416 124),(R u125 Z2305 125),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u71 Z730 71),Z1595,Z2541,Z3570⟩,⟨Z988,Z1799,Z2704,Z3786⟩,⟨(R Z1213 u72 72),Z2019,(R Z2880 u64 64),Z4022⟩⟩,⟨⟨⟨Z533,Z4116,Z533,Z533⟩,(R Z1451 u61 61),Z2374,Z3328⟩,⟨(R Z787 u72 72),Z1621,Z2594,Z3617⟩,⟨(R Z1055 u69 69),(R u108 Z1840 108),Z2783,Z3831⟩,⟨(R (R Z1318 u89 89) u122 122),(R u57 Z2076 57),Z2909,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4064,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,Z1526,Z2421,Z3436⟩,⟨Z905,Z1724,Z2651,Z3715⟩,⟨(R u7 Z1130 7),(R u70 Z1947 70),(R u63 Z2811 63),Z3882⟩⟩,⟨⟨⟨Z453,Z4082,Z453,Z453⟩,Z1403,(R u124 (R u108 Z2268 108) 124),(R u125 Z3186 125)⟩,⟨(R u7 Z697 7),Z1561,(R u108 Z2468 108),Z3515⟩,⟨Z951,(R (R Z1768 u3 3) u33 33),(R u124 Z2682 124),Z3760⟩,⟨Z1181,(R u71 Z1993 71),(R Z2853 u127 127),(R u2 Z3925 2)⟩⟩,⟨⟨⟨Z506,Z4102,Z506,Z506⟩,(R u124 Z1420 124),Z2330,Z3304⟩,⟨Z746,(R Z1609 u64 64),(R (R Z2565 u18 18) u34 34),Z3577⟩,⟨Z1000,(R (R Z1822 u4 4) u34 34),(R Z2725 u61 61),Z3792⟩,⟨Z1269,(R (R Z2035 u8 8) u38 38),(R Z2885 u64 64),Z4026⟩⟩,⟨⟨⟨(R (R (R Z553 u4 4) u10 10) u44 44),Z4121,(R (R (R Z553 u4 4) u10 10) u44 44),(R (R (R Z553 u4 4) u10 10) u44 44)⟩,Z1482,Z2383,Z3337⟩,⟨(R u65 Z824 65),Z1628,(R Z2616 u59 59),Z3645⟩,⟨(R u70 Z1089 70),(R (R (R Z1875 u5 5) u33 33) u38 38),Z2790,Z3839⟩,⟨Z1322,(R (R Z2140 u10 10) u44 44),(R u57 Z2917 57),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4068,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1375,(R u108 Z2205 108),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u70 Z661 70),Z4148,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1531,(R Z2434 u127 127),Z3443⟩,⟨Z926,Z1733,Z2659,Z3721⟩,⟨(R u71 Z1144 71),Z1952,Z2818,Z3886⟩⟩,⟨⟨⟨Z463,Z4086,Z463,Z463⟩,Z1407,Z2278,(R u125 Z3194 125)⟩,⟨(R u7 Z706 7),Z1572,(R u108 Z2473 108),Z3540⟩,⟨(R (R Z975 u4 4) u18 18),Z1778,(R u124 Z2687 124),Z3764⟩,⟨Z1196,(R u71 Z2000 71),Z2859,(R u2 Z3935 2)⟩⟩,⟨⟨⟨Z516,Z4106,Z516,Z516⟩,Z1429,(R (R Z2351 u14 14) u38 38),(R u124 Z3308 124)⟩,⟨(R (R Z763 u8 8) u14 14),(R Z1613 u64 64),Z2580,Z3591⟩,⟨Z1019,(R u108 Z1827 108),(R Z2749 u113 113),Z3823⟩,⟨(R (R Z1293 u10 10) u18 18),Z2054,Z2894,Z4032⟩⟩,⟨⟨⟨(R u108 Z568 108),Z4126,(R u108 Z568 108),(R u108 Z568 108)⟩,(R (R Z1506 u14 14) u22 22),(R u63 Z2390 63),Z3384⟩,⟨Z875,Z1634,Z2626,Z3654⟩,⟨(R u70 Z1099 70),Z1883,Z2794,Z3861⟩,⟨Z1336,(R u108 Z2154 108),(R u57 Z2928 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4072,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1380,(R u108 Z2253 108),Z3158⟩,⟨⟨(R u70 Z673 70),Z4154,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u63 Z1538 63),Z2444,Z3500⟩,⟨Z933,(R Z1743 u66 66),Z2674,Z3735⟩,⟨(R u71 Z1152 71),(R u7 Z1968 7),Z2829,(R u2 Z3909 2)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4092,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1412,Z2294,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u71 Z721 71),(R Z1586 u127 127),Z2485,Z3564⟩,⟨Z979,Z1789,(R u124 Z2693 124),Z3780⟩,⟨Z1204,Z2005,Z2865,Z4018⟩⟩,⟨⟨⟨(R Z524 u67 67),Z4111,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1436,Z2362,Z3318⟩,⟨Z775,Z1617,(R (R Z2589 u113 113) u122 122),Z3610⟩,⟨Z1035,(R u108 Z1834 108),Z2758,Z3827⟩,⟨Z1307,(R Z2062 u72 72),Z2904,Z4036⟩⟩,⟨⟨⟨Z596,Z4132,Z596,Z596⟩,Z1512,(R u63 Z2396 63),Z3390⟩,⟨Z886,Z1638,(R (R Z2641 u113 113) u123 123),Z3663⟩,⟨Z1105,(R Z1900 u69 69),Z2801,Z3874⟩,⟨(R Z1346 u59 59),(R (R Z2168 u105 105) u122 122),(R u57 Z2953 57),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4059,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1356,(R (R Z2191 u44 44) u59 59),(R u124 Z3096 124)⟩,⟨⟨Z610,Z4138,Z610,Z610⟩,Z1522,Z2410,Z3432⟩,⟨(R Z897 u66 66),(R (R Z1687 u105 105) u113 113),Z2647,Z3710⟩,⟨(R u7 Z1122 7),(R u70 Z1940 70),Z2807,Z3879⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4079,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1389,(R u124 (R u108 Z2263 108) 124),(R (R Z3181 u61 61) u64 64)⟩,⟨Z682,(R u63 Z1552 63),(R (R Z2461 u44 44) u64 64),Z3510⟩,⟨(R Z947 u67 67),Z1752,Z2679,Z3757⟩,⟨Z1163,(R u7 Z1978 7),Z2839,(R u2 Z3919 2)⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z4097,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,(R u124 Z1417 124),(R u125 Z2318 125),(R u124 Z3301 124)⟩,⟨(R u71 Z732 71),Z1598,(R Z2562 u34 34),Z3572⟩,⟨Z990,Z1805,Z2712,Z3787⟩,⟨(R u57 Z1220 57),Z2028,(R Z2881 u64 64),Z4023⟩⟩,⟨⟨⟨(R (R Z550 u10 10) u44 44),Z4117,(R (R Z550 u10 10) u44 44),(R (R Z550 u10 10) u44 44)⟩,(R u125 Z1458 125),Z2377,Z3331⟩,⟨(R Z789 u72 72),Z1622,Z2601,Z3618⟩,⟨(R Z1056 u69 69),(R u108 Z1843 108),Z2784,Z3833⟩,⟨(R (R Z1319 u89 89) u122 122),Z2117,Z2910,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4065,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1372 u89 89) u123 123),(R Z2196 u59 59),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z619,Z4143,Z619,Z619⟩,Z1528,(R Z2429 u127 127),Z3437⟩,⟨Z907,Z1725,Z2653,Z3716⟩,⟨Z1132,(R u70 Z1949 70),(R u63 Z2814 63),Z3883⟩⟩,⟨⟨⟨Z454,Z4083,Z454,Z454⟩,Z1404,(R u124 (R u108 Z2269 108) 124),(R u125 Z3187 125)⟩,⟨(R u7 Z700 7),Z1565,Z2470,Z3517⟩,⟨Z958,(R (R Z1769 u3 3) u33 33),Z2683,Z3761⟩,⟨(R (R Z1187 u8 8) u22 22),(R u71 Z1994 71),(R Z2854 u127 127),(R u2 Z3927 2)⟩⟩,⟨⟨⟨Z510,Z4103,Z510,Z510⟩,(R u124 Z1421 124),Z2332,Z3305⟩,⟨Z758,(R Z1610 u64 64),(R (R Z2566 u18 18) u34 34),Z3578⟩,⟨Z1001,(R (R (R Z1823 u4 4) u34 34) u44 44),(R u125 Z2728 125),Z3801⟩,⟨(R (R Z1290 u10 10) u18 18),Z2040,Z2887,Z4027⟩⟩,⟨⟨⟨(R u108 Z557 108),Z4123,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1485,Z2384,Z3339⟩,⟨(R u65 Z830 65),Z1629,(R Z2618 u59 59),Z3647⟩,⟨(R u70 Z1091 70),(R (R Z1876 u5 5) u38 38),Z2791,Z3840⟩,⟨Z1328,(R (R (R Z2141 u10 10) u34 34) u44 44),(R u57 Z2918 57),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4069,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1376,Z2214,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z664 70),Z4149,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1532,Z2435,Z3446⟩,⟨Z928,Z1736,Z2660,Z3722⟩,⟨(R u71 Z1146 71),Z1958,Z2819,(R u2 Z3903 2)⟩⟩,⟨⟨⟨Z466,Z4088,Z466,Z466⟩,(R u124 Z1408 124),Z2280,Z3199⟩,⟨(R u71 Z714 71),(R Z1582 u127 127),(R u108 Z2474 108),Z3545⟩,⟨(R Z976 u4 4),Z1780,(R u124 Z2688 124),Z3775⟩,⟨Z1198,(R u71 Z2002 71),Z2860,Z4015⟩⟩,⟨⟨⟨Z519,Z4107,Z519,Z519⟩,Z1430,Z2357,(R u124 Z3309 124)⟩,⟨Z766,Z1614,Z2583,Z3593⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z1828,Z2753,Z3824⟩,⟨(R (R Z1294 u10 10) u18 18),(R Z2059 u72 72),Z2895,Z4033⟩⟩,⟨⟨⟨(R u108 Z569 108),Z4127,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1508,(R u63 Z2392 63),Z3385⟩,⟨Z876,Z1635,Z2627,Z3656⟩,⟨(R u70 Z1100 70),Z1886,Z2796,Z3866⟩,⟨Z1339,(R u108 Z2156 108),(R (R (R u57 Z2929 57) u59 59) u61 61),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z4073,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1381,(R u124 (R u108 Z2255 108) 124),Z3176⟩,⟨⟨(R u70 Z674 70),Z4156,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u63 Z1541 63),Z2450,Z3501⟩,⟨Z937,(R Z1744 u66 66),(R u124 Z2675 124),Z3737⟩,⟨(R u71 Z1153 71),(R u7 Z1971 7),Z2833,(R u2 Z3911 2)⟩⟩,⟨⟨⟨Z474,Z4093,Z474,Z474⟩,Z1413,(R Z2297 u61 61),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u71 Z723 71),Z1587,(R u57 Z2490 57),Z3566⟩,⟨Z981,(R Z1794 u67 67),Z2696,Z3782⟩,⟨Z1207,Z2011,Z2866,Z4019⟩⟩,⟨⟨⟨(R Z525 u67 67),Z4113,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1442,Z2369,Z3320⟩,⟨Z777,Z1618,(R (R Z2591 u113 113) u122 122),Z3614⟩,⟨(R Z1051 u69 69),(R u108 Z1836 108),Z2764,Z3828⟩,⟨Z1309,(R Z2063 u72 72),Z2906,Z4037⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z4133,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,Z1513,(R u63 Z2399 63),Z3422⟩,⟨Z889,Z1639,(R (R Z2642 u113 113) u123 123),Z3670⟩,⟨(R u7 Z1113 7),(R Z1901 u69 69),Z2803,Z3875⟩,⟨(R Z1347 u59 59),Z2170,(R u57 Z2954 57),Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
