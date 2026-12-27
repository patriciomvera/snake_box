import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 139652339056726) (lf 58827831861283) (lf 58827831861283)) (lf 5570601027) (lf 13134568224772871192612)) (node (node (lf 30238650343447) (lf 3195205) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 99135754491495030974873608) (lf 136905372803273)) (node (node (lf 14832345243) (lf 3539321) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 16040714443) (lf 69826438324327)) (node (node (lf 99517413499043) (lf 109963377180726) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 52233044189211) (lf 2072797))) (node (node (node (lf 630813) (lf 3326245) (lf 630813) (lf 630813)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (lf 11953868503918762827842) (lf 13208364209916567142438)) (node (node (lf 963857191877664914) (lf 3424597) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959840787) (lf 50033081278531) (lf 13355938164705535279146)) (node (node (lf 6375858207) (lf 92369177608216) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 5704933443) (lf 140203773452463)) (node (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 68725718605909) (lf 17114587327))) (node (node (node (lf 3422724115) (lf 3260721) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 138554572243056) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 66528037642343)) (node (node (lf 720660063086346376) (lf 3457381) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163456660) (lf 7315497035) (lf 68727060930637)) (node (node (lf 1297054836638056472) (lf 100066832859176) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1531963) (lf 12544200348022960848916) (lf 16175177937)) (node (node (lf 127005875364007) (lf 128655746220096) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372703) (lf 1826911) (lf 139654621692096))) (node (node (node (lf 10182981046451145187346) (lf 3391803) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040583343) (lf 118211393151171) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 3408241) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 1695823) (lf 139104396091597)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 14899929238) (lf 2089195)) (node (node (lf 89464347826477860678565896) (lf 119860995244116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238511067168) (lf 6913040483) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 128657491050586) (lf 102816082665643) (lf 102816082665643)) (lf 97322144410151951708749891) (lf 128108474179749)) (node (node (lf 10256777031044749778962) (lf 3211591) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132504104607913) (lf 114912455614601) (lf 9150666052579048063176)) (node (node (lf 12684861589) (lf 3391869) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 125905692598437) (lf 1490998) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472885) (lf 52232909905947) (lf 2089087))) (node (node (node (lf 1679517) (lf 3309863) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 138553766936676) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 128108608413863)) (node (node (lf 18143619768341) (lf 3359067) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 12175328513094859710530) (lf 62129722712165)) (node (node (lf 12819112095) (lf 105563317338136) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 5839151123) (lf 9372022478413690945710)) (node (node (lf 10846928735012546469922) (lf 128655343566906) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823350956063) (lf 68725718556701) (lf 17114833089))) (node (node (node (lf 5570256915) (lf 3375413) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 139654889193596) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 828750302635262088) (lf 3424615) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947558) (lf 6241755205) (lf 110016382146554406048989228)) (node (node (lf 105563922088092) (lf 116559507521576) (lf 105563922088092) (lf 105563922088092)) (lf 11584834534455804051498) (lf 14295793812) (lf 811091)) (node (node (lf 1035927981531660455) (lf 139650862661696) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 105015911309471) (lf 69825364451407) (lf 3195139))) (node (node (node (lf 99516339626131) (lf 3162431) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 963883583378350274) (lf 136905372803303)) (node (node (lf 2214830107) (lf 3359091) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 5302214727) (lf 9298240007368016167116)) (node (node (lf 29139809902627) (lf 117659824472116) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 5839167561) (lf 1925307)) (node (node (lf 101716705222823) (lf 128657088397396) (lf 101716705222823) (lf 101716705222823)) (lf 12953575613) (lf 7181492323) (lf 3244301)))) (node (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 139652607492186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 129757741613220)) (node (node (lf 100615985504407) (lf 3162443) (lf 100615985504407) (lf 100615985504407)) (lf 1080969475564863656) (lf 128106595131529) (lf 9150666052579047833768)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 106115288719541) (lf 1513254010252525640) (lf 140203907735783)) (node (node (lf 1026915284316102818) (lf 131953610063926) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808194401632412) (lf 12765570287405265141786) (lf 210015244501054))) (node (node (node (lf 647215) (lf 3457321) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 127558852591782)) (node (node (lf 88520954929301) (lf 3342685) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 129206509461699) (lf 68726792478821)) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 100616656707747) (lf 139650460008506) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 139103053766869) (lf 16980582641))) (node (node (node (lf 84672462880915) (lf 3522869) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 12027664488512367419458) (lf 62129454227497)) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579116744491030) (lf 13758980293) (lf 132507057873101)) (node (node (lf 2885984291) (lf 125355600674856) (lf 2885984291) (lf 2885984291)) (lf 11584834533905444192282) (lf 6376054855) (lf 2039929)) (node (node (lf 31338833174565) (lf 125357748158536) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751548574) (lf 12913148743045081579550) (lf 3293443))) (node (node (node (lf 117108525703317) (lf 3375425) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 1646665) (lf 136904835915945)) (node (node (lf 4093911069) (lf 3539315) (lf 4093911069) (lf 4093911069)) (lf 35737953558553) (lf 7449862223) (lf 1957999)) (node (node (lf 55528894308389) (lf 126455917625396) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 5839069209) (lf 68726792364093)) (node (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (lf 12953559225) (lf 7181459491) (lf 3162383)))) (node (node (node (node (lf 11275534473) (lf 3178789) (lf 11275534473) (lf 11275534473)) (node (lf 1417261) (lf 1966192) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 61029808365607)) (node (node (lf 118208171532435) (lf 3178833) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 1044945627757707400) (lf 59930565173291)) (node (node (lf 4228112411) (lf 3441023) (lf 4228112411) (lf 4228112411)) (lf 106115288719529) (lf 114912791199944) (lf 140203907735727)) (node (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 14967070875) (lf 2089199))) (node (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 136355146301546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026932878649893058) (lf 62129454243941)) (node (node (lf 101715094462601) (lf 3260771) (lf 101715094462601) (lf 101715094462601)) (lf 103366442524836) (lf 1053962173398221003) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 136349643374616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084382990303170461848) (lf 46734814781461) (lf 16175194345)) (node (node (lf 127005875314855) (lf 119859653066816) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 1135028616763703500) (lf 139654890193136))) (node (node (node (lf 46732801122323) (lf 3473719) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 127007083520195) (lf 66528037642313)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 15906513101) (lf 130307900350637)) (node (node (lf 3422871587) (lf 136350717116456) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 47834326425623) (lf 2089213)) (node (node (lf 89464347826477860678582308) (lf 136352864600136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1581121) (lf 140202699579551) (lf 3482023))) (node (node (node (lf 954848893111279762) (lf 3522881) (lf 954848893111279762) (lf 954848893111279762)) (lf 11216124835161333678124) (lf 44535120453641) (lf 132506789388457)) (node (node (lf 6241624093) (lf 3424633) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 14966989007) (lf 62129856897103)) (node (node (lf 10773348927599370608674) (lf 138550545711156) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 106115557187757) (lf 8120868889) (lf 1711436585126035516)) (node (node (lf 8560118009301034123400) (lf 128657222615126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 59930162520101) (lf 3293455))))) (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 10994520702001000833058) (lf 1785946) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 13134568226422339960868)) (node (node (lf 47832447000599) (lf 3227973) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 114912455614661) (lf 136905372803241)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 14966972615) (lf 61030076833839)) (node (node (lf 125905692565667) (lf 116560447045686) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 51133398278171) (lf 2072765))) (node (node (node (lf 630829) (lf 3162407) (lf 630829) (lf 630829)) (node (lf 4094042157) (lf 128658162139236) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 13208364209366475784230)) (node (node (lf 963870386419859607) (lf 3359063) (lf 963870386419859607) (lf 963870386419859607)) (lf 92484965266054652776169490) (lf 58829979639883) (lf 13355938164155175485482)) (node (node (lf 86441664369572614550798358) (lf 98966247473176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297241) (lf 5704933395) (lf 9372026984762366017742)) (node (node (lf 56628540153895) (lf 1523770) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 68725718605901) (lf 17114718431))) (node (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 139654083887216) (lf 3154468903) (lf 3154468903)) (lf 43435608825923) (lf 62129454243913)) (node (node (lf 828750302635278484) (lf 3539301) (lf 828750302635278484) (lf 828750302635278484)) (lf 1499191) (lf 5436448837) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 102265856147496) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399019) (lf 121510330671253) (lf 16175177905)) (node (node (lf 819750800968704162) (lf 131954281152576) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200686117047) (lf 52232909938767) (lf 138555110064320))) (node (node (node (lf 86321931657363) (lf 3440955) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 127007486173379) (lf 136904835916005)) (node (node (lf 837756402579759250) (lf 3441009) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 5436465223) (lf 139104396091565)) (node (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 14430027926) (lf 2089179)) (node (node (lf 97318121824421) (lf 1736788) (lf 97318121824421) (lf 97318121824421)) (lf 11806208974138999439392) (lf 7181475939) (lf 3260681)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 131956025983066) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 129757943210180)) (node (node (lf 87421443301523) (lf 3227975) (lf 87421443301523) (lf 87421443301523)) (lf 864788446912544936) (lf 128106595147913) (lf 9150666052579048063144)) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 1712209) (lf 69826438291503)) (node (node (lf 125906229469349) (lf 125356540198966) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 12765570287955625001034) (lf 69826438225983))) (node (node (node (lf 1679533) (lf 3375401) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 139653278580836) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 131407143297191)) (node (node (lf 1677910037) (lf 3391835) (lf 1677910037) (lf 1677910037)) (lf 11363464596172608782372) (lf 113813212455107) (lf 68727060930667)) (node (node (lf 14966595743) (lf 116558433779736) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 6107586627) (lf 1974385)) (node (node (lf 10847144907794660253730) (lf 131953878499386) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823216705591) (lf 12839352759550854397980) (lf 17114800369))) (node (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 7315497029) (lf 110016824881924623630434348)) (node (node (lf 105563922088088) (lf 117659019165736) (lf 105563922088088) (lf 105563922088088)) (lf 11584834534455804051482) (lf 120960574849172) (lf 811059)) (node (node (lf 1035927981531652258) (lf 116561655005256) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 140200551833775) (lf 69825364451359) (lf 3219847))) (node (node (node (lf 117108525670547) (lf 3277119) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 1035941177416278210) (lf 132506789404873)) (node (node (lf 1946378261) (lf 3391859) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 7449731147) (lf 9298240007368016167084)) (node (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 8120885333) (lf 1794235)) (node (node (lf 101716168335497) (lf 131955623329876) (lf 101716168335497) (lf 101716168335497)) (lf 12953575609) (lf 6913024067) (lf 3260685)))) (node (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 1867876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 118208171548823) (lf 3195211) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 1044949476249747652) (lf 9150666052578913616040)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 114912858317001) (lf 132507192058063)) (node (node (lf 1026919682362613922) (lf 136351656640566) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298010295745849426076) (lf 14967087323) (lf 1720444884026638398))) (node (node (node (lf 148439304618014) (lf 3162411) (lf 148439304618014) (lf 148439304618014)) (node (lf 12684992677) (lf 138553901154406) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 1071984270166769830)) (node (node (lf 84122774184073) (lf 3318163) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608667668) (lf 129207314768067) (lf 59930565189709)) (node (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 5704933397) (lf 13577312605488242360368)) (node (node (lf 127004935774371) (lf 109964048269376) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 121510733455517) (lf 16980582593))) (node (node (node (lf 1220629) (lf 3359031) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 12027736550504854519879) (lf 66527500738633)) (node (node (lf 10404224882845128286226) (lf 3441003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091751) (lf 14832738507) (lf 132507057873069)) (node (node (lf 3422855203) (lf 126455112319016) (lf 3422855203) (lf 3422855203)) (lf 12685107371) (lf 6376054807) (lf 206716307046456)) (node (node (lf 57727112241189) (lf 126457259802696) (lf 57727112241189) (lf 57727112241189)) (lf 9371810785588751483038) (lf 122610245099727) (lf 3350935))) (node (node (node (lf 117110136316053) (lf 3408193) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 6241394717) (lf 3252619) (lf 6241394717) (lf 6241394717)) (lf 66524816023607) (lf 100949364644900102929465414) (lf 62129856929895)) (node (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 8120885273) (lf 208915598770268)) (node (node (lf 6789194545579406164104) (lf 1753174) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953559217) (lf 106993846205060452603936802) (lf 3211535)))) (node (node (node (node (lf 13423018121) (lf 3195173) (lf 13423018121) (lf 13423018121)) (node (lf 3020251173) (lf 2031736) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 13208364209916567371846)) (node (node (lf 118209782145171) (lf 3244369) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 1044949476249747592) (lf 61030076801067)) (node (node (lf 6375596059) (lf 3473791) (lf 6375596059) (lf 6375596059)) (lf 106115288719513) (lf 131955422773452) (lf 140203773485287)) (node (node (lf 30239321546787) (lf 109963645616186) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 999920078253801626) (lf 2089183))) (node (node (node (lf 13825851550) (lf 3309867) (lf 13825851550) (lf 13825851550)) (node (lf 3288719403) (lf 138554169589866) (lf 3288719403) (lf 3288719403)) (lf 1026937276696404162) (lf 66527500755045)) (node (node (lf 88520954912905) (lf 3375461) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524820) (lf 1679437) (lf 68727060930661)) (node (node (lf 35736342749213) (lf 138548666662936) (lf 35736342749213) (lf 35736342749213)) (lf 9150449853405433594024) (lf 6241820741) (lf 16175194321)) (node (node (lf 100617059360931) (lf 1572928) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 1135028616763703452) (lf 1144052860462170304))) (node (node (node (lf 29139004497941) (lf 3522871) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 118211393167559) (lf 66528037642281)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 14832738501) (lf 139104396091621)) (node (node (lf 6644129827) (lf 138549740404776) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 12617996332616565440534) (lf 2072811)) (node (node (lf 89464347790445215167578120) (lf 138551887888456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738222010417) (lf 1004422578034032798) (lf 3547567))) (node (node (node (lf 954862087519248530) (lf 3547567) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783085) (lf 4899528713) (lf 136904835899593)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 16040730831) (lf 62129856897071)) (node (node (lf 95119098552483) (lf 139650057355316) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 8120770585) (lf 1711436585126035516)) (node (node (lf 8560118009301034107016) (lf 131955757547606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 13134568226422340206660) (lf 3326223))))) (node (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 10994736874783114616866) (lf 125358956118106) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 130307766132933)) (node (node (lf 47832446984211) (lf 3342661) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 16040714439) (lf 69826438324303)) (node (node (lf 125906229436579) (lf 117659958689846) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138605) (lf 51133398212635) (lf 16980484317))) (node (node (node (lf 147339658756124) (lf 3211559) (lf 147339658756124) (lf 147339658756124)) (node (lf 7315267629) (lf 131956697071716) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 131407277777095)) (node (node (lf 963870386419851410) (lf 3408215) (lf 963870386419851410) (lf 963870386419851410)) (lf 1482805) (lf 58829979607107) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 100065759117336) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 6107619411) (lf 9372026984762366017710)) (node (node (lf 56628540137507) (lf 125356808634426) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 68725718605853) (lf 17114833145))) (node (node (node (lf 1812127763) (lf 3326257) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 138555109113976) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 62129454243881)) (node (node (lf 828746454143238280) (lf 3359079) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638441930791) (lf 6241787981) (lf 68726792429645)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 33539064487979) (lf 14765695172) (lf 16175145137)) (node (node (lf 1035923583082487970) (lf 136352327729216) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200686117039) (lf 69825364451415) (lf 3162371))) (node (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 127008023044291) (lf 128108608659657)) (node (node (lf 981871590655615122) (lf 3457393) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 6376005711) (lf 139104127590605)) (node (node (lf 93469629776035) (lf 109963242962996) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 122060220711062) (lf 2089147)) (node (node (lf 101716168335525) (lf 125358553464916) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 6778806339) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 136354072559706) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 129757943210148)) (node (node (lf 100615582834835) (lf 3342663) (lf 100615582834835) (lf 100615582834835)) (lf 1080961229026328744) (lf 128107132035269) (lf 8855486620552901755048)) (node (node (lf 14832607389) (lf 3441021) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 62127843434569) (lf 110620845065368920025317422)) (node (node (lf 125906229502117) (lf 126456051843126) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 12765570287955625000986) (lf 210015244632158))) (node (node (node (lf 13691617436) (lf 3408169) (lf 13691617436) (lf 13691617436)) (node (lf 11879686315) (lf 128658296356966) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 130857454854342)) (node (node (lf 2214797333) (lf 3178845) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782356) (lf 120410416455883) (lf 62129722712141)) (node (node (lf 10671579287) (lf 117657945423896) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 6107586579) (lf 13577312605488510992464)) (node (node (lf 10847144912193109418018) (lf 136351925076026) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823216705583) (lf 12839492372788570325020) (lf 17114800321))) (node (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 56630687883331) (lf 66528037642341)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 7315628109) (lf 110016824868412175078228012)) (node (node (lf 105563922071704) (lf 119858042454056) (lf 105563922071704) (lf 105563922071704)) (lf 11584834534455803985946) (lf 120960574849172) (lf 679987)) (node (node (lf 1384489) (lf 117661166649416) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 69825364418639) (lf 3227907))) (node (node (node (lf 117110136283283) (lf 3309887) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 1035945575865450695) (lf 132506789404841)) (node (node (lf 6241361947) (lf 3424627) (lf 6241361947) (lf 6241361947)) (lf 66524279136309) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 29140078370853) (lf 1474612) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 5839167513) (lf 1144052859522465978)) (node (node (lf 128105521160359) (lf 136353669906516) (lf 128105521160359) (lf 128105521160359)) (lf 12953575601) (lf 6913024035) (lf 3293453)))) (node (node (node (node (lf 145140366901257) (lf 3277089) (lf 145140366901257) (lf 145140366901257)) (node (lf 1053944578930204834) (lf 1884262) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530236715075) (lf 1892455)) (node (node (lf 118209782161559) (lf 3342667) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 936859236700815496) (lf 1925227)) (node (node (lf 4228128799) (lf 3383707) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 1026919682631049378) (lf 138550679928886) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808193998979228) (lf 14832853195) (lf 1720444884026638398))) (node (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 139653412798566) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 130857387475110)) (node (node (lf 101715094462613) (lf 3342687) (lf 101715094462613) (lf 101715094462613)) (lf 101716973625493) (lf 981897982156300482) (lf 59930565189677)) (node (node (lf 14966579351) (lf 128653061865496) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 51132995625029) (lf 13577312604388730732592)) (node (node (lf 100617059377319) (lf 116561118134336) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 139103053717709) (lf 16980517057))) (node (node (node (lf 29138736029715) (lf 3408183) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 113812943986883) (lf 66527500738601)) (node (node (lf 10404368998033204142098) (lf 3457387) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091735) (lf 14027432133) (lf 139104127639781)) (node (node (lf 6644080675) (lf 128654135607336) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 52232641470535) (lf 16712016057)) (node (node (lf 31339370061863) (lf 128656283091016) (lf 31339370061863) (lf 31339370061863)) (lf 9371810785588483047582) (lf 122610245099679) (lf 3416479))) (node (node (node (lf 117110136348821) (lf 3440961) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681343016) (lf 4899528773) (lf 136905372803301)) (node (node (lf 4093878293) (lf 3375481) (lf 4093878293) (lf 4093878293)) (lf 31339772715033) (lf 14027448523) (lf 69826572574827)) (node (node (lf 10773132750418941878306) (lf 131953475846196) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 95509714830349899919622172) (lf 8120868937) (lf 208915598770236)) (node (node (lf 8560081976655523119240) (lf 125358687682646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953559201) (lf 1876069) (lf 3244303)))) (node (node (node (node (lf 13423149193) (lf 3227941) (lf 13423149193) (lf 13423149193)) (node (lf 4094009387) (lf 2064508) (lf 4094009387) (lf 4094009387)) (lf 55531042054213) (lf 13208364209916567371814)) (node (node (lf 118209782210711) (lf 3342673) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 1044949476249731208) (lf 13355938164705535475786)) (node (node (lf 4228112407) (lf 3506559) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 5839167571) (lf 131407411994831)) (node (node (lf 56627600613411) (lf 116560715481146) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 1810525) (lf 2089151))) (node (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 139653681234026) (lf 3288719399) (lf 3288719399)) (lf 1026937276964839618) (lf 57731273498697)) (node (node (lf 101715094446217) (lf 3391845) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 5167996997) (lf 62129722662989)) (node (node (lf 35736342749209) (lf 139648178307096) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433495704) (lf 6241820693) (lf 16175194289)) (node (node (lf 127005338427555) (lf 125357211287616) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 1135028616763637916) (lf 139654890193088))) (node (node (node (lf 46732801155093) (lf 3211577) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 127007486189767) (lf 62129453998121)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168982) (lf 15906480325) (lf 132507057823949)) (node (node (lf 87650737709102135901454371) (lf 139649252048936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 122609976533143) (lf 2072795)) (node (node (lf 89464347826474012186542088) (lf 139651399532616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779568176) (lf 1144036915530023070) (lf 3383707))) (node (node (node (lf 1237015) (lf 3490115) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 5436416069) (lf 136904835899561)) (node (node (lf 10537361557) (lf 3473785) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 13893198023) (lf 69826572574799)) (node (node (lf 99517145063587) (lf 102266795671606) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 13134568226422340206628) (lf 3178773))))) (node (node (node (node (node (lf 141841429446674) (lf 3162395) (lf 141841429446674) (lf 141841429446674)) (node (lf 96218878664867) (lf 126458467762266) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 130307766132901)) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 110514274869385) (lf 136904835670185)) (node (node (lf 14832378013) (lf 3375485) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 16040845519) (lf 69826438324271)) (node (node (lf 99517413531813) (lf 119858981978166) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 52232909905995) (lf 16980353213))) (node (node (node (lf 1417373) (lf 3227943) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 131407277777063)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (lf 31339638579237) (lf 12175256455500821782594) (lf 1941613)) (node (node (lf 10805829783) (lf 102264782405656) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 5839151171) (lf 9372026984762365821102)) (node (node (lf 56628540203047) (lf 126456320278586) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 68725718556749) (lf 17114833137))) (node (node (node (lf 5570224147) (lf 3195187) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 828750302635278472) (lf 3408231) (lf 828750302635278472) (lf 828750302635278472)) (lf 93694038668630720082395158) (lf 7315529805) (lf 68726792429613)) (node (node (lf 88521290514584) (lf 109962437656616) (lf 88521290514584) (lf 88521290514584)) (lf 34638576115755) (lf 14765695124) (lf 8892402629997261095088)) (node (node (lf 1035927981128999074) (lf 138551351017536) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 105015911309487) (lf 52232909938719) (lf 3187075))) (node (node (node (lf 117108257235091) (lf 3309885) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 7449747535) (lf 139104127590573)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 122060220711062) (lf 1925339)) (node (node (lf 128104447402149) (lf 126458065109076) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 6778806307) (lf 3195149)))) (node (node (node (node (lf 13020446866) (lf 3490079) (lf 13020446866) (lf 13020446866)) (node (lf 837765199746654370) (lf 138553095848026) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 127558718357668)) (node (node (lf 118207768879251) (lf 3424585) (lf 118207768879251) (lf 118207768879251)) (lf 1080969475564880044) (lf 114912455598217) (lf 9150634525732254580904)) (node (node (lf 8117414157133615939732) (lf 3473789) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94300641436780481776779288) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 810742502202319010) (lf 128655075131446) (lf 810742502202319010) (lf 810742502202319010)) (lf 7084401006900703232156) (lf 12765561280206010400794) (lf 210015244632126))) (node (node (node (lf 385055) (lf 3424553) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 131956831289446) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 130857454854310)) (node (node (lf 3825410069) (lf 3277149) (lf 3825410069) (lf 3825410069)) (lf 11363446580124630417428) (lf 129206375243971) (lf 62129722712109)) (node (node (lf 12819095707) (lf 1245208) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 102157552558725185994768402) (lf 13577312605488510992432)) (node (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 121510733455565) (lf 17114734785))) (node (node (node (lf 10403111059) (lf 3473717) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 56630687948871) (lf 62129454227529)) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835849238) (lf 14027432139) (lf 132507057873125)) (node (node (lf 2617548835) (lf 1376296) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 1761367) (lf 203416228479026)) (node (node (lf 26940786663461) (lf 1638472) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751548590) (lf 69825364418591) (lf 3260675))) (node (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 1035945575865442498) (lf 136904835915977)) (node (node (lf 2214830101) (lf 3473779) (lf 2214830101) (lf 2214830101)) (lf 35737953558569) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 125356405981236) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 8120885321) (lf 2072701)) (node (node (lf 128104447402121) (lf 138552693194836) (lf 128104447402121) (lf 128104447402121)) (lf 12953575585) (lf 7181459523) (lf 3326221)))) (node (node (node (node (lf 110512261243017) (lf 3457315) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944579064422562) (lf 1917034) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505150531) (lf 61029942616103)) (node (node (lf 100615985488019) (lf 3457359) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 8560226109437932765320) (lf 61030211084331)) (node (node (lf 6375612447) (lf 3408255) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 132505178579145) (lf 140203907735759)) (node (node (lf 1026919682631073957) (lf 139650191573046) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1564735) (lf 14967070923) (lf 1720444884026638398))) (node (node (node (lf 1695903) (lf 3244331) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 131957099724906) (lf 15906349229) (lf 15906349229)) (lf 954875284611965122) (lf 1908841)) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (lf 103915996881045) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 14966841503) (lf 131951596797976) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 51132995624981) (lf 16175194349)) (node (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856825886) (lf 139103053717661) (lf 16712081601))) (node (node (node (lf 29139004465171) (lf 3424567) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 118210990497987) (lf 57731139051561)) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (lf 101717107859607) (lf 14832771277) (lf 130307900350669)) (node (node (lf 2886000675) (lf 131952670539816) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 52232641470487) (lf 16712007864)) (node (node (lf 31339370061861) (lf 131954818023496) (lf 31339370061861) (lf 31339370061861)) (lf 9371806279240076607646) (lf 140202699579599) (lf 3449251))) (node (node (node (lf 810733705035423890) (lf 3473729) (lf 810733705035423890) (lf 810733705035423890)) (lf 11216124826914795126824) (lf 5436416071) (lf 132506789388489)) (node (node (lf 6241361941) (lf 3408249) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 14027448519) (lf 69826572574823)) (node (node (lf 10773348923201055662114) (lf 136351522422836) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557187765) (lf 5704851481) (lf 208915598639164)) (node (node (lf 8560118005452542083208) (lf 126458199326806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953460897) (lf 57731139264549) (lf 3260687)))) (node (node (node (node (lf 368669) (lf 3309861) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 2080894) (lf 7315234859) (lf 7315234859)) (lf 55531042086981) (lf 13208337187768711561254)) (node (node (lf 819742003801809042) (lf 3277139) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691405331) (lf 58829979623499) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 3539327) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 6107603027) (lf 140203773452495)) (node (node (lf 30239724216359) (lf 117660227125306) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 51133398294605) (lf 17114718431))) (node (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (lf 1026937276964864197) (lf 57731273498665)) (node (node (lf 6789122479188201341064) (lf 3424613) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366241058964) (lf 6241755211) (lf 62129722662957)) (node (node (lf 35736342732825) (lf 98967321215016) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405299277976) (lf 51132995510293) (lf 16175177961)) (node (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372719) (lf 1135028616360984732) (lf 139654890127552))) (node (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 127008023060679) (lf 66527500509225)) (node (node (lf 102815008776339) (lf 3375473) (lf 102815008776339) (lf 102815008776339)) (lf 101167352037526) (lf 15906611405) (lf 132507057823917)) (node (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 14899929286) (lf 2072763)) (node (node (lf 89464347826477860678582280) (lf 117661971955796) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568160) (lf 1144036915261587614) (lf 3178761))) (node (node (node (lf 30238247673875) (lf 3178821) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 5436416009) (lf 128108474212521)) (node (node (lf 12684861595) (lf 3506553) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 14966972619) (lf 69826572574767)) (node (node (lf 125905424130211) (lf 105565330604086) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665309) (lf 52233044189259) (lf 2072813)) (node (node (lf 58827831894059) (lf 138552827412566) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 13134550210374361710628) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ae1398734917f17ec53588be983f18e42fd48a191f6228260ec8fb117d3046608891a98370e94609c29316fe0b9c6094c198cea1d5a60bc6bb16362f843b9488f91f6223a60ac5e90e022ef2609c90d10ae0b2a42dc87b10b53046465861a981f1d443dc4c0d8882157a605cad50f19302631c8b1b176e1e42603cbb70f1930164188aed0ea5300e1cb82da9803198c3174bff95aa1d4a5fec04f0ac1239647388e497f719943714bf98cee1b8a5fbc18b0cce183a5fac39f0f1d2fce3548bf18bc617f25f7c74b05911fd63fa803297db19843054beb8d561dca5f4c8f714c52f9e353860c97cb0d843bb4be38dee1e3247cca5f0d7623e25c9c5e117252f86560890697bf244456f82aa9227244c5eec91511bd2f6e03980c897b32d3c3bb4bd7969e1e325eac8f90ea52f4e18e87be97a3025419180c6979f1bcc5e6c5e90c352b2603e8ac897970a4c1554bc980a62a425e3c06d057d2f1619d807306792f0e0b88abc9783073c3974bbf88be19bc24d4bbd834618723eac1a30e9e18743ea88ea97770e945a682c91773246442bc8fb10ad2ede48c8bb591f623225d9c0950636031a5d8c095018d2ebe0b882b2975b09cc0ef4bab84e61cba5d4c6f50f191f9601284a711221f925d3caa30bf92e960df8634974706fc3184879923e0f7c3edc7db10f12e86380861a94d329a445f4b9f862e0ae25cec7010c392e6e20d85fa9733020c5cbc39905952e5635887749727068c30f4b91950e0b2a5c7c5e30d5219342fd47c9920a1f223f3c7e700652e3614982ca97171ac453d4b898e022d4a5c3c05b05592e161ac83de97070bfc14a835905552e063f2802491f329ac47c47c7883a17ea3e2c7c70f892dfe1b5877691bb0174156470d80661c343fc88b311b92df6252849f15151e4e1cf87929123240c4484b7b881a134421e4b7982be0b5c15e47dd8eee241c3ee891314fd2dde0dc81f896eb136426a860a96e71c540de862e96e30c6416d4b5588ce2d525b7c0d90b352db626d843696d711945b3862d0ace1c543898b69813a00ea5b3c00d08ca18b45b2c6310e2a070a5b1c4db08792d7e5af8b63128e19444e84b638cba193c4a84b5f96be28925b0c293052a25f43b2899696bf275c32b8956919f233c4e9865712a5233e31e863f128d1dee3bd89070fba233c474869d0b0e1d3a5aec38905752d6e22e862c967b19ac317485190a22cf43a94b59835e07da5abc1b105bd2d56389862c96a70e943c7479791761bdc3ee89130f2d2d463b98b4f95a6241a5a6c3a50f21229e47d88a6914724544514b4b865e1d5a5a4c27303c12d1e56088ba968b1a0c3df4b4380660ed4435c7f711b621aa5a0c18b0cf2183259fc44b0c35139e27284e6967b1f6c4804b3b86ee0ae23fdc8b50fa700cc3e987fa96730d841a54b37881611aa59ac7090f192cce14982ae96630c5c3ab4b2f8dba00b2417c8fb105d2cb63c88b2b95a622ea594c13704ba0f4a593c36b05662c9658e877696471d043094b21917617fa371c4330c151b8637086e2963f0f0c5714b1d94d2213258dc6f71633178430d4b178bc2187a58ac5e10dee18e430e4b1387720b72588c1b90c5d20b645e882c961f117c3164b0d84ba00ea273c4e70f19212e485884a917b242c45e46e38dc600b2415ca8510552c2e53186f715ad2c26219860e960f1c043114b05885e1512429c853122a21c23ebc7d711f1201e481880696071a1c56d4b018f2213c43c747f3806603543f98809920a202257fc6bb0c722af257ec4ab08212bee56a879095f323f4465861c95ef10d40164af5862e0b72418c35b0eed1f663ec883095e71b9c0164af182c20842577c77715db23dc575c90b12112ba60af8ae787d20ae2572ca8510911f563ea88c695c70c4416e4ae18baa159a56fc7db10a12b7647b890b10960aba56dc32d0ead2b66460884e95af1e3c56ac8f515a724544894ad1958223d2567c8f911f6238a413c8f3104d2b361a4885f8fba217a565c45f0ac52b262208562911723cc4454aa19542212a563c31705bd2b1622f866f0c6120e640688db10712b0e14a836105552b0648a88c4957f10742ff4abd8bc217f255dc38500592ae6149891312321f743eb884910e2215c15683df01520b2a55bc60f0c1a137436f802c956b183c30684dd086d2aa62828aa895671c84282803a9563178c354869e955f178c358869c955b241c555c915119d2aa6130803a954f178c3514aa58de62852551c8bd1543242c47b4a9f925e01744b648cb91ce232a54ec1670c212a6e2b489ce91831f644604a9981060b2a54bc1a305912a562af8a4c95271844305867d031d2a462098548951f115c2b147e78fe61f2e01287cb0fcd2a36379861c8f8b1f140034a8b800e00943e289030fc92a261648a8791ea2a1648a8852950719342fe4a818852151253fc3ab0f1d29f635d8a7b86d61dd253cc45f0abd29de17f89ba94eb10744e74a738bae2932538c1a5034e29be00380330f9224143f94a6d8fe600ca535c77314d31f5c4864a67863e031a532c0950ac5298e320875294c306e43184a5f8c9a1d4a52ec433139d296e039854894b30bfc4bf4a5792fe2956184894094a727cc2b789ce94a30bb41798962949f293c5138a310c7228fa527ca4f144219045124a4f8c7619345174a4d9436278c525c56b13e5) (ReplayFast.packedGroup 6 0x1e4269ec51d140134ee4e48399132d34e63fb88bb0bf92016233803a8497090412581d88807100c43240898596320440280889a6f1bdc4df483981aa20e41024d358a3a1fe2699c29506be017c1564d318d3e13043514d2f901220d4102834f007e0352696c6610c1934ae2f186b30d3d21460b8865510a23092694c1710c05349e42682ad1a4b014c2a34d2388be19ac690c70f0c59347e37a8a7e9a3b198c33a8d1b942a1bdc50c4d19860633e614a8cf88a730abc3a485390bfd345e37b8a7e9a2b170403e85609a2714b43e646cb8d96009446c4d11812a2b2a687c65f13a1340e3068d031375343604a85609a1717bc684c52b10c9057646582950bd22194296852b1a0e187438187f50f9a08040b4815c9a0f06840ce8a6e9a0b0d641564d0382ce2e0a605cc0b0ea5340653c8acb161e141c09a85dc99ff183c3058235031d14665ba851899fb0c6c67dc09505b933e61ae8cf782da0aaa448c891170133d654d89e299e71f6c48f4cf18cea1832677c27305f60f72676c3ab059533ae48b878c99d314142344ce78cc618b2672c42d0821338e27b851899c30ebc1d687e699bf03445454cdd90021fa266dc27310a5336614a886499a7334c0694805900a1fd266bc865122d33562f0886499a720245364cd199a20c2417f893e99a325141818962999f333c17b830312bd333e49f82ed1281227e1ac889e999b287c50185c513e5332e14d82c8999315242058562998f175c2ec803a998b13e4281849a99870e641ad83dc998301d41c382ba997f32fc4a0830d124932fe17c82f7124132f64c786b1131532ee186801303c132e60958146996f10d43084cb584b6097c0b24cb3837a18d2658c50309fe10425cec5e917392e4e6278b92995f0e7c1d5897e989f1e445528c4e994f329c656ca3d0d6228aa655caa513222ea44c74ca98de61a72653ca3d163628aa652cc2919471ac42fd4c9b947a28ac4e4835b17292e4e4cc8b4d12f92c6e2f185fa91e723cc51b86b114492a961d58790922b28ac4ae8a351726265a485c0350bbd241650d89cf0af624ba2b9c5731435240e5528a1691f723ec4a082f1124123ee18382ef124923ce35586bb144515ce4f98573125d23ae47589a291e323bc2de854491df1524085854491db026c16e48eb8eea0d844b648b3801222ca474c3610d7622e458e877491cf00a407145598ab20b32449c1611125236e32d8752917305c456148b78c72254a459c06d11570af415d8233032122a63378756913f0a5417d81710555225e1cc82ef07b912ce2598410912708bc0c7485385360e6417781a30592214c1ee416f82de2af243ec293193521be31c8b1a804b21bc012484590de2112410c86f104100ce4598032800f22cc00345f391b617ca3f5c8db0fd51f4646d87d08f9f236c3e7484191b621023f1c8db0fc51f3647987cc903b23cc40e480591e62012400c8f310010a8e48282a290f724144494835920a20d240dc90510351ffe48287fe90d3240c4344833920620ca411c90310451fe647d87f890cb242c4754861921622aa423c90b10c11fde48a87f6902f2454454480f90f62192204c8b70811048e45b812289e7239c279415d91ce05723a7c8f10e9d1fe6476874e8fef23a43a747ef91de1d3a2f9c8b90be514be44f852e89e7225c279440990fa1022151c8470545057640b815c8247203c09140338ff200ca3f5c7f7006500963f780248fd31fa401247d18fd60092003c7d1000d1f3e3e780068f9b1f340034c178c72305a55cc2eb157121ae37b886a968f17845a34c3b8bc230ea583c5e9160d328619b8c6a986f0c6c61b4bc38c7e2f0a64fc67b0ead32761948b3a98c70c946314c2789a2309a64dc74b053a05d42fe4c9980560e5264bc9130f1d11ce239872c98f731ec4e54c958c620664649c2c917721e3a648c6710ead323e22d855e991b102c31848d591ce2352645c01701913226155884d91f62132643c6eb0e8d234648588d0990b18dc3ab46d38da21b4c01647f18fe200ca5e6c44b1799320e1b987769903093412582c898ff016c1b982ac98fb03dc15647ed804a22cc3f64c7b8ade277a63cc6ab0ee931de33e875698c3110463047c98f92001a441c8f3110531d611f823d059131ce02982ac910324144404c718d5227a2637c017017d31b6489872e98d7005c0634c698d0e2932484c90b12121dd2633c1a50bda1872435c6f90df600cc43583b698cb1c043c64c6383162cea630c78d0b82157a5eec4570abd142e209850b092923165ee88c498bf1a1c3ab4c5d8962104262dc72f0eea316657588e0965f10c430546eb8dbe2cba374c6e900561baa443c903110d315e0dc82da919323ec464861c98ab19445d54c5385360eac1a54c5194fe1e3c627c39f12fd31360df82e287a304cc09b8560879f0f4401a83ce98971d2c608878e9893232447d89190f1d311e4a78a19143e268c139839f07b9311623484f70a0a1d1a621caa1055531062db85b5005930fe1f883e905b530f609b83d2987718ec3a98ad10c3d30e615e82b9021201e261bc3c101220b7261ac7630ed626c2619c9a906b62702618c2ef185f0a6c1cc82c891d723ac3a74c2d82fe1832615c295052625f2614c5e10bc628b23f8c9030fe1309e20684b6968f186c5a385fa984b0a541554c2385262a62610c6b10ee5)) (q (ReplayFast.packedGroup 6 0x198c50a8767140636342d289f319c22e04223850d182220cc27985ed0b0a353a221c3ad075e0d8414a83011ade31fc56182ad1b0216ac3f4816900aa14343e6844309411fae1b0894f052a1e3437b8a151152273c32e87571a3a284c0b886bb0eea243460e884d0a432f246944247929e0a541a087b30f6226ec50c839f06b20bec623887510e621c4426884715a633e4612834b06921e44580878f02d2046c1238a6d0dea361a00fc295120e217c1a482470696243442680330fd629b441d880d003e148c29080d502d235526d7c60d0c2219ec21b4dad963a2f926d5c6810ead36a618088dc9b4b2c741564a5d958629746d24bc997920ac2608c7090892304459a4d0b800200fc68582049b4f09bc361872e915f157c2b08547009622ba6d2c34f02d208126bfc919122e21345758d7e9a4f014c6934da38cc61d5a6d0c1030291367e19187569b370cd44544d978cde2c3a6b7c301170e33e43e54d5f873e33be1ac8cee9ab70e7c3c84d1989ee146a685c29506ba35ba681cd0d127522be2a385451b1e01dc205859b00521d9c27e84b682bb057450d45f38d9e182a0aec15d129e0c0c457857d0be6278c6ad8d5f075e0eb468c48af915e342a2f9c531060615f43f983af0be505760ae8919109a1f5c50e894f14360c0c3a986370caa196c5098a190db61ed46814d8d8636025467d83ef018d12863e58b8114da1f1437e84a109e5057614a8a1d129e286c1818d9b0b8205744978d97199a34344c48c7d1b1a29e42b089cf00fa197c1658a870ea5365e3ae8a1c8d5b143c356872c82bb1d740ae8ccc9b1b363450a415d8b821d7450185cb0b92286c1818d97142a19243a988f711fa05746cc4d97814e365a6cecd8f0a8d366e3c8839f13761ed450c8ba91b331d6c50b4d9794f22412254c2951096218415880610006034425485909b2b04c402848158fd620526c9c1c10c6936460dd82da9b1f03f402680769a8f211c439484f852a0d741378cf9109e2124472885f1a8e1cba6c6c64903461d4c5438cca86bf0a541af4d8b8cca2c3a63ec3ab1a1a26221afc35f18f9362626687ca9b0f20d41024d8582d20aba5c3c29506be2e1a6c1c3630eea087c1a44d81875e0eb4536416f8d8e05ba676c29b19d935e62e08d0c9acb0a6c69f4d0b94060a541b08a1b1aca342c5f28d811092217c6bc4d0b921a241c3eb8ad30ea61e3c3c886370c92197c3788d0b199936061b082951aff0ab40298d2717c935e6569834b0b021e426b2ca1b13c616845f2890d120e1f5c5698a4d0ea61e3c2ba86370c921bc4685c9cf161e2852457ca0306c20d0450d8851142635fc4578adf1222240447587530d4e18dc32f86e3139d22be1b08a1b10a2284c5018d7f184a059c457890d0fae1d4c31b865f1612273a457c361184a05a40b38295055a33e450d88511426280c1d683af068223ac5f286a7099a16943e587ed14da20ec46b85c91af222bc6b28d0b0d92196c37e8c0a9af323dc6bc8752915f211c4574d7f94360eac4c4829506c2278c2d08be5121a21343eb82ad149a1d4c02e85750c9224bc4e78d11142935f621985489af7041c0644d798c6e18326bbcb4f0f2135d644884a89a4f16742a34acd8bc218fc2ff4a5d82322f9a457c03f00860d3c43282451ad91fce14a8361115e286c52e890d120e213442f8ad3055a0d2c3c78791160203ac01f869b02361fca52ec29506c22f943ba84cd159a16ac07680f7069622c6156884d10c522be4f1829506c217cc457890710be2b4c1a5811b0f2122be14a836117ca1dd42ce84cd159a349c2d5886301da0d2a2d5c5ab115b1f4445745f393c60a541b08851142617cc486884d0fae0ab43a980530cbe29742a445f393c60d844288a13052a2f943ba859d1a4e218c2f980f7055a2b7c48087530cbe359c4e745f3899a0a541b085ab115a22c44578807004a33e410f86b910922b7c1a7890101aa1d4c0008003009219242f987f69ae72bac69f4acd852a2b3266eccdd00c135c653487749a4b34941584d6f82da0ac26b6c699040935ae21986129ad3151c4f64d67886615126b2cc2519f205a45454d63885a15125f3c29519f20ab43e8803f101a0352297c001000a14ba34dc29506c21bfc3858247143228541a4866910c6203c4268911184a22e43ba816717ce284a00fc295121a241c42687f910be0d2c1a4815b0d36081400f816d01aa358602c82b09aa70a541b087eb0fe220346a98be50eea169c2d48b81159b33e410f8acd1091354e14a890d120e213442f8d530695357e4a7829506c2286c1818d5b11ee23d4575884715a61dd41a4878f0d2e35763b38a169ab7286c4a785310ea6293431b86490cbe196c2bc8a15139e28644978acb16aa2c3c0498d598e2a00ea6abc69b0409355602f82b09aa70a5469982ad00b203526a8c8cb0fdd3466181829506c223dc47a8aeb1096211c5f287751a32309469982ad099a05a402c853717021fa43e687f7100e20cc2f780d51a9f08141a74d4d8bc625ca6a5c9750dee25c26a4c66b161d351e10f834e9a8b179c2f287c8916b1c0450b481185f60d641cf82951092212c42f8ad310e60d2c1a4878f0f220f7c08d824709e203a43f887d3102222d40a0856d0ba1350e50c86f5142d148629085230f91350667384651569083e0b1820e9a7f215448b82cb1a2a) (ReplayFast.packedGroup 6 0x1aec2f086390dee20443c7878d024236e4239861b168e305c4638bb5099222f457588e3157a1dd439680f9044e2e0427387f088e71bdc408878d0c72178435d847309da2c5447188e1183a2bac2fd877307fa2204444855108a1220626488810a7610826e1c31705b52c5637b88110f1a13b4239878f1b72048431c85e10d761cb43f88899162a17ec460890f0ee636fe2628510962b13b4261851090231bdc31c85e10d76246448b891b183a2ed457588e5157a17ec58a88110ee61dd43978227029e132411e80f90f961fb441f881f04ea29ec0ba44738dee18e42f086bb1b7e1e3448c891b183a239423985fa9b7f1bdc31c86bb1b7e370623b872c9b7f1bdc31c85e10d76238c47088df183a2bac5698abd0bf61dcc3ba878f044e106c07c8db91b7b1f2c6d94dbb8b3a15126dcc6f70c721aec124823f162a23143974db7864e2cea6dac12d013d36ce276812114d936c61658249059936a602a82990559369e2a38549021a2bda6c6ccc11575361e00b8498951b17a45464d7f8caa1d4a6b7c5c91669214618188509adb1c3c3174d618cbe1d4a6aac5630a062cda5f6c43517d9354e2e4878c8e53141c3944aa195420ab26a7c15104360812699c56b129105560aa81769a17218c48c8d0a9a5f1aec3964d0b86921a5c3c74cf9920e205c2c5480f901e2442678c5e30ff1237617e88dc990b1214205843897e715a44ed47fb8ca22fca2e8c7fb0ba12fce0b88bf298fb1e345d486f71459311e5c78c1396562ea2608c8c10fdd2f9e1d68bc98dfe1e3a579c6e515e52f063ef801496130054548c1e103ba08f413c4a5d8bd221922cfc5910b160344066859f151522c635485fa915f15ac4da4481890225b2447c6690ead213e1b188158d861dd2408cb150d762f0455e47f38346332a3f5c5ed033a187237ec5450d37103426884388a430fbc67d44f38cf62c22240c01f143d091e029854a83af08fc0ef415d8b62151a02bc5b11acd007e14a815d129e091c50e8361003e1edc4dd839f05f6015c4f181d70f222c043c7869b0a42120448689071222213442f87db1a660d2c1ef811b095320540a0448185f60d845f287750b421a9c408889f1586284c0b38cf083af0bec1b082951232245c48f884d15d6211c3ed8d3317ca0d2c1ef85a10b4e044c5f3405785f60e7c1b082950a62015c2e087f30afa33342b084a900fa2f94609890d1222262442687db1a1a0ab41ef80ad125d015e17d839f06c20a546bf8790803f05741238a1d06c2253c14a87bf1432015c0eb89e309e61e44580878f0dfe148449783350dfa2434483884d10be0d2c08d8a6d003e147c3fc8481142634743ab46fd8dea285c2e6cbe50b4216163b38a028a430d8414a83011b52212456f885f12220d2c5f2811b0b42354a279c9e306c2245c5758be50eea16843558d5d1405056e0ad8d6c83af0d8414a81d70b8213cc172830105d224bc4c485211a1a1d5c6428ccd13e6173c2c2890d120e3074426885f15a60d2c1a4878f0dfe1bd468e8a6d142620d40b886bb1a1635142fe458586c21286250877489e7075c2988361052a23a43f98a130afa33342548be5120e2bac5698d3f0f1e262468e831d0ead12a614a859d0b02151c1a580531161111e42682ac83af14c41b082950f22246448b884d15d6211c5f287751b060d2c1a486a70d821aac35d80ed0b561fa43f6802514262e040688583100220ec44a87f902b608143e280310bd62854331860d02ce2b0c18084a880af057412387bf143228744a783ab13120c7402b89e303ae1704279892f0b0a24342908c7d109a27cc4f18d8106c20a5422345218b8214822c2c5c1075626241b08be50eea169c2d486c319c2148668685cd13e513ce18088e91426327c221c577139d075e4f1815d075626241cb8247143a0d844a78295088636a449781d7121a241c569878d0dfa36042798cfb13e513ce4f184478a3a1fe42238a13090305c46b08d44888f327c67a41d7852a0d844a789e3088636a449783ab13120eb45f287750b42169c2d486c30d561aec6708a130dfa1e3448b891b108e23942238c9f003a273c32e850d19ea1ccc4f981d7012a0ac402980c4888f1fb441d8361052a2972221c36110922b7c56989110f1a2f943ba86fd0b4e16a43618ce080af057412387bf0756262418e83ad143228741b0894f052a110c2e0878b088e2f94486890f120e3074426888f176a239442f8481125e31f46428757199a27cc6d3857d0b9a360402b84f3142605c435d852089e720d414a8c9f0cc6273c50a844b0c3618842f585ed0bd207443e48205056200fc1a740579b4e0ebc1b0829511d20ab45618a1302d2327c33189cf142a13cc225861b0c42015c2f58d0689031e2c1b08295060231fc47482ad19f2284c0298c9f139e1974009848119c2143c360872c890313b42728a91090113ce1d683af1b0233843568d2e888f1e2c2e08361052a1674223892f18fa32142a38ccd00a612843ba8c5b121a213415681d7056112863558d5c888f1e2c18088e91426327c4e7865d088e17242c085a50b46360442787ca888f16742e08a03014e15c445789f28887057429882470f7e0eac4c4831d075a286450e8361129e0a543f58919122e246c4268aeb108e2f943ba86c10d861aac35d8a171426327c00e89cf0cba110c49787571a3a))) (q (q (ReplayFast.packedGroup 6 0x3cb64d586bb13493cae02780e29e5317847944c1f8bc2307a794c61b0c7e18e44ab4f2793c616845014f2589ea133c28d4f23812615826a8cd51179d3c860da82da9e3f05240a58103002e031278ec4990936135421e4f1b82662aa278cc01703f53c5e00b81f89e2b097c01d486986d621a2789c2a51e211f5632287d49ba707347874d418d52374a00fc2a5003d32963318d4098471a546524bf185d6308a392c6b517e11c8e07e802c8b771c8c01c87248b7316e401485ba8b3f147c2cf486986e621a2788c1cd09013c3e3c484809e1b1aec62d4af98c922be200fc789003d2e9e1818ba69a83362c6a04e798bc639e21b3c2fb06cd2fb636e8bec9977197c65d4ba18bd22e820b7c63f02dd37d63218df48f8f178c3e34e618e2a39826ffc3191bfd371e1ff8dc682b7087c0ad420f84ae083a758c4fd1d6136d60278db49e17126427b849c96b72d6c01d4e4b809e392a784c959037228c2783c323193d3c1618883c305b53c0e1d58cca9e030cbc64f4c398012061461c4eff86d62f2e1738bca8f071e0c3df4efd80aa0aba77dc013060e078277cc095062a0b7a746cc391d1a002473a4ef786c2386a77ac35b112d3bce33e8ee895730dac1d28ab916993bc6039832b05793bbe2ce87729ddb0d843ba4eeb8a8e012c2b04ee9866e1d5a773c3a51cb1381631082931c0a2332772c2e902e234a456c8c249dc705840c847df8fbe00540ef4ee180e60afa6eac36b1baa24343ba4edf918223f43a94edd83620b6a76dc00900f53b6619580731915373645e884b1b993b5e1ef83e3047e09da76ac00902be30e2769c29305993b461e18b70967b1c4459e4ecf8e161e3c1248ec29d9b22f42fd4ecb801601da764c0a11ce93b1e41281ac9d8b088c13b4ec38bc21872760c317111d3afe35885e3172a17f475ec35702ce0ae275dc15f03213ae61848d7e9d6f1afc5c04eb5874a178431f81a318921872759c6f5192e3152464c1a311913ac6207846a9d5f1a0c56d4ead81e60f7a755c57f0d393aa61b5829305593a9e2d285a30f953a961b78ea38b521dda750c2f3059d3a7e36182710e5d3a7602e82b29d370c6462b4e99830a0afa74bc70b0f1d2d2632e8013060e2d2274ac35b0ee93a4e1b683dc9d231394278872c95f70e7c57d4a618cce2982747c6590ea53a3615e804b18713a2e11283dc9d130b8c0f682dc9d0f1aa45a34e858d6217f245fc6bb117d1f1e32787c69d0723845758bea9d03149466b8e3e9b0b0a5c6c24e7f8192031c02580a49cfb01cc2a34ddd8bfe1d2c1574af18936377424e424f87720c440138e7b01fa040c1aa83f90ed2093c57882b89cf70c4415d4e798d521a722acc74d0ab139de4be89b1182a26a273ac2df1c7a0b72739c00b00f1351e6a383489cdb0af415c81091cd939c61be837f005939be15e82b90c1a183c08484dd1cdb08dc0164bc9847e2f22735c67115b539a63b987770d820d945c04e6784c20f5c01b87268f8f1aa43e34e6589be04340164d138a56344a731c59b0ed6049407d80e299a716442c5811901da334a730c66d036e18ba5cdc6c5173521a61b08371076a21a45c04e5f94f22b2c09a809e9cbb1e3c5808115048229b246cc02511b21b226e5c5f91b95396e52f8aa3171d396614982e70591395e26e84389cab17143c640ff81fe038a729c10307f1310e176829318861d4a3bec36b0ef9394618c83b918ad393e0b58297055d393604e82dc9b5b36b45614e4b825a0282724c5c51751391e2e587909c8b0274171405b86e6016c1594e4387f21d143dc4e418e021e3a71fc5c50f21045e2f585ed0f99045608a81170f210c6e18d8095162538f612e81c49c77097c0e24e3984e60dac62d4e378eaa0b6a71ac3dd0eea38ce575887282b305640a782aa8a470a7c29188649c6300f45454cf78b421dda1b3c36719ed38be1b382ab1c5b08841ee4e2b903a05da714c4ed0c35389e4398aeb16fd38961b583a505260b9c48c891f109a215c3ed82ab0592073e0e78e229aef16842e28d7716fd388e1b583dc810f0a4c17383a3010e0b2a5c2c2e707322e12710c6f50f1d387e09380a49c3b1e4458085d09c3736943ba4e198dea2ac270bc1c30c69385638287f09c2713ac2c843b387660b2c08fc11f0f2138463628d291c1f13243b94e0d807e034a40ac3711029382e1d98081059538262d3877287cb0af41f282be9c0f0ffc2534e0590b60b32701c7f711e92be60d182f715f2236a700c72d08ee186a3eac6f30bd21f52078c3e101e20f726ffc1b5077e0b826fec3b119021e3a6fdc3a505912e9e32a8171174e1d4a6fcc093029137de2f285e70f89225e13988969beb112c5e74df38192031409381489be3126468c849c9bdf1eb42404ded883e10645454deb8fee241a6f4c12b02912fc60b98bf08db31b6436b802c9bcf0cbc6f2c0730575378e340849c9bc311342278a6e9bbf0e2c1c6802c8e9f216c3a74ddd881611ba6edc35b19b52b3e3968acf0ea5376612181570405375e0c5860c9bab0dac17d81711b9d374e32885e30dea17ec6e8cc55117a23826d8c2cb1b620e8c3f84dcf983a21346e6c5fd1b971d2c1554dc9862e0c542b94dc7897a1082608cc110bf537160c58db98db21b5c15c82bd182f04240164b158f1e22060cc8c0290230dc4363877489cf179c14b886488e7) (ReplayFast.packedGroup 6 0x1ea834c5e90c39418e4f485e913cd41565228a411476256c4ca8a330de617a457c4f859f0a253a1f3d0570c121dac01c8037001a1d8c1eb83d320c6415433a8daf063a00ac83485d30ece084c0b282d90f6600a433d867d003a00241f382b900f60314240906b9336267c2b88926a0ab1dac82b803700721d8c1eb9055205a41aa837cabb20db0c4415c506ba0c641a601b800d00121d9c2cd85bb01c600a421b8485091a1422833c00d0012166c0718029086e4196242855ea0c7182401c800d0ece19940df843702ca00ac10950558ed6415c0068677086e00dc004905487cf0e4c1f380c71871415e3b58037001a00241cb84130c6e10f45bd843b0052038c82b90618d0219bc82fc7630ece1d742cd905da066170482dca1d11e6287c3c88919183a41662fd8a12a0af1dac01b8b7b0012003421e90558052038c816859a93eb288c4fa8a2113a2112c5d050538bfe308c4b9817112a941465299046a09f333c3a9504d9472289c6518a44a0970c9c6f250498d622e9a823ca39144e28c45228e411656308a822c78f2087288c3808a20a0832924523895d145632b45d3897aa07f18dc6facdf5143940f61968fb69beb40cc4798b47143e31f448c8c1d176a17ec51189f5144237d44e85037865a0ae25a3c8f3148628bc51b8a2513f640dc5a3503b942a11cc5095039948628bc6038a36a06f28bc22589d6a06b288c6038a20a06730a451185e9144140c64ff89ef0ada24ea817c5e3174d40b62e98a4ca0570ae415f832b00f140a65208a49148a28ec6238a28a04f27cc4f190258ada24ba811c7730e5a13142d550218b66151a80fca330b42281a1c9c02900560e4a80ec0c918ee007280dc63b1d862b443a9470383421c0c30e4d518bd2354280cc2890cda07e280bc4cf08213d1e0be8f46a02b136c55d50138132159a38dc71b161d404652d80730a8e136c6208ddf201f061c160500d8abe158423380930075402e52d8982a013199c3174cdf819a337a7e6c45f1f99401e12e81c2a00b331c53c50038cca3dba6e8c7fb0d523742800c94f0cb628627f5c1c105c63fac2ae8cb29fff0d84776880f901e0d2a7fec7370c193fee1b08c789ff3152447780769fef331c0da82e09fe70c7c7f94ff584fa07ca7cfc71f1f3d3fce1e6809105c13fc6232800e9fdf02747364feb9fde3da47368feb001d3fbe1e68e449fdb0f041df88049fd7119431a4e2d9c5a09b40f04fe98506084a7f3c3c1077e00ea7f2c7131ab13f8e40e87e89fc3176404e862b0acd3f7e1898c569fbb0d6c3558fdb84e6316a255c4ab0a1213542084fd98cb6254a7ebc03b013606ec5ee800e9fab07e40fb8231051d3f4e1898f209fa318bc0e08b5a9f9f08c41464fcd8ce618ca7e5c18505793f2657688309f8f07041e582da9cdb1c7c390803a8487063473686108357116c2b2414f829e090c10d81aa9c2b1c1c70a4fc580de0aea7e1c1b905bd36263a2873f04712aee1c38aba9047151c2a2810909ba00b230cc071005906ae0d5882302ed05661d286190bd60562112c36b10ea243448c8e2307be29ec5bf82251cba03cc6c44fc186460c8400c4fbf8d0e0c843ab4fbd862639b27ddcfbb12520bcc4924fbb86160be44bf4e31926a0c2c4e04e2f8362003a0acc36b05ce0a4c3c78919122e247c426885715d61f6c16482cb16fe29ec71782ad02b203dc2668e3095b32b6445c4fb98cb62b3a603c701180e2e727dbc17d057133a63178ce90c613ed60c286109f67246448b88d10ff20d1434f4fb191ee1d4a701c5e91c053ebe0df81b10d213eb638089f69f570dec1bc802c870719945ad438187060e04016449f893e1f9a5e2c2b9178a0afa7d4c3b905b53a2e4a58309136d08ae1158e8a9c5b089c7164fa785de0a740cd8dfa9f4b3e944a8864914413e9631d865512a53e8e514865512b52a2632481a315121d4a7d0c66b0e263e7e22e86329f3b178431d85fa97630c7c5d84f9b8b6616bc0164f99857a05f40074f97820a37927cac2ff14c5380e7018a629f0701cc7c14e858bc63a127c9c23303293e4618f8cfa9f1f0bf46d44f8d8a06141c5d24f8b8f921f2c14b83669f13062c6eb860f09ba39b27c3ca43074a270a7c2c989034628527c1cde5057a36347c0c233021a0e427bfc237046a0b027bece331d293dee19382ba9e370b7c3188f1b0c5d3de60c582bc98b331643964f778ac23dd6025809e9ee7097c0e14f718f2a2edc7614f6f8866359c305860f11de137c11a802c9ebf0ccc64889710f5a25ec3db897518ee1ecc7af4f6d89fa103c25a4f6b8ce218ba7b4c09b05c532d60bf8cb49ecf00d401c84691ecb002c0504f2b825a3caa7b1c6610c5d3d8638089729e2f1a1478b4f5f92de11cc4bc4f5d85f2257a7adc35b19ed208e41188189eb3068c0d281749c1b163c2c5811b1c193d5e04c800e9eab245c53f42d187560a6c1684f538116003a5ebcbd70ee53d4624089609e9f1dcc5a78b4c9e9b08b41454f4b836a2dc27a4cbf5169e3a527a3c1b303ed3cde20e8f369e8b07043174f4397ae30827a0c50316192d1e3808b469e7f3a5479ecb4f1ab53cee3808eb48e1b2b4c40b87910f1a162c12684eb0e193ce60e0831d05b5328e2f18ca29e6f18f45a34f3592c20a6c4af4b9785ce2e5a799cdeb0ee53cc64d2817112853cbe17382fb1281)) (q (ReplayFast.packedGroup 6 0xe42ef825d04c2421c2a38fe9219f121421290cd8ac6432e025800e9fd340cc129825d00720e5c2098637166e1a3c2b18f75016607cc0b38fe8a10f19b42a386350816003c03690869f5f42fc3b18599211e038c1cb8413077e3ebc86590c90f6e40cc31b8a1f208e294c2b986851cfa37d44b650cb8cd219ac82b90c98ba600ea7d7d08f0a8e36742cd840d0d36003c0368faea18f0efc862c5612187157c01d90c18136118400750bf8ec61efc847876307a642e41cb90baa17b270438089bea177170420986370f7a19a450e8c9b9426326c6118a16a11f00dc84750b98b3200e401a90b7984e42a62cd8d9d0a8d42462058468a10f12044d489a5135e26b44a189610d6240ba840ca3b20c31c04519505f935226944d68e5b1355417619582ba8b331dac2cc4193832608e270bc6711c2d41360d18a8c94b329644c982e7138929665288a58939b15ac2ba89cc8d134204653879112321f5c3a9904c8b331a2424690a116f6417c097859911ce124401d85090b32157c3b1812f07a60f5c83085bb0c4e0fac16f804f1cc64172830c03b0e72142282fc68916f60e5c20986370b36424483086890ec62dec2cd813707a60f5c0719091082610fc01587b70c6e1d8c18e839720be19c41f49086a12f12044ce5091826e40b401d4faf8ec63eba6cec04d1b39417602780a11b3a0322344c25d04c200d485083970ec61d7431a8689212e42a41df84130c6e4174848505ba066416a85ac919183a22c44799058a1232dec20986370b36239c3439091212a42ce50e8a1908e62852458ca29147622c452050af91e61dd2854c75d0ec641f41e74c358eba1d8c61a8a49139232b46538a691d29425e344875d0ec6038c3408683087e1edc3aa802b2146421e0c882b920a11a26850825d04c218d43b18253082618dc84b86890d161244854908702ce0fac0f95087a0660e5c8438a94a1531d743b187baa12f1d74850825d04c218d43b18035072e104c31b9047212e42a41df90af0b8242c43c88919183a1f5c50e908d21661a1485550b39846284a858c763143d42be3b18b7b0b363ebc47350ab93aa15d44f44ca7994e2922473c43b087e002c47350978ec642ac8569097079d123624684d5087d425e1f4876321420974130863520660e5c2098637212e0c9415c8167210d425e8198397082618dc1f582b902ce425c8429094a15b428454a50ab877e42a63ae90a78ec61ef2852c56b13d1428e014802b07214286242840b0875038e3b580e2a13730742fd4213830208e2071c213211e00ec12c8b0d01c618240b2508f826e04bc847859a81c71d9c071507d877e1efa30cd08b077e4242071d07d006a097412c81650012084c613861901c61d8c2098637072e059c2e090331fd3287c3c88919183a32ce2ff8a128c333fa42cd419793ba15bc50040e384c2038c2428cb281c7084c613876304c200d483e800d00120e5c2098637087200a4015861901c6059c2cd875d0b8232cc234855d032e19a450f8b2d188f23cc84d8a28965b2cb40f8c6031425065e3ae816704ba0e5c31b81970d2605f40f882df21421e4448c8917183a2bac8518a45145228ec6238a40a14723cc3018775134a0d844b750a18eba30d45238997149225ec1b08c42832f19b40cb87bd07d2427e8258904a0fb1dac83e509da066424484a8791123230742fd88f3213728ec3548a40a1333eec3a95097945628f42f19084a12b25445108a2313163904849cbb7182942464ae8a49146a28f45218997194e068c45d8ac1151941f6109907d0c121864847c767184d4236240904f1359422668d878ea0ff41fc3c889190fae413c4ac8dd3135941fe4ae8a4712f60c0c4ae8a35148e2a244cb507d842641f4242800d082610f45bd907b0052186400480e30b361d9c83f9088a11725745248a2b146a26c451e89c9148609cc379835b1e19422601d8261072e00ec659903302ce18dc843ca13210b17042ff88bb15a6420e3c88a1ea08f411c5234c9b8eba22ec4608ad3121e1e4461a8c9b1491420645d88c115a623f43c88753148d41fe00480e30f42166a83ec00d087610dc30484d10c33186483dc137025e166a30cc03b161a0f9e12c816484271dac1f38763042612442428433085e1d9c01b803907ae18641e94fe99b3a151a6fac01f135e250c4d290491351186601c80370012151c6ce8df51f1a3fa42e9861920a13fa62a38f8d0eba157c30c8fe90d0241e68399075890226c44d289a708e626aa7f4cfaf0d15186600481b106320b7c7f4817b0c3202827d7c68520a13e368378075030200b26facba51f1a14042cd4d9d81fa038a109c0370ed600e43b183d707a60f9c6fa8609086a41bc10985d320ee415a109c767006e00e41eb821307a6367483a8faf20ef19f4828c48113453ebe3488faf20a20c6416f801b0166151a83ac67520ad41ce24089aea0af294c50d50518d223ebc18c8fe982ca3fa40f94d9d806e00e46ce859b09fa157a6cec3d71a1a3672772c4811359084e01c803700121d9c0df81651f1a084c01380e30b3613f42808ba49beb00dc3b580390ec60f5c1e9800d00120e5c2098637087200a426880e30b361d9c3ae85c10ba63e3477287b71be93b9631b9051143d2ce614a8b38895b0d8477243e7801a415c30483e7095a13f427f8daf152941c606280c70206) (ReplayFast.packedGroup 6 0x2e943df8797042e19c40c98e671c2d064e7f483ed07d2064a5d2c6370d0619a471e87b7072e0f4c1e78133158e23ce24089a9134a26bc3588ffa825f098407184db190a18643b185b11f36150c1cb84130c6e23cc2128d41216a268c3398481174a2aec81683d7026604bc1f2805120bf0604007502da0be0aea5d2c3d3079e00dc099812f0e4e2e94764c051001d350630c88f30ec6038c26d8637082616c450f8543072e19ac3429033208e37d43de896d15760fac15d48f381c6136c16acc851ffd098607184db190a18642d987630abe16c42a1859d072e104c31b803504c20974479800b001a109431a905705aa1edc3cb42d5879e05243df8683003a1d5416a8ec891e7038c30c84db190a1d8c2af8f9b0b6210e424888f30d021a1c337907d079e094c12c83e907d608e483c81811166003a479c03511e635041e750299576412c2b94d4187d60fbc73f857291e70efc3de47bb80720f5a30cc75d01c6136c21f8491214216741cb84130c6e1d8c3dd81370c3200ec81686810cde1e5e50e8c471ff518662e0859d072e18dc47986810d0e19bc30c9033216e29044588797146523ce2e083970c6e23cc5148a3b149240a42f1866b0d0a28cc4ad8c070d12074484248f384ba09842e0859d072e18dc31a85bf0216041c7fd90470d1223cc172868501921ef41df8cbe8f77104c07184db16f642842468b63087e1d8c2ce86371a821eec340866f216e28723ddc55f0ec61674822800d072e18dc8568c470ee63fec48689070ce630745698ca70f1e1bc428486350076070c1e087baa15b18dc33586850e720034284803b02660e5c8238ffb195a42b41e090950d6227a42b589f8a15b32b41cb83cf1cea0b943a988f711ea2bac56987770f1e30cc35890429a83038c26d843f2142104c3b1859d0c6e098412e8635206642b43408687216e28a451d8a49148222c44ad88bb1a822b044e383bf21d142de62383971ff740cc7fd504593de27fc2b58a449ff71dcc4868907183a2b4c65385fb2089038e3b380e297fb39c415f4bc785e61d4a573c98b05f224c2071c76b01c516665db8e4081c71d7487090b90b321824071876315ce10b42198435178e198c5fe83d70072003c613846b2152177c2a3804b0ac52ff687f9076978f16645738435086610b43b190e12172182407183970c6e2ff485b83d704ba094c0078bc721aa1704863908d21de1e4448b8aeb1ff61d4c172854703e6019c00d4ffb935a28e45228a3f1ff625da877ca47210e1d4a86ac5990c124384573843501c610b43b190b9216e0f5c0078039184e094c12c859b01ba43bc01650b7886642e486a83bf086642e48629056a0ff1bd48754bfd8b322b9c21a842d0ec6438430480e3072e18dc33c866117fa003c85b85c120fe2f1e55d8bc6a16f42e41eb8039216d2ff62cc8ae70866438485c8bfd21ab435482b50ff8622363415c50ef87d208e25fec59915ce10cc877905695cf1d8c87085990c122ff433e905106522b9a87eca1f0f2243de48c8bb521cd43a651d8995146630544ad50c791ee23d45758ad30f2226c48748a4897fb1d8c86390e10b32038c1cb8bfd0b8243dc31b896d143e1e4448c87d714361d4c87cc2ed131141fe83f84811856258287bd0e10b3218241f483eb05712ff685c83d70072309c12e82610c120e5c2cd8d9d07ca2ff487b8a4d21f219fc87dcb370abd43e68328690a1ef19dc59b8fff8abe415a73bc9a71cee250a5fecfff0c6a2ff47f850c7a1c21d8c2cc8609218e41dc18e8ae6a18f438485c90c721aa2932863d0c7149931ee4e68c7aa1bb19dc82b4fff8cc2199433390f50b36032c86c8fff21ba26ba7ffcfff21b615bc2b589caa1b343644f850c7a172438407190c6a1eb13442068436a1831584860855e9fff26b451c8a3f12ee0a543558ffea1e7026c00790f18816157a877c5990cee343448250eda0de0c4426882bd1b3a166a875c8f711ea2bac569878f136243a651e8a431ff625ea873ca19142a285c4c4904d129d439655d82bea1c31d7487050e399a21d4a870c7630b32429c86fc6750f7d437600f8978a1b7267c00f896897e727bc5f989fea1b327742b48a00a1af01a402850d3948e28e44ec89fd1462390422590cf976e2e8285fca3d0d56290a85cc037184e41ea847c29506b20d2a16ac0c105aa032281fc96d003e268a7d7c48113613d7e4e08e41137d16663b58598965b109482b45998eba166484780e30ec642fc7d7903f07ae42e4847903f07ae00e42ef87b90a8e433c1eb80390bbe151c2e0825304ba311c1cb84130c6e2cb43468b370666158c7ba80b307d2379c0f98f5f02ce287c3c88919122e30745758603134a3bb45144b2d8b82311c31b867121a2287c86c8b2ca1a339f42a38f7500da3fc42b1503fa1a2423c86a85c1072e104c86b831d0a8e0fa486d903f084a434a86dcc47072e18dc3388a1f0f22246460e81f102ce0ae486cc4811e633cc44b050d78c6e42d482b8573134619cc73e8480a1ab0efc86450d1872e104c31b90d12169434e0078687009639d285ad033143e42d484450d1a11e4344337869b215143464d190a90826103434d800f0ce6417c4598480a0bf0b94188848120bd3d867b08970a10f265c176897a9fd30c444554fafa17e1d8c2cc908f01c63ebc1eb90b907d61edc2e0908f07ae)))) (q (q (q (ReplayFast.packedGroup 6 0x449609a9124a24f0e944cc5125825a166a69ecd3d13e1448e884878ca2432ea44d5511f93762fd44d14a8985360bdc5444d379a6e270a88ec3130571446e1a4811901a9446650a8b3f139d445e1a7834b048a081288ac36b13310cee19d80bea227020c4975111942e2a3450a510f9fc605d20ddc75d03752a865508752867b0cf44554b8f971e285a886c2ed060a2492885c9a514fe262a884d1070dee264455289aaa20f269c552898ca20b05ec0f9510382f60592880c6bb1dd92a8e55188daa08f1c840db8634837706ec8694e89830e0ae2344c689208d38be4c5847313212dc67448b71009638ba870c473138543565959028a1a71d8c3dc41e79d120c4c16d81e70362003c0258ffaa18f140461341bb8ece06ea84bc999074a25f2130c2611231084e03a806d157600b4109800e959b12044d689a512863cc44b089a706062b32846c361069d2a261d58a88959b1d4c5518acc9e6b367415f4c2b98563cd2832c1a3132541861d5898283771d740dd455995822a142ac861e8d131a243a990ad0a1223dc47a88bd15a6308c830878ca08326b45138a39148a264c3588aa516562c6a659c6890ea6419447b88bd2051296647681ed8076364400741bb8ec607b42e080e3082618dc2c98a59092212143358685206606ec6fa8a1f212e436c84687531cfa2934172843d143a158c0148f91016232cc72183571426410445d88c115a62b0448787911cee2e541d5898ea083436461182f712a932ce5c990a312320ae460e816719653e463a982e501920aec1fa8de89beb287c84b90db197e1d4a0ddd0330b2606ec5328a1f21aa39f452641bba066164c2e084131f2210bc2a390410ae6174c2ea8563013600ec0078d9103760b946fa89ad208e3e342404df5a066104c6fa8a130ea623dc47a88bd15a617fc3c681671ec2059403a82070059410661a90d320813e46209843d143e15cc2e085d30baa158c04d803b001e364450d82e5005240cc6fa8753142623dc47a88bd15a617fc3c681671ec241fc18890a294b3164c2e084130c6e10e421d8a1f218e19b482b85d308d63e4484b90db0ea6241417285471cfa158c05883931c8629465288a5912bd436e47b88f5117a2b4c87990290f213e4682b8f911209431e21d8593120a429e73e9050a0cb26bc1d58994a05343641d590da9c3f03244598e1f01892b565158a3d1492329c5348c2083db429c3b181ed09b62d8c642843915aa157c3358a1f206640a486a41eda14e1d8c07184130c6e431c0f690e10cd61a148329033143e425c6fa896d1cfa15ca870c69b21c210e2879c9af146628ec4ca90ef8e0229fa870c59b00523cac87050dba1b6269286cd0d9131543862b09056a1b7328c4d450d9931e32f458d41eda18e07b450f866b0d0a10bc2a3903321a643564b684811bea26b2869cf8d219301b400750c78f2e10ea85cc9a513523cc42f185fe8a1326941cf89bc83db1a6c21c859b0052135479582e305ba07b43478c4d0c52189c0e0800f0a12038401d50b7935e0e7c4e350b58e022fd2823c9ad138a0e7c82350ad93520e7c4e05097935a264c1d590469fff05c44bc4fad87d21ddc6108c3281c71dac0714ee59dca1bdc37a8a2c9dcb28bc3808a369ccf0ca415d4d51a192157a6a0c6750d0210e212cc25904a608e2625c5d320ad2fce4c582ed12dd2b5633c86850871273635b87070fcd0f9e4c786ab13210f963798e3881c71d9c071412f85ee2a22071c0e30b2604bc30480e309b6104c31b83e7001600342058427085a1d8c3ae8ad5139a198c33e83e50abe425c86c90db0ad2266c00f896487cb16741cb87f307ca0f3c18b907f1d1a0af41ab8d0d00a62fcc3bb8a3b13de276c4ff8a3314822924380844b0a3a312c6a84bf3921a241c4508ad317ca150486c851d0f1e3eb44fc4be593d235044f849cd8eba1d8c30484db0b3a0e5c31b90ad1cce157c86989cd1ffe2fcc5f2897517d625ca733c667032e159c09990b51cce1eec5868634832f3b940cb8fff21b6007c4b3856912c942d682b90f30acd42b63f985bea10b27b44fe856913b141fe15f82b9062a01e256ac3e701c61d743b1812f085a109c30484db072e19e4330867515a90f961f28abb20fb01e419382b89fff26744cd8569133d27364838ad321b242ac4e68d419c82279a56ac5bf15aa1fce085810d057d0f9e097860901c6136c3f985430b621d8c6a083e71ffe0f3c1f290769fff182483b90ff0f7d0f9e21983e7205a1eec2358ffe8f7700dc3dd502d920a343482b4ffb86260af21f3c5b10a8618241cb86370cce0f9c1e783e5090242344d489af135641fc4d843e78866182482b855f0ac2119c31481330136003c1f3803a9a831d8c07187f30a8604bc2198609072e19e4330867515aa35041f283ce9a830e5c2198ad509b643fc6a04ad5890226a44d389ad128626c44b0899b0e020c0c3c78ad51ac135062d887bc974b267c04189268fe704bc30480e309b62db46d78797890a2a5230cc315057904be3b3812e87db0d841ad896287d3269441889bc84c3215c3eb8753135a256451887f31325064e642855e825f038c2c9876301c618642d8854309b616741cb84130c6e04bc0c986810d0e19bc47987bf0652085e55d82ba832704bc13080e309b6321430c87630b623e6c2a1859d072e104c31b8439001a) (ReplayFast.packedGroup 6 0x287c8b789ad148a28e4513895920821ac41888b1b15b225da8b7ca1f05ca32cc1889050a2db18dc347828907f20b9418c8a1f1966410289cd1390f1945ae4b3817112913e1e3c8916517523e1a8b4c575139d459e4b789791d7a25ca52bca5705e60bdc4a2516593822d344c748b1a066458c772878d1232245c60e8aeb215e22c28b1ca2b147a3af452451619dca1e328afca851da5457651c8a451d7a289a8adc98f074a27028acc30322af3b7c2ff515597521bd463651538a06141c31a5151841605928a7c29313221fec4a047d585261f527ffcfff12b5088e47b88fd15d6234447282229f0f3e1c4c847e5937e0e944c6422398f22fac35580f90e5e1a7c35082230bde1f9289ac8d10d3d43d61b58c78a1bf1dac0f35095931626f41d29094a1b30ddc82550298866241275ecc2314d22e52146ca4512b628cc4e38701051927de5138951137a410c146469b9472270475c8954887727dc4a589b713f23cec4c2428d8612302a0f3c75d03cd07c6284909483cf2db43b181bb01c6104c31b843b03ce19bc33486710d3610e401584db03e2151c3b387bf1d7a12b4814833500ce12b4623848121da0a344d75029988e363c2cd85c121d93af618e82dd05b606fc8654ca7890244bc89889a5128625844cc86f51ba107c6337869b087200a426d802b0cd219c420986370a8e01b43b38c471d7a44d42ea85d3001e170401d81bd1b86329c1948a1f195607c450e4ca78ece329c5b14ebd8a8e1d9c623806d1cfa287c3df832920be2bd450e828d1cc732ac0f8c919122e307457590af1d7a07c2146c5c11432166c8548e63019600d414683f906ae1dd44868907183a2b4c42f90d920521e3c62986f51351417e89280a0994f311c6558a131232307458d8a1683cf06ec5b6876301c6079c3418ca720a1242e01c890a994f350434187b70056104c85187670c6e1d545b182b91d76370c5b8cca70727447c50b82138e0228520f3c1bb08762db43b180e30826084c34d84390052136c0f383930f7e1a3419986370a8e1d9c5b88b4721be44d42ea85d3007611ac13e8563207702c41fc41e78d3610e401484db08261a3431b85471cfa1d9c0f390f5168f287c50e903b168d084e5b6876303761a1c83c914d087610bc0dd868716da0ca455d88b30426150c7cd905f0581084e8a6843b085e2aec0dd83290a8e01d401682b9045e08c4109514d8ec61efa8a5ca33145229044ad89c7132a3ad637b8eb4994f43cc48c8c1d176a39dc50b8c23194d36be6d78a48a1db32ac8978919183a42e458d801f12dd30d60e082da96c71d9c61a44ad945626c45248a4312ba25ec256899688772db43b181bb08761a04343866f20f206ec5b6843b0cde1a1c340843d16c61d8c0718637082600ac3df8b7b0ece311c8198a130bf622ec56090e6994f262c1d5909496f70ca45bd841315ea370c89281991d7643b415c85c106ae1d9c50e9039215e24344838c1d15a631f46534b6d8eba2db25f0cbe117d530ce50e8daf1dca447c48b8aeb18652db60dd876316da41da86fcd8f21be166a835d0f314912db65b6843503761824835832921fb2aec15c50f5a26a437e2ea85d31eea11ac2b1506b83761d8c86f4daf936228d4521895d1392376c4cb4b6d837618243b180e31b5e1d9c83b80290cf643d45b6867d0cc619d43048637229a0ca415c82bd229e287c83591350b8232ac87e8919176a454473b506b943e00748a58079009a166c2e090fd20d645461d58988a29f0ca48338ad0a29b428c3aa82b8a2970ca41fa8e7f224a031a256c6bb095945264e790d393e633d62b8892e95a333d44f94a51857e0ae4197807883771d743b18ad109b606ec304863721a619dc33c8b6d0a86294450d4f3d9e7a20c2528d0570b662944872905094a316748a4848114a226bc47b8aeb228545262ce82bf057a0d5c17291478ea623dc5758777143945164188b4f17e9441e37b8bf494a31d4c48282e514a202546868de901853f267e491069e573cac4ce51078ea60c248834c31834630c28a1c77707da25845bf8998a2830fb488a896098671ddc3b98c330d5626ac41889c2a20f34cc4a54ad18eba2b4286eccf317e93cae2b5899e95a31d8c0dd86370ece434c33b86610cf23cac86e8a1f15a2450a879d0e9176e43ca568d14109022b4482750dd9e5606ec86986790cc219dc3b387630c6e437450f9107228726b451c89591462264c3808c15225b2edc53f5107943e43d421b802904c2170489a4261a25a269c4c68953220e0eac17b8260a25b2a247c28c06951326a44aa8a89131d3cae3b181bb21a619e482887630ece06ec86986770cc219e486e80e30c1244b479591419cfa241289eca15216b268c85a89ba9e5718dc21b8f2b0b82174c235913d09023ebc4d6913f9352250c4d3896106061c04605513d8052419c18890a30ac6026c83f506799f63a32795c437005243d4833859b1e56159c171846b0072071205ac2db016a0b8a89dc99b073e26ca86ec1bb21ba434a89cc791225342b43809128a26f140c23551358b363cac2b051218d561cba655ccab224226a2899c9a9173a269a457c8af136d44c64d5801f12e944be4d4801f12e5013e027800ea25b06ec86986610ece19dc8964ad195a239da69dcd3b136144b601b8c27224a11ac895cae120ad44a64d3839f137d)) (q (ReplayFast.packedGroup 6 0x302c5e684410b82267e2af899e994f413c47e88f511962b4c73b8ca712e625c44af8c15127d329e6538f1312a5329e544870114fe3c4c4a04bd38606253a5bdc95312e23c4c4d34b719dca1e3a5a8c8d10d392cb647b88fd15d6232c3b990e88e331c64140826295b30f241e3803a95ab2b4c50a8e41142d2a565a8878e8a973e6c2a54a5188ae10424fcc441179d27de7cd8544939b2bac63c48af9f3641923cbc7f1107a09e234dc94f142e30544c4443f99a2438c47a87d715a610fa2dfce41215510fe7af878f1ec210fc7208225146510fe1128a3a83cf04544e6419784660e52071ca31174228e206cc0d909b6064c07186630cde19a43388ad90872150c2d8800d0ec61dac8a69051065222aa071c76301b2065c2d880e309b616fc06c81970b62064c07184db0cca10dc2058a94832f064c07180d909b616743b3876b03ce102c0cb855f165a104c31b843f0cd6311c822869b0ee6243460e8b1b1425065e00584db0b3a18dc30486650cce10b48788197210a1fcc4578abb20fa43920c9c75d032507c60f88a2a8b7f321454a41938ec6064c06c84db0b7e1e5c52884130c6e1d9c2ce89f715a91e5e0c980d909b616fc21f80e30f2d16fe3ae876313f2036426d81930ed618242df87f320ed2db66ef907e96c732bc69d4b47935226c44d38999171225f219dc01d067527e63b58b6d0816064c0718a94915f41147958fc9115d1a6e34d89f891e725240d189828f1725cc5bf89c08d37429451c41938ec603642d880e309b6104c31b819316f632142af87670ed6079c2128b468327064c06c85b10a86136c2ce84130c6e19d43418d41001a1d9c3b587b716c61a6c455831716e11a6e5e9869b0f1623ca625c5e1167d2f4e8398faf22862d3c88f41bb8bd2187a0c9c0d901c6136c0dd819316f710b486f41bb8ed62cb40dd4ad98cc619bc21f4acda04a27ca528c6750d0210fa458c67b15a11a263aa83f8895b275c2ba89ea881b253c130c2f7131103fe4bb8a45135a0d848ae40e38b26036607190df001a103420582610ece1d74256859b0ed61d8c06c868901fe22c433788e793ee287a458c76311ce287c01b8035224a1c9c458867113ef42cc50948b18d1a414457a8e1681ff102c206800b0c12109c83b80ff224a2b84568468981b210343b1800d0ed6102c2098637085a10942af8ad90d1a42a401b8035224a1c9c70b8bd305b903662068763001a1dac2cd800b0cea1a04341868911ce10fc06c802b03221edc8518a5120a11a2633486830cea10343b1800d0ed6104c31b87b716c642a401a9125038a0b8c5b844ad8ec61dac34485c121be1d9c130840b001a002c07184130c6e2b3401c80351162177c4fb84ad0d0e19bc2b18a1f1896025483c87bf063a2dec01380791155312e84e8ca721e512b62098637087e12b43388c4b143e287482d8ca7a1aa4582256ca1f005600a431b868d032212b48518a51194d12b650f8a1d188e3ce425683291cc527de31b86090cc619f483b89f7062e419a4fbca1f21ee32aa458cacd006a00e42e0840b001a002c2098637085a10942ef85470ac627dc33887bf116200d41998f4b04fa40ec04f49f7806a18dc3468cb3038230d450f86351b860c7437889f70f1932ce86884ad988e43b42564acd8b82328c6598d51193632e450e800d159a2b4433781c51b8641d26a8c5d30baa00ea65cc00d0cfa198c0e28acd1b8641da659c40b081a00340058413085a10943df8cb30c6e2b646598ca30d1a385c18e82dd214e417a659c5d51aa1328e283872699371a1c5684c4b86423c8256cc671168d2b36205800d1c2e287c209863722c2246460e8acd188e40cc82c4acd884e2b424fbcc471232245c60e8aeb13ee28a45668a2493ef27dc58d8972959b288c4b790f5137922c61ab88b093ef2c6c69489548d1309843d886888d3744e42408919183a42e2344c2610ece1dac3db86690cea170420986370ec6390c85d90b71c86326c89c90ad16561a22130c2610ec61d743dc4261a1be098434d84250f2d1a6e206876b081627dc2cd869b1b3a151c47349f7881a1d8c3b5859b0816002c304867920a203fc34dd125225503fe07f8f348d13142465190b684c31d743b187b90ece1d8c3b585c121be104c31b8261189619ac3428acd15b22d8c344913913ee0b9448c8917183a1f5c5758a1d1d7e1a6a56cc63708261d8c3b382610cd61a14566842508461244205800d01c62aec526856315b232e46598a1e997329947f48103197132ce56685c11bea410486d80b1028a3e42625d0df0ed61d8c3b3826101c61ef431b84130ece1d8c50f85c108163e4c625866d20ae174c2ea803b0e2a18d40e090411966427e8b4894f05ee260a625c6370ece1d8c50f85c10d1e415c62585d500763d2c8209065a2d2278a7c9c76308523e4c33690511576427a7c9c63708261d9c3b18a1f0b82102c006868f0512415c2e985d500763d2c8208cb305ca24142a385631cfa02cc058916d06ae3e4c8b381f305da06644c78c07131909862e080e30c6e1824213842d0856198433c9057143e419450d913912321f5c87182610ea60b948335065a27e26b451c8a3112b21204603906f20c944fe130906f090244fa721c9b11492458c1ad89c895b3170431b8e4315b219ac3428acd06220c9c6fa4ad99c860b9431b916d0cda) (ReplayFast.packedGroup 6 0x2e5455784c9044e03e427488911c0d067647b88fd11ea22f457588cb15a63a146118c21172a2e847678e41044e132407c8dbc800740cc2388003061206743da89ba833b0674380878d180e24640e88c1d1d0a28720cec2f706121c0481984710afa0d144638917174239040ce88bb11822aac10143458afa22f45758a1d184605bc6108b95099214ec07c85aa840713b42a88203048a2a9c698840508a2129c43d8888840713b409080330fea21b444583b5080e11443f78405068e1a8a0cec5c1061a2e745d081d10aa23a144ff8d0321d1008e45e8aeb1d7d000e38082a50afa1d4c80d8c0b11ee23f447a88cb15a62e84720812109da23440ce81a303421c046d987f5004620d44458bf5080e000c4324023824213b446881a3034200cc3fa886d11160ed4203834510c9000e0018023040634aa203c4ed0aaa101c228434585420d1c6838405154d000e43d883500050a8e0f38a12851b1d7414640038546000c253869d0d461ad46ec428d83ce18dc14683d9068a28cc5148a3b12b642044bc83030ea6302c80d88fd11ea06840d188cb15a614fc5d04345851a0f640f3868f0c6e0d1450b90330a6a10fc1618531206611c438086b30d62221446389170f162e843c6855112962e9c4b44885917a2bac46890531d0a30845ca8aaf0992089c07c8dc7004a22123c5c701118e245c6308ba08d671c044a8896f06061d4c60588fd11ea232c5698ba10e0614fe72084ed02423c4c5a14345942e40cc1a2853592a625c48248a20868b10fc3b58345118e23dc48b8b9d0ea639040cc82e518050d163809033117a2bac4688a130d62414c7428c21172a1a7c8b58f31068a14d452e443f8ed6329a1fec1711d090a360f390330c6e15f421f90e311ee23f445e88d1119614fc5198a29147642dc4e3895b051a42044bc8b9d17423ffc1a083a70e4a2e9c2768db30bfe1acc41a887b07fa37642538aa68a7f18dc0f390e311ee212c57588bd19a240cc29f88af144627044b989550f16414c1b581710b3a104c12382b2915f18dc0f390e311ea2b4c47b8aeb115e1c043b5911e8a7f18dc0f390e311ea2b4c47b884b15d622f4668853f115e1c044cf8bf507da26f44a2885112c5267e0f3863721c623dc5758cd1117a212c29f843f0ed614247988e848a7f40cc51189c112e625544f4878b20a60dac0b8853f056522be4b889bf17162882434c73f0325079e0f38a1e907b1c044868907176a2b4c58a9068895b245c7d989cc8447115c00741e794361d743dc87670ed618dc6a081e70cf219dc11185f50eba1cac2568311048622ba2a5cfe705b9090e015824284471dac3b386371955079e3ae876b0ece350431b857d0446079c2a5867f03161844353899f1dca2d1c48d88e5122e2bac41e8a9d10d2271c4e089b3109e31e42ba83652045267e7de90a3223921a65a389190fae2f1c544483d948226ac7a489c28a9718dc2a545bf86120c2c490454b93761d743b587670afa21a4772854b11ee23f447a8aeb11a2232c5698c7d16e22fd485b8d9d1285152e4d589c312ae2fd41848bfe83cf088c6a086370cf219dc2df86110dbe1bac2a581e68b7f06344fb81e78ece20f485e875d0ed61d9c434899f225223dc47a890115d62b4c3ed8be5160216fc5198953145a0d6c74a8ea506121ae40f383de933f269c38089a8907b20f44cf89cb936a15d44d9499f97ea24643eb88698ea60c244a7483d8ed61d9c4d389a91332250c4cd83091ac2302c47e85c111962e845e68441133d12b641e90f284471d743b587671a8218dc2be88690cf219fc77289a319721a9c11184ad1396258c4e389bf138226cc776890d121e2ed44728dc11741272e5fa8919122e1f5c57587531d2a0bfc4bc44ad9482270c6dd914484473b9425682230aea274c4ed8965136644ec8758f9484473b944b389ef13d2272c4da82ff0ade088a65cc67f1a8218440c488af915e32e2434c75d0ed61d9c31b88690cee32aa731c5b10a89390e4d58a7f13212d1e6288b469c2f235448d45a98b52169c5c04df586b63f6a6e2c18b1b8a18426dcc08d001d36764d386f7226626a40d085e90d562e845f5869d1b66238c20284bf10f6129a303c6071b7135462f5861a91c73a4427688e3176a2e8265cc54520c92a264c08a8919712a764cd85750af6267452d89268a1b212c5758eed15861a9c54e42238d561d4c6058acf21d6143c2868121044609142e84d0ba1f225b2434c63720e6329c1618481225e44c43558ee5134e250c4b085e90606298c5678c0b11ee23f48758aeb1196048463c8beb0e061314434454b80ea152a65cc57b124932ce1b082950691075e0d081d6827f04fc3f34b2d90f6360241ec83d0ea632fc54482f7129d2a264c08575201520f6152857d11ee23f447a87d715d6211c4658ad3150a39dc65c8a8913a628b44c6829b05ee0eac1d98a7f0592360c70a819b103205e441e8d0b0ee920f651688f515a6263453f829b19720bdc54283b31c2a20f438388f7108e2bac1d58d8311fa1f641ad836504f232cc5c08cbb165a169c499859d1cfa279a544ca89182a1c042f48ba11c8226045e6878d0e0611241d785d09a8318140c94cb992a625548778940996728b44c686b705360ecc53f8e15170132ae7a88cab17a61d4a655c48111fa232c4cd89a7128626a418187011742))) (q (q (ReplayFast.packedGroup 6 0x2eee69a8918910b284c4428a14953b1edc4588a15143a278c4d18a1f13760e7c1ad8a9d12da038c24089f7066e24ba54ec317065a1d9c4124a8d844a215c5cb49f785fa0174223c447044926b631e8ebc932314746ad8cd9122d2336119802c916301e43ab48259426287c4a789bb142e3cec4c447c98c96254203cc75d00f1165604d8e748ad315a44f945099dca22c2277cc1d15790e765098a1f129e262475a89ba83e30a6c0d182ef177501e650a8763000607c403c9076840b1aec2f081cd153a24344878907183a2ed44d6885f15fe25b414a816b02e61fe429385290f9a1f2441b88250352187c30e8a8d089613bc10289b30fea0e7465941f18ec614240f8443fa262290a0f8ca1d110a284a03cc76300f207c46a08545087e000c0f8867d0a1201e46a087670b3a3e6c1218329186507c63b1800303e20cb403c85090ece1ba406c85450b5e3e6c5e687be83e31d8c03c80030a1210fc31b87670dd203642a2854900da07c4194906b0b5e07c455d8f9b2066165415c81670302003c20884411432216c30d88c7119622f448d8aff1167442c51541f1a11607c4772914b08e622c242dcee50de628f221fc07900060c5c21f8d41048627da21fc00300f214243b183170ece1ba406c885b1f7e296c2a28549116616bc3df8f8d1cea0f0421f80a0878300d41e081c51b85216e3b386e901b21a342a285af1f361efc0c390fe80f31d8c03c42d1929e26246ed89ba80f3000c168867d0c6e1d9c03c8a4921e601e400182d10cf6276c4f7885b1a1a15de2bb893a80f31d9c00182d10cfa142431b8079143e268c7728989225a439a458ca3712ae26448498e4280f3287c31b850900060b4433d867d0ece0c5c42d8a191a1a30e473a809b142e1aac41e87750ee60d5c2ce82bb00f203f42cd8eb10abd216e16888b100050b46284800319361d8c6758a49148228a44f786f705a21a1c4ed8767188e3032168cceb145217842848a4119361d8c52486f7135e000c31b895b0ece1584623855f00fa110479488c7119a22f442d85fd02ce31f4168899498fb0c5c63e4ceb8ec633ac5094d03a19622aa675c509110b221450f4cd198b21dca64dca1d1346000c64d85090006334450f8767188e18dc3d68a19129e26ec4818df499a314244428a128a131d9c2844cb980e60cbc70f4cab97720b3a654c15f001d2f963408ad085a3068c16841ed9fce07b2284ca1500061edc5f2867520661a0431b8509135e292451d89db2102271c5fa8919176a2e8459f84410abe27fa284c73f01b2000c3db8be50cea14242a2859d143e3eb44838ad3194f42d450b4c7d9a1a3a32284c0030cea2f943408a1f18fa2b44553890715a6142465389d522763902653cca7142d142651185091c81329e3588701181b303479b4c7d93de26d44ce89e913ca27c45ff86b11e913186005809e984741844ce4c039ec225ea5ffc9e90e0227c25f2c7ab00052f366c68e8892ef0ba44bb4bb781060bd41664b8b976a1882407c29b06b63a541cc880e84d709ac37d8f0c968f06343084839945e270c4c88c3112ad08ee1ee83df0476044c41c43b589920ed2596c18722392c561928dc4957f17a46544aaf825204cc06343e987d21dcc3bb8f2d0d760d6c4e14217864a085a1bec28307f1082e1be820a954f268c5098a170d623a544dd4a9d87da1dd2544ca29157e27ba38cc3c50e3115562aa89da94b3023c00740038ec6000a4ecc9bb139b20c44d149ad9196239437d8ec3047a1cba001c75d000521e643c8e40933f278c2bc892e915f33646754891976e21ba445cd0d1df233ec2e985d5161922267bf8f9a8007000c3dc488588e62862440ca5b1cfa405482541af835e3fd2434ca41138e441c4d748358206041415d46ef924e24a4418893a8d47010c03040038006287a347c441162d154606c89f68417082c0c08d888a730a543fb42d5917a212c29c886481ff0c940c381f28007000c07f85b110d215120f3c8331bb1074618c819d9dba23b4007419386b20bfc1ee40e393460a544b6400383ce284c50e8a150afa18dc001868501c61d9c0ce8193123230745da8a17184611d45d040f381e63b5a0cec9d50e021e340e890ce832722d43c640ff8aa2286a071c1e700061a1431b857d032628c451389d9148a17843b38a390d621c040ce89770ed626b407f8eed08361054486890f120e2ed446a8ad301c61a743c784ed165a129a0ceca310e022914358876b135a3d244e283250046231c48b8b9d0f1e29fc0cc839705b6264a0c9c1e7142628742a887670b82079c0018685033a0b54347819309ba1bba16ac1e70b82000c342802b05aa1704342868f8c6e1a3c35147ef8d8e0d8c3ba419d8c6e28540ce8a168d6720445c046a38ea640b4685468f94b624122aac99b106226ca2a8c0030d0a4192001c003143514fe4638917173a2204720444f8e12113c30d453b86220b6a0b7c16f14d214d2125c0750a8d0926271861a80071d9c001423f84961e3c11f824903b114d6363836d0ee910fe2af84078622116c22b8fe714b106860d0870b1d850ed626685fa868f24043ed88f715d60dbc7568776868b2bac45e86c51c1e3e72151c26d1d250a361b98ea28007000c50b4203845e3b8a001ca15051a079c34786370546000c4a741d18f1a245c4688aeb123230747a18e851846) (ReplayFast.packedGroup 6 0x2d4a21fc9971c5e26321f6c29305ce3ca20f6c76311161edc0f68f3b11cd07c6792841083db222c0f881ed0f6e1dac1f685d30b8210fa0f6c88b0f6e222c4c8876b0ece0fb42e0888b03da3cac7a841ed911607c43b583ed0baa174c18e8f7f0b2a41440f68f3f0aba1d5c2cb8d41082110fe64f8f190cf60c741948333087e2dec7d7848100321bdc891894312fa3d2c48c81a30c8a11045c54f7f863a31da5ffcbff13cd3d466c48a1f21ee458279dc7b311153cae1998c769a7b072c0fc4c31812a0c8c7958cfa84ff09fc4fbc1b503f1222e3b583ed0b82222c4fb8a1f142a2e4c48c8857179b268c69e89ba951326bc61889c693ef2f3475789f691172f344fb87b103e21dac1f685c1062e3abc3b38f3b2066222c74681670eae18dc3408a892272287a544c919122e30745758aa71512273a79dc317183127de3b583ed0b822f347bf87b113ee3e348398faf09023d4479d894312fa38945c94f8d8d063ba24fbc9f7143d3dfe5e68f7f1f0f1dac828469b942a253c325869a951f003c04f8a8e9cdf0a4c1b583a505ce34fc575884b10ca39bc3bb4443888624ba7bfc3211d7d3d867b087e50f2127de4f189bb143a2624497896d074a0a4c4fb4f6198ca45927afc6eb0c153d2e24d849909aa146a41cc83913550b2e1658ced224d23764d189e3137624bc4b6835911b9313e8848c4f212e1e527a1c67d065a34d23e3ca131432273c3e38a169e7f2b1c5868af49e7712044cc4d899b1228bc4a9865d13a53c861e38f208b3316645d04f3985ce0bbc49f4b8d85ce2e3279bc1890c253b0e76187e51d8631948ad4f3583121832798c76f0f7d3cb612a81f896af02545ab4f2b961a0b7a794cda50eed3c6619a8c9e9def0a7c3e6495d92ba28d2771ca21144a28ac4a8864521293b0e77287949d7f1a0c3ab4ebd8792025c57a4eb58dba2cba759c029004e1bb26edc027031a2ada4aec9c91492290c51e899712ba42fc42d86451bb623145d54ead8c2203643064d518e9637ea226c44d1aa13a961908c769d471eac50c45278d0e3ba2043cbb510ae0a4c04387f90a4e14a46f087cd0c361be43fa41f18ed607c2749c2931e6538be71789949c8719f46eb4e1fa1c226f20f8c1f1149934d60c58d0705a307ec0fb8251039507c616881f112da1eb43db899115a2328633d8d3093231ecc47341f1942a268c4c882d103e22f92485c32d18ed07c62f083ed0b821eac4858c3d12da1ec4509867503e20c5c6e18d071f1207120f8c9bb0bc2284c33a85e91942375c50f898903e2253a650c6a70d9e28ec79f8a3c9323268c168899113c52f963b18bcc93231d8c4c88bcd8eba1efa54dc9451bb625fa4c8c3ed0f5625b454d831713212a6e2e08b63153627cc28e87f91232420a54dc29b131126465f28756916318e462a88c517790b465268e43116228544d182d1054a1204650902685a31eb43d287ab13c6268c4f99027143a17845098d3505a20cdc64f8a9a9163285472188b113e6268c4f187ad0f6e170428e8a191c3e287a458c9a31322278c5e688b099432b4400b8687198a177c09a812b194122c650f8a190dee22c2737c53705592f365e68e698f4a2872732c2fd124926465e689910f6226ba4c8ce431cca2f342e087ab0f62271c4ff8991149139965e687b113dd2f365e6876f2299136626c851a979b268c3b382a50f5612048138337052a2f3455382a518ee1202398c2830312329a272c4f109ca1cc2721c3ed1499387e37b88ae82e71afc0b98abc93ef0dac4fb44ad8d5612b2707c84f1cd1381e04e8fd69c0b1aa47594595801216526e9c3cb1ba5312e31e8c4a9bb719148264cab8656404242dc72b10b508de6558236849f0dfc1274dd98f123e1a6c6c3111b1909ae31c826a83db0c440f64dd38e423faa6e3cc9f2039371631d8ece9b830a946e941a18c7e0682381c5e90e0536f614a8ef6972f0a4c5cb488b862a222a07fc28301fd216e30a885a90470a548464237846e208a6c2c3031b0936ce0e0880496c70d045b14c9b87b2326a6cec3bf1e9532be1888b5c995708dc7324ca786623c6263ec6d50c192eee37c8a6c953b00fc88b4a8d9bd6450a1f6c75d07d922c614a89bb17ea2eec4f945099486142451743ed98fa22c417283ed063a0ca419987ad16f615842af87b700fa11047a8843f1f5e120437b897d1286068c3228e0487db453403c8a9d18fa22c43b387ab0ac201f41f6832d062e0b9450a8a8d133226c44d4897d12860e940d18cab1c812a3650f8a8d142e329c5dc913c951b32bc4bf8f5f177233b21f6d14d0f5628744588c7d0ac201f41f6832120a10fb61f6833720a10fb66158a1f151a268c1f6892e951b26744da89671306308c5464d8d831644741f981fa9b133624325864312ad36264eb8645128d3586683818b03f607dc13e81ca98632654618895a994f28546538d3d931230c44a74d359e0e2b42698c3290ead34ae322894e9a0f06147374ceb8e02297448b878e97df19140d182ef17de2ef2653c18b065a39ba64dc2eb05e2248a63ec07918fa2d2c8134c7d93461d8c03c84811dd2409a5e6c90d120e2b4c6538d3d147a17a43fc43ed87da26ec4b68bcd143d30ce18b8c9e981b0cdc64f4a8d85360b9c5464b9985360bc45cc4bcd873e27da175c2e705d624a2168c2d114312a763b18a9d11cd)) (q (ReplayFast.packedGroup 6 0x3140328073202e2d6400781cb04fa023401681870506329c5b686730d0e03fc00187a90bb909f622b845503e3176c3b185de8397072c0458017066203140328073202e2d6400784570f6629320e5c0170662022c062806500e6405c5ac800f0aca02340168187050631a4653408d8846126424a868503e1022e76c8881011e405c13e8b59001e115c2af808b011a1a1c0018ed91102405c13e808f16b2003c22b87a90126025400b85dd01ff00e427c81cb092a03fc211802c84fb3e642468ed90126023c80b80950662005c7a383d704fa09740f980ff02fa00b40078423095e29421ebc76907ad3d1e1e2803b0dd3116c7a3448d9f3202340458ed90cfe2204049808f0d0a0cc400b86e9091a003c815817d214206bc01d8f4711cd123680b8ed9012a2204045808d0d0e000c33f8017001a115c246849508462aec016818701fe09640e55017866201bc0a28c8a891b123420884cf09ea12e27ccced90126023c19880171f3240ac22b8495202e0cc48708c8b028a4392870c33100de02c4879502b801e05f40d7803b08b6125428990fc9f333b640498095011e022c1988017205602c40a28f9900764394211800f02fa06ba7ccc0391f32003421181cb01fe00b2815ced91102023433f90a10d0e024c3428331002e322c03790f30846432c0be81af00761ee47a3c5d70abd3b6676c821780e6152473e84db042d3b66634808c96b305f41c4902a93ef2934237c7ad11cd0236046814301263b645818a4c811b022c198801713ee322c874846f0076116c22a90e1001202340e583f703f111be874808b0662005c13e8ca703f205f40da846f011e088a4fbc08b0662005c039806500de02c45ac90cb1e8e126422a84570076029413e89f696b300340be8d0716b200ec870845b1e393d1e8658423157600b414190ec81170cc400b867321e2022c01d845d21d2126c03284fb16222c3c052408b8ce60cc400b8f47011604cc0a1800f19161164037849b09321354879cabb06fa00b2878c1b704fa07e2877cf270eed43b687581f907f20b640e550eb807200d413e81f9161a0fe2874c331002e322c24d8499028a1354872cabb201e00b2237c1cb007200d423750e1801e02940be81b103ed11be237800b014935c635d8d7115fd31be045814318dd3bf662b81b91e353a1618282991df90aa645e8e8502d61c9457585e318422e541da82a906e621943f48d130b55437e332860aa1b70ca46604f9780ea0cbc7cb80c89423147c50850d5992207b2868cb93169e450a713c36b04e6389c1ee41cf86d60e945bf82251222213442b87db0556073c6fd50cf90ae089285fc97d1dda257a56bc3a515ae2f1a410c821113942f617582c8a1770bc449c44a9831a1832089c6671bad03a608980e9095142e635b86b90fd138de4a2830d125138263608e089c67144413a88451139383e1ad8ef51c661de25d1c1bf1c6e2e8a5e6c6610c59213e5e68a148b53213c2d48e0ea16f058c0e14ff3994e057c0e54d4781aa0d3a357c22f04210e6e13886af0e5d07fe1ac8295073607fc6a38cee956729840dc90b51fe62aca85ac1b9201141860489060a1671abc137872ea157196432d894694eb278c53a8a12a14f268c4c483991375429650a86411431427655b8189005929561798a54a127198c280508d942a191c4e7485186b2214280dd01b14393fae7f58ad0a0bf30bc4d1503b8ce640ea3fdca17142625b43fd894e9823417c4e98659145d1f1e3e389e28ab330442ac88baa1173e943a9508583723e7a840c66b000541fe3758bf8a0fb19dc7b75079863e005c13f4f5da21a3d744914c6b866231aa56ecadd0ea52ab634e8aad215d41d651d85e3145139fe22c841087e30fc41fa8e7ea0d727cc625cc4b1425419e28c8746a0c30c5416e505f8c82191c4eb481b903629b24e8c9d11429416e142818703f541660c1860c93a318ec32389d0a0a701cc160504f86563e224bcca2912f22e9c4ad504d85060fe40f282388c0b181406c48979366260444b8946985f262461789baa09328e451386b1148941163298655128d41060db9008a07706dc3195023931225b4149836b2045369617d892087db0dac1f6477d86d61df414982e71b4940b64628f3e8207052408181070a8d408e6d2877ca03b15c44e74f2d80763c5479648899cfa01cc1978889065e296c06c8756a03727cc4c489a3125e2e64484c35b1212215280acb0300363d0a808cc2b121a21344b6836b0555402e2348500886f2ad467f818f005610da7fac1b906423c6c62b4feba04e3f6e19788a89faf20d40a44fc989ae146a7decb7300752f665ec878c97e3140c283862c84ab0954128862e84b7095c12d862e940328044bd899717e224f27d9c62b0e8d32660148c989f5f38943c74fad8a022c34554862e9c2f1a7470b878e9f2718c4316825f0e4d3e4633881b70c613dfe6a18a1e9ea30e946494f3b8642315a280c6311e2a18b227ec50109fa18b2282c62f0a0a18c2732cc9b1cc92e2e5c5893a8b2f165c79d469f8bd21a7a79fc64517553cee87089be99af0a4c66b48cf8dee324a3e4c8cf13a21f245104f258f222d3c3ba457793de15dc4ed4e2f810624a270fc00d19fd35064d289a7136226ac23989ae971724cc49b847312612dee70f89be96a704541ef488b8c1e08d430545979dca) (q (ReplayFast.packedGroup 6 0x1a422f8db303322d2c3db888f05ca146403e8db50aba1c543b69021037a16744c48a1f13760e94167885515d6268c2bb877986b61de238ac37f06a91466028856101ba177204cc66916aa242c6ed87b7006a026414589c313ee362c28c8c86889319a4007862f0c621c54402809913ee1bac22449f781ae435a224c6690892223a4e1c0990c56070c809813715e9249e04b80e115ea014483d806909b600b23aac7371bad14d659889890eae0cbc49789f301061eac50f832913760e9417286f10e6e1cf43c7891910ae0b3c0cc81d30c1618c42058c450866409a0e9c7b1143a2cc44c48757065e24bc4f980830f56287c19489bb074a2b6c4a782e514261d54378870f03a61e3c50b8919122e1ac42f1885715d62a5470b8fa7153214d45ca80f909920ffc14f8a8a8eab1ec43ab832913762cc43d5832f05ca262449789f30106287c1d2862f03320b3c42b8919169a33345098a1d0ece1dac50b86b12035074e378870f0f1e285c48c86b10bc6307442b8b1b0c02074c16744499a5a2d540c282b5001e1124280803b08be1c5412a9066889302646ca856085c32abc59b80371ee90b2e0d184490df218820dac1b51da10a3e6de91151c35065612d90b682bb06542e0856100fa0a3c8a1859d0a8e014c5978ae502b90a3e5b6890c832b065402985470b3a4342025c04b00ef151c2a484db0872002c2058cc9013e04d42af404b851e17042af856100963fe403b840b005210e2147c28f10922b4c50f8757066626ec5a68988851f1d5c19989bb01561d5c172805312da0a3c156829313110a3e1b58a1c832b2e4c48c884d143a0576615896d055a0dac1b0899881571e0405540d990e22b4c43a88571726345416540ab85c2036477487a50eae0c84055815d00360b9456d87b30f6215142a3875d032a1d542058467087200a401580771dd617042ee8035051e07d40cc875f0eb6287c6158dd91232215c4c48dfb05920eac4cc47558ac6157c09a89f6832b07940ca8c8d08710656014802b00ee00240ca42e181b20b8421a842d0eaa151c3bf818902fe00b43c3c06b001d1dfe3bf860c8eab31043c28f34815703643ab83211dd202ac1708433155e1e042a38a511ee90b8606c854518821e1479b40ab924e03647748adb0eae0c843d287b30f621d542b18561088217043ad875f05c228f43c380ab138528f62098a43145628d451e863910b63a1a4e1cc4f12322ed44d58b63142a270c4b78c0912e926ae4d589a510de269a4e1c787189e24644268c2b16c628545ac89bd1812270a539c1351ee91d5603e80d915b61d5c19087b30f4a1ec43ad875f05c3287c7728b8d18a2425c3c740d98f661e943d8867d0d0e1d5433880d9195629cc04a8d0d14ca2abc28188ef1cc637a42ee8bd107a207bc1704a738c6e1ecc3d28a7318821514557807d0eb6287c8198b2f1dca216442b88cb12323b0c2e0855f0882186c3f2878e94e71e943d98a730ac6157c03e85c10eb6287c7618b8d92322db642b8b2f92da26ec4c483a5171929ce0158c85124d036606c89278f0215123c3c93d126624c449b892716c6302206cc6710eaa1a1c33e8aaf14e62cbc06c8c410f0e3a2206cc7a50f661a1c3aa8671155e026c04e8b6d0abe151c03a80d91bbe2f8e744802c81b3137421480d90ebe003c2ee8edd007230f25b6c40b166e003c01c8edd0ebe0f4a597c6870ce22abc33e8a7301362cbc2af8c85005216d403b8546965f19f4343875d0ce22abc539809d0eaa18dc3d987a50f6217042ee8039165e1e042a34b5985fa3412597c09b003601dc014802708720a3c006875f032a07cc0cc875b143e40d47728a15180e42b47b84aaf9aaa1582539c9f714a300dc09a90fa93ef3dd404f8547001616d421c47a18a923fe4025800b0e83158489b856282bb397c5658a79009602640ae85dd198a141c0f58fcc8d7b1af475b45218a422f422efc18d0059176e0af8ce8896f1b6c5fc44af82e2194435d8dce892f11142248a6e891b286450a8be3143d11567938a1c888f1e847fb4423891600721f8c36b088d0f5e6f380730f0e0b466ef827d885e1532111c6711fe907c65d5891318a106f62cd8b6f01ba00ec0de800e839713f425b413f87ba0f7c133813e835f00b45798b2e81ff005c19890f105124064653803b028603fc11a822f04662abc82640ff802e022c14483312032329c0d980ff005a06540d78ca908b2109c24b874121bd06be198806318dd03fe014802b0a2e065421886eb1f66125a046c331002e3fcc0fc408b81160cc400b80c5202e31ac0398065028603fc0e581af03e2023411181cb011631ac0a18017066219cc878803a844731a457884991e96135482d802c811b022c00b8331018a019407f8c6b0286072c0d781f100e631a40458c6b002e0cc40628065202e01cc04680ff0396050c0d781f1001e116401d8dff15e20b446b08187005a145c4fb41f1844615920e5c0ff011606ac0e59017002e19cc22e849b0a2600b40c38283194d072e01c808b18d6050c198801703961a1c7df83f107ee40f469e41cb8116005c19880c500e6293207fc08d0116005c19880c500e603fc662867f0d0a19cc3438a7311cd03fe0458c6b0286005c19880c500ca07c40d78223011631ac0a180fe835f05f40d7803a81ff158c0f8408d811631ac0a180170662) (ReplayFast.packedGroup 6 0x1044259855f096217720edce8d196e41ba0bcca15143e19745da87eb054a17d423881cd003a215c41781a305962ef431087490e96076c134826f08ea24bc00982f503ba382c40d817888eb1ecc4508a4303da11544f1847b00a611d42a0447b8652371c0efc3f50575076e50a8a1f176a068c3108bbd0e960ca43d98a1d08e2073400e882f03be0bd44978a4303da11546db816708f6076a6dbcdb713461f746a8c3570571077e0d18857105e077c54b81d900260eac0b3892f1b6e268a3c1cdd9143e34743318a150cba07345da8857105e1cac4dd82730f0626247c282ef1aa22ef23c1c9bb08e2073400e8a3d062e24bc77d81670f060ae26ecc66308e2073400e865d105e1cac3d689bb1bb2262451e8317125e004c1838bad03321e7416d4dd9839a2ed442b82c3109e1da48734dd793122a944d14dcf8ece3db43524d098bd634226cacfd5006a3cb2116c17b045a440a6b2c4591ac310942494d598ac62a642af4d559a7a400c4824af78c1a182c0c68af69a7b267c50d4d3b8cca34a65f885009a2b199c7c44d058ce20c943ab4cf3877a00ea393c62f0a0a1c9a66ec93d05f2265a5f1c4dd09be1512484c32519822aec5f146d18e1e00ac3688747099e33720dec909037933763b486a5041e35b2668c1b90cda35b265ec9ed0b42283265ac45f208e401261dcc4711d525860d18c3a8aaf257c4b08c2b0aae1fda656ca191953284c328894e8bb3175c2ec845f207600ea64ac31519f532363788c94811f2d542af8561011e024c7de8ff0990f1c446a4455795a62a14552855719d932060058ff898e3057c0e14c6f9cfa296c26d8f8298d305ac0008e4f055603d466e4bb187960f34842803a955319fc8274a61802e343404a8bb102563c7a38ad0b50e2a06e45308aa902660b7a126c78d049a1e42628c9971caa26120a5c3cd0075043e0a5810e989f00e41ea4c3d862e0aea610cc410a8d2f066488da304052e9622f866f14f2108e6628f4a83df2d2c51e8ef9012a07bc2118564973331c44f24b8d8caa0ff217bc2f703463c0a276cb350e1213b431046f38de63cfa2b7ccdf222d021647a8a8503460bdc47e88cb0c9218743a582cd059204742f586210fd61f642b78083010a37843e28bc103ad2db60b58d1310c92d9e17f8224845b08b40fa48c983461e3c64989190e9623225b2c78f19e6388a285ccd10a1622fa1f8c3a505ce0a4c1f84b63865a223a5acc4410ac92d163b48a3a966f2d143ab4b1b8a92136c2a34aef8f6e0ce2562c093011e3ef40074a998aba04d42804a6997e2140409a85628237223c18b811a94933f3c1fc4a43865e3e5c0398555018a03243d98df8947b0cbc5e88cfb02523f5a4fbc45f177e365c27d8f9293873df4661492799ce3dcc3184755959635240498fe48e2b298423281b90cce141485a8f69001e313465a8b688ddf2bbc3a946578a8e152421a85bc8aab3e5c4448a5b1cfa14d626d85bc89ab1dcc5348d28886f32c42ee42cf99ce11946c58663194a057c0f2843680db01b40e9c7ab143d067e01385bc80db223c18b819f00da026433487b71376284c4c481d30a6a29e448385c115a62d320cfc88f065a0c5c3c4832f05ca01b404c87b709aa1dac4dd8a131312253c49789cf14060e9429a80130cae2434483891115d63074417885715a61f6c7168b4d1602170466685cb0ac201f469f82cf0e96067c5cd8a6d027e0dbc3e544d5911e0c5c197806d01321edc26a857d142627644d1892f121a1d5442b82a289ab1e2444783170f6e12d419782e500da13544ec89a313122bac6b244d58f121dbc6668b93122e2bac377855505e315c44f942a3937626244978b99134501b63348b310cd22b6c3d5859d0546223c19786690f6e1ec404c89bb129e26245098a1f143a074c1d28b670a8e15140368413001e397c5b989cf1cae10e432b802b09aa0a2c3a386f10e1e1e3c50b89190bc61ac484d42a38f56046e3d886690f6e02647f58b4b0a9e26ec50f894f125e26244f18a13143a0bc41d287150afa1dac4d1829b06b61d542d3892710c621d448c834b05462e4c580811b027d249e4c4892f13760bc44f1885720be066456284428eab262414d89bb05e214d479e9145121a13c442b8e0b1902174238ac6690f6e26ec4c483a5143a02645098b4b08aa14d44838ad30f1e1bc46a485778886278a29ac9d9184214663b48a16896b34ec5b19096889332f44ca425599962e94167424b995a2922051c987074a26e204cc099030a34b43348d07065e2adc3f987370146092c65240a38fe6092c81340998cd22cc404c80a308ca0264334844904aa2b42051c669179a1d540514449884e11645fb80a284ab02643348ddb17da10b4477802c8397271c2d089b4837b2d8c66540a396ca2f3204cc0990cd2003c48580a3006a06f44fb8097038614d431741bd814600d401b87ab0f620264334800f1216376c375802d0c1610c426884691a4218c40e18ebd124e1db2051c0990cd2242c6ed87b701ba06f405186eb005a182c2189091188a00e414541bd8c5e14146ac40dd979a1c4c84940a38cd2003c03480290f561ec404c890b0c56368c18b832f0386028c01c825b00a2036c06e84b50eda1b3c35240998cd2003c5aa84490132140401d8fad1e2a117c12a825b20ce1a9c36d86eb0d9e1b740e587ab0cd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2680f89e690731dcc54a890d122234dc42b87db10721bdc4d3898d1dea254a434ca3315122ee44344c6d8c8a2532626c3291b45290e36a86cf0f7d01ae007806b0a8d06de0db8c90947b366c3df426997ce09a463648cf933a27ac4f88c231306279c14d88ce8b2b0254191801d0b2a28f48384a378ec228da466c073065e00747cb8a5b148632e421a8de5119a0af2618c0730c312f960af81c695d3025477c8cfb15d239d25b7d0cf1cb1154e2a98790964b0a4c0b88d3892f719bc6c848ed964a0aaa3cfc22506d63222302cb7f1a4e0fc22cdc66f161e1e943cf45938cde117c6468b0e8aaf0c8c6868a650b2623b42ab459394ca119c68681371861155e7f8855d1899118e09b8fac83d702ac0f543858eae1d8c1c2876b20ed11263b58078870b07b43ab86050a8a3e6c3ae87630cea1efc1c2818d05710bae0398df2851f285412ac8b5143d084e0288212849701443b1875d11cd07ae3ab81b786661efa0a6cfe50c6504e6175892512be0bf44bf40e192c60e944bd4051836e1bc45f2867119220c8419982e51cd611d43ae8763143a1efc38980510aae0384318846319d103863b1819901c2170409c876b096a30ac0a68c93089242fa0a6c9c912f6092c53d4139920e2b4c3c68a1e81c306643b180e10b3a1dac0a6914281c3151c6c7859a80a306dc338875d0ec6324419987bf0e7601440f5862b093501463388be5036e1d743b18c9106661efc39d8d650e7a3f941908475143a1bc41728e6b0c620a3c3b58593001e04e4070848704aa07d42ce854302ce450c028890d202201f442b8b2f1391164e0048ff9218e10bc243822d1f362dbc016428f8ce22f940db875d0ec6324419987bf0e7a0c8423a8a1d0de20b94735859304ab1d8c2a28547090e014c3b581f51856059c12a911f139225ec1258bde84ab30ac48c884d055e25b20dbcbe519220c8419982e50eba39ac33884750ec60a3c0db8c8100763644317862d033206cc0f484590ec61d7450e87bf0272120c3a386a70ed623ac0a6c4b5121a215c12a4139801e03843b185450a9223bc865814d0ed6164c1e781389903117431981eb093614543df428f97ca155c14781b7836e3daa2abcc91064239ac23a86710ec6012a147cbe50ce2324419083330eba39ac23a8763143a1efc172862f0c5a07a4147803708d2118e8488c80851f1d8c01d8bf109fa118c622876b0d4e395c61590a90a9216740299143051e241c4bd8d4d0aae25a25f2cbe508ea07b26c8cdb7161d352e2568a7e97cb2f943db8be503da36446f48d4b14f23f342ea8fe49a971d8c3b581ed1a96088c25a875d003637e41328da505ca287455389110fb625b471189ba9bf3006c6f48d4b03da3644111867103f20b943b1876b096a30ac3ae8a1f143a2a9c6b989889bd31d8c3b581ed1a96088c25a8c2b0eba37a26d2c7630ed607b46a58223096a30ac338875d1b4a07dc6f4c199143a2a9c4868857131242f44b64da597ca07b40f1873d1ed536463ae8d4b0ed6284c50e8aa7121a285c2f189e313e6147407187f897cb2f9419990d497bf29ec1b58e6517bd352e73581ec9937388450b4b8b88ca18b21c7c10904660adc1c748c98dee3d4226ac61512c624fc4bd8d4b074a232220ec65d083a13520e7c29305f6073a257c2fb14fa0dac257890c89ab1aec26a4b7b96f6271a434c86914652b965c5893c92472b944948da512452b96572830105fa2512572c963060e24fa3eac989129e285c3ea8a18956b284c50b86a914312a3e33e8ee9156a2b94006800b18be115c190855f0ac604d45474ae58156278c33e8ee908852ad6752867d01562ad43d98c9b03323ba46ec875f131225b414982eb11ba2b9482f4c9b81562ad40f687b30cfa3ba43af8c9b1bb230ac50a88dd13c6280c424851f0fee17a46cc4c9b9dd21ec41908c5f003607e47ea82531b223da400742eb99360bac4b14dd98cfa3ba480a4d958f4a287a55ac75f0f662ad46738f910eb6376255acde90cfa119c6008ee908be006c3d88d9506421bc40558465156a062c61589a311ba26244248ad30f4a29fc50f4de988be02ac33e8465156a079463b4dd98f62157c6638ca2893f128c24f4dc78902250a3a7c3990e9d308e61189f09a9b35344b74097812e003a508ca1113e1095612a89889b6f19bc22f8a790a0e35623cfc66f08be1efc3cf87570aca3fbc7368093067135ee33b8eb487e70fcc3a34cf980de35ea66bc4230abd2efe33d8bbf08be362c27d8f4a996f0a2c3a346e780de0c5415d406980d2003a254c6e70951313e2ef82b8984f19ec0d7459b8a8a309c2cd4c3f801a33a2594c7570d021efa578c5050c6233a48488e1e83df0c8c67d8ef9165207ba37cccf90ee5092631c86f904921cb24b5c037189d259e4b5896312f6257c4b489670b8a16847a7474f85361d3c665483599ae2d3240dc36b1d391e0e038810d0a8d14862338bf10abd12ce19a875689631d7c4d1447b9f922bc223ac33719210f0637b8e5485970e945698a850f1e396437886f703323dac50a426f820200b20eec7ad143d076e41a814682f3198c23881cd003a19745da8dd9143e34743c1832902f2262429081db03320b7c16d8c3f1fce0ae415d81850c12432c2308cb10abd076e33183290b2a285450f8d1d22221884303844103b6061430483c1001e) (ReplayFast.packedGroup 6 0x33fa163cf7f13e61d8c54d41e58dea30040f28b6508fa1bc41638897059e18ba44bcf7f03ca34ec5b286f1112e17642bb48979aa63dfc3b181e5058e311c44b87fb1431225e22a88c4858f3dfc6a9876303ca115469d8a19142e2d943788897188e0b1c462c8c1121e1dcc50e48978ec6115465281670eca268c6c5832d062e225a163c1e51a762d946db87c683cb3dfc4628f7f16ca11f43788b8b0eca268c31781991aa62864172807d05ae079486581b31376253c4c4827307320a6c163885710ea330c50e41e59efe2d9423e86f117161d944d18d970c5e354c3b18d3b142e28642a385490b3a136c2de84391d6618340b381e5112f225c49d8929124a24843558e0e912f26ec50e86ab06b61de44868911105e1f6c5b788969a7734ec6a9c7a51efd34ee3df89bb143a0cdc5b28557142e0b9450c86ab1312253c13989c3938629aa600c47d0ead2fbe87a8a168bb3176453c4b258eae0cd43df482b90562eb254dca03129e285c509898912da149435485e3164911f67bf87a508fa1bd63d68f7e88fb285c50c8b650cc6311c54d86f5143a287c4e789bb0ce2253c3318a130c6e11f47968a6b8eca268a23ec5e3121a243c60e88e50bf611f45354be1865e3a1a42dc85b14692d964818a18953b1e842a288ef02ce2e7c85185bc953728643378902935723f447a88cb15a6245453f89aa9513262450f8f7f14fd28b6331860a9063211c575835b1062160c1a74a098dea39e24c6c67316ed099e17d8267074e1c1c5b249759cb21fc470a8d5292c70af40c68da705751cee030800115391366219867b093a126427b84d88c672b2c22f849b05ae1cec319495d84b63d343a3494d99fe183c305815f0e6e300249fcc41071631040c682bf188206342db8af30a861842479cacb012634ec2af48c58f36158226ac971127e1e244ba864509a9165e2cb8efb122d072e4ae8ee50fca25340e58a8904e623142d09063130623cc4f483a5180e1aac2bf8e16918b261c5049121118a30523f2c7e512fe25044c6898f07ce3a0c37947e592c61f941d2915b17c22a6a4b1cee516e22a5448c86ab10ae2ed44e08a2d17de25524afc293074a35cc53d44d592c625c44af8f3909a92eee2d287e882e71aac0b946fb8df62eea79bcc1d0ff2453c149898e9e5b1aec74a4f1f881633fa588c67116213c5600f89629dfb2eac489c9131ca93bee45e8aeb0bf61dcc6ddc4131b750bae19582ea9ac3115c6b04b5387522d4a539c3151bc90b862a3854505c22abc539855e9b4334341918095003a031c062812b1b413bae3b589a280971a0c7578f8d00953b6603380c49767005c6868bb320f23314095803a9907169464142d985b218d2768c09b06a9145628a849a891306e47d0866b18ae3f0c099803b1fca094c13f903b09121d1a761c01b20312bf64848d9d06322b8c76e809d00f600ec230842915f93af63d584809d6f119c04e8fbd00f53ad62b1855f012634a2562c46508ce2b1274eca130d62285a746c42f0a913a267f38c949d0f01cc7cb8df29c530a1c01646af86ee093c18883b916260b6c072835504ae058c3578b3a81cb0394096800881cb013c09680e4966b2cd43848e289cdb3c6c16d4e658ce6000a0bac15302e9398e1768e5f85260eca5b3c3a516cd091e20982469cb3172c1d487909caf0dac67b4e4f8a221cd2716c3231151389e22f8cd70032388e1998c909c3f11d46f3cfdb11992f6e18b88a908ea01cc6f3801d018a3e5c5ed809107ea0522703c31705b62b1c0998f64814304cc05046e38cba29aa26cc4d90dc537e655785489bd30c8459b415d8f623e3475787b70272057216ac16b05aa139a120c4f104821fc26dbcb0300322e926d7c3451b8a1f9a6d2c3a70f1d298618f8a609b230a6402c82ae85ab1d243a682d48db31b6457b4d658c1a2bdc0c680750a8e16dc7cd876c94d329a42af4d4d8bba158269cc09701af035c7644d3786323bf2693c6371edd32e655f857f0ee52f7e3318a1496df2d244a7413f860e04fa06cc2c301b116562ab859496c70b9c5b74aad854a2f7a4d6c695155909262f082489163178445848dd8c2a26b240dc2fb1c4d0f9607188dc82e719141f2411b85fa206a06fc63902e5036e5b1811a801f036c00740d781ae003a04dc0df001d01ee04d800e80c7018c007406780ce003a032c065001d0136026800e8017002c03d40e580160392004c00901c9027e004809e8143002405040a580120292586c79b14ce15dc65c8b0d1c0e0b72586c3cd161932e65338c39218125364a685a11291072e0e589b894cf325404a83cb198e15824c2ca630ea619244ab4607802e299a0f5cc810daa287475286d50ece07ac22a8c810cfa3ba430386cf0d4e32e43d68139130a07ac4f14cb98cfa3ba43df8333193e15da0f5cc810cfa1b3c65c876103d532e66408ef31902452433e8f6e991b029c2bb4c898ec2287a640c7610c0e2ee62408a438ed2268a505c67b1edd0386070895e930b25b449789bb00ba408a47dc0710181233e47d8929128a0bd44bf46078ec2181a44bc897133521a62e28985074a26da41cc64514d5181e3b486d90c0e436c52146078daa1d9c36786a7121620e4303875690730b941948317096a36bc43488391512233c2d08a0b129a19145dc48cf91e6233a5dcca0b129a26844dc86f703e1)) (q (ReplayFast.packedGroup 6 0x2bac1b083cf0eee3bb4266881518f2211c4258295054a309415882e506060c1407b894f0fa21fb43f4880d100620ec39d853700b2219417e839702b6421c62b81171469056e1d683af02b6351a17eccb316720bf40ad496795d60d840f483cf0eee3bb4266881518f2211c42582950afa33dc2d28cbd13e21f443f687e9100620ec6e0850d184a0ac4182873a8a1b2bac1b087770b4a3bb42668847052a14344b3498f9a9e32ca4c3c361052a0d2c41182451a9d259e3c9886490632974518456f8cf20a2418c81fa8a1b160c689815110450f3e57583610eee0f3c5098eed099a1a9c42582950b0216942b78ac302ce08a43f4850d1432236469687af142a26ec52e88310402344a286c36115d616043bb8eed099a1694425856f158608a43f488010fda20ec14a82ad0ede1d8c22a83cf142614c40f4884718f21cec05390290a1915be1b08aeb0b021ddc2d281e914360f3c5098eed099a211c14a82e506060bb417f8305129e26244dd892f15660f0c3d78cfb142a28644f98d0918f21b0c29287ed10ca20ec2f6856e8b031d8c50143cf8ec6280c1e781e915d60d8477687771022133450d85a50fd216043d789ba8b03212c1b0829505fe2e0c6e58b6c879f2bac1e741e983d216045758eed0f562864438c6bb14251e4e1148fe302a907a60f48a1e84a309440f490b088c72fc4231458190962bac3c9875705ca3bb456186a70b011e4e0f48aeb06c219d450f8a1918f20a2e3b08a1683d307a414585cd8f6e26ea2c0c1670c1912865758eed081f1d9c74e428b95d60a2c1e7d10114310bf601780d485172bac1b087770b3a3bb4353828b10960a54509801f0cfa18340b38d2485172bac1b0825105161edc2508a18851707a44dd425195d60d8487741e9908e2bac14a8a7b073e2dfc3538cb3167207f417e83cf0bea3a742c081e904a2279c0f685e112ce2782128c3cf1096227c3c482a50682371c575829516fe167417e884b06c21a0c3ab854705ca31ca0f4c3d90ede0d04334870f1ada34843528767081e373c27e802b0da209441458cd103d211540ae88a908d1160657585cc879f2bac53d8295108e0e7c6c18b7f099a2ce4076884b079e1fb45618cb3103e05446e08176879f0bf417282fb079e30644a843cf85fa0b9475f42fd95d62dfc423839f167203b453d84cd19660a546c1884b06c20f3c01f87ed0fd22e0440f883b1002201c50c8a7d0b02309417e80611eb614dc06a802f02b621922c0c15102ee2dfc076839f054a0d040e6913121ea33bc6a78871005e1bfc56980d50b021e4a1e7c2ad05620bec0a88a190fda29f41e749678b062192201c0530562059c75641558bf20552200c401080524ee2d286ee92533be471e8cfa922710947658548912f0c847c448698cda000a3bfc495093a117c001470b94f22b2c09a809e8953296c2a2854911de0064864802d08ae225a23fcfcb14b10f3e40f8176871b019c2a442158466305a0c6c18d0f7d028e3c680a30f1d06860d0870b074e31220c6c0b91a6219bc4c840b9871a32847c38215031a02e400c8a1f09520f3c81884551a86333423f878c89530e340c68c9f063a278c4b68a030a3e0f3223fc91715d6285c5f58a18831b0e345dc867b0652341c6268c810c1a182c0c68431084e2aec23f802c879f19ec4fb40a390d2028a1c6c7bf042b1d7c10a42918c8a246448d8bb511ca1c0c85987e6842b414433d877f042a19ec7808019204e115c66b42158ebe19ec254875b030a0854613838d1e0201a47338c3d05220f3c81380190cf6335c5df845b17ca16ec131803b01af3d5c06b489789ae12523eac07312c511fe0348e6688fb0ca43df43e79b46026457741cb92261cca05cc47f0a6211f4494847f08fa287c0f28f071e3202e41f3898712fe1dac7a489a28173287c50c847f0a6211f40f28f070cf630340e58fdb1b4602e444b86ab0faa1dac4d18f491e291f5635589b90faa259a0e5c1ed039631b45034929941e07b43b58fdb0a4e41ca44bc98f1382456c4b98faf12a91f561d290f5169e1e3a23fc2c713c511f62988a1f1432285c7808a1d0d5616845f5890715a6392423e8f071432149c78c87e488fb287c0f2857d1e0e19ec6cd8da30a4e02e44b38c511296073c4db40b988be27dc7c980b917e206aa1e6c7d514290b1e1638c9f0f7e0ccc00c84d8858f19ec59240bd8cf610cc3ab80bd0a91079616381e513e50b1e1e6847f058e07945b28a1908fa3dfc44b892597623cea44bc7630f5a26ec2938989112e2c0c4b648979406149450b8bef052624343fc90270bc6400c50943cd879a3dfc316c7ad13750f364a7847f14320b1c5b28273079a18b444b8fdb12da285c4c48f2f0d56270a44bc47f0ede2d9416388972006311c1ec83cd119e18b450c827313862622462c4410ab518b623f83d91e610f3623f83d90ede1efc1638b6508fa18b41e583cd00763e7c16988a88c5b2d9416386f108fa38b423f8a190ede1d94316862f1e8a2d6c22c81bf012e2bd444b90031876243460e87fa912f079481346e397623f7a23fcd5314390b1e0f289f31efe1e9450e8a19142e1aac4e78b650dea225c23e81e513762314568875708ea2334172894f12da19745f782c7121a243c578882f11ca06645d6847f0dc5231667a89ce912f273c23e8d9f03ca434a167c60f02be) (ReplayFast.packedGroup 6 0x1d4c4a4865b13d50986130808b129d1ace3788a7e8d3301cc8258e8d157517ce61b8fe51fa1140622f8d8b0cca1c7c3188fe10a0117b6339845f1d6916a63378d9b1c4d160e18f8b56870f0c94187867903160e1c55b456f9ad6062462045378cca117c587849309f6356229ac29d1ded14361e6896c837306e47ef83131e3510163808599080a385a273c99d135e33dc4d044d1937628644a78f85175912863fb8b208913050c7a98c6a880729fc4c443ad998e40321afc45f11e50d3e32686a9159d0c061448300861f062c15c430186623c5a17ec42511de244a158c18b043d09fe14181b12209087e1c4906c840319243a9415b803a1ecc5f041559a1a2f44095810282a310942a241198f4a02e208bc3031afd03b636785f301ab1c3c3b386a509a23db469040cb800e0c0c7d840afa192151a04bc3251675017602e85a50b461fb202ec7770ee60dbc36287ec80ab22ec48385fd0eea059c1ab903680870cdc0398de51cfa22242a487830a6900be06d87be800f0f3c50f801f005e2bac1b080490eee212c0e6800714ee0d7a003caeb1dda0d843bb84cd000e08a442382950fa21e4c4068042805f2bac0f480491dda0d843bb84cd000e08a402c8847052a27141cf8cb31672054407687ed11ae015443285831b8200ba02ac2290bf21a64364404980aa0174003816703d2211c4258aeb06c20a543bb811700921694076835f1b820d2c172894f072e0a2487c8a0310d233ec6538a5280932bac77683610eee13340038229108e0a543e8880d003e07343c9804390ca010c017800102a20d241a783af01a900be0038aeb1dda08a41b08777099a1fb441d87e9103a1f444068847052a05dc5ca9117009203540178119131d017602c81e9012e28fc49b8dc1008615e402e4097803e073404b80431405025e0f4801f15d63bb4353800702ce21a430684a080bb2bac77683610eee1334003822910960a541828c7f0b5501560f48a1a8087001c5758eed04520d843bb84cd0a1a2eea003c84b052a0d841588c2500b2211c5758eed0eee133407b80070bea010c02a87d111b22034401805d060a219434c8349069e046401f82fd01a9017602c8aeb06c21ddc77684cd10960a5415880070bea03dc02a88d900860f3c0f48847148e01744c98865075602ba02ec29503d2010c02c8aeb06c21ddc77684cd10960ac400385f501ee015446c88310c2a1a9c08b8c2505ca032c4e280971272017418089ed12b23c245fd8ec281970f3c0f48a4700b22bac1b087771dda133442582950562001c2fa80f700aa23645c080430d4e045c61282e5108e0e7c17d8cb3167233ac4ac8201007e28c478486790f8a122438a83fb19d1025e05382c3079e07a45238aeb06c21ddc77684cd10960a5415880f700aa1f2c42e8097184902be34c8cb280ab212c14a836105622bac3bb853d10960a541b082b1108e2bac776821f069e00fc0658d830232001c3bb80f70d4e045c0298c250ede015418182ed060a253c03087fd100e03542be898908aa19e4306860b02fe10b47648db9125d0156425829506c20ac44238aeb1dda087c1a7803f1b061ddc07b8c25079e07a452389ed07560e7c02a80610ffe217404bcdc1061d015608b8aeb1dda1a9c00381e90d7228e45fc8295108e360c1e78a47073e27141d58993075a212c1b082b1043e0d3c01f80cb0232010c0298c2505ca029c180801b12b215bc33c8cd102fe182c13f8a31085a21942f685eb14de3b2427080970075010e425829506c20ac4575877701ee16747768053184a07a44238537008602bc10f8d83069e04642c180d51016200402a40af808614dc07b859d099a014c3e8880300ab01841828d68800f212c14a836105622bac3bb80f7184a001c29b804300aa02bc030405595d60d843bb8eed099a0f3c42382950ffa200c40387d11022087c6c18a2b069e0ebc2c180d4800f212c14a836105622bac3bb80f71dda133461281e910ca001c1828055144e37dc3594007852a21945758eed1d3a1a54425836105621ddc07b84cd022e309402c83cf03d2211c1528155144e28ac46c830317e6087c6c1894f19a20d3c510803f0bda17ac3e78007101a200c41d815b05fb33dc030415595d60d843bb80f71dda133442382951022139c3e887ed101a200c41d873b222e168417e411794320166423884b15d60d8414a8eed0eee31e440a84cd00b214c408b85a502aa309415887d10fda200c41d80af0e75055608b884715d60d841e78c79102a1ddc77684cd0b4a1fb441d89870b06207c14a88651e26055208bc3cf054a3c44201811715d63bb435d83610eee205463c88471045100e57581e91dda1a9c35d83610eee167402c853110960a545068a27080635a202ccaeb03d220dc1e789ed0b5220cc403828d148e259c1b087771dda211c42582951b8226e4158853700b20bf4432815b069520de4b38aeb079e3bb435d881506c231e43bb8847022e27044f88dc1104726e40768823130e0544715883693732bac77686bb06c21ddc266881518f2211c14a87d10fda1e4c406881f107621940bb8987009226e24e0c11715d63bb435d83610eee133440a8c79108e212c14a828d0b521fb44038833103e261c17e82ad060605dc00089b982a2446a17ecaeb051a0d843bb8eed108e0a5429b805910ca035408c82fc822f))) (q (q (ReplayFast.packedGroup 6 0x246c5da88e51c0108762f486f711c61e3448c8917176a234430d84e9157d082e32086f7048a0f145d481d511aa234448788e10ee636fc39641d58c82082c1de81210fea209c53686f7157e1a7c10e890d121e2ed43eb88e5173a1d4c39782c502ae07540d4421d8eea1dcc07c821d097e1f2a1e2c641122e246c57588d111ca1dcc55f872d097e1442122c3bd0c82082c37b8899113a09143f888450f1a302c60391550752245c0ea8aeb11a209d43ba821d0d3d0ef6320820b0bd21bdc3c78a950b322c2c70b8919122e246c25f84e9176a2bac46888e5173a1dd434f872f0e5a08741ed81d508ee38ca122c5e9110e1fc409085cf0b321014228420b8bd21bdc1de891b1c422f24122820b22410ef637b88e511961cbc11e8b9c858f1bc485a8ee4850f1b74309427b82da0dc4621426382fa025a130ce9d0ee502ee16f82dd033202ea12ccd391b65090e35c86b71701082e89a88e083c3333c4ac89771325071e16380b881770e5c7b840b78cea1bac57b40b38c962cfa058d0451a1e2542050ca55180901be16f80a105b500a63428492802339cc8654003910209841fb800300220d5c03780111576022c13089890cb622041fb800306ee00a46bd83f70cb6022c13089891102000c0088abb06ee00a42188537214902263248a2e80530d5c014900106ae01be22a914680531d5422a8fa50ea623dc575877709ce283c4f78a3314520a6c014404787ea0322014c51f19a9004619382b900de00ac32d808b064e00440c884310d92115c20884cf092a022415d401182ce196c44083f7000611542a7898904c2022c19380a70ea200340c2816102be00a47bd80b71f4a0044220845b008e331c38c8761038d011e02385dd077a04c41aa40119f4a1704008875311ea2b4c2b180b1016602ec78e4011998e0f1438c8010816f117c2b191530c6a024c3d185dc80231d447d2868b0ea602dc21188f711fa0fe400888bd0fb2099450a81e112ae256c57f895083bf050c04980c2805305840c2865b11020fdc001845504c2022c3a880290abe117c3b08fa50f5e071a014c06f0052000c32d854f1312098404580a70ac23c8c2af80e50882117c22d804700760eec1aa41c7a0aa311c5ea406f80de196c2b1820b0cb6000c0e381df0126177466280b31ef5082e037855f0cb501be32d8003038e077c1fb898904c2022c19387510882117c22b845b00de082c0a2802d0ac202c452c81810581082e3a8854f064e029c1f98d07008e1584049803b07760fe414087b880df0c9c2ee855d028604dc06183f900de38a43dc41df8f36077a05bc563016e108a0efc881064e157c5ee856108b6296468387af087a146c24e80b30575071e32d808b064e1d440ef8145005a071c3cd87af0415071e1fb8751038e1ee2105c50908be1214121868a838f0a1c33b866b04c2196c44086370ea623d456988fd119623dc0018143028a26240458327014e1cfc1f78739038e14242e085dd09fe082c11786a5206609641048e7684b30a6c5528a1110c9082e2b282c084130d540728562838f1ce433b866b0a9e110422d80470076082c10481c704c5077e1fb865b064e1d440ef845708b6122c1f980c70192024c037803b005a09ec0c083f904b20f1439f87b883bf18dc1fb865b04c21d4c47a8ad30abe0c9c2e0879b0177303c05d8397210502ee3a283f880071d4400190810a0d000e19380bb03be2aec32d8763000613c4304803b0ed6153c4c482610116029c283875505020fe41cb86b30ece376c2b18fa508fe01f43a9829d17211ace7e2802c8c13174c2af44f181262b8223fcfa50ea623d45428ad311fa232c47b8e77008a287a001c7630cb6153c4c4826101160c9c05387510882117c22b800307e6341c3b5804683bf02ec1fb87510ec6077c3dc43f380ca0d4652c80c283bf1dac32d87550a2e1d4484087630cb6153c4c4826101160c9c05381df01860d44249844108ae11fc02343518a2e1d44840876304c2022c193841309ba10c43b38fa520660aec3a982bd07e623dc47a81670de222f456985ff1165077e28b875121021d8c2a780a71af6011c220849b011302cc2b140479f4a1d4c47b88fd11ea232c5698a85122a011c14d8a7f154a0eac02283b309e200060008088808f269c4d2896112850116423829b14fe2a941d58ced1bfa0ecc27880890066011c022883b10ca314c1a8821d1aad02ee3a887630cb62624130808b064e05140a1850721021dac304844108be115c22d803b0502077c05d80651a0e3e943a988fd11ea232c56989150e2a145c3bf84dd0ece1d1c3598e768e2b2aec01681810571077e19381de8c1342043048517093602dc2b14609864e2aec15d85658162158a284c56501620aea283c763181e0fde3ae87b50a120e2432d808b064e1d445ae82b9017602c41fb803908b606ac6388cc509f2141c24a86090e290fde284832716ba02c41c482b90286022c32d87a9131209842ee803b0aca110422f845707de0fdc5f28065030a05847d2875f04c61d4c37889aa8a13022c32d87a90712262413083270ebe1d6c15d82b90e76142401a8f231f9e04dc1fc45098bba2f742af80650882117c0c28fa50ea614244d58ee510b51cee01c87bb14911c5631a868a8d93019415d46999afe284a32dc7510d3229322b5c56b1296236c4fd456b8ad6) (ReplayFast.packedGroup 6 0x15cc0e6817b142a19243a988f515a623f44658a1f0902268c0c48397016a06645ce85188313390428c417b837e02d47d08b3d15b241420a4c751014225b40628303039a15cc5268a530a9a104c2198a130caa05c40a485e10bc6285450b870f0cd61a6447b88bd0c061a9c06a817b0be63484241895c82f7294c06281cd142a285c0508bb90cd6065459e4149818a1d44050896d149a294c2a68433142605c432a841322b104a672d8a18824b333424640c78eb62872062c751149a253c06285450ea215cc52680c714a610bc0168071129e03142a340c794a61d4452689f3129e03146b38573002e02844b68a4b018e28742a3854508261094033817b024a1d9c3b48761041a268c50f8ccd02ca001c0d889171bad049610c8a13129e1d4450b8e9d0bc604a41168e65024a280a094c199036606c450a89890c763e7414982ed0ab1049650b85e3129e18dc34286731432285448182a9118e238447b8bcf20d244847ca8441047a09d42858ea7107d031e3ae8751018a29344f98a531ace284c0508a03018e26ec3ad87590ebe285c50f80e31346178c1cf8e80818f27cc50185250ea203145268a5301421ed450c875b142e1ea450f8e4912321d7c6b380e319e2284a062c9f30ea229342b980c506620c7c4c480c7024a16c4501852514a60fd450980a112da0a4c4dd82e50b9e1fdc47a8a5f14321e9c50f8ccd106904964f989bb0b3a02844b68a1d033e1d8c5bf8a1f120e0e9460d8ad30aa5031e3a880a112da27cc2b980c5063e2624149833113760b942ce8a4d14a63e6c6208a03143a14941b58b7f0dde23b448686370ff217dc7b78a12818b16743a8857314a6005c050896d13e6293419580c51f3631040168a03143a10bc26b8525093a18dc33f86850ce6284c50c8a150bc223e435d87731e66243415384ee818b031c5298751149a15cc19580a112da0a0c09280c5142a04a433f8e651426067c4f98a030a4a178450c80a112da1ea450f8ccd0dee22bc2584129802e11ec01c81f90119031650c82830056005c3399003131a43c465381f71be2284c4c4822f02f608d40cc8413084a150c14982ed0912031401d807d08ba0b3424d885509ea13ec45e86a5171d049606387510ae6294c00b8685024a145407f4125818e294c3a885730d0a1cc4509801703f6059c1808199149a0cac050896d142a178431d87b5143a067c0928413084a150c2ff827f018a22ec4c490f900fa457a092ca151426361c2208b17118e22f42078abc818f294c3a88a4d0ae60cac00b80a112da27cc4dd82ff1be6014c2a185130bb6031c0a48129024a177c34281fb1b0e0624117817b0466284c1aa838d01c6268c22c8359142a18ec55045df806e00ac3a88a191be2146c31b867f0ce6399424a875314262854501844111ee23f42f085251196219458c80e30ed2240a2edc7510ae6294c00b8a4d065637cc2a185130056014c050896d13e626ec17f859d0bb607ec6f886370cfe19cc732875314262854501819f11ee1784292860710c907ee342828503f5176e03e8751014225b417f89f30ae6294c0b381891426176c50e85df055e181e3af80e28bbf1d7450185251092212c45188f714be286434287a71b0e333446245db85fe2c9a289c751014225b44dd82ff0b3a29345298c41005a287426b836b0dde18dc24e432b80e2041c64540a18ea215cc5268a530142253c175c0170656022c1758e7c81431d44526857314a607342898751149a15cc73e87510ae6293403985490b3a1d442b98a53000626ec0e68a57149a01cc2098433085e284c32a80a1143a377c15f816722ae173e2f18d988143284c32a81cd17aa02845218e9c85d733e4175456f8fda210a28ac45d0a2904b632a817115b90496092812d018d144e73e8dc90faa01cc6f28619115615240868181085e00b213fc31f018a37cc13f8db88123024430341f9802e0c7c289802d1e1610940fb81b11b723b620fbc1f7046207e2289c42f0a261272134c6ff04d1159635d82731c6915761948c9f0cfa3ba400d8d8d1a0a34d224cc88b0c16127424c8b750dd91266305849d09321b5c68c45378ec22fba0c7cf071d4a3682076ce2516c61e3c0cc86f11ec5037633a9003013234b444980ed0eda037428481bf0a42082c56c8e4481bb02646968893031e08cc11880dd07923b4206ec67501ba082c62241a98fea209c0d445098bb61832076c66101d9141e58a8435121113fe17a8a96841f083c35286271c7509061208b8089e3352453c8acb0cd61c4c54c447d88fa368a09bc561158e2bd42b181371e8113a603d8e7489cf294455744cf9526122e19787d487af1fb446b86cc82b70f5c0ad44858bba43ea05ec0ab0f62136405e801887eb19fc1fa447f8cfe0fd46b344778dee3bf222ac0390e2e32da0cfc02b033d10f6195900e880b00e401a900a87ef233c50c89cf185e24bc4dd894f002620aa1fac7850add020e49789f31312020c59740bd817a13621f9c3f30ca222da1f9c9570c7e28ba1f7c46519c90f6e039832b1ef10a1e21a8286878b0f144e743cb939e253c32e8a18878b192c50a43bd8e7a2c4216bc2d71d910b16039831512c509162ef906e82970f2c0a5421d80ea2d1c016420b96aa3f947a2803a83ab190410e85e90dee082c1228ba903aa234c4688bb511c23802122c6411232)) (q (ReplayFast.packedGroup 6 0x9a407484ad065202cc01189891c420994470839702423a446e18af50fa606fc44a8d0303120634568418987f62864748803d06521e24666857d111222a47b289cf024e1ab41fc84a706ae26b2074ca19142e07942f18d4a8167286401e8329142e0794397802311c100f6059803d121a26ec66680e902ea1dd2074c0b3199a1eac50c86ab051500f60598ccd0ec200f2043c4910a9900f60598ccd0f56286401e894f140626ec0f28a170d56021c5098c550bc6238457588d11d561dca043ca17016633343d581e5007a253c4dd86ab01d21674793808712da38e46b383ca810f1dbc0598ccd0f5600f42458019031218dc04383ca831300f44a789bb0166285c3558273199a1eac0f2817518b503a650b89bb007a253c13980b3199a1eac0f28beb121e2394890803d129e26ec3558beb121e23943798a1504e6139448887db120e205c42680b3140633343d589f3079614942e38189014e3f6c7168c9f12da2624172836b10360a4c1f683e307420d9c07780e9093e163a0c4c0b3007a253c4dd86ab17d6243c47286f317be33343d5876f0032409c043c433093100f60438a13007a06220a7c6ab11a6243465c403d816633343d58a19137600f44868536807b26ec1b5803d142a27cc0598a030a4a021c509867d109a06544c4829317961fe40b385e9029e285a0cac0871d4a284a0c4c90b12d9053e0f5860c810f00f450a81cd0166280c66687ab137617840a78a1912da1aec31c8a7d06d62434487826b183a239457f8e9102d627cc5da85250b8e021c3fc81a90532378430f414f807a28540598ccd0f5626ec0a7816702ea35c450c417586b629aa0a7c32d007a28540e680b3140633343d589bb13e614942e385c31432053c4c48d510c721aec2f0877504d6243448787f50fe230743fc88e5103a14d444c8c1f15fe21f420a84170442393a0a7c6390d760a942f081cd173e3fec02a835702121fdc3ba826b121a1fd460e881d15fe05d43b782190eca0e420a4c61d1d3e3d6201ece6b0166333411189890ec2285c3d581e50ce218540e689bb143225b4355836b17de2434487884d10ae23541738eff1d520a4c0a48e790d3a1a840a785ef0be2086c1668177007a1f1440c414982ce285c0598ccd0f56079450189bb0ede128c2bf84a50ef6178c2f88a130c1e183475984dd005a08640bb88190f8a00f46d840b393761dbc3b187bf143e1dac4d180b313120524341818900da25b40f48855122e3b9c20181990de235b48048213142d06263b787630f7e052434180b30ed6268c50f8ee9031225b40f48855010506260a4876f0ec61efc3418ee901661dac4d189bb1606006c7a187670ec6287c50b8e9d04263d220a4c76b134602cc4c4829b0ec626ec50f839f0ede1efc4a782ef090201b450a81a319261d9c45a40b39aba05244a789bb0ec6287c3b589a3073e0d6c0c48a150bd21c047208919122e2ed45758007172a25b45098317193e273c05989f2831305243b18a1f0ed6268c3b787bf1d823c3a0bdc22303d905263b787630f7e26ec50f876b13460e7c1ad87670d063ba47df801b0ec6287c50b817b142a390448b8aeb000e2e540a4417b86421a0c1de8b76829325b444b8a12824b31643bc40c7942a28644a7902d21cd03164278337054502d619390528143273c8358a1480c3118462e405794f2117c2ea8d28802b1d445298a4d0ae627cc050896d018a07341818015200228640308a13086602d42a4875311ea2b4c02b8a0300e22bcc5fd8a1507821d6450f40b58ea2293452980611426005450c80c5039a4004050896d060628740658753134623dc47a8aeb15a6359c2ce8beb2006285c3b287670249018600a8a19018a07348008751014225b41818a4d02e2018405a80c7143a1aec47c812d0c06167412340c7814225b406283030bea005450c81cd00c21d6c3fd40b5802a286406281cd014217d44b6830300c21fec0b890010e9617f435d80c680c32a8c50c40158ea202844b680c514a611c45258a4d002a0fec212806117f2284c2a4805302e219541818699025a23dc3a58297053222f45d385ff0f8a132c43f842080c31d44526801514a6109447786a7018a02844b686eb0da6284c8178a16802b1d4452680b5002a05242ce8a5300c210cc47786ea829316dc3704015816a16743a880a1149a294c00a80e317f21d7c030c0c50ea202844b68a1302e2195439583030ae6029c5298471143a1bbc5ea869906e60dc41b586c511fa1fb43e587d910861f845844015816a1cac0628751014225b44f98573014e294c2388a4b149a05240308a1702f6287400a8bf9142500562f18b8d1176230c3fb8adf0a5200520bdc5b1140614942a484130866284c32a81710bc61282030c75b018a1d44050896d149a294c0bd8a1c802b05c432a8303055e0aac07a837106d601843fe88031bee21043f187d1002a1b14548882d0bf905ee1818bf9142605ec45c8a4282f7212c47b8d7e82931d44050896d018a15cc5268a5300a601c40bd40b58ea215cc526814900ce1d442b98a4d00e2014c06280a112da294c05a8989052605ee096907f142504b6181812c816b1d44050896d018a0c0c4f98a530ae607340bd8a150c921d4c47b8053016a1d8c50185250312038c4d18a5d15420d840638a1683131d9405ac751014225b4062830314a6) (q (ReplayFast.packedGroup 6 0x26243b0805f142d056601780ed0cf614c46cf8501204d017e06d8a190d56253c3b18a030a3e14c4793810f12da00bc14982e90f5a26ec2cd877d06d6206c024805f11da0e841d186f902da127a087c02f01da036c78081750032043c5df8acc821f05d406d81590f5a26ec0878761142a28644a78645142e079435580c682eb242c076415981da00bc78080db02371dbc0e387be821f00bc61980ed81b62864017876f142603b431b86870cde253c47387ad137605d41398f0d0ec2240a076c0db142614c43b780ed03da28544738a031e4e147c08789890f5a036c50c86390bc21aec017847113761dcc45f8f33121a243c20c841f053a0a7c29a8c1d176a23943e2889b0492206428888390e6a09c443e410f9662036c50c86bb005e25b4087890d14fa18b2087c96d183a2f0c7df894e81db03b42988f2701b6284c017876f021e046c51e8acc8237284c06d8a19005e046c598892512da253c257862c8237284c29880ed1e4e043c4f98a030a3e036c50c86bb005e26243b08a170bc6046c6548a9b1fb6409208dce6b1d2625b2087c0db14321aec017876f031a1eb438d87570ee626ec0f282e5121e239462a894f124a17b41968a9f204503b606d802f0ede1d8c0c680db0ede1d8c50f85310ed6286450986bb005e27cc024817b1bae245c575856d11d63f6c49740db805e14c407680db12f607b206dc02f0d021eac3b787b701b637a44a78757062e25b41918a9f125e3f044dd853114063c9c28f8e57121a228442685410236104c0b381711bc62c8c50940db9312073c14d89a3005e1a043ab815912da0cb43d5853101b628543db810f0ed22092087c989039e0a6c4d1876f0a6200bc34080ed0f5605644b680db03da16e47938757065a287c3db89bb074a376c6bd8e71005a043c3538c81051e2a52087cb4b0eae182c3068427030a0ad400780d7021d073e298802f0d021eac0ac896d01b607b47938757065a3e144a78a15169624bc50f87b7137626241d282e5192613fc12a885515d61da44ec4159805e1a0407687ab143e1edc4dd8989074a1d5c17282a507e20a4c5b18a9f0a4e164c7c240ed83a614c407681ed1e4e00bc3408acd0f6e367c6d5852713762624197894f039e25b2076c9f3005e03b450190251fb61edc4b689bb0f56287c6bb83a51c5a2622076c53100921d8c3b58a1f01b6268c4b68251122e1edc023cd5b137500be01787b7005e286402380ed1405011e3b3822f005e1edc01781dd0a6205643e388bb15a62864221876f0f12011c4738a030aae1dac0c7ca8913450566221802f066a14c46d187570f5a07b433a8a1f1406011c50c40ed808e077204ccbe71c3900be2988577045a28643d585310ede287c117802f131237a42ca402f805e25b44dd83a505260b9c7378b630f3e257c0ac85f9142a284c017822d143225b44dd84430f56287c117818f08ea26244a783a501d900be3b7802f047a026450c8219046908f6017853103da280c10c8a190cea2d2c2bb402f9376273c2988a13005e07b450a8a030bc2147c10c8a190ad23a8c2218f8d0b2a253c41289891f0a0bbc3a78a42805f00bc3b18a0304323a8a017c5310ede00ba116c72b0ede08b411ad14d140508b60238a1f137608644b68e57121a307411684430b423bcc4a7881b045e063c3b290a6845f14c4568422d8e5614c43b087c68433110c4dd85a10a3e273c298832f0432284c53a864f0d7622fc56887730bc21d5c4868911142a19c460e88a10fb6155c4a7801d0c0615044c4827302ce014c1778cc3058237cc1bf89a28433110c0238a1f0b42273c298890b129e2b445a58179121a1d944ec40478ede1e2439587bf088608b410c890d139e14c402384b30cfa253c0bc8ad0808f08b410c890d1142307419487890b42147c39589cf0a621dbc4738a1314ea193c35d85410c06014c7358167003a011c160422d8f12168439589cf0ede25b4221822d11ce284c20e8475129d08b622187890a3e1cac29884b30cfa198c568848113460c6c3b4850c843316843b986bb14262fac50b86a71c861b0c3bb8e090a62253c19489cf15a21d5c6d18d1d02f2285448c8d6f0f1e086452141c783ba1dbc3c481c70885086e18e8da284330d94670421395561fdc2c38a08831b16a43df417b8ed605ec0c6903e841b39641268a6c83f737dc2ff41f9863a04dc04e81db03f2157c0fd83bf05b23f9c38e8ca283f702740fc855f21b60c743ab8c35174600ec03d8cb1085241bc55d802d04621a220fccfed1b66370a059c55f0ac604d405941f7884217fa0f5cd0d14ca170422088910f19071e3db8f2b038d06a63b289ae832b095c85b41898ed226ba074c15f038902ce04f8c611a0501463b08c46809300f43db8049007a17040748ccd143e014419487570cc61122028c0b300a103a63d6803c809300f402487ad199901264b680b3142e00f43b18a1f01d20ccc3db8a1904961aac64f89cf0ed6268c0248eed122e347c4c48223142a190c41e40e98ec63e1a028c051142502ce01e87ad0ece3332028c789199a3bac50c8473142a1e246668051129e194450b85e303ca1aec01e848101d20ca4059802304ca238448b8e91080638846c0839710f6370c57a81bf1a0606244f1851d13e503a650c8473142a1e246668051129e194450b85e303ca1aec01e876f0902) (ReplayFast.packedGroup 6 0x2624509896d129e0a4c0b882e902fe12cc3d589bb143e0e943cf417f81ae1ec450e8a13010625b401e894f02e2016c4c48293155a173206bc75f0ed6035c50e804901061da40f2803d00b6280c0bf87ad143e1e344f98a17142624644b685250bc63cda0bfc0830ed2079401e836081af035c0bac76b1405035e3b481e5010600f406b87ad06c1035e3b48083007a016c4c48a1f01ae28740c68b5f142e28644b6894f14261fec14981ce81af1da40f28083007a1ecc1b040838ebe016c01e837f1bce1da404187ad193a0ddc1948a1f11521edc0f2876b142e0f2c06b878d0f1e170466683970ac236d45e0835481af287448b802308fa284a041c75f143a1d9403687be8097285c50c89bb129e0f2c35583a5192e2eaa01ece6b1c46020c01e876512f60dfc338805b0f7e012c5f68b550ed63984478803b085a427406b81b302fe3ff480440d78f0e035a051c969136e2ae4496403d8ed6028c02d898908ea020c50e876914063a741d1820d03322434453803d0ce227cc2928631088205d42ad420d8ed2016c4c48a1d1d3a0e8c486813912da215c7698175a22627ca070c90d10ae016c09c8989143e09340ba829301c1028e1bf847520064522041c37f08ea016c3b487b10eba02ac0f287a5143e028c48c88570105082e01780b884131d9450f41cf871a178c10988ba838b1ecc50e417b832a401c1aa41759bf60b3471789b6829b137c26986a4828f0fb44dd405b8ed61d9402d4127821a0e5202dc05b01731d7c50e409b942e28544f985e92231016e1bf805b01360c741dc8fa916260a0c0cc80b90f6e327c3b48c771b12049c0b1814d028e02743d084351f560d5400480fd81fa04042a34147943e01248b081472071053618e8fa90332287c18d8a19009245840a3c919176a4442093c09b063a0dfc05c8c9f00b62c4c7d4876918ee0a0c1dc876f024e071401c8035028e0c6c6dc846d085a358c20884d311e1051e0a384850f41051e7258f6506aa432c1bc8da6824f095c1a98211038a009c1be8ef3024e051a05cc09b0f6e016c442409b81361dbc50f805b06fe1da405c8de901bb40cc74e8a13142e28544a7863f072102e674e876f0172246448b8bb515d60a3c05083a3062e2ca205cc03d143e0a3c3c6409b8ed21dbc3df805b14060dfc33a8d9f01360a3c50b8a150bd2287c49789cf13761dbc5988de9124625b44a7836b04ce0f140bd8175109a2ed47c787eb0569026e33a8f6e80b71dbc1bf805b2006198c7fa821b1e623b0404d8af1037e0b3c21680dd0dd61e1c00782d7111d026e1bf86630ed22fb41238ff5029a082c1f78e4501ba06fc36f82370136090a02dca03143e0dfc05c83a100b6394418e83b91f521edc4548b5f0ed21bd43ab86291432284c50b87fb1176230445e8ad31556243c4708e551c321dcc857872f13e607f42ce835704ca0824729854680b71da45018a1f01720e843b783a3120e205c569890d109a307479886691b3e088c491834105a600f43c6896d1426253c4dd892f13e6285c1b581711b52149471f87050bc61c1c0e7860100b6083466985a307fe3e2a1d1c77512da0dac4dd42d38cd205341d18fe50e2639143158d58829b19a43ab83c9078e0b4c0a6803a874719a45c58d9f044600643ab8633041618bc0df809b076210e401583a2877b25b4509894f1baa26ea1d8c37f0a8a23c40cf83a39932090a1d0c76f1d820a0c3df41979126065c1aa43919df61e2a1c6cc1307f90dfe3af8371943a0d9e01789e286c328644dd8a1312da285c6e8894e86572ed46254239850a08e2187c2df1daa39d2022c3151bbe1b9c627400196020a6c0008044835732540a580950bae06aa181c45b00750bfe039905c85b305c411f42c997ba2962160c3b11d2d076e1888c9515c60fe404e81da829b119c0a6405980b22fa215ac4970c3505460a880ae855f2bec3a942a799da382c03f8a70853b0a4c6fe41218c921c0c2f48b35182a3904632812116850a661dd8cf280bf0c9402f42838ed21aba13fc3111fce0fe40ed81270a9509d654080ae84e33be400a426b925202547448c951fda32c42b3425b8bc22cd46d74091828602420a4c5e11a5e052426188210a21095633f8f6e84531ccc3978229098e1f2a128ca050ec628aa05fc33100c602fa121c24306a90936486890710ae2b4c3c88a00848f13f425c424384b6084211ec70f0e8d073e5bf8b1d06d623b46d682b30e9a0a5c2c6858b17b203ac27581ce846b1184255422f8b7e38da0d3c1a707420b22116c3090c92068c3a98a871d41086647a8a8515a623dc781819b008907a63a183f8839f2dfc48388170f220ea4126836b041a1fd44048d130b1a036c794829901a5071e50f876f054a0d0424081e91bd2245c5c9414f8bd217042e585c9029e157c5da87f90882188c295852d14e105ee09e83a910f105d61b5890d12322dfc3ba81750b4a090a0bace591ade1fc20b9cdb51eae20147d6825b06a9002e0058a5882db37ac5bf41598cde117c3d58cd68237374c663410f88ce0b642b340ed9e56120206dc03f01d6034a05cc7691d39017e1878bf708622aea017c0ed005e036c298805f0172303408d405f821e25b4076802f0a621d8c793805f0f5a30344dd8a9f07da3efc4c4405f821e25b406d8a19129e017c50a8761142e05cc316405f82b2))))) (q (q (q (ReplayFast.packedGroup 6 0x285469590e6809b013405c403d807a1ecc4dd404d807a003c3b789bb1e561edc237404b937600f601e83d90012003c3b4805b009a013c025843b03a5012e0268083009e00240268f8d0f6228740248769007a17d474e804b001e30a41ec805b131218f43d58a1f074a028c56a8054809f1da401e804d0096016c4c4804f0c7a112c3d58a1f074a166450b404f809a013c041c1d3009a00243d88a1d00921da401e85f51d3a016c4c483a5139e3c94581836b12d9013e0268769007a17d402583d900b61eac412404d801227cc01e804b0bea1da4026824b143218e40278a0303ca003c614805b001226243af8a1d01062c0c02a8ac10141020e29286390bea0f641d1890d121e30745da832b0ff2239455e8c1f052609240a4404f807a17d43b4804e809b1da401e85f5009a013e3af8c46809b003c01e83f30ed2079402d80c68097003c50a403d841202e402d898907b2012c48b8aeb06ce00f4302896c807b00f41b387691d3a282c02d8769007a3a7400783670916006c7a189cf07b2016c0258919176a003c3b4869a807b0f6402d8989074a012c48b8aeb12322ed4017800f00121da401e804d009e1dac4f089e913ce277c83187730eea3a046338e170b4a0db414f8b7c809f1da41ec805b0096245c5758a7b007a24645da8009001e013c84a896f160627d2027c3d90096013401e8919176a003c00487691416026a026c789001e1da4147404b801e016c004876900923d8201ec91715d600bc02d8989074a1e2400780090ed21dcc3ba80f906da00f43b58bff13c227a44ef90631c2e168c2528e810a6a1fa201ec91715d61dd41b6877301f20d5c2ce8a7b11a224645da805b13120e940258637007a1d5a025c59d0f12003c00487690682300c4b8897312de25a42f4869f1ace385c4b284bf08962e040f38b06807b003c1968a131ace358c6c480af1d3201d405b400980961ec450e804d0ed2002400787ab143e00f406e404d80961ec41b8404b81721d943b480091d3a0134025803d001e40cc02d8989143e3b8c1f98596809b012c3b481e5007a0024007805b1312082c4f589e7129227944da8b991161012e3d980090f5a012a01ec00906fe02ac01e87650097003c473403d80120dfc3b480ab143a3a7402d87b71f1a3abc3d581390079002600480b8804f1ec408c400986ce0024006842d1ac623bc2a48053004e122c7798cff0cea01343af804a809b00ac5f184ce80973bcc245859d001e28742de8763143e0e1419a804a804f0024216854900b61d943b58027086e3dda013c009085a23bc2a48ecb0ed61d7c6b1800d0ed200d41e8804d0ac204c4013404d806a1dac477875f0a921da402d8db5004f16f40cf8be30422184415b83548013003c02d8027141600246ec88cd0e82027c01b813508d6157a004c0271416003c02d80090f422abc273809e8013009c004818322a21dac5058765001e016c77981c9007200d423585dd0abd0026004876b14061d7c50e800f00b61d9450f8769131200b421a8be30a8a182c2ce867503ca28644b68293009a1aac50b404d97ae285c0a78a148097003c02d8989028e1352004c0270ed61d7c50e800f00b61d9450f8a0b00121da44778aaf09ce027c779878300e200742a3859d020e121406482e5066a25ac1aa8161007a1a9c30686750fca286201ec05b143e26244b6895f1375009e004800f0ed2016c01e90cb1eae35f42a485470096009c2d9810d0eca121401c821106aa0e5c1ea8f2b009a0fac3ab404d801e016c50f87690c6e19d40f290f70f1d012e01e90cb0ed61d7c32b403d801e15842b18503141611aa004c00f001201340278d7d1bf1002607e876b01ca00240988560801f016c1bf803d0106012c35380a501ae400c3318a2d0c1a10d4216889301c204141aa800f20b21c8c1378546801f029401e808300961a9c06b837f0cc61834449805b200628b421680e1020a0d543af876b001e03ea082c52107a23eb207dc04d0cad03862848af1080a070a06bc04b0ed2035a052c04b0ed2029406bce9d0171029602586a701060dfc3318a2d0c1a10d410a82331f560e0409385468097020c01e837f0ed2016c4c480d720061dac05281e50ebe1d9450e8a1f12da253c025829305d203841ab8fab1c36014c58d40e181ae198c041803d00b603844938f1f01f6035c331805b007a0384493837f13121da43b28a1f0ebe28743b580a503ca400c02584b301062bc43938505006a05cc6a640fb81c20dfc06b866300b626243b4803d0eca287c3af8a1d0ed602940f29003009612cc041817b1b1e003c32b40e180b626243b4803d0eca287c3b580a503ca020c4b6894f05d20a4c07d819919260e5c07040fb86fe035c331805b13121da401e8765143e1d7c50e876b014a0794801804b096630fc3938505006a177404f856081c30dfc06b866300b626243b4803d0eca287c3af8a1d0ed602940f29003009612cc041819502be0d543068d8f1d66195a052c7ab0f6200f41bf80d720060074331808300b61edc052852107ce3564562808f08c61774095813111f6065c55b40a586fe035c331803d0106016c3db894d085a1ec450e87ab200600745788405033206540e18c710a122adc39b8ce708d200dc4b580a501c223ec07d810506a9038602480e10745035e06b87b1143a19a4041803d00b6) (ReplayFast.packedGroup 6 0x268c4dd839f004e003c4a783070bea368c50a8c191432346c84482730c8a246448d891f176a23943ed8f3f0e660f741f080f10456131c1ad813d07ae17a422782908087010c6d1800f129e009c0218c9f139e004c01e8a1f13760c1c00489a3142a01741e28a191a3601345fa896d123220bc0bc8b3109a1010e00489a3137600f450f839f004e003c4a783071426010c50a863f0342017450c8d1b04e62fd448c891b123e2ed447287db10de3cfc39983e101e21af4271813d0fe101763d88b290095010e4478a19142600244d189bb007a287c1cf800f129e01743df403d807a2854007894f0086286432289bb00ab1e94028ca1d0ec2286400489a3142e07947ee40438f561ec401e800f004e2ca44e7804b05e100f644789bb001e253c50c8027060e00244d187570c6e198c509803d0eb628741ad8565073e322201eca190012268c50b81e50d5237d45d58a1d11be2b4c5fa8d94801f00f40078027014e010c0288c5f0aed01460558b36801f1e943b1804300aa284c01e854f004e029c4dd800913462874017835b13c61d5c62f8c910c6e1a0c50a80511432003c2f087751312243460e85fb15fe104c54e40438086287404187891b29020e01380a7065a002401e8043143a02ac1f288490f6228644dd896d064226241658a1e80870c8401e8009005e278c02187ab02ba287a021c00913460cb44b6800710e62154190898905ca015450980271376286435d8b85008636f202ac03d004e26ec00489a3151e19f450e835b0eae3a9456d82e51312429c071896d000e21544398d3f170a287c3d58a190a6e243442682ad008702a45cb403d810601543d88a1d008627cc00489a306420cb401e80c481073afc02ac05513e6009c2b88fbf139d015602189f3004e029c00490a70546215c48c80552112287a02ac027014e00244f982a310aa39a400489a3000e0bc44b68b03139d010e02187a500861eac50e80430ec2285c4f98027014e002450c86ab04460a8c42a8aeb1cd623aa021c9f3004e029c00489a3143e010c50e8049008e246448b8857000e0a8c4b68ec10f7d010e4f98a1f0012268c4dd839f004e029c3d88a190eb6326c48c885704460a8a013c92f004e11d402a8043125e009c29387b1137600244d187a5143e0e7c68d908912322ed477980a080ab009c02187b1125e26ec00489a308ea02ac5478a1503da278c3d28a131406287c2f0851f1a362fd448c87f90536038c0f78988804f010c3d2802700124142013c0430f6228644dd894f125e00244d1832f004e015450f839f1b46284c02ece051b3101563d28042804f010c3d28055125e010c02e8027139e28544a787b1143226ec00489a3143e1bdc5fa8ad1123205e45a5405d80aa278c0f68a030a3e00244d180430f6228644a78a150c8a24bc19789bb04e6284c3d285e1143e0e741cf86f717ea38140d081ef1232245c48e89f3199a2ed43fc8861039611dc60480bb089a1fac22782a1098e1afc03e8cdf0b3e37846ba813b02450156021892f02b6015202dca151b2a01360268d5e80ab010c00489a30f4a1202021c92f137600244d18a1d005e278c021894f00b601544398a1500ba25b417d808313120c8c4478da3143223a45094083929e00244d18ef51d7a286202ecfdb00ba2332021c92f143a00bc4f183371f1a2cdc50c80430a4e273c7798a130d7611d450a8009134626ec796890d183a307c20a8ee90c6e17845cd8aff120e217c3b18a03066e25b406f816b19be423c40790a7040a27cc6868095088d01564978a1d005e278c30a80091346016c42a884f0646367c02e896d0106273c00e81550092071c3d580551431020e31b8681193e286443883bc80bb367c0048be100e630c400e8c3d1f02021a02dc92f005e278c4dd800913462bac003896d065e2f842458757003a284c3408f2d143101564f9844b0c2a1d8c501852512da002407189bb13462874003885510e622942ad807d00aa3bcc50985e11bd63cb202ac9bb0012268c4a7884f19de0c8c1cb82dc809f0d6c734404b8f6228741b3804f0cea00244d187ab0eae120418b804a809f1ec450e802f13c628543d8801d009e15543e480091346287402a87570f56287c02d805d10e6245c3c58a170ece280c5098d6f129e26ec497804702de0d6c1cf8e590b8204fc2af84bb190a23c202eca1f0012268c02e839f1375017650f87c9143a037434a8767026e027450980091346178477d86c5143e2bac3f788bd1406211c4a789bb13b206841ad805d0b3a169441d85451702104c24285ff09c2353c3f880cf0699016e3d5804b8096262202ac04f0a9e0c5c4c4800f0095013e0048ebd1345013637b90dc80970b0c00489a300960134467404b8012268c50f82c3009601364668480809700244d1829b075634fc57582c305c216744dd87b1143a00244e6400f8ec2003c4f989cf0f5a1e943d581e50ec6280c1618009134628744dd835b142e253c50c804b0b3a151417084131de62374509404b8d56190c1ad8399053604943bc850f121a243c4838bb511ca217c6338bcf07360d2c2228cde801f39a40e682c30012268c007892f0f5a2334427803d92da001c42a400f878a068c0e6800913460b0c053862d07b21eac1fb400980961edc004803d143a0124025804d001e016c3b487ad143e458448c8bb51432)) (q (ReplayFast.packedGroup 6 0xc5449441258d0a2eca07fc67301fd048e33986e2823319cc69b411185ce3aa2086c67f0e61041e19290e481c30c7c07041058e223d8a07ec5b5160903ee84680b281e3429405940ed9c6202a2072cfa30135038604a8fc281bf29dc4b640dd82ae08ea06cc7470502027a01eca590079035e16d831106321202004c00903c10356004833c819f00246aa40cd80124122063c009067503160048bc4817b002482b40bb801215ca05cc009067d02de00489588167002450d40af80122712055c0090f8102a60048a38814b00244c940a3801228fa050c0090f71027e00487bc813700245224099801227f2043c0091271020e004869080fb0024349407980121a2a03bc009149d01be0048d3d14c24192036c009148a26bc514885112b5018e4d183cf12d9003e0078e7c80bb348c00a405b80123eec4c990bb13890156004890480a33a741d1404b942618ec50a404980122932023c0091a79010e2098ecc807b018c764402f80121f0a009c30b1279003e52d84db05fe3bc46558e711f0100260258047001227cc007801300aa24ba007c05b1429002602d8a15001e012c02387ad143e0ca43d987570086014401e84710012268c0098da31cd607e44c4807701660eac55280750c4a119431489172192211c0178165030200b45f180490eda053437e86a48093011c025803d08e2003c1948da30012004c3d680511cd607e403b80750166119486487570c52287c4d189890756010c5528917108e00bc0b28181005a2f8c2a84043801e077402385c10f12010c2b0807d0012268c025800f00b62854009804900a239ac0fc8989129e24bc17a8ced10ae246442c88e5007a11c403b8f7502220eac14d8a1914261ecc50e86bb0a9e193c1348d3f15d61fbc3b98e910132168c2d287e68093003c626804a8087010c0248a1c80b70144007804b008e0ca401e84710012268c30a805b039a01b43468043143a01bc3c4805d0b8201242af80791432346c0bc8eb112c6246403a8d170f1e26241cb82451b861db401584350dae3ed4107405d80a22864028803d08e2016c0e6861500da1a34025805d00de1bdc3c681791231017602e89f280df0774007405d807a15c402e406d801e34c4025405d925e016c0e6861500a2011c025803d08e2003c259848b0d19016e00787ad129e003c0258615008601442ae88e680ab15c401e40518f6e003a025c00f038a003c3d6876f009600244d18481001e1edc0db404f917a212c6e687251b522e1c0b58a8a809b02545328d0d0a06152a025c00f03ba003c00489a30f121ecc3db80ed11cd011e00787b306e1010e3d9800e807b273c0078009007a22a43d683330652414201ec00f0f6e00f41998329001e00246f789a2807b003c64f87ad132100be00489a313120a6c0fe82031aa20d22013c75d1405004e5ed8e1e801f00244d189bb004e029c007894f007a00bc50c801313e6010c18b89890546215c43a8ef5143a1e9401e8043062e26240178a190012268c4dd800f129e009c053801313e60a8c42b88751dea287448c90a7143e1d6c64d4043801e00244d184811376003c01380a7002627cc0178a19129e0064021902709b24072021c96d142612bc73440138012268c4dd804312da003c4a7802f1432004c50a804d143e19140288013001e010c0178a191376253c00489a300b625b2009c03d001e009c053804306720b0c4b6894f137600bc50c8273060e00244d18615008e287c1cf8d5f10ea21cc43b882f109a211c00388e5113e0f948478a1d142602f43ae89cf07961d6c50180131692285c0f280cd175a05a411481ff1d8d010e00489a3007a0c5c4c4800f129e26ec0178a190086287c0258a15009e336a025c043143e011e0178027014e003c00c894f137605641e58054808700244d1803d062e262414d90a7001e253c4dd802f1432009c1838047008600244d1829b129e0c1c2c98c8c808f28547c288c8808700f418b8989008628743c48009214e00bc50c8027014e003c00c894f1376268c5d289cf07961d6c50b81e5151238140f8891914261a9c0bc8d64808700244d1829b001e253c4dd802f143209cc013830701b2330a017c03d004e26ec007894f060e00244d187b1143a00bc1ad89e300861eac50f839f008e28540258481062e26245058f850536214c06c8a13192609b41ef81bd0e1204f4362813e808f00244d189bb001e1ec450e80430f56287c1cf803d004e253c18380a70cd2011c071896d0672001c48b805d0f2a17045b5855f1d6e158202ec6690f62287400489a306b61bc45c5805d109a227c1568ac31426014c0b38f63179a2adc0df825880bb19a400489a3073e1ec450e802f13c60d6c431890d069229ec5bf81fd0d2e1a9c2ce8a1701aa1512023c7b100da2872021c7b1143a012402389190f56002402189a2808f1ec450e802f13c6009c4dd800f129e0c1c4268009134600f405389f310ae0a8c18b896d1586059c44f8a1309e64522021c047143d00f6013803d008627cc02e8a190f622ca480e405d808600f450f8009134626ec1cf805d0f22012450e875d19990176007805d195226ec4a78009134600f450f82731426010c4f9839f004e0c1c0538919123e20bc42688570fb6227c15183dd12da0d5c61e8b9f02ce07640cc8ac71c0e01bc865405d807a287c02189f30012) (ReplayFast.packedGroup 6 0x387200dc0b30156006c099804720ca012450f8a1700de02541af80d101be26ec4a7828f142a035432488fd1816232c2e08b59174104ce01380ab0036011c8328049143e285c1af89e30a3e26ec4c4828f142a0e9456b878f0bd2192448c894f0ff22aa4149896c815702cc0558a1e815f04fc09c80a8815726ec50980ab0036278c2bc8eb9015e253c497813300de2622099cbc7009217b405240ab937602ac50b88f515a6319450a88f515a62d3400d898902e60052055c01b015602bc47a8ad30ebe0e4a057ca13142a18ec4dd8eb9015d02ae01385c513e6284c00d89e3142e26ec2e080ab02c604cc4c4817d11ea2b4c5fa84b082fb15e475c817d125d04ce1d282f30f1e24643eb813282c7284c2e289f31376172c2e487070fa61fd4446817302c626220bec0e1129d05ce0238d1120c9058e30a89f313c6058c2bc8eb9125e049c4a741638a3e178c47b88ff10ca14d420c84a5081215d422941479712262a09fcef9012a06643478566826715e43a9892f0c6e023a057c0af00de253a093c5ed20c90356184820081a3011409386e508623ed2056ce8b13760c24699408787c23b141ef406b8bc62a0a00dc0b30eb226ec04380ab0db62fe43af80ad015601ac50f801b010e037c07189a301f60d6400f87530cf223dc47a884b15a60aac1c9816718f901ae00d808701561b6c5f6866102e61d7c4d18481027e30b40958c4100d502b600d896c810f1d6450f80b31376006c068875f002a009c06a80df01c6284c4d1896d010e0d646ad8919123e21343eb87db055a1d4c52f83df0c7628640568a150eaa24ba06ac0df0b8229e407189bb1426268c4b68087142a18ec2f0875311ee211c4328589211d034650f80b300361d7c01380df01aa037c07189bb1426268c4b68087014a0d643a988f711ea24044238ad30fb60d2c0c983df01a2162472e8d4519b103564dd89a3014a0aba062c7d714bd02965098653139d021e05289ba8037006c6ef85b51cfa021a052ca1f073e268a04cccad024601da043c01b0132377a00dc75b003501ee76f860280371d6404380b3003601cc53982ff1dc2035403d8c4103021524212801514b22b2c7d280ae80f739f400dc087003603540628147188202ec2a48425057e02940c0807b0ac61584764845b02620552062c01b0a8d02f672a89f2805b00b403c8df080371e0400d402d88be06343398a688037021c06a8075017a03f401680b300361d7c0628b2d015613c484588f515a60e4c50f40c580ea021c05e854501fa00b40a881810e16031405586e10d0a0a1411c8163040e07d424784870e8e1ca42af40d5896e02aa05ec015016502de3a6858e810f1d6c043893f0166006c05b87a700aa296c2098128816f021c49f8c410166006c02a80a700e629cc0de80bd0a9e1d7c50f89bb142626244a789a304323ae2052c2bf03020292057ca1f13760a3c56b8988814b0afc0c380d4810f39f402a401b810e006c04cc0fd00a9021e00d85b51cf9006e00d80a505ca377c53982bb057201d40168187045d006e05780a50036026405b8307010e30c40398a730466377c620827c81330b94052801b02fa310404c807501fa00b204cc2d10575006e3ac81c10132029405781c300e6021c00d8307016e05f4620875f026505f61c58b2c826702bc05281c300e6021c18380b700ea0b9409982b9165a05f413a802c826702bc05281c300e6021c18380b705ca377c1c78545085209d40ce81b105be07cc099825307a5070e17282bd057608cc61041c18a9e02f2052c05b195602920dec38b087902960528a57015d04a650b8129142506de1c4904a8367109473f41af9f6e4322084c6790211068669086d119c608f20cfc0071ea9002e342810d20fa00b40a2800a8127050c049410982e630b4033835081931bac0a2837b03d1002e00b8c6b0126032401d800b021243aa049c09318d5065e3909040832b342c059400b9db6002a07fc3010d0a0a2412f808d0e2603fa0c6c54514b6117c53c8019092a135c27c851a820330d45b482dc807b296c2168a5b1cfa136c0ac87f30202061401e418394ca44dc686417f808e05ee18a8d07024d02fe21381af028a02fa0bcc1a3176d05ce216860a827f199c79a4105927e041209ed00300a9044e21985451f6a23bc49f84a900560562087c2c90ac104160238d6700a903365fc8054815304fc09e803a8137323c02a406992da1d843ac80690152043c64a80ce80d31d643b0896d00d2026c01b80390e3e02a41c19149058a31ea04dc7610eb2026c054ce9d1439026e3cc809a814742ac4ab865f13ad026e4b6879d0146364c04d803a8147026c01d8f45038230d433282e3062a3d9a04dd061019d01a6353809b019a028c3888105179a19847a281bf0c16376c20580a908d200ec6bd802d00d234e2054c4f70f5e02a2087c14b0e3e046c08740a9822619846ed8454814702a435580a282d7344400a4169998e027486141658a3e37ac67b40a594aa029417780b682c306fc73641399df2097464a400d801a04e20aec29718d1056e35581d482b315f42de41578afa1db20aac57d0bb9053e2be84b8829b16bc50141498b66280a0a3c5b1140504fe2ea8a02827b174c501413b8b02028209cc31504d504de176829c80af015c680413592f2026a037c06f009104ae33c909c824f))) (q (q (ReplayFast.packedGroup 6 0x9c298801509e2006c47582a90a31006e35381a11d3900165098a1f12da009c00d8021000a010632a894e807f352400a40058c2a14c44a78bd50b4a1d4c47b88bd0b462bac40887e911061fb4421882917021f2c53d88f5150a2b4c47e87d910c2212c0b88ba7000a08fc3a48df71cc62ccc536803f0b92384c6054021801a006c4b68a4101ca256c7ff81350ea601ec3a4874b20ea23dc09688611b9a017401089c70ed201b2010c00d12b60f64020802080bb003426484bd0836162c4ed85c51a4627fa020c00d06ba0622010c0f50fda219c6e08374803725b401385310036008474e8041195a017405840418d8a1b1c30a875311ee23d448087d715d6212c430800715a61f6c64187ed0f962e044218813100e01041b582251cb22d9c1cb83a714da13842e48c0b09d602dc4a08ed70282029c6d480b901a604042c88525129502de0b88baf0556036c3a6859080831b1c362875311ee2bac64187e911061fb4421882911ea2a1456988fd0fb2212c45e8945000a04dc0714021801a006c4b680270a6203944ad8fff138e1d4c03688f7068222f44258861004202dc02040218042132c26684c10bfe37743a485e70bca38342c7880b007e1f3205bc00d0d6a2d12020c75311ea2b4c72c89010fb623dc430884b117a02f406283691b962ebc15585ff008203ac077874d052e02dc1ef858d07fe0e9c2e48a6e818b39643658b811c2a36944ba40bd818a02f200dc96d0c2a009c29883d901c21d4c06b88fd11ea1f645698a85005a006c4a780e38d8e1d4c47b8aeb19061b143f6884304f21fa444188290f961ac447a8a8515a623f43ec884b117a05c400281d91886398c0cd877114da344c2e4870c81c300340728cad0162017474e40d785860f644b68615004e14c43a988f711fa23d445e8aeb10961f64569802d19061b1c36287ed0fd220a44218883129e00160b8823f04f207640d6800502ba179c65d81f6818b03dc07c82b2817b22b42d640a18b0a3a72049c72b0141009e05989e31426009c05e896d005a031406f819517a641944cf80930091031600680c50b02239a05ec9e3142625b406b80df017a419206bc00d005a009c09d80c58b4223e450c40bf801a028205ec19502322f4a013c0b3004e4192048c92f0636268a013c02701be06544b68bd300cb011c0928048804f009c4f1404f8eaa011a013ca13001a25b40328047009226ec50e836b004e287c2c087550b42285431d86ee804f003450e89bb0092011c013894f0bda01bc50a89890bc20a4c02783f080cb25b40328a150f5e00342f0863b143a01240238a1f0ea6009c47b88fd11ea253c57588cb15a62a140928811051a2cd44c48e5f1b5d0196006896d008e01242f68a1d004e253a027c53d0a6605b2022c3730dde03dc550402d801a2872013c65502e2045c47b88bd15d6212c16a8811051a38446c88b811bda07ea00dc13705b2250200bc06b008d003600d87b50166006c3d48a1f003600b40278017004e0ac4657821f008a0614032842b001a0052013c04f002e009c00d806b80064192013c1b70035007e1ed9064802f009c00b84810961005e00f804f0036005c4f18575139e0124048858314ca043c22d8154802f065400b801f009e262450b896d05260054093813e802f00b436a801b009e01ac086867f002e30b430580bf084e296400a406ba0ca007e50c806b003e25b2035c04f005a1d6c12a806b058e02f448c8bb5142e273c32c801501c229944fc8a14817b1e346bc80bc80d700b43ad8255032a1d7c0c789190fae3a3c4e7404f808e013c016801b00d6087c188893f1982061413a824480fb3f9c080406b805a25b4035801f803e12c2035c25500a9013e50c8047005a0414035875b009e3b944b68989129e0f3450a874915f101ae09e802c809f011c016847f00a900b650c801b009e0e24035802d14e6087c832808b002a3444062402d9426005400d806b009e087c0b3875b01c632b400c875f005a40cc03c80e9134601f40af80d681d30e5c7f38b71123230742ff84131e16015203ec06b01c600b403c80190036013c188821f071206442748e750462027413f803908c2015421190c4805b0054035804f0036038c188802d037e058429d807d1fce454c53c402d80d6038c00c801b009e087c6578389032200ac118827f08ce011c02a90cd084a00b2071c0150eb6006c035804f071232bc07185bb008e0c4448481af15fa10a47f38cb10469038e0dc867300a9031609c80e91df1013e3ad804f00d6284c50b8f7f156a25b42f18ba7129e005407081eb1429024e04a8a65012637fc18140b586360052027ca130ebe1d6c3268a17125e3dfc55a89a312da02d4071830514be04a41a788f711ea10042618ad3009e0d0c71040b5942e24bc7bf896d15620c1406288d280d7286450980fd003605f400190650eb6006c07e817d07121d7c05a8167142e2ad40c78b2b00d505f63af80fd014e06546158a5f11ee23d45698a851312268c00a83b3075629fc2a7800082e7436483240fd942628643af875b01fa32fc52f88f515a6063a07ec0471426015407e81950eb6286452f88f515a61d7c0c741639312268c68d8a7e81fb006c07e8908827f28644f18a150a3e380a00dc759003504ce50b8989142a268c14d8a5c81a3262417989ba80371d6c00d40ab8766) (ReplayFast.packedGroup 6 0x5402683c3004a25b40048e9b17a600142808054804b00540048059032a0014012804d12da001c1d68197014600c2012c009004a0654002835f002900960b58009805a002400383d9004a3d74013896d142a28640788989129e3e144978a630526032c13d812f11ee23f447a804515d6232c54282cd010201fc4358bbd18ce17ac3e687e90d821dcc2628fb8804f00240128f5d004e17d400381cd009a16044b68a15143203c44c4892f14c6010414988f711fa23d4684804515d6212c4658a85102a1fb43f487cb103e01440bb8e850f9901460d28c67059a020437d4025800e01344b6802501e200c64a780cb14d50096026800901760f0c00481d1008e0bf402a4009805a014400383d900b2002402687890b0225b450a8a1901e226244a78f85130a010413d8293025e032c47b88fd11ea011468488e50fb2232c54287ed004a0b34436888d023a21ac1db80850c4200c463a81d708a211e43994059809a00541e18cfc80a300b4026876512da01440ca8007142a268c02c8a1880a3013400a83c3066233ea026c0bf000f02cc00a8007016500f601a855f1b3a02a201ac45708b63f9c0e8400792da00d40038305125d00d600380df032a0b94026400781660054003803d190e015401e8091000e321c028906501d2001c3888bcd0cc22b145c58c87075a00d40cb8b730206019c06340518236343201ec015007a011c01e80070b0203a402880638032015433b8d7d0866359c085849d0a2e038a028c03d01e6015201ec007012225b43b08051007a018c05b80b9017a024c04382930c92068c06a88fd11ea232c542808d0375018e0288091000e25b43b0858100c6285c4c489bb05260dac50a80538bd2014a031c03d00a2029c048800712da1d842c080e90a6241f450b8a150016438c47b8aeb10960e8c6418989052642e452e88011a261a8c0888d85128900f60168a1500a20244003896d0ec200f450b85e900c61d94003406393120a4c2c0914100a705944f1403d81d219e40e68051014e001c048896d0ec21cac298907d01d610d409580e700e2151c2ce8a170bd2014c3b2914100c62a343778f2911da2154439803d0c8e1a8c4d989811006330c0d38841044209da029c78916c10146003809112da1d842c080e90eca025406080c9016e02f4049807b010e0d642f482950c9203540288aa10a3e014c04f8d7d0185032606080070eca018c47b8753142a19244a740c181d2298406040c39992060a060c67901ea01ba048c7af000d023656482cc809f0f2472640498d4e2f5201ec9a70c8e266a00ec94913d2192407b400b8c92191c4a3400781660084003800b0092013c832400b801612040748007200600745f68661002a01544d18b551f5629a414c8ac502ea15840aa813102860d54060889300e22ada005c0e9000e002c024906506be011a005c0e9000e19845f690030256005402a8a69066205140388ac50185001e059800b000e120407789e3142a25b401689a31376253c1b586490dde16840ba400b943e001c24080ef0e56278c50a896d129e19243a988fd11ea1f644658ad3150a28544a78649005a0f6402485790aea02444c48f850582398c13d84ed001500e6090892080171fc43cb87de800f02cc50f802101de0124077800713c60d0414480e90cf200e448c87d70ea615e407d8047001602441dd808c8073001c0778769051e03a43c783970017278c1a082890cf215e4832804701220cc404680ff019200e406c85170015001e0778a1512da00b44d1800711ee1d4c07d803d00ca262207ecce11c8103be0598021143e03bc24083d901d2268c83e8769142a03ec50b894f01ef1d4c47e88f511962b4c09040ef81de008207ac05514ca060c20580ea81df00b400a80f301d203bc21a805502560cc403881450a8e04242ce86a701f62f52077c0ef01d103ce07486791edd03be33c80eb91de3d7a074c027016500f60038855033e185c781400d801a00f2072c00d02ad038e006815881b3003406c40e1801a350206dc00d15c9035e0068b7a81a7003463740c5801a10fa05ec00d147502e60068994816f00344e3409f801a27ba049c00d1465021e006895a80f700344d7406d8ea6302c5ea88f70afe2d42013ca13005a01b44b680270c761d4c47b80070a620aa428c89a280db001450a40338c761d4c47a8ad311fa232c76788f7068a178445e8aeb00ba24043ed8033022a0ea41a3856f010d00ce31d85e1166a3b3c12d803306de210c07986ee80bb1b1c3ba82270bf9015e31d875311ea2b4c47e88cb11ee00fc1b2893a807f2bac3f7863b0bc22cd41a28daf19c2391a002ca13000a25b40138531007e193452f88f7005a0aa4145402f801a00ba028c00d00ad00fe01f8a19000a1c4400a85d900aa39841d6403f800a014465680b10e2200fa028c02d000a25b43a988f7117a2bac028895707fa28da028c7610f5e014202bc8f50a7206a2002c005001a024a020c6c10b462f52010c00d013d00160108005143219b400a84f100aa023c73080a880430014010848102ea2692010c027000a25b401680a1008214c43a98bd511ee22f457588110eea00841b985aa804338444a74005800a284a00dc0570029001600287530ca618dc00a8057139d0016006809f005a25b40028a190036005427880a480370a2433688f715d6)) (q (ReplayFast.packedGroup 6 0x140068009002e001400082e501a632fa004c02900aa13c40044029800a00240068017005e00a2006c021002a0024278800c806f0c244a4403592620c2c4de401380262722019c933061626fa004c0090041003e0078004801300b400480148057262417c892e804f253c186892e804b085c002400993460004004840d000a005c0008025042e0152012c00505120b94001868519ba242428b842f17c635843a385450a921bc42ce81af06ae1f744c44009801a00240008025006624ba012c30d129d00360028055012a3a2468685030ac500260028685006a01944848517085e124a000c02d00124194002800d00021602006c027004100060128001019e003400a40258012419400480a5000a00ac74e802517a900be002866d064a01cc04781df17e20552012c59d1cfa0092015c0270ec20082013c02700124192013c009009a0152012c05500130024029802e80130014004800100a6015c801805f00b2001c03480270b0215ac47b8aeb00810026002800100a6015c0048003008e0014000805300ae0024001802b195a1d4c47b8aeb002a001438581510ec20092015c0570002007e65a80148013018402380050246018478281bf06223f1c58f80990b0240143b08d0303663d9401b814f00563aec004801e80c3014400a40598006033a02bc0bf00a7000401fc4f10029009e0028311161a3c12012c59d04c1007e3a98aed215d00060168027005e007c02a801f008e014c00f80270002160402c88f711fa23d44658a85142a28644d1892f01e201844c4829b004a015c4f9803f02f2253a012c25500920092030c0051e0a06643b0911080b3349c3a94053803e011c01380770ea623dc45e8a151432284c35d88f91b763e7200fc02d004e00bc0299065000a0c9c3ea801e80a7001400080630005007e00f80270002422c47b8aeb00b2014c8328027003e422c47b8aeb009a0162018cf0500622c7a029c0050b02000c7828b1f006201043b08e9c806300140398b791fd1007e0028027006230443a988f715d6014c00f8059934628644dd8f2d1425014e018804d20c900c600280270002160404582eb155201dc3a988f715d600c41f4405183560012013c02d00ce0164013805100021d8400a8005000216040068061142a014c554906480a719244a1894512aa25041ad829b00a5016602c806780a2015433b8f6f008d0166002805900a200043b085810ea623dc0319065001a015a031c01500c3299c0024059800a01445548677004e0054002875311ea2a140bd884e80af27cc292813280a300043b0802700961d4c47b8aeb154d0136002832701a5009e3d78001804200b450f8015017e0014013863700020e1c0058f6f009a0014013863700020e1c0058f6f02fd013600b8004808b02244ab400b8016274c32f8952804f02fc0138001000a005c0028387008e00ce002831115d1009e3a98033004d009600284331ace00946be403391ea2b4c000803302c600141888cc1048a011402480830db20392024c0051ace137c0894045807e0392019c005000200cc1c38062804f0004019802700a900fe28380048067001419387d4804f00142198d671afa00f4012c21d0b3a0122004c35720d9000600a8a13001200b402284b5004a000451a89f1136227244cb85e10c760d6c14d81650ea623dc47a8901068e22f457588470a462a143ed805d172a0d241a580dd1995000650a8009005a011401384b5004a153c31d875311ee23f447a88cb15a62a146e28001009a00fc019897e804f12d44d3899912fa18ec013875302de08b447b88fd11ea0d1c4658ad3023e096a01fc3ab05362b4c5428aa51bfa2c0401f404d9306308c14d80aa808b00140048025002d00fe1d985d080670d6c3a98c0511ee23d448083470b4e2bac56987db0fde356c5fa8b5304820f72004c02d004a00247d2908b142a284c50f800511fa232c4d18057015e011a004c02500de287c5098025134628546ce80570152278c2af803522d1000600480571ade262c459829b07563c0c0008d09054d0096012802d0066268c50f908b11ea2a1450a894f05ee2622019c1cd0066009c025835b004a0f6425a8753180a23dc47a8901068e2bac56987db1d2a0f741ef822b099a1f2c72e8a1e8067268c4dd8045000a00cc4e88909007b05345824033800a0c943a9803311ed00a600280731cfa05240a68106804b00b40128fa5007e268c1ad803d007e00947d28029134500fe012908b11ee26ec01f89a3008b284c50f8057142900fe0028fa5062200ce2c2803e804b073401289d10ea623dc5758033004e3a541ad8e9d007a1612019c005004a27443a988f711ea2b4c47e88cb062600cc4d1803d06ae0aec4dd81af008a00fe01f8a12808b0014484842900c23f9c57e4033806626ec0028aeb0626242425d85851d3a40cc01f8775144228ac511836506c62cd407e403f800a008c50b4033800a0c4c4d280230b0a26a2012c1cd004a26ec013835b0066012c01ec7530dde23dc47e88f50b4a232c5698a15143e00fc5094033809600a63a988f715d6028474a402781c2269c4d889a50e5600ca012c005121200d401e842f0ac6157c04e815509f200a405f4007854a0016003802f000a02ca004c3af1c8d00160168009004a009c02a8195000a400c02340418ee600c62d089e2804f) (q (ReplayFast.packedGroup 5 0xbc02940098ea60f640038001006e002400785790025003e00780068013001c3a98001006e0f640078017002615ec83e8008802723d456988fd1196000c0008341127a24cc01c8934801f000c02386cf00060332003c02d001e02fc0038003002a13c402a4007801a01148198e9d000e000c0138012802f000c0008341007a27c400e89e6802700ec5094007800e00360018046800f0054007806b0006001c0229033001a012401d8a25144228ac0ad8a22801b001c03580030002017c0068013002e01c2009c0570772018c0f18064800f01ac0018067008a40cc00380230026016c01d40138032004a011d033000628ac5119043006a01b2009c0030076004c0768033004614fa01dcbd50ea6167447b80430a89001e81980670a9e01ac29881cd000600ec84c805b11ee23d45ea8ad3000e288412889bd028e288a003caeb0eea03e445e85fd00ba0ed400387d10a5e054c432403b8002000c00c804f1e4202a404d803a80cf01ac00180010512017c006805702ce0114819806300e22b9c2fe88c100ce243c777407197aa1674033406380520ee4031406b9d3a01163b4800080830104022400596820012034c30f0009019e13a800480cb14ec002406383b60012030cd150009017e131800480b339ec0024057812e0012003c007221d008e011800480a72ff4002405198720012026c24f000900de631800480630c44002402f80ea0012015c2bb000900a61bb8004804b062c002401986260012001c003001f1d94000400380060082004c8f515a623f44658001068227744a389d302422752001c003000a05cc0004003800a000405a80028003003c02a80010032003c02d822f05ca002400a80050dd2052c76e8fd302d20b72007c019001200040078a5700520014000803100320024000800f14ae0094014c0370aea02b402889cb0612251a012c005001e000400c8a5705ca01cc61888ab03023aec138400f80020064068801900de003c00cc02b004a006402a40258056011a00cc005000200ac01282e5197e006466082450052005200cc0190056015200cc005000200940158009197e2c7c00c82e50f5e005404e84070dd201f403c8f4a80570014000802500560134017402b800a00ac000803185ca1f52015c00500560134035402b804a0024015840d000100ae0188004804b00ac002808b20ca0094015c00100560054002800900020b941e18edd036a05a458f404d800a002458f8095002900de01b89b48093004c06b830b01b501063208fd8807b2524186892a805f000c84f4029809200f2004c009017d005e06282f901b500260048020801b24240024009802a) (ReplayFast.packedGroup 3 0x2cc0008003019e001400380b1195a00fc0004005800a000400180ce800b000c02a8001003e001c0528001000e18dc00d4001801a002400380011822095402040018012001c31b8001000a3dbc00540098096001e0008765000e000c00482e50022004c0308cbf001e08ba009c0110012001c0098003045e01bc02d401385ca000c0288001005200dc0158cbf009a39cc8658068802302fc0048007000600040028cbf045e013437580cc8013001c00180cf0011003e0008029000600c4026805900a200445894009817e00240104005804a19e400282870dd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  intro h44 h48 h58 h59 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1022,Z4131,Z1022,Z1022⟩,(R u1 Z1649 1),(R Z2566 u58 58)⟩,⟨⟨Z480,Z3633,Z480,Z480⟩,Z1198,Z1822,Z2690⟩,⟨⟨(R u70 Z668 70),Z3864,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R u71 Z2000 71),Z2817⟩,⟨⟨Z876,Z4065,Z876,Z876⟩,Z1516,Z2280,(R u128 (R u125 Z3187 125) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3496,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1069 6),Z4147,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1715 u2 2),(R Z2619 u59 59)⟩,⟨⟨(R Z522 u67 67),Z3710,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1235 57),Z1863,(R Z2724 u61 61)⟩,⟨⟨(R u7 Z706 7),Z4015,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,(R u57 Z2072 57),Z2850⟩,⟨⟨Z905,Z4081,Z905,Z905⟩,Z1539,Z2335,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3548,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4163,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,Z2652⟩,⟨⟨(R Z575 u108 108),Z3780,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1321 u122 122),(R u6 Z1915 6),Z2767⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4033,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1428,(R Z2142 u58 58),(R u128 Z2899 128)⟩,⟨⟨Z942,Z4097,Z942,Z942⟩,Z1566,Z2382,(R u128 (R Z3315 u112 112) 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3591,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1156 71),Z1783,Z2674⟩,⟨⟨Z619,Z3827,Z619,Z619⟩,(R Z1373 u123 123),Z1958,Z2793⟩,⟨⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z977,Z4114,Z977,Z977⟩,(R Z1612 u64 64),(R u57 Z2490 57),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z4135,Z1032,Z1032⟩,Z1661,Z2583⟩,⟨⟨(R Z496 u3 3),Z3644,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1207,Z1832,Z2694⟩,⟨⟨(R u70 Z676 70),Z3874,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,Z2005,Z2823⟩,⟨⟨Z884,(R (R Z4069 u48 48) u112 112),Z884,Z884⟩,Z1520,Z2289,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3505,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),Z4151,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,Z2630⟩,⟨⟨Z528,Z3733,Z528,Z528⟩,Z1274,(R Z1875 u5 5),Z2754⟩,⟨⟨(R u71 Z720 71),Z4019,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R u57 Z2080 57),Z2858⟩,⟨⟨(R Z919 u3 3),Z4085,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1544,Z2348,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3563,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4167,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,Z2656⟩,⟨⟨(R Z579 u108 108),Z3787,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1344 u59 59),(R u6 Z1923 6),Z2776⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4037,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R Z1450 u61 61),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R Z949 u67 67),Z4101,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1572,Z2396,Z3319⟩⟩,⟨⟨⟨Z453,Z3606,Z453,Z453⟩,Z1170,(R Z1794 u67 67),Z2678⟩,⟨⟨(R u6 Z635 6),Z3833,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,(R u7 Z1971 7),Z2800⟩,⟨⟨Z847,Z4053,Z847,Z847⟩,Z1493,(R u44 Z2225 44),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z982,Z4118,Z982,Z982⟩,(R u128 Z1617 128),(R u57 Z2499 57),Z3375⟩⟩⟩,⟨⟨⟨⟨Z141,Z3469,Z141,Z141⟩,⟨(R Z1053 u69 69),Z4139,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z506,Z3661,Z506,Z506⟩,(R Z1215 u72 72),Z1841,Z2698⟩,⟨⟨Z686,Z3879,Z686,Z686⟩,Z1402,(R (R Z2033 u8 8) u48 48),Z2837⟩,⟨⟨(R Z894 u66 66),Z4073,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1531,(R Z2302 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3512,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4155,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z554,Z3749,Z554,Z554⟩,(R Z1294 u58 58),Z1890,Z2758⟩,⟨⟨(R u71 Z727 71),Z4025,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2117,(R Z2883 u64 64)⟩,⟨⟨Z926,Z4089,Z926,Z926⟩,Z1552,Z2361,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3570,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1142 71),(R Z1768 u3 3),Z2660⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,(R Z1348 u59 59),(R u70 Z1938 70),Z2782⟩,⟨⟨(R u1 Z798 1),Z4041,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1454 u61 61),(R u44 Z2175 44),Z3052⟩,⟨⟨Z953,Z4106,Z953,Z953⟩,Z1583,(R Z2404 u48 48),Z3325⟩⟩,⟨⟨⟨Z460,Z3614,Z460,Z460⟩,Z1178,Z1799,Z2682⟩,⟨⟨(R u6 Z647 6),Z3841,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1381,(R u7 Z1978 7),Z2806⟩,⟨⟨Z860,Z4057,Z860,Z860⟩,Z1499,(R u44 Z2232 44),Z3178⟩,⟨⟨Z992,Z4122,Z992,Z992⟩,(R u128 Z1626 128),(R u57 Z2506 57),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3488,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1057,(R (R Z4143 u48 48) u112 112),Z1057,Z1057⟩,Z1701,Z2607⟩,⟨⟨Z513,Z3689,Z513,Z513⟩,(R u57 Z1226 57),(R Z1849 u108 108),Z2707⟩,⟨⟨(R u7 Z700 7),Z3883,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1406,(R (R Z2059 u72 72) u112 112),Z2841⟩,⟨⟨Z898,Z4077,Z898,Z898⟩,Z1535,(R u125 Z2318 125),(R u128 (R u125 Z3239 125) 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z4159,Z1105,Z1105⟩,(R Z1742 u66 66),Z2648⟩,⟨⟨Z561,Z3771,Z561,Z561⟩,(R (R Z1317 u89 89) u122 122),(R Z1902 u69 69),Z2762⟩,⟨⟨Z735,Z4029,Z735,Z735⟩,Z1422,Z2126,(R u128 Z2890 128)⟩,⟨⟨Z933,Z4093,Z933,Z933⟩,Z1561,(R Z2376 u112 112),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨Z431,Z3577,Z431,Z431⟩,(R u71 Z1150 71),Z1775,Z2664⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,Z1365,(R u70 Z1947 70),Z2786⟩,⟨⟨(R u1 Z806 1),Z4045,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,Z2185,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z973,Z4110,Z973,Z973⟩,Z1587,Z2427,Z3335⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3619,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1187 u8 8),Z1806,Z2686⟩,⟨⟨(R u6 Z653 6),Z3860,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,(R u71 Z1993 71),Z2812⟩,⟨⟨(R Z870 u2 2),Z4061,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1509,(R u44 Z2239 44),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z1002,Z4127,Z1002,Z1002⟩,Z1634,Z2548,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1025 u5 5),(R (R Z4132 u48 48) u112 112),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),(R Z2567 u58 58)⟩,⟨⟨Z484,Z3635,Z484,Z484⟩,Z1200,Z1826,Z2691⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u71 Z2002 71),Z2819⟩,⟨⟨Z878,Z4066,Z878,Z878⟩,Z1517,Z2283,(R u128 (R u125 Z3188 125) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3498,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1071 6),Z4148,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,(R Z2620 u59 59)⟩,⟨⟨(R Z525 u67 67),Z3716,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1237,Z1866,(R Z2726 u61 61)⟩,⟨⟨Z709,Z4016,Z709,Z709⟩,Z1411,(R u57 Z2074 57),Z2853⟩,⟨⟨Z907,(R (R Z4082 u48 48) u112 112),Z907,Z907⟩,Z1540,Z2337,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4164,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1747,Z2653⟩,⟨⟨(R Z576 u108 108),Z3783,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1322,(R u6 Z1918 6),Z2768⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,Z1430,Z2161,(R u128 Z2900 128)⟩,⟨⟨(R Z945 u67 67),Z4098,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1567,Z2393,(R u128 (R Z3316 u112 112) 128)⟩⟩,⟨⟨⟨Z448,Z3593,Z448,Z448⟩,Z1158,Z1784,Z2675⟩,⟨⟨(R Z627 u69 69),Z3828,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1965 7),Z2794⟩,⟨⟨(R u65 Z830 65),Z4050,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z978,(R (R Z4115 u48 48) u112 112),Z978,Z978⟩,(R Z1613 u64 64),(R u57 Z2493 57),Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,Z4136,Z1035,Z1035⟩,(R u65 Z1670 65),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z501,Z3645,Z501,Z501⟩,(R Z1210 u72 72),Z1835,Z2695⟩,⟨⟨(R u70 Z677 70),Z3875,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,Z2011,Z2824⟩,⟨⟨Z886,Z4070,Z886,Z886⟩,Z1525,(R Z2297 u61 61),Z3231⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3508,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),Z4152,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,Z2639⟩,⟨⟨(R u44 Z531 44),Z3735,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1291 u58 58),Z1879,Z2755⟩,⟨⟨(R u71 Z721 71),Z4021,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u57 Z2081 57),Z2859⟩,⟨⟨(R Z921 u3 3),Z4086,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1547,(R Z2351 u48 48),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3564,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1754,Z2657⟩,⟨⟨Z580,Z3789,Z580,Z580⟩,(R Z1345 u59 59),(R u6 Z1924 6),Z2777⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4038,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,(R Z1451 u61 61),(R (R Z2168 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R Z950 u67 67),Z4102,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1578,Z2398,Z3320⟩⟩,⟨⟨⟨Z454,Z3610,Z454,Z454⟩,Z1172,(R Z1795 u67 67),Z2679⟩,⟨⟨(R u6 Z638 6),Z3835,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,(R u7 Z1974 7),Z2801⟩,⟨⟨Z854,Z4054,Z854,Z854⟩,Z1494,(R u44 Z2226 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z985,Z4119,Z985,Z985⟩,(R u128 Z1620 128),(R u57 Z2502 57),Z3376⟩⟩⟩,⟨⟨⟨⟨Z161,Z3470,Z161,Z161⟩,⟨(R Z1054 u69 69),(R (R Z4140 u48 48) u112 112),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,(R Z2593 u122 122)⟩,⟨⟨Z507,Z3663,Z507,Z507⟩,(R u57 Z1220 57),(R Z1846 u108 108),Z2699⟩,⟨⟨(R u7 Z688 7),Z3880,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,Z2038,Z2838⟩,⟨⟨(R Z895 u66 66),Z4074,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1532,(R u125 Z2305 125),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3517,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1100 70),Z4156,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,(R Z2645 u123 123)⟩,⟨⟨Z555,Z3756,Z555,Z555⟩,(R Z1295 u58 58),Z1895,Z2759⟩,⟨⟨(R u71 Z729 71),Z4026,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,(R u44 Z2121 44),(R Z2884 u64 64)⟩,⟨⟨Z928,Z4090,Z928,Z928⟩,Z1553,Z2362,(R u128 Z3303 128)⟩⟩,⟨⟨⟨Z421,Z3572,Z421,Z421⟩,(R u71 Z1144 71),(R Z1771 u3 3),Z2661⟩,⟨⟨(R Z601 u5 5),Z3805,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1353,(R u70 Z1940 70),Z2783⟩,⟨⟨(R u1 Z800 1),Z4042,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u125 Z1463 125),(R u44 Z2177 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z955,Z4107,Z955,Z955⟩,Z1584,Z2419,Z3328⟩⟩,⟨⟨⟨Z463,Z3615,Z463,Z463⟩,Z1181,Z1800,Z2683⟩,⟨⟨(R u6 Z648 6),Z3854,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1382,Z1979,Z2807⟩,⟨⟨Z863,Z4058,Z863,Z863⟩,Z1500,(R u44 Z2233 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z998,(R (R Z4124 u48 48) u112 112),Z998,Z998⟩,(R u128 Z1628 128),Z2511,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3489,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1063 6),(R (R Z4144 u48 48) u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,(R Z2615 u59 59)⟩,⟨⟨Z516,Z3691,Z516,Z516⟩,(R u57 Z1229 57),(R Z1850 u108 108),Z2713⟩,⟨⟨(R u7 Z701 7),Z3884,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1407,(R (R Z2061 u72 72) u112 112),Z2843⟩,⟨⟨Z900,Z4078,Z900,Z900⟩,Z1536,(R Z2324 u105 105),(R u128 (R u125 Z3240 125) 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3524,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1113 7),Z4160,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1743 u66 66),Z2649⟩,⟨⟨Z564,Z3775,Z564,Z564⟩,(R (R Z1318 u89 89) u122 122),Z1905,Z2764⟩,⟨⟨Z742,Z4030,Z742,Z742⟩,Z1423,(R u44 Z2128 44),(R u128 Z2893 128)⟩,⟨⟨Z935,(R (R Z4094 u48 48) u112 112),Z935,Z935⟩,Z1562,(R Z2378 u112 112),(R u128 Z3312 128)⟩⟩,⟨⟨⟨Z433,Z3579,Z433,Z433⟩,(R u71 Z1152 71),Z1777,Z2665⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1949 70),Z2790⟩,⟨⟨(R u1 Z811 1),Z4046,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R Z2196 u59 59),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z974,Z4111,Z974,Z974⟩,Z1598,(R Z2430 u112 112),Z3339⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3620,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1191,(R u44 Z1808 44),Z2687⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,(R u71 Z1994 71),Z2813⟩,⟨⟨Z872,Z4062,Z872,Z872⟩,Z1510,(R u44 Z2243 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z1003,Z4128,Z1003,Z1003⟩,Z1640,(R Z2562 u58 58),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1027 u5 5),Z4133,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),Z2579⟩,⟨⟨Z490,Z3641,Z490,Z490⟩,Z1202,Z1828,Z2692⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u71 Z2003 71),Z2820⟩,⟨⟨Z880,Z4067,Z880,Z880⟩,Z1518,Z2285,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3500,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1073 6),Z4149,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,Z2626⟩,⟨⟨(R Z526 u67 67),Z3718,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1269,Z1869,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z714 71),Z4017,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u57 Z2076 57),Z2854⟩,⟨⟨Z913,Z4083,Z913,Z913⟩,Z1541,Z2339,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3551,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4165,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,Z2654⟩,⟨⟨(R Z577 u108 108),Z3784,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1327,(R u6 Z1920 6),Z2770⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1433,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u128 Z2903 128)⟩,⟨⟨(R Z947 u67 67),Z4099,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1569,Z2394,Z3317⟩⟩,⟨⟨⟨Z450,Z3596,Z450,Z450⟩,Z1163,Z1786,Z2676⟩,⟨⟨(R Z628 u69 69),Z3829,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u7 Z1967 7),Z2796⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4051,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,(R (R Z2221 u108 108) u123 123),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z979,Z4116,Z979,Z979⟩,Z1614,(R u57 Z2496 57),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,Z4137,Z1037,Z1037⟩,(R u65 Z1673 65),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z503,Z3651,Z503,Z503⟩,(R Z1212 u72 72),Z1837,Z2696⟩,⟨⟨(R u70 Z679 70),Z3876,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,Z2017,Z2829⟩,⟨⟨Z889,Z4071,Z889,Z889⟩,Z1526,(R Z2299 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3509,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1086 70),Z4153,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u44 Z540 44),Z3742,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1292 u58 58),Z1880,Z2756⟩,⟨⟨(R u71 Z723 71),Z4022,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R u57 Z2083 57),(R Z2880 u64 64)⟩,⟨⟨(R Z924 u3 3),Z4087,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1549,(R Z2355 u48 48),(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3566,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1760,Z2658⟩,⟨⟨Z590,Z3792,Z590,Z590⟩,(R Z1346 u59 59),(R u6 Z1925 6),Z2778⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4039,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,(R Z1452 u61 61),(R (R Z2169 u108 108) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z951,Z4103,Z951,Z951⟩,Z1579,Z2399,Z3321⟩⟩,⟨⟨⟨Z457,Z3611,Z457,Z457⟩,Z1174,(R Z1797 u67 67),Z2680⟩,⟨⟨(R u6 Z642 6),Z3837,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1379,(R u7 Z1976 7),Z2803⟩,⟨⟨Z856,(R (R Z4055 u48 48) u112 112),Z856,Z856⟩,Z1496,(R u44 Z2227 44),(R u125 Z3155 125)⟩,⟨⟨Z986,Z4120,Z986,Z986⟩,(R u128 Z1622 128),(R u57 Z2503 57),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3472,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z1055 u69 69),(R (R Z4141 u48 48) u112 112),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1696,Z2594⟩,⟨⟨Z510,Z3670,Z510,Z510⟩,(R u57 Z1223 57),(R Z1847 u108 108),Z2700⟩,⟨⟨(R u7 Z694 7),Z3881,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,Z2043,Z2839⟩,⟨⟨(R Z896 u66 66),Z4075,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1533,(R u125 Z2310 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z4157,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z556,Z3757,Z556,Z556⟩,Z1309,(R Z1900 u69 69),Z2760⟩,⟨⟨(R u71 Z730 71),Z4027,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,Z2122,(R Z2885 u64 64)⟩,⟨⟨Z929,Z4091,Z929,Z929⟩,Z1555,Z2372,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z424,Z3574,Z424,Z424⟩,(R u71 Z1146 71),Z1773,Z2662⟩,⟨⟨(R Z602 u5 5),Z3806,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1354,(R u70 Z1944 70),Z2784⟩,⟨⟨(R u1 Z802 1),Z4043,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1475 u89 89),Z2181,(R u128 Z3096 128)⟩,⟨⟨Z956,Z4108,Z956,Z956⟩,Z1585,Z2421,Z3331⟩⟩,⟨⟨⟨Z466,Z3616,Z466,Z466⟩,(R Z1184 u8 8),(R u44 Z1801 44),Z2684⟩,⟨⟨(R u6 Z650 6),Z3858,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1383,(R u71 Z1988 71),Z2808⟩,⟨⟨(R Z866 u2 2),Z4059,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1505,(R u44 Z2237 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1000,Z4125,Z1000,Z1000⟩,(R u128 Z1629 128),Z2541,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3491,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1065 6),(R (R Z4145 u48 48) u112 112),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1707,(R Z2616 u59 59)⟩,⟨⟨Z519,Z3696,Z519,Z519⟩,(R u57 Z1231 57),(R Z1851 u108 108),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3885,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R u57 Z2067 57),Z2844⟩,⟨⟨Z902,Z4079,Z902,Z902⟩,Z1537,Z2329,(R u128 (R u125 Z3241 125) 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3545,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4161,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1744 u66 66),Z2650⟩,⟨⟨Z567,Z3776,Z567,Z567⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1912 6),Z2765⟩,⟨⟨Z745,Z4031,Z745,Z745⟩,Z1426,(R u44 Z2130 44),(R u128 Z2894 128)⟩,⟨⟨Z937,Z4095,Z937,Z937⟩,Z1563,(R Z2379 u112 112),(R u128 (R Z3313 u112 112) 128)⟩⟩,⟨⟨⟨Z437,Z3582,Z437,Z437⟩,(R u71 Z1153 71),Z1778,Z2666⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1950 70),Z2791⟩,⟨⟨Z814,Z4047,Z814,Z814⟩,Z1486,Z2214,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z975,Z4112,Z975,Z975⟩,(R Z1609 u64 64),(R Z2432 u112 112),Z3341⟩⟩,⟨⟨⟨Z474,Z3629,Z474,Z474⟩,Z1194,(R u44 Z1810 44),Z2688⟩,⟨⟨(R u70 Z664 70),Z3862,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,(R u71 Z1997 71),Z2814⟩,⟨⟨Z873,Z4063,Z873,Z873⟩,Z1512,Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1004,Z4129,Z1004,Z1004⟩,(R u1 Z1644 1),(R Z2563 u58 58),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3441,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1031,Z4134,Z1031,Z1031⟩,(R u1 Z1655 1),Z2580⟩,⟨⟨Z493,Z3642,Z493,Z493⟩,Z1204,Z1829,Z2693⟩,⟨⟨(R u70 Z674 70),Z3873,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,(R u71 Z2004 71),Z2821⟩,⟨⟨Z882,Z4068,Z882,Z882⟩,Z1519,Z2287,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3501,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4150,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,Z2627⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,Z1271,(R Z1874 u5 5),Z2753⟩,⟨⟨(R u71 Z717 71),Z4018,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R u57 Z2078 57),Z2856⟩,⟨⟨Z916,Z4084,Z916,Z916⟩,Z1543,Z2346,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3555,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1126 7),Z4166,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1751,Z2655⟩,⟨⟨(R Z578 u108 108),Z3786,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1343,(R u6 Z1921 6),Z2771⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4036,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1439,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2908⟩,⟨⟨(R Z948 u67 67),Z4100,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1571,Z2395,Z3318⟩⟩,⟨⟨⟨Z451,Z3603,Z451,Z451⟩,Z1168,Z1789,Z2677⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1376,(R u7 Z1968 7),Z2797⟩,⟨⟨Z845,Z4052,Z845,Z845⟩,Z1492,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z981,Z4117,Z981,Z981⟩,Z1616,(R u57 Z2497 57),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3465,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1051 u69 69),Z4138,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z504,Z3654,Z504,Z504⟩,(R Z1213 u72 72),Z1838,Z2697⟩,⟨⟨Z682,Z3877,Z682,Z682⟩,Z1400,Z2023,Z2833⟩,⟨⟨(R Z892 u66 66),Z4072,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1528,(R Z2301 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3510,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z4154,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u44 Z543 44),Z3746,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1293 u58 58),Z1884,Z2757⟩,⟨⟨(R u71 Z726 71),(R (R Z4024 u48 48) u112 112),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2086,(R Z2881 u64 64)⟩,⟨⟨Z925,Z4088,Z925,Z925⟩,Z1550,Z2360,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3568,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1763,Z2659⟩,⟨⟨Z596,Z3801,Z596,Z596⟩,(R Z1347 u59 59),(R u70 Z1935 70),Z2780⟩,⟨⟨(R u1 Z795 1),(R (R Z4040 u48 48) u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z952,(R (R Z4105 u48 48) u112 112),Z952,Z952⟩,Z1582,Z2401,Z3323⟩⟩,⟨⟨⟨Z459,Z3613,Z459,Z459⟩,Z1176,(R Z1798 u67 67),Z2681⟩,⟨⟨(R u6 Z644 6),Z3839,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1380,(R u7 Z1977 7),Z2804⟩,⟨⟨Z858,Z4056,Z858,Z858⟩,Z1497,(R u44 Z2231 44),Z3158⟩,⟨⟨Z987,Z4121,Z987,Z987⟩,(R u128 Z1623 128),(R u57 Z2505 57),Z3380⟩⟩⟩,⟨⟨⟨⟨Z187,Z3483,Z187,Z187⟩,⟨(R Z1056 u69 69),(R (R Z4142 u48 48) u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1699,Z2601⟩,⟨⟨Z512,Z3684,Z512,Z512⟩,(R u57 Z1225 57),Z1848,Z2704⟩,⟨⟨(R u7 Z695 7),Z3882,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,Z2049,Z2840⟩,⟨⟨(R Z897 u66 66),Z4076,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1534,(R u125 Z2316 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3521,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z4158,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1741 u66 66),Z2647⟩,⟨⟨Z558,Z3763,Z558,Z558⟩,Z1312,(R Z1901 u69 69),Z2761⟩,⟨⟨(R u71 Z732 71),Z4028,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,Z2124,(R u128 Z2887 128)⟩,⟨⟨Z931,Z4092,Z931,Z931⟩,Z1558,Z2374,(R u128 Z3308 128)⟩⟩,⟨⟨⟨Z427,Z3575,Z427,Z427⟩,(R u71 Z1148 71),Z1774,Z2663⟩,⟨⟨Z607,Z3816,Z607,Z607⟩,Z1356,(R u70 Z1946 70),Z2785⟩,⟨⟨(R u1 Z804 1),Z4044,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2183,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z962,Z4109,Z962,Z962⟩,Z1586,Z2425,Z3333⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3617,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1186 u8 8),(R u44 Z1804 44),Z2685⟩,⟨⟨(R u6 Z651 6),Z3859,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,(R u71 Z1991 71),Z2811⟩,⟨⟨(R Z868 u2 2),Z4060,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1508,(R u44 Z2238 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z1001,Z4126,Z1001,Z1001⟩,(R u128 Z1633 128),Z2545,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3495,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),(R (R Z4146 u48 48) u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1710,(R Z2618 u59 59)⟩,⟨⟨(R Z521 u67 67),Z3703,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1232 57),Z1860,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3886,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R u57 Z2070 57),Z2849⟩,⟨⟨Z903,Z4080,Z903,Z903⟩,Z1538,Z2334,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4162,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1745 u66 66),Z2651⟩,⟨⟨Z574,Z3778,Z574,Z574⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1914 6),Z2766⟩,⟨⟨Z751,Z4032,Z751,Z751⟩,Z1427,Z2135,(R u128 Z2896 128)⟩,⟨⟨Z939,Z4096,Z939,Z939⟩,Z1565,(R Z2381 u112 112),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨Z440,Z3589,Z440,Z440⟩,(R u71 Z1155 71),Z1780,Z2667⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1951 70),Z2792⟩,⟨⟨(R u65 Z821 65),Z4048,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z976,Z4113,Z976,Z976⟩,(R Z1610 u64 64),(R Z2433 u112 112),Z3351⟩⟩,⟨⟨⟨Z477,Z3632,Z477,Z477⟩,Z1196,(R u44 Z1817 44),Z2689⟩,⟨⟨(R u70 Z667 70),Z3863,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R u71 Z1999 71),Z2815⟩,⟨⟨Z875,Z4064,Z875,Z875⟩,Z1513,Z2278,(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z1019,Z4130,Z1019,Z1019⟩,(R u1 Z1647 1),(R Z2565 u58 58),Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
