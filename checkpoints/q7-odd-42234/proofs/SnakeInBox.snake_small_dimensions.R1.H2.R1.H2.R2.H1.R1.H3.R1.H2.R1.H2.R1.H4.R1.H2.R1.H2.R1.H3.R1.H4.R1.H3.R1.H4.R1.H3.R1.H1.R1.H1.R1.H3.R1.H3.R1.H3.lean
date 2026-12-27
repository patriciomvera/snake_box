import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (lf 548883) (lf 139100905971885) (lf 13134568226422339960868) (lf 119858042454056)) (node (lf 10537361557) (lf 117111747289283) (lf 9298226494919463764140) (lf 131954818023496)) (node (lf 8560118009301034123400) (lf 16174948553) (lf 8523849793) (lf 8560118009301034123400)) (node (lf 1499191) (lf 51133398294605) (lf 3342661) (lf 1499191))) (node (node (lf 1695903) (lf 140200686117051) (lf 62129453998121) (lf 1474612)) (node (lf 14966841503) (lf 113263121064130) (lf 1974385) (lf 128657222615126)) (node (lf 15906218149) (lf 121510599237829) (lf 3547567) (lf 15906218149)) (node (lf 66524279136297) (lf 139103053717709) (lf 3391835) (lf 66524279136297))) (node (node (lf 117110136283283) (lf 106115691421857) (lf 13355938164705535475786) (lf 136351656640566)) (node (lf 29140078370853) (lf 58829979639883) (lf 811091) (lf 139653278580836)) (node (lf 35737416622121) (lf 1777753) (lf 3490073) (lf 35737416622121)) (node (lf 136901614297257) (lf 17114587343) (lf 3482023) (lf 136901614297257))) (node (node (lf 10330573028833030750228) (lf 6644342851) (lf 68726792429645) (lf 116561118134336)) (node (lf 1324087980348203042) (lf 5302214727) (lf 2089179) (lf 1324087980348203042)) (node (lf 3691405331) (lf 136903762043081) (lf 3473717) (lf 3691405331)) (node (lf 35738222026797) (lf 122060556337312) (lf 3391869) (lf 35738222026797)))) (node (node (node (lf 1597603) (lf 9298010295745849426076) (lf 130307497435301) (lf 131952670539816)) (node (lf 14832378013) (lf 125908377215173) (lf 62129856929839) (lf 117661971955796)) (node (lf 58827831861283) (lf 5704933395) (lf 8389599345) (lf 58827831861283)) (node (lf 105015777091735) (lf 68725718605853) (lf 3440975) (lf 105015777091735))) (node (node (lf 1812111379) (lf 140200686117039) (lf 132506789388457) (lf 138550545711156)) (node (lf 12953329823) (lf 57729259986953) (lf 132507192074449) (lf 139652339056726)) (node (lf 3154468903) (lf 120960776315028) (lf 3244301) (lf 3154468903)) (node (lf 66524816023605) (lf 52232909938767) (lf 3342691) (lf 66524816023605))) (node (node (lf 1237015) (lf 106115557171377) (lf 13355938164155175485482) (lf 109963645616186)) (node (lf 99517145063587) (lf 1679437) (lf 2039929) (lf 2064508)) (node (lf 132504104607919) (lf 66526426882121) (lf 3277089) (lf 132504104607919)) (node (lf 136902151184553) (lf 14967087313) (lf 3473779) (lf 136902151184553))) (node (node (lf 1269787) (lf 13624713411) (lf 139104396091627) (lf 1572928)) (node (lf 100067236438178) (lf 14027448519) (lf 1794235) (lf 100067236438178)) (node (lf 11363464596172608782372) (lf 16711885001) (lf 3408183) (lf 11363464596172608782372)) (node (lf 68723570860085) (lf 6778806339) (lf 3359103) (lf 68723570860085)))) (node (node (node (lf 1638537) (lf 69823350956087) (lf 129757741613220) (lf 100067638165556)) (node (lf 6375858207) (lf 1026937276696404162) (lf 132507192090799) (lf 128657088397396)) (node (lf 1417261) (lf 6107586627) (lf 3187075) (lf 1417261)) (node (lf 101167352037526) (lf 14832853197) (lf 3424597) (lf 101167352037526))) (node (node (lf 1220629) (lf 7084410014100092207262) (lf 136905372803241) (lf 109963377180726)) (node (lf 6644129827) (lf 128107132035271) (lf 132507057856689) (lf 131956025983066)) (node (lf 11879702695) (lf 12617996333166656897094) (lf 3162383) (lf 11879702695)) (node (lf 4362543145) (lf 69825364418639) (lf 3457381) (lf 4362543145))) (node (node (lf 3691241495) (lf 869299194305118384) (lf 62129722712141) (lf 125356808634426)) (node (lf 125906229469349) (lf 14832771277) (lf 16712007864) (lf 138554169589866)) (node (lf 864788446912544936) (lf 5973385289) (lf 3244331) (lf 864788446912544936)) (node (lf 34638710399003) (lf 14966988961) (lf 3375481) (lf 34638710399003))) (node (node (lf 837756402579759250) (lf 55531042021443) (lf 132507057823949) (lf 138551351017536)) (node (lf 57727112224777) (lf 16040714439) (lf 16980353213) (lf 57727112224777)) (node (lf 11363464596172608667668) (lf 51133398278171) (lf 3522871) (lf 11363464596172608667668)) (node (lf 106115557187757) (lf 13060772240729089523746) (lf 3506559) (lf 106115557187757)))) (node (node (node (lf 1679533) (lf 69823216705583) (lf 62129454227497) (lf 116560312827956)) (node (lf 14966595743) (lf 47833655337027) (lf 1144046262788374734) (lf 139652204838996)) (node (lf 90673421238059478307651620) (lf 12544200349672429731908) (lf 3326211) (lf 90673421238059478307651620)) (node (lf 3825655861) (lf 16980353237) (lf 3408215) (lf 3825655861))) (node (node (lf 3557007381) (lf 9371806279240076607646) (lf 1080992018976014504) (lf 125356540198966)) (node (lf 1351717) (lf 8560226109437932765320) (lf 1085498367919587504) (lf 128658162139236)) (node (lf 16040452267) (lf 122060287959238) (lf 3391763) (lf 16040452267)) (node (lf 101717107974313) (lf 14967070879) (lf 3391851) (lf 101717107974313))) (node (node (lf 118209782145171) (lf 869298094524989600) (lf 59930565189677) (lf 136351925076026)) (node (lf 1026919682631049378) (lf 15906611405) (lf 2072811) (lf 139654083887216)) (node (lf 3557187619) (lf 119311441764553) (lf 3309873) (lf 3557187619)) (node (lf 11584825526706189451290) (lf 14564335777) (lf 3506553) (lf 11584825526706189451290))) (node (node (lf 2214830101) (lf 55531042086981) (lf 139104127590605) (lf 119860189937736)) (node (lf 101716705222821) (lf 62127843434569) (lf 17114718431) (lf 101716705222821)) (node (lf 103366442524836) (lf 14967087323) (lf 3350935) (lf 103366442524836)) (node (lf 106115557138589) (lf 59930162274341) (lf 105564391079976) (lf 106115557138589))))) (node (node (node (node (lf 141841429446674) (lf 9298023808194401697964) (lf 130307766132933) (lf 125355600674856)) (node (lf 12684861595) (lf 125908377182403) (lf 1957999) (lf 136352864600136)) (node (lf 8560118009301034107016) (lf 1080978823360118984) (lf 8523817073) (lf 8560118009301034107016)) (node (lf 11437260579666835947558) (lf 68725718605909) (lf 3342663) (lf 11437260579666835947558))) (node (node (lf 1695919) (lf 106115691372719) (lf 66527500509225) (lf 128654940913716)) (node (lf 1318945) (lf 117661570228418) (lf 132507192107241) (lf 131955757547606)) (node (lf 15906349229) (lf 121510599237781) (lf 3383707) (lf 15906349229)) (node (lf 8120639543) (lf 139103053717661) (lf 3342685) (lf 8120639543))) (node (node (lf 117110136348821) (lf 106115691389105) (lf 13355938164705535475754) (lf 138550679928886)) (node (lf 55528357437477) (lf 58829979607107) (lf 811059) (lf 1917034)) (node (lf 35737416605737) (lf 48934106603593) (lf 3522841) (lf 35737416605737)) (node (lf 106115288703145) (lf 17114587295) (lf 3359091) (lf 106115288703145))) (node (node (lf 10330573028832359645192) (lf 5033746499) (lf 68726792429613) (lf 117660629778496)) (node (lf 100617059377319) (lf 6375989319) (lf 2089147) (lf 100617059377319)) (node (lf 3959840803) (lf 14564368585) (lf 3506485) (lf 3959840803)) (node (lf 68723839311931) (lf 122060287901856) (lf 3416479) (lf 68723839311931)))) (node (node (node (lf 13020446866) (lf 1564735) (lf 129757943210180) (lf 136350717116456)) (node (lf 12684861589) (lf 125908377247941) (lf 69826438324303) (lf 119860995244116)) (node (lf 10994736874783114616866) (lf 6107619411) (lf 8389599297) (lf 10994736874783114616866)) (node (lf 101717107859607) (lf 68725718556749) (lf 3342673) (lf 101717107859607))) (node (node (lf 82814444134824463330082835) (lf 140200686117023) (lf 136904835899593) (lf 139650057355316)) (node (lf 12953329821) (lf 99135754527523827993837576) (lf 132507192074417) (lf 125358956118106)) (node (lf 4228243499) (lf 118761551593620) (lf 3260685) (lf 4228243499)) (node (lf 3825639465) (lf 69825364451415) (lf 3375461) (lf 3825639465))) (node (node (lf 2080563219) (lf 106115557171361) (lf 1941613) (lf 116560715481146)) (node (lf 125906229436579) (lf 6241755205) (lf 1693419987324829752) (lf 2080894)) (node (lf 106114751766697) (lf 5973401673) (lf 3211559) (lf 106114751766697)) (node (lf 864792845495992488) (lf 14967087265) (lf 3506547) (lf 864792845495992488))) (node (node (lf 50031738724379) (lf 1613893) (lf 132507057873101) (lf 128655746220096)) (node (lf 22542605918217) (lf 14966989007) (lf 2072701) (lf 22542605918217)) (node (lf 11363464596172608782356) (lf 1117012018962530504) (lf 3424567) (lf 11363464596172608782356)) (node (lf 68723570860077) (lf 6778806307) (lf 3383707) (lf 68723570860077)))) (node (node (node (lf 147339658756124) (lf 34638576148527) (lf 1062977070777794724) (lf 102266661453876)) (node (lf 10805829787) (lf 1026937276964839618) (lf 140203907735759) (lf 131955623329876)) (node (lf 3020251173) (lf 6107586579) (lf 3195139) (lf 3020251173)) (node (lf 104465886920854) (lf 16980353243) (lf 3473749) (lf 104465886920854))) (node (node (lf 3556941843) (lf 9371810785588751548590) (lf 132506789159081) (lf 116560447045686)) (node (lf 11208532131) (lf 119311039013061) (lf 132507057660081) (lf 136354072559706)) (node (lf 12819243183) (lf 12617996333166656897046) (lf 3211535) (lf 12819243183)) (node (lf 8120705081) (lf 14967070935) (lf 3506533) (lf 8120705081))) (node (node (lf 5838725143) (lf 869299194305118368) (lf 62129722712109) (lf 1523770)) (node (lf 125906229502117) (lf 15906513101) (lf 16711876792) (lf 139653681234026)) (node (lf 1080961229026328744) (lf 8120901717) (lf 3457325) (lf 1080961229026328744)) (node (lf 34638576115755) (lf 14832836817) (lf 3408249) (lf 34638576115755))) (node (node (lf 1286173) (lf 46734412161093) (lf 132507057823917) (lf 139650862661696)) (node (lf 89464347826474012186542088) (lf 16040845519) (lf 139104060407996) (lf 89464347826474012186542088)) (node (lf 103916265447589) (lf 12765570287955625001034) (lf 3359035) (lf 103916265447589)) (node (lf 106115557187741) (lf 1876069) (lf 98967321215016) (lf 106115557187741)))) (node (node (node (lf 13691617436) (lf 69823216705567) (lf 66527500738633) (lf 117659824472116)) (node (lf 12819095707) (lf 47834058006599) (lf 1144046262788374702) (lf 119861129461846)) (node (lf 11879686309) (lf 12544200349672429731860) (lf 3416479) (lf 11879686309)) (node (lf 66524279136309) (lf 14832803997) (lf 3424599) (lf 66524279136309))) (node (node (lf 5704491029) (lf 1581121) (lf 1117020815994978472) (lf 1490998)) (node (lf 29139809902627) (lf 8560262142083443769480) (lf 1085498367919390896) (lf 131956697071716)) (node (lf 12819226791) (lf 122060287959190) (lf 3490067) (lf 12819226791)) (node (lf 136901614297269) (lf 14967038159) (lf 3441003) (lf 136901614297269))) (node (node (lf 118209782210711) (lf 1597507) (lf 68726792478797) (lf 138550948364346)) (node (lf 1026919682631073957) (lf 8707854109071898132676) (lf 2072795) (lf 138555109113976)) (node (lf 3557187603) (lf 136903762043093) (lf 3375413) (lf 3557187603)) (node (lf 11584834533905444192282) (lf 122060556402896) (lf 3187075) (lf 11584834533905444192282))) (node (node (lf 4093878293) (lf 11953868503918762827842) (lf 139104127590573) (lf 125357748158536)) (node (lf 128104984289445) (lf 1513271052884099148) (lf 140203706269886) (lf 128104984289445)) (node (lf 103366442524820) (lf 14967070875) (lf 3547567) (lf 103366442524820)) (node (lf 139101174472885) (lf 13134568226422340206660) (lf 109962437656616) (lf 139101174472885))))) (node (node (node (node (lf 1335443) (lf 9298023808194401697948) (lf 130307766132901) (lf 1376296)) (node (lf 10805813397) (lf 117111747322053) (lf 69826572574827) (lf 138551887888456)) (node (lf 58827831877675) (lf 5839167571) (lf 8523817025) (lf 58827831877675)) (node (lf 11437260579666835947542) (lf 51133398294557) (lf 3408201) (lf 11437260579666835947542))) (node (node (lf 13825851550) (lf 106115691372703) (lf 136905372803301) (lf 131953475846196)) (node (lf 1297071879269629980) (lf 1646665) (lf 132507192107217) (lf 136353804124246)) (node (lf 8707709976289488486564) (lf 121510330671253) (lf 3178765) (lf 8707709976289488486564)) (node (lf 35737953542185) (lf 9298154428528259072156) (lf 3318163) (lf 35737953542185))) (node (node (lf 98966516703378) (lf 106115691389089) (lf 13355938164705535279146) (lf 139650191573046)) (node (lf 55528894308389) (lf 129207314784459) (lf 679987) (lf 1966192)) (node (lf 11216124835161333678124) (lf 66526426882133) (lf 3178785) (lf 11216124835161333678124)) (node (lf 136902151184565) (lf 140202699579599) (lf 3391859) (lf 136902151184565))) (node (node (lf 10330573028833030750216) (lf 97322144410151951708749891) (lf 110016824881924623630434348) (lf 119859653066816)) (node (lf 100617059360931) (lf 100949364644900102929465414) (lf 1925339) (lf 100617059360931)) (node (lf 3959840787) (lf 16711885013) (lf 3522869) (lf 3959840787)) (node (lf 33539064504365) (lf 120960776274080) (lf 3441021) (lf 33539064504365)))) (node (node (node (lf 4899282953) (lf 35738356244535) (lf 129757943210148) (lf 138549740404776)) (node (lf 14832345237) (lf 954875284611965122) (lf 69826438324271) (lf 125358553464916)) (node (lf 96218878664867) (lf 5839151171) (lf 8389533761) (lf 96218878664867)) (node (lf 104465954168998) (lf 12839492372788972978204) (lf 3375445) (lf 104465954168998))) (node (node (lf 10134659219) (lf 140200551833775) (lf 136904835899561) (lf 102266795671606)) (node (lf 105563922088092) (lf 99135754527527676485861384) (lf 132507191877809) (lf 1785946)) (node (lf 7449468971) (lf 120960574849172) (lf 3293453) (lf 7449468971)) (node (lf 66524279119913) (lf 52232909938719) (lf 3391845) (lf 66524279119913))) (node (node (lf 3691175955) (lf 106115557105825) (lf 62129722712165) (lf 117660227125306)) (node (lf 99517413531813) (lf 13758980293) (lf 136904835801273) (lf 131957099724906)) (node (lf 132504104607917) (lf 8120901719) (lf 3457321) (lf 132504104607917)) (node (lf 1531963) (lf 14967054545) (lf 3539315) (lf 1531963))) (node (node (lf 50031738740763) (lf 46734143692867) (lf 132507057873069) (lf 131954281152576)) (node (lf 57727112241189) (lf 16040730831) (lf 1711436585126035516) (lf 57727112241189)) (node (lf 11363446580124630417428) (lf 1794139) (lf 3473719) (lf 11363446580124630417428)) (node (lf 68723839311925) (lf 7181459523) (lf 3408255) (lf 68723839311925)))) (node (node (node (lf 1417373) (lf 34638576148511) (lf 1908841) (lf 105565196386356)) (node (lf 10805829783) (lf 1026937276964864197) (lf 140203907735727) (lf 136353669906516)) (node (lf 7315234853) (lf 1744981) (lf 3219847) (lf 7315234853)) (node (lf 1515577) (lf 14832853149) (lf 3490133) (lf 1515577))) (node (node (lf 5704425491) (lf 9371810785588751548574) (lf 136904835670185) (lf 117659958689846)) (node (lf 11476983971) (lf 128107132035269) (lf 132506789224625) (lf 138553095848026)) (node (lf 16040468655) (lf 12617969311018801217558) (lf 3244303) (lf 16040468655)) (node (lf 8120639529) (lf 14967070927) (lf 3539301) (lf 8120639529))) (node (node (lf 5838921751) (lf 869299194305052832) (lf 68726792478821) (lf 128655343566906)) (node (lf 810742502202319010) (lf 14832738501) (lf 136904768684216) (lf 136355548954736)) (node (lf 3691421747) (lf 8120901705) (lf 3178801) (lf 3691421747)) (node (lf 11584834534455804051498) (lf 14832836769) (lf 3449251) (lf 11584834534455804051498))) (node (node (lf 1946378261) (lf 55530505183301) (lf 139104396091597) (lf 116561655005256)) (node (lf 89464347826477860678565896) (lf 8781650092566125297862) (lf 2089087) (lf 89464347826477860678565896)) (node (lf 103916265447573) (lf 12765570287955625000986) (lf 3391803) (lf 103916265447573)) (node (lf 139101174472891) (lf 59930162520101) (lf 100066832859176) (lf 139101174472891)))) (node (node (node (lf 148439304618014) (lf 69823216672799) (lf 66527500738601) (lf 119858847760436)) (node (lf 12819095703) (lf 1468216364308684866) (lf 1080995317913600174) (lf 125358687682646)) (node (lf 15906250925) (lf 12544182333624451366932) (lf 3482023) (lf 15906250925)) (node (lf 4362543159) (lf 16980353229) (lf 3490135) (lf 4362543159))) (node (node (lf 5704687637) (lf 106115691421881) (lf 1925227) (lf 128655075131446)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 1085498367650955440) (lf 136354743648356)) (node (lf 16040452263) (lf 118761685827734) (lf 3375385) (lf 16040452263)) (node (lf 106115288719529) (lf 17114587351) (lf 3342701) (lf 106115288719529))) (node (node (lf 100066162565266) (lf 4765294659) (lf 68726792478765) (lf 139650460008506)) (node (lf 30239321546787) (lf 1695823) (lf 2072763) (lf 139654620758136)) (node (lf 3959873587) (lf 14564384969) (lf 3391797) (lf 3959873587)) (node (lf 1548349) (lf 999920078052524192) (lf 3219847) (lf 1548349))) (node (node (lf 6241361941) (lf 11953940561512800755778) (lf 9298240007368016167116) (lf 1638472)) (node (lf 6789194545579406164104) (lf 16174948559) (lf 8523849849) (lf 6789194545579406164104)) (node (lf 101167217803412) (lf 999920078253801626) (lf 3391811) (lf 101167217803412)) (node (lf 139101174472877) (lf 13134568226422340206628) (lf 116559507521576) (lf 139101174472877))))) (node (node (node (node (lf 1597587) (lf 9298023808194401632412) (lf 128108474179749) (lf 128654135607336)) (node (lf 12684894365) (lf 125907840344261) (lf 62129856929871) (lf 139651399532616)) (node (lf 58827831894059) (lf 6107603027) (lf 8523751489) (lf 58827831894059)) (node (lf 11437233557518980268054) (lf 68725718605901) (lf 3457353) (lf 11437233557518980268054))) (node (node (lf 1543675923) (lf 140200686117047) (lf 132506789388489) (lf 136351522422836)) (node (lf 10805829789) (lf 40136939708425) (lf 132507192107185) (lf 138552827412566)) (node (lf 3288719399) (lf 120960776315076) (lf 3195149) (lf 3288719399)) (node (lf 4362543157) (lf 1826911) (lf 3514795) (lf 4362543157))) (node (node (lf 116558702747794) (lf 106115691323553) (lf 13355929156955920744490) (lf 105565599039546)) (node (lf 55528894341157) (lf 1053955576194228418) (lf 203416228479026) (lf 2031736)) (node (lf 132503030849705) (lf 5973401685) (lf 3211553) (lf 132503030849705)) (node (lf 136901614280873) (lf 9371950412022486253726) (lf 3424627) (lf 136901614280873))) (node (node (lf 10330573028833030733832) (lf 13356277955) (lf 132507057873125) (lf 125357211287616)) (node (lf 95668787273890) (lf 14027448523) (lf 1925307) (lf 95668787273890)) (node (lf 1482805) (lf 136903762026697) (lf 3359031) (lf 1482805)) (node (lf 33539064504349) (lf 7181475939) (lf 3506557) (lf 33539064504349)))) (node (node (node (lf 1376393) (lf 69823350956091) (lf 127558718357668) (lf 139649252048936)) (node (lf 14832607389) (lf 1026932878649893058) (lf 140203907735787) (lf 1736788)) (node (lf 1053944579064422562) (lf 5839151123) (lf 3162371) (lf 1053944579064422562)) (node (lf 104465954168982) (lf 14832853205) (lf 3391829) (lf 104465954168982))) (node (node (lf 10403094675) (lf 140200551833759) (lf 136905372803273) (lf 105565330604086)) (node (lf 2885984291) (lf 128106595147973) (lf 132507057856721) (lf 128657491050586)) (node (lf 4228243495) (lf 1761367) (lf 3326221) (lf 4228243495)) (node (lf 8120639541) (lf 69825364451407) (lf 3424613) (lf 8120639541))) (node (node (lf 5838659603) (lf 106115288670369) (lf 68727060930667) (lf 119859250413626)) (node (lf 125905692598437) (lf 14027432133) (lf 16712007896) (lf 136355146301546)) (node (lf 132504104607913) (lf 66526426865737) (lf 3162411) (lf 132504104607913)) (node (lf 34638710399019) (lf 14967054497) (lf 3252619) (lf 34638710399019))) (node (node (lf 50031738707987) (lf 55530236715075) (lf 139104396091621) (lf 136352327729216)) (node (lf 57727112241161) (lf 14966972615) (lf 16980484285) (lf 57727112241161)) (node (lf 11363464594523139899412) (lf 51133398278219) (lf 3506487) (lf 11363464594523139899412)) (node (lf 95509714830349899919622172) (lf 7181459491) (lf 3441023) (lf 95509714830349899919622172)))) (node (node (node (lf 1679517) (lf 69823216705591) (lf 62129454227529) (lf 109963242962996)) (node (lf 12819112095) (lf 1630279) (lf 140203773485231) (lf 138552693194836)) (node (lf 7315365933) (lf 48933972254741) (lf 3227907) (lf 7315365933)) (node (lf 31339772813353) (lf 14832804045) (lf 3359063) (lf 31339772813353))) (node (node (lf 46732801122323) (lf 9371810785588751483038) (lf 1117024664621449416) (lf 119858981978166)) (node (lf 93469629776035) (lf 128107668906181) (lf 1085498367919587536) (lf 1867876)) (node (lf 11745452199) (lf 122610110881943) (lf 3260687) (lf 11745452199)) (node (lf 106115288719541) (lf 17114587355) (lf 3359083) (lf 106115288719541))) (node (node (lf 47832447049751) (lf 869299194036617376) (lf 59930565189709) (lf 131953878499386)) (node (lf 1026915284316102818) (lf 15906480325) (lf 2089213) (lf 138554572243056)) (node (lf 3959857203) (lf 14564384981) (lf 3244337) (lf 3959857203)) (node (lf 11584834534455804051482) (lf 14832771233) (lf 3473785) (lf 11584834534455804051482))) (node (node (lf 6241361947) (lf 55531042054213) (lf 139104396091565) (lf 117661166649416)) (node (lf 128104447402149) (lf 1712209) (lf 1720444884026638398) (lf 128104447402149)) (node (lf 103915996881045) (lf 12765570287405265141786) (lf 3277117) (lf 103915996881045)) (node (lf 106115557138605) (lf 57731139018789) (lf 102265856147496) (lf 106115557138605)))) (node (node (node (lf 1433759) (lf 106115691405495) (lf 57731139051561) (lf 125356405981236)) (node (lf 14966579351) (lf 118211393167559) (lf 1144045712696787118) (lf 1753174)) (node (lf 12684992677) (lf 12544200349672429617172) (lf 3514795) (lf 12684992677)) (node (lf 3825655849) (lf 16980353181) (lf 3539287) (lf 3825655849))) (node (node (lf 46732801187861) (lf 106115691421873) (lf 59930565173291) (lf 131953610063926)) (node (lf 55528894275619) (lf 58829979623499) (lf 1085497268139327664) (lf 138553766936676)) (node (lf 16040583343) (lf 122060220711062) (lf 3408153) (lf 16040583343)) (node (lf 136902151184567) (lf 14967038111) (lf 3285391) (lf 136902151184567))) (node (node (lf 117658348609682) (lf 5570601027) (lf 68727060930661) (lf 109964048269376)) (node (lf 30239724216359) (lf 5436465223) (lf 2089195) (lf 139654889193596)) (node (lf 3691405347) (lf 16711885015) (lf 3424565) (lf 3691405347)) (node (lf 35738222026805) (lf 122060556402848) (lf 3375485) (lf 35738222026805))) (node (node (lf 10805813403) (lf 125907571876035) (lf 9298240007368016167084) (lf 128656283091016)) (node (lf 8560118009301034123428) (lf 16174948557) (lf 8523849841) (lf 8560118009301034123428)) (node (lf 103366241058964) (lf 1810525) (lf 3227973) (lf 103366241058964)) (node (lf 139101174472861) (lf 13134550210374361710628) (lf 117659019165736) (lf 139101174472861))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5b22dec3130a2d119623280130b791fbe1ad84ce8fdb108c33d47eb87da0c442be47e983ca03040b447e78cbe06fc31847e5884a10320f0c42b0cf9050e10b81848233030c0f08143020a04623f1c06f0dd117ae26c86d28b07156c2bc42e182ae15f208cc45902310a76170829d0006160a2f1c5e3034206b430845e38be6066c2fa457983be15e22edc15d0305175617582ef0575173e0d181b50be9173631e84550c71172e0da800d01e904e609c813d016d172610782170c5d17162e285c78da6115436045c58da6170436045c38f3a11541fd45c187ce0fea2dfc5bf0d9a115435d45bf889e117c35c45a98c72167430845a78656023419345a1802e01c22cec0c50e0d16260be817b023e035a2bcc157034a03140b440138af2004a001c579000500762df801c8a3316fc28c45178b9e145a2a7c5db0a9d14e62ea85388afb178c2e242658bc60992015c5e3005515ee2f185a08aeb178c2ba45378bd614da2a1c57b0a8514ae2d3852a8aa7169c2ce41198b820462263c5cd098d14ee2e584c68a73171c26345378b86131a297c5c9098d0fc62d483f085cb162417242658afa099208cc553023100ae29c802a8a5714ec015401d8a6e0072009c52f002514a629480128a3314ac00940038a32000a28bc51700051f861f386fe8a47107c291477b835e1dea163c2cd058d1f7e1b583da8fbb12e417684be8fb7066437547d983921f222afc5d50abd16e62f185b88f9701fc12947c58f961a543e284fd09ba1a5a3ebc30b0d111f5617f83e08b4b11ac236801a8a6314c400e407d80fa05aa296c0130b4a14b23e9c30b06611f461ec84be8f9f12e416984bc8f9707243e584dd0d2e138c27f86988f9b02ac12a45138a26000a2bfc5cf0afd1f2e349843109a11f2621684d08f8f13fc34b47c589c61a623e1c30b0d151f0618084bc8eab0a1c205447f88e61d5223ec47d003211fa11ac15d042e075a119c235003e08ca3dfc05506960cd23dec3a30742006a2b2c39d0ac91eee0be81790116011a3dcc4e109d219723dbc4310f1517162e284c68e4b1c941554147828e125425e436186c21d1a3dac15702aa18b23d9c35b06511bfe13b86ff07f61bb42e4479d87ce1b0a2eec5dd0f3a1e52298c5db0a610b1e13482c68f63131c3ce83308f5f055c0b447278632164c1ff45918baa16422d7c5d50b5d15c62bd85708b2b1654393816a8deb135c26c849e8b1f1bd42c747ad889a1e823d5c055033a1e5410887a98f3e06123d3c427097d1e861f383fc8a6b14d400e47178f4206122b3c7170acd1e961b284d28f4700f40b647a18bde15ae2ea856a8a4703140b487210e090c5e26385c30a46156c2d5816d062e0ffa3bdc353007a1dec265479f8b3a169c2b7479d8b32178c2e2479b818a05c23ccc1b50f2f108c265479580aa0cca2cbc58d00aa148c2cb83328f1b1e340b5479383ba05a23c8c37f07c11e3e18283188f1b1d742ad478b838e13423c4c30506351b8626386e109951e1e02a820d03091e161f3845704f20fea29ec5670bd614f22eec15d098d0a9e19a82a700c5144e2ee85128a4f149c00e4783852e0cd201cc03902d51d0601e87408a4b14940094781818a1c123bfc305007a0c6a3bec27707f514462d883fa8a1f1444287477b8bb2147c18d4779844e095a3bbc03d02d51dd616182bf0dd11dce39083fc840b09a416682928407081400a8202831702cc0c5817c8e6305b40b781950e611cb60ff872c8ee30b4c167840a8edf06f40c6476d81560e7c1ef476b85b2006c1cf84808ed30b54146476785aa0a4a210c767084217ec20c867a8843108420b86028ecf1d9c35d40678356003403347678d02107c30447658cfa107c302476383f605ea37ac6f509951d861dd83da8ebf053c12845878b82161a2cdc5d50b351d762f585968e6b070c39a475b86021c32399c1c30e651d660f481d68eaf099c150475588e2006a3a9c5b10e091d2623a87488e77089c39d4751827600923a7c35f0e790ebe1d7848b09ed1d360e284d28abb178c2ae474b860210cc0a784bc8b5b178c2d6474988ee006a2a0c5a70a811d1e21784ce8e8b0a14193474389260bf425d4741860a0c722a6c1bb031d147628e854c85030a04193447b88f6006a2f0c5e30bc11cfe1ad84d28e7b06ec269473786be1cda39dc1b7031d1ce61ab8737877a0cea39ac14f04ad1c4e38980f28e67053c12c473183ba09622b2c39f0035148629085648e5f0724268472d83fa006a395c31d0a3f147c2ca45b1863a164e2d885c10b251ca62ca87278b4e158a392c5850e47178c2c747218dda158238fc35f099d17a62f585e88e3b03440bc471b86ca133a38cc1bf09a115ce29185728e2f148c2e884ca8e2b06fc26947138a9a14742eb84ca8e2313dc2cd85d50bdd1c3e0e284d08e1b0d741de83e28e171bd42ae470983760642383c15703d205a2382c27707fd1c0e02083288e0307dc00d46ff860e131a37ec35b06751bee207840d05ae11cc00d46f987ce115422045b78bd616da37bc3e708911bd62f185d28de700c418d46f181721042377c03102d91bb628e85b08dd701540c2451b8a3615740b545338ab605aa293c5330a2b004c28a85268a1f143c00146e98006004c28785db0a491b9e2f585668dcb000c00e85130bba14ca371c53300391b862e185eb0ba1) (q (ReplayFast.packedGroup 6 0xeec01248fd859e0b541f248fb8446095a445c88b0cde140436e47e38f1e0c64183869a893b007c010849c8b4f01ac3f140458656169c022486b845e21aa47cc5090db123de09984ba91eb0894111802491e712f425b811d02a122ce28586c885f7124c43642ad85560bec156470180360a2c193448d8f76011c00a80d682a7046c0a9448b891a122a0fcc1f90e011d1e1ad833881330f9404c83da86cf0d9c3a3472190621c842ce41db82ba15cc37381db030a041445941f3838a1e920f8c1f303e2006a478c2bf0a4d23be35b841d0c09228e1f388a2823f047c06c42d187be0f8c168830291db0cec475c02d00b923a6194832d06c60a3a473c3970736006a472c0050e1206ec016858891c7141c338488d911a1b6a470c43509a9103e144880d0816103c2d382d90242006a46fc1c909a521be0e4886e91bb0214056429f853e0ce246dc1a30c21153e2a7852491b310cc25f48d787ce1b8246ac14d04b1234e0ae86e091a31cb427948cf8bca16443c748cd86060f6a465c4ff0c4923261e880ab0b4a12ea3b7c0e30edd1c9600687248f830d7c19c45d58afa17b427b457786d2140427f86150c4a10bc2bb87c10392052400785d50049231e309815d0c21229e32880c50bed16a62d485f48a37146c375486d827a009224dc19d114d09e60aa8278818f116406344998932008c24d484782ae211a13cc19904f10a761a3886c84c7098c14e45cb8846172a3bec3e70ef923161ab88289187035420848c1842e176a45fc1bb09a106c600681b101e922f605988669177001402248b98f7622940028866916f109438748b5807a06640b54197832e031420087210f5d22ce292804d0a1d22c6113876e8fb705543ed48af8e9a0112456c0070089152e02f886681c3152c07048ab8166035a454c6e70dd50e2e1c582730631229e10886ea914b05f401687ba914711541fe477d882e1df215dc57d0ad21baa151c2bb05460af2450c14f09711dce20f80c50ee615e244fc43103821342433c8670321227604687691137001c0234899838e003a3bec44d0ef9225e1ad8326912b0b64047801a8b7b0c442de407f86fa13a4049807f00e1224e0b1857c881313cc196840902fd2246180836307b5223e0a784be911b222c33885050dbd222e27e850b0ce5222604e805c910f027402f488581160112441c6eb0d3d220615b8768902b09dc288425d84ba205243fc2d7051d21e60fd824510f121f6042825490f7135c26e823890f302140bd487782f605fc0e380d685c70cd4171833280c30154030487586d21c52439c42f0f19219e433818e8a3300f428c487186d215da437c43109a916c625283e08a33107c13b85b10a3121b602983ad0ff121ae02d8192826304c412b4869861621a2382c22500bd1466062851909861c12434c3ab0665219e09d80e687bb04f4073430981520f720b0c161061215f217dc2df05f515b613686e885ef00342b4856d0ade1c8c2c385410aa61e3c3fa806505ee1fe2432c3470f292026183838306350306060880887630ec414d8330854f0c141a3803d10aa05ac2ad85630eba150415348638862072a3bfc03d068e1e222cbc307068e1dfc1d585968b2b018c29e81868aef10bc26a4519818a107c2ca448b891614c210ec21d00a206121fbc53b098e15f428f85210ba60c740b683f7099507be0f785190aed218613b8854847b05f411e817e8f5301543d48794908f0c1c42347ad88321eb2423c03d108d217e1af874c905b0d7c38a459584ee1c140b684c110590c7e2ca831e90bb150c03142f785ee0e9c1bf80a307c11e361b484ce84f30c141a3803d0f1a1e52138c27904e21ba23d0c3570651031e06387a090b7005c00a84808ae315c42634859860a0d1c40f485780620ca242ac305068e00f42ca831c90a70c0415d42a384ce0a8a428c30107c920ae1a3877e8a37146c2b447ad87ce20ac3d6484f8b5e157c1fe84c302d1026604c80ac909b20ac1fd484b87d605642be484983760632423c1e9070605ac394831a81230b8c04886e2825f0614097818685330c3414c8334908b00cc0ad816a8ec30bf43b04843867a0bbc3ab484186aa0d2c352483f86ca1c52257c4af07c920f61d5869c90770bfc1f24113829a12ea057c0af0226042a2cfc0650a87150c2cf48398a3e14ea3bbc1a70eed20de3d9832b072e20d61578267051d20ce1c78328906310643d6482f87be0f9417583028f5b03143d6482d8e520c72415c6ed0a5d11ee23c847a90530e64194482787ce14da412c30702ae00dc037852a904703d40798127028905be0ab81e702dd20861cc880c903f00f418e481d84d20b34147457f87da145a224c359064d09ee2bf827a86ef16e42bd83770982112240dc5e10ad12066206841108560a3240bc1ab0eed205618683308a2b06ac01c87e90a29204e36783e70d790396072818c8b870204017804480fb055c0f3807c8073055c0f38038828705740a1430f887a170a013c027061e0cca408c4250e31203e1448412901b0a24193480b8f5e1fa4404c0bb0dd105be01f816e900f0f9c311480587d60fa42894803860a1aa2400c673041a19123c4c5950f111ffe29b85ab07f91ff613b831c84c309842be47fb87ce1a823fcc30506651fde04c82548feb00341564401818a10023f9c1ad0fd3055c3f447f18e42) (ReplayFast.packedGroup 6 0x20444084e104d6105421a8291124e20fc2e283098d82197436f86d90c1e18ac43e86448523020417383650e9a249a040c88905ce22041488435085e0adc490876709c209ac20a888b0612241438a86cb09ca126404086c891170b9c4408291085e249a444c2e711020a4421784e10dae0adc3a6488189b62202034c06906f9220617384e10db921f622f81968af31adc30286690af21882106c669041a18ea401c0550285200617782a08ff7200432e47cb90061a62049c3b901260df23b4c3d104a9024e04983e086130ee418441d98f2a1a7a095c12b0d4a0d1c34a412b86a60d34344410b83b2075c095810a8107020c3e5408b811621f23a0c6a70d2e1d0431446db860a2132108c647042218b232cc33d0b9b00b400545678f6a231a173c4db05cd0c7e32d82170c850b1e1638217063d101e20384fd1212196430586a50c8216ac0ae8217033e22a2203c65b0db6190c353815d042e173c2b386ea863f0c7c32842c7858e18e218fc30f0ca90b1e31e85cd0b81083e328820f0ccd09fe24a823d829212ea017c4e9005d08ce36284850d85089616a838f05250816212842f051d06263fd869c805f1394017410f86422202017c205005e06240878425072624aa087c189021e00bc1c988f901420ed41e48731004906261db810f89c2136c4958769005e001c26d84e1040a0a0c13f8267080e0b541bf826b082a10a42128395021e08cc0c4822511120cfa112c6c70bc6089434b86850d4e0d0c2c74225846e13f41634189808e08f2087c39500360dfc453810f06820f541e981890d8e08dc34b86a70c1a0894314423789fa1aa4315860f0d3208960d6858e83131cc419f809d031208dc0a6825903ba089421b865b0d2e183431481ad02ae132c3858816844b1a5432c860b0c4e00f40d58157063d043e004888b029a088c112810f004a049417e88f784820f8a453c91511152066046808f02fd1da6017838f040a101c01782d50ed2206421384e1072623e2420c24507c5163e2c7878e840b1394017838f04091cc609f88f68e4f070421c454b923e10e2157c1c7087108160178393040908e61828726840b00bc16a8295124209ac2708205014224bc20a8731085e1b2c364879d11c619b427f82230766195c35d89170c7e05744264205805e0b5410282af12421d9c14a82b709c2210411c842f0932229a11cc33909c223e400480070866229c24f8021046e08e41f182450a95229e17a8025012e0f8a420c02f05aa0a5415b892109c2241c21786c90cda1d661f1824509a500be272802e8e6304cc09f84bb11f100be26d84e1005e0b9c36ec4251255171e27f86c48b8b1b1427f86c885cf1384173443789fa1b2a173c5c50d950b361a483450ce90b1e05f8698851b0b34134828c83b707e40bf40bf8d0e0d0c354409b804608c2017c4e909b6026c27085c7005e23e41b284d3039224b415a843880d30b1c17383da805f171c270809b03b609ac20a802f047204fc09980bf097610dc1e8806908620ca4018874d09a6065436486b7121a16d429086210f6a1cc40b581e9114d01a60ed84e1005e08e409f80bf02660ecc2e384bb056a0f4413584150eb2096448e80690b8b1b1c27e86c880d31b742e280688eb3065403486c909fa2424341884112611716322819b0c5501a635486870dba17141a48930805f171c0ed8223125e026c2e3883f044613840ed820b04d61054448881d06fa01a4017843b037a24cc1f0824102f61b2c36484fd1212196431385ab02ae15cc3ac493385fa0092491c1b70b11171e27085c70dad247e0e084d28b8f076c2708237017e04cc09f8233086e249421784310e7a1b242e386670a021b022e3c79d0b8e1ee628086688b8f1ee4339862b0d0e171c3b9860e886f0f3425d41db8042247a05fc09b0046007c163837d005e0ca415b80bf06ca10da05fc09b003e00bc19482b7068201a4099813f09c2082c13584151246088c1b284bb059e0f64147800704b601c403980830f3a10ec12c8733032a24c42e289090cb61afc36886430c521b6c1fd83ff017e132c22b81db0ba1242627e890892631bb42eb84cb0d8d248e04d801f005e0ca4270836511150dee312850d0c29026e27489211246026c2d082b706f60f6a491c923040a0df4050892f876a00922bbc3050f59020627f89190aed00be01780809247138426d8923125524b612283e492571b24494c6c509fe1b2a493c4e10dad241e270892311f3241c47c86dd09fe1b52492c4e11115248e09f8133124212ea2e2c5c50dbd16861488295000e1682490c2b5059e0a5248ec133027e07e416784ba840f005c00c8206855f0abc13382908daf19b436b86de8cdb19b448e48f989fa23e248fc0a10136247c1be48e38b7e248435f46d791c61b5a336c4ff0cd92486368844d0dad247e27282c6923b19cc28686d881030204038491b82ae1d6248cc6cd0cae1aec36b86090c7e11540cbc1e9032d245e34983050d4524560fc8913836e05e2488c64d060a192a487c2b7055e0ce22d7c5af0d6e24363ce890b87fe0c3c31180c50c0d223612184ba9117222c44649098d9e0c3c35e479d8f3a1ada336c6d90a0219b2483c6d70dbe140c36d4905856a0adc1ed42b385660b3c14649038d920e0c3564901802e006410440f3818a069407946e38426085437148ff877e))) (q (ReplayFast.packedGroup 6 0x13a403440e989921b4427482790ec6188445b80e90ca51bee3b286b6896b12d435c40d98862004406c46d189b624aa042c08504b1168634085070cbd12460aa88b4877318ac465862882a306643d14135897e12dc09a8150876f07043e443b58da218921cac6390c7a113431f42a388e21d52098c01501a61bea074c06909b60edc074892a81eb0e5434c40e989b601a41dc83b502620edc0e282a3004a03d42d0841501d104c60e2871511ea06341e78131004903d60a4849106fa09640fc80f50f9d0a8e21783690602135444c82a28ec719a43b187768edf141c362476380d20edc379465b8f2a1e7c09d42798cb61d8c32983b7076a0ee43b784db0d9207a449480250d3e1a3c1d3814904f218ec0df881104461e741be82568f1f0724470476f89b61dba3c3c5070cd11dbe1db887c8ec7196c1db83b50d1e1a7c329830502ae14dc2ad876f0ec61dde26d86c88ec71a3c34f83050ca6055c29b855b0a76147c0f489290ec619f401e8859102e05ac13b8605032a1f2435b476f82ae1a3c33481df0eed1d8e21787628ecf1aa427f86a28ec70da4180886f001e0a8a06cc1c901b221ba3a9c7770ccd1d060ef81570eed196e03486c68b1f00fc18d419d82aa06721a2c3450b1d04061a8810086130d3c3cb414b82960c2228dc47702250c0e0e68302871b06dc3b1431f864a227217bc123112907660ec863a80d3136c03441978722156a034c0690e3e01a40cb870f032e01a438c836d0ace0bdc32d86970d4e18a432183470332015427086df063e050c0ce856903ca079c391882b0e820b2c1c643d989fe1a4a17bc69f0ca6138436585670d1e188431d81e9042e067601e81990a3504ee0ae819d0f0d047e34f83470d3e1884302867d060a04060d5851881d313541af8369002203a409d40d9829e040408180b3023e036412c81210fa104ee302868f0d6e18ec33e86cb083e085c13b82f681d3053c0808103016603a409e813b097a0f6412b46f98cd21bce28086ca8de31a3437c8690893705742be856909351b6e26286f302f51b4630f844d0c4501a626d80688b9b20e418c4237846e1722034c4e10d9201a449445c9871e0d9419345c58b9a16221a1c2770d0d01a6272806885ef194c0ae869f0686067c02a82f71105170e2a9853a8a4709dc0bd8179006202e43a9406980d2065e270887c80e3055c0ef852280d30b9c2188425085e105403480710ca6181435b86c30d1e1a7c33e86c908aa0d7c42f82770e2a18840cb863a861f0a8404e818b800e0172038c2e7084a01a43ce8431085e105419780710b8a194c35b86c30d1e19f436485a105fa09dc22a8305068606fc187884d0a2216cc0ab80310a3e18840bd878f04821e42034c38f06ca0ca43a683270b8601a2038c79d0ca61adc361868f0cfa1b242d0827708aa0c141a181bf109a14440ab8031031e0634310818b00e1171647a85a08b4722f438445a18f3a194c36186c90d6e1a3c34f867d0c76115413b815d0db515fe36285090d9115de06984108137008404d4555892a08a427d4499835a1672011c0210046124c11884fa88d702ac1f04137826e02d4074438d8026168c1c64407810a021c0bd43958f8e1a4a1c9c2230edd028605087f68723055c29b437d82921244464437988ee07f42794047800a011a184c1c3019a03f2162c14f038607e412840f585fe0b1205ec0bd01e90b16235802f05890b6e22583fc858b11ac162839105b50ade180835d07b50a5606288a285270d4c1aa867484d31bc4383423983d2055c0ea4237880600ba04cc3550995020e24984ba810314c42aa814480ff13f43144071838a1622017c07107261384041807f00e20b544408295005e243c21a8081056e09ac20a84e909ca1b5c38a874d013100be27088f909c201c416a807f11020a4c0418295121e13a42728009000e0adc490837f005e09ac20a8433124a0f8c1ca80a90256011c02f82371246101c3654237846e1b1c0ca818f0bc508de3ce82370d2a182c35e86a50c4e031411c4237846e09a2181c5c90ff50ad61eb825484d31a5c2c786a68127124c27d408386f201c2040c425085e0a5203fc38f00e300bc040800704d20b9c26d830901261384274837d00fe0f8415a82cf0606008403886d7010613341ef409384d213a41be8425085e12642d0892101251266134800700fe0d941ef430989c212644954099861202642b384ff0da21a5c30686a70d7e15dc31444b58cfe181c35086230d220c141a385188933136c04083b909ca00bc17384e1076610c421784250012001c20a84e9096a0a5400c80d70afe13341e787bb12021b2c24c85c48aff0a5400b826b11fa02b43a687150ace15fc36444b589c2001c1b283290f720f9425a876710fb171436547b9800e0ca404288af01591d9e04588ae8b8b1ee436445af8cf60d44346457f8f3a1adc48585ab0a6e1a3c182869e837306e40bd4499876a09540a4802485d7186406285fc810313a404042c78c7a09e4350429185d60bcc25d424f8afe14d2112c67d06921a7a040c4db0101026648c862481030b9c040836511020894270826b082a0a442188205002e0b3c1ed83e5074e139426981950132071441f824f0d9612ec24186c90b5e17bc27b82c70b6a148432982170b510a46173808106ca220427082910872237c36b429185ce) (q (ReplayFast.packedGroup 6 0x1a641a1827910aa1cbc0f686728007168426d8303099e0d04268819509b2137426b800700061cbc44f856704221a1c091811f0d1219340c4803d03be14dc299411f8606047c1d587ab058d047e3578637032e193a001c00710e6136c18185a1056613440ca84d9096a133c1a084dd0a32000c11d81bf0ace047c0cb820f0c71065e0cb80550ad215bc2be855307ce21a435542b390ee186a107c6110bea04043194197842e1baa08fc67b0cee19e43f383e707561772001c00709ba13440ca84cf068221cc26d83030b42146426c84b5000619ec30b86750cbe0f9c0cb4003800e13742688195099e0d0443984db0606168428c811f0c3e1a3434e820f0cce1aac0ab803d03be0bac3c488550066156c1368573000614da08fc00709ba13440ca84cf068221cc26d83030b42146408f85f90be612b40ef83d2823f13440ca85a1000e136443984b507ce1374267834109b60c0c28c82b3023e18641c88582823f21cc2d0811e8a33184c32586510bee146432445a189b60c0c268819509b2137426b8007037618ec0e282110f3a1b2c091849b8ca6126c34f4197832e1d02256c5f702ae17ca1e9c5fd0bfe21842f942b38c2a0404330417380d20c0a091c1230c8d04d6403861e823708ac12a40f98cba055c31540d58b421a7a00fc83d0d55001e21284cf000e1094237840d0236102c1b2856509e605cc26880f90492035409a80090565001e2378425097e12e4256801f092a04fc09e84db081610343b8826b017213740b984d1099e06541a0871f06ca0f4c18182b309e6001c0ee872d00be064c2b3868702d2158c28f881f0d1d1a1e31586150c3a184c30d86110756196a256c46f084a1f7437a84b8879f185c3be861881130b4400b808911990a8e21382a281cb0b6409085a508fe1202043c227031a021c0e384fb092621b407380a90166095c48a88b9095a0e5c1f04087844e1cec0a485550d0e039412883bd07a20f3c04383cb04fe1c0c23f82cb114907f60fe85648db306bc2f941fd83fa2352343c14911f5190e42488870e1118be1cc84f28bb707ec2794571805a10e2258c0dd0a25119e216878a810b07ec3a484b1010a05ea0e3c3c1038d0f0e23387e4838f0f0c012417d86c60d743dd4095812e02540c940fb82ba15c42ed40bf886a1e32016c42d038e00b426c86b70f3a0d94034841509ba0d0405f84d70d1e18ec3ce832f0606148c0fd879d065e0c0c36586690936194a05fc32f060619e43178630805b0d940e3834109ae00b445280f701f500b6197842d06ca135c0c08069060610c420a81c7068215340c8820b01ee05f401884d90f3a02fc11985a109ee17bc2c886b70d1e1ff401640bf8db21b04369844d017d03ee1978069060610c442487090416012426c80fb0d9616861d586ac81f71b2c19982330e2100b6218832f0c621a1c2d081c703f60e340bc80fb01ee094401687088c5f137432485dd0756135c343415182aa05422b6c34710ba1fe21c5c30706a2202418c838b007600d42b64545844a1a941a58682890b239c38043f180860e6c19442cb8242035a149c2930d2a0d44341402d805a1c120ebc4850da907562a280a481631a541c186b280ef1ddc1f040038596075c0ea80770162000c28b8529020a0fc2163c3030f6a18e4319862f0c5a14040d3803d03be190c0b584d90ab6209c163487d8ca619a409d863a90ef17fc33b868902021a7231ac64d02ba18d2432c0430035214e1de84fa909f0ce4022c2a10eae001c022479f8f3e21a2203c40701591f463e883da8ea70cec1f18095004905d60ba87c682e710942378131081a13442b2817309e50bae0b381df02d21d4c3a082ea8ea71d4c346429585ae0c9a0f7c67b089a19fa08bc41d052901ee0b6816900f6045c0f7452b86c6214a019c157061601bc0278033108a14ac2b148438a82154c032833301460e9c1684839884a1c6a410c36310410c3618683ed0af91c0e04f870300bd023e04783a490030b3c16a83e08ff713140d7816a8fef0f6c1f187d1811202b23e7c399118a221427947cb820e0752246c0b30b1200b424647c789e611dc3a4847500860cb443b8009051d1eee3e584e106071eec182868884231fec18182108f87202418e868504ee1afa3ddc3050f8519c633883830cc11ee61de83da8f631bf43ab802111d5038e07188b08dbf0cf419c809f0dbd1e5e04f88ea8e8f0d6c3a346fd86b61bf23a3c69b0e8e1bf642186fc8e8f0d6c36f8021013e1d5c3a346df91d60174194800707420a3a34dc32b008a00b400386fd10020cf20f6c1ed03be1b7c26e865c88bf034c00d4419818a106422f884e8b7b0fbc2be45118b7a14d20a5c14b00350c1618383050d3502fe36087cb0d320d0c05f85108f230bb417983e28eff0c540344765834e07b41c1877e86871a641a186c0824718bc333815d0ec9047608e812304a919ae285866a8eef0f7c180836a887f10fc0ea47658cc619ac37583e70ae108261f387b083e3094412b81f103f2048c0438208883719f420d86b68ec706bc46d46d18da2194a15cc00f05711d5645986688da318840f486c88d77106c20e85fa891b12342c444c98c9a192c48888650c590ece3128693122e1aec30481010d010ba630f81550c7109e634c86870c56183c08086c080d3138403440e985d20f8a034c0e90766) (ReplayFast.packedGroup 6 0x13d43dd84e10cfa1a3c31d825904ee05742e684df0f3900b61af84e30ca6024410584f506ca1eec1b4834109c21b1433e868f0c76105c13b805502ba02b42b4887d0fb60614310819f0e1e181426f802d0f3a238c42640ad8d1e1c8c0f687e309b20962048c4e3015a137c1af836506d20d042708653041a1234275809103d60f74310867d0d1e096436881ab0b060edc30241eb8ca613840f583dc89630a6435643dd8d5a188414cc8470d1d07ae2b384eb0942194c27a87bb09c2065407b86050f921e742df85370bbe18840f4825909d903de0d5819f0c210246246820d0ca6137c27a835f06ca1eec1b484e10122166439185e10d86113c33e81eb07de224a048c4df0d860d041b284f506be1eec05680f70c760834246844f0122178439184f506be0d943dd865306d213840ae857d07de19f40f5c4eb0d5a1a3c12c838b03d613b2048c4df0d8615a42ad853f06820d9427a835f0f7602b407b848d09c213ac329868f04b218ec02e887d02ba01543df870f0532105422e86b708ce1814006819f00c61bac0c3812f006a12c404840f7909222fc0dd854d0092229419980f701660e9c1ee84fa8ab70da433e438b87060e2a246c4d70d91083610686c488bb09dc22a87e30b26170221fc1eb08ba13b2106c4df0d86194c056836906ca0d0427086ad0ab618843db820d02ba18ec45f81bb091908361a0835f06ca0da4056865309c21ab42ad862100060964347867d0d92137c27a87bb0af219a40f18583084a22fc43e820d0ad217842ba857d087e13b22c1c6b7091209dc46784ec8af30d9434784e10d5a0da433e80030d921c3c45b84150f3a1adc24486fe8ab71a3c00186c902ce055c423855b035619a430287d901b1156e36487650d1d14ee01e868a891b22e4424854d084a1232056c35f0d3d022626984cf0872022416881c9015914be18583ad00a60cca293c7b3112e1ec437e87970f8114661ad874c898f053c18088d886930c2c1a486e089730d5c42742fb8386053c11383930ef211f40c680a905f5021e0db808680af0a6c02b82b2893712e43ee849e89131adc22a86c2890f0e5c3d9415f82be16f2129c1f904a60944055814d003511f60e384fa88d305740d0825c823702a408d405f813a017a223c425099d11160e487a4881f0bf43ab4359848205ea179c14f060210cc3a584bf08d211bc23b87490ed6028623580ab05e6028412a813f00490cbe1ac840e849f11142238489090e093a173c06f0567057428b85130a6a1b8c3e5405d865e0762020c2b305cd002e020800a80b301640054005800a017202fc00500bd0f4e3388664840f081c04783e0879f0e0c2cb40cb815620ba05bc0cb016d0e761a5865a84b3240c347413384b204cc129425d883a235a0a9c16d063a097406041338266054a176c06d0a4d0bae18583e705bf055406287fe858f1ca441542b3887201a426d847d09c21b5c1b285c9039200bc26a42118d8a19a428686c883fb1ac434086250cae0d4442341b18f220bb43e841418282025c16841438c52183408086be82830b4404480ac80e31a3c038867c81e7133c43184d281c318941e7861e810b0b0447840038286000c38a8365010a1a3a003c4d70d31000e0a180070e9e050c0038085000610bc347835b07a5001e26e8653010a1a3c26d86ad03fa08440a181810566000c2188415000e1a7c35b86050cd215e4310800d018a06ac2b0852103be055c28e84c7006603cc0d883eb100a050407042ab82ae14ea108c343028507f6001842f0cf905d630083ab0c1d050e04282b309b6000c217814309ba19f431d868f0ca607f40ae84d70cd21b2c0ba869f01aa0d2c3d54175828602140ba868e83fb000c2178007058d050e04282b3000610bc00386210c761a3c3a3814281f7135c36540858566000c2178431000e069400180fb038a07ec04284f3032e1d320d2c6b70b0619f20cbc3d503f904661ce872c81f7135c07d40718c421adc33486050ca6069403840fb800610bc33e853305d6126c3a7849b032e137415980030862105400385f906be18ec26c84d3032a1b2c108827706a219a430286530d8600340ae80fb0afa173429780df0ad216141c28381023208743fa82ab05be149a24dc2eb032e001c36585190cd217e426e82b3093618ea28cc3150566000c2188415000e06ec39e88b9068213643ce8523040222ac472864285d70c541598003085e10c400385a10c3e180c33385af034a137428c815705d6156c29b85f989b21e722d0c2b3000610c42c1c62102021812175c157034e0baa2b9c3070a67136c35642b389b60acc25ac6ad06470c1c34742b3856620fc19144af906a0bd2159c323000610bc159835b0e7a0f4e34d86fd00b2016c1cc88c50f9e2374257434386ca1cf2191c003085e001c26d820f0d3e1d1c0bac35b09a6000c2178007073205d4462409f86720cf436f809f11d60caa163c1c50e9a07ec0bd83230f8d0ace26d82798d3e083e18586ac8287135c0aa820f09ba136400381ed0ca615a41b284d3032a1b2c0a180550d3d083e0018155032e10bc2188415000e13643ce852f0dda19f430287810d1d07b63ce857c8397135c3604197800e1ada091c1cb09a5047e30885f50c6604043184003899e0d94267835f10e613440ca84dd09b6135c00383030b42000c31586a901f2)))) (q (q (ReplayFast.packedGroup 6 0x8e448d810700d60bb2014c36500d1007e05f85c70a0219a401683650aea15740f4815702ce20fc43780b50e0e05ac05c8031106618142ce88390d5600a42d48235042e007c11c40298fd61adc1e186c2803f157441f836510de02d40b5802900ea02ec01880b90bc2030428b82c9070e1544276844b08b602bc094812d030615ac2f784f70fca0d94419883f003e1c7c1b0807d006502d60b380f7033217d2016c0690aba07a40ab810b005a1a2c35580b5102e18dc1db8600805b042c347850109ea1574391838309fe05bc01680b5105618fc416876682df07a4183838302ae05bc333855d02ce124431c81bf10e2036440b860282df17840f484ed0896157439184250816103413580b906321ebc1a0819509a9042e2f081e909d61a3c3568259096a13b422a846108c615d42ae81e902ae0b8442583e907ea169c085816f0a9d06c612f8260802b006400a83a4833f13cc204804308f5062e1f581630a6d050e34986b10c7e0f3c351414186b6146434d413b86d21d3436b413380a6013c37241238b3e21a2079c6810cf219fc2fd867b0cee07bc31882eb0c2d03a611980bf80461b2a05ac1e9092102ce0fd813302f102b60da8355001a1c4a016c4eb0059026e3de82010f7a034c04d817e81470a0c208409b8f7a034c1d1847b064a104204ac01908f2230a030c35f00c21f0419e83bf012a00cc4758486812b0d7c2a587ee811322b445d865880c30d7c26987ef00fa1c9c030407d86be20da030c7b106be1a6c1af87ef055e134a019c35f0f820cf41df88eb03160a3c195402d8dae008e0168023099e10ac223806100fa1a7c270802d0046111c26984cf085610b4044874d09ae1c5426f84e300c201f404d83a70d921b141e08653032a083c36186ad0cfa181431d86210da200341a58055012a1774421803307120e1c1f685631015026e0168023088e133c215806100fa022438a874d09c6137c26982d107be1e441bf84fb0416123436186210ca607a42b381950d8a18ec2278883103613b203ec3bd067203a4168406189c6022426f802d00461c5426b874d099e10b421584d3088e138405182450152018427d807d06720cec17881c080fb1b2434f86c50ace194c0ca86ad0cfa1b0c302863b0c421b44227800d0696015403280330a7e17842ae830d09da01f41c3880a80c300b401184d30112028c38a874d09c6194c26b8195099e10ac27083a7077a0f2c364809b065200c434f820f0cfa18ec1a580610a861e5204dc68f0d3e0d1c1ee40958d3e19f436186050c76083c227800d0696015442185e709d90226011802d0cd2111c362850d091901c600d88e707b60b3c1934023804600b439e874d0136138c09d863a804702b4011802d09c6137c26b84f9099e1e740448495092610c425184a9095600941ed83e3015203cc101809501ce02d4059812511ce01c2044c02d09a6133c01184f909be02b421c849d039206c404440ad81361adc01680ad0e9a138c26f878f0ca6134c4398715032a159c26b819f0c36077c2ff409b805a0ef40a0829f028202fc38f802d0046026c2698195077a1adc0918025092e135c27188e30f82194c15883db06fe1fdc42f86210d9207a436284ed0bca10643024141805a008c38f809b077a1f0417880890247137c24e409b877a125424984a90ea5008e01684e301361d3439e812302860ef427d87c10282008c187833a8383062c1504143813600b439e863b013600b43a684e30277194c0ae84e10d5a1a7c334830b027607ac2b44123805a026c3a680ad90e602b4246409d86160aea04dc1c109c6194c35b802d099e081c310867d028619a4091869f077a1cdc27d84d7013a026c36484df011212243ce84310ee61812091c1430cd2081c33e81c10c761384356802d099e138c329830b024610c40a083a70739048e0e08143005a048a0a1c4e1040e070431d8621005a133c20a84d30d6e072421c86050006050c36484df10a612243ce869f041e0b7a0a0c4fb01360502103c4d709be02fc01684cf085e134c0ca8415040e1adc3ce88e30c0a188427180c507fa16d429086d102d1067e05f802d099e10bc2698195082a194c35b84e10c42067c471879d061614dc2d583fd018a18120e0c4e30ca61adc01684df09ae133c2698715032a0704106842f04220dec314419f833e1802108c6c50d861b243908604841b070431087150f3a194c36486690c0a19f42448772840f138c0f1c65302ae18820efc6a70d461c84350419f8d6a1ac439086ae833b02a40124143845208ac01281c7005a0bf43ac40918e560aaa016c35f0d3e135c048802d045a08bc01281c709be089c27184f506be0d943dd8369068213840ce821105fa124c4798415084a13343ce81430d1e19f4244879d0d6e09dc1fd85b30a3e09643f141438d2e1a1435f81430a46101c103419d913e0842056c6690a1a1b12016c4e30122082c1af802d015a15a431d819d0fb221f20cec6050ca605740cf8882815b18ec2ba802d06be138c3298091041613d41b287bb06d20d040ae867d0d1e15f426f86c3061a0fbc056860508ce1f64310866903be0672056c05509c21ab40ae800d033e1bac2b785410aa60194031829d05c601e401a82b30a26135c2a386c903c60292016c6b706be138c1b28369068202b401641eb89be07b2056c0030ca6) (q (ReplayFast.packedGroup 6 0x8c36584db0d5a0eac2cd805d06820d1c347839903da05bc19340858d9207a4329866900c2024401184db09b2000c38a81bf0e3220fc1a086b70fb21a7c35680e90d961a3c31081e10c0a055c0d583ab010a13dc2f880b3009e2092042c03d0756082c10c821b031e0124434856d054e166400681e503ce073c0e88607010a0dda059c03d0bde01d42c8855f0b362164302827302a5024635b81c50e9a000c3ec80b307aa02ac23d85da80c301840f984db10be0c0c38784150e9a0d040fd81c507e61364001857107e619dc0c485230d1101861f9802309b61ab426c86cb0ca6000c048871b00c20e641b2883f082a0c9c2698567065209ac0ca81c9006203cc070810f0c3605d430840e1800603a426d80e106160eac08083e702ea18f2080c3f3109a175410b839481c31a8435185ff018a1fc441840918ca61a3c33e84db0d5a0c1c1f9800309b203a413b835102020724268879d082a038401e80908203136c35683f300061364074810108721c7a080c3f308420c1c1d980e102ae0404303844d0fc103861a8830707e6188c09a83b501c21f8440a85ab02ca00ec2db85370882110c0b182c3057e041437441ed8e360e641b284f308060c9a0f4c6c900061b140f481de83d7137432941e980461b2c1b487150f0d077e1b484d3032a133c21a842b09b6000c0ef874d09b218ec35b86050d8a18843618155018a20c43d685b5096a1484377882883bf008c36580030ede19a203ac5ed0af617bc2c88385063601d41ba414186b6050401984ce8027004c2c541d7846e1c6a01fc3510e4a0c7201bc037007e1ba20ddc1bb068622e20e6c0230a0e1b2a04ac0170516025445d832c80f3018c032853100f207520e0c427065d041e0838105010905d61a5805509ea134c0ca81c9100615bc2a0855300c61e54006817483370bbc476419180261602019c2d5106a00ca0bec00b065105be145872c82d7117c48a4147808615dc00d4121884e203a084c107021204ca06bc1210012035a0a1c285089104a60748128825b0d3434f412983ae1b3a08ec22709f5043e30d830b0c39042e35d87ed0c05040e28286ca80bf064402f818c81ef239c43288e881c71d5436340d186fe176a05fc14d0ac9024e1e280928177070c38e81c3085203440a7810303f211c42098287002102d61668677069e1a22058c4ff028502be2198301028e071c3a584c7029e124c01280a902360bdc1f040a7898e0bcc23a872c811f089c071847c811707ec4894067807a0d44033406d873211bc4684057883a132a013c01b11ce1d1200fc01f004e1b2a016c36310a1009e27e808e803f007c363802709d615fa013c4e1003e17840f48027089613b41bf806d005a022c057830b00fa015c07b408b805a01b42f081e9004e112c276837f09c213d400f84eb02ae059c0e6808b077a071c24a8229029202d425e80b1032a029c359830b0d4902c6128890103e1029e20a84c1089615742d6816b00620ca4196817d04d6100c1fd867b0d3a0d24355408b805a01b42f081e9004e112c276837f09c2007c2ba855d02ae07342aa808b09f6082c115822712360dc405386b281171554045402d80da17840f48027089613b41bf84e109ea007c27587bb01620ef428583d30aaa00b4045c493033a16c2016c4e10bc207a4013844b09da13d403687bb0aea157442984df041600b448d83710c6e1244345406d804e17840f4844b09da1384275825902ae009c047857d0a1607342f081e9089613b4036837f0aba19a4045855509f608ac11380a6811713ac0b381c7045202d40a484bd0176095408e89010036022c196840303d502ee1be80ab08fe1e7205ac1c704520b4c25983cd07a2047400d808b065100b6270801f044e02bc05a83870059029e01282fd07c2224411881af08d6091c0b5847f097a00c4196881d05ae12ba047c01f0d8d01f61de835711221ee419c840f064d01b61bf848f0926125425281c7004a0f84053847f03d9009e00f86c7004e124c24a80250a1601b4115866880db142c013807d087a023c05d8669092a124c01280a90eb612540e38493090613842dc855d0bc207a42758167097206bc3fd87070a7600f405c806d09121bc41b784ec811f009c2498495004a01f421e855d03d213ac0ab816703da1d54054806d01721ebc0ca81ad04ae053c36c406d892a071c047402780fa007c2ae802700da13ec23e8853017e1b1a07bc0af0616198a05fc4e103d213ac0ab81670eaa09fc1c9830107920f343028225035a05ac42b83dc80db138400f857502ae082c113822d045e08e448d8025020e042416e80af00da01bc3f586e4815f1acc2858664805b15d4105822d045e08e4012810505ba00b2013c02710a60ef400f86c70a1602bc33484b70aaa08ac49940af804e214c1de801f0aba059c28586690aaa08ac012874305fa053c12383e30e1a10ec2f183e106ae02bc134402780fa10f4270801f0aea15740f48157017615f41f683ef03da1b1c013869e8177138413c40578a161a92013c63b03361c1c0b580b9081a105421382250cfa132c2e8875d004e0e9c27d820b12361ab41d683a905cd009e198802700ae0cca05ac66b0d9d02be087828d04ce0bd2047c493004a104420680a91002138425584a902360f841f18321011d01f626f86c280d710a4450402d8aea) (ReplayFast.packedGroup 6 0x50e1d08142825b04b4020414b8afe010209dc6d901e5045608a84648007000c4094077800601da09ac0030a8904ae0018292823f000c3ef40f5800604aa079c0030c15038e001866e8137000c367409780061902046c0030da90216001868280eb000c352406980061a52030c0030c4d012600186bc8083000c363403f8006038a019c00306d500be4298093092a0092014c35306320c6c01d82708007021404b80028047026c0cf4003800601a40118839000601a438d800300d200a41c7802e805300a4001402f800601a426d8061054a0ca4193802f10fe139442d88ac8047008c27280028047000c0348061054a075c020871a8007023403a868f007e008c365835f010a018415280030ca61cfc3f7883f0a4e065434d863b0ace0e5c01982830dfa085c1028049030a13fc2b4801f0c49023631080230d9600fc03a86ad00c202140018653003e166434f830b07561a3c41f834b00b90186079806100ea19d2030c02301e603d40428719085e023403040f581e621cc0ef80618d92018407a40f38cfa008c1b38929007d014e185813b0a72014c2dd80f2820f138435640f38886041c2204003807e03cc0308003088a1f12001c4e9007e052c08f871b082a04d400184e70c761ab434f8605061605443ce848905be1ada0a8c023007e047c38d84eb0db9052e0428621012f00fc03081f30d1d021604286688007054400186c900c21a3c0a880030d92138c36585010cd205441b0814b026a025a0a8c08d004624aa0a5c14b004600fc1af86cb00c2111c1ec414b8fde109426e84e31255050616c829482770c2c2e18332826b00fc08f883f01e5047e04686c900c21a3a089c15b0a2d043e0db818c8143129425384750e921cb41cf80a0820b1f544684091812213cc235874882030bf417f802503f2155411481490ed103960a781c304a10366140817c81ab05dc194409d8446095204bc1410a4d0236275803e80eb018401f4001800201d2043c2fd05fe0b140fc8733012e02ac3a8814a810b021401f40838292129c23e407d85f6021a00ac0230d8e138411082290456089c00a8653038e009431d80ab048e124c17e815d010612f40d1847f0b4a10543ce808d07b601f41a084b50dc101f601186c709c21ab4448807d01b219f2046c015015608a4115802505fa091c04187490d92008c23f86b7092612f420a85a5044e18ec36381a3048a0904110865301ca1dac0bc8621003e03542e9860509961d2c1aa867c802b088432982270c760574114822b004a0bf424984e10d5a071c10580230d8e0f841f1808d002a239c1cd8357022611fc2d2869f0f3a068c04e408d845208ac012823f05ee020a00ac2290456009424982fd038e0f8404886c907c60d04110865300461b1c27080150c0a1ccc31081af07b9005627082290456009417e81c707c2124c04880150d920f8c113863b0442194c01186c70342041408082d90c420e9440c808d09be05ec2408243080a12f2082c0230d8e089c31d81a10d1e08a4115802505fa071c1f1834107c2124c110865309c21ab425d84b7111a08fc20a819709961b242e981010e461884404803102f504061a084b081d30aa403c40d986921a7a06ac0c508da1b0c08b84e30b6a194c2908706819f109c1448363060202cc15e80cf001d02ce1b188e7101902c60db82ff05fa23d412940918a36159201bc72309821a3c18c831b036209cc01b83ef0d85021601186f280c3008c36585010cd2021401186cb09fe024403080b101b21b12030c10101660d040748061010a02443bf86ad0706041404280d4820b185c30f86230be6107c22e4101810a02440748167034a0c540b940b380c20214244809109d61d343bf86ad0f3a1bec3108715016503a618a806910be0d7c04280910d5a0c1c46f81a481670c1c18a80b30b5e0ba401e85370b1a1f0a059c307062a047c0aa82df0dfe17ea042c023010a0d7c2238928810b008c36585010cd2008c365831500d21ab40428447116e20441a0869f060a0eac02e85990e46202401e862080c3008c059806101e622dc4944061862a0244059806900461b2c27f80e9084a10b4273806081d30c5403484d1099e06541a084e707ba194a059c0b301d2035635b80f3012219f418a80690d5a0e0c42f83050e9a0d040e282770fc616343ae86ad00461b2c34f80d510d2017402485a3037503ce01186f881d30c5404880b300d21ab418381a4816702c401186cb0a02024404280d90cd102c601187b71251024601186cb062a13ac034809110e604ec05980e910ea02c2074c0230771038606281508167008c439866c81230d84042c023125101d60c8827c8013002415040618c4a07f40d58608807f00fc3648003039a1b1201fc6c909ba1b240f48669010a0d7c26981c9032a194c0308091105a159c38f841509b61ab426c8003016612d4347863b01d2008c36582170c42038414b835f00461b2c01e867d0c0a0d44006803f04da09cc0798049009a0cec1d384f70bde01d42af80c102a103ce0c2853d00c503861af80230d961f0419e83a700921c5c27b40b38732149a042c6c909b61ab4042830b0d3d021636481e90ca619a403080910046136c35686cb010a02cc30f867b0d3a18e40cc880300aa0d2c3cf40b38046136c356800309b203a4365869f075618ec10b84f70bde))) (q (q (ReplayFast.packedGroup 6 0x1304262802700261d242e980ab00ae00b409a40498042054c01a84d709ba01242f580f90d520d3412e402382060e641ab80230e9213bc055876d07ca23fc259809c8093031420e839909ba136402486550c9a0f9c1a680570ba616b42ae83ff07fa09ac225832d09e600c40ee879a809303142998103094213641cc823b02ae009c3a480ab005a04d402b825d0ba6175c2e8867f0aba14743ae85cb015a1fcc09386a10a5e0ec40404027818a040c1cc837909e607740ff8169004e157409a804a80470e640818357064e1e841bc84f311a207fc0a1808900e1000e26c8002800f0b1c3d14003800e054c024806900c2000c0a9808d013615cc01080f3106216ac1c881ea800f136402080070a65004e2d6855d03120ffa003c0210026008c00384d70c1d008e00981ca800f004c0108621016e001c086841d0c420d4c06340138042004c0c080970046180c30385f30bfa0f9c0aa830706a605ea011c6b70026016426e802280b3060404b86910c4603841a9855d0097174c02b40238302159c04b802300d61a3a011c6190c260c1c1a98468802700843028021006a137400986b90d22188c32a841d06a603140ab84cb0e161e8a009c4dd004200d4009861f0d1a1944183835302ae027a000c157007a0d4c183877b09960e141c085d30bb21c8c2ae87eb0a820c743f9816d0a2a03042a388250002012c05280668027008401a84a10026008c01cc3530d1d008e15283e7083a040c01080570ba617442d6872302b6008c30c8613060e1e1412e818b02ca0564014837f070a0de4294852504e21dd406d851704b6099414b80590c2200e430d40598ba21d741f383ab0a5e122c08a40398602040c1ae82b7067a23fc02c81390479008e20e80570ba616b40ad855d07ce031406383ff07fa192c22b815700721fac13d85288027107401080350256015c2e985d70b5a1c8c2c3815b0046186430b83070f0a09dc00682ad00260c72011c41d00ae174c2d6815b0bae14742ae83e7020608ec06280c700f60ffc33a803904ea008a03dc41d00ae174c2d6815b0bae14742ae83e7020608ec27580c7018a0ffc33a83fd015a172c13a826f024e051403d81130aad014610b85d30bae17442d6851d0bd21b9c0ad83af06220c4c0ae80a70306061406f80dd00a21442053c21504261b8c04080bd0a25027e477879d0dc101ae18380c5083a0f9c18b80c680bb040c0db808b03f600840878251029a22aa011c52d001a1564411402182ee008426b806a804303ec26e802302ee040c0538011013e008402e869e813f040c0fd873301ca21e404380a90e921cc443d405d8a660eac18584d902ee040c0538021004604d42b3805c809b013431e405d8f3a170c02e40238082040c0bb8021037a008c04f84d90f3a029c20d80b50a6605f434786b70ca619f409f810303f6148a09fc68f0c42055c0c8409f820606f40fa821f0ebd008e081804102ee008426c84dd0a661e74053841b0046188434f86530cfa055c0d783488047040c0fd8022809b085c3d4402182ee135c026802100d7040c21484d908de04fc035404d820607ec0e180e50e6621e43a484f302f203342b24021820605dc053819307320d5c4628379064e0084026876d00e1008604f80210ead064e299817709b21a3c0818041014e064426e81e283230c1c20d879d025615f42e984cb035e188209fc103029e028424d888f027e0bfc39682b511a1063e1ab806e82ef054c0204173805218ca0a9c4d702e5032e34f830b02a501be081839910420c9c065828b02ed0136081839311fd00d60da813a80570574183806f009a00d401540cf8a1e1dd4067824e831b1c8c2d6810303f615f436d817906fe02e416d85da83130ff422583f90f2613ca0bec3070fad05ee01e83f681130eec3ab808882e705cc362417788f623420b9c5030d95059e1f385d30ba21c8c2bd857d0eba062c18c837302ca1f4c13b826282b70f9c22c80c307f90566225874907f601cc13840c7818a0c1c1f384cb04ba174c0ac815b0b5a1c8c06383ff02ce09c208ac5d30ba216e42be85e9031613dc10c821b0229059e18383850b1d004e01d801282270564089413d835205ca081c4d70082040c334411582ca074c37b82c305821b9206cc0d90035008e317802308ee1d2423a804301ee05fc0dc80d6802f0e6427580410896137446884f30caa005c00c82c903ba009c33f8355027a1b3417f81150aba174c2658151082a223c30341158f5e00e408a413d8a060102086c4d70da50086010819a81ff034c208831f02fd03f607e80ff0866004203fc07f0c55025e04b87630332018204bc763012d02de0b381ad0275002e00583f1016e0434242411f87560b0414d82f90762166c17240e7897e1f741eb80e6823b0f8408f824d0f4d039e47a825480b7135c47f82230292047446884f305fe016c0738337031a092c41d411d879613c412a40bf8602109c15184bf017e234202dc2ff031e064c124824b01ce016c1f040e7829204f425d405b85fe12ec148849e804b0c043d340098aaa0474012886b00b6039c004833e8243138c32940cf88a6114429240b3819e02cc239812082eb06f40a78393033a095a08ec493023905ce0d7861482df0db41e3416386da0e92065c0170195054e09681d8804f0d8c01340ad884602b20a8c3550f31) (ReplayFast.packedGroup 6 0xe2a003c00300fa18ec05d8107084e02cc180868f000205f41c183530d3e132c02a83450ba209ac3ae8783057100160148013000e000c002801309be1e7424481070ca61adc361868f060e01f431d815d0afa1f842e9867d099604b400183bd00fa0c041ae80310e1a23b4017824506b100160098005000f004447740058006004c26f86c30d6e194c3ce8107000e181403e863b02ba001434f812d06160972002c3570009001e0098653020e0064004863b099605742e9857d06161a7c00a8006800b000c1f8807d077a1ce403881f7029a046c080802f11da00144208588802302bc20d40098006070c1a080af07e204d40088009000e0ef404388f702f1006603e8002802f19f421186048017000c1ab83f1090a00640b581f701a611fc0a680a3024a04dc0ed800b028e23fc1928761033a0f7a004c003019a032447380d8800f000c0a781c306ae0b14072873505fe0e5c0a080d501521d8425d886d01f9000e01380070c42000c09e80168007000c3108007012e00ac0d5813a8007010400181af000f00a4020800f004a00240168621020e007c0be802101ea1a7c347863b0c0a0e0c0aa803d00aa1dec00380ed01e21652010c01f004a00b43108107015e138c05a8034803f00840598025001208ec0168621020e04d427185670ca61a7c31d867d003e0c2c02a853f0ad216642e98335025e0b8c29780e909950096020800f005a188427180330042000401b8653003e174c33e868f06121812000c10706020094151870d0156000201bc02d006618842718107015e04ac01a4033804200b40e083bd06ae0ce4022801501250026016803300121884007810709c603d401ac2990ca50026016822700560ef40178031001100ce020800f004200b431084e3005602cc019867d02a21812019c5d3003e194a018c0a906020efc1ae83e2804b0d74180885107b602ac47f847f02920092016c013008100ae11381750926023a010c0210081000600081628053000401f40278002052a011c0010c19008635b80130c4200040a58001007e00842e98023015e19f420d80988047000426f86c30d92181408b85b50a421264090402180021b2400f8120802f069c07140138d9613f4007c0010d91000e03f800182ee040c00081fb000611bc05f85db01fe1592000c103000614cc26e84d909ae008411d800110420e64007806d11a2054c046806f031e112c23d80f300c2026c3658653010a0d0403a807302520034185811f075606ac0ab805307da0fbc00984f70bde17b42af859b0b721fa4434852f009e0424067401384360864099853103aa048a007c00300020e640108094800305dc02084dd0ca6008430281030006003c04b846f017e14cc26c83f304761884361868f0cfa108c000400f8006040c23780bf0a66137401080350256003c309864b0bee1924183803d08460c243bd85d306fe0e141c087230aba13cc18e81dd04da05c442280c0801f00843028003020611bc05f800f06fe04642b28111029a039c20a8533064604ac0108035099617442e984d90c42055c1c880370cf9003e001810308de02fc0958021006a14cc26c84d709e623440ee82ff001e016c082824d097e105426585d30aba18843478157102d003e17f8033023a20ec054824d052205ba001c041000614cc26c802102a6137426b8013001e1ae434686c10ca2009c31c80170045009e1a98603036a0c1c0ae821711de132c2e985d102be00ac3f585e90dce145c1d788c1043a037c29a40238206176c05083790042022c0db8023059622ac02f4013820607ec01083990c5e0de43a48475008603dc06b817e801f000c26c815309ba14cc010801311de009c2e7800f0c0e17f42fb85f507ce0c1c1a988d2804f040c00b80230142176a007c0210006054c477810309b21374299800f0caa192c1f3830706a6015c2e985ad0e4606340ad81b70c5a057c0b0802902b20342007c00309b214cc007837f0aca005c08880390646015c2e985d10e46062c01386910c7a00ac014402780ae174c391825d08d205940b9400f8042000c0a9801311de040c26b84a10a66136411d85db089602843a480ab0046009c02b800f0ba6174426083070b5a1b9c1fe86910d3218cc02880eb1181009e1a088510255003e00181530e9201cc225802111de136402b85d30ba216b40074023820607ec02e80b1044623fc0484013804606d4009402380421812009c00301ea135c26e853309b2015c2e8875d00260dfc00b80230c5a1974326805510d1008e07a805702fa008c12e86d30d420eac026402382fa057431a86330c8a18f41d58166802f0e7c0818021071a06dc023889b0b8a219a009c0030206054c07a80570ba21d742e9841d0a6605f426c84dd0bb61d240558077074e004c32a864b09920f9c0db818c8027054c00181030bb61d24039844b01ea015c2e985ad0ba21074299817d09b20084007c18b013e040c261815d02ca0ff41fd80b9018609c404586328007010435b80210006054c01a84d707321374310800f0f420d5c0118031064e159c13586050206136420e80c502da1584376840107fe0f9c00b85ea801f1884010800302a600d4007853309ae136426e80130bfe183c30384ad06160eac1f3857d069a174c10484cb052e1054295810a802700840818153006a0e6420e80c50092)) (q (ReplayFast.packedGroup 3 0x42e7800900fa14240054005801a0014000400d8006004c17d8026801706d43044009836a008a003c1b30cd100160d1863a8003009c0078029000600140098107047602ec00384150ca6005c03e80b3000205f407a8605002a18ec347869f02ba0e0c02a80090a7e15a42cc812f030e0a74171801d01de1524031806500760292004c003020e02cc000817d0e460c6413582a30262102c0fc801b01061f32003c003000a02ec11d801309be041c32986c30c0a01f431d815d000e19f41aa8151001a174c2e885d90dce1d742a080090d1e002c34f8883019601542978213075201e2004c5e10e460e0c183815f087e) (ReplayFast.packedGroup 0 0x20800f086e138c00180070001000e0018013000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  intro h51 h58 h59 h64 h76 h112 h115 h122 h125
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u12 := (R (R (R Z4026 u51 51) u76 76) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1525,(R Z2567 u58 58),Z4039⟩,⟨(R u70 Z664 70),Z1724,Z2804,Z4109⟩,⟨Z1002,(R u112 Z2054 112),(R u64 Z3268 64),Z1002⟩,⟨Z1322,Z2334,Z3641,Z1322⟩⟩,⟨⟨(R u71 Z312 71),Z1564,Z2666,(R (R Z4057 u51 51) u115 115)⟩,⟨(R u71 Z732 71),(R (R Z1795 u67 67) u115 115),Z2859,Z4127⟩,⟨(R u70 Z1102 70),Z2154,Z3339,(R u70 Z1102 70)⟩,⟨Z1384,Z2372,Z3735,Z1384⟩⟩,⟨⟨Z457,Z1616,(R Z2721 u61 61),Z4074⟩,⟨Z856,Z1866,(R u57 Z2926 57),Z4152⟩,⟨Z1168,Z2223,Z3437,Z1168⟩,⟨Z1410,(R u112 Z2416 112),Z3830,Z1410⟩⟩,⟨⟨(R u12 Z550 12),(R u1 Z1650 1),Z2770,Z4091⟩,⟨(R (R Z924 u3 3) u51 51),(R u7 Z1971 7),(R u125 (R u121 Z3143 121) 125),(R (R Z924 u3 3) u51 51)⟩,⟨(R u57 Z1232 57),Z2257,Z3568,(R u57 Z1232 57)⟩,⟨Z1483,(R (R u112 Z2485 112) u128 128),Z3874,Z1483⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1532,Z2586,Z4044⟩,⟨(R u70 Z674 70),Z1733,Z2810,Z4113⟩,⟨Z1022,(R u57 Z2074 57),(R u64 Z3275 64),Z1022⟩,⟨Z1354,Z2339,Z3683,Z1354⟩⟩,⟨⟨(R u1 Z373 1),Z1569,Z2686,Z4061⟩,⟨(R u112 Z775 112),Z1809,Z2891,Z4131⟩,⟨(R u7 Z1122 7),(R (R Z2166 u105 105) u122 122),Z3375,(R u7 Z1122 7)⟩,⟨Z1388,Z2393,Z3774,Z1388⟩⟩,⟨⟨Z474,Z1624,(R Z2726 u61 61),Z4078⟩,⟨Z873,Z1905,Z3052,(R (R Z4156 u51 51) u115 115)⟩,⟨Z1198,Z2231,Z3472,Z1198⟩,⟨Z1419,(R u112 Z2463 112),Z3839,Z1419⟩⟩,⟨⟨Z580,(R u65 Z1673 65),Z2781,(R (R Z4096 u51 51) u115 115)⟩,⟨(R (R Z950 u67 67) u115 115),(R u71 Z1991 71),(R u125 (R u121 Z3150 121) 125),(R (R Z950 u67 67) u115 115)⟩,⟨(R Z1291 u58 58),(R u112 Z2266 112),Z3574,(R Z1291 u58 58)⟩,⟨Z1488,(R u57 Z2496 57),Z3880,Z1488⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1541,(R (R Z2592 u113 113) u122 122),Z4048⟩,⟨(R u7 Z706 7),(R Z1743 u66 66),Z2836,Z4118⟩,⟨Z1057,(R u57 Z2081 57),Z3318,Z1057⟩,⟨(R (R Z1372 u89 89) u123 123),(R u112 Z2357 112),Z3710,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z421,Z1581,Z2691,Z4065⟩,⟨(R u1 Z811 1),Z1831,Z2898,Z4136⟩,⟨(R u71 Z1142 71),(R Z2191 u59 59),Z3382,(R u71 Z1142 71)⟩,⟨(R u12 Z1392 12),Z2399,Z3780,(R u12 Z1392 12)⟩⟩,⟨⟨(R u12 Z480 12),(R Z1635 u128 128),Z2756,Z4083⟩,⟨Z886,(R u70 Z1946 70),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4160⟩,⟨(R Z1210 u72 72),(R u12 Z2238 12),Z3521,(R Z1210 u72 72)⟩,⟨Z1431,(R u112 Z2470 112),Z3858,Z1431⟩⟩,⟨⟨(R Z627 u69 69),Z1701,Z2791,Z4100⟩,⟨Z967,(R u71 Z2003 71),(R u125 Z3194 125),Z967⟩,⟨(R Z1295 u58 58),Z2283,Z3579,(R Z1295 u58 58)⟩,⟨Z1509,(R Z2511 u51 51),Z3885,Z1509⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1549,Z2660,Z4052⟩,⟨(R u71 Z721 71),Z1748,(R Z2853 u115 115),Z4122⟩,⟨Z1079,(R Z2138 u58 58),Z3327,Z1079⟩,⟨(R u12 Z1378 12),(R u112 Z2367 112),Z3718,(R u12 Z1378 12)⟩⟩,⟨⟨(R u12 Z433 12),Z1586,(R Z2696 u115 115),Z4070⟩,⟨Z845,Z1848,(R Z2907 u128 128),Z4148⟩,⟨(R u71 Z1152 71),(R (R Z2217 u105 105) u123 123),Z3403,(R u71 Z1152 71)⟩,⟨Z1403,(R u112 Z2412 112),Z3803,Z1403⟩⟩,⟨⟨Z516,(R Z1639 u128 128),Z2760,Z4087⟩,⟨(R Z896 u66 66),(R u70 Z1951 70),(R u125 (R u121 Z3136 121) 125),Z4164⟩,⟨(R u57 Z1225 57),Z2251,Z3550,(R u57 Z1225 57)⟩,⟨(R Z1453 u61 61),(R u112 Z2479 112),Z3863,(R Z1453 u61 61)⟩⟩,⟨⟨(R u6 Z644 6),Z1710,Z2796,Z4104⟩,⟨Z988,Z2017,(R u125 Z3251 125),Z988⟩,⟨(R (R Z1317 u89 89) u122 122),(R u125 Z2305 125),Z3613,(R (R Z1317 u89 89) u122 122)⟩,⟨Z1519,Z2560,Z4035,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1529,Z2579,Z4041⟩,⟨(R u70 Z667 70),Z1727,Z2806,Z4110⟩,⟨Z1003,(R Z2060 u72 72),(R u64 Z3269 64),Z1003⟩,⟨(R Z1344 u59 59),Z2335,Z3651,(R Z1344 u59 59)⟩⟩,⟨⟨(R u71 Z313 71),Z1565,Z2667,Z4058⟩,⟨Z739,(R (R Z1798 u67 67) u115 115),Z2886,Z4128⟩,⟨(R u70 Z1103 70),Z2156,Z3341,(R u70 Z1103 70)⟩,⟨(R u12 Z1385 12),Z2374,Z3749,(R u12 Z1385 12)⟩⟩,⟨⟨Z466,Z1618,(R Z2722 u61 61),Z4075⟩,⟨Z858,Z1869,(R u57 Z2927 57),(R (R Z4153 u51 51) u115 115)⟩,⟨Z1174,Z2225,Z3439,Z1174⟩,⟨Z1412,(R u112 Z2418 112),Z3833,Z1412⟩⟩,⟨⟨(R u12 Z551 12),(R u1 Z1653 1),Z2771,Z4092⟩,⟨Z929,(R u7 Z1976 7),(R u125 (R u121 Z3144 121) 125),Z929⟩,⟨(R u57 Z1234 57),(R u112 Z2260 112),Z3569,(R u57 Z1234 57)⟩,⟨Z1485,(R (R u112 Z2486 112) u128 128),Z3875,Z1485⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1534,(R (R Z2588 u113 113) u122 122),Z4045⟩,⟨(R u70 Z676 70),Z1736,Z2820,Z4114⟩,⟨(R Z1027 u5 5),(R u57 Z2076 57),(R u64 Z3277 64),(R Z1027 u5 5)⟩,⟨Z1356,Z2346,Z3696,Z1356⟩⟩,⟨⟨Z391,Z1570,Z2687,Z4062⟩,⟨(R u112 Z781 112),Z1823,Z2892,Z4133⟩,⟨(R u7 Z1124 7),(R (R Z2167 u105 105) u122 122),Z3376,(R u7 Z1124 7)⟩,⟨(R u12 Z1389 12),Z2394,Z3775,(R u12 Z1389 12)⟩⟩,⟨⟨(R u12 Z475 12),Z1625,Z2753,Z4079⟩,⟨Z880,(R u6 Z1923 6),(R (R Z3076 u58 58) u59 59),(R (R Z4157 u51 51) u115 115)⟩,⟨Z1200,(R u12 Z2232 12),Z3500,Z1200⟩,⟨(R Z1422 u76 76),(R u112 Z2465 112),Z3840,(R Z1422 u76 76)⟩⟩,⟨⟨Z590,Z1693,Z2782,Z4097⟩,⟨Z954,(R u71 Z1993 71),Z3158,Z954⟩,⟨(R Z1292 u58 58),(R Z2273 u76 76),Z3575,(R Z1292 u58 58)⟩,⟨Z1490,(R u57 Z2497 57),Z3881,Z1490⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1545,(R Z2593 u122 122),Z4049⟩,⟨(R u71 Z714 71),(R Z1744 u66 66),Z2840,Z4119⟩,⟨(R u6 Z1063 6),(R u57 Z2083 57),Z3319,(R u6 Z1063 6)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u112 Z2358 112),Z3712,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u12 Z424 12),Z1582,Z2692,Z4066⟩,⟨(R u65 Z821 65),Z1836,Z2901,Z4137⟩,⟨(R u71 Z1144 71),(R Z2193 u59 59),Z3384,(R u71 Z1144 71)⟩,⟨(R u12 Z1394 12),(R u112 Z2409 112),Z3782,(R u12 Z1394 12)⟩⟩,⟨⟨(R u12 Z481 12),(R Z1636 u128 128),Z2757,(R (R Z4084 u51 51) u115 115)⟩,⟨Z889,(R u70 Z1947 70),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4161⟩,⟨(R Z1212 u72 72),(R u12 Z2239 12),Z3531,(R Z1212 u72 72)⟩,⟨Z1439,(R u112 Z2472 112),Z3859,Z1439⟩⟩,⟨⟨Z633,Z1704,Z2792,Z4101⟩,⟨Z975,(R u71 Z2004 71),(R (R Z3210 u122 122) u128 128),Z975⟩,⟨Z1306,(R Z2297 u61 61),Z3589,Z1306⟩,⟨Z1510,Z2541,Z4032,Z1510⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1550,Z2661,Z4053⟩,⟨(R u71 Z726 71),Z1751,(R Z2854 u115 115),Z4123⟩,⟨(R u70 Z1095 70),(R Z2140 u58 58),Z3331,(R u70 Z1095 70)⟩,⟨Z1379,(R u112 Z2368 112),Z3719,Z1379⟩⟩,⟨⟨(R u12 Z434 12),Z1587,(R Z2697 u115 115),(R (R Z4071 u51 51) u115 115)⟩,⟨Z847,Z1850,(R Z2909 u128 128),Z4149⟩,⟨(R u71 Z1153 71),(R (R Z2219 u105 105) u123 123),Z3408,(R u71 Z1153 71)⟩,⟨Z1405,(R u112 Z2413 112),Z3805,Z1405⟩⟩,⟨⟨Z519,Z1640,Z2761,Z4088⟩,⟨(R Z897 u66 66),Z1952,(R u125 (R u121 Z3137 121) 125),Z4165⟩,⟨(R u57 Z1226 57),Z2252,Z3563,(R u57 Z1226 57)⟩,⟨(R Z1454 u61 61),(R (R u112 Z2482 112) u128 128),Z3866,(R Z1454 u61 61)⟩⟩,⟨⟨(R u6 Z650 6),(R Z1715 u2 2),Z2797,Z4106⟩,⟨Z990,(R (R Z2035 u8 8) u48 48),(R (R Z3262 u123 123) u128 128),Z990⟩,⟨(R (R Z1318 u89 89) u122 122),(R u125 Z2318 125),Z3620,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1520,(R Z2562 u58 58),Z4036,Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1530,Z2580,(R (R Z4042 u51 51) u115 115)⟩,⟨(R u70 Z670 70),Z1730,Z2808,Z4111⟩,⟨Z1013,(R u57 Z2067 57),(R u64 Z3271 64),Z1013⟩,⟨(R Z1345 u59 59),Z2336,Z3653,(R Z1345 u59 59)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1566,Z2684,Z4059⟩,⟨(R (R Z763 u8 8) u48 48),Z1799,Z2888,Z4129⟩,⟨Z1105,Z2161,Z3372,Z1105⟩,⟨Z1386,Z2380,Z3756,Z1386⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1619,(R Z2724 u61 61),Z4076⟩,⟨Z860,Z1886,(R u57 Z2928 57),(R (R Z4154 u51 51) u115 115)⟩,⟨(R Z1187 u8 8),Z2226,Z3469,(R Z1187 u8 8)⟩,⟨Z1414,Z2425,Z3835,Z1414⟩⟩,⟨⟨(R u12 Z552 12),Z1661,Z2777,Z4093⟩,⟨Z935,Z1979,(R u125 (R u121 Z3148 121) 125),Z935⟩,⟨(R u57 Z1235 57),(R u112 Z2261 112),Z3570,(R u57 Z1235 57)⟩,⟨Z1486,(R (R u112 Z2487 112) u128 128),Z3876,Z1486⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z1535,(R (R Z2589 u113 113) u122 122),Z4046⟩,⟨(R u70 Z677 70),(R Z1741 u66 66),Z2821,Z4116⟩,⟨Z1031,(R u57 Z2078 57),(R u64 Z3279 64),Z1031⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z2353 u48 48),Z3707,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1578,Z2688,Z4063⟩,⟨(R (R Z786 u72 72) u76 76),Z1825,Z2895,(R (R Z4134 u51 51) u115 115)⟩,⟨(R u7 Z1126 7),(R (R Z2168 u105 105) u122 122),Z3378,(R u7 Z1126 7)⟩,⟨Z1390,Z2395,Z3776,Z1390⟩⟩,⟨⟨(R u12 Z477 12),Z1627,Z2754,Z4080⟩,⟨Z882,(R u70 Z1938 70),Z3098,Z4158⟩,⟨Z1204,(R u12 Z2233 12),Z3512,Z1204⟩,⟨Z1428,(R u112 Z2466 112),Z3841,Z1428⟩⟩,⟨⟨Z596,Z1695,Z2783,Z4098⟩,⟨Z955,(R u71 Z1994 71),(R (R Z3183 u58 58) u61 61),Z955⟩,⟨(R Z1293 u58 58),Z2276,Z3577,(R Z1293 u58 58)⟩,⟨Z1494,(R u57 Z2505 57),Z3882,Z1494⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1546,Z2647,Z4050⟩,⟨(R u71 Z717 71),(R Z1745 u66 66),Z2841,Z4120⟩,⟨(R u6 Z1076 6),Z2117,Z3320,(R u6 Z1076 6)⟩,⟨Z1375,(R u112 Z2359 112),Z3713,Z1375⟩⟩,⟨⟨(R u12 Z425 12),Z1583,Z2693,Z4067⟩,⟨(R u65 Z830 65),Z1837,Z2904,Z4138⟩,⟨(R u71 Z1146 71),(R Z2194 u59 59),Z3385,(R u71 Z1146 71)⟩,⟨(R u12 Z1395 12),(R u112 Z2410 112),Z3783,(R u12 Z1395 12)⟩⟩,⟨⟨(R u12 Z484 12),(R Z1637 u128 128),Z2758,Z4085⟩,⟨(R Z892 u66 66),(R u70 Z1949 70),(R (R Z3104 u122 122) u128 128),Z4162⟩,⟨(R u57 Z1220 57),(R u12 Z2243 12),Z3545,(R u57 Z1220 57)⟩,⟨(R Z1450 u61 61),(R u112 Z2474 112),Z3861,(R Z1450 u61 61)⟩⟩,⟨⟨(R u6 Z638 6),Z1705,Z2793,Z4102⟩,⟨Z977,Z2005,Z3211,Z977⟩,⟨Z1307,(R Z2299 u61 61),Z3591,Z1307⟩,⟨Z1511,Z2548,Z4033,Z1511⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1553,Z2662,Z4054⟩,⟨(R u71 Z729 71),(R (R Z1769 u3 3) u51 51),(R Z2855 u115 115),Z4125⟩,⟨(R u70 Z1099 70),(R Z2141 u58 58),Z3335,(R u70 Z1099 70)⟩,⟨(R u12 Z1381 12),(R u112 Z2369 112),Z3722,(R u12 Z1381 12)⟩⟩,⟨⟨(R u12 Z437 12),Z1614,Z2700,Z4072⟩,⟨Z849,Z1851,(R Z2910 u128 128),Z4150⟩,⟨(R u71 Z1155 71),(R (R Z2220 u105 105) u123 123),Z3432,(R u71 Z1155 71)⟩,⟨Z1406,(R u112 Z2414 112),Z3817,Z1406⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u1 Z1644 1),Z2762,Z4089⟩,⟨Z900,Z1958,(R u125 (R u121 Z3138 121) 125),Z4166⟩,⟨(R u57 Z1229 57),(R u112 Z2254 112),Z3564,(R u57 Z1229 57)⟩,⟨Z1481,(R u112 Z2483 112),Z3868,Z1481⟩⟩,⟨⟨(R u6 Z651 6),(R Z1716 u2 2),Z2800,(R (R Z4107 u51 51) u115 115)⟩,⟨Z998,(R u112 Z2045 112),(R u64 Z3265 64),Z998⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z2324 u105 105),Z3623,(R (R Z1319 u89 89) u122 122)⟩,⟨Z1522,(R Z2563 u58 58),Z4037,Z1522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1531,Z2583,Z4043⟩,⟨(R u70 Z673 70),Z1731,Z2809,Z4112⟩,⟨Z1019,(R u57 Z2070 57),(R u64 Z3273 64),Z1019⟩,⟨(R Z1346 u59 59),Z2337,Z3656,(R Z1346 u59 59)⟩⟩,⟨⟨(R u1 Z370 1),Z1567,Z2685,Z4060⟩,⟨(R u112 Z769 112),Z1803,Z2889,Z4130⟩,⟨(R u7 Z1116 7),(R (R Z2164 u105 105) u122 122),Z3373,(R u7 Z1116 7)⟩,⟨(R u12 Z1387 12),Z2382,Z3763,(R u12 Z1387 12)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1621,(R Z2725 u61 61),Z4077⟩,⟨Z863,(R Z1901 u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4155 u51 51) u115 115)⟩,⟨Z1196,(R u12 Z2227 12),Z3470,Z1196⟩,⟨Z1416,Z2434,Z3837,Z1416⟩⟩,⟨⟨(R u12 Z553 12),(R u65 Z1670 65),Z2780,Z4095⟩,⟨(R (R Z947 u67 67) u115 115),(R u71 Z1988 71),(R u125 (R u121 Z3149 121) 125),(R (R Z947 u67 67) u115 115)⟩,⟨Z1269,Z2263,Z3572,Z1269⟩,⟨Z1487,(R u57 Z2493 57),Z3878,Z1487⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1538,(R (R Z2591 u113 113) u122 122),Z4047⟩,⟨(R u70 Z679 70),(R Z1742 u66 66),Z2834,(R (R Z4117 u51 51) u115 115)⟩,⟨(R Z1056 u69 69),(R u57 Z2080 57),Z3317,(R Z1056 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u112 Z2356 112),Z3708,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z399 65),Z1579,Z2690,Z4064⟩,⟨(R u1 Z798 1),Z1828,Z2897,Z4135⟩,⟨(R u7 Z1127 7),Z2170,Z3380,(R u7 Z1127 7)⟩,⟨(R u12 Z1391 12),Z2396,Z3778,(R u12 Z1391 12)⟩⟩,⟨⟨(R u12 Z478 12),Z1630,Z2755,Z4081⟩,⟨Z884,(R u70 Z1944 70),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4159⟩,⟨Z1207,Z2237,Z3517,Z1207⟩,⟨Z1430,(R u112 Z2468 112),Z3854,Z1430⟩⟩,⟨⟨Z599,Z1696,Z2790,Z4099⟩,⟨Z961,(R u71 Z2002 71),(R u125 Z3193 125),Z961⟩,⟨(R Z1294 u58 58),Z2281,Z3578,(R Z1294 u58 58)⟩,⟨Z1505,(R u57 Z2506 57),Z3883,Z1505⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1547,Z2659,Z4051⟩,⟨(R u71 Z720 71),Z1746,Z2847,Z4121⟩,⟨(R u6 Z1077 6),Z2132,Z3321,(R u6 Z1077 6)⟩,⟨Z1377,(R u112 Z2366 112),Z3716,Z1377⟩⟩,⟨⟨Z431,Z1584,(R Z2694 u115 115),Z4068⟩,⟨(R (R Z840 u89 89) u113 113),Z1839,(R Z2906 u128 128),(R (R Z4147 u51 51) u115 115)⟩,⟨(R u71 Z1148 71),Z2203,Z3386,(R u71 Z1148 71)⟩,⟨Z1402,(R u112 Z2411 112),Z3801,Z1402⟩⟩,⟨⟨Z493,(R Z1638 u128 128),Z2759,Z4086⟩,⟨(R Z894 u66 66),(R u70 Z1950 70),(R u125 (R u121 Z3132 121) 125),Z4163⟩,⟨(R u57 Z1223 57),(R u112 Z2250 112),Z3547,(R u57 Z1223 57)⟩,⟨(R Z1451 u61 61),(R u112 Z2476 112),Z3862,(R Z1451 u61 61)⟩⟩,⟨⟨(R u6 Z642 6),Z1707,Z2794,Z4103⟩,⟨Z981,Z2011,(R (R Z3237 u59 59) u61 61),Z981⟩,⟨Z1312,(R Z2302 u61 61),Z3602,Z1312⟩,⟨Z1518,Z2557,Z4034,Z1518⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1561,Z2663,Z4056⟩,⟨(R u71 Z730 71),Z1777,(R Z2858 u115 115),(R (R Z4126 u51 51) u115 115)⟩,⟨(R u70 Z1100 70),(R Z2143 u58 58),Z3337,(R u70 Z1100 70)⟩,⟨(R u12 Z1383 12),(R u112 Z2371 112),Z3724,(R u12 Z1383 12)⟩⟩,⟨⟨Z440,Z1615,Z2707,Z4073⟩,⟨Z854,Z1860,(R Z2911 u128 128),Z4151⟩,⟨(R u71 Z1156 71),(R (R Z2222 u105 105) u123 123),Z3433,(R u71 Z1156 71)⟩,⟨Z1408,(R u112 Z2415 112),Z3823,Z1408⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u1 Z1649 1),Z2764,Z4090⟩,⟨Z903,(R u7 Z1965 7),(R u125 (R u121 Z3142 121) 125),Z4167⟩,⟨(R u57 Z1231 57),(R u112 Z2255 112),Z3566,(R u57 Z1231 57)⟩,⟨Z1482,(R (R u112 Z2484 112) u128 128),Z3873,Z1482⟩⟩,⟨⟨(R u70 Z661 70),Z1722,Z2801,Z4108⟩,⟨Z999,(R u112 Z2051 112),(R u64 Z3266 64),Z999⟩,⟨(R (R Z1320 u89 89) u122 122),Z2329,Z3635,(R (R Z1320 u89 89) u122 122)⟩,⟨Z1523,(R Z2565 u58 58),Z4038,Z1523⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
