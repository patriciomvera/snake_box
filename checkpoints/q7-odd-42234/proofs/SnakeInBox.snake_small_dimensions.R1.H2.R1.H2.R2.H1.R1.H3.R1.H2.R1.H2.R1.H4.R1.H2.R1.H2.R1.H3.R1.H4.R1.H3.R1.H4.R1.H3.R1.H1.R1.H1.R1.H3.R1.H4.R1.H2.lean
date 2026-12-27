import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2462271 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203907735759) (lf 286725) (lf 286725)) (node (lf 89464347826477860678582308) (lf 3424615) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866527) (lf 16711885013)) (node (node (lf 1302663) (lf 1121531562716496056) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 12483338298) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 69825364451415)) (node (node (lf 118209782210711) (lf 3195149) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608667668) (lf 13422362641) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 130307766132933)) (node (node (lf 6644080675) (lf 3178809) (lf 6644080675) (lf 6644080675)) (node (lf 94905178124558541550665754) (lf 119859250413626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14698602707) (lf 131407546245291))) (node (node (node (lf 73733) (lf 111225344864161882050265136) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 3375473) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 104576584825608357357961242)) (node (node (lf 1812111379) (lf 8389500989) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 16643981317) (lf 16040452263) (lf 16040452263)) (lf 57730333745221) (lf 17114587295)) (node (node (lf 32437673615379) (lf 3227925) (lf 32437673615379) (lf 32437673615379)) (node (lf 11437260579666835947542) (lf 16643981329) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906611405) (lf 1908841)) (node (node (lf 29139809902627) (lf 3490115) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064504365) (lf 138551887888456) (lf 33539064504365) (lf 33539064504365)) (lf 12544200349672429731860) (lf 68726792478765))) (node (node (node (lf 1630343) (lf 1007715) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 3506553) (lf 129204361715875) (lf 129204361715875)) (lf 46734143692867) (lf 999920078253801626)) (node (node (lf 29139004465171) (lf 140204310257855) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 12482723847) (lf 3691421747) (lf 3691421747)) (lf 128107668971721) (lf 14765719760)) (node (node (lf 981886983952621714) (lf 3326245) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653868811560468630) (lf 131952670539816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040714443) (lf 57731139051561)) (node (node (lf 99517413531813) (lf 3178833) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 136353804124246) (lf 139100906021037) (lf 139100906021037)) (lf 48934106488855) (lf 139104127639757))) (node (node (node (lf 1679493) (lf 16712130743) (lf 1679493) (lf 1679493)) (node (lf 7315234853) (lf 3211649) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 14832853149)) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 16107044871) (lf 12282388627) (lf 12282388627)) (lf 113813212455107) (lf 1053967672365564066)) (node (node (lf 2080595991) (lf 3244337) (lf 2080595991) (lf 2080595991)) (node (lf 16711622839) (lf 139650057355316) (lf 16711622839) (lf 16711622839)) (lf 16174948553) (lf 1117024664621449384)) (node (node (lf 56628540203047) (lf 3440987) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 15704342630) (lf 69823216672799) (lf 69823216672799)) (lf 1777753) (lf 62129856929895)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144046262788374734) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678565896) (lf 3359083) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12819341497) (lf 16711885013)) (node (node (lf 1695903) (lf 8389615723) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 14362001413) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 69825364418639)) (node (node (lf 14563844233) (lf 3326221) (lf 14563844233) (lf 14563844233)) (node (lf 846777897163571348) (lf 14362001425) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241755205) (lf 1062977070778040484)) (node (node (lf 6644129827) (lf 3440955) (lf 6644129827) (lf 6644129827)) (node (lf 105016045559979) (lf 131953878499386) (lf 105016045559979) (lf 105016045559979)) (lf 14698569875) (lf 1071986469458690250))) (node (node (node (lf 1122437) (lf 132507192074449) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 3359091) (lf 58827831877675) (lf 58827831877675)) (lf 6644392003) (lf 122610379350227)) (node (node (lf 3422740499) (lf 16980476124) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 17046683653) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 99135754527523827993837576) (lf 140202699579599)) (node (node (lf 10404368998033204142098) (lf 3227927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 17046683665) (lf 101717107859607) (lf 101717107859607)) (lf 7449747535) (lf 57731273498665)) (node (node (lf 55528357437477) (lf 3227975) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860061) (lf 125358553464916) (lf 68723570860061) (lf 68723570860061)) (lf 121510599237829) (lf 68727060930637))) (node (node (node (lf 13490266249) (lf 811059) (lf 13490266249) (lf 13490266249)) (node (lf 1053937981860438178) (lf 3375485) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412161093) (lf 51133398294605)) (node (node (lf 10182836931262867980292) (lf 140204243140798) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 14227767303) (lf 3959873587) (lf 3959873587)) (lf 8560226109437932765320) (lf 6778806339)) (node (node (lf 6241394717) (lf 3408169) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136297) (lf 100067638165556) (lf 66524279136297) (lf 66524279136297)) (lf 8781650092566125297862) (lf 66527500509225)) (node (node (lf 6641602578041397330052) (lf 3424597) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 14630568026) (lf 16980091061) (lf 16980091061)) (lf 12617996333166656897094) (lf 132507057823917))) (node (node (node (lf 918828892453732484) (lf 1144050661371592886) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 1105925) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 139103053766861)) (node (node (lf 47832446984211) (lf 3326211) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 16912449543) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 57731139018789)) (node (node (lf 6375858207) (lf 3375413) (lf 6375858207) (lf 6375858207)) (node (lf 12416622761) (lf 117659958689846) (lf 12416622761) (lf 12416622761)) (lf 6107603027) (lf 1925227)) (node (node (lf 100617059377319) (lf 3277151) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819325103) (lf 17046683750) (lf 12819325103) (lf 12819325103)) (lf 66526426865737) (lf 62129856897071)))) (node (node (node (node (lf 1204359) (lf 1144045712696787118) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 3539307) (lf 128104447402121) (lf 128104447402121)) (lf 104466222612656) (lf 16711885001)) (node (node (lf 139273) (lf 8523833435) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 15301640197) (lf 11879702699) (lf 11879702699)) (lf 963880284776317062) (lf 14967070935)) (node (node (lf 118759605059732) (lf 3260687) (lf 118759605059732) (lf 118759605059732)) (node (lf 1499191) (lf 15301640209) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 61029808365607)) (node (node (lf 12013838499) (lf 3277117) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276699) (lf 116561655005256) (lf 105015911276699) (lf 105015911276699)) (lf 51132995625029) (lf 1071985919098699946))) (node (node (node (lf 1105927) (lf 132507057856689) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 3506547) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161584323) (lf 121510733439131)) (node (node (lf 82814444134824463330082835) (lf 139104060407996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702697) (lf 1105937) (lf 11879702697) (lf 11879702697)) (lf 128106595147973) (lf 14967087313)) (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 102265856147496) (lf 105015642742935) (lf 105015642742935)) (lf 7449731143) (lf 66527500755017)) (node (node (lf 88255274378863047984037892) (lf 3457353) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658900734477227884572) (lf 136353669906516) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 990910679573217476) (lf 110016824881924623630434348))) (node (node (node (lf 630801) (lf 2023635) (lf 630801) (lf 630801)) (node (lf 3288703019) (lf 3473789) (lf 3288703019) (lf 3288703019)) (lf 97926090784102505085681668) (lf 68725718605853)) (node (node (lf 14295408787) (lf 8523849841) (lf 14295408787) (lf 14295408787)) (node (lf 3959840787) (lf 14630469639) (lf 3959840787) (lf 3959840787)) (lf 1663051) (lf 6913024035)) (node (node (lf 10537361557) (lf 3162411) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974313) (lf 117659824472116) (lf 101717107974313) (lf 101717107974313)) (lf 114912858317001) (lf 136904835899593)) (node (node (lf 8412526040113757855876) (lf 3359063) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971869) (lf 138553095848026) (lf 139100905971869) (lf 139100905971869)) (lf 12617996332616565440534) (lf 139104127590573))) (node (node (node (lf 253959) (lf 8120901689) (lf 253959) (lf 253959)) (node (lf 12685025453) (lf 1187845) (lf 12685025453) (lf 12685025453)) (lf 8412670172896167501956) (lf 14832803997)) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 33538661834789) (lf 11274616849) (lf 33538661834789) (lf 33538661834789)) (lf 129207314800843) (lf 13134550210374361710628)) (node (node (lf 14966579355) (lf 3506485) (lf 14966579355) (lf 14966579355)) (node (lf 16711622825) (lf 128655075131446) (lf 16711622825) (lf 16711622825)) (lf 5839151171) (lf 59930565173291)) (node (node (lf 819750800968704134) (lf 3375461) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819292319) (lf 139653681234026) (lf 12819292319) (lf 12819292319)) (lf 14564384981) (lf 69826438324303)))) (node (node (node (node (lf 1597587) (lf 7584211025) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 3342701) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12752191664) (lf 51133398278171)) (node (node (lf 1450129) (lf 8255135803) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 15704342533) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 14967038159)) (node (node (lf 1269787) (lf 3490067) (lf 1269787) (lf 1269787)) (node (lf 34638307680279) (lf 15704342545) (lf 34638307680279) (lf 34638307680279)) (lf 14832771277) (lf 108202919607636519910162470)) (node (node (lf 15235080355) (lf 3309887) (lf 15235080355) (lf 15235080355)) (node (lf 855787295844155546) (lf 13422608456) (lf 855787295844155546) (lf 855787295844155546)) (lf 51133264076821) (lf 68726792478821))) (node (node (node (lf 581639) (lf 1085498367919587504) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 3408249) (lf 102815948431523) (lf 102815948431523)) (lf 15235342531) (lf 120410684874907)) (node (node (lf 10403111059) (lf 8523604031) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 12080021511) (lf 16174686381) (lf 16174686381)) (lf 119311039013061) (lf 122060556402896)) (node (node (lf 120409073901723) (lf 3522851) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925158) (lf 119858042454056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966989007) (lf 62129454227529)) (node (node (lf 125905424130211) (lf 3195211) (lf 125905424130211) (lf 125905424130211)) (node (lf 16980091067) (lf 125358687682646) (lf 16980091067) (lf 16980091067)) (lf 990910679573102740) (lf 132507057873069))) (node (node (node (lf 1417361) (lf 1728691) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 3408255) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 12839492372788972978204)) (node (node (lf 12147990677) (lf 211114689233008) (lf 12147990677) (lf 12147990677)) (node (lf 12148170915) (lf 835591) (lf 12148170915) (lf 12148170915)) (lf 58829979607107) (lf 15369789635)) (node (node (lf 14832345237) (lf 3326251) (lf 14832345237) (lf 14832345237)) (node (lf 1515703) (lf 128654940913716) (lf 1515703) (lf 1515703)) (lf 16174948559) (lf 136905372803241)) (node (node (lf 30239724216359) (lf 3490135) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148511) (lf 131956697071716) (lf 34638576148511) (lf 34638576148511)) (lf 9076798002144061571222) (lf 9298240007368015970476))) (node (node (node (lf 9961593105864873607174) (lf 136904835801273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 12080021509) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 139103053717661)) (node (node (lf 14429708439) (lf 3178761) (lf 14429708439) (lf 14429708439)) (node (lf 11363464596172608782372) (lf 12214255633) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173398221003) (lf 128108474425541)) (node (node (lf 999903581552459926) (lf 3424567) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638710399019) (lf 139650191573046) (lf 34638710399019) (lf 34638710399019)) (lf 14430150867) (lf 109412288176133265261609034)) (node (node (lf 57727112241189) (lf 3506533) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309487) (lf 138555109113976) (lf 105015911309487) (lf 105015911309487)) (lf 136903762043081) (lf 110621361578709332567638062))))) (node (node (node (node (node (lf 548869) (lf 140203907735727) (lf 548869) (lf 548869)) (node (lf 89464347790445215167578120) (lf 3457383) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551833775) (lf 1777877)) (node (node (lf 1433735) (lf 1121531562716496056) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 13422862408) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 52232909938719)) (node (node (lf 7896026205551422750854) (lf 3244301) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996995733) (lf 13422960712) (lf 103915996995733) (lf 103915996995733)) (lf 7315497035) (lf 130307766132901)) (node (node (lf 2886000675) (lf 3211577) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124558541550600218) (lf 125356808634426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14430134467) (lf 130307900137643))) (node (node (node (lf 172037) (lf 132507192107241) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 3441009) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 104576584825608357357895706)) (node (node (lf 3422724115) (lf 8389369917) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 16644087928) (lf 16040583343) (lf 16040583343)) (lf 48933166948361) (lf 140202699612375)) (node (node (lf 50031738740763) (lf 3277077) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 16644186232) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8707854109071898132676) (lf 62129454243941)) (node (node (lf 55528088969251) (lf 3195205) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504349) (lf 139651399532616) (lf 33539064504349) (lf 33539064504349)) (lf 12544182333624451366932) (lf 68727060930661))) (node (node (node (lf 1122313) (lf 1007699) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 3539321) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 990912328639266970)) (node (node (lf 46731190509587) (lf 140203773386943) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959857203) (lf 12483354682) (lf 3959857203) (lf 3959857203)) (lf 128107132035209) (lf 1859683)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 136350717116456) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 66528037642313)) (node (node (lf 125905692598437) (lf 3342673) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 138552827412566) (lf 139100906021021) (lf 139100906021021)) (lf 52232641470535) (lf 139104127639725))) (node (node (node (lf 1417373) (lf 17114783959) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 3244417) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 121510733455565)) (node (node (lf 1237015) (lf 3227907) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 16107233392) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 1876069)) (node (node (lf 6375596059) (lf 3326257) (lf 6375596059) (lf 6375596059)) (node (lf 12416622761) (lf 102266795671606) (lf 12416622761) (lf 12416622761)) (lf 8855378520966094717072) (lf 1080992018976014504)) (node (node (lf 88858040197222780681601030) (lf 3490139) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11732696719070832476190) (lf 16107044966) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 48934106603593) (lf 69826572574827)))) (node (node (node (node (lf 1204357) (lf 1144046262788374702) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 3391851) (lf 101716168335525) (lf 101716168335525)) (lf 12819341489) (lf 16711885001)) (node (node (lf 1695919) (lf 8389615707) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 14362386518) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 69825364418591)) (node (node (lf 14564139157) (lf 3162383) (lf 14564139157) (lf 14564139157)) (node (lf 828761849185206420) (lf 14362484822) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315497029) (lf 1044961022799544484)) (node (node (lf 87650737709102135901454371) (lf 3506491) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105016045559963) (lf 136351925076026) (lf 105016045559963) (lf 105016045559963)) (lf 1744981) (lf 1071986469458690218))) (node (node (node (lf 1220741) (lf 132507192074417) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 3391859) (lf 58827831894059) (lf 58827831894059)) (lf 97322144410151951708749891) (lf 122610379350219)) (node (node (lf 5570224147) (lf 16980476092) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 17046741118) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 99135754527527676485877768) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3277079) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669463) (lf 17046839422) (lf 135802102669463) (lf 135802102669463)) (lf 5302214727) (lf 66528037642343)) (node (node (lf 55528894308389) (lf 3342663) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 14227914836) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237781) (lf 68726792429645))) (node (node (node (lf 7379454313395251101828) (lf 679987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944579064430763) (lf 3391869) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505183301) (lf 68725718605909)) (node (node (lf 10182981046450943836164) (lf 140203706269886) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405347) (lf 14228185172) (lf 3691405347) (lf 3691405347)) (lf 8560262138234951729288) (lf 6778806307)) (node (node (lf 4093878293) (lf 3424553) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 102266661453876) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 136905372803301)) (node (node (lf 8412490009117514285188) (lf 3473749) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 128657491050586) (lf 16980091053) (lf 16980091053)) (lf 12617996333166656897046) (lf 139104396091597))) (node (node (node (lf 253969) (lf 2039929) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 1089543) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 139103053766813)) (node (node (lf 47832447049751) (lf 3350935) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286643) (lf 16912539772) (lf 33538930286643) (lf 33538930286643)) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 86441664369572614550798358) (lf 3391797) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614280873) (lf 119858981978166) (lf 136901614280873) (lf 136901614280873)) (lf 5704933443) (lf 61030211084363)) (node (node (lf 100617059360931) (lf 3318163) (lf 100617059360931) (lf 100617059360931)) (node (lf 12819325087) (lf 131957099724906) (lf 12819325087) (lf 12819325087)) (lf 14564384981) (lf 69826438324327)))) (node (node (node (node (lf 1335431) (lf 1974385) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 3178861) (lf 128104984289445) (lf 128104984289445)) (lf 104466222612656) (lf 1794139)) (node (node (lf 401425) (lf 8523833403) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 15301910628) (lf 11879702695) (lf 11879702695)) (lf 963883583378350214) (lf 14967070927)) (node (node (lf 972878684649324680) (lf 3293455) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 31339772796951) (lf 15302008932) (lf 31339772796951) (lf 31339772796951)) (lf 14832738507) (lf 56631493189671)) (node (node (lf 15235063971) (lf 3162431) (lf 15235063971) (lf 15235063971)) (node (lf 105015911211163) (lf 117661166649416) (lf 105015911211163) (lf 105015911211163)) (lf 51132995624981) (lf 1941613))) (node (node (node (lf 73735) (lf 132507057660081) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 3539315) (lf 96218878664867) (lf 96218878664867)) (lf 15235326147) (lf 121510733373595)) (node (node (lf 10134659219) (lf 2089087) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 1187975) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035271) (lf 14967054545)) (node (node (lf 120409073885339) (lf 3490079) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 109962437656616) (lf 135802505322663) (lf 135802505322663)) (lf 7449862223) (lf 66527500754985)) (node (node (lf 88255274414894044026257412) (lf 3490121) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685107381) (lf 138552693194836) (lf 12685107381) (lf 12685107381)) (lf 990910679573217428) (lf 132507057873125))) (node (node (node (lf 368669) (lf 2023603) (lf 368669) (lf 368669)) (node (lf 3020251173) (lf 3539325) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 68725718556749)) (node (node (lf 99516339626131) (lf 8523817073) (lf 99516339626131) (lf 99516339626131)) (node (lf 92484965266054652776169490) (lf 14630838362) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 50033081294923) (lf 7181459523)) (node (node (lf 12684861595) (lf 3195179) (lf 12684861595) (lf 12684861595)) (node (lf 12416639157) (lf 119858847760436) (lf 12416639157) (lf 12416639157)) (lf 14027448525) (lf 136904835899561)) (node (node (lf 1368103) (lf 3408215) (lf 1368103) (lf 1368103)) (node (lf 9298010295745849426076) (lf 139652607492186) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122609976533143) (lf 9298240007368016167116))) (node (node (node (lf 385031) (lf 1693419987324829752) (lf 385031) (lf 385031)) (node (lf 15906250925) (lf 1089553) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 16980353229)) (node (node (lf 12282159251) (lf 3514795) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834773) (lf 11275477032) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 13134568224772871192612)) (node (node (lf 12819095703) (lf 3522869) (lf 12819095703) (lf 12819095703)) (node (lf 2039993) (lf 131953610063926) (lf 2039993) (lf 2039993)) (lf 5839151123) (lf 59930564976683)) (node (node (lf 819750800901554310) (lf 3391845) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17114325175) (lf 136355548954736) (lf 17114325175) (lf 17114325175)) (lf 14564384969) (lf 69826438324271)))) (node (node (node (node (lf 1597603) (lf 7584210993) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 3244399) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12617973936) (lf 52232909905995)) (node (node (lf 1712273) (lf 2072701) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 15704563818) (lf 12819226795) (lf 12819226795)) (lf 48933166964805) (lf 17114587351)) (node (node (lf 32437673631771) (lf 3522835) (lf 32437673631771) (lf 32437673631771)) (node (lf 30239992635415) (lf 15704662122) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 13208337187768711561254)) (node (node (lf 15235113123) (lf 3350935) (lf 15235113123) (lf 15235113123)) (node (lf 846779546229620890) (lf 128656283091016) (lf 846779546229620890) (lf 846779546229620890)) (lf 48933972254741) (lf 59930565189709))) (node (node (node (lf 1122439) (lf 1085498367919390896) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 3424633) (lf 129204227498147) (lf 129204227498147)) (lf 14161633475) (lf 999920078253867210)) (node (node (lf 12013756563) (lf 14093884496544365527102) (lf 12013756563) (lf 12013756563)) (node (lf 16174686377) (lf 12080701492) (lf 16174686377) (lf 16174686377)) (lf 128107132035269) (lf 14899970264)) (node (node (lf 120409073868947) (lf 3178789) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 125355600674856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040730831) (lf 62129454227497)) (node (node (lf 99517413499043) (lf 3244363) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 14362132566) (lf 103916399665325) (lf 103916399665325)) (lf 1761367) (lf 139104127639781))) (node (node (node (lf 1679505) (lf 135255098540210) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 3441023) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 14832853205)) (node (node (lf 14295474325) (lf 3162371) (lf 14295474325) (lf 14295474325)) (node (lf 12148170899) (lf 1106022) (lf 12148170899) (lf 12148170899)) (lf 12175256455500821782594) (lf 15369789603)) (node (node (lf 14832607389) (lf 3506477) (lf 14832607389) (lf 14832607389)) (node (lf 16711622839) (lf 131953475846196) (lf 16711622839) (lf 16711622839)) (lf 14027432137) (lf 132506789159081)) (node (node (lf 56628003282983) (lf 3539287) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216705591) (lf 136354743648356) (lf 69823216705591) (lf 69823216705591)) (lf 9076770979996205891734) (lf 9298226494919463764140))) (node (node (node (lf 1302673) (lf 136905708339416) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 12080685108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 9298154428528259072156)) (node (node (lf 14429905047) (lf 3211529) (lf 14429905047) (lf 14429905047)) (node (lf 11363464596172608782356) (lf 12215001142) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173263995074) (lf 128108474425509)) (node (node (lf 1335331) (lf 3473719) (lf 1335331) (lf 1335331)) (node (lf 33539064487979) (lf 109963645616186) (lf 33539064487979) (lf 33539064487979)) (lf 14698586323) (lf 109412288176133265261609002)) (node (node (lf 31338833174537) (lf 3539301) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015911309471) (lf 139654620758136) (lf 105015911309471) (lf 105015911309471)) (lf 14564384969) (lf 140203907735787))))) (node (node (node (node (node (lf 286739) (lf 140203773485263) (lf 286739) (lf 286739)) (node (lf 89464347826474012186542088) (lf 3506535) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833759) (lf 136903762026697)) (node (node (lf 1695879) (lf 136904768684216) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 14227767301) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 69825364451407)) (node (node (lf 12416376981) (lf 3260685) (lf 12416376981) (lf 12416376981)) (node (lf 103915996881045) (lf 14227767313) (lf 103915996881045) (lf 103915996881045)) (lf 5436448837) (lf 128108474179749)) (node (node (lf 3422871587) (lf 3359035) (lf 3422871587) (lf 3422871587)) (node (lf 94905178115550791936065562) (lf 12483084346) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14430134419) (lf 131407411962027))) (node (node (node (lf 303109) (lf 132507192107217) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 3457393) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 104576584816600607743361050)) (node (node (lf 5570207763) (lf 14020088513050138345532) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 16912449541) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485877828) (lf 140202699612367)) (node (node (lf 50031738707987) (lf 3162391) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 16912449553) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 66527500755045)) (node (node (lf 55528894275619) (lf 3342661) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860085) (lf 117661971955796) (lf 68723570860085) (lf 68723570860085)) (lf 12544200348022960848916) (lf 62129722662989))) (node (node (node (lf 9740061023700435124228) (lf 1007667) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 3187075) (lf 129205167022243) (lf 129205167022243)) (lf 46734412128323) (lf 999919527894007962)) (node (node (lf 46732801122323) (lf 140204243271902) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 13422362631) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769540) (lf 6913040483)) (node (node (lf 1946378261) (lf 3309863) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813353) (lf 138549740404776) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 66528037642281)) (node (node (lf 125906229469349) (lf 3375445) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 139652339056726) (lf 12685058221) (lf 12685058221)) (lf 52232641470487) (lf 139104396091621))) (node (node (node (lf 1679517) (lf 17114783927) (lf 1679517) (lf 1679517)) (node (lf 90673421238059478307651620) (lf 3309953) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377215173) (lf 139103053766869)) (node (node (lf 30238650327059) (lf 3260675) (lf 30238650327059) (lf 30238650327059)) (node (lf 12550824083) (lf 16643981319) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 59930162520133)) (node (node (lf 4228112407) (lf 3277107) (lf 4228112407) (lf 4228112407)) (node (lf 1515701) (lf 109963377180726) (lf 1515701) (lf 1515701)) (lf 1728595) (lf 1117020815994978472)) (node (node (lf 96218610196643) (lf 3277149) (lf 96218610196643) (lf 96218610196643)) (node (lf 11732696719070564040734) (lf 16643981414) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 66526426882133) (lf 69826572574823)))) (node (node (node (node (lf 1335429) (lf 1080995317913600174) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 3441003) (lf 128104984289447) (lf 128104984289447)) (lf 12819308721) (lf 1777865)) (node (node (lf 927837191354318982) (lf 8389615675) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 14630469637) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 12913148743045081579550)) (node (node (lf 101165137297544) (lf 3211535) (lf 101165137297544) (lf 101165137297544)) (node (lf 846776247694688404) (lf 14630469649) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315628109) (lf 1062975421309026468)) (node (node (lf 11208532131) (lf 3522875) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 138550948364346) (lf 103916399583387) (lf 103916399583387)) (lf 48933972369477) (lf 1071986469458493610))) (node (node (node (lf 1351813) (lf 132507191877809) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 3424627) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 122610379350171)) (node (node (lf 3422773267) (lf 16980345020) (lf 3422773267) (lf 3422773267)) (node (lf 11879702701) (lf 139271) (lf 11879702701) (lf 11879702701)) (lf 99135754527527676485861384) (lf 9371950412022486253726)) (node (node (lf 120407194837147) (lf 3162395) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 98967321215016) (lf 105015642841255) (lf 105015642841255)) (lf 6375989323) (lf 62129454243913)) (node (node (lf 55528894341157) (lf 3375433) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810909) (lf 128657088397396) (lf 68723570810909) (lf 68723570810909)) (lf 119311307415701) (lf 68726792429613))) (node (node (node (lf 237585) (lf 1666398938913718322) (lf 237585) (lf 237585)) (node (lf 1053944579064422562) (lf 3416479) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042054213) (lf 51133398294557)) (node (node (lf 10537312403) (lf 1148553160883421374) (lf 10537312403) (lf 10537312403)) (node (lf 3691405331) (lf 14362001415) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769480) (lf 7181492323)) (node (node (lf 6241361941) (lf 3457321) (lf 6241361941) (lf 6241361941)) (node (lf 1405189058262908968) (lf 109963242962996) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 12396576851988690042896) (lf 132506789388489)) (node (node (lf 8412526037914533249156) (lf 3490133) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091037) (lf 131956025983066) (lf 16980091037) (lf 16980091037)) (lf 12617969311018801217558) (lf 139104396091565))) (node (node (node (lf 385041) (lf 8121032793) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 1106053) (lf 15906218155) (lf 15906218155)) (lf 8412670170696942895236) (lf 14832804045)) (node (node (lf 10256632915856606773254) (lf 3416479) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339638579237) (lf 17046683655) (lf 31339638579237) (lf 31339638579237)) (lf 120410416439491) (lf 13134568226422340206660)) (node (node (lf 10671579287) (lf 3424565) (lf 10671579287) (lf 10671579287)) (node (lf 16711622837) (lf 125356540198966) (lf 16711622837) (lf 16711622837)) (lf 5704933395) (lf 61030211084331)) (node (node (lf 783718705347707014) (lf 3342687) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 17114325179) (lf 136355146301546) (lf 17114325179) (lf 17114325179)) (lf 119311441764553) (lf 61030076833871)))) (node (node (node (node (lf 1597575) (lf 7584211053) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 3244397) (lf 128105521160357) (lf 128105521160357)) (lf 12752224440) (lf 67626341212251)) (node (node (lf 663569) (lf 8255266907) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 835589) (lf 12819243183) (lf 12819243183)) (lf 963883583311200390) (lf 17114587355)) (node (node (lf 118759605059720) (lf 3326223) (lf 118759605059720) (lf 118759605059720)) (node (lf 34638441930775) (lf 835601) (lf 34638441930775) (lf 34638441930775)) (lf 15906480331) (lf 13208364209916567371846)) (node (node (lf 11476983971) (lf 3244351) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844221098) (lf 119860189937736) (lf 855787295844221098) (lf 855787295844221098)) (lf 46734814781461) (lf 62129722712165))) (node (node (node (lf 188423) (lf 132506789224625) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 3252619) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 122610245066907)) (node (node (lf 10403094675) (lf 8523735135) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 11274616839) (lf 16174686383) (lf 16174686383)) (lf 128107668906183) (lf 14832836817)) (node (node (lf 102815008776339) (lf 3359011) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505322647) (lf 116559507521576) (lf 135802505322647) (lf 135802505322647)) (lf 14027448523) (lf 57731273269289)) (node (node (lf 95119098552483) (lf 3539273) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685107373) (lf 139652204838996) (lf 12685107373) (lf 12685107373)) (lf 972894631594852500) (lf 139104396091627))) (node (node (node (lf 9887797121271134814212) (lf 1859795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 3359103) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 68725718556701)) (node (node (lf 117108525670547) (lf 8389599345) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 15301640199) (lf 12282405043) (lf 12282405043)) (lf 58829979623499) (lf 7181459491)) (node (node (lf 14832345243) (lf 3244331) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297269) (lf 125356405981236) (lf 136901614297269) (lf 136901614297269)) (lf 14027448521) (lf 128108474212521)) (node (node (lf 30239321546787) (lf 3424599) (lf 30239321546787) (lf 30239321546787)) (node (lf 1564735) (lf 15301656676) (lf 1564735) (lf 1564735)) (lf 9076798002144061571270) (lf 9298240007368016167084))) (node (node (node (lf 385055) (lf 136905775456473) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 1187973) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 16980353181)) (node (node (lf 14429642899) (lf 3547567) (lf 14429642899) (lf 14429642899)) (node (lf 29140480991253) (lf 12080021521) (lf 29140480991253) (lf 29140480991253)) (lf 981897982156300482) (lf 13134568226422339960868)) (node (node (lf 14966579351) (lf 3359031) (lf 14966579351) (lf 14966579351)) (node (lf 16711622825) (lf 136351656640566) (lf 16711622825) (lf 16711622825)) (lf 6107586627) (lf 61030076801067)) (node (node (lf 1384489) (lf 3424613) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 138554572243056) (lf 17114325167) (lf 17114325167)) (lf 16711885015) (lf 69826438291535)))) (node (node (node (node (lf 873787397950718084) (lf 7584194665) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 3285391) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 52232909905947)) (node (node (lf 1204243) (lf 8389615725) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 16107044869) (lf 16040452267) (lf 16040452267)) (lf 48933166964745) (lf 14967038111)) (node (node (lf 32437539397651) (lf 3178773) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 16107044881) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 13208364209916567142438)) (node (node (lf 8338730055520019054755) (lf 3547567) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855786745484361882) (lf 131954818023496) (lf 855786745484361882) (lf 855786745484361882)) (lf 51132995510293) (lf 59930565189677))) (node (node (node (lf 1237127) (lf 1085498367650955440) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 3449251) (lf 129205167038635) (lf 129205167038635)) (lf 8338874188302428700867) (lf 8191345281055680184474)) (node (node (lf 7748434236364146507923) (lf 140204310388959) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 12214255623) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 14899970256)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076626847213796245654) (lf 11275124776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13893198023) (lf 66527500738633)) (node (node (lf 125905692565667) (lf 3293515) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665309) (lf 128657222615126) (lf 103916399665309) (lf 103916399665309)) (lf 48934106587207) (lf 130307900350669))) (node (node (node (lf 1286277) (lf 17114800375) (lf 1286277) (lf 1286277)) (node (lf 7315267629) (lf 3473791) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 14832853197)) (node (node (lf 14295670933) (lf 3187075) (lf 14295670933) (lf 14295670933)) (node (lf 12550856883) (lf 15704342535) (lf 12550856883) (lf 12550856883)) (lf 12175328513094859710530) (lf 15772442819)) (node (node (lf 990895282651873428) (lf 3178801) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12416639145) (lf 136351522422836) (lf 12416639145) (lf 12416639145)) (lf 132505178579145) (lf 136904835670185)) (node (node (lf 56628540153895) (lf 3359067) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216705583) (lf 138553766936676) (lf 69823216705583) (lf 69823216705583)) (lf 9076798002144061472918) (lf 9298240007367613317292))) (node (node (node (lf 1433745) (lf 136905708339384) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 12214255621) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 1826911)) (node (node (lf 100615985488019) (lf 3293449) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 12482723857) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398212802) (lf 130307497681093)) (node (node (lf 2617548835) (lf 3506487) (lf 2617548835) (lf 2617548835)) (node (lf 34638576115755) (lf 116560715481146) (lf 34638576115755) (lf 34638576115755)) (lf 14295916739) (lf 109412288176132714901618730)) (node (node (lf 31338833158153) (lf 3359079) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551866551) (lf 139654889193596) (lf 140200551866551) (lf 140200551866551)) (lf 16711885015) (lf 132507192090831))))) (node (node (node (node (node (lf 548883) (lf 140203773485231) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582280) (lf 3539303) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371806279240076607646) (lf 14564368585)) (node (node (lf 1433759) (lf 8523849851) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 14228168788) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 69825364451359)) (node (node (lf 14563860629) (lf 3293453) (lf 14563860629) (lf 14563860629)) (node (lf 846777897163571364) (lf 14228267092) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241787981) (lf 1062977070778040516)) (node (node (lf 3422904355) (lf 3391803) (lf 3422904355) (lf 3422904355)) (node (lf 94905178124557991190806554) (lf 128655343566906) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14698569923) (lf 131407411765419))) (node (node (node (lf 565253) (lf 132507192107185) (lf 565253) (lf 565253)) (node (lf 32438747504683) (lf 3482023) (lf 32438747504683) (lf 32438747504683)) (lf 5033746499) (lf 104576584825607806998102042)) (node (node (lf 1812127763) (lf 139104127525053) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 16912523388) (lf 1450033) (lf 1450033)) (lf 99135754491495030974873608) (lf 140202699612319)) (node (node (lf 10404224882845128286226) (lf 3211543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 16912621692) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6376005711) (lf 57731273498697)) (node (node (lf 29140078370853) (lf 3211591) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860077) (lf 119860995244116) (lf 68723570860077) (lf 68723570860077)) (lf 12544200349672429617172) (lf 62129722662957))) (node (node (node (lf 9740205138888510980100) (lf 811091) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199746654370) (lf 3219847) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042021443) (lf 1810525)) (node (node (lf 46732801187861) (lf 140204243271870) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 13422878792) (lf 3557187603) (lf 3557187603)) (lf 7969930299079227113608) (lf 7181475939)) (node (node (lf 6241361947) (lf 3375401) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136309) (lf 139649252048936) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 62129453998121)) (node (node (lf 125906229502117) (lf 3391829) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 125358956118106) (lf 12685058205) (lf 12685058205)) (lf 47834326425623) (lf 132507057823949))) (node (node (node (lf 1679533) (lf 16577650871) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 3342721) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 121510733455517)) (node (node (lf 47830836371475) (lf 3293443) (lf 47830836371475) (lf 47830836371475)) (node (lf 6863008549520194945170) (lf 16644104312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410282221763) (lf 59930162520101)) (node (node (lf 6375596055) (lf 3309875) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 116560447045686) (lf 16711622837) (lf 16711622837)) (lf 5839167571) (lf 1117024664621220008)) (node (node (lf 100616656707747) (lf 3342685) (lf 100616656707747) (lf 100616656707747)) (node (lf 12819325111) (lf 16912449638) (lf 12819325111) (lf 12819325111)) (lf 66526426882121) (lf 62129856897103)))) (node (node (node (node (lf 1597573) (lf 1144046262788145326) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 3457387) (lf 128105521160359) (lf 128105521160359)) (lf 12685090993) (lf 2040025)) (node (node (lf 1187857) (lf 8523833451) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 14630821978) (lf 7449600047) (lf 7449600047)) (lf 927851487757353094) (lf 12913288357382577569822)) (node (node (lf 118757323341960) (lf 3244303) (lf 118757323341960) (lf 118757323341960)) (node (lf 846777897163456660) (lf 14630920282) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 11476967587) (lf 3178813) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276715) (lf 139650460008506) (lf 105015911276715) (lf 105015911276715)) (lf 48933972369429) (lf 1062978719843958954))) (node (node (node (lf 1613957) (lf 132507057856721) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 3473779) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 121510733439179)) (node (node (lf 5570256915) (lf 139104060407996) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849709) (lf 1187847) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614661) (lf 14967087321)) (node (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 100066832859176) (lf 105015642841239) (lf 105015642841239)) (lf 6375989319) (lf 62129454243881)) (node (node (lf 88253503491431971867082756) (lf 3408201) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11658617006051033448476) (lf 131955623329876) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510330671253) (lf 110016382146554406048989228))) (node (node (node (lf 368657) (lf 2023651) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 3441021) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 68725718605901)) (node (node (lf 12147925139) (lf 8523849849) (lf 12147925139) (lf 12147925139)) (node (lf 3959840803) (lf 14362402902) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 6241624093) (lf 3522857) (lf 6241624093) (lf 6241624093)) (node (lf 12416639157) (lf 116560312827956) (lf 12416639157) (lf 12416639157)) (lf 12396716465226540220432) (lf 132506789388457)) (node (node (lf 8412526040113556504708) (lf 3539285) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 136354072559706) (lf 139100905971885) (lf 139100905971885)) (lf 12617996333166656798742) (lf 139104127590605))) (node (node (node (lf 647185) (lf 8121032761) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 139269) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 16980353237)) (node (node (lf 10256777031044682629126) (lf 3449251) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339638579221) (lf 17046757502) (lf 31339638579221) (lf 31339638579221)) (lf 129206509461699) (lf 13134568226422340206628)) (node (node (lf 12819095707) (lf 3473717) (lf 12819095707) (lf 12819095707)) (node (lf 1515689) (lf 12214648886) (lf 1515689) (lf 1515689)) (lf 6107619411) (lf 59930565173323)) (node (node (lf 819747502366670982) (lf 3514795) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12819292335) (lf 138554169589866) (lf 12819292335) (lf 12819292335)) (lf 136903762043093) (lf 61030076833839)))) (node (node (node (node (lf 1335443) (lf 62129856946257) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 3309933) (lf 128104984289417) (lf 128104984289417)) (lf 12752224432) (lf 51133398278219)) (node (node (lf 1187977) (lf 8255266875) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 1089638) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 14967070879)) (node (node (lf 118759605043336) (lf 3391763) (lf 118759605043336) (lf 118759605043336)) (node (lf 31339772698647) (lf 1187942) (lf 31339772698647) (lf 31339772698647)) (lf 14027432133) (lf 13208364209916567371814)) (node (node (lf 12013854883) (lf 3277119) (lf 12013854883) (lf 12013854883)) (node (lf 855787295844221082) (lf 125357748158536) (lf 855787295844221082) (lf 855787295844221082)) (lf 51133264076869) (lf 68727060930667))) (node (node (node (lf 319495) (lf 1085498367919587536) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 3375481) (lf 129204361732267) (lf 129204361732267)) (lf 14161600707) (lf 122610245001371)) (node (node (lf 14161191059) (lf 8523735103) (lf 14161191059) (lf 14161191059)) (node (lf 11879686313) (lf 11275395112) (lf 11879686313) (lf 11879686313)) (lf 128106595147913) (lf 122060556402896)) (node (node (lf 120407194820755) (lf 3391779) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 117659019165736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027448519) (lf 66528037642341)) (node (node (lf 99517145063587) (lf 3162443) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685107357) (lf 119861129461846) (lf 12685107357) (lf 12685107357)) (lf 990909030104334484) (lf 132507057873101))) (node (node (node (lf 1286289) (lf 1859763) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 3383707) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 12839352759550854397980)) (node (node (lf 117110136283283) (lf 211114689265776) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 15301927012) (lf 12550840499) (lf 12550840499)) (lf 58829979639883) (lf 15772459235)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (node (lf 12416639145) (lf 12080431156) (lf 12416639145) (lf 12416639145)) (lf 132505178595529) (lf 136905372803273)) (node (node (lf 56627600613411) (lf 3473751) (lf 56627600613411) (lf 56627600613411)) (node (lf 34638576148527) (lf 128658162139236) (lf 34638576148527) (lf 34638576148527)) (lf 8191327264458147414166) (lf 8855504637150434525356))) (node (node (node (lf 647199) (lf 136905775456441) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 11275378728) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 139103053717709)) (node (node (lf 12282224791) (lf 3383707) (lf 12282224791) (lf 12282224791)) (node (lf 31339638464533) (lf 12080783412) (lf 31339638464533) (lf 31339638464533)) (lf 1053955576194228418) (lf 130307766132963)) (node (node (lf 14966841503) (lf 3408183) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 138550679928886) (lf 1531963) (lf 1531963)) (lf 6107586579) (lf 58830516477995)) (node (node (lf 31338833174565) (lf 3457381) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325151) (lf 139654083887216) (lf 17114325151) (lf 17114325151)) (lf 1777879) (lf 69826438291503)))) (node (node (node (node (lf 1089541) (lf 7584194641) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 3309935) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 104576584825608357357961290)) (node (node (lf 1543675923) (lf 8389501021) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 16107217008) (lf 12819226791) (lf 12819226791)) (lf 48933703852101) (lf 17114587343)) (node (node (lf 50031738724379) (lf 3195157) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947558) (lf 16107315312) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906480325) (lf 13208364209366475784230)) (node (node (lf 1351717) (lf 3457347) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 136352864600136) (lf 1548349) (lf 1548349)) (lf 12544200349672429731908) (lf 68726792478797))) (node (node (node (lf 1368199) (lf 1085497268139327664) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 3473785) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 999920078253867162)) (node (node (lf 1220629) (lf 140204310388927) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 12214919222) (lf 1466419) (lf 1466419)) (lf 128106595131529) (lf 14899937488)) (node (node (lf 981871590655615122) (lf 3309861) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361651826838) (lf 128654135607336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14966972619) (lf 66527500738601)) (node (node (lf 125906229436579) (lf 3342667) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 131955757547606) (lf 139100906021045) (lf 139100906021045)) (lf 52232775721031) (lf 130307900350637))) (node (node (node (lf 1417349) (lf 16712130775) (lf 1417349) (lf 1417349)) (node (lf 4094009381) (lf 3178881) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 16980353243)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 15704580202) (lf 12282388643) (lf 12282388643)) (lf 12175328519692063703115) (lf 15772442787)) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 138550545711156) (lf 136901614297257) (lf 136901614297257)) (lf 16174948557) (lf 1117024664621449416)) (node (node (lf 56628540137507) (lf 3391835) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216705567) (lf 139653278580836) (lf 69823216705567) (lf 69823216705567)) (lf 9076798001593970114710) (lf 1957999))) (node (node (node (lf 1695889) (lf 136905708208312) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 12214902838) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 52232909938767)) (node (node (lf 118209782145171) (lf 3178765) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464594523139899412) (lf 12483436602) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 125909316706469)) (node (node (lf 2885984291) (lf 3522871) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14295916691) (lf 131407546245323)) (node (node (lf 89462576903014139050622984) (lf 3408231) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866543) (lf 14564368585) (lf 132507192090799))))))
set_option maxRecDepth 524288 in
private def p2462271 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x378647f80549bbf026c04c87210e6e37326eec67d1175376e4398725162d376639e8dd7889a1bb26eacccd0dd930d66e58b0291bb237461a4dd3946e23dc4e88b171ba311f42e44dcf9b8e2bea6e6c83f163d372e3988b169b932bec5958dc787e610626e2c099114a233c1cf83a51656105c1f68afe9b8721cc6e0c343083536fe22686ed1b7b332c2cf4dbb845208b4310861f023e049426c84d5185d26de52289b69b7310bc288846e86530634194830a9b6f15ec31f4cff9b6a33543e58cfe9b6b22b445586791a2936ce3628be49a6f157c69b4cd5879a33526d8c51b0a2e1c1a6d7c357067136ae6d58dad8ce61f3c4544dab9a02369a6d4c6750d75369e45488ab0cea33526d2c8c511920fdc6374da38a4201a433a87da9b4314742344d9f8bea2ee26cec51d08dd1d1e3a38b4116661cb459e47479b3a1d1c39a8be29b3b2e743978b989b2f364c3e787d11b2d366e5418735152d36666c987cd0f96365e62080691b2b0f344564d93915222ac1e58c409b2336445cc87411679364639387291665363e0b98416988319ac6204a09914a292447b8a0914521de430d884c9b1b20042ab883c9b170fcc4644d8986de04526c3c60d0d7d36161e483089b0721542da4cf18be233c262fcc5f10e5360634c86b69aff037430181109afb11643854d7b8bca34126bcc1e5043d35de0f3833c9aeb216419d49b1944e26c26b9c699091617726b8c8f3148135be13a80689adb27c43f28d6b91ee295445d4d698e421d4465a4d6791ee27f438d49d5947a27526b2cc430b91358e52b89d099e70db46794d61991227c265aca95196a2a424cbc911143a265a6afc84f038a1d3c3844d5d8f9a356e1e788aa9ab31b343958d5788fa1c526aac6d710b5354e2b285de9aa30d8c6734d4f86c6338a6a6c2d707660c1a6a5c3631a930aec208491593da23ae03c88eb1229351e1d283809a8b27f452b89ac9a87215c3c54d1d8b0234726a0c42d091d34fe09d839c9a7b1f1c034494f879222b247ac8f5129d252e51e894a9a7727c43784d39999a321265ac027004a32d269bc7c7107d34563e58d1499d721941f98cea9a6b304c4b64d3398262722698c7e51a5f1b1438a4d2d88fa34ae362871a9a531b143f287230e2d34361f38d0c9a4f345c4a44d25853e0232691c98f076134861b3887e92d729344b54d1f8be6176268ec6910bb1346e2b0875b057620f268cc9af1a2f29344f94d158f9a01a2689c7eb0e3d28ee33684610b6123be4778a3a925b29144964d1185ba0ee41cb4d0f8f461c8c6414d0d85ba0cea685cc570e35341601380231a09342640085591075341e23380689a0b159c2d1494d91e22532681c8630d362322680c7d100d133a64318ce899ff19dc4544cfd949a292a67dc5f510f533e62f7887e99ef0d5443f4cf590be33ce2fa887e99e315e42ed4cef87da306a676c8ed13fd33ae16a834f067533a62bc85eb0d361762673c2bb0831329e653820499cb0efc4554ce38576106a66dc57b19b533861cf841a99bf13cc3224cdd8cea01a266dc65b0c7d25ce47a897299b30aec1104cd786e221f266ac3cb00d1334e2d18cd191e62732667c6f1199b168c665c9f7144e272a664c9cd12e327bc4b84cc7949a271a662cc4b12dd330e2fa885f10f533061b181c5043532fe52b8a54997b322451b4cbb98c221ca65cc6a30bbd32de23d8714996b1b143784cb39362289c51f4cb190c232ba4a1ca35128532be1ad887c995b23dc4c24cab91ee28dc4394ca9804a008c17e4ca7929a23c451f8872936723cc4d94ca58f7622aa651c5f910f5328624085c90a661c5264fc36710f926a651a89a8993b1b344264c9b8ade19fc24085c8993317cc34d86be992f21cc62f896a992b0f2420d4c9385aa21841aa833c99230f244554c8f85860e9417c4c8d8d9e15c44264c8b85820d140ee82fd0e3625a4644ca5713f9321e28e8068990b11343784c838d8a1bba640c85d18ff183c43f45ad88ce16b418683c718fb0f140344c7b912a15a44264c658a26319213fc27f045d31e638587090a3e1f240344c778e161c2428f846898df15146374c75848a1e42639c6c70f2a1dea638ca57141131be151808c98db1b1c3be4c6b847e0e72634c9fd14ae251a633c8511191319628a88a898c720044624c6193e6317e5268a3898bb03ac0748c1898b70c7c38b8c5992f6315e5138a0298ab02fc2d04c53833e1c32628c0bf05f9313e1cb81770c7d313609d863e989723c44fb4c4983ba0c7a623c5cb0b42310e62189d0988b0e5c42988c6988723dc4e24c2d801206b46164c418cd201a261fc3c3183d30f63c5879104f214540344c3b983e22aa486c85d1191240648688e180aa23844804c398fc21c5a61bc8dd018a30d646d800898671b74279878e9863031c617c009185b015446d8a4511fd30ae00489c1148a236a614ca5712e9309e39b86ee984b21744624c2390ba231a610c8f708fa27f438a4c1f8f861f040344c1d89e21a9431d4c1b85ae0ecc1cb4c1983be078460bc00900f2237c523890c982b243403c4c1391de293a608ca2914ae28da607c433085e1e22606c0fb0bb5302e06b85b4981306dc1854c0781ba16d2602cb570e562d6a601cbab0e562eba600cb650bce2da25ffcbff17b62f943918bf297ff2ffc5ea872b17b12ffe392873717c5) (ReplayFast.packedGroup 6 0x2c9c4678b230c0238c267cc85f19f139663ef8793107537ee3628dfa9caf25cc17c4e5585ae0e5a729c0dd022d394647a82089c9f19bc4794e4d8fc2392e36687149c930b741ca4e47873e39163c988aa9c870f544634e0788e6381a71ec0bf1c79390606b830c9c7f03ec6784e3d887e16d252ac1ab190523ce479869b14a938ee0d586f08f0b1e141ce4e39901e1e2271bc7930dd938d60ee871694ab23cc3578a55164638c642f8e2f86e621fa716c2c119db0774426871719da28aa4bcca3d12f138a652d8a01947a2802710c1ab05f233146424a55965623cc3488b0f11222c1c2b486af1c4219f43238e2915ee38b457d82c11c5e28dc47b89dd1452295430f884d09a22c5c36186c50d9a2c4c58d87bb11561e241dc87df15fe0f6c45d4e2f960e388459588f30d222c3c2b488911c522bdc3578e2d15f60d1c160810b0bd22c0c71788d3163e38c43ad874d162e2bcc58986c5035638ce4268a2911ee25a44f882fd0b361bc2718c09b013201fc03e883f107a1ed44084e2f8136025c39084cd0ba62c5c6c4873315e5042e04d809910e61c844698b1f107e229c3e2841b16260dbc0854e2d812e38ae07d8359022938a671080991c4f0f24712c3650835388e04c834319293886479805b00ae1a4433d4e1f8686373a70dcb1318862c5a709c9d3149a28aa621c56708fa11342e48c430b3d23ce35788f29be720fc3e28b170e4a2c4a479cb07161637cc59188f30cfa191c7094e19919e2c9a709c5e50ace026c04b8115021e0dbc1a180bf15e638144e289c711ee23b44e88a390b9221cc23987210e92384a6f9c09711e60dcc08a4d659aca3812623c1ab060123ce0718b071616159c33e86470136025c4798b230bca172c62389d1017e23dc4e28a37022e167c1a1843f10e61c842678c3491e72c1c323867d1c322bdc04b805714ea23cc079836101c2045a479c0e3160e2c2c2b3809b012e01ec559805b14ea2bec08182c1003202cc08b834306ea2bcc6f9897d11e627642e585d10bc611cc58184cd0ea211bc2634e19812e386470d8b231c3b0db408b4e1b81c62c2c2b3809b012e17942e589d111ee271451b859f087e045c1a1836910e62bcc3908749099e2c0a70cc0e3161601ec55980bf0166040c67b8b230bca311a67bc86119ed311e2b38c469c2f358c51b4e158e9221ca709c4cd160535c64ec8d7110e5384647b89d10b95383e1cf82f89c1b191c3258b0f1c171a5435e4e098ace167a703c7df0e2937362c4813c93ef1f7c46248f180b22c6c36385e1017e180c5838e070bfa18445858b030ace11342d189cb11e227dc3798c850e423732703cb1b00b2180c58380bf0d8e178459185f70c1a2c2c58185670e7a113469c4e058ace1682701cd57162d380651c887291ff015426d89b711fd37fe63086ee9823213460888729bfb197c4564df789ee191265cc863197137be3f587149bcb3334379405980b2377e3078b229a6734cc4524dc98c161d8a6e1c8a51827304c4fa410b8e7e2bca02cc5e1021623b44ff8a3900b11c6623e871a80b3067c58d80590e322bcc3638dc30686376a6e1c099012e086411181d30e4221cc20d83c915ee373c5958b1713e71fac38b4719813206ac39f8af70792370a02cc19f16361b1c371805b00b22c9c3ed89f315e6377c04d8099012e21cc1a188d504322c7c0e98719107527ce04c873f10e60d0c1a488cf1b911c663ef8717162d042e38c8af3021606ac1b28af68897112c37645ab8ae22372085c10b1bca16ec38c8af303562bdc0cf809700f62acc06e830b021a0b6c16a81028217379438c8af303562bdc51589c7033e2c6c2f08b07021637dc2268df082172c6c515871915e606ac57b85ab1bca27cc5918b070d8e159c6f7819f1bfa042c5934dfd960e1b1c3cc8dd91be31834581410b82160d4c1868df115f537964f985ab0e322c2c6f28b0716462c6c36386e30be62c0c6ec87651b9937ee0ee871a9bf315ac2b68c2e9bcf1b1c3cd844f0dd916ae38c8af303562bdc51589f3138e067c6f383670b5617f458545ab8bc22c6c6fb8b070c0a2c0c3a08b1b0d8e1bb43c98799164e22a433285ab161e0c2c2b78dee9bef1b1c2b38def0b4637d605f830a9b9b026c04c87930f2a37326f5c47d162d379e6f58de69be70c8c0ee8b169be30efc57f8897059221326f7c2bf05ae213444b8afe8e331c6458b4de38d8e1e5439b86ec91bf291c46f4901920201e238cca2b13e6067c58d86c70dc6016c02c8719163e1f5c3ca87230dda378c59188d5164e22ac45483c9077219bc32f8af715fe2c1c58782c318f5378e21f8de3160637ae2268601160d378e04d8099012e01fc03e8ab30bf21d7410e822309920d7c6f14de985820c8238cc19f16361b1c2f0809b0132025c03f807d1bd21c643c987990dd620ec41f8b270fbe20443ac875b164622ac4548deb0432074c38b89fd11ee28dc4398dcf1bdb0f2457b4dcf81320d1c6e74deb96462c0c4e38de90d8e17841a18873146e23dc4fe871508fa2c2c2f886470bc22c1c2cf85690cbe2c3a6f4c7250e4e2c8c6f3c61116051c664f9819f16361b1c376843f0e322c0c2268603160d37962f58b0a8e33178404d8099012e01fc03e8ab30eb620f410e84c904461f7c0e9847306861c644fe88f7146e21cc591835f0bf2378e0f9801b0929)) (q (ReplayFast.packedGroup 6 0x2ebc46988d117622ecc1b883b91dc622b466e82730835300e02484cc893f3c1c15d849f1756300c7828bb11dbe2e42783c49f0e422c1c5438bab1e0a2e447838edf1762300c2b0883f082e0edc3ea4edf893e1c8476f4f0797563c145c8849f0e422ea43928bb11dbf0dc476f4f05893e1c845838a870e5a1cc43938baf17622ea415d83711d7a104c42783b7076a01a43ea8db1107d283e5138a0e9e07012408b496d947a25b2780c681174d282e5268a0a9dff08d41524efd82e20e5a77dc56f17493be62af86bc9def1edc3dc80689deb08f41ca490b921601e2510c4e50f11127e1b7849f17622c1c5438ef5176623545104ef58772104c15b8ec49de709b41244eb588fa3ad2725c47d1c953bc633e88ca851f0a3c146831e9ddf053417d490780aa27ac4834eed8d023b062b785c89d73056435c449f86e2127c510cce7175d27f641c851b1079127e1b88eeb17663bb424f837110ba21f224fc3711dd62ecc7608ba51d722e443a9875917522eac5d78eed08fa1b147758bb30f46217446388c90fbe39d438a89fd14ae288424f8821054e106224fc67d08fa127c6e586951d6d3b061b8885f1d820dc47758bb31a063bb64688bb49dd70ee420a4eb986de3ae2774c6c51751237e46f80089a87350c1ca4ee7876e1052772c0bf05f53b1666e88ac9347291c4d14eb9950e012475c8ec49dc70ee44554ee18eba3b7e30888849d73183408b8eb908293b563ae8ed49dbb02d40a880e09db7063c0e74ed9809204320cbc197032a0e5276bc049099d3ae60598eb89dab18444404ed384d20e52768c1df0da21c5a4cbc7e70fd201e44cb83e29d9f09141ca45d790a2175a766c4590e0d3b2e0e28d4c9d93158441f4ec789121752441c85f11053b16024860d02293b0e0248d889d6b3ad438a4ec1975e3afe3ac887c9d7b1d4c43e4ebb91a22eca441c75d0bf2220a75cc3b3076e038275bc56f174d3ad642385cc9d67158441e4eb188c61c1a69ec39d072a054c61e47d58f9234f23e9c7d300ce1f52757c2c907b60e02756c06500c61f5a755c57b0cca22b46db833f8c7609e40a98c6500d10cde19f8853066d3aa633c867700d133763398cdc9d4f217443d4ea587e203dc19d4c7798ee3a8e017870a9b7f1b146df4ea1949a15a474fca2b10993a763668c5a9d3706e43844d199a3212a274cc1dd1cca1c5267dc74b19f5349601f8d249d2f200c1ff88c69d2b0acc401883c9d2700ac01785b49d2310144644e8f90be1d6467d4e8d8d36271a745c2c305822d8a63dc44d18f61bb46258a2e9d130ee44564e878d56232273cc1ab1cf22952742cae701193a0e42e886317813a0631f8641087613da73fc6c50d8e2f8273ec1530c8539ee6938204921729144854e79998a0be273bc42f09ed39d638a8d610dd939ce01581571a29384e4268e130b9139c6015802f0b6d39be03c80ed122228744954e6d85860be2735c59f1cd3332c3784e6787fa0d02732cc59063d398e1d28e5b949e22924e4ca3d1391393e16e885a93eb28f44fa4e3b8d8a1ca471d4e1b9c362c2a718c6cd0fd638d2711c30d15ed25fe4ce897e9c371ddc04d8e198bee1afa701c0bb027937ce16a885a9bd71b143d18dd69ba7197c02b4dcf88fa372e2e487151b8b315c4eb4cab85ce216a02bc0570eee323604d86be98bf11cc2e44a25944e2892557c8630ba929c616d885a939b15e42ea405780ae17dc5854971939a25c417d49c790c62312085c7c511a62c7a047cc5f138d016e3ca89d080af377c587877700ae016c323810b0d0219fc5958603011e19ea501c74d107d274636386ee863b0c7438e408f93a2232c462886515f62c5c047897599561cac58f408f94060f542f08aaf011e29c41f68aff11320b244398a39146e293452b8a2b12ea323461ac32118ba0c7a4e8cb070ade178430689d114070d0c6e78e2315ed27465818dcb10d621cc51c8a3f146e29345138a57138e280c4e88e050b3e02fc21f844d162630d46e2490f921e01e26e2cb03012e01f403f8b17101a11f43dd86d70b9a1c1c38680e30ece08540864c358fbe261470148f388fa1732085cb0f0ade23cc5958c35119e2c9c30685e11606374c0854c3591e62cac2f0809b0132191c1a18e190cde2c1c3068b0311a62c7c20d88a7079220fc57b834b15e61d3c70d48f380ae016c6f58dc511e619ec2ff8c3491e732ac4798b1e9bd70d0c6e78af71c46015c02d86030cf53716587856f0bc221cc51b8a5713a217246f58df09957026c04c87211be5292e655897491ef218c2ec48f38e562c5a476c3fd118d1dde7278b271cb638c458588f30cfa191c7318b2311aa2c7c32d8b0f0ade222c3bb8dc511ee23b41ac8afa91db222c2b788ed149537161a1809b013228dc524836515ee37143c9883f10761c843fd88731636179c3cc8b030e9a2c4a525c9dd14521884426811905820b2457b8cef15fd23b647689858ff62c5c3668b1a91db0d0c04d8099107a20ec3908793130a2c0c2f38873147223b41b28a4b1b8a2bda4c2c74d162e1b145894777911619f404d80990832106c1ea88c307da0fcc1cf883b15fe2bec3c982c9114a292447b898513ba28a41bf861f109a08943bb84d10d861e4458d4e639cb623cc730c85d1cbf0dcc72ec60110fd396e71888f300fe01ec32d86ac9c6323cc34d8b2b1c9e) (ReplayFast.packedGroup 6 0x18247bbc36110fd3dd63f58b569ee704946174f719242240a7b7caab16562fc46d3cf610cf219dc60f8da6961f2c3c00a801100262772229c453001226927b6c97f063d3dae3628b569ed30b0c4cf4f67931a31c46dd877a9ecb238c4974f63912622645e94f61915222b41e68c1e9ebf0b7c0f64f5d98ca10f428f851d1151121601c852b090a00244d54f5b889e167a7acc8e313753d5e362899e9eab1b145e44f538b4227244f04f518ade172a7a7cf4f06920d2c5a44f4f965a0d1c5974f4d912622445c04f4b85920c7a7a4c2370f193d1e35486ab00293d1629c854309993d0e1228d3c9e83037c79fc3c706113cf642885af085e190a79dcb710f322db279ccbdf0e7e2d1a79bc7d500d2119c3864f35853a0a840ce4f33848a3bdc3c54f319dee1e22797c08b0a7e1e4455882469e5b22344448b869e57010401e85da9e53150c24a4f27911622245e549f38d9a27ca78ecf1d1e4b2fc43cc8bde9e472fc45fb8be91e431f843bc4f1f82e204f278ecbf11e322f7a478c8f116253c6e73f87990dd93c6636386ec9a6334c45f5879917b13a8e0168ea29bf72f7c5a38be91bf62de278bc02d00560c2a78ac6df05b2216a770c88d110e2e3a76dc57d0dba216a74fc17502051d1639d874517b539e6184830f05b2072a025c097009534c63cb87a317ad3446005800d05cd310e5b68ac316912bbe2da81590b612bae16d857f10b52b9e07f833a95c7222c4468b8095bf09fc1398adb84ce1e2a56bc42f08b62b2a569c06502792b3e016802b061d171e4cf871b0b8e0c8a565c78915621f72563c70d154f063c5534ac38356323a55fc30b061209d40e54abb8af613cc275862b08d616c255bc4f308792ace302875111012ac63c4826d0f212a9e13481c8951f303c36b846709ea1e22536c1a9190529a63948e7894af178c6214a4d8e4634c200eca9f003928f65458a3c946b2a1c51a4a3394fe28ca518caa7146128be5518a2e945b2aac5164a29953628a2513ca83144d287653d8a1c93df2a5c4f749eb952627aa4f1ca7713c5277e54089de93bb2a3c4ee4a4787ce3442046ca750119276653a89d8937b29cc4de403b805200ea018ca6b0061266e00f899a948b00b476d404b8052012a010c091004101160488044804300cc010404580660112046ca6d0119005600a808c8027004c04640118022023200ecae3003928f6567801c946b2b2c00e4a33957e0072518caeb003928be573801c945b2bbc00e4a2995be0072513cac70039287655d801c93df2b6c00e49eb95ae00724f1cab70039277e561801c93bb2b4c00e49d9956600724decab10039020e041801c8103020400e40418082007201fc03f003900ee01d801c806300c400e499b94d20072042c085003900f601e801c80ab266c02a4009933600224b1c99b12c525664cd89589283266c4a0407993d601e2473c9eb11cd26e64f589bc91fb27ac47e4905943a2412474ca1d11d1239650e88e491c728d4471493d946a24f2494ca351251248651a89209343291c4dc4953948e254a48fca47123d264e522899292a329144a84925948a249249bca3d126d267e5268e9e831729340c540b1949a02c24ceca4d13bd261e5268986926b295c49a491394ae244a4c6ca5713b9245e4ce8916922326744884967933a263248dc9ef123505ae4f7816a921327bc484496593de278a4adc9ef13b110ae513842a909b28cc42649399462213249bca2d109924d6514884c926728bc426442b933e10aa48dc9a108550b4e4b282d29233259c169426592b609920c5c9370315245e49c818a922724d40c5416b926605aa058c9170161244648d80b0921324640584079922601e2482c91100f1015648480549207240c02a48e9920a0152004c8e90011239e473800891cb239400448e391c6002263ac6df18e928264448a089b77225c6dd4c7b8d8e31ea2d6c02f0b59265e3f289969c431d047104e758d8a39d26dfc7271b7d317601a8c5c983300dc60c4deb8e5a37aa6d2c0411b49236e01288da86530b7c1944d598fc23562689c6cd1a253a961ba8ee099af1d4c66b4a5586b23a922a6c72914a903be01a80ee8557024c15540cb8046032a154c093055106ce01281b2835f00940d741b1804a06c2076c03501d9078e01b81e2890700e4241448580721212229c02708a511460138450808f02542a640218042011a022c0210089153e04a854e8193008c0644edb84d23b6a765c3671a9936861b18eca9a8301046a04d9d805e36826c5c8651b15158e0178d9c892b010424a449180821242249c0410925123e020848e88db00bc236404b8076012a15ec09b0ac5038601580e084ff026415e425184a209fa637c04118dd07c601f81f0820700f40814469805e11a20e8c02d03a107be01f81ee83e700fc0f941ed807e07b2237c02f08dd11ae017846a88e300bc23841cf805a073a0e5c02d0395073601681cc839300b40e44edd80563b7273bc5111ced36e60178db89dbf1d4c44048db8d8a1b3c36880090362236c522893a893f2c1c543849f07da2ed476f8f1517660ee445688ab0cea345278ac8cf17623c4e1b88f118eb23c3e30788849e1b13c431d4f0b8aa2131a64ec3b91bf928ae5268a2b19393afe1b88ebe9e1313c43c44f078a8e14e441e4f05907214ec41f4edf893e0fb45da8b07150e))) (q (q (ReplayFast.packedGroup 6 0xf041e1851f00d144862a5867d0d6d447e3d98836a23b1584266511b885a125288cc5610d81445e2b78936a22b27fc38b5113872e09ac1ce511185821c8c362854d03ba27c46448c290e2e0c8c18f8165132d443e1438183045d443672a839b05363bca885c1c50e11016e36390ad00b544264fa896d220f1bbc882c84905f1440e1fe8394a203140422850ff889a15a487ed0ad0dd943ee0e287bf0f7a0c1c185815700d130b60d28c2ca1f31b2c162899e86ab0d5419c50f79b4a1752664c2fb1992168287ac3651a990a2e190828b064543ce2b884750b99341e2d985b502b6341a63ecf4118f930e63668c38a1e31c0c3828522a1df004c00a803ca1db055c1e950eb82b60f4a874c19f191d36062ac8d80a1cf1b1454b50e585fa331481b50e38abe1b02870ccd5005200ac53f90df86b2045a86ec2b9082d436e2b48620a1b30ae441d50d78bca3f5286ac17f04a608c2869c737167543460c081b0a19f060c10050cd882a0a4c865c27104fd40e681c8fd4a0f7159c062859920f543263678be4a18f049408f80ca9f6b0d647da50c58b46430e6688938a183159c59a50bf8a6a0af285ec57b0cb616ca85dc73b00b5245648a868ca1730e7c73650b78cea22b285ac6bb0d8214e415e405b8356016a859ccc90b4542c630587770ea221ec4278ea31b5619d46ca50959ec219d484a50af8d3a1a647e750ad989624ca855c1ab0409386e04d8e1b0d7934063e78d00a1533fac0d58b10a14f0d6420a50a58c0619bc35d50a3a1122f2c54d8d96a14311242525089a112323636b87bb005a00bc38647778eee323284fc02b005e2a1c33785b88eef026c3bb86c0a13b19bc84dc5790b65426623382bca12f17dc71550959ec230ec1e58cdca12715a416180c5024a2422848c66f1159423e01c80350b990a0647c80208413082410282810555423632f86910d75422e2a586c0a0230b0c1d19010a11332941e68daaa10f1e54376508599aa22b2841c6490b3d02ae2f380aaa08f255c0539046a10317fc32d857b203941fe38a88470b9141f62328706a0f703b42e5507983ba3d2a83bc6d103ae1c5a83ac42f20e714442354d838c0a1d442328d830e1541c623e84a4a0df1b4c471506d88ea417a835c0bf0b6d41a604f80ee85070a0c10350678d9e2fa2813c189204d317e2b38c5ea0cb144432150638e121c343a88468a0c311942da505f8ae2172282ec86116dd3ec654a8fb0a0b7159c2e449a7934e120a82cc53d09ed413e827863aa0af1ecc38350558e1a414e553878e9c7f219c71f505197da1b1c5ed504f82e2190a777c2c31ddd35d643380fb1aea3e9a826c3a305f5412e3dd88ae9ddf0e8c7775049886a14f4247504784620e1a822c1a105f9410e1ef83dd182941063d68a6c9f170b247c54af795ee004400a8013143940fe3998be8a07b0d6481dc0fb10ce0cea81cc161014e04a281bc6c50e521bc232bc65711d2279281ac01313c540ce0098a2e9ee33dc40654f1b8ed23c6a814c5f1205102ae2e785c9015603b2818c0bf05fd40be04f85730b9540b63a58cb0a0570ae420c4f7f9efe2fb2814c86701f60cec678833705be0b842d8842d007d409e3b88230a04b2b247bc8abca04711943874fa990ce3ea2810c0fb0225407e5d8857b0b65407623285b0a03739b47cb9019834230ba80bc573014e172a80ac45f0b61404e4b58ee50b65404606382fea01f15b406285a0a01b315c4994e218d8a3882805c5310b9140263d58c2e9fff242c7ff8c149d57199445488ad0af63aac19f50078d8e2d62802cb5b0fca2d5a801c8ad11561f446205001889a12a27ffcde1088a237a7fec6cb0d92237a7fdc6d70e113fe60ca82469fef3f7c60f8d929feb159c5e24ff392e238127f8c93513e21bba7f7cc4b0ddd3fb617b8c849fd7024404982089fd336cc4cf4285850a0a341004fe7884a267a222c56b088a167a7d3c8671f4d3f962cf86c3087e1c327f1c44d0de93f863638bbc9fbf19ac6ca4ca390be328a7eec37319e93f6e2fe8f769fb315ac36989369faf1b7c11d878a9fab159c2e54fd38ace24da7e8c2c30746031c17d4fcf802a004401f4fcd8dae1efc3864fcb8fd62f9a7e3c1ab0de93aae1e68cd518ca147c3218fc70b6d0cfe45688a9067e18fa73ec665115a22a413c857b1ce23aac73e87bb0f9e01a40a981570c8616dc7e4c53f1ced39f633288ad115209e42bd8e711d5639f40ab806918ca190c7e3c0b51e3d39f613c857b0cca39c42d985b70c0a147c2358069085e39f27e2c73316ad3f0e3688c169f830d2c7cbc2c31f2d3efe17e8595908e16543784fbd8342069c6fc4fbb998a0bf27dcc56b0ada23727dbc74119093ed607d81109f6715dc47147b18f62015450c418b845a062a606c86718193ec658a8ad912013ebe3998bd49c7b06ac71e4fad8e922e5a71ecd1712d61bc471e82fc9f5702fc2da4fa98af217c47d3c0fb0bb13e9643389cc9f471b4c7d0c575133d3e7e0ed81d7182d3e762f885b09f371f1441b4f9981f60cea7cbc3a1034e0be27cac5770aea048c60b4f938d9a373a7c8c74b0e113e3e1ed8c489f1b0dcc4424f8b87b60c827c4c6cd17c93e1e2be845f08793e165eb86cd17a93e0e5eb87eb17a93e061ef83dd12013dfe3f58be49efb2a8c5918da717d93dee3628be89eef21847bb4f7990c2) (ReplayFast.packedGroup 6 0x46943eb83f507ee20140464acf85ce2a4c007800d00164534517832d003a45a454388d31556462475182bf00be018416a82dd1b1628748ce8a810d361a7c34a86a121ce2a2c04689dd22c617944038899127224d454d87d713de33444f88a370f2a22a48cd8c8305ee21ca173c00f001a002c8c4885714ea00bc016870b21122a6c17389ef0d9a46848c68a270eaa29da173c00f001a002c8a68a2f065a00748b48a8711a62aac8c48ea3057e29fc17388ad0cbe27742b48895234a3444567836313de469e8d189e2a34b45bc8c4800d001e002c8a68a2f065a007417388d31556214c464869f0d42023414b8416a2df003c006800b229a28bc196801d11a62aac429916f118d468e3f086cd19d94636007800d00164534517832d003a45a454388d31556462415f82dd1b162a0434d88971516458c2f2899f1472003c006800b229a28bc75191a314fe463443951a3801a003c005914d145e3a8c16a8a1d069621ca8d0c00f001a002c8a68a2f065a00748b48a870bd2234c55591891d460afc36691a113fe315c51f8873231a28cc16e8d8b15021a6c44b8a8b22c6267a8d0c00f001a002c8a68a2f065a00744698aab14ea356451e85f722ad467e14b827ea33b214c68888c6a2d345a48c4519b801e003400586470cbe27748ccc5690b41465e1b78a76a32b00ac014860d021d464e2f28e048a0f14142838e08a323053c0a58e04a31f462417388aaa31b0c448c4800f001a002c8a68a2f06860d1c53d82e7159d45be8c48d1105ce45bc567518b947a1a8c4ee5189801e0034005832d003a4534517918791aa28c285fc6bb0d7a183485f518590a60fb48c1c695119146060f483ef066d45e62da8a34a2e7090c3c5516390b200bc015800f001a002c2b7856713ba28d433285b69d47003c006800b229a28bc42b87211d4645e45494e718992289a196c32d1ce22aac8b78803100202341fb9162a2df214c46383651a2139c6007800d00164534517916d10b245bc7388a8722e6003c006800b229a28bc19682bf129e22a44568a1d0f261f143da82e715262a6c1ab89e322fb1cfc8be516fa2e6003c006800b229a28bc8b7832d06860afc4678a310cde197c54389dd0ad2460c54d91810f8a2a4c3638935146e45e44395183865a1ed48c0c8ab06b20b9a8b9c00f001a002c4478887112628a451889df0f6a3b8a8b7c00f001a002c8a68a2f10b200bc01580290bc216d4543916b8bd217945138a3d0ac2131c08790098ba61afa372ccc7133e1b942cf432d801e0034005914d145e4024555916d001a003c005832d146a45a6017802b10b219bc2db5009a2d2214c8b5432da2d2214c1968aab201234444638827083134461f683f31a2140261968aab201222ac17383f322c540268c08857005e00b43868a93065a2aac8b7800d0016003c8b48a1d229a28bc02f805d146240241a5834714ee28cc15d82dd07e60f4c2095009a2e6003c006800b229a28bc15f8a7314d600a400f802d10e628e451f8d1712d6315c17c82fb035606940d680c5018e29dc15d91710eb6086454189ef03a61134362871b0dda11dc8045181865a2aac006800b001e45a450e839f115628c41d289df21c30fb420a432da2e6003c006800b229a28bc8b48a1d057e215c53a802f00c200b44678a31065a278c1a591810e1a22ac549839f05ce06ac17c831112d628e443985e121c14606007800d0016453451782bf0f261ed454d888f22fa45fe3e28a92a2fb0d2c0d586c70dde27c44fd8c4b126a25cc51f82fd0b1e21ca196c00f001a002c8a68a2f119e28c48b99169143a215c02f8029005a0aec8b8875b04321d3c54189ef03a62a4c2f4844d0d8a0cb44398a39147e345c62b86ed13e61c5c3c98a290fbe1e2c7718299048d0cb6007800d00164534517834714660cb420c5171805200b48b85173801e0034005914d145e215c014802d0e423a8c549873f22e545ee2b084cea2f31c9454b517782ee05c41cc516ba2c645ac8ba808d1d2e100c68851758d3e318a8b5c02b005245aa8b1c85322c545be01580290bc2045a8b4d1691556003c006800b229a28bc8b78acea2e729dc8b8c2bb044545be1e4916d919e28c28b4d1690d36214c46488c5100620041fb808ca2d3214c015802922d223244628803100202348b5c173021945a616a802b0052002c74f810ca2cf200c400808ca2cb15bc51a89dd0cb616da8b1c8c711924586401880122bf1a84046515d8d921b2c46e50e583564392859c44d190a0bf442390b292e325c42d3515b8bfa45661ba887ea2af214c42c869b21ed408601580292041455636486cb185d45361b9914c9c431d2c7108a92a2a7214c43f4e1d805600a43078e1ca2a3183c690514f88fa39328a6c85318fd452e0d58e6aa29311f474c514787da23228a2c8d100393886007800d00161d643ab89ef13c638845415143a01e06b40d29141818e44fe2278447185d44f63668dcaa27714fc32142e7801a002c1e483b905cd44e624785dea13717ac84d49d1835a274289bc7bf0f7a01a289ac1dd0d9e0c8c07488e2a2670374184513180ca018c3ed512f8b9a371438d4d459a8a12aa896c4370a6e1252895c47f0902305a894c3cf07a201a2643c8ab11520f3c1e88c869adf22ac454870902b635ba893c9ff0e3544964bf884ca24739f433288ad1152)) (q (ReplayFast.packedGroup 6 0x1cfc53b836f22e10756006800b001e467450e834711260f6c1648a7314d600ac014801f06420c7c071810d232a043c1b78a830bc217dc4f18a8b1b3607540ec856701d603a44398a39146e267c65f8d6311a62a7c7fe88bb0b9214c423a8c169ffb29cc535800f001a007c00586810d12277460a865f1ffa45fc454509f8016003c0068a350c06427a8c3c8d3003945e63628e12a1ef183c710c3731d3d3876540806114fe388453d90f71c3a2a8a87bc061119e2aaa710caab001e00340058e211d0f233c5174e218c1e3a1c1648373074a00bc015800f001a002c44290f71c4228d42da916f90a221fa87bcaab001e003400591449d3f00ac01481169d0f00ac0148343068e2a8c046c60f022d0186743808d00c13a4e18584090619396e49b8e5a9ce3108426d4061801600340078a7f00c23a1c8b18a2f231e231c42888631ce227bc5458e9f1d2621cc51b8d630cfa003c006800b0d2a27742b790f6a29b25fc19150f79ba24532046c3f507ee1a7c0464e8780c229fc0158029001e00340058e87143a0b0446583d507ee3a8c61288c5138e28bc5458103231e39c44f78e9310e628dc61490f7063d459646a801ca2c70dcc6404ea390a22312743c2e7005600b4185830d0812232a030c2e7005600b40308a7b06ca0c2a1d7cc2906450cb64748991075d0186007800d001601841fb832d147a218c7434e71801e0034005884f1ce227ba688c6a70c751bde38a871d0d9e3172196c061065a003c006800b1a2228bc1fb87df0d422324427885113de39c47498ea30dee28d2751ca7f068e21cc51f8c571da228dc6b1815f1d4600ac014860d150611f42e6871d01c643de0ee919702193a8e1a38873146e358c6148a39198e0b045398a6b005600a400f86bb0c8e403c08780e3051644ac2e64e93805e00ac007800d001617842f291789ce300bc01687210e4a1c2c5494d1187ee217462dc6a11191016e39d805a8def180c749432d80c21bdc1968a7587ee232237bc565005e00ac007800d0016218c545856722c90cb6007800d00161a9c355916280c329fc196808b10060a741fa8807052e0a8468886f7001e018427b8c5b14e9356643188c898b71594017802b001e00340058d59146a3a4c35785b68def2a6c75190f7001e002c00689ef003a00a40168c5b109e39c437b821d13c645a639791a29ce33a8c87b800f001600344f7801d005e00b4387872122de003c006800b11aa39c45184c5b801e002c00689ef15363a8c87b801d00be00bc030802d18b622f48b4802f001e0034005802d0e161c84738916fa2de2a8a738c7210d9a463c8d1899f14ee28e43aa887323362a0a62dc00f001600344f78a9b1d4643dc00e802f00c200b446488630e1612543908c5b057a1d548d34d1194fe0cb4401829d07ea0a5c150800f100e2a6c00686e11a223a8c87b8e709d470b9c007800d0016222444b8a31234a277a738ca93001e002c00689ef003a29fc3918029005a468c53b836f04313446007800b001a007417385651a22216a6acc00f001a002c2b4856723153446007800d0016217445e8ea3145d0cb653f805f001a023440085470a8a150429d880503e609241968a7518b7003c006800b003a27bc6888a9b0fbe0b9c02f806121ee461c3ec91a51502225c62d4d11805e00a4007800d00161c843968e7098b7003c005800d13de1b3400e87df005e00b462d88c9109e2174431870b145e2a2c68887551506267c4ff8d5898b71f7c007800d00160f5445f8c5b14ee335c517918f109a267c4bf89ff14720c8438a887301c617042f085dd1479316e0ee918d18b546961f691a187720e528cec2e7005600b41e4830ca33717842f4909ea31f0b9c1a1834723113446007800b001a27bc017802913c6077438b8a0718ae25fc51f918d063e0f54464885d145e34443b3518d85ce0d0c1a291899e2e29ea8c3c6cd005e00a4007800d001600b43878721230e28c438688ab109e0ee41e488c9150228741ea840b081208644f181dd068a1c5c62c8f4aa30f1c84007800d0016222446a8aa310ba45be66b91a6a1ef003c006800b059243dc1f689de94eb0b9c02f805d005e0184005802d14ea04f41f688c9072a213c1dc91698fb21c3253ac565001e00340058a750c8a218c8b1c9dd0ade2a2a196c08d100a2a6c00681f3001e002c4f78801003a15042a387df14fe0174549832d154621748b188c914ea0fb409e516390ba23241f68a810592225c3ca87230d9a00a401691a3126e267c87e8a77144627fc1b88715043e1d7410c8a83054e1264410432d811a201454d800f001a002c400801d13de018402f87d70492151c1968ea314fe003c006800b1192218c545810321ee458c444889714623b8c4ef51638d9a003c006800b133e27fc6ac914da32a289a87bc2e7001e003400582c90582277c53d90e787660e52751c565005e00ac007800d001623244318a8b0ace15bc51a89dd0b6e19948c3432d811a2014400806100be1f5c007800d0dc22a4c54d81f3001627bc00e8a7f07da22fc54082c9112e0cb48c34a758aca29d4007800d001619144ee856f0ad228f451a85f121ed0cb6391832c9a23131c567c5e110e50cb61738029005a216c4558565081610248d1821914ed0b9e02f800f001a0184005914d145e0cb400e88d315560b9c567918f22de) (ReplayFast.packedGroup 6 0x2c61e4c1f8016307a61fc00b187d388604d8e0a992b056c0aa8398985b0d148884aaba2863812017c603005d276628f846a805f002c017866f150e21644ec85b10a3e11ac6168d15183e2aac456402f992a00bc3008a2e992b002c54389d91a0230b633788590b66055c456402f8cde2a1c3e787c5005d2aae13c88590fae118430385b09547027c46e4a9f8a2213d2549c15302792a1e33788a894d709a412349e5801629ac1e480831c4e27941b1827f04e622aa4f2c00b1c4e29ac1e4808313b2253c45589e504e6148413f80690fae05640e2830e950720344654a6b86ca002c4ec83c9192a0aec15c8a6b19ba22c2535c00b1a2a1f1473c81591159279600589d9183e0f443e18ec48a1b002c84a44df889e111c61643b1994211fc26f891a85cf173429785ca80c3320c5368060850b076c1428716835306a4030c1a3185d01762b385a30356007c22382fd0602212416391910dde238c1318902805f007400589d911aa4214518402b801600fc01e82bf05820b0c51989df10ca399a00fc1a5058a0bf2007c3f3001b0d5c19b400b801600340078061003e43dc51791a3153e00ac1ab917080570034005800f00ba00ac55590f7145e467450e801f23462a7c2b083b1152627bc39286c5204216ec71089e3069621cc51f8a3718ae358c173802f08e63ca438a86b7116a19bc32f85c9150e15a44ee42e78c1a007a015c061003e00ac551802d8c163dda015c06110ca468c54f8d8b07e600aa00fc01f213e0172014d1970675007e54180610052219455591a7003d00a60308359005100ae8b088c680530b9c555801f801a002c007805d233a287487b8a2f23462a7c1d88a930e7a38840158029021a038c01689e3069632ec00f402d80c200a401682bb04320cc420c401f87622a4c007800d001643dc517873d204211342b3805d11363884535801f03560d2c7e391ab190a0754439884110921b2c06280c7147228dc47286e51ac6279428691a90cb110963078f7680bb002c006800f1462017455588cf0849017e30581d880bb0184007800d0016017c00e91a315460d6c78b805c80bf01841f98865001600340078a311c420ec4549918d143a43dc517805d06860d5c4f1873f035621cc51c896b191e277c74b91151191017603083f310ca017c02e918f07a6429a810c00f001a002c51e80610052425a74fc75911093886030800f001a002c2f08e21147a0d648104e21801e00340058e21145e179474f8a349c4317847104e9f80c20d6474f4ccd904a1af20eac741089a33340ea402f876200bc01484c7099615843b0518b858629a28b8c75b22e10b9e03082e707e6462a8d6c29308313a7e3018e9ea35315bc8d441d5835607544248c84a357110c36486f0a3531a042e5519b91f201128c7c06105ce0ff48c5c8c7067223241509114a31320144624f1785ce3c5a8b3c567133d3ff62b385cc991b18ec2a3878895370fcc6814a8186b203ec6864a7381f617dc68e43b1801e003400590f7145e0ec451888d5153e462c03088cf15560fcc432802f005a459c386870b1046231a1d8c00f001a002c87b8a2f00c20b9c5398a6b005e007c0168c8d1536468c54f8ffd0f8a278c386870f07624624361884f0e9a27bc4558a83073e466c8c6918f0772469c50e8a8110e60b0c44b8a39147e28dc4b58987133e315c65f82fb014a1c5c38a81d308ee11ec19c8f9f07aa0fcc1c08aab02c622ea8d3c35900c1468e03082e711a62aac4328d8b07e6445446382a106b20ce28cbc29f03d946561ac8410a2cf213c03082e7001a231c4649167100605d40f68340a31f1f7c030884f0dae2a6c3f5917f1555463603082e7005600b41a7830aa3130b9c1a1834b2311462e03083570e9e45c28bfc3f3118d3ff63e28ffca2f706140be82f8a2db0b342b6899ea2bf0efc1865121911228aa88ac69f22bd42ce2b4864b0b4140664268f6d83ba3db2722c24307fe0e7254bc1a7203129fe34484790b9129ee51b8d63147e26c423e8dd12242129253bc7572289263e0ee911480c30184212d0f7154507663ab888483ab06ac3a090b280c30184555800f001a002c0ea8a7b233a45b20eaca7f00c22aac0ea800f001a002c53b81d922d90ec63998a9683b3003c006800b13c6076454983b9001e003400588ab0f8a461a0ecc34705820ddc007800d00161cfc0d588cf14620ee4212898f11a62a7c0ec88731472345c4b582fd05f2052c1d882630a9a2a5a212c3470582002c006800f14621cfc4698a9f03b221cc51c8e450849076684881d9150d10960d58a6b003e345c4b58fc70dde0bf421286cb11ba031484f4e45801600340078e45146145ae050812694ef018455588cf14ed40262f984ce9ffb00bc0168e1d8e9e1c3a53bc00f001a002c53b8a309b3724e4426899f19a225cc51c85a305fa1ba44394a8b8af616da4c8c3b111d2264253bc36f03aa0ee4015802900163a7c20a810d0bee0fac08141d594fe01845408e1d21ee07520ecc02f005600a4007800d001617848b541d59556003c006800b145e28c48ce8a1d068e427c44982c9005600a40ea897712fe290c0ec8a3d0bee045c087836f13c6461c0178029001e00340058a7710e6466c51385612012131a53bc02f00521c848bd8d9a83b300bc01685e50ace21cc4cf88d30e421b0c54f870b1526)))) (q (q (q (ReplayFast.packedGroup 6 0x2024045880a835300940d444df804a137a895c03922553ef60128fbc9f3f00dc7cf51cd8e62479a8e1c4e1239901662198058a3831b1c8e14f618af23d82536c72914d9121621384849f4722547d14f2f8a8e3cba6f7c6cd1bdd41063949040a3031cb48a74dd78d8e375a573c86715cd3abe4498eaea29b1b7c8e0510790ba3972539c86714e5440e1ab9180a13b17ac84e510188424402813c2dd2205402e12b90269f0f1b647c34ff985323fe237ec6fd23b129ae0c78a6a9ebf10fc2624f3780ae004c008801513dd349602b8d249c47004c79b4e21947225ac7364e1f88ca16da70dc3f310ca0ce2708c2c9064538361a783f3067137c61ed8f4a9bdb0b8c42d4ddf85aa219c07d83530679376e3a58c9e9ba7037465cc3690615097e12f825b040131368a68a06985b063c0e54b2b877e22ba593c0fb19d52c8e30385b2963f02fc1874b1b848a1e2a58bc58119712c4e0f383389617005c0704b0786d2181c06e8f029607345c4b5910695ff1e8c6164afb85820c8a579c6cb02fa1bba56bc3f31b5d26e62dc85b30afa11aa4c2c1cb060d25d6362871686ab0b541aa4919833e0c1a478c18d03951dde1118221031a073a1bdc7b511510c4e4338e4e813715bc3408dd080b3117c56b405780ae2c1c301877680af016459380571656233c6ef87768133194c224859e812f0cec7af833680af016459387770c1e2c8c02b88d5163d015e58b805706f61ddc3068b031c36159c2f08059164e026c04c809710761e4c6df831316261b343d98b1a86f70164593809b1c190c4e04c809b10761e4c23e87210ace36fc58987b30e9e1c0c58d8af30626274c4ff8dd10e3619f40ee88cb07e62bea189c889198e33f489085a1114a0afc05f82f3073e388a04bc7770c1a2c0c70d847d00ae1c843078b230ace178404d80970fbe26146e587150cfa27fc5028c570d7a331c4ad8a3f0c8e173443985a101c60d0c05f810c80af386c3bb860f1646183458185670bc20164593809b013220fc41e87930fbe1fec4c28b17163611f439888891b961c5433e89ff140a315c35e8cc719fa282c890895b147e191c02b859f0ef61de42e688730b42229430984490882061c1bd852d09b6027c70f83131372246237ac8190e3914ce47589ed0d1d042e299900a80ff1624626407d837e0c3203dc4f30c7501666e9809b012e1ddc35e85e10cfa47c43c991f3164601ec595807d068617dc306860316162c0c583856711a62c7c3e287b516260164478844d0e7a043437a80e31c2227c203ec07d23e62c8c03d8b2b021647c203ecdd3115a37b48f98b231626374c03d88ad073e2cac8f8877700fe2c1c2ff83b90bc22c4c581873d10e628e44b58aff00fa39b203fd1f316461ddc2f08ddb23e62c8c03d8b2b0eee47c43c98a391a2e37c4226873d0dea01f646980590f6a2c7a03dd1f11c3601ec03e807f1ba63884587856f23e62c8c04d86bd0cfa1ddc58b897523ea2c4c3e287bb163e2c6c36687e123ce37c28fac7770c062c5c3628e1b00f601f403f8dd31c422c3c2b791f3164647c43c9809b0d7a19f43bb85e1160e18345818dd123b637628f9c60f0eed47c66e988a8887310e424751ef887212528f6c341041e0cea8f5c13b073547a63cc86eea3cf179c6e751e5886611ba6ebc7391bad478e09d8642a3c319f48efcd631ba147761a28a68a3b7345c4e951d9886627628ebc681161d47566308dd8a3a70b248064e1b96161a6c70d5045858a4112169c8e505a5474608b81150166040a8e7c0dd0b65446e266911b099d47363de845d0f12151421e51cb869e0c228e4c2bb1071471e1e68c1ea38b0efc16b8394a3871e543bc5073981e41ca014c02906794706122878ea3770c2c1838157237546fe16b8307077b0eec1de8068a37b0b6436d830b060e1c2438581570a3e46ee13c8068a3730b8c1728a32a36f213c3c551b590a60e5c1ce815b04d601a283fcc891ac641fa6ebc7951bad46ce36d870ca36316242c38a32a35f14840ad80689f6715d47d951a785ae44ca8d1d18f0cea337468a919d878222aa8c7c8ad11520f0c68a518d8ad217a46085179983e0f44456517193ea25b488286f0a2c315842ff86b6a28717ac4e6444b8f56112a7b3c8951ecd44ee57d8013002200545194cf390be33ca89bc2bb107d28464b38a10a25b196c84d5129804e009437a4a1980aa28643d751238dce441288ac0d701be04fa888c57b227636da87dc2c122f143de267912d099543be3f08b58a0f32eec83c8b7ea15f12f46ce509f9132267a82fc44d1ba9321e20f905e8017002c64350958016448a63ec00b18f942160059128a053002c8575021801643ba680c00b1a01400e00591369877002c61d4da78016369a7fbc00b21f535be0058d6e9a0f002c683433f80160cfa7e7c00b20053d8600590289e87002c7fb4d938016364a79bc00b1f9d3aae0058eaa9e67002c79b4f3180163d82795c00b1e653c5e0058f428107002c0414ef780163cc2040c00b010100f6005803c810b002c042403f801600fa762c00b1e55010600580409d53002c75447d580161f5266ec00b19b934f60058d3c9b2f002c6cb4e2780163bda6dac00b1b69368e0058da29a2b002c68a4cff801633fa6d5c00b1b5533560058cd49b33002c6cc4c418016310263cc00b18f101a60058068987b) (ReplayFast.packedGroup 6 0x175c2ee4d738c1a0b544338ddf01f63e6452a8d731a494b963258624a5c70f1c1e28068a5bf4b7c31f52e18af636dc96fc63b026613ac03452dd8b0e16244f74dc9993e372469052db912e22545c052d9880a4b5e07b8178a5ab0e1c1c182cf05a20ea41d38c2ea5a70f2442983071156253c13b85210fad4b460dc870aa59f19c471352cd836e0c1a842c8ad11521f2c842507996d241e459b52b3837e1c32958c57925624acc5e252b18af24ac45e1857f0afa28f446a8bbf258f214496388031002004c62dc3f718b54b2e1208012a563369c95852c58f6a2a1a958c579177a4ac42bc92b3178a15ec5db92c516fe22642bf857d147a2164428856510aa19bc45488ad129e1e4c1e68cd516a2340428d82c317721b1c39b92c7259223242a386a100263cd40cf8ff0a593230c35e52c790a23a8c46381770d3e0fd400952c58af24b145df88d5178619bc74452c58af24acc5e2857f0afa28f44288e9707da231c46488010d42004a961c39b02de04fa960c3b7076a01a295fc8af257b0f0c95dc3c100d14ae626a8900a56f445418652b587ce0ce2959c579119e234c5e192b199fe2efa957c47d0d022e52956c47d1c254aae3fe87ff00212c8e0688b229f5f4aac7d78b3aa5571c9439f8b3ca38f2f7439f8b4480af015c8e351af80ae46ba8dac057236946ee02b91baa37f015c8df51a380ae468a8c7c057231d46f602b91bc8a1b015c286400b80ae002a84ac0572129421602b9084a053015c8144d0180ae3402851c0572145400e02b90029877015c61d4da780ae369a844c0572111455e02b91569fef015c7fb4d6f80ae35ba683c0571a0d0cfe02b833e9f9f015c7e74e7d80ae39f27a1c0571e85364e02b8d929d57015c7554f3380ae3cca798c0571e613cae02b8f2a9e2f015c78b4ef780ae3bda009c0570025004602b8010802b015c00a4f4780ae3d1a754c0571d511f5602b87d499bb015c66e4d3d80ae34f26cbc0571b2d389e02b8e269ce7015c7394db580ae36d26d1c0571b45345602b8d1499ff015c67f4dab80ae36aa6d2c0571b49335602b8cd49b33015c6cc4c4180ae31022d6c0570b5931e602b8c7898df015c637406980ae01a261ec0571879307e02b8c1e987f015c61f52a98e4a06b4641826305f14a9e36287250dd94a9602b86670cc601a2951c5790be216d2479c5e711e547a636391e8a54309d40e7529f86ba3e6294ec277061940ce02b801520653a1602b86a50d4e3a1294dc8c723b20d02885c057038a442c385851f23754a666448c2924ca4a5e4248322a52b213c428926aa5271aec35f8519057912ce25986be877b015c1de4c7d80ae31f4899529184f209dc187528f81b20d9473c528d80ae307c3c5528b8bf6175281ac057002a40d2944c541250f16043228b170c763bf60aa920e9cf705dc77e4d239cf640da12dc34503ba1ca436281ab0de227c44fd8c89185223d44b989750e360c7c191828504020be417e853102ca096c0a5890b1a454a162d985b70bfe11aa941c0570cda19c403452818cc6190a93fd27f17fa222c5e9527f910e22445e8527d97ea221c5fb527b8f1e1e2414e8246a4e7015c0098011002a277a1e7c05722f249cc1e78cdca4ef1e2493b878ca4f3213c45f8788a4ef1b7c93ac29b048d49ce02b91790cea30ea8bcc05722f222a2938c057119e14345af526f80ae1f147588d6ea4d30dc45ab915910be2d449348b4d24db1d74442526b80ae119480e87070e162bbc290827700d149a61b8926716c23a7c5ad847d0fca1cb4934871500ae0dc49338b611d3e2d6c4ff8d17110a21fc3a9885116aa23445af850d16b2375c5a7866f0b6222a4456851f19a949a61b886c516aa1d4c442526790ba21fa932c1dd0e6a1c6a74fc3711d3d498e6e285cea4c3006c27782489223015c27580690cc204b431f40c391c2237c061811d1221483e0b6920ea4bf17a439e844d0949497624585d4a3cf1d6c8f3525b8092474292cc58d0de1495e15d8f06a4ab07740ef81aea4a725446f05251969a1cc45ab516b8c4a187c0b1916aa49f1784700524d8eb620fa925c6c7182149261fb83f515ed491e15c841aa48b05dc35e524380ae20e441b82b90abe337466a88b0a4831e4c91fc54b106d48f61ed82c9064d03c60788080a47723445ad523983d236ba91bc0ad024d48d62fa85d4a43b113490e523387b648c64cf8a59117548be2a18d24a45b09d41ca522b88fa48a63f58e749eeb3dd45ac5227889a178c2b386c51ba2488c4e95225889a178c2b386c508fa1c9c91189d313fe374445a8714a447345c66386ed113e167a0ecc60b06e60762910c44d243f11f490ec7271ce9486e2b385e31b7d48663ab860b0989485e5a582c91691485628984f6a4272e245c18b31170a2bf45b18ac115fd310e6218b2ea423191431d81550279483e05c813ca3eb015c46491f51189483639387231739408602b8011204143be5ad90ef16ad482e07a80e1022d48262b581a51861481e44a9205a01a3932901c1e90671480620191fca3ff1aa48c451fd900e231a8fdc2a3101947e602b8013002a00445184495892a47de26584cd0a2e11ba8fac17318dd47ce0cf8d0ea3e3012411151e7809208828ecc2a11c45040608085d89c47015c71151c38dba470a4e8c79d13a12b9e1708ae69017015c0a880689013)) (q (ReplayFast.packedGroup 6 0x351c4b3884ca7a73cb45c6889717dd4f4616493cf8ace45a29e6c5870b12020a843cbdd17de421c5fa536da6da4c2e9858bfb279723445f953c9973617a45d64f1d9e3a2ff29dfc46d08e2006456953bb8976145c23853ab852a0a8c97184b18a2e20ea189c4b1085a11b2106d3ab041a0c4c9e293baa757083418993c500260a6c15193bf0db61e2c30193aaa78f4f1c985c8cf26154f1e5fe88d317e94f160bb816f1b6d4f0e1f793b4a75715ec00b93ab266d4ee669893b917b94efe9df86df27594efe04383130af6006c00b9337027a092c03293bda74a11aa189c20d00360c4c9de86db0e0a4efc9e18013027205dc3208e7709d60914234878b0e9a203a9e1c2e3053e4f0611f819ca77f0ffc2008012a77b0c4c106801b08de11b428b84bd0d6e05dc9ddc3e900254ee65f7879517e94ede42a88af0716190a9dacb4717fa2fa45f88bf716f23c740ee89f1191230e29c3d377270d0c4e1068313276712ec9d8c4bd0d814ebe770889317194eb6151829b0f154e1e9c38bfca68f4d1c5da4313803611b423486db0e0a01942888313272705dc0b786408627005c0098d25027a0a6c3218859033908361899393041a12f4044857b002e44449d5c24b0b654e2e5c7833391a22e22125c15102790836189820d27264e2c38286930af63c342bd80890116101c36d82df002e444442d813d10c2219c031824b06654e2e0448313272615ec00d801708d60194288813d27154e9e5e28be90e322e8a106d3930af60c4c0458089002e1a9460e863b2222138c2a0813d00c605440a9824b041a4e9625e85b2984b0b0c6a3420d8af6006c23586db0e0a4e9c6128767274a08329d4cb5716a22d648c08b4c841b0674107820d08354e9e36d874f27464e9642988c4a747216c0ce886503e14e4e00d939309c614d429f9363a6c611a29d0c6cd0e2d4e7e5d78567177d4e765d686cd17554e6e2c08aaea7270c4c3499392a7334b8c9cbc34f060d4e565bf856716f94e4e044801b002e4e469c886408c7b006c00b858110ce18f409e806508d212f425885d4a72304f4032936508d14e3e25d86b8a71b1a94320538b8d2618f29c4ce7f0de23c6c5ac81ab167d0c4e3498312a70f221c4478beea70b103441d537586ca44ca189c31326ea4444099857b0c76138c2a0853526f3436403453758d260c4c9ba801b0e9a11a4288874f0e0a1b6c171808b0c820e4c0ce83e703e14dd6349801b08de145c9b1846ca6c31a944009360a6e32fb478d8bda8667216c0ce833310d10c4e171808b26ea0c4c888857b07264dc436d87050ea64de442d52cd86d64b32914cd3117ee2f8c5f58bd9177e4dec914538397ba2ba45928be7168a2ddc5af825b8582096a9c0cb2915da2d1c5ef8be916c22bfc5bc537f8e3a2e6c23e8bbca6fb2efc5fb8be317d64dec89ec7eb22794dee5f1847d17394de64308f8583e2067273fce7f1f094dde443888917e14dd69b8870506264444232846707260e2c099806904f60adc3b343138d264dc49b28312a6cf4534404854886270c4c1f6801b08d24d9c288914d10110c4e38286db05c6022c00d8581062618ec31f84e3072611a40ce875503e14dc600d937122224dd427186370a6a4d8c2355375a6e215ec9b9c6930c754dc634983ed1b72006c8a6880926c14dbe1b48306a6db2fd45fe88d317f14dae85d8b34a6d30b0418f5367803611a42888517092215229b2c4bb26c712f435b53618c7615ec237846d0a2e12c42a4535f8d2e1ae225cc4b926bb145c234535b86860d1c19e913aa6b3306418f53578a421e229aac17302da0e729a9c16d0172040a9a8c7950d8e43f29a7cbe70c962f229a6c47d0ace12944d98938a697019403383d2a6931d3483e53478bca1a445e2407b8b0e01ea9a2c3d707b2305285bc1c506c60c3a6d5ca0b13fd176e85b8daa887321542ed85d90a8610e29a1c1db0fde1c5a99fc5f706ca4cfc20d8d4f056a0ae49a086bb0d7e4c942af804b00d2056408b53418d3a1a64982533f86ca17dc97183c50abe438c35f91af0d3a1a6498282b508324c1c41d530580264c1299ec5170a3a1b02902c6cd24094cee158933987de1062904c44d1a2e331c6f38c85201e169c904859ea2bf0b5c8af53378af6444473b8642a66b1ff43ff9020a66738242cf8569176d4cc603492e30bb94cbe28b82bca65b021c044880ca6571c54994ccbd10e54c9e28e92e2a64b15846c3532385a224d2990c04309554c7e42b830a98ef06e463b531da56217c48e7499983820c3a1f2c07913320f9298dc0dd25453dce08f8f72a63300fc1a0531781f64c561ac8336a627200c463525d8bda4972988c2b104314c1e9819306a61f0f9c1cb530d99aa22c2985c8d517ed4c2614a883aa60f05dc2a382a3260b004400a8a2ca607151c0bb82a300254c061f88d2505aa0d3c1f79021067924f649e8902a5ff0054008801314794bf60ac827725f71484034520385aa0d4490152f980d2119c2d852f784de09fa97ac603250616ca979c1bf06154bc60e391bb0e193d1e7a385830bbd4bbe24585d692231a5c48852ed86de0442975c2db05b228b2974c725068e21ca973c5671c25325620b852104e601a40aa8c95072e0a44171827f0f6a0922850c3710829066e3c687890336091a283c50721413e663f586cd2399177606c83088baf) (ReplayFast.packedGroup 6 0x3a1ea0d8e8708d12b4e454820d01762b4c9e293a520e6083405d8ad3278a4f2c9fac4071ef24f829e5c20d01762b4c9e28695274b15ec31d863f20ea092c9d25073841a02ec569857b054635ac60790731646020a9c8c295054620ec9b651e397f64f2c5fc4ad39b724e4c6b58ad327d218ec797854723ca019c93b4ad39b722b4c00a864308de2154743c06724f535ae15186e19e9249da05dc8a9041a1b8438280bb23c635ac37c8e8708be15ec99b935d02760e4442d88c127c21d2c9fd4e87841a1b8438280bb23c635ac743874b0ea2506c74983ed27f6161c00a869326b93a1e10686e10e0a02ec8f18d6b07da4f8403f8e8726bb01fc9de863aa3c7022c14d8295279a39dc749864301060e2c099845d28293cf6008853f1d2716248f140bb915235ac05d857b27ea4e449b686e1017615ec22f93911ad60834749840705460a540418f3d27f203442d94e41a5c60b6c7204f3d9ad6101c0458e7728113a4e9c88d6b041a0fbc9f080bb0c063cf205dd3911ad61b8438286f9041a1c849ae840701164f3473b8e930e961d4c3a8804b017621dc43a885f0c86092c9d9d353022502ee9e983d5017650a434893b2a85335ac203808b1cee4f341b39428a84f2fbc5bb8be71c622d1205dcd6b080e4f3405d53b3a79e509c4688b8d17de2ddc5d98bc317ce2d149d98b5ea84f2fac5c48bbf16e62f8c5a08b5b26f60b0c36687eb28470d1474c53cf971e2fc45da8bf7168e2d845f48bc516f24ece16193cea7572d6c5a58b4916b22d3c59693d116ad3a4e9c88d6b26ba101c0458e77041a4f3414a82a30dc21c1421f93ab10a618ec321824b1d264eca9d5d39126ba35ac203829505461b84106843f284e4eac9d9d36d0cfa4f4c390874d0d2220ec2a593b3284a2ec45cf8bc10bc6508aa12c8cf28562fba9d9d41328494eae10686e127224d746b58407011639dc9d593b3285950be25d86c0a85b4f34382876706c650a6a1492e308ba020c16d80cf1d254eae9c88d6b26ba101c0458e77041a4f34370870527560d94a14542b97662f0c5f38ba10ace3e62a14c30f0496190aa13cd6b080e4f3437c80baa8472ec45c58bed173e2f945e0942316b950965c78bf1176a2e8c5b08be9178a508e16186cd26994d8e2fb85d4a6bb4e446b5820d07de4d74428886127c24d8a9f3c74d26d94d76212939126da1b849c89423041a1a4433e83ef0e9a1d3c0f6935d0aca161c2c492dd147a28b45178a291f32289a9aed41b07de35ac9ae82e10c8604f403293e508d14d761f78693002a4d749f3542387de4e446b586e126da1d3435e85170ab2005423454218bce17945c85413a8262ed2a0dc511085e11a29c8c6e1041a4e442bd941b118218ec73b941f8a6a1af2a0dc6e10df20834a0d53919ad61be49c8941b11824d8e31d8e770a2210bc29a9362a83b4b8c18653918b0e16249de86952721506e34a80baa833430c704541797162d741618380a82b09ec03454139746178c5e24d6b811239dc9c949b9857a1af205dc85b0c7e18ec05d93bc8dc308341ea843f0e421b842bd93c513724cdc09d838b115e4ef431d867d07d20fb49c38693260a00548fc8a2913d63c6c79b89f10fd635aaa08c7eb1175502e34a863aa7fb17bc76253bd9cee10bc04249b991521b849e2857b277a26e49b693f58c0216cc9f7c24b266d4f6616a830a9e7b4f1479e8e770a6a1ada07fc5eb01fd3cf62bd940b0c8126e69de86e1278a4fd420382a3052a4fbc41d93f90976145c23593d91372092c79e8e5ea7b31b849e293bd27ea101c15193ef052a4fe4348883b0976152c33e843f0e421d9485e80bf06de106c1cf93ab27b24ff4a07cbdb17da2fe45cf8bc117ca48ae3cc922aa7fb233c5c68bef16ee2d7c5e18be717420b241a387eb0bce11f49fe82faa7b32fec9ec940d96f20d1c5b053d9978a2e8c5fd8f1d0bce4f62a05c24b0b654fd69de86e1278a0fbc7bc93f50dc24f148b090752813190412594078c0642f2a02cbdf17fa2f145d18f2517d2500e23e8e74a8030d3c55f40ff90ce17644e6902101fe123402053fda0fe25a29fcc6b310754fbe0458e7727de19029fbc4bd0ebd4fbe370857b010e092c30185b2a6e3233c9b853d993f2312c4d98a3f10e62e7c5e0907117c93f2e7e58beea77b1a54370933702de092c2bd863b0a2210bc9de46e191521b829dac5671b951b869f793d91b724e4c10683ed27ee4fe49fe86e127ca0ddc21f872108de11b4033875d03963b2c9da93830d2623449ffc01100391b861f693f727fa36e49c993e50dc2393c2c493fa9c9f218472753fd9b7201fc31d858727f728c48a28a2ca7f308349ec93ef27ee36e49c9875708da161c9b98014a7ef0fb46dc939327e74fcc9fac693260a00448fc88cf20654fce6dc807f0c763a1e2c38a311d0e28b29f8c1dd18714fbe1f493d8a7d72fc45fb8f1d178a2fa45d189f1191246029ecc20d27b24faa9f6c2d51b094fae6dc939327d62b4c9f49372a7d74eec6dc86430b0e4ec423653e98b0e16240424ad3802a0044569846ea7cf4084408938506794f963498014a7c70b0c23e92e6a7c31a4c00a801127bf4c1474391f8a7bb4f74449888f170d4f765c7889717e14f6e5ef8bf117ee378c5fd53d9810e36e410693cd0c864efc9ebc4bd27761b029eac56700b5092e05a824a9a8f))) (q (q (ReplayFast.packedGroup 6 0x3a2c90b438f871e15ec9ebc56327ae11b2a25c33b067200f40f59020a8930f6c5b3438f871e30869b088a8897705c4125438f871e12f41c9c4bb287a1b021c7c39328921a443498697287a19f49ee843f0e4211ac032851728961d9473f838f057620ec3ef944f119e4dc45cf8be5178230844f8544f97422f9c5e194451aae513671488ba871f501498287df071d512e3498e770d2e1d94321920f220635b2a22cb8d07b62ddaa1fd43f07b65112a24d43d26ca11ac2368517288f180c35c5445a88a2e0aa1fd43f16d9511678d8b86a87f2dc479d8f18a87341d4235851d0c750e4e05d8393278721448c1539183562d7a9b0c6650ac50e4e1c984bd09763442940c803056a20ea6b6c0110279344634a943d0d6d2b4e31d93a5011239da1c9d07508d611b43b280650a2e147494093611a2204f40088803071f0acc41d40bb817614741c793912786161c217842d08662b4c6b6943f0e0a11643a587531c9e50e4404804b282a0fa400a83b50d2619142a4839307221ad413d885b081a217c8e85443a8861f943f18be0a8872f8c3f58beaa87f02ec32d943ea8830d9c184543f871e4f0c56985871ada10cc216842f272202ec28e847127761d5ca1c880907d20054a1dc6930a9150e62c3943b10ba50e29e1c0bb0a3a4e44a1f86f90e0a4f0aa11c2c1284550fe05d943d8a3a196c237540985ae50229ccc74b0eae11aa9c8c38f01764e447e7838f273250f2a19c29b052a09eaa14c6b5021d4e669c88705071e4e642c38ad31ada10b421780bb0a3a198403494290b0e19141c9838b04f620d4a194ad3886610bc2c3878f275a303c1c9864502ee2b4a9c8c0bb071e46741c79391287b0fb49b6543b87fe1a9400a54398c8a0e4442d543796da0d1c5aa53918176196c9c85435847a1e3a9c8d391071e02ec8ced19d18814e4605d851d08e24eec25e93910d7d50ce13d904b1056152400a5391871e4e64217842d277650cc0bb869327220052a19c3ff0802005435288010a914e6605d865b273150c63a7875b08d535b60bb8d6c9fc33f845dc540985c607329cdc6a3273631bc4e3539b8d464e6a591c2d716454e6605d85631b3a1d34a049398a85b4eb411e878b0f1e13c4407542b82e64082a04c3ed071d3f3e62083c11f9d500631587890a8e203a857c5a9215d4f0e32d906294ef161c00c84f314ed0e3e1c78705017614749e1817728021164a04875300961a4434986610d5e0054034829b052a09ec1f7840923a15026a049401278602ec32f936d02ee50a634986b120960052a0ac66100d1502634a93c2a80302ec32d93c301760e3c38286f90a3a3674831874d0d2a4e629fecbb30ace2f0a762c85305b20b6c76253c381764f0c00c8587085e29da9f2cbb117822e7c2f193e4a7cf4b8c1b28306a7cb2ec45c58bed17822f945ae85671c121b3416190c2a7b305640ad830c9e1b022478653cb86a24f629d4d3a916b54f0e05d865b0176367485793b789761afa9ccc65f26d94c2616a9398a60f225c93a52e1811e382293ac2c922d135ae1a993d895a7151c00a438f871e02ec569862b1ad605dc32d851d0ac6479400d8f2f00292b4e05d865b15a5419616a9400871f02ec32d838ea0970a8c9844f0d8116101a6b6c08902de39dc322438f8176197c05d851d08e2158c9dd8db9087e0e3c786817727ca19f49e983d50e424e443ab875d278639fc8258bf5210e35b45f3504b9cfe4ee49e988d107de1a445c48bd9273e2dcc79ec2c921f93c3605d8ad38ac6161c6dc801914ef0834322438f803208342c386950c8908360aa816f027902ee10680bb15a629dc37c8705275a412c786845f0af64f14232846720ca49d479e808527c21d2c15e880f0f160e3c6aa88750d8149d683293ad00fe4b846db8085047a0e2c3c5827b1056203a832c57b20ca230c460878b071e216a832c57b25c236dc11e83910f1622fc6aa504ba0960f041e1838900d214443c74f0d817629dc37c93ad041a4194786817724ea1d449f052759e1a05dc56980bb14ee1be49d69065041a506c9e58547282a4f82786d065017629dc37c870515a601ec78684eb2836418c9f3506587da2b4a591c3bd061929de56993b70af629dc45783c107860e2c832806894ef49d49db93c515a650245918f3d01760834390930708ae28b45188a7727c14c1e9e28f3d0cfa15ec1ea90752796190c3ef8547260e0e4c00a91f9110e1e3c51393e10d86213c79b88bb14b628046ab93fd25fd49d634a940896474edc2bd8ad301760834151927527962c8c83a5381a7022fdaa04d3b70af618ec9b29074a76f2b4c05d820d1b724e4c7498f0d24ea4f2c4618547002a50249db878f071222baa04c46d010a4f849fac757101d4f2e3c4878d10aa0e4c32152758546303c0414f0d8c76190442a83930f1d2b4e4548ad32796117c1068465278a02ec37c93ad08ce3c349fa93cb278a02ec56986f9041a117c23284670d2a3c362bd93ad1b6e18ec786813d09e2018c0a99275115e1e2c5189409145a233c51794158e96203aa04c63b09e21fec4dc53cb81762b4c37c93ad041a4f2c0bb8f2f002a004474387510e9a0074a0488a923f150260bb801111aa40ca9e5c0bb15a61be49d6820d00f63a1c3a8874d27963c3445490729e1b16247868010a79705bc04085890c7d41ce5189165145d) (ReplayFast.packedGroup 6 0x1a549f04b2b846e2caca1e8562965708dc59584bd287a11b2a31cc571aad4f0634994b6a77b004c0f293c0965708dc05d93bd291611b49dd831328c61d5c7498b2b05ae0e3ca5a93fb229a2024a1d9145047e439aa5bc01327823cd4149883a83d7004c0f593c0a8c7522ca31911908d9518e11b948b16564eeca3154b582721a5c32053cda79a09229e0d3c10025527e5cc85e71775522ea1e8236a9134534042947f8f1251c440754518d2a1adaa1ec70521e94ef616b85111b720ef438283951caa2c8c09d880b047a08e49de4e398af651442d9439390a621dca378275061108de11b8e390c0242f46ce943d0af60e4c83a9450872708dc71c86011b3a0e4a9ebc0b3005138e69eb8d9d9b3a196c71c546f90a621dc1854e399b3a119c11b87510e961be4a37857b0c0238e42d9546f8c0215ec64682bd0d81484e5968e35169138e62bd9451266e39dc044824a9c0751c46468e389b3b08dc3a8874b0e0a1be490980bb20c63674a378e02a7df183c7174e038a2e019c0328751283636743a9804b0df2380c9f7947f10b65144321887510ee483c089547f8e9620243a88753009616042c4849101c250eca4b948b02060dcc08653ef8ea2506c70187530e961c1437c83670616514420c827f05220a4c0ce93cca42702ec1c78236a117484c5a5501386da0c1a701c8590c86413c701438f90ba460a11bc2370cbe0e3a31eccc71c110e3e11b838f0c7a4db432d874d1b393906720941d05b228ba7fac8591d893a6616d8a2e8c7b08dc857865b0d2a4edc6ce4237915251fc1c7843f0e4208dc7fa94890e9a1d3c31e949f0af64fbca59901317162fb45cf8b4317ca2dd45e0847d0fd61b341ed82c91d32422c1a285e1239e2d72809d4a5202552ce5fd8bf117d22d1c5d18b79178a1b341a485e7290711f4a41549f871e52243a6941b293e52c62c086910c7552be4679426a907520c439549f8e4208dc9e9838f29121d3ca3f863d0e9a40aca4f94ad97162fb45a18be517622dd45e082c91c621b342b3900ca93f11a428b942527bf19f435e502b971e2fc45f48b4716f23a1c16481dd0d9a4f7c499463d871e52243a7874d1fea08dc05d902b27de1a4423480652836219c2c0863d0c82483c70185df0682123c995c08b03d940aea3f838f291208dc05d949f08ce15ec3a7874d0e0a1be421f87212612404c5fd908b0bc216cc06d835920563cca845cbed17ca2f045cf847d1bde28144d984a50c06422a809d013119e2f9c5e18b4517422d7c5f787eb0d9a179c1a5847d2655404e5c78bfd168e2e8c5e28b610696179c1d282c310e628e43019012a95720d420c54a98c0619f435d54a78d261adaa52c603239d527e1c794890e9a11a428b941b28fe1d3c7fa823727a61c1437c80bb293e528c35e867d284a2e2c5f68b9f17ca2ec45e08b5d05861b342b385e32559528e5c78bfb17e22ff45f48b471746504c7438b6105860d2c89094a194723852a4fcd6b0496190434982d5069e527415a883b23b23cd40598336a93b388c8108336a3bf2fa45da8ba328262f1474385a323be2712a4dc543091d4fbe9f7912ca9330c2c207830ca8eb0d0c1875453817200f27fac38f29121d347fa869727f3180c35d53df98ae4e9a7fac4690a2e525a743cff5176908de1c786f91d0e119ca3f94890e0a02eca4c857b191a4aac3c59457046e36dc9ef826b21b94f7e1239453056a4fe42d952ab8ffe4aac9ef4237a8ea3ccc11b8d6ca9330e3c743846729123f5e34b8db71fae4b2e41486bc9d0f0e3ca44874d0df2506c2348e870f121e3c28b87fd2596525e34b86bca92b036c97a4c8d89e23232a49c2ad04f5524601e803f0019523e16a8351060d523613883d2a8df506c2348e870f121e3ca388065002e51bc044880ea6e713c49b9548b90b221441ac944aa91351fc9b6547d90b221441a08e2328fa00fa118c38507020a24118545d911a5172a3fc38f017651fc2bd846708ca1a5431d948928e630744dc54738d2a51cc31d54898d2a51cca43c7fb119552160a98414a90728fc62b9264a90311f4932507196ca41c45b7547f81761a5463386950c764d94a0d547d90b221440f58340a8f711f436694798592384aa3bc157082d51d603181310106091aa39ce7728b21a9446553f7927a06ba9afc2c916e93086074912a816702cc01e438f98424fdc1c788550af616242b1846f08da4eec6dc806500ce12f43c4878f24f64d7ca37c13d2596151c320438f871e51bc9b654718f120a743c7546fa87a1a54a36d3652871451600891f900264514982546b846e020c0f2819ca8d32dcc5ad834705f5519e1a18418a8cb08dc3c553f7871e4fdc2bd856308da4eec25e94638d72518634a936ca7ef0e3c9fb936ca8bf0704183543191a22dcaa05c56721f94fdea1e940b27ee50c2a05c5631b72502a569cad3266e12ec2d954598a8239daa18cad3266e16cc353824a871f0e3ca1888550af6158c237846d1b72019c3c4878f24f61ff4965869726c950c6a1e9431209e516483a5431871e516ca18875b05760194288846d2872190ca288f1f0b664aac9fc545d874a0e129efc01327bd516e3b29459897a4462a2bc6df25961e2aa2ac6df04761e3a7ebc12d026e3f5c034545380d2091c06a8082a8a318ec25d86429faf3f5c040544f97862f9c6e88ba0a42f)) (q (ReplayFast.packedGroup 6 0x1d5c3a585871dfe2b4c839d3bf0c852b4e3a585870c022b4a7e4c42f1c713bfe0e880bb04b610bc2c3864302661a5c34980150e963bfc9dd8f858c1e1b0277fc7590866006c300845b1c9e1b0403481ef106a20a477f425b83a210bc2c3825b0c7538864678873171a2d7c5ee92bf1c4139de15d83570821096e0e8842f0b0e006412d8e770c86413c54988b09da750945f68be5173e2ec45e086cd0fd6311273bd46104b607442178587003202ec321904f152622ba646cbb10ace2f0251ec34916cd22be3498417056a005212dc1d1085e161c321813304b628f44574c4588fa178c9da48afa31e1d7c22a88ae98472d3c0d58b34896312c45cd4a3d88ba22be95d88ae84b70744217843303d6161c3218133209e085662286950d22006c9f09461056a19f421f8721042a4eec41d87df04b61154a029425281d096ea3093e1056a096c05d806908e24b04611875b14790856622801b0d2a4f84a3082b50176115c22d876500d24b0461182150825311634a801b0e0a11740348c23a7c24b0411a4b2b852609ea51ed40907291bde1da8235846a524a31bc9f51e3512c65d68be1177a4f24236c5671ba1096e11a829d096201a20f5c587209e3234a38801483a302ec11b825b03d622a40e8807f0c76308c486846d26ca4d7473b907505c608e404587051f0911b611b80bb20e60ed476741d183d602ec1c7823704b607ac45486371f92190c099904f1d262cac05d843f0dee0b8c0e888090d261a44009823f072a4b042368a3d0ec612f499e4a3d85624e3a236c6f90ea61d449de84671c9e012c43a887701c24eca0e8c23704b607ac21f8b2b115218dc7e48e930dee0b8c827874b0eae1d649cc846d00ce145c0e8869327211bde3908a29146228b4468801d0e961d5c34889eb144e27bc9158a3c8c6f02ec0f5838f017608dc76981eb2782311431b86f6a7831d2c3ab939908da145c30086c09f0b1be43a98f84a77b1be442d4f859c9e3e129c8d4b7109e397a839c51127324fea622c0bb046e3b4c37b9073046d1bde74993fa8c6f18dc1cb82e527f507ae12d8237017607ac37b8c45277a22a4a304c4591624db46229183119618ec429878707291bde0f5825b046e02ec37b9391277b0ed496f5391817608dc12d81eb0dee3b4c8398e930c86413c041838d0f1a22a43fd93e0a0e7144496046f79d9e22c4622807f25be28bc518823d119e1bdc5164c459d9e3114749904f010650f2622cecf0c6e0e5c1cc82e504861e1c0408c4527c13b4e8a6863714393b3e1718ece943b0b8c76946f78ff646dc46641eb915208dc12d93911f92190c099904f0cfa41cc50e86f705c605ec0f580bb087e1c843498691002608fc15a8395076a01a428b883b0fbe516c0fa875b280a503c4678aa515d22f9c5e18ba117de3e642f38e4b08fa15cc2b88a0511be26cc47d804509514e460f5825b28d94e3e0f282a4a6cf2cf43f58b3e83d71be438286f720e61d3c9b3823704b60b8c42d80bb271e3f24321904f272208e41ca8271296221a40f593a38a72151c41d539182660b8c034851727814e3e171863b184639dca2c82390a6a0e54138883aa6cf08dc12d869505c618ec6118e770472022c9d15073943a22a49b64c238c7618fc288813300d1287612d80bb28e51bde12d823726ba3f24749904f01061a5445493e08a4f00f401f8343068e0cdc51943138472067212dc23706ee2cac05d843f10aa214442c857b0b12149c37b846d1b721d5c3ae8313229a51c450e803f007a27ac01889bd010a020496e801d13c60d0489d8aff04b50c4e45483128c6b0b045b990bb165d0c4e61185890dee15ec293846d0eae4fec40483131b724eec42c8237017652d4a1d9145047e0e7431a93649847149c05d838e8def15ec293858910aa08dc05d874b0ea2506c37b838f29111bde45488550a4e15ec38290630a2e16043a8849128361d2c42c8237165602ec39086f718462024a4b943b002608fc1ce86350d793cd65fb8b4716f23446160916898d72f8c4688be898471d2c382885910a221544648c230d4a3cd440646f78b12160442c88510aca287401f8a27007a28c496e8a3d003a28a41a0847d111246c416092048a4f22a411b85270dee31ac2bd846f00ce2cac236875b03a212f46dc93bb1a2252d483952bfa7222d12839c85910aa529ca5b4d118af61624041808127e531ae2bd846d097a4eec68846f781764f0c9b64527846e15ec63584bd28361604a5a85e10b122164428856510aa2cac05d843f0e4222a48398a2f143a00fc513803d0106266c4de8a31010a4b7451e935b08fa0d0443991b1147228fc51b82c11362315c6b19121094a37444798a290a4e1e243ef86f6a0e708dc3828c6b097a15ec25c941b296a216442a938f0af6506c11b85810922214405d876720e61a4c464936698d71c142c485810af621644288565165608dc21f872118d6506ca5a92bf145e28d450e803f144e00f4041808525ba28f42f1935b14f729ec43952bf846e15eca0d94b508d2145c42c8855257e4e3e9e086bca57f15eca0d8237296a11a428b8767294e41ce42c8855277931ae11b8463257e1d342c4907310b208dc05d938f0d261a5c31a8c6b00253b4e122839c965708dc05d82d7165652e428e85af254a0ef47698b22a9732cac2bd94a4a9170b5c1d99374a87b) (ReplayFast.packedGroup 6 0x2d34a408b2c98c7200c15a82a48d4b1a946315459974211f45e1543d900220ea1c8cd93072147ae17291eaa853161c279843d0f121514a3f439187224db2a12d2a50b6d50562c3863f0c7604cc2738068a80b11cc72653f397de39345fa53e1827601fc88993be9aab4efc2604313876a065c18944c18d7a130435d439181761d3c1c886d7239a45cc9f093050d2e1b5c8e69173260a04e49f982d70e1a071c0df94150b0218fc6aa864509d613cc03491b5280a28b29f9c6d7239a45cc982813907d628743868879954e21e40e453e1a7e64f841c8542386ca4cc29f0c6d7239a45cc34b801327c14fce1c886d722e647343a780bb27e640cc09c942305ae1c340e381bf282a16044888644a80b05cca0254238dae47348b990330e1a04e45538c33284607241f58a1ca84709d40de839b05ca28ba819c01120654fce1c886d701764fcc38681c7037e233c9df807f00f628c2a0ad4150b0e162404054158272355496f864510d213ac1fd91b4a80b056405e53f387221b5c8b991cd0e9a1d3c467927117ce2d145d091f9069604e41f58cdb02f22ecc07185e91c2a28dc07c8d6317864f9e2b388f2a7ab004c00a801125fe179c51351b985ba46e28b9c7ff22e54efe32e9414a45b48b40e453b7a092177a89cc015204244e28e6c4f10ffa1e221c8c74d0e9e02ec39083910cfa4efc5f48bf117f62d1c36686930d221a5c98282b5239a15949db8e86a39b2fa45d18bc508fa179c6e891cd13ae256c3ef89b118ae290441d93a710e6152c0fd84aaa62b0f9c98a53c387d23c7a9dfd3bf072219f43a680bb0e423b4c2bd93b6a783196c2d84dcf8bc6373a9dfc69107214ef6485895d05550e461c8857b01764ede32d93b58c0616c29b0c7eb1b95244e0d082c503ae244a8a4c4ed0029123672a839b053609221c8c74d0e9e1c841c891490d7a157c2ac8e81026612340345149872236762fb86ba87231d343a787210cba19840348391091b36749b083d507ce52cc76988b5091a2d747e4c8cf16bd123624688cf1e9e2f9c5f78b4517422ddc5e186cd05824522246cbe516862e7c5f68bc116ea1b3423e942287231d3c05d83910b021974960866100d2213c429870d037a071c55385f726c20e6c1f4813b0c6612343144eff8ab21afa6cec1c721e90e462c0865d0cc201a43a685f70baa34748248645027612f442d839126c1123621e848d042921e613a8398897b1b6436d803c855f2f946f78bec842b161c00a81390c8902ee0e8851d1dfe02ec10a8471097a096e9dd86be846b0abc0f640bb83a2147410a8eff046a36742c3842f08b2096c7e48019017619140aa813d00d202249498879082a09c420c53b390ea4a4a943c26b1155096e0e8865f04b52a0e33090dd00d1096e11a8d9d085e161c00c821503a2147405d864502aa04f40348089010e096c9438a83186609ac9d8c267082d4a1e11a8d9d085e0854216825b250e074477f851d08b21c1432380bb087e1c843a78fcf11924f4c465885310ca1f7c414882b0d7e178420c93e706864f944398a3f18ae4e449708bad1756392c5c85391966e2eec5de8b69181f07749d0425ba6da08d46ce842f0b0e0854322801903a2055428e8069085a006c38286f90176096c6078c33105609ac20b425b8c8a055409e808701121474034824d10224e4415c841904b609ea9c8c51d02aa01a490785d70d6a436211ac215017608d448693908c6321643189112a72308549c884bd276d4e661338412a7234e4477f821503a2147405d941b08d21d9c2c3864502aa01a496082b7082d08d69c887050df23bfc10a81d10a3a4e643a9875120c6506c2c3842d1c9e19140aa813900d250d49d9815500320384404804b27624d4c11a8015285215229d9c3bd05ae404a9d8c85f24694e660e8865f26da4e4677f81d10a3a1d34a0d821508d2161c322815500d202ec9b0538f966a07745b3536185724b0420b5263a7421c7423e8b9aa457070418551e58d8a355a839c86511913f3e3fd8c0e8d5f1b3438d4629808200f42eb438f85724b0413d4215842a02ec1c781d10a3a085477f8fc901761abc8f2847108de1d7431446af842a074428e8eff1f9202ec37c87050ea6418c314c01b0c561abc3308693271e01a4a3f88090c513f263a5875708e132ae135878e96574b041cc48af9c9611f49314629855a3ddc20b81ef04d60a92157c299165508560e8865f042908de16a9396842b5184348869503a214743308069046e4e3c34b84330036006431480bb055e0854457841904b74b8c1ac8869195508560e882370cc2096c34b82149dff196c0e8425b846e10cc0e8862b28e24e3a11bc1d1046e096c7e7936084b7147432d846f08d21d34a3041d183a2161c217825b0c752b4e30086ba84b748ac56981d104b602ec7e4938f085e161c77f93bb2762021c8394effa71e022c21785870032116422e82bd0c863bfc43c86c09f9318047e4435590c20d529c7c6930d2e0052915c1d1085e161c3218133209e2b4c12d80bb0d260054915837105621062915d22b00364d940e6823508aa1d8a9b2c2d707660d9c95d535d97de2ecc5a28bc317ba4f545af4fc79f8e3c645ac4fc79e323f1c59f52bb872a0a44209522b8e0a117411ad2c1046a01a278fc2b5082d3bfea428f1e95a7074421784330d2e1a4c00a947104b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27b6079803c93d31b3c38a49e38af6301a37dc5df096a17621c8c1550c890c762f3847d063a3ad2195cb4d068e2d920c8cb4f068e2d9a055c3910e0202ac36b87b303221bec38681c7037e49ec27584f300d24bac516858906551bee5fe8b8f0e9e1ecc36b870116c20b0c1d2870d17f62d1c5b0834b239a1c840cf8aa705f21e2c4b588290ffe28e498288730d2e1a362f086be832302ac3d986d707221c040c8870d038e06fc93d84eb09e601a43468a2f0b120b6c195c13101a6216c05e86fb06563cfa37dc0f510d11a36380819101561ecc36b870d038e0e440df927b09d601a4279874d0e9e1a3416a88cf069e4b8c51880d306111a3693d84f30d1a1bec43489e913da27bc4f1858914e127be1ed8721069207747a588cf12fe2e84521868f10e527b696e8a7113dd24162bd890493d346c45388a328df749ec27984eb0df601a2482c0df28491bee2c088cf277e1a4451881310c7d1a364678b8c83230e449d780ab0f661b5c3a6874f00961c0439086fb17ca2fe45a18b9f16ba2e2c1d282c30d1a24140c88bc1185627a44b689d5140227b462987df158e1e2a629c34308fa3ad438e80e303ee40c408649e996ba2e2c16191cd1312296ca0b837f023208943c587df0ffe22ec819867d07e24b5a482cb5d17162fe43d986d7239a0f5445c88b713d22f0461589050686106420a82b505720f4c81981530d2e4b5a615c5e10bc62ec42bd93c0920b11f483f8969120927a63d9819190ce160436b870d10b62a9c0c882e1186628ba282c8eb13861412346cb8b16ba0b0c5fc83a516862f945728aa1275e47343098b7503ba0f6c1a28f4b12ee25ec4bc896b130e315c52d8c8f05f6505c1bf81a101420894619878b0fbe4aac38e88bb02be11f423d84770d1a23944f449ed92da24166298c8e8df70e449d780ab0f661b5c3b4874d0e9e1c8493888cf154a2ba45928be7171a2d145d082c306961a3c4398a39147e28dc4b5898718ae30a46b18f970df629cc5e1847d120a1f7c45b88b50fea1e2ca2785cf20da08944238573070e1c6c0b08f9e920b11f46b1907f20ee355c75a871d11721a2c34486cf03b601e48238f9e8df72ddca228c488d1f179c2f48bc317661a4432d8d9c87cb0e94161837e8507243c0e8c6d12269039e0ed828281571d343a7804b10260e4439093d303a23db45948aa915da2fa45fd8b8f17fa2fc45a38ba30d9a4ed4188834f0df62f1423e85e7261e1fb43f783e5015637cc5da8e870d1e038c0b3816101ce04346e88e13017e274c16791df198e261c22084492326237496a865504523782347c5e708fa1b34479912f13a6275c4ad81d7198e44844d88a4101320b4443981fb095212ac2208c2b0a9d02ae5d18bc50bce2fa423e8aed1652184c4758905138627b4495868f015637cc4e989d712b62ed466389b11482141c439854f0956315c0fd93a68a0b12a425585050a9d0f965d18bc50bce2fa423e834f05aa0c445768b2907aa0f940af816902ca173c4eb8c57274e074c19b833901e6214420c8415056a0ae454992e3293a4efc2718642a61f2f142f3847d0d9a2bb45548e4b13fe2814663895b1be62ed4743912111e6372c16782d101c6059c98753b5a67e52ca7b6d3d30e9a1d3c02587211eda2fe45c6901b06220d3c37d8ba117ce2fbc3f58bc31c9628144ad89ff198e2fe42f386cd15d22a946f98bb31da6159c34588f3276a267a987d30f0219406e5a28b8d17ce52bc5bb9445140e0d240ee897f1e953db63a6874f00961c844678f6d069e1bec4678b9f29262f945f687eb1782392c62b8a5d00963db41a7831117164f4c80d93d729471a2c45d54939782178c6f98bb0a7af2e7c5f28bed0fd62f047258a0512b627fc663847d15ca2a840258df31762159c89085cd276b0b3c071810d05a24c3e05f80ed0b46249c22088dea03722e46f98ed29edb2e2c5a18bed17ca4f4c5ba82c91c6207741ed8a0712fe0c7c193834301c635fc08a85f7295937ce2bd865b29491bee16a858110ce37cc36c86db0df64f5c98f4e6596620d245b147018e0202ea0e8c74d0e9e0e443908f6d1cca1c040e84e658e420e443a7874d1eda39945fd8b4717462d841a5901b261e28e443985e714e62f12987cbfb16c22d1c1a58bfd171e0e941618bf117d225ac89082fb0aca02fc53985b72945406e3908f6d29661a446ce4e659cca406c5fc8bef168a2e845af834b276a21cc2f3930ea76b2f9c3f58ba1147e315c725930ea037406c2bd93b49edb3db432d949314e6528aa49d3d320362f9c5fc8b8d17de2d145d08b5f17660b0c366834b0bd2385451c899f0ace4c3e5398bc2a037233c5f28bed173e2d745c58bb10fd60b0c98789ff1c96406a987d1210ace406e5398bc09edb191c9e992170cb639945948aa915da2fa45fd8b8f17fa2fc45a38ba316c22de4a068bb50d9a0e942f48e15147233f44b5912122da22947e8856b0f3e406a732d2171cca3d3ca5788cf140e2f9c5a28b77288a3db2732d21717ca2fb45a18b5d16ea2e2c1a28e3103ba0f6c732439187224db2888d2c1261d20c61da826d07290e461c887b30e9e1d343e487c70faa20c44178133258251cc888930f85ba4c3a888d2c10266105c0bb83e9292615ec95286432222005427b54938cfa1c843488ed3296551ce9df86bca8db4a946db545b8582) (ReplayFast.packedGroup 6 0xddc1d9822f16ba255c4738573058e24ca370c6970d261b848194e818d2e1a4c81986911782221c5f286c50eb615845a18e8117da1e647698b8b20322f943498697206615843ad8b431d022fb47698b8b056a1a441cf8721223217fca5683ef083252bc1a1918b16b940661cf86470cb619744528bb125c629242b38b5d1faf0b0c49a4ed38fd60ad43628721076a4b041d994b5277e2d742a689f1191231c44f987790ef6074c2688225054a208c05d85229d03158434b869320664f043ff94b30cc24eba6d5cc710ef123fe02e8be51b562fb40558bdb17f20c549928b9f073e2c8455087210c2639cc5c588ff24b22ec247fc7eb0f32221c362844d243a4dc423d847713e2312c6388a510ef21dec45282290caa194c47f4e73876a4b049df8ef89b5701745f280ab17b60c549928b9f17f23f5c5d89225178216049e092c11b561af4a58863f105241240a9920f00d2177c6dac26b109e30f26d5c05d17ca02ac5ed8315264a2e7c5fc8fd7176248945e093c125821d9433093bf1c4e09ac619cc3305760dbca708418862b02ac02e83151b561a4c34b9033056a3884a6387649b570c5405591b11d012aee5cf865b0af62f6c5f286c50c76534c2688bc10ef236ac725431580ba2fe444380ab17b62f943908abb17da1e6418a867d0d221a4c34b8ed320661d6c15a8b431ce62e2ca5683ef08260d0c1a78db49ce71a4ca5a84169b9b18ec6e686409b6b2d741d2918a957701745d88bf9110e02ac5ed8be50d8a1c849e083150cfa1a443498697178240cc9138567056a2e7c3ad841b082e529c5a1834307aa0fbc5c58b7505924062457c977063d0c5605593251d01017602e83150d1f19946da837b115234547398153266e2a2a18ac05d119e02ac3908be71c421d945d0868f203649c433e86910d261a5c5e191f908fa2aec9c38bef1f96392c457907f18ae038c51b8a5d220621cc45d831516ed2aee34b869323f21b869e092c105761ffc32d860306de1b0455d8419105e1b82938c05d24b3196c9fc4fd7a782336c96092e302a60f4c7138fd6a03701740558e211d03539c3b24e218cb6372e2b085ff0d81325e0d5834b05f23efc4b789691472312c49a925910e501766cc805c8c57325c736405d9d0219f405588cf0e422f9c5ee8bb30d221a4c34b86c5178647e42f28567056a18ac9c38bef1f963b4c6e5875b08fe2d149388417073e017480d94af16be0d2c71054af869e106202ec5670bca2c945748aa525820ecc27f8b5f069621cc51c8d17198e25ac4cf90f913a252f402e5271919e0fbc1f4901a8c573a0434988cf0d2e47e415a8bb30d222f0c2b385e501562f745f386c50cfa18ac9e094af294e2e349d78765174211f470982c329ba49c29d7c60d22313db663889f09d033a043158f6d115220bca394f6d8f9a22a2740c62b0156233c5f38bdd17663a049d78b8d29be536c3ad8ba11eda539c77c844d0d8a1c84a7254e78576531aa6fc8cf1d022e349d780ab17ba2f9c3628bb30c561c8403394db0eb62e84347844d29be53969718b5f058636745e194e38d7a152c9a654df8572531a740c8cf0c56537ca718ef900d204cca398e810a6a1902a71c07f278201ec96f8069258228c442c8133048a0e6aa6fd4db05760ed4a6354db815618ac904c4c10ec918ae32f92090c5619f432380ab119e1c845f38bdd17661a4433086930d2e19749df82b9178647e42f28a5717421d6ca538f4920360fbc20b8419073e4b8c1a18e209e93389c3ff8f48a94f4b04a5352098cbe02ac992876529b6191c4678721154a2ba45928be717ba2e845d993af0cba4efc15d868f0d8a113412794df17de3f2ca6392e316be48244ff8a391aae4ba45e18a7316ed537e5d0868f05764efc3308b8d0c8e389ca6f8b5f05860dbca63841904d629dca708bc30ace5062a70c5810bee29cc35f8f0d1052123c3c5884f0ba9537e32e94dda5c6353a7dfcd1712d63efc4cf54dba64a02ac3b2865d29b30aec96094c6a9af0d8c0e08218a92315ec2d84b1390ce0d5c573cb1315ce5242a6acb7f05862d42589c2df1625534e32d94b120ea196c2bd8f9ca9a302540488b0908fa12aaa49d2c1292514a6298852924bd533e17a85a2a783157c9e04df98b4e167c0638df8a99b0eec0e082d7060d532e36f91cd250b4a140094b1f833e2c7a942c7ff28ad3f5e2bd80670cb6336c03d8fd704964a12a64d2e3298f0dbc20d54c58dba13cc55854c389d64532a60c15900d152fe36e84f3239a45cc10a4f178dbe0b8c78b54bd858e30c2a5dd14d1d9e13ac96053e185ca4f82a5cc7f509021c52a5bc1ed066d52d61f483eb20652a064338a80a06b004481a54b39c4e4de2a57d3af110e47e496093c2a94f0fa420b5493872e0e5409993d6a7831edc05d93c0956f1b7455b542583b61fdc4ba53d7847a01a29e0c7b709d6197429153b5807200dc38d530f8e4210fc71b80ba985b09a461652f1889e1eac37652eb8cbe421296ec52d1ce14b5e1dc88b0a5ab15842f986b6a5570b044cf51df934a11428d8c65b22c144d60d591e8a08f1674180503197c627cc5f54f9780ce4bc27b6c5e1277e1aea79fc55f00d13ad65bd85e916f9314e5c287eb170d30ae06b8a8a8157365c0554c0781121a5c7404a718f8a364a055c0ab26d928be46d899e93df071436b8ff70e19)) (q (ReplayFast.packedGroup 6 0x4e9493844b58aaa152425a86b8a9d72e345d98bc316ee159c1648934a9d3218c92e54e590ca52f446351279716200435288cb10ca532c5ba8bed059207743669121224d538e40183f51195538643294df1192101481954df90ca100c46454dd88024f8404054db8cb61af29bbc6cd0b8d35b66b686bd0c76157c2ac93769adb4efc330865d0f920ae46848d6ca9a7138c0345079a0f22cdc1a48b68a9971fec3d991cc87cb22341f24db79b6e2a2c0b7824a849b1b6c12651cd8dae4eb43c58a6b0e19307618b871a872313c48e68391183947ae3fd87b523d623128eec2c9074a47728e6ce27239952fe465816f24e152f6432840508061a948194fd7912e3f5aa5ac2c9133d4ede39088c9118a0fdc9db45c7946e30a451f8c5714720d240ee82c90b8d52ce3ef88caa95f41fc93854ad86962b0aa0ccbb30bca2f0a9b8cb1529a22c02846c013002a27aa839c3fd20e51a8e351908d26e129b63ce8a6c83772a2c55f830b03764a92a07c71b063624d29d3c65f274d42362c08863211a1bec35288c9100650aaa04cbd5175211b45dc53b78fbe200c79b80130022005497f8a2723ca27aa6fbcbab174a47945c84d6d9ada00546fb53a7a74e214419f53a7918a208c4545377a29213da9b8c5810d46218c84686a51192200c9889138a64f21943529326a67f2e0c5c38b7b16fa1e646ec53378806231a993c865118a23244019323880a47e2988c6a302e605bc32288630df64eda946c6950cc21af2943c36f08313c5e1ff8f17010548064329200a4e315ec31f824b0b6d47ae8f58c41115107ae36e84f303d548261358c3ca3d7018c3fd884f250e4a328d8c7fb0d2a1584462883b109e2b6a482c0631209462e429830898c70fd4631508d8d46271a83fc3f70d4e232a55bc587156d3b1e07a803c9ce720bc3dc94728157031426f405d9ce602ac02e875f1d8e1d82755ce891d5541b63628c8309be1bb280dc39f1161406611e91ea9ed30a640ca81f29e3b04ec0424ed391263da2763c36f0092197c3068d8909824234349869723a24cec8104ec584ea09c410c4ebb81b642f2740c363079219a462081c1056e535c984830705b207cc14f84129ce701749b64e21a5224a924f3c5fb2636279c22b8ec493cf4c6c473932726e907960f293108cb301544f386589bd30d1c6f44df58dbe06726f9c647277e464c0e08df4992f214c7638ec494e719742ad86b687633aec5d7432d977e23445e1405d9b3201741d8875b17462ff4196867d01562f7c5fd8be90e421a443498697178a4c142f39227176a29cc5c78c9710e60d0c6f9933b2819325e32d857b0d261a5c982875b17462fa43488bc508fa179c33e8a39146e25ac6b18dd10b9e212c07194a522062d84a0683a505f602fc30192ec94e70ec402e832d0d261a5c98282b30eb62e8c5fd8691178a179c33e80ab17be2fa4362872107d229cc619d46710e529ce1f48ba317d22f1423e8aa9165228fc51b8c571ac641fc9d3906d0b9e1f7c0e980e3054a00341218b7917e21fb462e43b180ba2ff419680ab17f61d945a38a731dc22e3c5ef87210d221a4c34b8561260a0ad46198c97076217fc32d86c087632f145f48aed15522ca43098bb5268e3a1c1d88872992f0d245bc83ef28cd0ec63628a39147e28dc5208d1719fa267c62b8d6320824bc495382d10762111c45283a900c129ce02e80ab0eca2ff41968bfb0d261a5c2b09305056a30cc7108b4717be2fa4390934714e62d841a58cbb0a9930ce15a87931e4a1ffc41d4a738d261a5c98283e90766105a196cd990659239e30391ce865b4964473805d176a0cb45c78bfd1dc202ac5ef8be90d8a2fec39092090eb62e8c2f4844d14e62d841618d9d29c62f12539c0ab11ce4824a7385919df24b8a1d8c6c5133e0b3c1688d1725e219546f089b70b22237478d83b091cf01745da832d171e2ff477080ab17be2fa43628bfb0e42191c4738b61074a0b0c64b8b470eb62e8c2f4844d1ce60aec3ad8bdf17d21c849df94c704d609e45398c3316f23c7463092e89ce72ed45e28e87283123fe7dc932311b9239e9df82b90cba0e3e9718e24865b02ac19691b10eca0aec73994c6865b01745fe80ab065a239c7928bdf17d21b145fd8721176a0e3c5b088ff0eb60aec5d185e91bb2312c51f8873068650341f38418871f0cb41d994e701564822196c05d17fa02ac32e93bf25820ae41c78f25065a2d84a6388ff97be2fec5f487210eca2d1c2b0854d06961a3465d432d80ba2ff4055865d277e0e3c79293770cb62ed415c824f2582191c1bb94c7015601745ef8bfb0eca15843468dc105d22fa43628aa916521c844398a391a2e331c67e92f1114a0cb48c8933f1789239e03f88e700f64b0451687b729850e3e1da87b9047a52fc8f5838f11fe28b40da9409073516462238591133e0b4416788dc91ff18cc09d94551459239e03f807b145a09141718ecf073605bc0998e272995221e171839a80bb366402e46e1905e1af218ac177082d0abe160888f0d8a06ac1a28e311f7e27fa117c29b072d0176055805d17b62f94362872117f2221c18a88ff0cfa1a443498697178240cc13e82b51d021d945cf922708fa2ec43708bed281e0abc3cc87eb088627fc62b8d17141629748f4877b1176094c0bf83d5045e2e2c1ed8b7506ae1062117cae51542) (ReplayFast.packedGroup 6 0x4e9c0d7c1af29ee06bc02e890915761d943808df2835f242499281ae849b179443941af835e1c8402e89090d46362c55d824d27a62e345e18be717de50645bb8b450d9a0d242e38872849b01740d789091b162aec3b287010d464f4c1268b85167a2eac5dd8b9916de527c1a485670592538c6b68e15105620a4400882314721af479b899f277e0fdc361841704ea1c32126c1af00ba24246c58abb0eca1a8c390824d177a4f245b88b3f069207746b688730fbe28fc62b9262849b01740d789091b162aec35187210d9a09345bf8b311cca2dec75a948316c5093602e81af1212362c55d87650e021a8c40993d30e42538c9bb8d6d0fbe20ac41488230d7a4efc1268f4f242e30745c99391174a17a49944c1d983a30045b38af9157a2d9459785672595093697181c7049935b6a718ea320fe35b2965c47d0d9a24cc49a91211c2626c462b8a3713a64d0c38d8873194223cc0fd81670a09307636682c92596159c2f28933126a448462b8a3713a621cc1a48c1d16654b2e59a8b910692171c2f3887295772aec484874f0eb60174838c57b0cb618ec83a8df38cb64b2ca574abb835e24243a78e7f0eb6017435193d30e4237cc55d8b7f170a2e349ca933f16f62e0c4f8847d1b1632246b1893516c634ac18d88f29be71d3c73f875b0d461c845d68be117de2ef49e48b9b17ae159c23e844d1b16488c5b889d313fe28e44798d2b062e21ca55dc1af12121d3c73f875b00ba1a8c9e987210c262aec5ee8bc3154a2c949938bb328322ddca758ba1089a159c16489f1138a1bc42cf85a321fa379c130814d829a196255dc9090e9e39fc3ad805d0d464f4c3908d8b157630d65ea8bab17762e645b78799089a0b24a054abb835e24243a78e7f0eb6017435193d30e422aec6008f3b16ce2da45b68b651bb2486c22689f90c8e26cc35e854b20e12aee02e86a30eb64ddc15d874f05922aec5c98ba5177217a43cc8dd9189628fc97494c916a12aee02e86a30eb64ddc15d94e30e9e1c8461a85671576448435289ff276d30d65d48a85160a2e442f38df30ae24f444398a3f146e315c6fb87df18522a14465907f07aa53e42928c34a7a353240c853778abe197435e4df388fa179c3cc912121fa274c4ff844311e6328462e8d2a9577159c2f29121126a274c4ff8a39138a21cc55d8c1d88fa30744794abb8686214c15d832b1be61644a634909835e4f4c02e8721121225046c58db7224e496ca728abb26ee23545e18bb316ee4f445a25377977e2dcc9bb8baf168217941a48872a9cb2e2446a8b8ca4b72fac46a8bee957736dc39086cd1576536c46a941929d628dc92d54db977e52d45d785e51472496e43983430c1a496a893d32d20fd36de5f188d517cd2aee3668abb11aa2f0c5d98b771742159c164847d24092aee5df8b73296a2ebc9cf937b0bca274c4ff8a390b9a307443941afa7a62f945f686cd035e2aec8938db729ee1d926dbcb4300ba1a8c5e08be50e021d345cf847d1b6e20a4a6d4db79716539446288cb16ea213c1ea8db703ba49949528a070f9225fc3868f4b038e53861a28b5ca24f2aec5a1805d0d462f045f286cd17f22e2c3908bb10ace449c5ed950b0fbe2004a708b75059233b2a85c7990d9a2c8455094e511962dd41ea82c903ba4484499897713fe312c19393431a56320c07580e9034644aa893c05d0d462f045f28b8b0e421c043a68b9f08fa449ca708b75297f0b248069264957701743518bc117ca1b345fc8b8b0e421d6c3a78b9f17b61e649388bb10af6196c66d8abb0c761f7c83a94bea4e311f42b3844d243a43f43ef82c929ca2dd20d7cbed17ca2e2c9e9805d0c262fcc6c58b75059224245d88941178206bc2b3916916852506a8589c692130174a7b875f0e02541c938932d119506be5e081f505922fe43cb8be50fc21b345908ae515421c845d885671fa6213449c9205224224cc506847d090211fc4ff8c4b0ef21dec5cf8ed10e2e08a4115875518ba2f6c3768c831bce39c406189bf182a250402a8009035e031c08d89089dfb18ec77e8644989b0b24626551b85864812a8cc6d715624efa7acd00f1eb102ae06380aaaa2f26241c0535790aa18bc9ab8acaaa2b0fd41fb90329fa73f4c5e05513838e1c32a82cbe3273e2faca828b5aa29f2e145c48b7b170e453c5bf53cb838a4f2a549c65f2a1e4cb419f88510b1237f44648a932a2647ea19fc65f067d544e2a08640986b2eac5648b05174a30d45b344ed81120064276813d0c89544632f84c0aa1f197c751833e9ed73dac5aa550d8382523aa85d28923f6340aa84c5450a8210f404252718cb649c2a83c65b1b6d12d640284f115624efc25a4f09900a3c22488d3bf122218ea840d3bf10a218ec27582bd28e52a2e380908115161d9aa82c6cd1fad4a262a29288a8db1914289863e951715eca8192a528da2a2c31d84eb1015540e0e18fccaa03134479054ff86c627ba790c6cd1e414dde5df8beb16e64ddc5a04ab189e22ac2a7ed003239909367e6870d049a09eaa7dc2a307ee53e69398f37002a004c97f80112276223451a89eb0592159c3628934a9ef196c260532390ca23241519322a9eb13c456551eda93a03dc16a91eca9e705cc08a54f186c606dc18751678592459aa5ad39f296a2dca9abc4eb26ad53be1fa83f723f153b615b8410a74b))) (q (q (ReplayFast.packedGroup 6 0x4efc56982b718fe04dc27893b2826f19749df8645026e17bc0f8c27903e106d69df885510b216242c393570c5e4fec0da945528d609cc13c880f1e1a104a43acaa5164a2fd45ee8bb317422ff45e187e5029913b621281ae84df14843ee41cd835e0dcc0e6420d8f4647720f8c20d082d07365698763097e06bc27693bf03e20734522827704de064c13a878b28aa104c2a082a327e907c633093bf035e2b4c3b1860b10fe213c428885303e221d453b942904e609e42094875835e19749df8ad327f604dc278887504e6420243ac875055a4eb420c48758ec64fd456f878b04d6106a09bc645159604dc2f7827304f2104c15184068bdf51fc3c78f0d04d64e620f8c23b033a07c414982a1053e30f420944ed95a61d8c0d788610c1621fa25fc4bf1e7a1c04a0144bf9e7a12fc27681af06d6441a276c1af097e3cf456993ff035e0dac3ae857b15a613b483a9439017618ec22d87dd0b5e4a42276c1af0eba17bc1b5857b15a624142768c2b27f60b6478a92cd10ea16c433192e2985730ac16d80d724564a92276cab709da124a25fcf3d035e2b4c3b193d1097e49c2a05d4430fc22fc2a01d3d1035d4ffe3e993eb81764f462bd865b274f18042d85327a2c606ba988c01327fd3e5e97184149a8b351438a4f3d835e3cf43808ad31f2e454289cc8d112813e5e3a8884f10a2214c43b88751f2e4efc31d86b70a6a143c15e494197122fac366898e8df724344a089c7262247fc15191388bf317e437d91f5a3ea2aba55fc0b3157d48a62268ba29e7b3cf467981ae9e7b2b4c0d787210c263cf45528b2517ea2f745d98bc32452217446287df029a2e843058d20a4532f745698bf5164a2a940d787210c262ff43f2814d17421d74993414d8ace11342f191e5280627fc3d387a502993cf656992291e7a4e9a914c1af10ba37241b58c809e7b3cf456981af0e424c9c3ae93b711a20ec45ce844d24514ede5da8ba3089a4faa79ec1af1e7a46c456993a797b24e564688bde9e7b06bc993836b19023cf29c7ca7529f60054009801113e200745138deb14693cf6569938b035e4c9c3ae8721084a3b84362938f0f4623445da8e8717462de42268f3ca71f2efc5fb8baf267f48945ce532980ca019c275865d12223732993c1af15a61d8c30583671a4229cc4298d5525c60c1c137841aa597217448688c5100a53ba4c7cb4116e652d44c751b190ba243446283f507ee2014846c01121192b4e0d78ad3236149c606e916786da182408b45ef90be17bc8b351b1835e1d5c8f591d322ca46c292fc95b1271474e3ab875900960dcc30781150d7e47440b994aaa3630d6c3ab87590096183c08a81170d7603cc33080e0963f113469c82bf126a27c44e28c85163e168a69cc44d06120c1c05f819f1a7145964309150a183430459b414d998e0534704502ba05645928c1cb7d175a2d9c5d48b35169e1e648ee516597262f0c5de8ba51772459422693911ac23c6a569c65b15a540ae73f93d30b8a40ac8c191d3288a355c4ff8c571a2e50fc92f8567089a46c4499525fa8922df20a6c14d0b4547ae42f85f522cf160468e85d520923bf22e2c5bb1cfe4f4c815918323a6355c2e289ff171a2ecc8b38b76a3a72ccc5cd8b9116f62d942b391d31c6117166ab89ff140e315c4bf8a5d117617142b39225133e46c65b682c9170517165be8b67271e0b2419385c51265460e5458e7318a61fac2b3847d167e52fc5b85165978a1fac5de508184f2106a739cb9b0fd62e8a61ac60f0d6d30767c18bde95172eb43f58bb489c70224032865d09c637321c8ce7f27a62e145f08c3517cd06be02e81af072247ac32f95110ebe24263dd88a8896b2014a8a4391835e0e4425a8a8b29ee1d7a25ac391035e017439089090e0230743aa84b51ce654548c188cb10a2201c84090329ce7362c6db94e51046460c4658d0310a21f7c403908125fe39cc8fc508192223f34838c26f04ea105a739c88d11aa2a745708b1d175e2d045b985e503ba0d241648873147e28dc2e38c5718521b3c368871d1e960c8c240934501d2237a60ec9090e020e440d7805d0ece3074739918310465452739d503210130760d7805d100a13c4a8c8ea30c75242602e83911b1606bc390875f096a24245508ae516422e2c5f28bf917622f6c5f98b75111a1e8ca8a9183119621443ef88072066057c488824f1d06030e16486c50ace24cc42690fd18ae113c22387150e2e3b4424081e118ba030c60a490980ba06bc1c8875f096a1d846c58db729ca208c8c188cb10a2201c6818909177e23545e149098e42307446a89091be717945d74c1da3f2244455dc2b7250d242644688d5273e2dcc5ec82c90d8a267ca6d8a39122221cc15b946690470fd41fb94ef0026004400a9164896b201425a86a3909e23121c8c1af00ba1fec465839129ee41c43809506872301740d787fb11960e4473986a3017647343b246a39ce615848d89472872301740d787fb118a219435187210eb61d3c1c88b8b17ca2fe45d88b9f17822f6c5ba888d0ace178c362844d24e20b2449a889f138a38221c8c05d0d4606bc3fd8ea3118a213c1c8875b09261d3c43288cb278239cc23893ad156e208a047c5e5011e464a411c7fb057641fc41d94ef28ae53e479b801125fe152c4d68a2713d628d423e925e835f06bc02e8a9300ba) (ReplayFast.packedGroup 6 0x236438f900f14c2077c46f49f7a8062dd45e093f50d7a2e7c6b6853b105a11f4a8a841924ca0dbc5a14121a01a2e2c06189f70241165e507893282431b8c1618bc11762159c5f28ae516422a845fc888d074a24d44268933133e27c4524897f12ce315c4e9942917e6478c5ff87a325e21e9c37688a51b1619542cb8b7511c241b4650934501d20c9c0f08c2502423052a14cbb117823cf49928b9ea84b183435d4c038c1a1584601540b8f661fec46588370f1247342b0941aa8072194a5e88c8a7ff267c4e9847d0b9a059c4998c57194204dc38d828d0a654fd62b0860d28a1480e06385a08f4f1e9c0d68c8290eb223443a40618e520182555c5e515550c76398831ca3db480c8f6535ba0424d6a913c727244d229e4538ee2a4df1d34937528f878e4a3a8f2c72723c94fc639793f0a5cb15a497253599026502a8ffc86323fd35766ae8cdd210936b62ed8dad19a944a619080eb01d24d620a6c739029901868948060a69b178c9a64aab804e2aaa2e3c7330b8d481e36692069dfb0d9477e51ed86d247b29dec84928b5141e2f18506a6b7388c9ad53898dc64e2294dc8652535348e3948d22a3a7474c7ef46e1a35e1b82970c09327794aee1f492ba891b0b5c246431385c60c4a541c65d150545162f292e081ff15e407f4c95802a4512453c8a719294a660ee9298a51f018c947510d85ae44329b2c3e926c94fb639494249c2b17a470a53438d9a4d0a6b9c3531ae54b9644592e4992f216464b4ebb8c063aea7a4c0631e91279e2bc89e688db178c2364f17900e3c5a9e7c2b729ad244e3688912a76f1f3486c53a585865172612c88d18494b6635092d89e8f218c7a34439909e10e292ec57924b94cee1ab933aa7331c94439531d8b764c729cac5f71f692b5e4328ad6a53f219c94f52198ac24862822c34b20893cae36f8f2aa71f1a54a8746658cca524296ec50125b94d761a793eca6831a6c9a052f385b24bca930c08b24c139c62808e70953f10bc54f51af84f246ba8f8c36f23e106be43281aea6af1fbc0f093a0a67f0284118508ba1161c22993ce7f133d145628a87d6a59b217c2fe8880a5970bec7eb8968a523316438e5271a37a0714920c223043e0ac40f945ab8ae616aa8dec1bf23793d7e2398f5ea46b1474383522b91a22eba883c6cd1269414e8839052a43b183c89c51eb8c1e46c61b68884a0a71b5c3d987070e12506c829513986ea2212883c6d70f661c1c384941b038606e493d508ba8364206a388a6b0f1d3cf62f185670d8a3cf2806c0c31fbf183c7c64f3da01a159c36289331896113439391e5269a1bb43ef92409dfb462c125816f08293a0639491e89cc70afc4258c55061137de362844d0df50abe39482ae9b9b148428c883e9b930f1c0ac918a9b731cd459d4adf95be2f8a6aacb550f2a2d62061c0c313ef197c4548dfd0cbe3f7c66a8c650a36525c6e646fba186167a084c36b25d6364c4a78e8125a631046908109252117e6975836725a63722276c70127a1030e99380c317ce2b4c63541af918a201499140c381863f740d740c3835e030c3a9875100962b4c27684bf8c1e0dcc949808923a107363668137a01a355a061c0c329ee030c0d7857b0cb64f449d29075209d030e56981af026e217406185810bf216040d7885d0df5030e25f8db9242e04dc56981af039a1d740618bf517ba2ecc5a28bc316be159c96593d300b62fba061c1af0eba485c845888d01862f645d48b3b16da2ee42b391691bed030e0d7875d2116485c42e872113ee1e8c731890d118a0f543ef87a30d8a1d74390888d1dfa159c87e8937126a267c0138989149e27c44ff8d551a1e4ed41279213074a30942a688a515e22cbc32a80c30242137a77ecb51166e47745b44e6396fa2d3c59a91dd16cd27de362885d171222344fb898e839b04dc0d7885d15a61c8430981cd154a2c945fa8bdd17662e845e189f7029907365698db9097e485c09b81af0e4207345ec8ba917062e5c5dc888d08fa159c9028df7a3622f5a0e6c137035e217425f8ad30e4223143ef81cd0f4637dc5bf84c189822df26fbc72115a612fc09b81af10ba23143ef81cd0f4624341fb83f51b72485c446938f0a8214ec9468dcd0c8e37dc7318b5117260e946e18dea9cc722343628567243624dc7318b4c9bef22345a78df7074a27fc67e88a49b73362c09b44c1a4422dea0e6c6c517122efc9cf8b9d16b622348f282c3201904de27681af039a1d74260865d026d07c60f88c7f91a22f620f8c32d11a20ec45ce937b243904de2388136839b073456987631aaa04dc2b18db9017600642c3864504e607c2615ca49114921d616193950d8a23443d18b471d0e42b42a644c1897e2b4c0d787210c26130443a92170e4230ac5df8bf7175e4cfc5ec4c2b9dc24e5436288d10f462ed45d18e87089a43f2260c85f0b0218ec8249234839b2b4c2608762826f2b4c0d787210c26191c09b93b90cba13b40e6875d23d629dc56f88d110e92b7e5df8baf17b2486c5ce4a77a76e2f7a0e6c4bf15a606bc39087630c16073442f8581246a3474245848909ee3bf20e6d21727a64f3ca21913926ba2fd20dacaa5164a2fd45ee8ba1178618bc0a64137835e07341b881cd09da2b4c0d781b5026e213c63f4905853e07ca317cbf50fca2ff22f7cbd90fca2f7a09bc1af0eba)) (q (ReplayFast.packedGroup 6 0xec45268567187a263c8c1937b11a2178c5ce498f892e182c7c288850e42263a61ecbdd184318bc3629230931f159c16488d115c22a7458e8bd916821b140ee899f126a263c4a4897713fe27c43fa923d0e36410407580e912164b8489588f9034600841014875a8622dda388c0eb184117160848a4d06ce2f147438bfd17be2de45fb88750d8a0b243d187230c163e144cf893521fa34844428b4713fe27c421f884f10a645a46fd8e351a1e2fc423987df033e2adc947946f060e30f4067824114590ec61d88bb48723042480686970d26276c1b389a10b8a3cdc38883910e423c3a2e2d00d0d2e1a4c4ed85c51d09276e1b3886105aa4c0419c91ad2939171680686931342042434a83670d2e17145dc92ff17261c9c3888f1120551c4615a87ff08364b8c9e089fc8b8b40344d081090d2a293433e856710ea171423685e313a6276c4ea8cc712fe296c6828e9905920f6c4cf88bb0d8a1b3c36887110fea1fdc5888ad5247a03ac0748c169d332ddc9138b6c8b8b04241b3900d0d2a1a4c34b8b6513ee0f6c78782b50e421d642e293c125c6106a43acbdf28262e8c5bc86c510e93a164d08367103a0ad4742886126021062742cf0f0eb2012c6c9c60f23a103ce806869516c2364c6cb8b5f24764034349869701e5364e806869516c2224c5a78b5116ae2bd453c86930d2e184c5aa80f316b64014468814d16be2d347a1860b1f0a3ddc9d54a4d911a224c5fe49a18eae47aa25ac8c9096a23124a2c1c50eaa1c2c8de910b08b23a62352c9450d4a3a14a8a9312928b232435295148bf31b5c82b41099b2e3d0c08485f8921327fc932487585924ab226dc36b1da907e63c98838814f184c053812117622f945c586970d261a54819805d03f21b143668bdb17da428ca308333856a1ecc3ff883883f31a545fd889300ba0b0c5e0856717ca2b94590867d0c263b4c7e9893513fe29645068a4f13e207e46d68bdb1b322fcc5ff87e5149a52e445d847f20862684199850d17d90cce8e08de709b507e634a8bfb0d2e1a4c819867d17f251841d285671da6274c2368b9f0586224c49a896914b227fc13e8ae516422a8415a85611d6620fc3ef87ff0f2622ec5f688a50ef60f6c1ef86530caa08a4116890712063e044a28929090252e483d871f05fe07e40f14121814e1a5443a8121170a2e3c36286cd17062e1c4848b8d27ca0cca484c65f1211048634a86930d2e19f4829812127ea2f9a090d0530d8a04848829377230649b402583731b2549b63a98fdea3071b1463f510585d203cc6b48c7f98fe2f727c2c37124d90486174905323061b4436786cd0d8a211c5e28aed15522ca45fe930517be2fc41d280f31ad22e8ca09846d13a6331c4b58099024244143de82bd1f0944166b486c328e207ac275941b20c61c1c0cf8753220a012c1a18d938c1e3ddc8e84d698c161d447c64875814e1a54349869710ea2eac5dd8b8517d2159c1618893126a27c49fa8be70cbe365c7a18d931b3237f45ea8be117c633546eb851b1ad22e629fac2e901e631aa43ac0a70d2a1a4c34b887516fe2df45c793f50cbe365c7a18d931bfa2e0c629879319aa488428d8d6916f54fd65c682e901e60cca43ac8752073197c45488ad19aa146c7c24d698c161b0243ac2c3014e1a5434986970cfa0ba48c1887517862ff42b388931272267c4ad8a5908da2e8430580f30c5e22ec7bb944490eb0ba434b86930d2a19f48c182c30c2622349bb93ff0ace24e44ad846d10ea4fd45ce4875911a0b0c9ff85671266315c4268967126a25a44f8893912b60e947ef87210ea21d746b493b510ea2c745fb8b4117b252e40d5904125e21bc417f90111bc23e042cd892d20720e029ffcbc511a22efa9bdc5671c2611f49bd93f591a22e8a9bbc2e901e73f7c1b9860f03b21d6402591d1022e0454079902101c20ad41f79476a3072ed45d9881d11a22ebc9fa8bb511a22ebc15a86e323064dda9facba927cb1d2c7ef53779fbe0dcc30787590832012c1f791d0a3070ad43ab860b1d66221474f87ff06b6460a8fecea5168d414e6cb8f431cfd3c261fa91fc98630fd4989481d8022005440e49f7802200540098a26903b004c51a4815a01e41b225cc57108fe384a053c613018640345f280a70d861b143668bdb17da428c40a936d103a1aec35e807b0c1a12e438387bd217e0af431d853b1d45207633093bf20063c24a8a90710e11205636286cd17da2f6c17489f68243191c9df85a1201e093c61840a7a01a04845ed8d97201a04845ed8bc117622f940618bf9014e4db45f98b8b0586159c446899f13a624cc62b893514920e945728b210c2622cc6c58b75102a1aec2f0860d173e11b439693fe902b191c9df88a5102a207409b8e35173e2d0c6b6c2b7038647c2053d00d02422f6c06182e9014e27de9929052814f40345d88b8b05862f042b3888d133e274c426896702422f6c5f28ae516422a845f689f717f635b499286bb0d7a2e7c9bb85e10ab211f42368a7f0b9a22e43458c2507ca0464053822d0456190448784f7083a238a6b6d00d01860ba43238661277e1f5415c8f0510724c9440893e5054610fc20b82750e1d27de409900d17622e2c1618bc10ace22344998c57126a27140908bdb17ca2b9455082e91166500c5ba89f7264a191c5cf93e51ada11f42f184410fbe) (ReplayFast.packedGroup 6 0x2f9aa0fc08909e24842968c75525a150560e1821a8a7b14f421a91ac919b4cb40b788cc827b01942738081027946ce0df91b2934b2fd45ad83a5171125664ac89a4a8072fbc3638bdca7f72d6c39b8b54a79b0fd440388caa7830d145ba537b9d0a40ca815c865205534b65d08bc31a5a2f727e6c1c71f994d962d5899e89731b3c25c4e679cce219489d53358d2a496298cc72b0e622e720dec6db037a1c2296fc7250e622e5a95ec86506813bf69718efca41b32cc25651b58e862e5a39cc73917b5460e5fa873717b945265f68bdb0f322fe289ec73d0e7e2cca621cc4316c540ae20188cca033182476a4e218022005401d49e381a216d2440c6090af6473c06e836d1c4218241b689e30176220237ed0750f1a41d437e8790a01b18248ac4fe386d65332332d0950cc93cd65fb8bdf0e722e8a739d02b073939ae22681ab1665380e11e87b90f1532768f48c9c9b732cdc85d8bbc9b2308e41cd4d3f802a004c9e04c9d9fc62e6a64acb5505822db2522c1090d2a403442e9146914f14dc35f463188fa43ea1c8d2c1082908567398b988243178c73541099fba01ea079d3351c4e1e3203dc86b00f6085409080f306ce04244d085c5072218c210ac07b03b201ec3058f85042a1bde76583b306ce0c4e9b292f70835085664e807b0c1608541f583e9192a1a4c2aa86be842b01ec3058f85114e08543498697192a3cd442983131fbe21dc95d92c10cba1b02189c55b25820ab49bd8068842b01ec3058f85114e36e410a87d310124f8453992c11e6a213c4298639072a04e40998a4500d20c4c37b93fb1b22325210ac07b0c163e144538f77042a380c3498c95048634fc79a810310a60e7476e83609e6b01ec727c60b1c5d380e03d860b14e6524c4298e2e9b7335a403d4d938d9a1dea6c8c555090e4524a1d42158d2e085269fc2e51a7d335e2ac8693107a30d615c9472959736445658b9695bf2ee45cb8bd516da520459d407b80f63c4c025842523a61a5c25f4acb9b722f5253bc853109e090c69e41cf84ee073a4edd3bf282918e642891b50c7d12f600a801100264bfc4fb8f37206a28a42b3847d0e6a44f203dc86b00f6048480686930d2e03cc4ed84bd07220424318cb8f171223445c644bda01a1a5c31840f381e62d2a03dc07b0d261a5c25e865d0cbe4efc64a82ad855a529a25ec07b0d261a5c25e8e890c7232541f48fdf06e6183c8e88763042e106231cc07b0d261a5c25e86319fbe0dcc30791d10ea6012a25fc3731b2512f61f3835b08324014149949c836b1b5c11e90030f1d01fe30791590ec621ea03dc613186a01ec03f83b1277229dc0da84710c8e234456f44718c1e1aea03fc07f10c249b48c1436186e6183c088407f99ae012c1b0807f277e335c02593e10c6212f425f407f99ae012c03f836187ce12fa03fccd700f6202403f918283e32fc479a8b6080ff01fc16e835b097a0d848028d0d0b0e02040ca935480f730d4565807b0c260ec40da86470cba4efc960901903e20fac1f48c950c72215436f84708c730ec4a1694f50f261f7c56f88d10c7107c69df90191d9e18c4238407b986a2b2c03f807b27f607c41f583e9192a13c463a8c6b8a761af20f8c07f00f64fec12286df05c6184c1d881b5297634f43c987df0c7207c46354acb9c062b2c72784f11371460e02584be9c9f01ec03f86d72912460c3204acb9c061b5c33093bf200608f4a1694350c662caa55bd3bf25bd11c69fd86dd09e601ec32e847115962adca8484928c732fa45e28ba324422f7a248cbc317662e842b3872d026d0d862c3849110b201fc72781330c7248341b0943b0aa601a42348239037a0e5413c91b286c321641b0944aa41b161c9f4920c9c9f21643209113073a4f3411f941f002512f66f682dd1c9e1b6425e9318a41b00f4a3e470b8e1609dc3834a7797d229dc9068bde836b2f9c5ee920d03693b7e43a8b78836b06d45f34215842a04e49f08a1d01010856043808904293b561ba8ede986b197c6fe8ed5257a146c61a4d619ac24fc2a00c1ab1f7d48ee5b0923b16bd4ffe03280630fb92a2e5458baa92032a6456e8b1912012a465488ad5162224029fac5210fb14f06020803d0bbd229e4538e8885670acc9d5c1e904414b365f38bdd0d8a4b329bdc133045d37b636d8dec845f08bc1cd53778f322d62966c72719094ab63ea8706a42b0dd496651bf8b1e0bea8d6c645242a18fa8cecb6d16e21e545b94d7781f635da885c51f08e100fe01e803f067934e636287271a71428685088a69c07442c70151838266400a701c6d70f7a13ac70193e928fd442e3de94c2a20b0b344714d658ace3592758c7c71d61428e03181c718f13a4e7498a2c9c071b5c3de84eb28e251fc70194012386191409d9488a0f71d4c1b5910aa0af0b5c1de91bf0612071c06c8068a0a71c3405d87089ccf388c00a9021227646e4733502ba2260922802c86105ba0ce24f4c47f13d13d0e5cd8735167d3c5e3538f1188022322787c039006a00dc8974ed5a33a22a2742c4011da9391674282e50276391276ac139143a021c353821529b93a6632a8e04842b13cc10a4e85900e090c78b86dd09e61e422e2c60b0ea222121c8d00d0d2e1a4c4ed81090d2a19f41c88c950b8a30f66358be6931f106c14a84148b8b09f408483670b8a0cb443a83db0592)))) (q (q (q (ReplayFast.packedGroup 6 0x38549928b92986b3cb497f4a8396d252041a48d51166d04f653886950186087476482e7266a3364428813d224e0fdc83f8e211dfa30d42f2856720fe1f7c1fb815f0d2a2a0c81588730e661cc45978cc116c940ae57c8a7d16c61b3451c8a3f146e448462b8d63242e0b446a88b2f0e664e8465089e91f3d2a0e2f283f70d2a2a0c43987330e623cb49928b329e5b0fdc7334a838ace1a5451c92112242158490b86bd0cba4b8c5414efd843a29c499a869505ce3b240618cd910a204f489383f716de3cb410e8ec91c4229c499a869505ce030c66c8851027a449c77e83f70d2a399c59e8e15264a2e6277eca71170a08747648b6f059238842b393350d2a0b9c0618cd910a204f444d912707ee057c42793d3147228dc663896b133e4c9c6148d630da61b547338b3d2056428c9df863f0d7a157c77e502b970a0b2456c8b15152a17942b38b571f823f44a3e932501322e62710c21d14e24cd434a82e71d92030c66c8851027a226c89383f727a62df45b3939d17564234710902b06860d2420c82bb166940ae8158872a11b1a5499a87330e622cd46608b90a0572d9c2e38e67166930d61a18419105a30d2796c3430692106415d8b3c9ccf0aec943413d8d2a0054009813c9c43179c9928b9099b32314733880d0ace179462d92731c46004c79b913b059238848908a391e5a0d0c1a48cd89e5b21cc398932513ed336666c90349d931a546c54e6798b62072538c63914e20cfe19f8d0294e318e4173889b043a1a545388a2907da232c400925a94e34cd4173821d0d2a235453883ed230a232446593e1109e2144400854112822ebc5df863b10620ed43238395047209a413395091d22104c21f8bff068645124a0c695128129c646a8639266a3cdc97f881d1cce005400880130ace179400e83ed230a39cc0998a7115ee00ac1a39121147221cc97487210e661cc4846903513ee1f5415d8ec894e30ecc87a946f072928a600a8011002628a2248cbad0bca2ef2173c69505ce340c29e833f8bee4e6a173c33f17de1a545f38a7101864f4c17384911e2f200466b44918d2a138c5c686cd266a2ecc5e1856728322fd439587e11b162ddca7582c9146e267c8b4849110e627fc5a28555068e30e49468b5f03a601a402493ce85cf0cfc5388b8d27a6087499a869501862fbc5f386cd17662f0c2b3941915d22a9459288b323f2057c3538b770592267c4bb89d313fe449c40988d729de41fc52f87df05ce1ccc3988b451742330615d8561082e1af48d7883e94e30cfc5384c0790020fb44654a71843a18e48fc869507da461446488cb10a2150431d865d277e4b049d8839492834efc31d94730c7d18e634a840102723c5c31c885128d90cfe10e8695271e197c19f88c9054231bc4a08b1729621504810494185420cfc10e8695266a2504549917514e24bac79b881d25fe0054009908d21a62bdc2f2813d0e4a28dc42c935b10e5250632f938f0716463c406438b8d2a0cfc464865f271e15049c6838b1bf90a8634a833f1192197c0b7939318ca301a10ec695043a2fb415094e317e50a864a08bf911124cd45d8869528aa2f042b38be50d9a537c5ba879707ea2324465885110a60a7414b82a11866030c0538b8b16ba0b24499916918962d0c1b18cc1043647cc5ed4c338d9a1a541ca92c1076619745ae863b0582134449b8a0d1e41250634a938f067e0a8c464421d8d2a538c34a8c3311362354a4994911e5a4cd406194df28aa022c5c4925b16e62ebc5df939f10460b2481586cd0bca232c49a87df052e0a844b4821d292e25041b18418a92f2ffc3998cc1168108765c482c9134a2d6c1a382f910e6067c3999319043a2d02a49d4e317c530ce34a94911866538c34a8a9317e930cea48869529be5154045933510262a4c92d8db710464f4ca0c86cd0e56232ca758297146e30caa48c69507fe2324465885110a60a741ca92c10cba18eca44c50f0d79515668182a3138d48462b386cd147228fc51b912118ae358c1648b7b0e6211f4a2a93e6867f214434a833e9d23213c82946a790ca1a9c74851ad90064cda27bc937141a1de209ec011235a4844008813d09ed507e4ad85cc9a3f03e468f453d8b0205cc0b7853d162d34fe0088d3e956313c4427885115621e44a0f8017048d0b9e1648ed113d216ac17388dd03c20f5c0748326a36b1fa48da548383ba081aa40cb69068e2d42a3fcb73068e2d6aa3ec9031bc2238c17380e9051551ce09994d2a8df09a4124542d838a4dba7b2cf65025146d60f089749ffb00e401a8ffd15990b9e48588dd01d20b9a869d2ff002200540099273211a2bdc2b3944514511d163a28bf3285a2f623a2c74521a62d0a39cc73917e62f6439e8b9c8e7346d439c8b9ea8d72e7c2268bdaa36b1cdc8da545d89124a2a50fca1f0ff1092e125863ea8b731e40e18068a8ab0c6c38d502b97d6225c5f186cd010e022c99a8a39146e52d4a8288652056100c8ec82d506a60ce2a28c0351cdd1c462b38a39146e267c6b186d120b61c4486b4a1b91c6286a99bc865266d512e96f8b9928931cf45ea54458d8e3f5aa1fd31917321d0c5f1543b857220e229ec53d0c890876024821c85670d7402482b2a8732bd48548af0a863012488d542d8e7e2d02621d217147228dc4b58c290646310c5bb529da35e4a72a14cbdd1a5e) (ReplayFast.packedGroup 6 0x160c21984f9098e1154971806903824f3ca1981f28aa30dbc06c8f0289f34eec21e850f0a6a13e2219c0b30b06122407c860d0092213c42b843328ba131c29c8d25279e156ca114237816603e407a860d06de012411b84870912131c2ad855095b72fcc5f28c3917d91546306836f1e060dbc06c8b16890f3fd401e81b703ca408424584c70aa24b8c18342378166279c10f875527761d743ad8c9926d902ce1b78adb01ee335c06c80b30aaa156c81083ef162d02ce024836f0c1a087c56d8cd701b202cc3ae875b26da1afc43283f30d3e47b2059c3c9092a08dc05981c1042601a42088455066a4c042438f0a99af18341b78f02998323545d74adb960e18341b7804915b6474202ec0c300b92b6e10f860d06de01240ba8f0301b212cc56d4c338792105256dc173162e2b6c05984550ab6131a56dc173162e05d43aa801b15b5301e2b48567176d2b6e2ad84c70ac61ae224ac1b705b20f249b7421f8c1a0dbc024821f011203e407b9271160e2b6c00d849495b718341b7821f1e0603dc024817324820c1420a421f8c1a0dbc781860d06de012406e80cf01b2087c0598adb0996121c244902102060ac49d5421f803606dc8de8d790026087c24591f695b702cc22a92e300d20adc56d4b17a5c653b40344adb956e0884208833103e52ade0458087056208846928410865b0cb45e2421f807a040c0f3c1b703ce087a558c01902052a8e1fa8418952705cc2034a838c023e32516c8a90a361b02513c53b0a8e1afa4a0c0a3029630ba302c0df128218142328d8315de06fc2be857f14592506513884f10a641ec4a08a718ea2181494a4a27a032250602580df22cd24462b48bd2915f137c2d1481d8b162912353c6d720061c340e381bf24f6144c034421d818619f49b6821d17da2fec5ba8bf3111e1f8c34886930d2e365c32f84b5178240cc5ed894f1762159c3638b5d0582267c02d8a59168622ec158869587aa4a1a10ec0c326da19f46cb86910cbe12d44a7821d17ee2fac5b98bd9273e2efc5d78b5b111e1b1c2f283470582366c49a899f017e28dc4e988730b961cfc39e80e316822e741b78ed8843b030c9b68d97096a197c4a786910cfa184c4698aa915da2ca45bc8bf117be2ed49a38e87178a50345b086c70f2a1cdc43982c1147228dc68b8cc712d6358c9ed86ef1bce27442e584470156069410e8639a3220bea29ec75524e1138e9ac8be8896b197c75542e7976a48a45ef413da8d62ec2061d335148a1a5409e82e701861a5409e853d266a12d427180a716ba214499495150c7112d60618695096a04f2271c0c3027a39149bd40c3827a1a5406182e7811620141738ab11189030e34a813d266a143429e84e30d4e4f3445789110ff6521c462907f07da213c00a913b24e600440098f3725fe2074061940b111a0b244f587a51e7a4efc51385610d79244634a850d115e4f34353853d266a2ebc5df8be316e6092c41185e51d0a316c5c48851111a244499486a520e218e47488b5b17b24ba436294b5147122be5fa94ef290d1a9e34a886524021a9c46287fb04951e963dc8adb1071138e34a813d0a7a4cd4286881309c63b2446a88231b6e53945d98b25154a2ba45e1941916ee4f3446488cb0e56159c16491f910a21f7c0af89112652093c31c8b5f068e21cc51c8a3f146e345c4b58c571852358c7e889e91da251f435290711d222f743d2844f254d1a961398279082d18e69718365082918de0e387088a7b1a542c088631a06515469f817302de347458b86450be64122271c50d1c8a18e41c5c8d523f10cfe2aa8ed685cf13c4402869518ea4fa455b8645298a3c72125c0152621087632c8de11546464a09ec695027a08741258bf310020b9c0618cd685cf1a5410e813d0496301c5f942a1a24222ba125c21d01120cfc34a8d8b266a04f45d88bc10ace08745f6881305422fe44448be50d2a2dd41738b8b09c6030c05382c916ba44848b492e313fe2d0c8c08363173e092c9df81c1056e47c2173c813027a08741508bf9266a2ec45e0856717da1e5c4448be50fc21a541f691851192232c9f0884f10a225046198831044a08e41348d932a123a44506843f17b62ffc31b42a18d2a0e2c549421d827a087434a9033054214f468142a1827a0874819863917161a9c5ba82c905422fe499a8bed17621a545e0856701862f9405386cd22422d744ff82e70d4a545483f884f1aa21f7c5a18e350e6a1ca45cf8bdb0ac23ac4851928d00d10b9e09e821d224e40ca09ec69514e204f41739289138d0b9e5388695027a030c1738a831e2e30d644d925a950729c434a813d01863c5c54182e711aa2efa541ca710d2a04f40618f170d2a362c538813d0186138c173889b27a64cd446a8db729ca2dcc36694b514722a0c1a1834706922d6c5a092e3298e092c15b93be95074cd45d785e510e62ffc3999319168215549468d6d00d1092e044869515062314751824b23152a0e29d8e0a827b087434a813d0b02218c681853d1a7d04f610e813d177a28a43538b7107ee41fc4068a8306860d2420c82bb167d2a0e51486a717c241fc40687df16e24cd45d685e50d2a2a0c59f81dd0e6621cc51f8c57264a498a541ca2920fe3cb4406413da66a087434a8ec9027a2e9497f8bbb16d21b341fb912720fe1f7c5418c35166e1ccc71a8c57147e)) (q (ReplayFast.packedGroup 6 0x28fc663899d18ae167c21f89dd15ee33ac89d8a6b10920e2c71a811902821f7c86d83ed1de129ae0079035204233ac89d81dd007e40cc3998cf110e628dc6148a3901862c3c4458015002244844cf831f14521b0c1ea87b30ff61c343c58b2314d527760098015002228d40618b0f133a192c4458569005644844cf8a290d861ecc3fd878909a213d4287851327be187a25eccc71fca267a1c5c0150026004401582c915ee33bc4ef403b838a32e2007c00f25fe17dc00a8013002200ec8108d88821315843ad84cc801f00fc8198cf1002a004c00889bd0076266c01890211c46042498280c3001e2c3c89d856f097a00741c58af700560d1c88e89dd10e628e451f8a37133e315c6b18f370d9e1fa44fb860d1b11277601f89dd206544760618b0f002a004c008888b112a44723f4cc9b0e5615bc6e8847d11e61a0c3f4438b8026004400a801d007e40cc4f2838a897b408471180150026004401d82bb097a2bdc1b1821906c6531c182810c897b12f479b8015002600443a789eb0d8a00fc81987210576042498280c3161e15bc8108e23001e44ec678802b068e21cc51c899f1132222c4ef8a310772531a25ec2bb09790426459803f20660054009801102123afc518850d1022346c8c34ebf807e233c81949dd8e563cda084c9f7007e40cc79b8109161e15bc3408f991452143446791f8897b005400980110076388c1b78220821300fc81980150026004446988cf04963664518403f99e200540098011007e007408492ff1e6e3afc98288d10fca28c42868a290d9a12f475289f70e5a355c502895b013640e44ee44bd80260054008803f003a3afc98288d11462143408492ff19e2449c5198f791eee28d4522860b23ae12f2893c01300220054084803b062212fa58bcb171dc5391e2a68e4705f1445e4a489ff0402206c4ba4ebf9c46408475f81090026004400a9116962f30fc58b511d946214345144ebf86b617f61f98336807f04240098015002200fc88b410980260054008803b20420dcc2fe8114807f408400a80131c460044649886115ee0d6c8168d0d007e0cdc4f589df057e0fcc6588ebf260a1c843ab9035112627dc79b81ab0d8a3de451a8c85021227c458785691269445e01d84bea1a733548484ab394e22aca678c5e100260054008803b204204541b980408c53166c17e40418bc2005400980112066010400e8cf10c52234c9a0508d81b6043a678c5e12066004c00880150082007497f85e519e228d27e1d0910cde09e44544cf1802a004c00888d5146242443378a2d19a911be33785b2808340cc2f08013002a0044020803b1f8633c451a85e50bd24bfc4fb86290e9a434c9a0846f0ac6147c00a80130022233c4548a3099e33f0c81985e1002600540088041007642348698cf127a9434e2b084c6a11b42342f08013002a004401d90210b5e043a846c5e1211a50bc9ea508d8bc2004c00a801119e301048108cf10c513f0e81985e100260054008804120423f0c4fb93d50bd218a451a8cf1a682149c6784fc38bc2004c00a8011008200ec88e45278022005400988cf1462143451485270fd63cda293c8d30496004c00a8011119e28c46ae8fc31b322c3c51a856915ee468c4ef82c31e9a14345148dad13d61b1c4cf8a39126e296c8468a3310ce4bfc79b85e50d024e6445d83d50a4d423600880150026010481083db086622ec4fb867d0d024bfc2f985d69f870054009801111a6233c1258cff146131762b886d3133d2c8e60d83b3027e01940a88d4b09ea2c8c61687b30f111fa60748c5d0e3a1c6c3f48fc2a0ff2d7c46a8b5aa057056c33d50198a2e147435e4ff58d7e045c2a593209e77217c4308fdf23a612fc04493b29e5b4ac42d94f2589ae1fb43bc4caba35e056c36e870d0a3a10bc65580689e3b15f422f85b7235e1c3278bc73f10e631848f44e9383d63a4a785cb0d01862ca277ec88b000e028497290db0a5a137276ccb7901862daa76bc5b1115222b428f8cd49d9305d408a4eb784560dfa743c68120b5382e74380c3180f382c6038ba49d573cec5bb4e919e4a2ff2742cbc717a21e645e54e45a166168c710cba1089a2f72705cc071d6d365e34d86b69b2307a456b4d83911e22445e54d7985c6364268ed45f00d1278e304857f13c533665e9927f222d325e5228bd2962f22b43e18cdc8aa32de45f481dd15f513e60e3806888f711dc23d8c16896f107c2414495896e012a243c69925dd10ce1a382c10e7a463212dd15d0da61eba11bc6d5133d087e109841a83cb1834059c0b31d8503d64688bcc81670dbc024860d043e1d543ae805d0166279c07a8551046e0f2424a803d0912160c12d8c9725160c1c42781c1042601a4208845503ca13e4263425b8c1a02cc2a8823701ea125401e8489079203e407d804904b6408415894c684b7022c29c81f3098e4f3c22a8068846f02cc07c80f513ce087c3ae875b0eaa18341b78049046e07943e98b1726da121c34d825a83cb02cc07c80f5043e1d7402e860d0aa204fc07d836f009233640f28d1d05620a7c10c93cf036e01a401e845509d21224219843c9a3b4084203848b07660b5c1cd823d048a01a401e84551e15079607c80fb01ea0dbc2c1803d036e079487a840699b30fd48ff9020962f18342a880b301f6279c10f875d00ba1d54024801b0912) (ReplayFast.packedGroup 6 0xb6c0404263915622b4680870327b1002e13187bb22f23294005815b0d4d034e0698080a4e71a7c9395063909e214c83d442f85ae0b6c93d842f01013e4636b87b31f2139e620a841b052a09fa26dc15906ce372426d8e7899571b5c3dd8ca51152056c03482751956418a3e0c7c111520a0e632851d050549ce350802ea4e325944c542e585ca0202931c543248b05d40175241a83e24e23ffc7fd0ffe00ba914c5ff0be6382a892c2c9224a3d2a908d1af199947de3c585410f1d16162c28583010147ce0bb802e9a1b0d5c68651ed8a3a16d28f5c0db02b616ca8ebcb9d11a22e8240acd17198e20528e9cead11551aae355802ea2b7217c8ad4d9f9b7e367a850d2c1214120c61cb883102aa01a206ac0d50101337e2c38cde910f09144434fa18d9e3e82008c3f707ea00428e2c57f0afa020442a846525a146e622b84c4a34f1a7435c4c0b88d6302c0405191a5064be28c7c7090e0e071c2338068a313037c33885b2a30f146c3eb4d33a166192c699518582ea47428b3c853060d44ee1f58394a24f0fac017511d80ca018c1e380d9216e1f7288ac069056e531a2c4c5890b0e020268ed2450829020e3f18bf281030204041408586c63d049718d1c81070214041802ea0ab147c2db5035a5061b02819d2c107d6105a810c60d1d8540765d8864b179d3f9682194a318293dc666a84148853222c4c489e1149e0e041bf861f114a0624214850304ae3dca79bc41508325214a464ef184ce09fa75fcb7f05922da2723c3532075388e2ff901c9c3f17ac6e7c69b0d7534fe34d88ca99e319fc9a241098c1a01240844c338c9e2292591c0dd0c0611ba473d2a511cd2c3e7188c59083d2bde0d28005003e0be40a58f7094d71aac3548010946b00d401b8afb157928ce1b28c3292a7254c46f8a31824a08c2515c75520f9286e2b7813693ef21744f5cc5b1e122796017869f2311277e2b486811b9d27767718d01137b19d41e188ac93371a049b0439390a247aca5280dd07264a0a4c8c6d70f761fe645487070a3a35ba3e8cb7316da1c8c5b745fd973a3a945a045c3880a00ba293c51f0b6109a616b83bf06da469c1838309148a0364067848d04d201a445585211159123616b83bf25864712131c2d7077e22ac4568ca51a021f440aa93d9037e1232125c69b28a9050639f9134805f004479b402b85fa0be40a582631321004e0ee9368802300ac0098015002217f42868a30805700540088013005e277c01f9033001e40d43998cf10bfa28c44f28af7069621cc51f8c5700564c148108e23145238c45198527028100be01f9033001e40d43998cf10022005400985fd1462279457b834b10e628dc6148cbf147e315c51c802b260a40847118893083e0b0c51987f914521b346f78ed30b860f5429388d30682092c0178d99146a15a458745c38aca00ac98287eb007e40cc45d85c30cfa4bfc2938d3e8ff3369c8448a3513d61b14a0045fd80563afc982441f869207746f8438b90920b1416388e31f3e243c3fb871682830f9c8dc83408057003c81a803f20661ccc6789021002a004c00880c3161e00c44398a39005615bc2b492ff19d228d2018c00f206a00fc8199021002a004c71180110bf900ae01f9033002a004c008800f206a1ccc67890211c4600ac51f85fd10e500ae00a8013002200fc819814113d61b140618b0f13ba47e4445899f00562bdc68b88b3001e40d44cd80312042253462b838b1d0240dc6878a2b0d8a1ccc1a481dd1c6a0b3416582851a5614c420f8a1b0ff10e2e00a8013002200fc819814113d61b140618b0f13ba47e4445899f00562bdc68b800f206a410467e8cc70e6633c44de899b0062067c0d189f7146a29ac00a801100260b244ef802b15ee0afc061838b07664ada535d021002a004c0088a2b99d628ca4fbc88b0c9642cc978859f088e1bac4a088a493bb25ac68b8015002600440a089eb007e40cc007903513ba2bdc1a5802b0356391a4eec015002600444f245c7912a28aa141c7bb0dae4152140c349146e30a40ee8f4b07ae0f641648d6319360a0c2e340e7946e30a40ee8349147e315c399871710920c8c18f81650d9e1c7483b8d63129a0c74074912b11ba0a040734141801e40d401f90330e6633c481080150026388c00885fd10e6277451f8c57164644ec0ee8141146233fc6d3801d187228a20a0c00f206a00fc81987330022388c0098015204217f44ee8b23227607746788873147e315c0618ce925fe3bc457b8a6b10920e2c71a871b028204fc88a87df08fa0fb4463867113ee214470f4a6b9de22bdc0618b0f204200447118013002a00fc819800f206a1ccc2fe89dd19d24bfc2b788d5049633c44398a3914d6448451487b30ff62a3a778ccf101862c3c01f9033001e40d439980111c46004c00a90210bfa21cc51b8d6313ba33a497f8c9b0ade2354125888b164644ec0ee8c29147e315c51c89bd133600c40158afb063e44844cf816514521b0c0e8890f0f660a3c9a4831d13ed2c8e01f9033001e40d43998cf10022388c0098015204217f44398a3901862c3c4598ceb10ca0fcc57b8341005600bc6c588c723f24d0446a92ff049615bc3fd9121145117f61a183490bfa28ca4eec03f2066004c00a8011146a36b48fc88d50496030c587864b111615a400790350e6633c481088731472))) (q (q (ReplayFast.packedGroup 6 0x745228bcd175e2fd432580b3173a2f8c7ee8bbf08fa1a042f192251aca2f6405f875300960232218c0e315f50b6e23e856f0d9a171c48440598d761b0434f82bc803b18241b9887f06e61824442885f177e10c416d843f01662e745f1801d179a02ec380879317b21f4c02c87df243d007642f8bbf003a2d6c2188e6117ee0b6c7bc8b7305822f8c30480b30ade116c3628bd90ea61c2e025836d90be0dcc1b6445b8e422e745f1885f177e11f4427836b026e267c3ef944313fe136c9328753168110c67308bf706e60b6c7bc8b73003a2d6c160860901662e745f18fdd1b4e42544428bbf07fe2faca218bcd0e4215bc0e642db81660b6c0258f790c120dcc7ee8e5f06db12fc7648f3a85b73de45b9801d16b60b0430480b3173a2f8c16d85b115de0db45ec87270d8a45648ad884f10ba2efc5fb866f06d64f449418bcd056e286ca6387df2412510a1b6c6090ea63b54427870b25f61c1a1b5cbf5111649f40618bcc85b70dd4304916e803b182405980dd11020b6c1b685b510b215f41b5801c86db02cc44082db06da18248a980dd06da18246e9913306d60704040843108b647ac03442db8c12005c00c82db0afe278c65c91cf038a1474605488186da18240258e528c6303746b544dba0ea136a02cc0bb00b227622fec56f0c61136e02c89d90f1102ce0598bcd148a136c7bc8b7289b702cc5e68a4506e62acc5ec888116b62f8c2bd8611092e136c2fe88e785821b141a287291c79136e0598bcd148a22045ad82c101860dcc5598bd917ee125c5f1897713fe17f40ee83450e52136a440c57b06e6239c44080dd078a462a727c1dd068a1ca48554d4d9fe221344508e5681672f8c1b985c517b21b140598611110a1c840168b73092e17f41a281dd0582499c7ee8bf7177e22442b7899f12ee27fc26dc31f116e25d2059c37316b6393c2e280b30627136c96940b397c60dcc2e28bd90d8a1844442872124ce2fdc727885f177e1a042b7802d16e62d6c0598b4103ba224458e8a9d17ea0e4c5d7864b06262e2416483db296a48c44bb89ff0fee48f49e78d2a86270ecc1898d4ca79f038c07580e90b820d8489580bf0596430c70253bb86e6499a61fc6210c3e05142108c2e87834eec1e08c3f1d5222a29ddc8ad0cf230ea9d9c0e323514e4e2b786c71fe30b040d58ff0a2734e4c3ac8a450c0244e29c9ca4520721f4c30093d106e202ec442535197e22e3c7058b7905922fdc79a8bdf05ce4d42604cbf116c22fdc5ef805b168d0dae1b58c0887ff0ffc0619039270d0ffe1ff90a19e4e4e4c5f743ffa2be4ec47448ee307da148485043c387fe49ca05cc2dd07fa41cc4638547265a203494d829d204e0e741e180b9027d4ec66c18bf1112a2f4a9d5cb2d22d22d629cdc6a91002271a9c9c89517a14e3e4028807005d4e365d78b35175a2eac8b48b668e07002c3814c778db631da90ac75324294ae626b92b8a6f70b0c49c536f91524da63398cd4812f00bc07b83f1012d062e0eb818aa6c32f242b48baaa6b72f1c2b48ba8a6b32ce42b48b34a68f2da42b78b6aa6732f142b78bd2a66b1ffc41d53299cfe457c4cf53278112021c408532196620b0c59641518ff234540a88d94817b02f40405319a62649cc46441518ff21f343da81511b45401e8038b54a623231c0bb88c4a60b0fdc20b52ff970a2dec6df8b7c81fb2e3c1618b60807b03f401e515fa5b62e1c44c8bca922324445da4d6f96ae0b0482e487d87b6504243dc36b06111fe6454867319aa22aa246cbbb0d022f220a8c74b0f8a0544246884f10fa103c455448d8f8a1d2c3fc41518f8a1d2c41f81511b6235ba0a8c7c50e9620fc427887b0d6a22a205ac2d7077e457c1cd80b502a21232860c3f7005d3ac63a68eb0a10b46b43e0486fa54a0d0c4378b47119e234c5a28b4125d64212437d2a510de21c41a1928d165e43045a088d5168a0f244a788ab08364be61398cdca183441c93992f907ee00bc2ac88010d7a430441d91af0835430620590c0a5f3441c93993251666030c59c8d5d168a222c20a8419290e232c1d98b3f0fbe20b459e8b310d9a1afc1648a1b0bee2cda883c2b5154543060618b391aba2d14445841508360fd41fb83ed057200bc59885590d3e200416486bd264a23144e3864725062cf45998853231637248608b351bee508c05f8b3b0a3a1684a7e89c5220e2cfa977cb3f0f322cea418c521235e20c2975d2ef19b94b0e0ab80e1002e07b2952cb2d1e9e0d0c437928d168e233c4698b4516824adc961802f0ab24a941f38b3105864bbc66e92eb0d794bbe1e59246a5d733fc59a8dad16761564349854716724edc66e91d316664b443c987b518f62cfa968c8b108164e8a952c3431e9e4a345a388d316824adc4678b45258600bc2ac84151ee20ee41e586730f96438c8e986bd0bee180c599867d0a7e151c59b90c103364a9459f52c387e23dc433987cb11514ade15a9338a54b3e6459e5295926a27c44e28c8505ee168a946c3f3251610623e0c8651b16316c3e0528b90ca0fcc6c58c5b118e1a7c14b802ea5130d941e48d4f08364a3c15c8d1519ba32aa8e9c60d0d810616368899f030a1c6a65cc0cf197110be16c842ea2f30e1c938862499570f2445847c387a2474a26dc3c91e62324461d87c309b51f0634f802e8e071f0465546a785b2) (ReplayFast.packedGroup 6 0x418c84ac6011d3e076472fc70b1cbd418e7bc8610a08b4e2c5c686111e77397c792c66f0c02214476b47239a420d9c9694611948a458c5be8b85170215a45c18373171e3d343088b7b1e4a33d45bf4611971e2e0c362837303b218445c4938b0e461f945c6887f04b600b47528b63242e33b45984f258d021b143938a57188a192c3f28f25171924360d28f3b21f1130626083f5121a2d8c7fad28b14670d6420c490d89822e141258b7f01862e042b78ff5171236b45c1872307ea2e1c3ca86c71dfa28cc8228b4b05622432822cefd146610645a5836f121b3fc459844c19b5a3fd45c49273121a458c5c584c116fe41144e344c1970e2e147fa8b890fc236b45c1879501862e042b790630c1a180c26050639b5a2e0c35f86bb0aaa191c3378eb525fd4116061853b1c322dfc35f8b810ade2e0c5c387950bc2183430186bd0c8e4bfa7fac1511fea2e2a486cb8524e6004448688cb17163fd440650158eb63a5277ecefd0a1a3d567aa915e9dfb2e3452680c315c518e64698b88862b2114063863883d316146ef8c3f03d240a203bc5691116188430f8efd024e01dc26e400f857615843ad8d1b107e1ed43e287cd1b461af42a38315082e0a8c0074ff59aba421490b8b631696030c5c08cff1b5a2df45c1901525b63fd475a85e5264a1a6c5bf50158a1a2e1a7fac569068e1b1c4848d9b08662cc405f8cd716f53d5606193dc9e77210c423884b1f7d3c960a88b889dd7058c0b494169d77049475bc2c911c6237c48793451d6d3a4e30185b30afa034272bc2bd0a6e1a644e64c3f8bee3e9a3f4c023187d1c462f287108627179c3f4425b82a20c4a05cc0c30171000e001825a9c8f1c8c88b41d1909207424a0c0231281266e366899a9aef030c749487d911e21f2466c17111992afe3538abe98ef006c63b4b0f8e662c3a65cc6cd1e49160e2c1945c990f0b7c6bb47a78e461e9a4cbc2d91cad1eee39191b480f7030c03d46498af253a22bfc2d51c8d15f62be901485c3030c7aa40e18afa0b8206bc2df01c1020606b8080825f04bc0404135826a0202066c0cd010103460688080819f033c040413b8276020205bc0b701010b862bf808081c30b84040409d813a020200cc01901c104fe00c813e802f005c09f4103802e040a229c5c717d50ebe3998b4085030a043dd8c9f17f21ecc9b691ff1046340a140c7bb178632e45e88be7193e2fe43d987bf20061ef477583af0502180c306845316ee1856770936c88a72ecc5fa8be70e56114c75d887288a72f0c5f38ba108fa15bc3958b2515d22a9451c8a3f146e331c62b8d630fd2513c3678441281e18542cf428181c62fd43958b2515d22a943718f3b1db640845d98b4508a604441a1835906ca21cc5bb8b5f146e03ac0ee82c101ce30a418f899711320a02229c0e320422d1424b856f17ea1cac5748aa5017e05640ab80d916be0d2c439808f147228dc3248cc712d6358c2d190450d7639e433e8359190e2ddc07484529e772fd43958f3b25da056485a4f3b974211f45928ae9154a2d14025811506860d6443980b316ed3bae5e185e12832179c76d8ba0875f1eec5e187b317ea2fe43959003075e180c3068bb317424f9c4ad8a4126da21cc75d8b771dc348043e04ebb868e0d2483f911d16890ebe80187bb0f6632e45e887bf0f7a3aec76d8bf9075e4db276dc0db0ce211942dc43af97862fd43958bb3075e3b6c33e92730d42435c9008f0923a2256c42980491482508c7a788729db71afc35d8555235e208c20a43af86860d641b2836f10e62ddc5af8b45146e0b040ee83ae9d772f0c2b78bf517f21cac5d0847d11e6275c4ad89b114824db485a91af02b221cc1a18ff51cf2106c15892729cdf1a0c07590d6993f49b431749f7979a2f444688bd293cb2ecc4458ba68e8f4854317c4251ad239bc4fb87bb197249fc64f87bf20061ef43d987930e8e279461e8ebb17fa2d7c5bb8b450c5e0b041a281dd189225ec4bc8c5714b61c7445d92af1fba2f0a75dcebb1d93234400e4ebb96c22f4c5a38b79176a192c1608345189225dc67e88a5073e0dcc73c4e6f9ad2012c1ea900306e610540ab808c93cb19c430090b4880b480420289e49caf06fc0ce4e2f90ba24344638d6b900e49ca575caeb1db6020264fc7bd25c60d9c6b587bf0f66327c3a98e789b0b4d3c5d54d6b90a61ef43d983672376418c971810b8836042c20a4ae790ce2b9a65cc7bb01861ecc65c936c826304c40404d65a37a034c1844a4d949a3b845c64cb9a0063aec52242e5943a4c0c63a42e385c60b9235cc60d0d71121e2f9848693c732e44f18b5a99730b0c1608b8916e6302e1f38eea93c7278c65c8b73057e4d741e48c0a99730afc16482c117122d6c1dc8d851817253c45592fd060d278e5f9936d13c6302c5b982c9058253945ad83b30829302e9b682bf13c61064432833905261f024f1c3f307da2dcc1648b8892131cfc9254701929e14844554199909e215c19e81990051116e06c935c82170a5497b40b3869228fc51b80e718ae30a46b1929924ca03ac423884903a2042c147890e803b183c7c6801d148a2f349dd8bf708b62ebc2b480b3173a1c84717885f177e178c340850d26f9116e22d8f8c863721242f1847d0ad2274c4ff846d193617346ab871b0d0602a418d828d1cdd116e8b1837317ee)) (q (ReplayFast.packedGroup 6 0x49cc9924631913622248a4830d119e3a446988793067249cc318883f264a1d92318c89b111245243c98d31119e3a4418683391a1200bc1fb91411f5e00c4083915901863a1444e8e7f1cba15846bf81fd058623c4681863091e315bc2f38c1086734a0440185610eca20e2186c89b111245244678e911a620c341fa8e66861b1e4c698889b111245244678e910576342401782a187ee4a1a083c89b111245244678e911a621e4c08392ef057635441fa83f71a1200ba083c89b111245244678e911a621e4c0fa82a11d560fcc1a7886505aa33ac7cb833900ce157c51988f1208a041ca4c42a1913622248a481f51f5e00c44678e91113a39fc6988793061a0a841648d7f07da340c3188adf18ae28fc43985e529160a4a56fcbd5062207d456f8e350ac21f7c940914085432f540ee8bd703ea3ebc44d803101863a1473f82a10c6215bc4cf897713fe28e4191871b0b8221ca150c1dd1a16267c15089ff07aa38d43ef8d3e9a171a6c06185651a164d6a186c89b111245240fa8faf0062233c74880c31d0a227473f879917c20774186916f133e15942b4856f052618c434d8d0b99d217ac0718aaf064611cc685897aa2df1e645f081dd03ea3ebc44d80311cfe25dc4ff8a390646312471a8d2b10e60f543ef85c11a7e18c2186c89b111245240fa8faf0062233c748889f057e0b246bf83b307da0e546818c2d0c6245bc149808f017e0c328b7c2c9291635fa8b2c729058206ac17c896f12d2315c614915b9c6a22dc6244889911234c47c1cf792129222644f8d3111360a4c5228e8503b222240fe879917c21c9c22681d906e615a43078f130096023405f85a51396312c9c4915119ee0db275bce9724e6231272ec82d0abe40ca70dc47901d63ada6bfcb870f322e0a68cc295005d320696f9448986f20e47828810911321ac698860f084a3a7c44d914906e6226c8a4888919023a42444cbd511363aac8a48c37148a4d6c7428e7f25de0a4c5eb88891a623e0c0ec81fd1596277c71a8bb913fe33cc64a899e986f34c472e888190c242521c1c2b9250508de4b58889074a0b0c62e8c3705f506ee15a883882430b2c11b403183764bbc1c1914906923aac09082d50686346452a93b911020fcc95b8e1b006122060dd83831102452268cc8651103233c7484631977a1e645dc438382424ee40ec804b084a183c19ac36d22a104860dd93b925de45641a5914906860d1475588611cba0a4c0ec81fd1fba39fc5658a451d0a301c325812117ae2ee45ea85e308fa266c30793bb1d2104863cc81ab089a04845de4293975a1e645d441fd97361e645cb41bb86864ee4a018bdd168a06ec5af92bf068a0d2c755914907fe07644308ba11cba1d045d98e21190a27e46258cd11fba2ecc5e193fd0bc6168c177893283772d149dc81bb1d560d248a481d911022e845658bb319e62f0c2f181fc83774ee41a1916522922fbc3c981bb1a323a4419a829301ee4adc8fc429398aa0e0c5e191c705aa2f9c19b81d313e627fc6638293010e07b420a818d25c60c2c318855d017e2ecca0c8d7f1c090a4e62a833723b247e41498417107615749714c5587de0fc4017438390ce4c042bf43359a3206ec8b29149238e0cd46b993b922be315219ad3b90376155c68c8e91270e45948a491c705aa1e4c07180fb22be456c5e190d9106e0cd45f3805d251e508c74290ab18362e341c194190cda474a1c1c56f0d0245248e38bdd17de1e743cd9403154a2c9457491a91336274c23f899f22a60e7c1c14c5597864ee42ab8e91270e0d0c8b2914905aa500c5f78793106e20ec5f38fcb00ba3a14340856f18aa074c19b83d5081648c445d913314b62ecca0c89c91cc635fe32391d298ab0d0c4f989ff10e2331c8e9860d1afe191c0888c551765456e5e193b90aae3a449c3834322ca452416a879322be20dc41d915b1f9601740e98e8506721a041ea840b117644cc52d8bb313aa435a8afc5472649456e9dc855722922fbc3c9883700ba2f9c74289f3140a256c43891a89a334ee41a182d510ca0fcc52a8d190116386e40091409a33441c8fc41bb8096425c5f393b906862f748b28765174245248e382d5168a500c5f787931786179c23e81fd176618c489980dd033e0f144788d19206e10fc0dd8e850ade266c70d8bfc9a332e845e1847d13e227e464489b31a5a355c0fd87df247e12aa0fecbe717422f0c23e8bdd1c4207f469681f703f6346496641fd93fe281468b89b3206e07f42545159a6ee2d528a9c3430829453e15c8068a28349cc465438385a20b3c4ce8987109621147b988df0c4e1dcc26b90430705445e1648349121142ae855816d002d42aea29816d027d418e42893a6a08b1afc94092729d4f17dc6064e878fea32da72fc359083529ae0088a6b119139463d689029c5f464c2cf900f22812ace28b8e568c2339444fd46099566184430487510c1642c47538e2e956718240ec8b888c13184430493e51711182630886091fbe0dcc30787530e1621fa304cb8516f63f745bf847d0c122df42f18a4517022acc743846d171e19f46c54ab3970a3f745bd872d102618444eb8c57229e42245598e2f971a23445c746099ef21822559c861080a38ba304d0450c2218241b98ab31cbd41161b886110ea618044424e618db20202308d0451cc21842822c611208a) (q (ReplayFast.packedGroup 6 0x144537804d009e331c3a68b011f6217a47d085c70da2403c3d788e314291b964b586e510e2448a8a8c81d164222341618cfd232e233c7858569133e1b0c1d288a50f2625ac3848707033e10fc736887122a1207640e8b0d0ad22234037806d00d60144026804f0586458c59488d1163a3ec44cf86c527ca2c428cbc58b0c962c348cb8a451641465e3259195919e3c2a868c6e721a14546663859f119e15a4785501388ca17fc2da85b910aa191c1b6870c9fcf108c7f345098a1614244524913845a244a7bdc2b5083610648d7904a9ef3019c031867a9e7723e447d892d11c2140c285916b0b493c8e16a8ddf232e40ea78ec2d523953c06a53802e9dbf08345a3834b17f537ae5bc8349168d34461d1823099473dec4cf46cb8d96325e1678934884323a4481893111c610848b54c2181a216d2317cc55232910be00d86df0a81096e13a815700d1085e196868111a22f42069c0d3041a0d9c3058cf31eee3484522825b180e1bdc10b832d0c1210bc34080f517a110be76f82c9041a0f6c00e88d117ba30845f340d381a60d9c2e240d3948a034c1ff90b10ea208346588c97180e30f47648b4517ea2d7c5f78d1116ed034e3a880d3148a18bc65140d38dae1d441b391bd0c5e1c2438381c708c6116421792e301a601a2651c6d70e12328c3834d699796192c5d64d0f8ab6118c2674cd99e022e92651caa708c611642a04c978ea2328a06ac0d50b653026171885a884b037478e40d381a651021b6c79311490836106804b0c1e10941b9836d10fd0e4e21f86e303e22e8c427839309b52466135878c8dfb10fc3718ba304861bf41c9c7df243e2fa2106cbe91ad22f7c362860b1fbe1d5c5fb81f1041a2d8467b8b79079e2ff43d18d2106ce33cc4298bc50dee182452682c9072629145da891117a633643258935149e22944f8839f1232343a106cfdf0eae07c4305850d1eee2de45fb8d6917be2fa45a38bfd041a2ff41748d6927012b7e0a88b1703e122767ef8373083210549a5827100d2056c0ab86c1011a130c02545418f161e3c2a084f48ebb458c7b1927f07823bf2332c66514890fee1ca83fb07f200ba302c08b010e1ab210bca4524fd07c65fb8bf103e2293c4fa821716c21d745d18ea50c091d765f881f1149e2fdc5008be923023f745e24605968e35a485d8bde842f45440f88a4f14022fc45fb886110be2fa45bc8bc523024fc48fe8ba283e3085c5da81f1072607c410b927d176907c60f886050fa6085c5da860116c22fc47c693eb0e423de45bc82c117be1b1c93383ff1fba2f1499c8be9181204dc3ae8ba28c0b085c79d8bb483e3085c5da860107fe18147bc8f8d09da1d4c5f481f11fba4ce2302c217176a18046908217176a1814300885110a646441e281c72025085e2c5821725322ff44888bf117ee499c1ff8adf19862f146d68bdf0f2a22746f54adf8b162fc45fb92670e4236b45ef879515be2f1464b875d1bd72fa49108ba2992f2fc45ef86c717ee1e541ff8b47084a2de49458ff10c161c8c5b04adf87fe217c2fa8cf31fb621fc5b08b7906e20b0460442178b162ca45768bf117ee499c1ff8797192e22945228bd31222085c7ef87210ea61d445f48b4717461b3456f89ff198e282c7918d9309b2135412a8deb178a504c50d85a1030e25026f5c3ff19e63f6c0f84adf8d9a392c71a8bc51fb62de210bc2171fbd22763638ea50c162d1c8d888850e762d841ad8ff116f1085e2c58a4512222f4c1cf8c9707fe2fa410b875d113a0d6c1b381f0913b325c1cf858b148a2f4c48882170eba226c20d84151cf20a5403380630cf611c48e9934102ee1554356421797ee2fa45ef858b0ec62e8c173837115be37ac44e89f919a21694a6380bf042e045a64bc58b0c96325a94cc0c320722ff231ed05b0c7a274a947c9c51ac646a2945d03912222de45f886c717ee1e541ff935104d23fc45b0527d8c02348237cc6f90b69499ea21926722c62fda933d44324ce458c5f85267a8861f848b18be8a49b2f9c5fa87e117dd138e2718bf6a497036c2dc523f888e1bc2627cc4f045e18fc321853f005d313e09c8c4e8fc7223c3f191c0a42b21642d8520981f604047d491030d3200ba8fcc7330b8e38028ecc3f306b228cc20a827104fe467c99b51b98792042c1834f1d8616071c68385b50612117c353430b86163c7418751b58196001499f516f8cfe1a0c4874f1d90ae3c743534e618db639828b0c8570d4e456622f870ca26749cc788802e98b3316462441e9990e07a2755c65b1489229e34d8aaf114e4a4a748c06925061adc28b85b09cb70e9472d4e85827e0b8a31ac9f5126e18d41608b709b3f0a8ca154d7f8d3620a435f419d90aa06740704d319e2600721e1c8c707862312669c6c5089a334c9bd4d1f934a2292601c44d0f324ccc6658f1895bf041c325921a913b17840838d9e8c93218c31886491a3e00ba0f3c04903ce15843068c03099e10b406789ed0225222624491b88d571a6492e410190ce1a74080428d8e360a3438a46a986a644ca318c6a90d550a4e15d8292861b4a0c8b042938ac249320fed0d92505041e73f8d31113622744449149119e3a440618e85020e456418680311f5e18c415c82b524e62b7c0fe8d0b0526463416090851d55342e94193f895bf226c4449149119e3a446988631056a) (ReplayFast.packedGroup 6 0x145c2dc4f8d86720e9467e88d5153a2b840618bcd12d6323c16182fb017e067c3b486e5111a226c3cf93b90d66267c2b2856f0ad22efc5d785eb2026229a6b4d06f133d308e88392728d67223436a87a118450ce63598d6919fa0e9444683390f26229432388b31c161a6c66680c3113633f41d2888d06721e4c4528d85116635a4705869b0c8e34fc00885590d7935a644682c30672267c67e83a50f262294061889b0d66361436686c51ad21ecc5d4864b178d1ace446833919fa0e943c988a51f1a191c35994e311960fdc85746b38d66180c36050e98d8a2ee2359d27307ea146c41986b30d4a01a4a3b85b321a34b1c07050af805e1564a234f8d8c8e200c412893da4e61af219cc0c301ea0b0c19c893d1f1a2f94351912101862f3c4008803005e15a45d880f919d13e3649e8801100600bc1fb90af1a063e32857c93d06721da4061896b074a226c16182e906ee4ca42d4819f1cda3f3e1a1834b08320aec95245a9900649cc53d8801005e1c242d4870c9f1b24f419c880324e629ec06188b312d633f444683a505863f3c9a3834721d23e327e7c8030f813e3670585650ed20d1c17d80bf0c061afc2d988290c8e1c2408388a49c370ad45194c1795ca2a8460b493d867222cc07a896b074a0b0c1748e8d085a3b54428893d17822eeca40912105f63e34705493d81ea030c1618e1b17ca24f45e74e1b9daa21442168e8d018622cc4b583a50586386c2b78e0b268e2f241a382fb1f1b02fc75d927325021ac435985b29d77232c0088d090ab20ae494186bc9c3722341618e8d085a31743b480c30dca261c4b583a52242267c36186d51cfe2dbc54a8ad9068e323c17d819f0e121c843a6949f173221cc51b8d631c3619f446583d5184a2f24341867f1d75386e2e4902f1c36172a76ac8c7118a0fd49394a2981861a8e76a8bce885b21948bf4339818603d4372898712d633f444683a505860ddc2168339020e2f2c56e8a9917ae1a8c4528c8f0c9e19440d689031d1e4ca219cc0f5130e1fec7c1914114520ad41b783389f070f541fa83e524e608948db88c494531fec8839140885b03d44b583a505d210b40cf8e6d1f061a8a3d7c6d70ff61e2a351c2e917da0d2c1a392a5103a2dc2216c7af07ee0fd401792731a12156440082b9106e1af435f92830e9a10b4351870c885b42bca0d842d0a911ebe44d87af29c6521c465880114523e342d48a7b0e1116a680c80c3105620a498286bd0d7e16a48154f8d8e1a29ee42788c88f5f22cc4b5888d074a0b0c34d869f24e6200c94082b50ac21ac4359841910720d0c39082fb017e29ec38685b90d861eba53dc0c301ea261c44683a5058610fc54f8e4317da2f2c5de8be1173615bc2f38a7a9f071b5c3fd878b154e3b963a791c89dab2f0449e8be49d5714fc54f870c9847261c7d1877118453a3e30c8fb302fe4e92721c78d0f1208944278e4306fd308e7b9838481eb458c07a493d8ade44822cac261127a434207acc230b2a03d444682c317be3f745f493391ead308e2ca80f501862f7c7558d1717d22914362857b0c0216c49878f8c8b2b183c2ca47af9c16267a2cac59501ea3b548b1820c8df3215437c479998920774948459581ea217410687531f1903d67648f83148a16543cc8bc71fbe1d2c07a47998b2a1e645d493e524551e662b488d11da61b0c00e83a50ad2192c161879912d6331c3d78b6d06b6017c5cb8f130096183c7ee90df177202fc2f190b28f5f0dcc0ec8f1300962cec04683451dc91e6667e83a5111a22943c9896b198e1d2c3838709087e067c2cf8e6d0bc20d0c442459599fa22341d2889b0b2a2a545d58ad9179236149b088a504631e643d587ad0dca261c4b5888d074a0b0c76990f90d921b9c7b982312022494a2cac88d074a0b0c46886c5133e301c3d78ba7179a165474793588b2b25ac68b81ab0e52165417f47af980e25ac1d282c305d215a45d785f51d3e308c59a8e6d05fe0d1405f939516cd1b963728b050f5e2c847c187af1642351658e8a1591a2458c59447af92d60e9416187af017e0bec46788d5165221c458e47af80a20134036806f009e01ac3d78a910dca2c1467e888d074a0b0c50a8793114a233c3238f0b21362c242b78a31133d28561d28cfd142a2c344b58051009a01b4037804f00d61ebc54894ad15e21b94582888d058628c44cf85650ade2c242f5909b0b6a191c28e88a511aa041c4678b1d16520a4c7e7846a94631b1458a4a158c2646523d7c7af2329284e23e87eb1a891ebe3d788d516391ebe3d7856f16121b9458285eb0aca25ac1d282c31426285405f909b0b6a4a0c23282b9119e2ca434d88631a1235044e64a158bd6159417d834b068e2bc49048af8942717ac3e49283119e1aec34d8b288f5f1b94582806f00da01ac028804d009e25ac67e888d074a0b0c4cf86c30f5e229446788d50c8e2ca458e8871191e0bec0cf80bf2026426c50987b312021b3458a4a1396022c242f387090e4221cc65993708f5f2234161899f0dc62ab4037806d00d60144537804d009e261c4b583a5119e23545948b1d10e2323c0c08fb11f42171c3d78a1312a228c446e487186960d1c5788af9103b0aec1f98a328dcb33f444683a50586465c452881d1642233c46a8f0b0ad2267c3728b1122a22c442b4899f163a2ab4037806d00d6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c2b786811d1e3e844a98525208628a461288a50c3e140c7b9436d874a223467e80f50a2e233c5f9889b03ea06e40d58bdb256e35a401286e505860ba41bb8e5100963a3c2ac898106da0ae430190349d1f4adc62a802f1466105407b82b921da0432728c89b0c1a276488c8c551466105415c90ea9ad3425c02593250e9a2764678c69d005d284e39a86cd142532a63d984ae945f1e4c3cf8a2e99472ec40d581a715ca009467e8a97039e2f3c32b912d114a2f0462e8a18945f3fec5f64595804a23a448185951262238c4cf8575025128a607a8ae5037200943728987111a0e9416186510c9e247c1c093a504a63e0248fc64f0ca203d457281b90dca22341618619024a247c5a1874f17b62f940d68a2e923f2b940128a97039f3e845f241b9839e09c407a82c3111a0e944b58e6d05fe02fc5148ca317f62b9401183430dca267467e8cc703722d0c6cb834516ea4e5495b80f7178200bc292891f1762159c4cf836d00ba1d345e7901d173e2f9435186810c3e22942f186cf0da2140c7ac84dc86db22345e08bb10ace267c2ac8ae519fa331c4c082b913b22e7c2f1809906da1af432393bf114a2f3c3c986b3106e1ff45f6436d8ab21a4c2a3901d06d927662ac932523a6151c323836d86da20da48fc5590c06437c35f804b0a8611943a684c4837309c407a81cf058622341d2896b1cda0bfc05f8a2919462b9401183430dca261c67e82bb0e9e399c4c083d507ca30940a280a103f200bc69282a30666505410d883917da06e43c98229045a22941188bb101c24bd2118c0230ca6164c6b4890283f3399c5728cfd198e057c0bb8173264a4bb45cf85e10c0617dc5d88bc10ace267c04c818903f2432447141f9925e240c09482570c9622920e7c27101ea0b0c44683a512d639b417f80bf1452328c5fd8ae500460d0c3728987198e345c174837717b608c45ba8eaf068a05140508b430576106478681cf02be05dc0b9932525da178430185f7176204f45e085671c12267c87c864b0d923d920e7c2bb0832106c5ed802f1a4a0a8c6d991e7173e2f6c05f802303f2162c30180cb1242073c39086ef089639420e7c21b1072073c8d7801b13b216e20fccb9f17b62ec409e8c850de61c840fc42318586223407a8271074a25ac73682ff017e28a46518bdb17f62b94011834319fa331c68b891f272a4adc6cb80f7005e15646788ca90e42191c8f488a517da1e4c3ff90d9277e4a0c1184d97821a0444306804a99e303d4138896b05860e9417f80bf111a39b45148ca317b64e545fd8ae500460d0c67e8cc70ab2260415c8ca90c8e4efc94188a504632f3c5d88c07046132a68e986c10d7a17843018693176204f4603901d0b3d260661a841a923f03d41388a29057607d418882c3111a0e944b58e6d05fe02fc6518ae500460d0c4c38d17151e106c1a683d518aa26044c18c25186a247c0a280a10e421d6c065915d190a2e7a651c34305d20d2c46792a5281a0aec9ca8a8f0836315461a805d0e9e4ce46518bde986b1564782883d1e0e4842619c2e91f9d2a3e15d8a32945309c407a930a8a2f09c407a889b10264db2257c6d720a509c607a833909a6030c5e7898719fa22341d2889b05860ddc28b84af178215bc5148bed17ca267c36186c517b609c41ea83f52a2a0f949398805044a3e0c3c887930f7a229432390be84e30d0c1748419082a4d2c13883d302b62a3c93991410d7a1aec402860d05792a3e90082b116ea0d145a144af97e6030c34d87a917da1e5c4528647203a17ac2bc8aaf1b2e16c42578537265d1ea634d8a8e8a2f03d419c84d317e6030c4b58cfd111a0e9416182fb017e145c34d87a9114a1e5c5f68a8fa79a3e323d4c6472136407228bc2c301ea134c06186a309a603d45f68be51dc225ac64780c301ea134c5e78bc10ade2234161899f03022dd45f6833917e62a8457286e5133a261c67e83a51f42145c45282610f52254c7b9838119e2188228bc4d301ea030c5e78bc10ade2234161899f0d8a2f6c4b583a505f602fc80e851701160fd44038f0910a22a3a28bc0f509a6030c80e864724e64fe2269c33901861b944ce898712d633f444683a50586145c7478ca9191e0bec05f8f3724e630d46c58f8d20de213c42888d515c22f345b98be3177e3e842b7899f03021b145ec84d3100a232c1ea8f8307ca30943c9825318663dca269cbcd0ade2b840cf888d213222943c982610e1a254c54f878f044a0dfc1c293451ee619fc269861ea133191c32586bd0d762ebc2ff90990b6d41be76a8c5b100a00ba7c6c86323fe316c0174c358672145c61a4f378672145c44d925b07ea022c4b583a50586223419c85171d1e0bec64780c30dca201c9e68f09049619f442880bf133a33f4663889b11aa36dc5708bcd177e15bc4cf81810d8a2f645478baf0c961794807859f114a142413087e8951f180c97a85b50d4a2a3a747c34711aa2fac7708b728a2f0ce444d82e906ee235428b834306960d1c5a08b7307e628cc79b841526760adc96c83d324e600bc8a08c6b82b631aa28bc0c306720e9467e88d5179a2a74372898712d6223444d82c3191e0bec7c688a50c9e194428b890304a60e1430c91211b6d145e19c80c3179a192c5d78647153a2b8405f819f0586261c67e888d074a3a3c4cf86c717b2404c30186c100b2) (ReplayFast.packedGroup 6 0x3044528bb507024e9481f860320260a2485e8ba300962f4c08790df17d2038c5bc8fa10aa207741ec88e312f611ec4aa8c5720161c6a001c96b074a0b0c13880af01963b7c17d80bf01ea2fec5a394ad17be06e40d08fc10a2e2fdc5768025033e1b944ce898719fa331c446800301e6241c481895712423ecc4cf811d114a191c3258bb520262e8c84d8749178a179c4398a371ac646d405f909b178a2bb401282c31f462a5ca54902e823b1acc50c40f38c263b7c17d80bf0a12193c45287930f3e140c5f880f3176a244430f859f0cfa17a49928ba281e71b5c76f8b47202640fc5d1804b0e1a117c301810f21be038c2a8897f148621cc2f38bc525623cb476380f925ea19c411d87ff057203cc41d8535153d000e4b583a5058609c405780cb1dbe0bec05f80f517f62d1ca568bdf0a2e2fdc0dc819f19fa22345e98003023a22943299407176904763cf8ca917e1000e13880af12d603d45fd80cb168e52b45ef851717a601741d282c31dbe0bec05f81b903423f045768025033e1b9467e888d1bc20474452879300062ed485e85eb0e122f143619364800700944838a171bc206847dc80c5133e000c54b411d837200944b5827101ea02bc5fd80cb168e3f043728de1074a0b0c76f82fb03422bb444686571f7203144cf9067152d032e1388517015e2fdc15d80cb01ea2fec0dc86e5130e223416182e9028e0d0ca068a8f18aa0f544c083e5184a01740bf825317a6049408e414784e2145c0578bf7028e2f7c3a783a50372067c4b582c305f6069c5d180bf0576032c0fa80250dca261c663836f1cce260410d83d51a4a0f940b9817f04a604440d885e10c0617dc49f8bb51c160264483414784e202bc1d2888d0372067c07a8bfb0a2e2fdc4b582c305f6069c5d18147014202fc15d80cb0dca06b40d2873d023a0dbc733898104360f546928c5503a605cc5bc8111063e178452541a785761d6c8f84147874a0b0c1388517015e2fdc4c3888d070204a61ea8e66823b07d457680251a2e1c8402e874f0eb62f4c5ef8ba317d2236c7d0844b185d032e1388517015e2fdc4c3896b111a0e9416182bb01960bec0a286950701032e1388517015e2fdc07a82bb17f6261c1748343281a2a3c1ea8c55184a260408f805d17a502be0dc8025033e145c07a86e5130e33f4663888d074a226c16182e906ee233c5f980cb16860aec1b78e6708360f549a583e5184a05fc12981a7028e2f6c0d8874f127624fc4c0821b23e234940bb811d120e142409480af024a2f3c92c8bb10ca61692094ce6705760dbc3a7821b130234940af892d15ca23740e78128823b2b940a1811d023e1f5446e8bcf0e1e1074234865b2789051e4c380f50a2e2fcc5a18e6707aa309408c836f0576106c0dc819f19fa22341d2889b05860ba41bb821103f2050c0a3811f07a622945e782790dce01744cf8981043620e41188c551a4a367c9768177120a336c5854211930e0f5461280f5111a0b0c0578fe883f3069c0dc898701ea145c5f98b431cce0f541f2825302fe30941388ae50dca33f4663888d074a0b0c1bb81f90422057c0bb8237114a191c35d93f90bc208c44578bb0846f1eac2ca42318c0617dc64642119686399c14f836f05762b94692840713022f94198805d0422236c08a9097133e180c60341a78372261c07a851717e62d0c73383d507ca094c0bf8c2504e2067c01286e5111a0e941618377017e051405081a717b607e414f823106622a4a118cbdb15ca331c81092ed0bc2180c2fb8bb1027a2f0470485670ca645544cf41f981ea2d0c1b781b9033e145c5f982bb15ca1b9467e8d17111a0e9416191e704362e7c390805d17ca2f3c46d8123123e112c2ca88a4834f02840a280bf1cce0dbc15d874f03f22604692821a819703d428b88cf15ca06e4012819f0dca26744c3896b19fa331c44683a5058606ac0d381a106da0d0c1ac82fb16ea02fc75783db028a02841f286a3173e032c2f086030bee2ec45e08567013223a44838de1152e24c44ab82371fce43544be80750c9604a2065c1f5074a33f44ce86e501ea145c0dc819f004a233c0d581a712d60b0c1b6834305f602fc4c3835916ea3abc0a283db07ca1a8c0258b9f044a02845f98bdb0342331c446810f04622fb43d986d70196162c48e8bcf203a22942578a18923b06ac5ed86d717e61ecc02e878b13b21ffa257c5690132178c5e080f90ffe1e2a065c7b315ca032c257891d179e073c46e4231817e06840d38ae519fa28a445286470462407c651864f179d28a6572879f0ee2328c7de899e93b307d4025810f173e06ac5ed819f19fa03e40ba8bc10d76191c45287930e1e10fc517897d8342069c5728025198e328c2f18df88d472f6c5f98ae5111a1584992860d0e9a276488c90130cfa191c4528793107e0ad415c802f277e1a745e78c070c3e36ec2818a1886db03d40dc8517119e2fcc0fa81ab17b61b944c3896b19fa331c44683a505860db45ba8eaf068a0bec05f81450142365c0718f8b12fa256c3518561264a18343a689d922323dec92246a383ea365c0718ae5004a2e7c02581170bc2180c2fb8bb11782159c8798099152d0db607a81b90a2e233c5f9889b03ea06ac5ed81a1034e2b9401286e5133a261c67e888d074a0b0c1748377256e35a45e0836d00ba1d345e7804b17ca)) (q (ReplayFast.packedGroup 6 0x50e205ac04100d601b4027806f009a01447d881ff16421ccc4a489470b8e32242b2856f1bde2c242398ea68083010459280b5163a2ca467f8b0500d601b4027806f009a01447d881ff16421ccc0fa80911aba42146d68af515f23d3c548943903ba0b040d58949194e348c4b58628808301ac036804f00de01340288fb103fe2c8439981b115ea0d2c131804110e5098e0d88af503fe2c8405a8b1d165201ac036804f00de01340288fb10e6628fc4a6845b210a2be2020c1ff164206c457a834b016a2c74594806b00da013c037804d00a23ec43998aad14de01041ac8af903ba0b0422d8949128e0ce46448c2915fa2bec18f83ed07c6340c4ca8b0903a2170438d40418bc207fc59080b5163a2ca40fa910724e64c9435f8b01009615642f38115008203e458441b186ca07fc59081f5165202d458e824d15f20d24035806d009e01bc02680511f621ccc04981dd0122081c4a68a3f10e617848839273264a2c0402581b1022d09361a78d8b256e49ca0f8c86505aa383205ac1ff164207c4027805100d601b4037804d165209340618f0b1f62253c1e4850d19ba19cc33788ab120209dc1369309160a225405a8af90ad249d457e424d965201ac036804f00de01340288fb103fe2c8439981f515ea0d2c198828928722c644a68da70f5228fc582824d161107fe8b18b2903fe2c9419a8b0100d601b4027806f009a01447d8815103ea024404a82630bc20e4c57a835515f221846578763211217d41ad439384c61784035806d009e01bc02680511f620cd458081ff164a024404a850d19e60d6e4808a131611098e0ff8b25066a05440fa8f7715f20d5457a8d2106ce0f24429888504c61d8a1aac355148a2c34448806b00da013c037804d00a23ec4582856903fe2c940a88b1d0e5e07d4160845b22d2252458c899f0e061b14548435580d601b4027806f009a01447d881ff164a054458e872f22c6180459487e51eee1434792927d15f2240457a81dd08b631a49d0433583fe2c94858860b066a2c2442f83551a422bd21aac60b03fe2c9485883351612217c43f8343009e0144035806d00de01345488fb102a22c7439781ab0a1a0e4a19ad163165207fc5928665161a2244035806d009e01bc02680511f622a443628151163a1cbc2b78f770a1a2be448087230f2a3fc457a41ff9a8a01ac036804f00de01340288fb106aa0764580873503fe3f749b841ff80d601b4027806f009a01447d8833515ea07645808735135e26d400188f515fa116c57c835b205a0f9c8028a9103a607fa22dc06b00da013c037804d00a23ec40498091068a520a1aac1d90bc23ddc58083551fba2c221aac5e3212a2c1219ac1f506aa2684025845b0bc20cd222dc06b00da013c037804d00a23ec41aa8af913422c040ee845b00d601b4027806f009a01447d887350126024404a8ddb10ba217c5948b0929a2284c4da8b1911ea3e440cf820288b701ac036804f00de01340288fb115221b14394835515f207745808cf308b50d56035806d009e01bc02680511f6232c48168f770e421d5c54885e116021b141aa83e707e62ca46798b0929a2116c23e89ad03a6358c6498eed01c62c342e7867d15a50d56035806d009e01bc02680511f6240b454886c519621d5c5808f770bc21c841aa81d30afe116e58494d108fa359c4d643c186960d2457a82d515f10e4e027806f00a201b4026806b1202024c04a8feb1292252c68b8a2323d22c940a88b1d24ce1e54410437586622c744678b2506db19bc3e2930c839341c40e4433191aa0a7e6d68b24851301bc036806b00a201340278a912152349c85d42718e7e21ca133c34307920c1a0d8c5e9036108ee971866d08c216e20ffc1ab012602440ff820306961d0459081d9160108de1a4834b15f22bd422d83c91875084659481f9919e2c920f8c8d51649073e22b85b4837317940d8c0dd1609069e048809502ff12ac6598872828f2ff47e59428823b1b5c31b40f3847a0e6a03fc5ff10a228ea01fc03f1d4a083201fc03f24da083201fc20d1e2601fc01f82e717be2ed45d1820d10be2f147058be9148a1c9c3628bd301e61d645fb81f101ea2ff458b83cf171e03f47b1934d026e205c87f40f58c961e8c90d40f3a43a083201fc601007e03d443f403f807e04740f8875d01e62fdc3008ba3041a213c428886110be0dcc5bc8bc526722fa4442872d0ea62f7c362814716c20b0409b87df0f121e2c83a85b1250609ac13394c6828f2fa45ef86c5023a2fdc5d1872d10be2f1401f933910c22de442881f10eba03cc300820d19222ff43d1814707260b242d88b8f1fc64a0a08ec6011d3e0832079c03f0eba00fc07986e31e6a3f7499c811d16c22fa4300817f19ee2de20bfc0f30d8a1b8c3c98601041a051c1648b8f15be3f8c13787dd0a3e418c6904147926a43f44f8843f0dde067c06e8dd310b216d208ec0f317d21b143c98601041a03d443f886116f20b0487e843f20c64a0c8d78273298d03d61ba820c81e72f7c079820c807f083401f8bdf01e71d4c541403fa7a215ec32d8601041a1b8c89c907526e638e482794b1007e2f1437e8793229a35da065c3c11cf902be3ea87c92929000e44683a5058633f44b589870dca03d413881b9033e00940578bfb15da032c5a38edf295a068417d8bdf017e000c7778fd1028a) (ReplayFast.packedGroup 6 0x2a4439e81a7016a2be40ff85f5164a233c5948f0b0782222c57e82c9146223c458485eb0673069c4678b2907822bf405a8af900822bc4674915701c6387c336808515ea0ce44bb84af1bd117d60498b01009e0144035806d00de0134548873d016a2be40ff868f0cde468c58692c515fa24047aa82c90d8e23c45848e1f0c5116560498b01009e0144035806d00de01340208af10b2a1d3c5488461160a3ec4362886b00ba2c3439081a7016a2be40ff85f5164a233c4458b2907822bf416488f116121a6c2f58d7f1d7620bc35f45f581262c04027805100d601b4037804d00822bc42ca874f15221184582886b00ba2c3439080b50bea18a63148b2888c317a4230462980822bc415d889100d601b4027806f009a01447d88a910d8a2c0457c8da72346240457e87eb0592286c58485eb298e12d466a45f580d601b4027806f009a01447d88595034e4c648ba80108b2b024c4358b1d06621d7a2bfd4151a1512d633690e2895f0f540208e6715e1092e23e8b1481272c540d380b515f2024c037806d00d601440268095009e12d45948f0b0afe2c7446a83310e562c9454886c51daa1f7c257824b1e120a7458489010ade22543ca8821144624dc15f82c9234a2bf2257cb291daa1f7c62d80b515f2024c037806d00d601440268095009e49cc01791471b4a201457e89011eaa0b243ca8821144624dc2b284af24521754584457f896a2ca40208af10a2f1d6c2b08e9524e6346c14982bb100200bc98291af0d790f0675b8e97100244ca197c2bb07810b7e3aa81c5060e215c6be86a6834f0b7c035806d009e01bc026805115fa02d457c832f1602069c58488631652224c46788d3164a2c742868dad1b3233fc6ae8a911cfe2c34582843315e9069e035806d009e01bc02680511f62179c0d3432f816a010457884b51652218c584832f0bc21794582850380920dbc81091d102ea05cc55d8d0a896b010457888cf11a62c9458e800f8526003c22bc7cb19a90cbe05a886b0b7621a44598f0b0ade030c035806d009e01bc02680511f62115c1978b1c88af01ac036804f00de01340288fb1016a2be457e82c903fe23541988b25152214349cc932914710cbe0208af105761d6c6c680111ccd0b7e19783ed05be2ca21e0c36f23cd0cbe06b8b2500822bc446a8e6716390b7e46788d3164a468c58e412f825e01a2131c64b1c110846428860325ea036c8c841f986de105206bc85307723b8c41888ac816b07e406b8b09016a0104578821116022c540d3c1ff0e6211f40d3421186ae18343aa902100923c0c6b680f71a1e01a40ab8159156e00bc2aa8f450d7107e606b8b09016a010457885e10bca179c5828b011db647143aa8d6d2321035e06b8b2515360f0206bcdad016b07e457a81ff00de01b40358051009a013c548821110b2214c16e80d715fa02d422b8873147228dc0018b250a1a24043638fd7095e2c2454d82df1652098c1978c550d32177a257c56f0ace2c3425a8b0488af1c9458a42df83fe01bc036806b00a20134027847309123ec45808725034d02d642c85e100822bc405a832f20422c042f385e91612482458240b58bc20b7c0208af1016a2c241ab80fb1aea4c5c8819028816b178406b885900822bc41ab81f915ea17942f38b0516022a3c024845703723c0c58e8aef250619b405a94ec842301045788357095e145c10844af895e010457883f318aa2ca44698b1d0ab21a3434c85471612346c2f38b00895f013c028806b00da01bc0268a9103fe12bc027805100d601b4037804d1522140c5948a39147e26c41318b1503f22bd41f38afd00062c940208af106ae1c943628ed311a6159458e82bb0afe1f2c66a841a8aff31542ac804115e20aec1f8829310764e8c580937118de118443385d50bd62c12131c2630a2f01045478af08a0701045788d910f8112be9cc8b1486a3150c62a41f980822bc41a881f888c307fc0488095089a1cf4906887288b71cf443941c1836e07020f4c35103d10d6e1e48d4e83ff0d0c0208af103fe2be41a38af506b60aec7338e2525c60f2459283930783233c59443938abe441c1fb9273005e1af4290943c86b701045788b1d11aa0cc459283c90a1a1c043e1911486ab1d3c69b42378e622c520ffc34303f22bd40208af103fe2c7415d8e67083621c462a8b290ab2233c5928cd50f964bac96886bc83f307e4108cb1d03ff234c9468b2883f301045788d4f210a0f2410841b79ba606dc07041c181ba374c0e092f483d3219c0f441b981ae115c90a40b580822bc4037806d00d60144026804f19aa4b04034825b164a2bf415b8ec50a2e088c6e381d313fe1d545948fb11a522a42020c1ff164202d41e0834b06922bd457c81f9161201042f085e50bce06e45828b0104761aa2020c1f9161207fc59080b506860104035806d009e01bc02680511f62024404a82371202284c580860d11a6233c58e8b2505134bac88c42678cfa4c9211bc1ff164202d402088cf046e2c920fcc1ff164202d41a48af906962bd41e08343008207d46ef8f23031a099c0fc40b5808207fc5908289016a07e219ac2dd25690a2602081ff1642098e4698b1c816b02d46ae8af483630b541e49396816b07fc59082e9008201ac036804f00de01340288fb10e6607d46cc850d23462c344808afd05862c3c57c80b51b5a))) (q (q (ReplayFast.packedGroup 6 0x34621bad02303863aa2036c257041a2b442b78037006a00e434085d113ae315c6898add035e2b9439587310e4a2b845628ad5119e01b45744257841a2b442b7800b006e00cc01a803906ea2b9412b85d113ae26c462b8d2b0e361c7456a86c30d9a1f7c56e8c9f0e0e10fc8b18aed0fca2b8441b854b0ac2129c5624375841a2b442b7800b0b760dec56485e51ffa3c3c4e986cd0d8a331c56e8ad506ea264457443758bca23543258ae106ea38221bdc20d15a215bc01b8035007211845768681119e234c2e88ae915c2275c337837b18ae344c56e446188c22ba42578cff15c112be2308ae90cde42441068ad10ade00e46d3894f07722b7455c8ac11eaa546a230c8d515c2118419c8ac488c32354570820d15a215bc0058033006a00e42f388f31e1e275c36686c513622b7456a84a906eb10fc2fc43398c064c942b08dcb24e64114941833187ea1a9212ec8cf15d108360d78ae501862bb41068ae911a63664570424b91a62b82106c1af15ca030c4678aec835f3f7c005c03700721c840058ae5041a2b543628d2b13fe281468b895b04962b843ab8ac5035e2b2412e8ad1261e4f4212ec00b15ca00e401b8721041a2b546958a0512b600d42b785d104af1a048b1803e849700e401b8721041a2b546958a0512b6002c572803522c62bb44688ae92072092a106c00b15ca1d44562874b15c21d4c3908037006a00e48b1820d0fca1c74502895b035e2b24276824b95a215bc34085d0835f16ec2f18ffc805b06bc56a8033156a1d8c727802d157906be56a86c50e4200cc3ab8759158a2ad40d58e4f190a4092005c7210b7600dc01a803910d60174568856f049617842f385e5158a2b240058ad51a5628144ad85d10cfa1a04576833110d61d841b785031a160adc6e3400b8496179456485e7158a17840058ab910d60174568856f0e9a1d5423281af04ad092e0058ab910d60174568856f0e4200dc01980350072423c897825d13ae1b141a589b118ae2b5455a871d0e9e1d545708ac5103212aa005c00b10d60174568856f0e4200dc01a80390bc2179c2f28ac51592092c56a8d2b140a256c2e8867d160e1d84198c5610d7d092e2f28ac90bce2b142f0886b00ba2b442b7874d0eaa11940d7824a801721ac02e8ad10ade1c8401b8035007244bc12e86cd0d8a2b7456a800b15d223544678ae115da1d3c1268ab506922af212bcae110d60174568856f0e4200dc01980350072095c3aa8ac511e6179c4eb89b118ae1bd4255425795c221ac02e8ad10ade1c8455a87670696119412e85e11db6095c14fc70d0507215436d86d9184109764398e17211d095e68088d515d1092e06e85b50df216e442c870d253a4a0a0d7c721033e06bc55c81bf01ba03842da41af956a2b8401b8033006a00e41a58205128e32246148d631c9a28d42e888d315ba19f446a8aed211206ba11bc2cb220907fe5b385e516d1069e7aa8bf317ca2d0c5f69275171505f61fa88512625029e77e8ae311322f42037d421172617a45d2406b848a08f409a812b09d201a2027c7b502a232445ae806f009e01ac455406f8f6a32440a88bdb115232944c88cd50e9e0a0a027c1510f6a2e7c45581511b4e2ec42268be50d8a1ed46488b5d10260ee45c58d990586013c2b48899012201bc15d8935168627c471d40918abe3352037c04102a20ee45c5881319aa366402788991b4e2ec42b487b519222d7416184ff073e2f94393844d0d8a1da45508ae500de20ec5fd87df1da624d442689ff13e2259c74387150e2e1bc423b817d035a3dcc4a99043070101ae66a87b502a215740368bdb17ca01ac5a1875b226d01b636b926e80d7054466a855d00de2fec1dc8b8b1026366402788991b4e2ec42b482c300d606ac394806d126a34ea037c3cb19aa0ee43da87fb250231940cd406d835601ac24b81511b4e2ec44098cd51b32013c2b483b917160b0c27f839f0ed2224c0368bc1126a25a417c93c102a20ee45c582c3073e0bfc05f85fb1f6901b602081511716224c39481ab05862ec45508813113616ec2b38fd3014e24d47698989009e27c44b489d313fe1a0403686ef20220bfc9f694b90f62166c06282571faa0dfc0b2945080db01040ee88910ad21ca4160834503563fc449c899f126a33444b2894912ee25a472782011be20be417e802104ba052c2ce8f3a80d705446d94051a01e03a4947404f979a05445e7404d8ca63d6a020c091164201045788371009a33d4584404d80d601b4027806f009a01447d880911642069c5928151163a07fc594850d12021b340208af11d4a2c0439687e520722c344ef8b051e4a40320ffc09122c62c820d3c091164201045788a151e262c7204ad1d30cea4452049ccd50ab619cc8e9409181222c1404a8b2901262c042308b1106622c742ca804115e205fe15d836f016b399ca639107186a430204ac0931602024458284611622233c14f40918b2a010457880b506622c740488b2906ea0aec69b409181262c0411b8093160207fc0488095034e179c125817e834f02d41988b1d161217ac19c8e1f0cde2c9205ac0931602069c05a81ff00de01b40358051009a013c548873d095e2c7446988d516523c2c59290910cde369c76a88a9129e0ee466a89011eaa485c28d86c7259223c46818b08895f024c580804f00a201ac036806f009a) (ReplayFast.packedGroup 6 0x3bc201bc2050186095c0e78c0703ca0d9401b89870c1a097414480a729ca0b244cf835b073e4b8c1e2855b0d7e474c34f91af0a26208c20c919f1c86496c3668db686b7030c73c810b041a10547bc9433064b49cc35d42898766438201bc36503ca00dc10281cf1472097414488731b6e1cac1d74289a832235411dcdf3177d073e30380dd0476073a12cc607039d0816125886b040a4db210ecbc3011e2eca102c21d049608142ad825923a6144c290860d267a1afc0338289106e131451386ad264e47bc7948303803649ea144c365049608142ad91d30cda183435f8647006e0794390874d060602fc08881751562040c55f425986ca096412582050ab6183435f91d30a4219b4323803703ca0ecc20a83eb005e151c41b87210e9a0a2405f83038606023c5d988cf17690c0e5e288cf1785081630692e3039e08741b293c70ac244641028f7905ae508a10ec60d10d60874539932525c637f49b6428985ae0c3c0888c2d26a60e6a10ec36510d61a4c34b802f04b20a2410e850d28c10a261b286930d2e00bc12c886b1136518212cc60d0ac23dec88c425786ca092c12b41cf839e4dd212bc28916ed092e1e481e506ca092a01bc2590692095c306803716ee0d94144c8cf11aa2de45b9825d98464c9212bc259069218340398b79119e234c5bb8d5d16e501ce353885306ca095c76a8111144e0c0c039424b9aba092a12cc1e510dd095e429915718b62ac2125c8ab041b106c1398e78840b183488c86bf1ef6105403692731e1a05dc35641cf8d4e216406e81ce80e7214c62d841b1a321052038c3650d76095c8e986990ab600bc971898e80db158435f8f7b00731a64678403783ca0d9414491b8806b538c01740338d4e3592016c24d23b1002e56c800b159a00d40168721198500b60058acd006a217c01b8039005a1b0c36686c515ba2b543a3806d0e3a1f7c0198aed0fca33ec5704033918e271c9d68630805b00d40058acd276a27fc5038d1711ea01b40388033005a330a019c071276a01b456a8a0712fe28144d9803500162b34039888300662b12039c34306be28d2019c00b159a00d442f8033007233e443f8ac90bc24002038c0351572002c6798acc80db002c566803500da33cc55c406d940e25fc0058acd006a217c0368abd146a0d0c1a28ebd156901b601a800b1fb62b3201acae500162b3401b8039041a2bb4036881304ba2b74366835b06ea2af40388ab506de0aec01a897b18ae1c7c38d87df0e421cc441e8ac50aae004420c4035957a002c5668037006a28d41918ab90592092c560407180e600dc0198071006a1ccc9da8a0711ea25fc103820504b20aac4ae8993064a0c8c16483e286eb362c8d6863086b7002c566835b156a0d241a58abd164e2ae21adc34300162b3412e8add0d9a030c5688895064e2af41a38ab9049607941ad81af15822b145748ad5020e4b7c16490ff276a2b244ff931b1a2e10fc78d432781f60dd46c5425d90c61fec193406d841a2bb40058acd00da2b142fd825c86eb440c318425d80162b34431869b1a062314513801080db2b84395820d15da002c566869b15362af412e806d10e623542f48ae9214a2b22036c037006a01b212ec34315c21cac0058acd041a2bb4431803700720d1c55c824b15820b2412e8e4d0e3a2b743ef8327a3fe0044463425d841a2bb40058acd006e00d4503897f064e0f54681424b90c60ecc16b9147257618c2106c24b041a2af401b803500720dd423087210e621ccc3928ac5156a2b5402484ab02520c944bd8c571a262b744c8825c89572af41a183470a7a2ae2230c037006a12ac23044af8766338a255c037006600e44a68c571a2634ac38e8add15aa1f7c3d9883b106e0a9c3a78ab50692081a1bac00b159a17dc1068abd006e00cc01c854b0ac22b1439884af129a26c462b83750956129c6898d2b0e3617a421f8add15aa1b0c56487b326364a0c3868ab92a06067c1a38205156912be55e8037006a11864bd923d1582233c8d18ae886eb1cc40058033007226c425584a70bd210fc56492b10b6108360058acd041a0dd42c2835d06f7012c84b437586ea002c5668699187d0dd60058acd0bee04041ba802e86bb219c1ae8c8686eb234c5708c551c350c362b0874d223d095e34e9424841b233c4698ae915c215841ac92eb23a506be0e2836305761d3c8de821b035e523c4828d4a835f0d8c3a781c5237a0f1c63c86d9019e4c7a036ca3f146e315c61492972769002e0d78257041a2b442b7803500722b9439587310e4a2b845628ad500161f24036908f0ba2179433e830d159101b612b8ae50e4a2b543958ae1041a2b440368aed0e662ad400587b315ba1b343e3856f13a6171c15f837515720b0455e886508c10dd60e283632375002e1ba8ae904ae1c9456a8733156a1cc4562872b15c201b4576820d15a2002c1bd8ac920fa408c23291c50d86213c0e281c3157211842b7908f0bc22bbc8c84461841a2b441ba8ae9111601b4576856f006e00e44e989d7133e000c62b82c115821c7c55e87df11d90dee2dd85e51ffa192c4e98cc71c1210fc38781c51572000c56082bb07da4a1a1bac2570e4a2b543998ab50e622b143958ae100da2bb400585bb006e00e43e288a924de1b0c4278375159217947fe89d718ae1c7c3ef88c51f36231c41c93110a72)) (q (ReplayFast.packedGroup 6 0x9cc1b994c70419014600e8dad0a1a39fc0a8926707fe217c03d80bb180e09a442e803f10c23a244a78609242e0f6c918867d08e1007602881f50956017c134805103ba07d4069885d00f649fc42f80bb180e00fc427860b06e63f7c0ec85c5003a1c84065923b0fca0b048b480770986474c35f8f790c0a39e413f826f205610649a5851307aa0e2411b878f17ad01de0ec83730c1601440fa80d30176217c4308853097e0234a798edd113a10640e7839c80a302ec42e803f00a22ecc1d88b3480a301ec42e803f00a22f441d88b3880a3217401f80511d4a155c5a2405181a60144596860f24d1014642e885f00a22cdc789832c80a3217401f805116663c4c8eb405190ba00fc34082690582017c03d927f10be02ec603847d0bc611b487d92e70972274c36686d100a22f749368b4480a3178c6638d05133a1a0432580032166026402880c700121b9c4df893100ed017e069885d00f602ec134885f1ade2d5c02f8b3d1e2630f202fcbab17760dcc1b085e31732017c61e4361868a07d45e4803f17562eec6c283730c1e123454a927f180e01441b389c5139e358c4c6897323523bb430f80e306c2045405f804b05fa125c0d0848486cf07d47ef83731b0a2f9c5d58bc9180e42cc2cf80bf087e023424a804b243230f2069c0bb10ba034c255885d007e0d9c5f383b191a234c21b3c84f10a641ec1d8885d0176034c1b3807b24fe217c6038269007e183c74f832d23ae032c23e85e308da274c4ea8d17198e296c27686091d960ecc0cf84db259913b61ed947911761b142f744db909e214c83d807b10f634e405f90b3178d0ec642e80bb01a601ec93f885f180e09a401f8853109e2eac5d28cd9172211f4255907b093e2ea41d886090d8a3a7c2f0947881a70d9c752805f01a5118634a85f486e3113464286ed04c2220a0a6ca8d029a2f1a18cc6570be902ee44080ba842f2144941852700d102ee1b98601110a218405d81f5042e29c438542178e423c9442e803f18fe2174792807b10be00fc0658269187a077493f8217046e1f9400e4237a89a25d210bc2691e4a217461e81dd03ea180401f8851116e0f6c4ba860913fe1bdc473923a81773c9442e803f09b6180444287211e4a3e143a980ba81970cb43408217179902ee42e803f23ae217c196807b24fe09a44fb8c3d0d0215bc23e801d11a21f945ee94290d8a281462b895b14ba174445d8319143501ee42e803f10be01ec05d80cb0c02157411b84db1f0a0dc4230888489b72d044688b4488c3217c03d80bb019621742ae846110a24dcc30093d110a6213c27693eb10ee136c83a851f0fba203c71c8279257508de42f807b08c215740fa860127a23f7c276942f0ec502ee42f84610175002e00582368083010460b44218016010421048e5801601048b748e38082002c71748e18082002c95c431b8016010418d47e9801601043f440b38016010405948158016010440a48df80822bda46ec04100163f9246dc04100162a5a23dc00b008211ea214c00b008210a2073c00b0082039a189c04100160c4a457c00b008225021c5c04100160e2a446c00b008244fa015c04100551c460208710910701049fb453380160104299487f808244a2438c04128a116ae00585aa8f6301043d8414d8082053240cc00b11fd02ae020800b015519660208658902f0104005906c8fa3002c97047c38082002c48a45058082002c282475d8082002c6fc47598082002c9a24757801601047b94751801601047b3474b80163eca0d4c00b008206a226fc00b0082137a3a3c04100162aaa030c041001601820e8c00b03a11d06020912a8e47002c0208afe8e07002c7dc46fd8016010482146f98082002c7c046f5801601047ff400980160022373c00b11c91b9600588de8d67002c0208f948d47002c471469580162372347c00b00823052332c00b0082243a32bc0410016242a31bc00b008223aa03cc00b008201e202ac04100a918d602089028c53010447045f5808237822eec0411f3d176e00580411b7516560208c188177217c03d88510bb616c42ca80bb1fbd165642f807b0b2a40e443090950fa5176e42f860100f5165642f807b09da3f7a2aecf1303b212aa134c8610aba2ddc81c885d007e09a4304889320ba21842ae8b7702a22dcc3f2885f16d22dac9a38f250a1a36b45b38b711cfe2db43e889df16ca182c7528723165e2d2490b805a84d321842ae8b77137a21842ae8b7704d22d2482e885d007e05445b987e510be2da406b903907720f545b593471876176c84888910d022db43e88e7f16ce22ec6228a5b16ca3a9431a455d90c216545b990950ab912ae43084aa8b2b2174468803e8abb21845b3885f16d2417442e803f1d92155c5b2922527ca2db22abc1d91d9114f639a8d568957183c38544618cb601ea169c00b05a510be89e8fad167510165a18bdb17ca3a045f643e3a29a144c21743af8c0616e21bac8650ff64804202914086bf4a0c84d42dfa6be2e2a125c75b098901c61b182de806f0d9401b806d049621ac03880c326d901c601b886b00e101b62fd806d223101c612585fb13ce07941b280711ef201b49b68e791932156c971435b81f2044201ad39b00690a462ee806883973b1c08841938326033c36c81ca84af0f2473c820d1ab500de1258036840b0d9414441cf8522) (ReplayFast.packedGroup 6 0x38429549b38e62392a4d6c895133e0b4448749a78d4e2baa4d0c6c51a560a340f14999803a2dd44cac8d516ed264e22186ec90bf181c42f499190c64e6c74b802f0c623c424c7cbb10ad2171a1e1c89b24fe3c9c3fd83c292fb17a43c987b50f8a2f2c5e3873d0d8e4754439495d8bee373a4a9c35307660f9c20a494b88e24c7a4a3c8070c6105f64988957082e115c061893112ae105c8d7895d100634fc5dd94e30cfa05f420c83430d4a1e4c8b18be512fa251c4a58e2728ee4bd44a9497d97ce2eec33e84190686105c8d786a50f261f54a3b83b7078e2e145ab8003147225f43908eb317321d247338b3c92fb254c43985e11a0d25769398ccd2281255e15a88272281254e5d585e51c02267467e8bc917ce222c5d58d85011e436c45280bf02320e7c0ae494b97c22f9c49880c317aa44c44a386a500d2157c87191d30bc2180c2fb8b9917563614601494797aa458c5f28faf0e7a145c5cc493187ea0fdc017855924e61af435f89410c0624c24a0c3f507ee00bc20591af287924c649894e7167924c606183f507ee00bc2ac92730d7a200425886bf12860fcc5b783ed22c62f944a085211261250e4298ed492630d245c28be70cf624c40ac8b5706ca0c224a0d16317ca0fcc5b7834917560fd41fb802f0ab249cc35f85e10d7a20041f68b8501862f2441d8837270a102c39092eb10e62f9c51c8931198e2d5c85980bf23163b52498cbab000628e43068e151731248e15c903285170b0414549218ac217fc82243ffa4e61afa10ac6071db505461ae858480bb0d3c2af855918aa3e5a009d4430fbe22cc0a88f7f12422504323893112464da467f805d29ce490c66e92eb151624fc9b38721049e0ae41a1836506b2085420b80131eea2dbc70a83d505820ffa4a0c9411162250c66a49419282510c0a88f7f11661f1468a83cd19fe539c9448a8b26ce3dd41a58012928322cca2189411286335445887c5183a1e4c9b38be102a224847bf8cff00ba4a2454586bb0d823dd48be853910660b043178b6e9287510c02e90e29283510c3ef82bb06de106c66a87cb0abe20ea009d44302a23dfc3ef88b300ba24fc10a8e15147228dc68b8c290026438c98687930f8a307473f8dd88027510c3f5867319ba4bac66a82b906ca0d6420b8f7516e20f54009493f8ac24464258d3b719b90ffe45983ff147228dc61484b117562f242f48181231912c63f58c4916e106066638847273a167c2d08fe70892227436a86d117c10176a2187df00ba337435a93b680bb17dc30685e1288633fc0a88f7f11660ffc3ef893f09fe1f2c2af88b1248632ac41d86bd073e0ee4390805d1eea0aec33e8c53180e4d9c161834b10e628e451b896b1da6358c73682fb1f8206049ce84b10da6227249fc8b30c1a08542f0944302a23dfc66a930d0f261f1460e8e7f19024a247ba94e726ce0d2c0d58dff10e524c6a2186751a29248e02e943b18812486a2188b3270e36646c14431940e17644bf8430923f027c190491d81ee045248cc02f0ab21a6470c491580323b1a064c11f0192244637389228807263486d42d38eae0b4a093c403253502860508145024d243e63889350ef21dec167890b89b213541148460920f1b9437e88ba920b1a8c4aa48eb8f2a42ec02d89f10ade15d42bb8c8918e234bc83b8cb911d511be4b98c5108dd240e09a839691ff4a0c2dc40cb8582032c6244029a79600a2475c6e5134d06360c681ec85b3432c20a407d85b201f2474c7c72469239e0a990aa91c31a5449d489d818a031c23048858cae0cb2440d24113fe0c5c695487b947228dc7d08c2910fd21de39980e710e521ae0d282f890c3212416282c70de200248ef485f88ca0a0c9a446f78fbe34ba0f3c75b03cd0f0e93f90a107861bdc42eca772281203e5618cc522691f763628345868a45923b1c83b0ab2157c819802e83331b6c0cc4753954e48b2385c86b179e007600e93ee8def226c93f83ed15c51aa616b90e6834f143445688ab0a421aa41f683f316ea030c5e7867521222ec42b49115034d1aa63528cdc8c1f030c1348b2b072a233474243d182b20f4418441e38cca250c0f141d9909621146448d6303b1182e9d0937e810b53fc23380848c0b11f44cd4601845608a447045ef935219920f9c089010e123c00d81f28a6f05dc91744cb88ca132c267853723de43dc93545c5985a1e422e1c91924ed157662c93f083331b644f681988aaf0b54354436986d22662295c0810b65109606e842525e6038227cc22d0ead06de42c81b689db13e498444038806170a26dc6a311c9130e06f8e612a2601a225fc8552566038225cc6d721021c32255c0db02b9125636f878e891b17ac5e144858a563c82041d267010511c636c86db019d0ffe5548a950fd62a62117c3bd045d0cf65f68b59068e2dc2041c08317d9014619e833b03a601421d8c1d30b2a02741228df486e7162409d864286cf0fcc465436185be24d2196c7a10f3e17d2147cf4f168653845ba4273837e43d2134c3ed01ad08de76887411a5d07464248a3718520d2407381d1051e1992106ca371ac628fc62b81d9a81e1732069c8531abe07143ea93d90d79032e47389768177214c42891cf01ba47b463e408d8d46199203dc6e7126101de7748baa80bf43a45dd405187aa08da00ec01d02a2014466e83cb1156)))) (q (q (q (ReplayFast.packedGroup 6 0x4c341cf83b9170239b44b5924f21c51026733842d0c562f4420588b107724c3415d809505461d744be8409072605dc203475d885a18ac5e889d9178e02541c78b53210a31541f38bd30ffa151c7a68bcb0eba25f24ecc38f16a61c2c5e7834706962dac59c8a8f08163154968897c8ebb1c2c5e7873d151a191c3378cdd174e093c2f4844d10e628e468b8cc7121a379c3ae497d9df24c32315c70b179e2f1c39e8a23012a1fec315442d8e162f3c4fb842d13b10d5615d8354927b0a8c01c442d885a18ae5e58bc9145e02543858bcf0c5621cc46785e717a62edc34d880110c60044464462b812a1f7c3858bcf071e2d4c51c8a3f0006315c5c08e4b176e233c50a442d812a1c2c5e790890ff6288c5e8412f8ac21d3441b40958c5610b45e8812f179a02543858bcf119e2f4c78f91408c5710b45e8812f179a02541c78b530c5615842af8b9525822e040018a39127a28bc3858bcf10e6233c2f38bd31a7e2eda49ec12f179a18ac2b08b950e1627dc5e7462b873e10b45e88a2f025e2f3404a870b179e0e3c5a9862b0f2646bc49e8bc70faa0edc3608b810bc2000c51c88cf10e62f4c3908957107924f60978bcd012a24f47338b38927b10b45e88a2f0e162f3c1c78b530e7e06ac5818a39115b21cc3dac5e10d8118ae0978bcd085a2f4404a870b179e20ec15a9141144510b62168dad178d10b604a812f179a18ac216862b025e2f3404a870b179e0e3c5a984b111621e4c3da8bcb0d8e105420b86c106860aec2f08b390dc309c439f81ab1bfd18ae0978bcd0e162f3c1c78b53073e0ee466a8b810ce6157c3e5883710761c8415d8b390d820d2c0d585e10c55134e66a86731df110b62168833082d10b69218835082d04be0978bcb13ce2f4404a838f16a61c2c5e788d317a610b46d6914116d62f1c5e484d31672358485d44d385624a1a22bcd1721762f1a097c9e70a1a2f42035c243047a01ac01784e524c204ba14ac8d317a502563858bcf071e2d4c04a8a17068e0d2c5e88b6b16720fcc62a8bd3052a28d2205c67519ba19cc1e59114852b0aec2ac883b029b115ca7340958e162f3c04a8bd3147602545e9829507aa1c2c5e7814d08162f3441d883d09621ed43908bcb27621af4360867d0bc221cc51b8cbf28222f22205c09514de2f4a0a6c09517a60f543858bcf029a31545b5840b19aa157c51a440b94de2f3467f8ba7071e2d4c160870b179e15845ca897d0bd2490c3908873146e30a45e48c4929ce2ce21e1c3e9224d05363858bcf0ab228d204ac29507aa0e3c5a983f307da0fdc1fa927316d63a2c5c0802f0786226c6d6850d178e3a345e58bb71792102c5e687950aba1f8459c80950aaa154c5ca8cd5029a42445d3409597923a345db8dad178e134c3378cdd0ce62e9c91083cb012a2e52269c3f51279102e2ac8d09107a12c437088ac87871c2c5e7838f16a62f442698a39078629c441e872115050f0e3858bcf0ab223545e642958e162f3c14a840b07862a441fb802f0ab22a2a548cbd307861c2c5e78a73106a20cc9218a3a8787102c3858bcf07862a2e5e68a8b11aa2f42545c8ad25f222aa539ca6f179929c64f38bcc8787102c14a870b179e0aec59c83c324e62f4c5388bc7147612c43e288b094e31c2c5e7838f16a606ac39f88cf17a212c445886c10f261ed42f08bcb04e21b1c6ff4a3b919e2f421e1c2bb167210343858bcf071e2d4c35e92eb17a20f0c511c8cf17a50f0e1ea836707da2dac5c08e8b000625dc6248bc8871f2f2451d8bcd0e162f3c51188cf17a609345b58a2f071e1f7c40187fb100249cc5e58011005e1b346a88b390e6638d462b8a3f10e6178435f855f105a4b8c982438f94762f343858bcf1446233c5e9824d16d628bc53983f707ea292c93983c314e225fc521838f05762ce435f8733159d0e3e3858bcf1446233c5e983f524e628ec5e683f7149628bc1c78a838d1a21ca1e1ca3b179a1c2c5e78a23119e2f4c53983f7149609345b581dd16720aec1b18517035e0e3c41d8b95178e1e4c36283c312ee345c6ec8259174d0f0e51d8bcd0e162f3c51188cf17a609345b581dd167206bc5e386c50a2e2e541f68b810592004429283f524e60fdc52583d5078628bc5468a831c322eda541c87f0bce11f42b8820d841a21ca539ca3b179a1c2c5e78a23119e2f4c8a08365220d29c61ea83ed1e962e02525c5590abe00bc97183f51e3d27f63d58628871f1c8451d8bcd13fa0e3a51dc70b179e2354511c70b179e2f4428683c9179636b45e38a3b0362292c39b894f2122191c5d38a2314e22e546eb844d13f2312c6688a3f0b4e21cc05f947494e31c2c01b8bce94df1c2c4698bce94972f446ae8bcc947728ec5e84a458a1a32444a782771b4528ee4a78c9104ee337251ac8d3179928c62ad91d286d303740e0885925ea0f141b442598c0612d472992e31a9e09640254a2f942e0d0c3858bcf11aa233c5e68bd3049a2dac1a48b391cce0aec514cd4f07264b8a511c70b179e17942f48bb714262e5250bca1716a5286630185792411285e3858bcf068e2dac1a58b390e162f3c467933b0f822f4a50ac99117a503a60748740942735cc01b49f78e622f221e1c3c315c5279e38588d5179d271e4e380c313b336b45e849c79b5a2ff24decbc701862f7a2efc5850bbd26d61f784168a57) (ReplayFast.packedGroup 6 0xe740b8932316ee0e6c3fd86e327fe09e4034877f02da201c7a38454885b0054053927f06e64e3c200842d1d9e1254264c2e312051256216801524fe0dcc0b680a7271e10043168395047a1e1c410442d802a49fc1b9816d014e4e3c200862d085a05d49aa88e70f0e23b2216c16d085a007400a927f06e61fec371876120421d7a21bd27f06e6316c9c7439b803a13245fc416d803a0054023888b24fe0dcc5fc80a7271e2014316816d0736005493f837308e618b40b680a7271e10043508d03101e4b020b6c01d002a49fc0538373271e1004767804711162f9c5fc87fb06d61cac37187df08e650a462b8a3f072a39ec1cb823d026a05b40958069086e454c439880f0bc223da216c01524fe029c1b9938f08021254171842d1d9e240a216c01d092a005405382e3008e222c93f8373271e20145fc842d07370e6c0b8932316ee13261a383b316bd10b600e8495002a029c023888b24fe0dcc5f38805271e1f7c5fc8aa51186177c0b88135025645342168a9f0a1e247c5e1880f28b2131426485e110ee01245a2491f802a49fc1b980a7271e10046ac45df91ce005405382e324fe0dcc9c78401143a444c04e823710c6251c2ef4237803a0054023888b24fe0dcc5f38bf90ff60dac395938f02be1f7c5528bc3046e315c51f887328321a8468548e7802a029c171927f06e64e3c9aa824501e108de3dd8236892b005493f8373014e4e3c20084950f1e50d43168821071a239c0ba88ed91924b0442890190879239e00a927f014e0dcc9c7840102f2005493f8d6b06e5230e00a8047111649fc1b9938f100a2ddc350932287370054023888b24fe0dcc053938f080220141a1839b16ee219419d882582ea4c8a1cdc01d07362fe2410c01524fe0dcc053938f0802201c1cb8e7b02da04ac7a3806922a6115600a8047111649fc1b98be7014e4e3c200880f28b21154633843c901f007400a804711161b8c93f837317ce2fe43fd836b0e561f7ca148c57147e21cc2f094190cda1aea316c01524fe0dcc9c7885318b5161e4a388c8892b005493f8373014e4e3c2008787092a0e548bb88531191125627480152582029a205c78b00d61e221cdc34719de2d7a1b9c01524fe0dcc8a0801506e6029c93f8a77118d0dce00a80a707da49fa172c86511d907ae42e83c0802b030c526801503d60b8c09d82450dbe0b943c88d3d09e20f0a172c01d01862934407801483d7030c5268015027207ac00e86dd01864db44ed87ff1c0507ae00e80c3149a0054099862d03d6389c9b6401581862934172837319be13cc00a437385ca161c27993bf0c850b960618a4d05c60b941cd8887047a16249df8c4e85cb030c52682e5258213ac63a865d06e50b960618a4d05c60b94278878707860e72172c0c3149a0b9432286410b12091424a91af110d0b960618a4d05c6102c17293bf06e5102e11e911307360a8c13c878f10aa102c3224015a98a151c36e823d286a09e41cc917705460052407c1390ffe4db2313c8910c4d0b4e401802e815b02b426c84d505a5132e30384ca8f0b1b5c801842c8ebb36e45dc42d985b21062385cb5b101e2faa33cc3d90b2918c606180468c031dec3008778831f063ca37421f843e042a315c0db06bd183e5ad8beb177e2f649c98b408a4f0b8c3c28c088a43148429346098ade497c2e545bd8a42144c3c64583944201a2280c2c3024624dca8b44998c122e2a01fc03f17f5118626c84d508c111c636f8b1a8147028c48f40298db6213c23889ed06a600a2242c48b005d115e36c915888130b1c35143fb946e30a451c82c11bd2267c0718d5284db33fc1dc8da707da3a244558ea90cee19e4136860e8797218c8ff8f0914d50e3e2c18ec685c31b943ac403590c600d46188630806b218c53a80348553054c00b416982ca05a486b415182a230fa14bc6572336141214ac2dd07f60256473839c808f1c2c5e783cb179a0a5404a804724e62f244038bcb0d9a0f2c5e6870b179e1cac14b88c311661f7c1c78b53146610645b5836f167238d446a89ff138e115a023c38f16a61c2c5e7840917a6011c1a38d8b16d5011e2048bd307962f3404a870b179e23545e88541271e18ac04a840917a60f2c3858bcf179a23545e88541271e2f2c6d68bc705c20e3c5a98d8b16d60b045e4872b0fbe011c4ff8c571a2e267c51f8de30aca21cc2c685e1174e36a47e18e90808f1e54160870b179e1cac3dd8d2f1c6a0aa45078485008d0aa6239870b179e28fc49988730aca17842de8aaf176d011e3ca872b1896289450787a71bc63c847388501137e26dc4b189c10552208424c80468c573d5413491468a831434996442da7ae1502204ca73079702541e5842d08122f42216c825104e1f2c68a8cd50cea105c35e82a3081705dc2a3802e881302541e588270e162f3c4678bd310062004939802f199a46bc98243cb87962f443858bcf08122e542b0860d208a288a1e5c409172a15848e9870b179e0e3c5a98409172a0a4c59c834b0ac202543378cdd174e0f2c15c883f0e421d345e38bc9081621cc2f28bb7264a24f420b440b8d8a02543ef8a3f18ae38d472f8b6a88130e3c5a9870b179e10b45e3873d0c562f445e486c513b2102459c81ab081619bc5d38c8518c23852205c38f16a610b45e38409167206ac385862b17a227645e7873d1162)) (q (ReplayFast.packedGroup 6 0x70a0c8c19104691d8673284988ebf3ad424c4753a81a00fa3a2d3c905511d06a4f81ee8e73471c12047139e7200fa373cc0105311916602820e8c8321bc19d462da54a0cea312cd7b05c9185632080468bfb1914023401d803a3dfa2efc01d1f11172e00e898e867b007419e428f803a0a3a2c3c01d0e89069e00e81a686c300741b042df803a0b7a020c01d008108c600e8230880b00742024527803a414224ac01d1dd5115600e8614886f00744f1442d803a1ce2206c01d15b504f600e813c880300748a443fd803a25121f1c01d1fa50ec600e9514873b0074720439b803a4db21c6c01d23c50dd600e941686e700749ed436b803a3df21a0c01d1b650cee00e8b4285cb007455042a9803a2fb214cc01d16e90a5600e8bf2848300745fc423f803a2e7a11bc01d178108d600e8bb0841f00745ae420d803a21a2105c01d0ecd07be00e8be483d700743af41c3803a2f6a0cbc01d0ec9065600e8bfe831f10fc953417d8c3e18940b1923681533d442b780a9202e24e44b2862082db1b9c49541358eb650c2095c75b0092183488d406b8d8a15bc47885e708fa01aa05ec9510d2a43548d540a78bce11f4106406b933e220202fc0a70ff63b544609325003a02f40538931002215643fd8ed511820fb4035850d000e213c746837511662b2c3b28837107a1e943c98e27081a1af46e486bf0c8e4a0c0ac9217051e17847058d9701c6030c4398a39146e310c4cf8d630e26173402f40c3803a2f045cf812b176102f60538931002215643fd8ed511821af44a094e6814f01ac28687fb1daa214442789431d1a0dd4a4381eb228219f434f82b5220e105c0538f490f221e2477b82410f2646bc0be83c728ee054c90b80c3017903c600e8bc1173e2d742fe8bda81874ebc97a910a817b00741a18007018622cc2db8e0b06de4ebc2498acb087a02f407180f117822e7c5fc8bb1203a04ae90d8bda81e301bc4398a39146e267c6b185cb00bd029e3fd9141290e441c34f806b06ea030c05387b70f0613d4631801b06de07ba053c01d056a4a0441c856106de1d92035c7fb01861b5c3d980a70f123b940359487228214fc3509281153e292c563406b8ff63b5403586d70f661e2409789312996230475d941a80d7029c3fd87b308e21b5c3c4806b01860fb47728cef290e21e475540a78f661eba04ac08701160ff416e80c305ca4a6c14e8294802b005481382dd07fa219404a8341032e0a64124818f1de6343411a401585ba0ff44328095068200540ca8299071a39ca00ac865012a343404e82dd07fa0e7443280950682030c07880152656029a078c8651199029e16e83fd2535027643283c0812b0ff416e80c3013a02541ca409d813a0ff416e80c3014e0a7417240a79ce6092403190aa813b0ff416e80c3014e08fc04e40a7a6aa005204ed27320e500561ca82a90739001e00390a101864e1a003c01524fe029c1b9938f100e100404e801b000e0b7443280f106820cec1ab81ec81e30054023888b24fe0dcc9c78007100a2092003c09d002a011c445927f06e6029c9c7840102da001c5ee82810ff6201c078813505ae39541ca812b047a01a422e870d038a09fc20b4135803a03c400a804711162ddc04e927f06e6029c9c7840102da001c5ee828117ce2fe43fd836b0e5620144218b5f068e04d421f8a9f08b2117c22e94351742279403485e9025621cc51c8cc70b3e168c32380bf02b904d600a804711162ddc93f8373014e4e3c200816d000e2f74140820b0e1a0054023888b16be027400d927f06e6029c9c78401026a18b43a94135833e0054023888b014e0dcc93f938f080205b40038bdd038604d2105d38f0802218c2c34135803a0054023888b17f20d1c04e80a706e649fc9c7840102da001c5ee8be70ff60dac395813510e61784a0c92830af904d600e8015008e222c5e18bf9068e49fc1b980a7271e10040b6800717ba0a045f387fb06d61cac0af87df154a21144208a39147e25ac62b82fd0e2a08dca2c80c514562eca078c015008e222c5bb80f1014e0e6c21b839f013a0054023888b014e0dcc93f938f080205b40038bdd026a11749604135803a0054023888b24fe218c5e1885316be027400d8373014e4e3c200816d000e2f741408be717f21fec1b5872b0fbe2114420870d0e0e067c3a9875505f22e84a31896e81e300541d980a6813b0054023888b24fe0dcc053938f080205b40038bdd0502201c09a8a1d01e2239c1058b770b0e0272105c2e306820cec0f6820f04161c2204ec01d002a011c4458bc3014e49fc1b9938f080204d450e809d05c6444c1cb8be717f21fec1b5872b02be1f7c552839b046e315c51f88732832038406892f4846f210438b87151da207843a040f1802a029c93f8373271e100409a8a1d01e20054053927f06e64e3c2008135117a05e209ac015014e011c445927f06e64e3c200816d000e2f741408171025604d43c2824507c652248a6416d909e215436f86dd026a149a003c01d0dc60054023888b24fe0dcc5f38bf90ff60dac39580a7271e10040af88050fbe2a9421687930f024ffc3168395073a46bc13c817100d24c8c28d8b77073605b448f8bc3046e203c0038481115a210451c8a3f1a2e315c3778975033e0ec20b6c015014e011c445927f06e64e3c200842d0f0218b41ca880526aa) (ReplayFast.packedGroup 6 0x7bc6a092650a8a24f6772833a8aff0a6491e8f8b03a60d0c147874f057615fa3f9c3db0f3e1e8427c889f0fe524ae3c9892a923f1e4c48f892b950e100248fc7930c8a1e5c5438240922f3ac48519330910b047c0918884920738fca4d8fa8872b10fc37d429d8e9e20fc61b883905460a741cc83950266215c6d8888091db1b6c74d48eb8db2117c38348e78af23e72334c66b0cd10e3e2c2838f0bb123861608499002a0a6246fc72111bd100e20189c48cd319a403448df9c6207ba464c2af0531231e1a1903a915722ac454866919a92236363822d034a077c48b47f3911e1fc43b687f324e20e161c2837f023e1be227cc88f117648c452c8575130e0e0427c837e90cb0b7c91944bb8c7612ec023485f8e9618d23f9c88f0fe21fcc3b586230633048c08f8318909322544ce880109b2187a422c47f088e18f2400c99d133e436c16787568f830aa414a879503851e5e154879705291e9632680268e871b343f68cb68c8b08543ea885e82fb267444a81210b8e0b34230817c8abb09ac3c543138e0e1c343aa8aa6812b049c04a40d79c3600ba04ac20f0626035c19c80950aba2cb428b92508abb083c18980d706723f1404a43399cce0a3a06bc31316b6191468180d686270fd49399249041e05ac5a683130ab21af44a094e7051e2cb43a48094862749241fa927302d62d341078b5b0e86035c2fb8a271d46229a06bc0d70129061e51b86cf1ac63224189416b8aaa361a04ac16b0aba02520b5cb49041e29e419c8b2d02d628e451f8a3718ae30a40c382bf242e0fb401a8b5716a2039c9de87df0ac24504940854190624eba0c3c63100be2d64596818707aa15045a8856f11cd150602f8b591a7e1f7c6078b56830f31245ab416b841e061c43940958c622d445a48a7916b605ac04a8541000e0f541f69249242e149443d8b568abb340c34d92490aba2d342aa8e188abb16ec5ad820f092e15742f085e9169e4ac4453455d841e21cc04a88d516bd0ce619c8b510d36399c92485591c310ce6733863100be2d6444a8517169a0aec10783ed2492485c400855911e220f43a79006830f083c0c38b5b006a2d442f285e7169e0ce45a64331866249ca134c1dd189a1aba0c3cb4902d6218c34d87a91a06451c5ac8b5707aa485c2ae416b8c622d442b78b491026083c3d78dad0a1a1e945ac900716ae225406b80a710e62d342f28b4f0a0609b490b93aa81af18c440987af0a1a2d6444a90ef16ae36b48038d5516aa1e945a8856f051e035c1f69249242e43f409b9205087e2d34239860d0092155426340d7851e237c1a187af0a1a035c7b889ff111a18349d44149851e0fd41589466824f0fcc7fa40ada6761f0204acdad015a23ac5a583ed04d2231c464854711c2291c04a8171005d02b647080ad1dc22d62056cd8b07e6219446385470fbe19f4188884b10920afc4228b5510261e9451c8a0b133a345c5208a3714f218c43ca877b23821bbc112818704a6135c26c80ad234a18845a582d1135a0df411586a3029219940b5815f01c6049a475c631113228e447083f311d6401c4cf856f1a062d42475c6311b4e2d3c7b58ea091cf171c5ab48e1947e315c51c8a0b1a2e204c5a48a790c6215046d683ed0f4a3dac5aa8b570a1a2d2c7aa921716b235548778fa3133e1dec61c8c831da215dc11488e124a9150651f8c571472204c2a08dad01ae1e947b588df16ae484c28690ee8a83204c3d741d181d6074206bc6311a062d442b78b57119623242a0938f01ae2d6490b85c691bf49cc158836f154649ca46ec80106cd236e1b7841b02ae0442466c2c325951e160b380058e360a340f1800510e11cee01c815088431f842104429909210a2000c2c5000105f6425817c83b321240ec40b990ca02e2059c47d01651ab62b48e448cf71e14466440b88e2102a014c6d9005106d603181b48c27184c35646438c2619ea00bc613002d04fe309813e89f7184c27d44f58c2613d227ec61309f9011e32180468c7718ec023463f8c7e011a09dc13b008d04c609880468cc7198c02346678cce011a335c66b008d18ce3198046825b04b402341338266011a09cc139008d139e27380468cd319a402346978d2e011a349c693008d1a4634880468cc31984023465f8cbe011a32ec65d008d196e32d804689e313c402344f389e6011a275c4eb008d16262c480468b031604023457b8af6011a210c73b11d5008e011842080d71c9c0354601912a1802000c00111bd05f6422817c90ef0d2443b45038c0e140a2d4cdad0b5102ce2f380b2919b500c84348c3a8d20a52074c0eb01d118162b7860480e70b54039421d843a090244bc897222d22b603290b4812f0d6404b489d91262372446c673145922262b7899a910741e411b47138e2637ea440c74f28b502ee1b280ba90f3008c44e43538c1a13120f3c35303cd009601288da804f009c446486f804a220a19fc60d067d03fe01c80fe90d30fbc91c40298d4e00a212cc36504b119262bc86488bdb17b4444470187921c02420d1af0829209644a8cb89047180c84642b38eb60aca156c06705592086411839a83ff07fc14c411d8f7e0472407c49719011fee36d89968f5f41fc10747a5a7f6083a3c3d481046d1e168c182408f0750641204781a9ca12623bfcdb703dd1d9e92d82a886570cac11f4765a86e))) (q (q (ReplayFast.packedGroup 6 0x36b412087970afe00ca27ec65d0cc2453c27e457f8afe0ecc1b2832d0bb30f0c20a457f8766197433080690a5f0ae4712403381a603ac0a28dad04821e5c318803f003a0a641548793041e0b040ec80330cba19849608069057213f4390874f03de0cec0ee88551d3913f678281838786105a019c299041e0b040758631007e034c0a28dad04820074154879700660f540c141cd8e9e1dc20c1c631007e223c19681cd005e1a5c0c186bd0abe4b020e6d3af047e0ad4a5390e31a6e08c42fb872103de073411b432d8ab21a4c35e418382721a5c1cb88590c7d00ce3c980d3028a03ac6d682410f2e076414c820f0c6200fc00e82a9006608d4450818283b30a3c3a782bb1e0a0f0c7334183858236b4120879f0f4218c401f888f05ca060c17d80c7275e0cb411f892503b213f42b38231046e1a4435d44fd85820bec49a884d246227144bf867d063e0c8435d917b02ce227c2f0887920d2110470441d98da615fa0c1c631007e223c1bb82e512de25a45078cbf185222ec18f867d02fa177c49a417d8aca211c2b6856b0c7613443be910f030624120a2c0eb01a61e4c200865f25ad03ae06980eb048205144ee87c0828b034c07591a3048103ae154803301a608d408387970f4203ac01f814503b20b94196892d003a1e4c154829906ee15a4325803f067614bc17281ef09fa07740be92c113fe4f0c4f98735047e04bc8af88108a5f0b9446f81ef02fa27fa0ecc0eb007e00743cb8145067600cc11a82a9020e226c2b4889501a60a643c9814303de1b340ec80690abe13f4390874d19da08fc16089df041e08dc1d993c30072386227ec55f055207bc366833b007e20fc41b82b5264e00bc2a3854520320d4c11f873513be386411b41d98286019c15c864303b110ae2b08a0283b3529c8198c370ec600bc41493a30d79058e3a782bb1a6e40ca0a2c797020e1d3c06982bb1a6e5362075c2a90f421e5c08380d3006608d414c82e50f26264411b81ef02c61f7c3f687ef0ed604bc11f893d08fa178c366864b0ad2077416d873505960b3489781d9063603ac4e2899d0dea42cc0a292e482c7034c3cb803305320aa43c9816305820814107416383de1b3444a829903de0fb4733842a81a700cc11a829905520b943c98f5509320b7c14f876d0482034c318856903de1b3449c896502c610ac250c2bb1a120ec4733442b846a18c42b4833b19da1cd436a41638fda1fbc3b5888525c9034e154876d04821e7c3d082df09323d54019823505320b9401f83db01a6192c27e88a10739034e0698499053200fc1ed82a90eda09043cf87a108020a7c16f8f55006608d43c981ef003a1b348909231126a24cc42688a1113e27fc52c89c512ce3abc1bf81630ee608b411585d90b761f0c297871f1bde077419d8293035e08fc107842b0882128443c85a08857169421588788bb319f411a82e5046e1a2444e8629028a16842f18387a64a08fa08cc80325c5034e01982350ace08dc34888470aca126414c803f07b61db41208401053e0b7c7aa82a905ca1e4c06985d9109e07bc00e876f0c7618fc268811910061fe40a1832d0e0608b41c38a110ef91fe690787f89007157c70c47f9886a17dc2eb476f87b61974330806911020ae419d876f1b8231223b7c97712f6000c62b820f11be428a2ecc567046e1a442b285d90bfa18fc32e843526c517662b382370d2215943b786611b39034e11a8567046e1a442b2849907b63d54154839f100604640a9920f0702262450085d9046a159c11b86910aca213c3fc855f0cba4d2c75880d30c76506c19d88df0e0d1fe6034888104ea1fe2401c6910932090415485fd0c7e19740ad92e3086a0f4c1078275000627fc9b1884f11021fe663c877191be0cea21ac43520b11dbe90785d98bee17623b6c7930ff11b5611f85610c1a41122bfc6d510f10a7e14f87c089fb15a47ec89370daa1dc43b7875722f10e764c48a5b07020dfc091811f0eda08ac2fa88bb0d0a195a019c92b00660a7e3cb8dad048100ce49587930066180c14f806500ce157c33691910d6e148c2be857b0a7e13f214fc6030f2624ac019891f073a0a7c13a825b11fd0e7615481ef0d9a08fc14c828304b2539c3868707041e0cec147819f0e420b041b6823708fa0b6c645857b1f550db6160819f11ce4a8c94180bf20e20bf41ea89691852312206ac6cd08fa4902019c6031256247c3c9857f006600fc06a832585720ad4941832481ab34241d884168067119c1b681ef000e117c11f8299055222cc00e803329ce0cec39a8e31140e315c4bf8a5d01aa200c41a85af073a083c14782c1189221561ea8416906b105c35d83d51bb9200e15c883520690356233845f0e12215436d894305724a0c06a8068806722cc38280330576200c77240338e0a067c45981ef08ce117c14c82a906761cd40ee8e31140e23d401989439072200e61b82a3082d00ce15382b9040201a41a18033051d15fe154892b123e0a6440185df0afd200e233836d04824b8c10792c10932000c52c82a90c62196c01f81ef0fe752a443e457f88ce4b0416f823f05321e4c2bf803f03de1fcc34d9273046e200c16d893c8fe74114685855904ea0ec42d488ca8aff119c1b6824125c6083c9608499000627fc4bb82df073e08fc14c82e50f261fcc33e8681046e15fc07185d708e6) (ReplayFast.packedGroup 6 0xaf60c4828f068634043e783cd0aa619d4a6382b1005e34740b990210579154e68083cd22a5149607c84cd8bf63b0a113c18907620a3c1a18ce703120ec41478343044d131e02487552011089e20c8841056249cca1286bd0a360af20c4c79301220a3c29284c7099a18c404a834705821bd400382410d3e05ac11f872f1a1606442b4864b0e7a232c1ea83ed09320e944528a4f14922724656838106fe049409182250aa61afc70c85e1046e38142cf8099126e11040c48879044e01022a9c5530a6a1f6436b87908e7b1a7c402853b27ea1af2397c2b704f2531a37acd01079a069a1afc60300c6036c1af92f50222040c07046b980921d542aa860d1e063d1475c462b91a651fa29bcc770b1113362638dad0735131e147834305761d3c4c040b587aa0f6c20892c10931024614783430122131c5b982bb0e9e133405a8b7885a70aec8e48f0505a5133614c84cd11660a3c2638b7305760a645a48343186607ac20d44c7812236b44cc44b38afe1624195c4f10d2618ea10cc62b232105261da83b72321024614c814928fe12cc29b8b7705320524a3f80910eca0864195828f06864244a63841503220adc1f685e919ba485c2638b628a6f0a640a4947f113626620a4c091051e0d0c671409185322d240488b7316de30cc0a4875303d613364678b7683d733541e683b91a2a4da42af8f0d209647cc4be4149829249cc008855912821af2048c0910432204c0f5409185321d94048947f132a33541dc921716c64da410c832b0532131c2f085e90dce2d9c99e88e6898f13345b786c504320cac14c873d0a6e131c3c3453796de0864195828f03ea11f429b899f026e384c92089ff0fce1e1229bc2990ade18c425944cd9132224c76c44c785322574259c8d30ea502465b7828f0966024437a44b3851e0aec14c8b4916ee30cc61a8011119e1d4a1ffc115230a1aea110cb0b1229086614c8221068614dc10c855b1ee22654a3f42218a6e0864147860d06860ffc110875287ff05241ff42218c1a106415b8875043f337436042198c1a0d0c1478049022e36240b991d10966087c26384cd0d3200e469282b1267a086210fc28f0686156c2aa802f0562349410cc2210432096c10f44cd8c1a012435c84cd098e05642d787550032158a259c28f009218341a18d8902e6474424585d3005e349415884b3044114de147832f86724c940848537065d1bd615d91370f963354a6346d58e5e1cac19d46d38cb615ec711468d85d20d2c31644cb8eaa0124265468996ee00545c645458eaa471423285ff050649aa269c08123121fec11991908807193408f84030b3d0e7632391990cbd0a7e019829e831b1a0423640d3992e206204bc06700c6190a019c03301a608d404b9283057228cc0698235012e19bc2008645047e00cc338866d09da083c15482410f3e4a0c15c824f0cb62254172879307aa0fcc1f38c55007e1264782801d00060e9416181ef0e421d3c4ff839d0d9a13e419d871520ee4d0c49b86870aee11ea04bc0d3046a025c9fc40d3812e00cc069818d0d7a156462a90a6831b063466e82b90066034c72f418d8482100400380d3012e00cc3c98545047e063484284d30d1226d461b468985760dea269c74f06f5063615481ef0d9a08dc2f184d3031a1c843a7833b0d121f7c415853d13fe28cc1f983e7007e126430280030cba1984276820e8d130d9c86c803f0c0a15fe32e866100d1134e2af855918aa39dc20b833b057220b439a806906ce1984302803e831b07bc11b847d0bc6159c15486cd0c8e20fc41b82bb056a1f7c19d87350a7a04dc4ff8a05057e331c4ad8e090b9a10fc071870f031a15fc46e803f09a61814330457f98aa4af44084545812e4c9206bc4cd0a8a446a069c0970066034c06b8561028b17cc35f40d782a20dea069c09701a6156435e8793012e034c06b803311ba00fc11b815b03de0074269814526d21002269c5591e0a20dc15d82b90a8a0cec034865d0a3a1a041a9823f0e6a31120a2c5670e421d3c3a6833b047e14f44ef89ff0cba4b0497184991da6083a06bc5df0551034e15485df046e035c2b380d281af08d412c8235028a12640198097046e362c01f8c55041e134c33780d689a7083c11a814509321e4c0198097046e362c01f8c5509a64c3406b44d3950e4d2a0a2c097076a342a06bc01d03de10041208645000608fc4ff853d1cce0cea069c033012e034c839824d01ae1262069c237012e00cc3c9803f028a083c1e4805d25c6100400e86bd0d1a00fc154865d0d02034c69b8837056a20420a2c03f046e025c0a2849925820ee42008355003a0cec2af932503de1af411f873513be19720a2c2e901af00cc62a809706ee134c1ac8a33256e0ae401783d301ee52140bc409780661e4c04b840126de22c466e86b109620ae42a3862e812f00cc04b87210e9e1d340f7804b01ae0fbc70d40d785521b3411f867d00661e4c9398039007e08dc00e8c45046a035c01785590d26151c86c860525061ed206bc6970c0a17841ac891c812f00cc154879303de03ac62a80970fbe1fac41c803f056a450204bc0330f2603ac62a809701ad03ae2ac8547106d025e15481ef0d9a19f404480870d421a749938c37046e3b9409782b9067608fc39a8c45046a084404b40d38e421d340f78f93047d00ce06980eb028a)) (q (ReplayFast.packedGroup 6 0x7cc41d855f0ab24b0403a83e90d22160424786bb26c615fc3308db480eb08fc39386c5041e126400189ff1d0e25dc1ea85bb05820b9410d825b1312262c4b389f5126e2594529844b0ad208d414d80750fee0d7a14dc5750b760ccc1ad815f0d0e00bc14d878d09a241d4311864711cd0d6e2ca8665247a24a407743338246047c30c868f114a1eb4314425b841e126400189ff1d0e25dc172837507ca048c112835f0f1a1fdc27a8665083a24a42ca80ef2479086e2bb81251a8d07ce2fb8e6719c60aec3ff87fd1b3e1a741f5835b0bae38649a5825b03e620a410d41cb8bee399c15d874f1dca072c19989810ffe367c01c835b0bae236c00c848e87d313cc36e8788867b1eb40d686ee83971d3c0e542778ea60cf444780b502b600cc2dd8091041e0b040f7801d0d9a0fa424c827700060e9452c85f710fa19f435d8647114a28245288a49141e32b43bc877b092a14b411587c284ef056c05a8057051e090413b852183d6399a1f4c28f02b60aec02b8e670bee0f0c1f4832f944e1d8a158c28f065e056e05a828f0686056c2908535007e0ac41ffc63100921834781855307fe47440ac86430d42156c35f45538c1a3c0c2a9895c856302d429a803f02b60a3c1a185030c920ac4551455382b2133229ac0b50a4209044688294899b17ec024920b099914860ad828f00ae024e049827689df08f4a1a83c30c662caa259c4f10785056e0ad8057051e4dbc13b415b816a08fc14a8091041e0b041cd863109660cf40ad83ed0bbe340c4ff81ef046e15bc2e3415b89660cf405a8241073608fc14a820f051e0d0c24c800313fe148420a841926960adc1588069228249cc0ad84ef1371148605a8241041e000c4ff84b3067a0e6c11f829507621484277c69f0a7613ba290c0b5073612cc19e823f052a14841cd80b504820ec434f8ea3041e000c4ff84b3067a08fc14a853512ba154a29ac20f000627fc11f82950d6a229c2a9452187621a7c120820f000627fc277ce190aa512ce05a839b0c62001c11f82950122083c1608057051e0d0c4f581ef1d061cb42b7821308f60ec493c88c1117e14d427784e5217e1afc32385e10c0606442348df7239a070a23dc41508324d2c15b82b100d24504939815b100a26e2109c9eb1d06213c0f78631000e0fb423d84b3082a106493987df2582286c80c86c503861484109870c8bbf0fb4681855383de460411b45218dae11ec1f69273082a4b0427bd0190e0d12ce23d83ed228111ee12188070f150f2e768835f0d9e1a8a1afced10e2e1c540f0847a868f13c40da914d09650af696084c8839723ac47680d1039509dea6388b1056e3372111c7891c0613ac03440b581220d1c04a8b61016a18aa0c4c65f1161054e35c8188816b0a3c1a182bb083602441a3809516c20ce40f58fc880af02441478057029a02d41a3809502073f245b040b582a60a3c02b814d0482024410782c1000e0d0c05a82bb0eca399c20d872f235e085c0c881030bc208c41118e2707a6149c1e186fb04df192c196422386860a3c05a876500ae024410782c102a60aec066814d1cce106c39782170322040c2fb8237235e090411f8007076e126400189d304461af44178f3d03dd088e33e846d03dd040e15d841b235e1cbc73380cd047e0534003879321c61aec360806902ee156441788db1a4a086c95081030d2207bc2b486c50e4e43f210bc603096a342c034817706bd054e1a1828f016a015c15d80cd087e04f420d86030e5e12d48d7924b00d10336024875b0eee09dc111405780ae1d4c05a826f085a054c048820f05821d943c9828f071a033439782bd19ba180c118813d21fa3cc4293405782a609bc11f8295016a1d941478631079608dc02b82410fa64ffc4f5872f042e07bc07a8190842f180c10b40578c62054c1e582370ade02d4137823f0122083c160829500ae369c1b58527112a24cc62b918103dd015e31880b504de10b40a9823f0122083c16087650f26064463d82a900ae069a1e5c631016a09bc2168153047e024410782c10eca1e4c27b819103de31ec1e582a889ef218c2bc85f109ee27ac3e944f7834e148466a426f816a0a3c1a184f70092183439783cd0f52143413783fe89ef0a3c0a980b50c1a0f34286838c879b0f343e940cd911e224c44882a90932307c02b866b01990f3639787d70a36087a066c133110e05742c480cd09e6011a15eccdd043e22b428d8068844f3b9c3ea415381220d1c04a862b16c102d604880b5068e02545b081530c5506262fd8049099a149408b802f0442055c55b4153812a2d843e28fc8816b1e4c048828f041e0b041138753057a1f143e487d50f66001c120833d29ce0e7c8d78153079a229405a867d116a342c35d81910462192c30a84d10bbe13da05ac2bd0f8a0904113875306860a3c0c4820f01221f1c3d98007057602d473383c30932000c52c801d11750f3615e87c50482083c0c4828f01221f541a182c1044e1d4c3e387b3000e0aec05a833d1cce0f0c24c800314b2539c8d7839f02861f241728a4f14922724656837507ca08a4116822b079a22ec3f88775126e15943598231015e1aec0c886910ace08da1e6c20f000629644e9828f29ce46bc9d7823f05ca19f445a8d0b0d7606442f085f70462026411b8a7f0c52227215ec227057a0e6a096c12d0c7d) (ReplayFast.packedGroup 6 0x1fe73f81951eaa234c07e8bc517d2138c50d8ba280a3369c73f819508c209e43378e8917ee2a745ec8beb17122efc5f184bb0ade17fc0dc805100fe434a25dcbf717d62efc5ce860517c511866d6866f08c215e42f585b1087e369c28a80570b2e065425d45978cde3a2490b80570af217ac2d8843f213a02fc5ec819517c621cc51c8d1712d64a9c461879320351456337931d08c112ee4698cbb06e511866d682791b4e19bc7448f55032a39fc2228057242e21cc51c899f0ade2f144698bbe888b19bc4a742798cde3a246d3857b115636b484882790a2a335425d90548143165c3bd40238ad2331c2d0859f201e267444a80a1088a008a050c8950ad2331c4ce900f0b421a8c230892f22d501ee66380a1201e01ea145c6e50515114e2298be28517249c34780ef05151d1e0f782990582172a39ec077213e2df21fdcbad16ce22541fd4611832a325416082c7233a205c5b7416d8c221bba076c16d01d902862b48cc7133a168405090da8d73379c35c46258c4a2a2238fc5690d9a1c9c12d844d1b7e1bb4168864d121e27c238ac5810def1a4461f46f5a47e0e2a2eec7430d9a15a423e83cb08da1abc34185dc8dbb25ac8df899e87bb06ac44a85690d8e21cc4848a39058a0b1c68b8cc713a21bc435a8026811b21cc8a28a390c8e25ac85c88b080a31c943f588910d022224240847f011a4e641a1805101c646a430489d5059e0b4452d8906811b224451c8a371416267c65f86cb11760f741ef808c85670acc39d46c98fd61c942b4889110e628e451f8d17198e282c4cf890d18ae274435a86c9058e27cc2308951221e31b2364c6b50c321ae64e885f48d6b15a432692028d43191c66e839d0b3e093c223887889bf1e4c68a86ef0dda050c26f467f80de2eb45d48bab174a2e4439286048cef1a4c408445b8bd2116a335c6c7255504e609c86970c7d0fe616e929f07f21cea324c5810d22175231dc6c910f118ce3638c26877f19643a3413f8cfa317a00bc3bf05ae337432f929d002e04fc067462f9a2e331c4cf94cf190918ae43c86591fe5188e34b802e8c3315a422790828c2b3c842a9c4d108eb1a4432f85810c750f2e22084d908ea246a03cc66500f2287c1e54409858a102229ad0490bad14b6161874b0eae255468886348a3711cc37b44fb971251145f544d788e62682250c80f1325125627580470123024409c87fe88f32d645a68b5116ae15bc3408f9888d72cdc99088f0871315e443185eb0d360e221bec8991df90236168837d18da136426b808c881740c45fb423988f219fc7604017847235e489d8016827f006c886813f010e3bcc89d43938e9619921c4d1f511ed0e0e39481ee86b7139c04041b7836e2c8a1a8c01d23ca07ba1a0c60309690cce1f38a330c06437c25a82b910164442158d3af070628ca14dd08517e101061728665008217744d490770e3e1cd4241428f912a1da414f82e50ef2242c3bd4277846a15a444a8769053e0b9449989372462283c4f083df0ef6180432685da84eb0a64432849884b71c9c63d424983de223c3f586cd04b63354a73833b049208fc9d7856119ba09d415c87cd0e4220fa124c6cd111e096c66a94e7067633fc11a87eb0e6a09d445882490f8a20cc2ac81c3251218bc464820e84eb33fc11a865f25d615a41ac8365053238b410742498d7a0924360425b99fe08d43e5855f0ce6438c4be8cab23a64b5c2f085f70cfa083c11f849927c608da124c67d0bee311411b421f9f523d841a88e3e83d719dc301821f0a3622a20ecc51309f5072e00d808b238609220c8c6d70dbe26120adc65d0afe4b8c923413ba6ea2164a5240f189d61e3a042c1c522c2021205ac40b1835024609983e91e5604ea02bc0f10c62072c05a823702b6024410782c100ae0a3c1a1829319c6399c11f839f03d6001c12081d90c8e15fc32d827504d606442f1856704b6382437d89c90d86293c452829f0f1e506c1a08e1d0385096e21f8e1d0279076605a815b06860a3c67180f10c62399c0f58241041e07649608499000627fc4e989af1e1a015c149823f0ea6072c11b8813012207d412d91c91dca07bc390876508fa34ac36291e5051a0c5c743801d07d211ac13b85e10bc61aec11a86970b72515c0684277852e1a2c2e7425b816a056c1a1828f19c603c43188e6703d6090410781d9258212640018a591e1a001c1ea805705261d4c3ef82a3117600bc33e816f0d764fe435e86150bc208c4414941b04b61b0c1a087070385096e3ef80b502b60d0c1478ce301e218c473381eb0482083c0ec92c10932000c4ff800700ae0a4c11f81cb046e024416081ef08fa490418b871e83b319749a5832d078503c6147815b057602d41a180f10482338c7338cd5072607aa078c0b504b6126407886c302b602d402b828f0686338c73381d907120f0c8fb852681e302d40f780b504b6126402b815b03b202d404881cb1116096c24c828f00ae056c250875306860a4c11b856f041e0b044cf89d30d0208fc078818d19c6178411a84b52581096e05a81cb046e0a3c02b8091041e056c44584a10ea61a042b7800313a627fc52c83db11761f7c68d91c91dca08fc0f787210eca11f4362871b062e17420e5c15b006a0ac4147815b0576024405a805706861d4c13b804f000e09040f78ce31cce17dc1cf81cb0eca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14340dc8bd916e62d045f58be30582077444a81eb177e183c2b7879312122a1c11d41eb9a063a341ea87df1d3906e6028850d1cfe067404a863111660abc0f581b91c1607fc1608491112a24d49c689f10bca1d72157c0510a1a340c1c4869b1d1a06e48fd85e10a761afa0cec051024e014404a863100ae0d745ec8b73058206545f186c50a1a2fac44a819d175e138c1e6419d80a218c41ae8057012a2dcc160819517b22f8c362850d17d62254543819d212219bc439839f19aa28e428f82ae879b15a4608435d80a207ac28681b90bc2102c6818e8d144e47ea0dcc0510a1a39fc0ca8057012a18c44598873147228fc51b8d17198e315c6b1835d1c1606e435a8611133e22545eb8b71177a2f8430c8c9b1cde1e9c3dd89008373345c0dc92170e790d7651c850d012a18c468188630d360f541f68da507f6485c7aa8ea083d742447e181eb19a90abe4b5899f05f61594835421f86ca036408b413188be04c20dac6d709de13c40da418987ce468207dc0fb03121494881848483130d742fd8585181902ae323863e80a336b40558bf700a22f7c10f8bb50bca17a45e28ba314262d840c48a81212e03f4024850d168e2fc47aa879522f9062628680ab00a2178410f8bb50bd22e8c0498b470bca2f145098b6116f20b045ef8bf717e21e548be889503123d52049c0930a1a0f3210fc0ab17be2fdc02885e10cde09e47b78e89112a087c5a3842d055e2d8407e8edf07dd10b6055821f168e19bc7448b8f1ede09e444a8bdf17ee01442f08b7905920d2412b8b6107df016c85d81ab0aca11bc4fd421f9b4e143a055cdad015505465d785e9173902ae28680ab043e05441f78359212e03ec025848718aa28cc866931687df10dc028415180a2102c1f7815083b30fbc433842d06ae202421a86b70ce63dc462a848b0a92175421d81d887df219c1ab803907de21a48818ae71ee2215c42c85d31eb910d61ab85550ab610d216cc86707920b54a86886919ba00e465591870d6d087e05580510bc219bc13c850f06b2087c9fc86c10a723154309808705b1143e0ce8050886b31547b8417d8cde05f2157c3c90aad02ae28684350a1e02ac4698bd916e62fac5f18b41175e0abc5ad40ab8a1e005c055450f80a210d446984e38bc22ebc2f483cd01262e7221ac0510bc210d41cec579073910d602884351b4e10da21ac051086a102c4698bbf0a0611162f38b9c837306e45d4425786ca095a21ac051086a10de469823a83130ee432f81891462474c3eb855507861a9221ac66f04f22244469858700a217845b98bbf0bce1b045ce855b006e4c343c9860e885b197c23a86910c921adc2878434881717842cb806e873b19bc76b419d8cde17840bec3cd115101466d68050815718e44698b7317d62f8c5878b4080a31434028407f96e62d6c5f182c11ead014603f8051015605f45da8bf717be2fc43638be909c606745b081b1273228e43558a0b108615a42a991c083630dcc76f419d8f2a1b1c5da8aa90792118400b81b1069e22542b48b8f033e18cc4f889f9126a33441688e630c9a243a0bec17d11a62f620bec8d3015601fc0288a9d175e2fac44786c7032a510c5f1819d16b60e749cc8445147228fc42585690ad6345c4b58a0b121a315c32f86911bce2744381840b10f21ae4826817c873b1a341b9d33b0e750676230935d03620d3c2b480bf033e10dc499893918963344377839d0f2632aa055c07f00a2226c0ce8aa9176a2fdc5ef8bf116f21cdc3ca8be909c610b402b8b6127320b0451c8d1712d6282c1b98de70c66274405582fb0a2a210c2b486148a2b331c2e385a1029e1962216cbb51552118400b8895171e1c7c5098ba2833b234ca218e7f032a01fc0288a9d175e2f645b98be317d6223c216805716b64e641608a39147e3efc0ce8d1712d6282c8b6890d18ae06b42b4856b1bce1a5420588790bea197c348817d0746230a216cbeb16e601445d783c908c2005c2b48b89112e2d041b18b1f006e2e720dccbad169e127c9b5419d97b21b1c447819d0859005e00b8e8880ff14340ca8051113639fc03f8bb517ee2f147058bdf17d2138c5f8879524422e8c28a8b6103721aac9cc866b1dbd1aae5fb8a39146e345c7eb90bb171e2d1c1ab8c0a83732d845ef8bf717e21e545548b7900ae0b049748a391a2e331c4b585c7133e0dcc6f386330f4e06e228ac051176a2fdc3ca922117460f242308895006e4d740d8834f017e067c6058dd519062e3c4f889f90d9631c449a8cd118e6398c16882290f4901fe028807f0a2a234ca218e7f032a2f649cf8bbf16b62f8c5f5888f088a0d0c3468437026e2e74335c60d0b2f0f34049451580fe12ee52281b080ff065402884bb00ae21cc51c88d300fe2d6a25dc19508c2234c01b84ba88c3197c4a74445975e2d6c5f586c7085a06741ac8436885b10b45ce8873089a18bc51c43bf8f261bac70788b0862b15a477d41b9862a0efa0cec88f12121b1c5a08d9b017e335a03fcbf717b22fac5b9939f111e19aa00bc6750a1a005c67240519b5a118433780510bd6219c03f81b90d56315481e407f8bd615e42d88ab30d81014623082791b4e19bc7448f55088a065473f805100fe17fc0dc88d31ede03f45e28bdf17d2138c2b78795126643f40508c4b18ae10fc1128633187216c40cf81d30339) (ReplayFast.packedGroup 6 0x42140f18298811b0764007808d036e1a340d48129168e2cfc59a8035234622542b48b37264209220d4c00f011a06dc3468bd717522f7c44a8569006a468c8428bb9242e0922094c00f011a06dc34681a9058204a45d68bf10ad200d48d1849106fa05f2094c2c10e7e003c34688950d8e04a45da8a85006a468c7058ba509822eac39e884d03ba2234676897713fe2bec38d87ef01d106a600781b70d1a06a414d8b70835322548d181a8836f02545b0408d801e22cc448808d036e2cec59f8b2d166a1b1c2198b330ac24ebc30693690cea33742588d150572289c408904b082d06de04681b717ae08ac8d18b82849317940be41b7a346023418880571122485c0db8bad16b22e1c2b483db049217843a29325127e19f43ef8e7f246109260d585690e7e22441388a39198e25ac4868ed30c323f0431d82fc836f0c4490b80571122003c1248311036d09260948b7d161e2eaa046c891001e023459d8b3f165e18b45968b350d8e0d6497593af009610bc599909708b646342358a39058e4b5c68b84de811b003c0468b5516da2ea4346835925d64ebc0258b97212e17a470a8bb9146e1a046b19408811b468c39f8891001e09245d68b5916e22e1c34681ab06b20b0c97593af00962e6c3a29097089a116c8c68fe1011a28e43c98d171f8d0926448800f03520d0c02b868d25d64ebc025909708f106a60d485e10492096c5b38359256e4bac9d786bb007201ba12dc1290bd2179490b82c316f6535412bc35900d909265a48b4f06b217a497593af169906a6363873f04e228e468b896b035206ac1ee86f10dde2d9c5be835905864bac1df41a984e228e46638d1714821b1c39f800f16922d3c5a583590ad2379c9758909275e0b440258b4d212e11347db8b510b3e0f2c32681a884572c3c5ea41e387063fc20dbcb5916922cb45a58b0f16ad05f67d78e7f182104a62b481ab0e7e1b1c71983dc81271cd4302404f855207bc00e86cd04ed004e2b491f8801f36b4049817d0026003c027928900ae04a411b8bc516d22d448d1805f19fe0b047aa8e0b045504a60278093001e05f402b81290ade06dc8d18cff1eaa485c0f1822b80de05320f1c1c300660aa411f823504b607ba0dbc05f036d04a602780570126003c009817d0c6226f428691a3007e2e8c5b08cff0bce382c094404f8126003c00990850a1a2fa473f803f17be2e8c39281d91aba05f45e2856f01262fa423e803f0bce2fc41158f55062207d407e85c71436013c06a89ff0fda1a0c002414d9cfe512c608412997e21b1c01f8b8f1fae28dc9cc8be8809f024c1158f550ade2fa415d80fd0c12384c071847d22062e8c3ad814d186d004e0098093116606da009c04f012605f41ab81e3045614347aa8e7f001e512c03781d9062a19fc1248bd517762e145cc868104da004c09442498a1a004c0f1804f0a1a024c0be800f03b219fc18a806f289639fc1158f5506ae095c5448bb9177a2dfc5c9871f0f2609245a8826d87922c7a124cfd70492334c4f88fec84af078c027850d012605f400781d90cfe512c73f822b1eaa1a044ef8b7b1aba04a618a8e7f08f20b0c094923084570d5c1dc83e71a91078e67f8092836f1484a73404f8126013c0ff40939b5a014404981b7024e00fa0dbc05104da095c04983570622070c0f786c5032a05f411b81f504f215bc3408c0b0932078c0db820e83c70aa4447829f052a07bc3f282c31da64814050923113fe1204116822b07be078a136cda704af01440be8237046a070c14a81ef0fca143414f9221047e0aa404983570d8a10d4605849904ae197c8e941e383c6103212bc17d046e1a0413b82c303ca083a049c051038607bc362819502fa08dc17282950532143414f82a90fc2024c01f86310ade225412b820f00ae0b040d39205026e267c49990fd0b1609b4240847f12ee283c24c887f23821d644d19100834f014414c8257041e0b0402b8631112a15bc14a81ef0fc21b1411a8747240a24cc42690fd13fe11fc6258973089e3b444e8887905f60e7c0d3425780a20f240d3409380a207bc28682a9038605f411b8093111e014414a87e10d8a09e4337856f0d023a2413a409380a205f411b850d053e070c14a81ef05521f8411a9221047e1834049417d82fa05341b785f725d6438c98641b9837200fa124c8731472331c30c8a370ad222444868fd70d421b2496b8b8483ff092415441e987e210620ecc8ab0f9a34543348d9482fb07646d6817c83b317ac1ce417d82fa065402883cf0a4e070c0f783c9034e00fc230889101060aa414f82950b7608d400b85690932076424b85f305b20b7c13a90fd0142481c3428687096e08ac2f741d9846a08fc12d81e905bd05f66d6850d00a206e401f82a9111e0a7c0e1820f052a07bc0be823504ae0d5c6058499058607fc11f85f303b1095e028817d046a07bc0dc803f0552223c14f81c3041e0a5414c82c103fe08fc2f9809283ff375c12d89f108ea31c4a80417d8bd605f20dcc20f0c6236b42868a9b1a060e240f781c3053e0aa402b829907aa0ec411a87470582096c4bb823f0642038c2434051833a095c0ce870119220144397806880a301440ce894f19220d8c42083f507ee00bc1f683c91b920f440ac8857216e53c47568f2f271e23120cecdad00a206748ec8051012a067434685870c62)) (q (ReplayFast.packedGroup 6 0x1c17286c510960bb41778ccf088e10244dd844f0586126415f803f048219542d089c5139632244c68c4b23d20f9c463823729724c949d78a3309ba19f415c861f0afd014e02281ef038608d402980cd8e52023619d807785260aec1b780cc80a7003c0f7820f03860904029808d03fe01dc3d683ab035a0be46628c8283ff003c2f98561048204a42b486910d7d01de007824100ee15a40ecc691264905f62b68703004e17d42d38ccb25e102360e1820f00a60b0412b829880a7003c00381ef0d8a090411b856700a624d44f889c512d2023409488170f5a01da094c3ad0caa031c6644077800e1b1449a89c512d202344f8881700ee2284435408d818a403c45182fa80ef001c362893513e2205c013889f0df5014e00780070d8a090417282c305820b14163849905320f9c03b84470812023402987ad075606b440b910913f6293c4b9904711490236003844f088e18d443c808d075a19544e789c912e6293c18086eb1149023631a88791d3101de2b393af1cce191c8a5833a808b003c0228b4f17522ecc03b8bab0e4a04a40a68bb500be041c0be808d00de2a6c34d899116ce1d7c8ee8b351c32399c0d8c559002102360078bb3020e2ea443986e114722cd4001808c82fb06c45a7405580aa17d44e186950a9e110c23b84a4825301145a78077025205345da81d9001e2ecc02f810717521b8428b8b34829b003c4678bb2825307fc5a74045801e001c0228631012a017c2b48e7f02522f743258107027624dc52788a5074a2e0c01a83ed002a05f40378339029905f60038129008a18c402f813b012a15a428b868d03b205f209dc095192a0b0c00a8b828253001c022805f1cfe18c42b480950252512c0028107027601bc3a28a9b1322015c90b875f21fa0e942cd88cc8277001c318856900be04ec4c88a9b00ae485c0a6413b812a04ec0d8c34300ae1a3415d8dc68277001c318805f012a00142b4944b0c96041c73f81b11b7e053409d82c105760dbc6e38b648363001c2b48b991776113482f90ff05de4512002c007001e512c73f86310ad22e847108be717de17a421981e316ee274c4ff8a391536513c3a1939917865164341834b000a23ca094c0450252145c7d74129808a017c09481070362076600785e100be158431891d3208a025c6d141b1812a18c432581b103fe21cc51c8cc70d6a20520d8c05f012a18c45f081ff0a2e0f7459e4129801e15840228be70e4a3264003800f008a06c402f8bef0ac239fc3188569012a1e0c5e18873025228e451b9015133e3f5c93982c1171a41cc5bb41b1812a145c3464045801e0114099cbdd119e2f7a048c1331c4e0242022c10303b2512c115804503721b144678ba305ce17a41248a39273206c402b42498bd2345c66381e325e23764642856b0f5a227c0d288790b4d0116007944b174238842f4804510e60d0c02b868d256e1cea022c00f17ce1b142f48aa5147228fc68b81e313624b342b4856d0ad606ac0d286910d2a23e40228e190a9612b2115d44b00de08ac0dc86c5119e2f147058ba305ce11f491381e3135e274c4ff8a3909524f9c6508d2b10e64ba40b381fb000908ae0078bfd27fa2e847108be717861b140f189d313fe374445a91e483c7001c31741d983b2078c392873f0491078e003810303b208ac2b088cf17d21b14992806d04ae1a4401c836f16f215a415a81e3168d09263068561167a1d6c0248109099e12242b193ae8457003c003856117ce1c94362932500da095c348803906de2ddc2b482b5168a078e1608ff11cb233b20ecc10303fe078c0ec8007119e2aa45f48bc51c161b142f293991472345c6638003121a267c5c782c116f24ebc1f386471cce238c8208b4683c7040c0f181ff86861a3467193af235e0a4a0f1c007001e2f9c362872517864ff43c18bfd02064e6451c8a3f146e345c486899f18ae358c16094b916ee078c0ff815f0d161ffc86b93af06b2346c0718d970c8e02fc10e41ff858207fc0fa84d7021107fe00786c5154a2d1495f86f483c7003c0a38bef08e6042409441d98e4a06e64678be8836f17cc88c4103801e040a0d4c8cf16c1069e0f487fe833b191c1374189800e159c9738f5f0df5053e7eb8969158504ee083842f10e628e468b8c9d1cd63f1a094c00f000e2f745528739168a4afc43983dd0dc2242451c879b0f3a0b1468b8cc712d6238c37886590b3a053c62340b9800e4312046c49f16f9020e1db818280a319540134017801e2ff45ef8b4717e206ac78b4007800e003e6d680830792003c337813a801f01440468083079e003c14a846105520cec00b8235093215a405c8299260e07ba05cc4bb01050236944808280a3020c94480508107003c046866f1b4e3a247aa80b90676083c0e1836b093206ac1618cff052a09e485d805b13e227ec2b78cbf18e225cc11b81b92136020c3f180bf18e6186c17f8379117502e60468cff03390236286808d00a2070c11a820f001e0cec2c38295053e0aa429390bb13e204a401f81b9046e382c0d38fd701721262094c051052a003c19d82a9217627c4638829f111e020c3f18c7309a2089409485670ad211d411b4129801e0cec85d89f100b63fc47eb82bf0532062424c408d8a1a02340e18527025218c40d4412985520a7c11a820f0ad2225409481a983fe00fa094c00f0676) (ReplayFast.packedGroup 6 0x16fc45d83d5056104b600382c30d8a345c4b58c5d1da615345368e6d0ae61e6c1d181138c6a062c35140fb801e0b041588b7681df2cdc5bf8bbd158633140a040e58ade179c5998b9b16f61b1c0a740d7800e003c5f78a39146e267c7eb82c10d11031e264802e81734f0c01c40b78d2e04b2029c3590c064adc196891d005d006615a802e800b003c0038019000a09040e1820f046a0a543d1838d032a07bc31886c50ad2192c029805708aa014400a8e5b0931014e003800f048208d4318856903de1b1414a87a3041e014c14c82c11fe243fc19d823f06de0ffa029c00f048218c432582950f461154028801509320e9406280c700a500160078019000a33045d94005801e00640028bdd009323545ec4005801e012404a8019000a0d0c02b868d1dc200541f98a332676105415b927322820f4c026cc6b101900160078007003201243188569012a001432588d517c61b14026807f16e628e41609399126a08ec524869b10c61ea48a393b91a3d01360078007012a115400a93b909f626946154005800e003c3188569154a2f9c362800516ee0b042198939109a24cc49a8ba112e6312c5078a370c1a4aa49cc87830d362574431838f0f5232648a385190c8605ec9dc924d17de19ec5c68143004e18040729092800b001c0078be70d8a2fd455286310ad2115400a800517de2e3424b82c31fae108451b8b45273203ec3c14049801e00641cd404585420b4a00cc045046a013400c834300ae012411f85e3046e015684b92b70e76012a024c049003201340228235041e070c03b833b001e001c1a181ef0d8a09040d5872900da08dc2b3893513e225a437886ef0b36228417f4049808a083c00c8057046a01dc0078007058612641f382eb05de0bb442585610686070c0f786c504820cec39491d3264a191c7bd8841082a02e4960843f0a2601248a6829f1b861012024c1ed066a4c54427885124c610f44f64019809a01140e18049027a001c11a823f0bc608dc0f785e10d8a083c06680550676399ca7383d5073e1b744bb80d7017e3b740ab82fb044200645858969016e24d42b486910a6a17f206bd2ed272a038c1908298819b0b0c160849915020a62024c049008a07bc06681c2818b001c17d8d351149012600380490ac2011402685e1038607bc3628235041e031421f858d0b36267c49a89ff12d20bf40d5833b1a36146c12540c58092013402281c303de08d4107808d00ab001c36281ab206e43944f8858f1269012602281ef0386013402a872906761c8410782c105320b0c24c85610bc20fe402480d71a35015610782c7058a125c0f786c5046a0b9402a84470d2a23e4062802105820a64161849907ce399c519833b054e06ac0b640c5801e0b1416382e5046a111c34a88f9081225842cd84970482204c3c987ad0dd6009c1d6830112de2534149833b0042082202ac20f109607bc362823500aa031437689f919a208ac2d240c5841e08d40f786c500aa212c3c980b9a75e0a4c323833b0b4a06ac7344055800e003c16082990bc209041728813017e031c2cc82f505e61bc48b889fb149e23d445287930f5a1eac314829321be257c19d80430411013602281c303de1b1411a820f009a08fc09e8727022602e402a8057018a15942b385690dee08da062c007252902e600782410c62017c2b4864b053e36fa02ac00f03de1c9c362824105ca204c01f80550ada15ac05c80c5034a1a8c07781ad02fa194c31a40ef875a19544b840c59f76321205cc00f000e204c1728241007e01542b48567046e1a442b5856d0aca1c9c362859304623e9c14c80b90dda312c70c8a510ab21aec452857f073e0e9415c8183093102e600380c70f5a1eac3148879124e24340ef897715f60c7c0b280ee80ab001c39386c503c637dc094893521fa02e44d789ff0ca627c43d680c51d0e32140d2805482271c9c362823503aa044c01f805f00a1075642582ed05de333a089c23510960b0414c82c30932044c0ea833b07ce399a089c00f05820a6411a8241017e48949ca8236809b003c0038045038607bc3628235041e0904026863100be192c14f80510226015c00a8499074a22945278a9b07c5044e007800700be014414f82410c62192c2b4856103de1b14094811300a61c84394860d067601241ca84ce8227003c003805f00a218c42b48241218642ca029c0070c6215a40f786c5018a42b440b405185862382026c04503de08d410781c3007e014c02b8051009a15942b38569046e17cc3488fa6809b003c003805706861b1411a820f048224d44f88113067a0132089c00f000e1b1449a896904821ca419d811301721ba417f839f074a0aec20983e70931044e00380bf0c1a012408482b3022611cc11b80e3248101360078007048208d43628935138a01344f8899f13fe252402b8311092e083c40982490d8a0b9406380c505ee18a437888fb12be260c0138021069a4fb40eb82ab04050146007856103de1b1411a824110960b1416382ed05de0bac0ff87210e520cec02887ad1bca10fc30682b3067e04d212dc0071a65014600781ef0e520cec362824100a21e4c1494051800e014452788a50caa009c6f2405193ea272437980510b4107fe00782ef05da0b1c162884b0d8a08d41208ccf03fe009c3d6881713f23344124c5a10457191c9d741ff801e))) (q (q (ReplayFast.packedGroup 6 0x399c007800700be2f845f381071cfe18c47d78b3d028227ec4b994ad170a00d404e8bbb16de15bc7f8400d801e0e6c0068017000a0aec0a1817d031e2d8403b857b0cb6372c5d1814f178a179c9cc8a3900062e3c09c809102d901de003818f16c22aa40be86c50e4a050c3b480170576003400280fb12ee28e49cc85e100ee2f140528ba31432539c1a08e67003e2de490b839f07aa2e3c6f4831f01c6077c97688db017e01a417d824f12de25a46258cad126a112c2ba852c831f233c006418b90761d8c2af82432582350a0c1c5e7013505f60dc800c82db18fc023869309d63c020a5c5eb1c4e19c41db80b90d75050e0028143029e00140a185eb001a233c5f48bf116c22aa40838e7f002e0aec07d89771432539c1a08e67003e2de41cf83d5171e03f46f4831f01c6077c97688db017e01a446680c5049e1d2c32786510c69051e2b08d1b1c0e092a0a1c00d119e2fa400b8bc5028628e49cc80778bce01dc5d14143800a2d8407dc003171e007ea738341258100360078017000a2d7c5fe839b003e00342f580fb13fe281c4b5897f1432539c7338b77073e0f541608de905f6038c05f92ec81f7003c002800d029e2f9c362872502861fdc146897508e6078407d8b768287003c002800d014a2e845f387250d8a3a1c5af8147001e001c2f586c5154a25dc50c94e70682399c5bb839f25820f541608de9171a0c7c07181df25da02fc17d8969195a050c49a4147801e001c002800d014a2e845f387250d8a3a1c5af8aa512d6261c50c94e706822ddc1cf92c105820be45c6899f034a050e3598eae81ff286400240fb8bd6219c4e6933b007100360078be70d8a1c945528005178603ec0519399147e28dc62b8c291ac650a4a5c8d2b1dda22d445b81d30af6196c2e785c901c6212c2b8887f16ee00341958c54803f003c1cd8be716be005c002801f13fe315c51f8a5d2732028c5e1814f001e001c4c38bfd1f962f9c3628a1929ce0d047338b77073e4b041ea82c1171a22ec1c0861d133d028e00785e700ee2e8200fc00f17de2ff47e5839b17ce1b143928b5f154a005c002814712ea11cc07d85bb0bd6053c07f81430146296c52c89f511de007c4e893990d0e052c5d0849b0dda2864a7383411cce1e6c5bb839f25820f5416084f91719052e2b0829304961e4c0c74143801e17ac13e935700723e945bb40a38e4a25d40e9814308e617ac07f814b12ee028a07fc00f0e4a1d0c5d085610526092c3c9843f254e3db441240a3801e16ec39289750d8a2a9431b8665135603fc5d084771432539c1a08e6716ee0e7c96083d51da216545c6874b0146233207fc007092e0a4c07f84830f2627c426c8daa829f196c34893f88297003c50585bb12ea074c0a1801f104a1d0c3c982931741050e003800f0d0e22ec1ea83df07c22e345bb82dd10ce36ba00fc00f000e345c4e8896b0d8a2a9431b86650d1e26ac07f8ba108ee10244cf874b003e2bcc8bd879b029618a207fc497052612dc71b40fb801e2f9c03b9458814b06dc9678292802f003c0028faf014a005c07f839b119e2fa45a386c501f625244ff8a39273217840a18bc52562053c0ab804b1746425c5bc8713093a393a0a7c7df0ffe38d40808b788287179c5d18561264a4ebc94187b921b21f7c3ff8e3502ee0ac45bc40fb801e001c4678b4703562fa41cd8d1712d62674001854d208240dc5c78793113e22843d580fb05f2311c42582c1058a0b1c5bc87e90cfa4c94096c04b066503ee2bd865b01f604e40cb80198ffe20dc41c8559003103fe0d480a481f7196c6e54017801e02947d780051cfe041c0d4839b119e23545f88b47002e05040d589f113f6322461488f512e652b45c780fb178a2a045f4828516f2154416081dd189238d40b282f90402097c3f687d081f7001c2f38ba3275e0d0432d9283258215bc15c841b1fe20d645bc40a5801e3ebc0028b5f17ce2d1495f8bfd0d8a0e6c46980a5025a2e3407d80ff13fe28e49cc811317420dec5bb938309364992089c1b7250619b43dc82b9029e40cc3ff40ff801e17ac2bc8b8d168a2f9c5528d1712d6153481b87930a1600ac1608b7702021ffc238814f01fe065c0dd40fb801e2f9c3628b45178603ec4bb89ff14724e640a18b770582456a07dc00f17862f9c469812d171a2d14552858b1a2e25ac2a690370a1600ac42582c116ee0f9c0a19399147e28dc62b8d63022603ec45a944e825b003c3b48b45025a25dc51c841f27322ddc2f0814317864ac408087ff06f6055e0db92cf029f15840fe81b68287003c2f38ba1027b4c949d782b1250631543dc82b9274504b60078aa51a2e25ac2a690371f8239b428583a30f6102960078bfd07364afc5af8faf000a02945c6812d027a27fc5409426827b003c052812d171a2fbc5a28be7154a345c4b5854d0f3600ac1608a8116ed04b60078b8d17de2ff47e58b4517ce3ebc5e1812d13fe051ca13945907ce0ac2096c00f171a2a942c58d1712d615343cd802b05822ddc1f3811318ae28fc9cc85e705622e82089c6c50a7a27a443040a5801e2fbc5fe8be7168a2a947d78b0f16ee04b405289ff028e11cc71f40a585861b1468b896b1da6153481b8a6d1cda0bf4211879b07460294089412d801e001c5f78bfd17ce2c3c5bb8fcb154a2f0c09689ff147229640a3939928b2) (ReplayFast.packedGroup 6 0x162c3c987ab00860cec0d58ac3050a25bc4b48c4b195a075481b85710ae60aac08d89a30dca11440eb8718823705041078499074a1bf4347811b04950aae5618969195a06ac3d587ad0006252401586f90bea257c1f285ab0556433a021c00103861b140a0820f000627fc11b94b9135e25dc16182e5000a0aec6e5823f08fa47943ef88b71076152c1cd82991f1621fc07184430c06362402184a687370aec62a8a32872f0f9c72443959fde07b21c7c65b00190e3694182b9076a105a050cb130531001e00380a080f7001c03d4385800e12f2069c00701a509d6003827481ab001c06a4383800e0e1210dc0070805025e003821a801f003c04b4381800e200203ac00700e90dfe007847a8427003c10941f3801e07ca1bec00f07fd0de6007864286eb001ca3d40a9800e02a2035c00700d5029e00380a686d7001c2804181800e0602090c00702410d9e0038cec86c3001c43d435d800e0d821a6c00f09190d2e00386ca867f003ca2c433d800e404a10ec00f043900c600780308673001c4784335800e1fa2199c0071fe10cc6003937a864f003c22a4321800e3e82180c00722490bfe0039240830b001c0c242fd801e447217bc00f0f5d0bd600786ac85e3001c50d42ef800e37da176c00f1c410bae00793fc85c7003c9f942dd800e1c4216cc00f1a590b4e0038d92858b003c96642bf801e1002159c0070df50abe0038f3c826f001c09b429b801e1e0a13cc00f0f0109de007877e84e3001c1f1426f800e3c82136c00f0ecd09a6007882084bf003c7e5425d801e0e6a127c00f0719092e00383748493003ca274241801e509a11ec007240908c6003918c8443001c8b64209800e45a2100c00721fd07fe00390da83fb001c87e41ed800e24ca0f1c007126d0786003884c83ab001c49a41bb800e267a0dcc0071c2506c60078aa4831f001c310417d800e187a0b6c00f17dd059600388ba8287003c5bb4141801e090209dc00f16bd04ce0078bb2820b003c5fa40fb801e2f9a077c00f17f903960078ba08197003c5e140c5801e0f4a060c00706fd02c60078bdc815b001c3bd40a3800e1de204ec007114901fe0078b448093003c5c6402b8f5a27f2000c00f00022f7402480010056017c73f813b17aa001403f809d1f5e145c96f409d800e003c318805f177223c45cb892106824c9419887da80ff00d4015c00f000204ca006c57b012200342598046801b003404892c116560e5c11e82e300d213cc3338046802f16c42da8647017e0312006c6630f6e1252000c001000a003404a80170e4a00ac051807f10c61a6c2bc85eb19d2455c557914701c611cc04e897713fe34ac69781d30fbe235456b88cb16e60f546f4409d800623545c4407f814600ac0068001000a025400b807f14724e6446a8bbf0bce02745ce407f80560034000863111aa2efc2b7807f1dc2003c04a800300fe00543c040a3801e00ac0068001012a005c39280a310c61a6c3d491470f0223543858b408147001c0158001001a025400b86c50e4a18c446a8b41177e06ac2b791d916e60b046a6407f800e235403f402b801e00340008005012a005c39280770056028c431869b0af21ea42f58ce9139a4ee492684731cea4fcc21f89ff0b6216d44b59283017e041415b8ce105f5028e003800f0d8a1c943188bc311e22e8404ec0ad0a0500ae007809500ee2fd436287250c622d1495f802b0aca15bc5e1848d10c61a6c3d489cd08e638f44ff93f280ef003c16182c1171a2ddc02dcee1002900ae003800f0d8a016c4cf8bef1dc22ddc0ee8e46800300340028095000200d4015801700ee28e49cc85e106de399c883801124e63bfa03bc0070056145c02f8107002e1b1439286311a2e33f40018cb519064a9c03b899f0ade007c5bf4077800e06940d6805f020e18c416082c705e2229428486510bea1a542508b7b013a2d92015c05f020e005c392802b13fe28e49cc85e100ee218c34d89cd08e634bc3ef88cb0022156492e8325032e20f203bc02b14724e642f089ff12ee2524868805f10261c9403b8b37177a03bc0d5854d268602744fd8b69272225cc16080cb03ba1fb417c825f064608040b287d080ef001c0158a3927321b1439286310ade179c03b83c107da214c0588ff101462cca058c3c110a60fb404e86e7014715044904077800e00ac51c93990c6215bc02f86c50e4a039403b8b311fe209741ac8b6280ef001c36282c3074a24dc527822b114900ae00386c50c62345c001854d166200d404e8b37165e15bc9554001801e00340028095002e1b14392800100564e642f080a31786399c34d81b10d7d00ae00785171742017c5f78aa50c6228fc51b80d718ae30a4425856f0aee15d43a18bc319d2264419380e3171a2ddc6f4867906450006007800d00be2fbc4098005012a005c39288b3168a4afc000894913fe28e49cc85e111ae299453388fd12c600ac5e188630d3633a44c889cd01c62e34239826928522ddc3ef83668057003c40985e71742008410493af049e4a0a000c00f168a017c5f78aa51026005c36287250c6222cc2c58d1712d615344e887930f3624845d091ab00564e642f388d700022f0c52f8a6114c633a44c886950c5210243a580e3171a049406080b08057003c5f78aa50c6228dc06b884b05f200ac1d1891310bd005e007877f1262)) (q (ReplayFast.packedGroup 6 0x2ac5d1874d029e088c5e28e0b17e21794366887303aa1ccc4b48b47191e0aec0cf91f081571cc42f488728067003402180c102820b9410781ef046a1264161800313a627fc52c81a5047e073411b85670bc611f453f812901560aa4019801d0d9a344c00381d5050e08a44e2889d013218a2055c235046e159c0a0820f0006274c02181a5047e178c0f7847d0b9a038c236867d14fe27fc4bb83a5058622e445a8235047e178c2b382e503e60a64624887f06761b3c220874f1cce14dc15980ff02de02aa0f9c47d0bc605041ac81f30676365c39a80bf0e3a3fcc0e9819d18aa0cda0f9c74f057607a407f41cd8282083c24c800313fe25dc16181ef008607cc154821d0b021a442fb8fa70d760a642bf8c491be2073415c833b03a60dbca0a41f3846a16043488043041e12640d28141000625dc161821d00861ecc0f785f71f4e07cc14c421d8b021a441ed8c3f053107ce624833b0e9e47241b781f2834b05041d282c303de053c11182a900661b341388a4f04560272060c00d034a090c03788cf036204ec07d813301ca032c1758049067e1cc44398a39147e28dc663896b130e3b4c4d88d630a0e3f4436786d108da22e406083a10cb221e410e40c19fa20b0c0d88e6d0c56094c0604243834a003402188cf027603ec17580490536088c0b686cd1fae28dc439873300fe0a4c3ea8661275d088e3a685610f6603fc2158697057215fc35e41a58086053c0d2800d119e03ec09980e504be05b436687310bd221cc51f8c570e2e074c111804b212e0902111c6910e9e0aec2fb836f0d7650542bf414f8d224b540a786610fa9085e467813a834b010c3d9814f001a233c07d813301ca012439885e910e628dc61481a50357012c03f841f212e050a0d2c74f02af1ecc36b908b0bf1053e34892d508560ae42bf414b81f60394065825f136605b208dc7330e622cca05bc0af1d26014e3a788ec801b196c02186450af6053c006805309320504107803f03de08fc11b800308fa27fc52c80b706761cd46f782a90f660cac9fc8e930d2e4a1205bc65b023602dc14c87f30551014e021800d029e196c322814b01de03ec07280cb00920cfc39885e710e628fc51b8c57185237bc0b680b700fe012c20f80530285052e021800d029e19144678be916c2051e5d18bc5171e1cc42f380031c01003632d800d025a1914025814f0cb615ec0a3820d1bda3a4a0a3c65b00a504b615d835525820a743ea832d010502de3a783550cb615ec36b80ff016e220208dc2bb0cb60d5c089c32d18aa106207fc7b30031031e0488a1d0f161e2411183e9048613c41db80c6817b15e42f8828315de4ab2046ca490139010e00081ef0002010c02f82bf0a4e0aa410780510c6222cc0e182e502820014409808d0676145c40e823f053223643938a5f14c60aac1d2800312ee27fc3a193570cae0f641b5831f03be1d2a046c05f00a218c40a081ab14d21ca41ca83a50ade12644c882368087010c00081c303de1c9c394808d047d02867018582812f4a0c1a092c100d2208c9a984aa80eb0f9c1a083590721010e000803f04ba083c0e18141000a07bc02182a900ea0cec0d5913513e227ec64489731bde38c46478473053212641f38e3f046e0d44158823e80eb000401f804304ba046c00280750556000411b856f0d020074154829f038607bc362820f05ca0b0c1428331000e191c4b285da80eb000401f8043003a0aa414f81ef04ba046c00282ab000a17ac00081c30d8a083c0a08003074a27fc52c8097028e01d421f86471e32304c04e409780020504107800313fe37bc52c8977058616ec0e186c505ca08fc3a1847701fe0a641ed8ed110fa025c343828a80eb4b542b08d1b0eb619f401c85ed10fa0a8c05040438002070c0f786c5007e097408d8141041e0014021833b00ea08dc2b780bd0932044c14c83e7025a0e349d7412d82821b1419d82370ade02f4096849882271b143ee88a1066502f61618ac312e6078203ac5eb00ea12640a58113032e006434e80a587d60e3435d40758bd615e419d81c303de1b140a082c3074a0d1453482990f2604043ff801902ae065a021c00103de00fc12e800500ea007c08d8001046e15bc340876903861b14107814105ca001424c82c300060e9419881d503c627fc4b289f1149225a44c494b9191e06b40d280430c8e4a0c04e818f02fa1ee43d5811f024a1d5c2138293070617d414680bd047d010e0008141041e126400189d3046e046c0028dcb008608fc2ac87b5013501d612e82bb000a17ac03a814b014a0f0c0c587ff1cba0e348d340a581161ff43b140758002001412e80a5057607bc01f811b041e070c0a08499074a03fc14c834106de531c733821703e63c348d78074842f000424c8141041e000c4bb82991f16038c1d28005014a17ac15d81ef03860d041b793f91cce236c0f986991c4e01d208dc001042e08dc08d829f000a196c10781c303de0e3c19d854d13e232241a88dcb047d0e3e08d8001042e001432d82850557007c24c4285800208dc10781c30282000c4ff835104974ebc11f4217829e001208dc0050cb615ec000814f071e0cac0f78043800205041078499074a0b0c0e18005023629a419d80430f720e6c1b782171ccd046e00081c30d8a05041078499000627fc11b94b912920b0c46882e5000a) (ReplayFast.packedGroup 6 0x1f540c5409ba78600bc01c8efe811301041bb800d00861d3432288cf036203ec099805301960a6c34080890f6603fc149812f02be01fc3ef873310e628e451f8c5720ee27a4115807a8113010c02980cb0d02191414d81330ad203ec0d8825f02da00cc03f873323f221cc4448a3f146e120423f8c57197e358c1c5816902c9014e3a681b700da014c960840f1b99014e05c93248083031c24c8141041e000c4e98977058607bc01f8041010e00340218089047e014c11b86810ade11f40c6809b0ba208d42f080e3096a02f415d88db01a1014e0a0800312ee0b0c0f7803f0d3a03f42fb8e1901f2014c35d855f0576236c1bc40fd8d3a07bc01f80870af217ac08084b50d760a6433892831f1e0ae4068833a811312640a0820f000625dc16181ef0112010c32280b7275e4c94095800f02ea05dc19d8f8f05320d646cb841502b20312063c0410112010c0638be901de2d845c78003147203f45d18731015621cc5da85e10bce0d045e292b10d3a03e40808219015e10e42eb8b7900c6123c6a0888108ae0db45a340fd97d202242b08645016e2ed45e285e510e61ccc3068135168d031e0638216816f158405b40c7808202240068043025a0b0c06388cf01f604cc07e80e50e62059c11880cb0d861b3434e816d0f6617dc07c86bb0bae003c8248303091d03f606388cf026603ec0d885610e9a02dc065829b275e191c0a387b3052604bc03f87df0e6621dc0478143017e03dc1ac8d96818f021c044858b0c8a233c07d80e502ce032c1a692b10d3a12d408086bb028619c494187d50572034403f80c7161e0e7c0b68d8f0dae175c824848f2102115a068c7d50e9e220436b8c36818f03940b380cb0096043c03f40b78d3a0512020c0b70932010c006820f01fa08fc0a0800313a625dc1d282c303de00fc02082350c96063411b80530e9e031a029c33b00963e3c84b82988083010c006820f01fa08fc0a0800313a625dc16181ef007e010411b86810ade11f404d85d10bc2053407186710faa02f43a7805325da23ac06840bd8676012c08a83591f1e0a62020c043001a083c07e823f0282000c52c89ff074a0b0c0f7803f0b76049432380bd0e421d3c19d814b05520a7c00e86cd26861d0c6f78a09013a11dc0b28a4f07be078c2bb8040829719c43ea92830dae1ffc86c855928ca00ba092c5eb0af205041d282c303de426c2d8857d1b0202fc23384f505f6052c4b7896912da0aa414f801d141e293c3668fd70146185c04e40fd82820e9416181ef007e1d3432282350c96031e07f82a9053e007402786cd141102de0068043016e191c06380fd01de04ec07d804901ca0b0c3988167019604940998569015617a41188a390d9e1b443668cc712d605b42cf85a10f661ffc2248ee510f23f0403f41258086003405b80c701fa04ec94182b90ce21f5407d80bd0e9e012c03f8125073e425c20b8143080e50cc382836c824b1d3c03f858b009203bc087c2c30362425c0a1841f12ee25ac4c383211cda0bec75781a1024a244486340bd8bd64a0c15c86710faa02f207ec1a9018e02dc02188cf17d22e3c07e8ba300061cc44bb8a3910e602ac2f085e7176a2f149589283015e0ae405e874f00962d1c715855116f2038c6248439021e0f542d78109a0e21c3205ed283017a06f4475883f1e0a3b1c3588d410bad031e05b8647001a010c2b0874d0c8a031c084813b01fe051e02482c301de032c340829b026603ec0b6860d0d9a0622084c1a9018e010c322874d001a233c5f48b8f178a2ed400185e5147221cc99287330c26495c5a340c78086191405b8647001a04245f48b61171e2ed42b480ef074a1d3407f8bf10d9a3f5c524809d264a1e4c06380388213010c05b8647001a233c09d80490c8a04cc2b482c301f61d342b080ff02da1b342e389ff021221b439982b300fe10fc263410982da03ec6f7847304ae042412040b7801a4ebc05b810303562fa40a380ee8357233c0b7c0fb019603940b3c7310bce35c404d414d8f6a156430993f8816f040c9d7800d008605345f480ef15522e3c07e8ba300060e94398897713fe28e443980ab0bc22ed42be8d8112060d042bc909b09ea00bc5bc80b71d2602fc0a5827d168e05ec5f88c490d9a23343a183d9072505369d7800d0086233c07d804901ca0b0c398814d026602ac1188a370d9a30a40b680ff0e9e06aa0a6c5790bd616c42be8d8108ce13d40a5816d0bd615f42bc80fb120602dc0a18b0f00fd052e01786d70f6651c2096c8cf0091031e15a842a80670d54a6c400d801a052c11a81ef007e083c0198043018e0aa400e812d0d9a0cec06082370ace069411f804b08fa178c29e8735140a04dc4ad82c10b9a0a6407181cc829700cc006804302962ed45f480c717e204b43668b470e6603045e28e0b0bca21cc51f8a3718ae358c9a18ca1034a2e8c236853302ce23ca095c5610255052e0a588cf01f5052e0218033018e00340b7814d036a233c072814b197a02aa0e6c3e706b24c5495b810d258610520dac033034b4c949d786930d2e15fc156802e818f1b5c3d98091068e0f0c0638a1d0ffe162409c865d036a15fa0b7c0c1006504b61aa874f025a4b0433087d509f903063488e190bee1aec2af85590afe4b041e190dc80670034021803317d22d845c780fd176a00fc07780031472)))) (q (q (q (ReplayFast.packedGroup 6 0x4a4c5138ea28083003446a8a9d04ba18c413b82f700822efc2b780430d1a2d048ec800116e60b04046800308a609e436b89eb07da214c04a87df117a21dc11d8445284a20c494184650211025642e825c811b077400682f705821ccc00088d5177e09744bb89ff1472312457d887307aa170411d85e70e361abc38e8b9d0d862fac3ef821513d6450480194650421010e006825d0c6223540208bbf0ade2a7413b82f706de013402b8b7300020b04021808b287e2e744398a39147e28dc0018c571ac609e464d8dd107da0d8433e94b30639022e1b7854506f90136006825d064e0fcc02d8dc72676105415b914124e60132020c00d04ee235412e8a9b0f52015402b8b73242e09b40208b410e6607740f54041801a0bdc12e805504f2000c51c8a9b00ae00044ae869b0bee1afc28c886311aa0dbc045804106fa50fc439408b8a8a395a026c04d018901d62798f8680ab0fb4681405182720cac017401986de0062021cbbf0476179c2658b9c808300341b7815100331d540a984cc801b0064006908500ad00660208051046e07bc01f820f0282003402b83431026010c31692b70032066402a823f009601d411a808d19fa000c24c83e7039a089c20a80f701160e7c017829f033a0272046c5670bc61cd423e89af13a627fc82d8a7f0d1622d438e81db03f61412045c00d0686015c95b804307ce073420a80f7076e00bc3ff80a080eb4adc3018341123a045c01780db0ab2289c3ea937880ab003402b8343008600640cc804100a208dc0f7820f028219149d782350c8e159c02a8499074a01d4154829f0d9a02267eb808c80eb1d3430693af0c8a03fc11180f7001e044475894c080ab006432280510082025c0d24019808601040288237007e083c0a0800d00ae0d0c00281c30c0601d424c800313fe296402a823f0096065c1a8891d022e006406d8e2680ab0ac4992813d07aa19f400e816480a3040c006868d00870aec00680571cce539c62a8c350ab21d3c0028603144e1b048d7883a8083003402b8343006701b402a401f8e62029a006c00d012a010c0198041003e08dc14c805f00a201160f7805f055218c4008823f05b6011419d401f8082003404a801f019603ec318807700be05b4366802300220392011c7310671007e0208033001a025400f80890c620c5402f808b152a24c45f08bbb17562dbc59e85e50c960b04094809b173238543a48a390462000c0c087a10045026e2b0860d275e41148d78957082d022e318831501160044037811b10e628e451f8a371482171c62b8d63058e0b0453e8b6901332d9c5b285dd165d00462b0860d275e4c9482291af0d3e49cc0088f1e8117017c5d68a9909222ef45b88b3f00f60b04399932510e619f4939827d05b902260068043008b1d3c0bf401f808a010c32280410066003404a801f242e02245c2874117322cf400194a08113180c86880af208a0d041928d09003e017c322807b0c621b3408d8011082e0e7c8f5806920e209ac2d488cb22821ac415285b31d26074c05f817b05f625bc4b48c571852075438d860b0ade15dc2ba853115122da45bf82e1110501ee5f08a99177a2dc45cd8f43167e179c0598872808b010c00682bb0e9e43440578044808300d40064033a10a0032011c64b19fa048401183ab01390096268817c801b00940f7803f041e0b940a0804106ee00340218089046e1a042b7808b046a192c04b823f08fa178c236863d13a6275c220899d18ae05f401984d106761cd43028185055201ec36b87b302be1ffc3c440978e9a158411b856f03de00fc10793af264a00cc04b83eb02e2026c154829f003a4c9c3668837235e026204dc3eb0e9a1ecc50e81c90e1e118c22c82bc812f4c949d7860d0e9a158411b856f007e1a040f780ff0c260aa414f801d01d6150c36687d5235e13140aa843f012e29640b283d5013321041cc8359044a0a641608006812f050411a864b198e33f42e585a505e60272045c0890082010c00fc645003e03440258096811300940f7803f041e01040068043011208d42b480cd0116172c0dd82a90d861ecc8b9891907d602f2045c9ff12ee014c11f80cd150200cc14c833b18921cd471883d5055202f436b87b322e62462044c043008215e42f580a501350096020800d008602245f48aa9004a2f142b7808b02c62d1c39980991746012c2f38873146e02cc6b18b7911e6038c03a81cc813303bc2b0874d0c8a2ed432585e5228a21cc21f8a3706a64c946b1813e81172f142b78aa901de2fa40458ba30e62179c4398a371ac623cc07180d1176a192c04780bf0066365c5a3835901662de2045c0ef0c8a2ed4325874d0ac22f1499280330c26150c5a383530e6610fc8a2402580820034063808917d2010c006804100a62e8c5b080ef01162ed43258569015617a451c8cc712d62a0401989190d6a0264807859f16f22d1c9e1844105820e7c01282f8811715e42f5809a8113085c0068089011606aa04bc0750682248c04b40d18c0601d400f834100964b0404b93c30f920ae4197802e81170104006808b018f0fac05280bd8d3a17dc07c8e190d7605e42af815506f1029634e85eb0149022e04480410086233c07d80e50e62031c09980ab147e315c54080331232090404580bc818f16ec958834d0137052404d40bd8ffe00bc1e182b50106) (ReplayFast.packedGroup 6 0x22e00088cf001a2fa40428bb50e2a00a402e8089178a382c5d1941309da021e055865d146e478435e408180020194031c063284501d63128a84807b000402e834f0d7a148c274853f18aa184c043803d296d006e000865b00ea02343ea804d003646cc0df86db0d4e119c79985ad25c60ae413d82330102156401786970d75020686c86770d6d0136000857b0cb6023404587d5009a16dc7308080809b0004233845f0e0a0132040c0010cb615ec38685b7098602042af84e721e10236000865b0af60f1c06f815d0b6e01f4098408b80021f548c788eb10ae1b6c730852b0b6e1bfc2d640758002196c2bd86d71e2a0cac4d3849300e90226000834f00ca19847cb832d18a90216000805d069e0b542bd8f410cb61f5427684672366148c1ad85b6805300041a7874d05aa00a448b408382362e643a48b3c80f300046b9837306f5016e3a680b701fd0086010800080b3506c1818468807300042bc85eb2312464403384ed078a071c3ea82b908ae09ec3538f69283a134c26180390b5e1aea02bc00106c6071418580df20060212026c6a70102507200cc00106ca17c4212400d8002006402680fb01de02c406586c5001a050c469810504b200dc175801f01c90036000804d016203ec39286c50032032c077804903620d3c006813305d60a6c4398a39147e28dc663899d0376315c65f8d6306960b44a5c825d00ba015c00486a30dca26fc37e80590d0218640b287f70fd6199426e81230c4d0166000829b05d6056c9d793df0491015e23f89e9116a416a026c001003209744678be9178a2f7c362804d16f2096401b8e0b003e2e8a026c001119e2f7c5f487250d8a2e3c00c8bc504ba0d3c0068e0b176a17944398a391a2e33f491192f1088e0b9c9d78647008201343d683a7013901365548267070101060ad80008033003400c804101f60124099804d000202ac01b80e4809b000c0a182c9016203ec362813301de06c451c8a371a2e06ec6148df103be1c0c49d804d01ca0b146ec826124a9013601b80008083006400688cf17d22ed45c78bdf16f21b14164804d147201042b481ba809b000405580371745010600188cf171e00645bc82c917be2fa439286c5155200345da825d147228dc68b81bb185201047a581df0e0624ec0ec8ba31bb232143d69254808328fc62b89b117be2fa43628bb51472088468b87251552204c1ec83d703b22e8c173835f1e3614a403c403380021a441b285f702b61aea010c34f00650066000834f0066097200bc00100ba0d3c0f48793266a041a006c00104b20972002c2590001000e17480018002000c02b800d049e0d0c02691d8800700040f780410c62003414a820f0282001400b82370ade000c02d8299058200641549121041227fc19d85df011608fa00cc0010082000c1f681ef000a003436b89eb10a600640108059011249cc13f8083082e082c1db92c1200613da044c80714ed020e306863124e609fc0b586bb0d7e020c28c837880b30004107805b05320b041f6800d052a0dbc0fc808b076e08fc801872d04250086001804107da27ac42980190422001200cc3b51de9000e0208631000207bc0028017046e15bc0068295041e050424c8003074a27fc00c879705521b344668fd7230202fc5248969047e0274647864b033e0cf411a4019800205041078499000627fc4e9897712920b0c02081ef000a005c11b800d052a0b94770829900b208d4044833b0daa07746248e1107aa0f5c1ec80190fbe1f9c40d88cb0cae081c33e88f908da008200cced100310226000849900823b8410782c30282005c11b86310c960a6400189d312ee15bc172800d01160dbc11f837f0bc60f5464d887f0d9e11041594059800201040a0820f000625dc1618005001a016494187bf1dc20a6436b81ef00ee0cec62483d520e21c243868465041501de15b82a1298e4e3c2ae405993d6214471186030422019c02c40178c620034000820f028201543d484990f2e0aa41d286cd071208d42b4864b0111001600081ef008218c40068295041e050400281c3032a162c36287a300ee126402d8055053208dc160856f03760e540f681fd13fe06b45078017055210342ef87e1000e09bc88789592201005e0068001052a010410780770932016c14c86c50c62015411b856f058205043d181fd087e1c8c19d83ed13d6214430181f9073e005a03bc1410f461b1431882c300060e944ff8077046e15bc0f181fd03c2293c21f8973013a0bec32380bf075d01de431869b0f5217ac4e6940505510106006825c803303a438e4001801a01040d8813b01f60414395825d00ee18c400c80cb0ade0234346807f000202540a18209004605b407286d70502025c439829b08ca0c4c386878b23ee201c134927320e2342a04bc1dd147228dc07381bb18521f9c0e88322812b023400691d904b90236006825d0c62010400c80cb027601dc08280fb0362023402b81430002008c04580e480471cac2f38023030e21ca046c35700990066006825d008204ec03b810501f61cac431869b0f5209b4366808d00ae050c04a88730bc2006403f820927e207742b2843080330034046805704ba006400040958d36218c318813b001a28fc06b8c570ad20b8c09984732285006634d800d0bee0064021c043114d02360068a9b04b900662a280188087)) (q (ReplayFast.packedGroup 6 0x421f845d0b4602fc6cb92f313d900f600091b30079023607280fb058a07dc16c40618002000c07280fb036207d40d780b105da1b1410d837080bb000407780fb036200dc0f28029062201fc05886c504b2284c99293af016e04cc065829b05d619f43238845004a274c4ff8c9b015246a49f680e310e2365c0b080bf1ea6063a012c003198e26740dd919303fe0b4416780c8802f003400b80b30002017416a80a5002e02bc006834304b20c5495b8061010601bc063819901021f54276806709fe233c5f48aa9171e2d1c5e28ba3176a192c012851d11d246cc3868247033e0334153882b0b7a2fc436680d3011a0e7c1828d9701c603449f387a10452256c13240d3938a331c18d81d481a31b3423e80e313da4f9c89782ff083a274c0ed81d705a2136c42440cd800209645da805d03d2106c41d83050fbe1ffc6cb8bf101c626cc6e293e6804b11f435e867d08da18f44e9843f133a009429140c780de020c0cb88cf17d22f145ef8ba3176a008c1578cc70635018600080a5015e096418a8017001a0d0c9928075275e19f47d78647119e2fa45548b8f168e2f145ef8bb50d8a179442280c7019a13fc06883a9074e0e042fa89d301a602a44f8806081a31794362809d04b6293c52489f513aa26341a59041254e02a419a40cd80024b8c1bc80d91b2e0c3c071819f1ea2476c37740c7800200341a180c50bca09649d7800f0c8e4c9433e860d00ea4adc02e879300621eb43d580bd07024cf428989d320b611cc1a9882b033503169d79325256e07a420d802f235e4e8a05ec00104b2003c16a92e31f2e0de40c88c5501b247dc616830e814b005c00680bd0165013600082b5057202942bf8591009902f60068343016f000402e92b7014a1af432e857f25c614ba052c6930c45005e00080a5002e06bc0578037119e2fa45c78b79178a2f7c5d182c900d502960008017015e00341a1803704b2399c671806f078e4b8c32e855f0d7a19f434b84072096389c4678be9171e2de45e28ba31c160dd45f84017800202dc0d782bb002e02bc0f2825900de0c544678be917be2e8c0528bb4816f00341a180010576338c089865d25c502be00680af00f202ce4678dea815f00341a180ab80f2029e00085f71cce338c0538177080e4b8c2af8f7b21c5029e000811919c502963258dbe81431d34766409f80020964099810d017e0bd204dc0010bd209640994099808601ba045c00106ca180c21240878ca2021a026c00106ca389415a82b9065a105401781730d2e043435e80d91e7d008e5da82e704c62f12009ca4f01390036009804d01f601240068105036218c403e8127008603940a180230195013646a804c80871a6c2fb8042809b00040068013024e01f41b2808b009a18c45f18b89175e2dcc5ce81510ad202ac1648a39146e114c6638d630f5227ac8598bbf10a602fc9f3803b01c6365a045c08b002601340068631024e025e46a8bd917c62e245d78b73173a0544325856905920bba045c00d00fb000401b81e50059008e1648022809b0034039804d00020034009812711aa00dc03e40738002180c06e836500e6045c0e0804a80fb18c45ec8be317122dcc5ce82c900d60e245df407ba4f61c1c2888058809b000423280dd0c0e41842dc80e1097e46bc03e401f83e233ac00080dd06524192009c001003e03ec0068049049a050c164800100be05b4318808904b200d403f829b002604ca00fc001009a06bc00f808300eb00040148036803f0134006801f00020d94498910708323e5c939914112ae406453d882b0e0d007e000804d035e003402f824d04b2004401a806f00f621cc3668a39147e28dc5208cc718ae01d400f404d801a01340008005001a017c083863101162e145ea8be1175609345b782c918f600dc5cc408b800a00340458873006a0044037408b801a017c002808b1cfe28e451f8a371482345c62b8cb5003f00046b1800d049a017c3188011006a0c5403d81d51d7e007c16482d10131007e5b1801f16f5022e006808980020aec1b18a291ccd01360268fae810f0ea404e404d8a2e512a01cc0010f661b5c1f487890d4e216c2c481bf23661c243a6941a801b0974000808b01de012407d800d035e01fc3998005026600e40a1841f161e25fc0b68a43015621cc072805b053500e60458039001a03bc010802902dd00e612e8001011603bc02480fb001a06bc03f8039026601340a1841f161e25fc0b68a43044602ac072404d800200340458049007204cc07d805d0052022438a80e509da01bc06582eb010d00e600080fb035e01fc077857b010a050c587816d009a00e41068f148117022c12e408d8002192c78e80bf232601e45e2408b8002022c4678b8f15522fa400681af168e1ccc0028bb50ad202345bc82c9012e2f142f2887310ee47e405987df17e20c345d14097968e2de40ee8bb5012e284c000408d8002022c4678005176a15a43258be9001a06bc5a3873315520c440108029178a2e8ca099145011e02ac23e8441147228fc51b8c571ac6061476093e70d06027c076408b84ba00044678b8f15522fa400681af168e1ccc0458b79059202345da809b178a382c2f28873147202cc8908ba304462fc204dcb4703ba053c04bcba3009602ac51b8c291c22038c04ac00106ca17dc08a408d8072006e369820d0035) (ReplayFast.packedGroup 6 0x70c52b823f0ac200dc023801f23a64c942ec800f0a8e14fc0678ef700ca02ba013c017006e02e400f8e190ab2176200bc00d0122028400481ef03861b1401f8499000a08d43258569002e0cec394802b046e1a0452b823f004e012416f835d04ea09c44f887f50fee278482092f1063207fa02cce2902c90126034856123a60314992800f0091009e00680a1012207bc0e18729046a15a432586c5007e0aa414f804f003a1d4416882cf13e229248208f1b010e009a024c06900b201243ff87fd104e295407b83f100c2213c19b85131ff21e3a024c06900b201b47138841235e017462a80cf009214fc2e2406d80d24adc05e8513033500ae00680170676002400282350ad212640f781c30d8a00fc03c829905be0f6c0ee81bb060225dc1a1923d01c601b40258094802f00340488009000a08d432581ef038600fc01582370d02295c00b8099047d00ae01680aa802f003404880a10ad2070c36282df03c62784325849904ea07fc3ef87f50fee047c0918d1b0d1e08fc0158727040100260068091014207bc0e186c5007e001411a80a7002e0aa414f801d016e0a64069833b0e5238c44ff8c571a2e282c1108a5d1d023c6c05180ad0346111c1128009018226fc1ea92dd02c9034e01b94e6814f0034002823503de070c362803f093202dc14c82df07b6029c19d872903ba00cc11b856703760c044ff83430e36010423e824a814f003405b8005046a07bc0e1803f014e08dc0068091011a489411f40a7805a029a05bc069016d034611282d2814300341724091801a050201ec6d90141005e00b803d008e024407980168003087c00040cf83220002066d1b3000100ee01d8000816b02d400040cb934e0002064c953000102ee05d8000818f3f3400040c18d520002038c071000102ce0f8800081630a2400040af85220002054c1af000102967128000813f0814000409b823a000204cc1e70001025e3538000811f459c000408d83ca0002001c00310dd02261fe8000810727bc0004081a5c6000203ed423000101de8de800080eb3fdc000406f9e2a0002035cda1000101a61a7800080cf0f1c000405d81b2000202cc2d50001014600181b280930c3c000404785ae000201ec3bb000100de1d9800080630714000402d86c6000200fc3650001005e2bf800105ae024400b8589008e0144275822e802f00040488245110e1b7c1de87b701e10036000800d040a0974000802d01de003400b836505ae0ecca168075003e254c20a93c300ba0fac48c816e805b0974000801706ca003482b82d707660c2413980cf08ba02fca16948b0f8e01d404189530abe4f0c20a85d907d6138448c8523119e191c5e28bb51bd6023a00fc001002e00341d982d7285a01d41b29057061209cc03383070326162442d801f0182083200fc00104e616241b282d707660c24a16905700ce0c1c0c980cf08ba139c21e8a81072e072c2494017801a005c00f825d004b00041b283b307da1aa40e78410803f000400683b3003e008e1f681f8803f097400bc001001a007c00b802312a60172011c001001a005c102801f12a602ca00fc001001a522c1b283b3002e081401180ef016204cc00f804b01ca009422d8e25278610541f58919019600f402640238002003400b820529160d941d9801f009610bc01288731472331c71293c3082a0fac48c804d119e008a012c001001a522c1d9806f012a4f0c07c8918803f00040068953006d005e000800d06ca12ba006c0010092005c006802d0092003404f803100020034024801f013e023401b809b0bd2005c318864b0ad21d841a1805f006a020c320834914fa2da45b88b6f0d9a11f406990b30b3e02fc2208d9701c6035489782d106360b3c0ed86a311ca009200fc08b0002012400b800d003e00b6016805c803f00040248017001a00b400f803191aa020200fc001001a012400f8017005a023403e809b0bd218c43258569085e017c018864106922db45b8844d1b7a3c6200fc0010092005c00f803700e5007e00f80008093000403f809f002e00341a181e5011201ac0e2894b012e01a4024810502860b2402180010c6204cc2b481c503ca03ec19f823d02da0a04386807728360164a389273203101a6000807f002e18c404481e5013e01ac0068343038a025c0218315013207d413b827911aa2ebc5b98b9d177e192c164847d00d226bc4e989ff1cde4f9c11c8297062e09f49ab871d04da1f7c4f5914110a6459c1348ff725c613942e140698002071422980690709025e00081e5287d01ae000808903ca027c00b8631012e0124058814301ca0b2402180cb00d603ea04bc00103ca022403f809f002e025c31840898112005a04fc127002d026e599834916c9023651e8b3481032dcc1a48b4080c7000416a806309d901fe1b48000802f005c12e406985fa400a030c0011f2e01a46cf80d91b2d017603f8349028500f651c8a37198e358c9d9809e802f000400b80ef009203ec006834300ba0394398803d02860d24164807f035e02c436282590136029c06582eb067e06e445a8136807b000400b80fb001a0d0c024805d01ca1cc407782d504b201e405b809b02664adc06582eb067e060c302868113a6275c0b68d17198e26c462b8507030a018403f808d050202042768067014a17e48d9803d048e16f441581a6814b))) (q (q (ReplayFast.packedGroup 5 0x28c4289900309710046000810b011d003e0028001001a0244005863103de003c00481c30d8a1ea411b8011046a192c4f5856f0f461b54012801f05be0d741ca8a49033e02741cf808e802301cc4f585ff017500260068091000a003c005863103de00b400886d700d600c402b800905be08d411f85690c961cb43d482370bc611f44f58853011e00ec0418075073e02fc21f838504b626bc40f84a480230014048800d001618c40f781c30f5208dc046823f01ea01fc11a400f80020c9a005c00104b90026006802d01110016000800d052900060068001210a001404f82de800b00340028001210a0a640048045046d0016048800d03de000402f829f0c62002400282350c9600440614009806a00060068017046a003c004803f03de02a419d801b0552002c11b802100120004023801d0f8e1f2403e401d80360024097842b264e0ad48af802e801700340508091007e003c00d829f003a07bc15486cd001202a419d8017046a192c2b4800106ee1b8c029823f0e6a032414c81dd06ce38c416582cd13fe281c6638cfd141623d404e80ad0146095426a84d9115e002c34a90b30b4a255449d84a304a20144101401b800200dc004801b0ffa007c2ec401b8f661b5c02387891c0602d41e184e500f900060068017046a12640078009007e07bc054833b000208dc340801b0552013c16f8029004308fc2f1809280370244006800f007e000411b86810012005c11a864b0ad207bc36b87b3003608fc2f1818d08fa274c31e899d087e05f406380cd09a249ea00dc0090f661b5c3a68eb1007a026c04b807c8003003404880a1001e005c11a8569093200fc0f7800105520a7c00e86cd00420b7c1ae827503c629243438a0d010e1802000c00d001202a419d800f002e126401f81ef0042016c14c82df009607740068091046a192c2b485f70002006c33e86bb1c32157c1bc401b812202841ed801f012a038c07c923d123225dc4bc82b50376106c1cf8428802f022c004400f801e00240548037034a012c02680a4801f00340198237001200fc0f780a90676003c154801d0d9a005c11a8567016e0a6416f827506ce19f439a8386802f002401980850035003e006800901520cec24c8033046e00fc0f7800f002e1f7c3ff8223016e1a5c11f815705320b7c39a847d10520f6c3cc86bd0686010200bc00f00121ecc36b803300721e2410684eb00c5003e00487b30dae00cc042857b041a01bc065845f09e6031c93d4009801a070c01f81ef0012005c069833b0e52001401382370d02003c154801d001a0cec01b801f0192105414c83d500b238c2007c00d012208dc34082350c96) (ReplayFast.packedGroup 3 0x282c06840038002003404880050022002c318800f046e15bc0ca81c303de002415487e10d9a1e5c24c82df06ba078c0038395149228341168229010e09bc26a8002802300140008091001a002c318800f046e15bc0ca81ef00120aa43f086cd0f2e0054059849903a610344ff8cfd1416171c04382d1059e0a3a007c00101220014006800f067606540e181ef00120aa43f086cd0f2e002c3188079053238d44ff80551a2e33f450584991d02021c98381a30aee0a3a007c0010016023402140098002002c004800f0dae0044105809b003e01dc4f5808b10a602c403e87bd00f500464f5801f01620044033808108c6)) (q (ReplayFast.packedGroup 2 0x1b343cb863100220cec36a8e3513fe001c425856f0b96006411b401180020034048879700d601c42a282df073e08d42b4864b03c6004a007c1270015000e048800d000207bc00482a90f2e002c3188195001e08dc2b78011000e0cec00180370045001e002800d05321f8436682091c6a0b7c4ff83ed0182) (q (ReplayFast.packedGroup 1 0x8fc00883ed0bbe03044ff8225141602b2008c00d000a08fc39687e10d9a18c416f801105e208da008c0010085001e0488001000a003414c82a90fc2) (ReplayFast.packedGroup 0 0x10122001400681ef001600243cb82a90d9a1f84001800f000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462271 : (runProg 6 (evenMask 217) (s2462271,get4 s2462271 0) p2462271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h58 h59 h64 h76 h96 h112 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u80 := (R u112 (R u96 (R u76 Z784 76) 96) 112)
  have u32 := (R u96 Z1587 96)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462271 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,Z3787,Z973,Z973⟩,Z1576,(R u112 Z2261 112)⟩,⟨⟨(R u71 Z308 71),(R Z3102 u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z3912,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2394⟩,⟨⟨Z519,Z3373,Z519,Z519⟩,⟨(R Z1295 u58 58),Z3991,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),Z2579⟩,⟨⟨(R u1 Z802 1),Z3581,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1451,Z4081,Z1451,Z1451⟩,(R u121 Z2102 121),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2882,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z3826,Z1002,Z1002⟩,(R u1 Z1647 1),Z2299⟩,⟨⟨(R u1 Z373 1),(R u64 Z3173 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z3933,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1813,(R u112 Z2418 112)⟩,⟨⟨Z592,Z3415,Z592,Z592⟩,⟨(R Z1345 u59 59),Z4009,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1951 70),Z2647⟩,⟨⟨Z847,Z3629,Z847,Z847⟩,⟨Z1486,Z4111,Z1486,Z1486⟩,(R Z2140 u58 58),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2923 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,Z3863,Z1043,Z1043⟩,Z1695,(R Z2326 u125 125)⟩,⟨⟨Z427,Z3256,Z427,Z427⟩,⟨(R u57 Z1220 57),Z3951,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1842,(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,⟨⟨(R Z632 u69 69),Z3496,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1374,Z4044,Z1374,Z1374⟩,(R u71 Z2000 71),Z2663⟩,⟨⟨Z882,Z3689,Z882,Z882⟩,⟨Z1516,Z4129,Z1516,Z1516⟩,Z2179,Z2787⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z3029 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1076 6),Z3888,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,(R u112 Z2359 112)⟩,⟨⟨Z472,Z3320,Z472,Z472⟩,⟨(R u121 Z1258 121),Z3971,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1879,(R Z2537 u115 115)⟩,⟨⟨(R u7 Z697 7),Z3547,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u76 Z1411 76),Z4062,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u112 Z2054 112),(R Z2695 u115 115)⟩,⟨⟨Z916,Z3737,Z916,Z916⟩,⟨Z1553,(R Z4153 u115 115),Z1553,Z1553⟩,Z2223,Z2807⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2853 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z977,Z3801,Z977,Z977⟩,(R u96 Z1614 96),(R u76 Z2265 76)⟩,⟨⟨(R u71 Z312 71),(R u57 Z3110 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),Z3919,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,Z2399⟩,⟨⟨(R u76 Z568 76),Z3380,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R Z1318 u122 122),Z3995,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1923 6),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3593,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1456,Z4086,Z1456,Z1456⟩,(R u121 Z2109 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2891,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z3833,Z1013,Z1013⟩,(R u1 Z1659 1),Z2303⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1184 u32 32),Z3937,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1823,Z2425⟩,⟨⟨(R Z602 u5 5),Z3425,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z4013,Z1356,Z1356⟩,(R u7 Z1968 7),Z2651⟩,⟨⟨Z858,Z3645,Z858,Z858⟩,⟨Z1491,Z4116,Z1491,Z1491⟩,Z2154,Z2767⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u57 Z2927 57),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1053 u69 69),Z3873,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1704,Z2334⟩,⟨⟨(R Z442 u12 12),(R (R Z3260 u125 125) u128 128),(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u57 Z1229 57),Z3957,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1848,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z648 6),Z3509,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1384,Z4048,Z1384,Z1384⟩,Z2005,Z2667⟩,⟨⟨Z892,Z3710,Z892,Z892⟩,⟨(R u96 Z1520 96),(R Z4134 u115 115),(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R Z2191 u59 59),Z2792⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3050 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z3896,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,Z2363⟩,⟨⟨Z490,Z3327,Z490,Z490⟩,⟨Z1269,Z3975,Z1269,Z1269⟩,Z1884,Z2557⟩,⟨⟨(R u7 Z706 7),Z3563,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u76 Z1415 76),Z4067,(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R u57 Z2070 57),Z2700⟩,⟨⟨Z929,Z3754,Z929,Z929⟩,⟨(R u96 Z1562 96),(R Z4157 u115 115),(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2237,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2858 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,Z3809,Z987,Z987⟩,(R u96 (R Z1634 u80 80) 96),(R u76 Z2269 76)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z3925,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1796 u115 115),(R u112 Z2409 112)⟩,⟨⟨(R (R u76 Z576 76) u80 80),Z3386,(R (R u76 Z576 76) u80 80),(R (R u76 Z576 76) u80 80)⟩,⟨Z1322,Z4001,Z1322,Z1322⟩,(R u70 Z1938 70),Z2607⟩,⟨⟨(R u65 Z826 65),Z3602,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1466,Z4102,Z1466,Z1466⟩,Z2122,(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z88,Z2898,Z88,Z88⟩,⟨(R Z1027 u5 5),Z3840,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1675 65),Z2309⟩,⟨⟨Z391,(R (R Z3210 u122 122) u128 128),Z391,Z391⟩,⟨(R u96 Z1194 96),Z3941,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1828,(R u112 Z2463 112)⟩,⟨⟨Z613,Z3446,Z613,Z613⟩,⟨Z1365,Z4034,Z1365,Z1365⟩,(R u7 Z1977 7),Z2655⟩,⟨⟨Z868,Z3656,Z868,Z868⟩,⟨(R Z1505 u32 32),Z4120,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2164 u122 122),Z2777⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2937 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1060 6),Z3877,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1715,Z2339⟩,⟨⟨(R u76 Z451 76),(R u64 Z3266 64),(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1235 57),Z3961,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z664 70),Z3517,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1403,Z4053,Z1403,Z1403⟩,Z2038,Z2687⟩,⟨⟨Z897,Z3716,Z897,Z897⟩,⟨Z1526,Z4138,Z1526,Z1526⟩,(R Z2196 u59 59),Z2797⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u64 Z3071 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1097 70),Z3900,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1745,(R u112 Z2368 112)⟩,⟨⟨(R u76 Z501 76),Z3335,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1274,Z3981,Z1274,Z1274⟩,Z1892,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3569,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1419 96),Z4072,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u57 Z2078 57),Z2707⟩,⟨⟨(R Z949 u115 115),Z3775,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨(R u96 Z1566 96),Z4161,(R u96 Z1566 96),(R u96 Z1566 96)⟩,(R u76 Z2253 76),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z2867 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z3817,Z998,Z998⟩,(R (R u96 (R Z1638 u80 80) 96) u128 128),Z2283⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z3929,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,(R u112 Z2413 112)⟩,⟨⟨Z580,Z3408,Z580,Z580⟩,⟨Z1334,Z4005,Z1334,Z1334⟩,(R u70 Z1946 70),Z2617⟩,⟨⟨(R u65 Z834 65),Z3611,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1478 u125 125),(R Z4107 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2130,Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2907 u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1035,Z3859,Z1035,Z1035⟩,(R u65 Z1682 65),Z2320⟩,⟨⟨(R u65 Z405 65),(R u64 Z3221 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u96 Z1204 96),Z3947,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1836,(R u112 (R Z2483 u80 80) 112)⟩,⟨⟨Z622,Z3486,Z622,Z622⟩,⟨Z1370,Z4039,Z1370,Z1370⟩,(R u71 Z1993 71),Z2659⟩,⟨⟨Z875,Z3663,Z875,Z875⟩,⟨(R u96 Z1511 96),Z4125,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R Z2169 u122 122),Z2783⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2944 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z3882,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,(R Z2353 u48 48)⟩,⟨⟨(R u76 Z459 76),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u121 Z1251 121),(R Z3967 u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1869,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z677 70),Z3525,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 (R u76 Z1407 76) 96),Z4058,(R u96 (R u76 Z1407 76) 96),(R u96 (R u76 Z1407 76) 96)⟩,(R u112 Z2045 112),Z2691⟩,⟨⟨Z903,Z3722,Z903,Z903⟩,⟨Z1546,Z4149,Z1546,Z1546⟩,Z2219,Z2803⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3098,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z3907,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,Z2374⟩,⟨⟨(R u76 Z507 76),Z3351,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1291 u58 58),Z3985,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1902 u69 69),Z2570⟩,⟨⟨(R Z735 u80 80),Z3575,(R Z735 u80 80),(R Z735 u80 80)⟩,⟨Z1430,Z4076,Z1430,Z1430⟩,(R u121 Z2093 121),Z2721⟩,⟨⟨Z955,Z3782,Z955,Z955⟩,⟨Z1571,Z4165,Z1571,Z1571⟩,Z2257,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2841,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z974,Z3789,Z974,Z974⟩,Z1578,(R u112 (R u76 Z2262 76) 112)⟩,⟨⟨(R u71 Z309 71),(R Z3103 u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1118 7),Z3916,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2395⟩,⟨⟨Z526,Z3375,Z526,Z526⟩,⟨Z1301,Z3992,Z1301,Z1301⟩,(R u6 Z1915 6),Z2580⟩,⟨⟨(R u1 Z804 1),Z3582,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1452,Z4083,Z1452,Z1452⟩,(R u121 Z2104 121),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2886,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z3828,Z1003,Z1003⟩,(R u1 Z1649 1),Z2300⟩,⟨⟨(R u1 Z376 1),(R u64 Z3174 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z3934,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1814,Z2420⟩,⟨⟨Z596,Z3417,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4010,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1952,Z2648⟩,⟨⟨Z849,Z3633,Z849,Z849⟩,⟨Z1487,Z4112,Z1487,Z1487⟩,(R Z2141 u58 58),Z2764⟩⟩,⟨⟨⟨Z141,(R u57 Z2924 57),Z141,Z141⟩,⟨Z1045,Z3864,Z1045,Z1045⟩,Z1696,(R Z2327 u125 125)⟩,⟨⟨Z428,Z3257,Z428,Z428⟩,⟨(R u57 Z1223 57),Z3952,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1844,Z2488⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,⟨Z1375,Z4045,Z1375,Z1375⟩,(R u71 Z2002 71),Z2664⟩,⟨⟨Z884,Z3696,Z884,Z884⟩,⟨Z1517,Z4130,Z1517,Z1517⟩,Z2181,Z2788⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3037 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z3889,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2360⟩,⟨⟨Z474,Z3321,Z474,Z474⟩,⟨(R u121 Z1260 121),Z3972,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,Z2541⟩,⟨⟨(R u7 Z701 7),Z3551,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 Z1412 96),Z4063,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2060,(R Z2696 u115 115)⟩,⟨⟨Z919,Z3739,Z919,Z919⟩,⟨(R Z1558 u32 32),(R Z4154 u115 115),(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2225,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2854 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z3803,Z979,Z979⟩,(R u96 Z1615 96),(R u112 Z2266 112)⟩,⟨⟨(R u71 Z313 71),(R u57 Z3111 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z3920,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,Z2401⟩,⟨⟨(R u76 Z569 76),Z3382,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R Z1319 u122 122),Z3996,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1924 6),(R Z2591 u122 122)⟩,⟨⟨Z814,Z3595,Z814,Z814⟩,⟨Z1457,Z4087,Z1457,Z1457⟩,Z2117,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2892,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,Z3835,Z1019,Z1019⟩,Z1661,Z2304⟩,⟨⟨(R u1 Z383 1),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1187 u32 32),Z3938,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1824,Z2427⟩,⟨⟨Z609,Z3427,Z609,Z609⟩,⟨Z1358,Z4014,Z1358,Z1358⟩,(R u7 Z1971 7),Z2652⟩,⟨⟨Z860,Z3651,Z860,Z860⟩,⟨Z1499,(R Z4117 u115 115),Z1499,Z1499⟩,Z2156,Z2770⟩⟩,⟨⟨⟨Z190,(R u57 Z2928 57),Z190,Z190⟩,⟨(R Z1054 u69 69),Z3874,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1705,Z2335⟩,⟨⟨(R Z443 u12 12),(R (R Z3261 u125 125) u128 128),(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1231 57),Z3958,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1849,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z650 6),Z3510,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4049,Z1390,Z1390⟩,Z2011,Z2684⟩,⟨⟨Z894,Z3712,Z894,Z894⟩,⟨(R u96 Z1522 96),Z4135,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R Z2193 u59 59),Z2793⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3052,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z3897,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,Z2365⟩,⟨⟨Z493,Z3328,Z493,Z493⟩,⟨Z1270,Z3976,Z1270,Z1270⟩,Z1886,Z2560⟩,⟨⟨Z709,Z3564,Z709,Z709⟩,⟨Z1416,Z4068,Z1416,Z1416⟩,(R u57 Z2072 57),Z2703⟩,⟨⟨Z935,Z3756,Z935,Z935⟩,⟨(R u96 Z1563 96),Z4158,(R u96 Z1563 96),(R u96 Z1563 96)⟩,(R u112 Z2250 112),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,Z3810,Z990,Z990⟩,(R (R u96 Z1635 96) u128 128),Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3118 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z3926,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1797 u115 115),(R u112 Z2410 112)⟩,⟨⟨(R u76 Z577 76),Z3388,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1325,Z4002,Z1325,Z1325⟩,(R u70 Z1940 70),Z2610⟩,⟨⟨(R u65 Z828 65),Z3606,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1468,Z4103,Z1468,Z1468⟩,Z2124,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1031,Z3841,Z1031,Z1031⟩,(R u65 Z1676 65),Z2311⟩,⟨⟨(R u65 Z396 65),Z3211,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1196,Z3942,Z1196,Z1196⟩,Z1831,(R u112 Z2466 112)⟩,⟨⟨Z616,Z3465,Z616,Z616⟩,⟨Z1366,Z4036,Z1366,Z1366⟩,(R u7 Z1978 7),Z2656⟩,⟨⟨Z870,Z3658,Z870,Z870⟩,⟨(R u96 Z1508 96),Z4121,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R Z2166 u122 122),Z2780⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2938 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1063 6),Z3879,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2346⟩,⟨⟨Z453,(R u64 Z3269 64),Z453,Z453⟩,⟨Z1237,Z3962,Z1237,Z1237⟩,Z1854,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z667 70),Z3519,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u76 Z1404 76),Z4054,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u112 Z2039 112),Z2688⟩,⟨⟨Z898,Z3718,Z898,Z898⟩,⟨Z1532,Z4139,Z1532,Z1532⟩,Z2214,Z2800⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3076 u58 58) u59 59),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1099 70),Z3901,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R u112 Z2369 112)⟩,⟨⟨(R u76 Z503 76),Z3337,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1275,Z3982,Z1275,Z1275⟩,Z1895,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3570,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 (R u76 Z1420 76) 96),Z4073,(R u96 (R u76 Z1420 76) 96),(R u96 (R u76 Z1420 76) 96)⟩,(R u57 Z2080 57),Z2710⟩,⟨⟨(R Z950 u115 115),Z3776,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨(R u96 Z1567 96),Z4162,(R u96 Z1567 96),(R u96 Z1567 96)⟩,(R u112 Z2254 112),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z2868 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z3821,Z999,Z999⟩,(R (R u96 (R Z1639 u80 80) 96) u128 128),Z2287⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3158,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z3930,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1801,(R u112 Z2414 112)⟩,⟨⟨Z583,Z3410,Z583,Z583⟩,⟨Z1336,Z4006,Z1336,Z1336⟩,(R u70 Z1947 70),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z837 65),Z3613,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1479 u125 125),Z4108,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2132,Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2909 u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1037,Z3860,Z1037,Z1037⟩,(R u65 Z1684 65),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z411 65),(R Z3237 u59 59),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u96 Z1207 96),Z3948,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1837,(R (R u112 (R Z2484 u80 80) 112) u128 128)⟩,⟨⟨Z625,Z3488,Z625,Z625⟩,⟨Z1371,Z4041,Z1371,Z1371⟩,(R u71 Z1994 71),Z2660⟩,⟨⟨Z876,Z3665,Z876,Z876⟩,⟨Z1512,(R Z4126 u115 115),Z1512,Z1512⟩,Z2170,Z2784⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),Z3883,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,(R u112 Z2356 112)⟩,⟨⟨(R u76 Z460 76),Z3317,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u121 Z1252 121),(R Z3968 u115 115),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1874 u5 5),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z679 70),Z3533,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1408 96),Z4059,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u112 Z2048 112),Z2692⟩,⟨⟨Z905,Z3724,Z905,Z905⟩,⟨Z1547,Z4150,Z1547,Z1547⟩,Z2220,Z2804⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3099 u122 122) u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z3908,Z1105,Z1105⟩,Z1752,Z2380⟩,⟨⟨(R u76 Z510 76),Z3352,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1292 u58 58),Z3986,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1903 u69 69),Z2571⟩,⟨⟨Z792,Z3577,Z792,Z792⟩,⟨Z1433,Z4078,Z1433,Z1433⟩,(R u121 Z2096 121),Z2722⟩,⟨⟨Z959,Z3783,Z959,Z959⟩,⟨Z1572,Z4166,Z1572,Z1572⟩,(R u76 Z2258 76),Z2834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2846,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z975,Z3791,Z975,Z975⟩,Z1579,Z2263⟩,⟨⟨(R u71 Z310 71),(R (R Z3104 u122 122) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1120 7),Z3917,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2396⟩,⟨⟨(R u76 Z556 76),Z3376,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1312,Z3993,Z1312,Z1312⟩,(R u6 Z1918 6),Z2583⟩,⟨⟨(R u1 Z806 1),Z3589,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1453,(R Z4084 u115 115),Z1453,Z1453⟩,(R u121 Z2106 121),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2888,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z3829,Z1004,Z1004⟩,(R u1 Z1650 1),Z2301⟩,⟨⟨(R u1 Z377 1),(R Z3183 u58 58),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,Z3935,Z1158,Z1158⟩,Z1820,Z2422⟩,⟨⟨Z599,Z3422,Z599,Z599⟩,⟨(R Z1347 u59 59),Z4011,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1958,Z2649⟩,⟨⟨Z854,Z3641,Z854,Z854⟩,⟨Z1488,Z4113,Z1488,Z1488⟩,(R Z2142 u58 58),Z2765⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u57 Z2925 57),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1048,Z3866,Z1048,Z1048⟩,Z1698,(R Z2328 u125 125)⟩,⟨⟨Z431,(R (R Z3258 u125 125) u128 128),Z431,Z431⟩,⟨(R u57 Z1225 57),Z3955,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1846,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3505,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1377,Z4046,Z1377,Z1377⟩,(R u71 Z2003 71),Z2665⟩,⟨⟨Z886,Z3707,Z886,Z886⟩,⟨(R u96 Z1518 96),Z4131,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2183,Z2790⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3038 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1079,Z3891,Z1079,Z1079⟩,Z1733,Z2361⟩,⟨⟨Z486,Z3323,Z486,Z486⟩,⟨(R u121 Z1261 121),Z3973,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,Z2547⟩,⟨⟨(R u7 Z703 7),Z3559,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u96 (R u76 Z1413 76) 96),Z4065,(R u96 (R u76 Z1413 76) 96),(R u96 (R u76 Z1413 76) 96)⟩,Z2064,(R Z2697 u115 115)⟩,⟨⟨Z925,Z3746,Z925,Z925⟩,⟨(R Z1559 u32 32),(R Z4155 u115 115),(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2226,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2855 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z3805,Z984,Z984⟩,(R u96 Z1618 96),(R u112 (R u76 Z2267 76) 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3112 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z3921,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,(R Z2404 u48 48)⟩,⟨⟨(R (R u76 Z574 76) u80 80),Z3384,(R (R u76 Z574 76) u80 80),(R (R u76 Z574 76) u80 80)⟩,⟨(R Z1320 u122 122),Z3997,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1925 6),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3596,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1462,Z4088,Z1462,Z1462⟩,Z2119,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2895,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z3837,Z1022,Z1022⟩,(R u65 Z1670 65),Z2306⟩,⟨⟨(R u1 Z385 1),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u96 Z1191 96),Z3939,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1825,Z2434⟩,⟨⟨Z610,Z3441,Z610,Z610⟩,⟨Z1359,Z4032,Z1359,Z1359⟩,(R u7 Z1973 7),Z2653⟩,⟨⟨Z863,Z3652,Z863,Z863⟩,⟨Z1500,Z4118,Z1500,Z1500⟩,Z2158,Z2771⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1056 u69 69),Z3875,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1707,Z2336⟩,⟨⟨(R u76 Z448 76),(R Z3263 u125 125),(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1232 57),Z3959,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1850,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z651 6),Z3512,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1400 u12 12) u32 32),Z4051,(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,(R Z2033 u48 48),Z2685⟩,⟨⟨Z895,Z3713,Z895,Z895⟩,⟨(R u96 Z1523 96),Z4136,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R Z2194 u59 59),Z2794⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z3069 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z3898,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1743,(R u112 Z2366 112)⟩,⟨⟨(R Z495 u12 12),Z3331,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1271,Z3977,Z1271,Z1271⟩,Z1889,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3566,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u76 Z1417 76),Z4070,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u57 Z2074 57),Z2704⟩,⟨⟨(R Z947 u115 115),Z3757,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨(R u96 Z1564 96),Z4159,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2251,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z2861 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z3813,Z992,Z992⟩,(R (R u96 (R Z1636 u80 80) 96) u128 128),Z2279⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3122 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),(R Z3927 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u115 115),(R u112 Z2411 112)⟩,⟨⟨(R (R u76 Z578 76) u80 80),Z3390,(R (R u76 Z578 76) u80 80),(R (R u76 Z578 76) u80 80)⟩,⟨Z1328,(R Z4003 u115 115),Z1328,Z1328⟩,(R u70 Z1941 70),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3609,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1476 u125 125),Z4104,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2126,Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z3854,Z1032,Z1032⟩,(R u65 Z1679 65),Z2315⟩,⟨⟨(R u65 Z399 65),(R u64 Z3219 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u96 Z1198 96),Z3945,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1833,(R u112 Z2472 112)⟩,⟨⟨Z618,Z3477,Z618,Z618⟩,⟨Z1367,Z4037,Z1367,Z1367⟩,(R u71 Z1988 71),Z2657⟩,⟨⟨Z872,Z3660,Z872,Z872⟩,⟨(R u96 Z1509 96),Z4122,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R Z2167 u122 122),Z2781⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2942 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),Z3880,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2348⟩,⟨⟨Z454,(R u64 Z3275 64),Z454,Z454⟩,⟨(R u121 Z1246 121),Z3965,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1860,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z668 70),Z3521,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1405,Z4056,Z1405,Z1405⟩,(R u112 Z2042 112),Z2689⟩,⟨⟨Z900,Z3719,Z900,Z900⟩,⟨Z1534,(R Z4147 u115 115),Z1534,Z1534⟩,Z2217,Z2801⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3086,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z3902,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,(R u112 Z2371 112)⟩,⟨⟨(R u76 Z504 76),Z3339,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1277,Z3983,Z1277,Z1277⟩,(R Z1900 u69 69),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3572,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u76 Z1421 76),Z4074,(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R u57 Z2081 57),Z2713⟩,⟨⟨Z951,Z3778,Z951,Z951⟩,⟨(R u96 Z1569 96),Z4163,(R u96 Z1569 96),(R u96 Z1569 96)⟩,(R u112 Z2255 112),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z2870 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z3823,Z1000,Z1000⟩,Z1640,Z2289⟩,⟨⟨Z368,(R u64 Z3160 64),Z368,Z368⟩,⟨(R u71 Z1152 71),Z3931,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1808,(R u112 Z2415 112)⟩,⟨⟨Z586,Z3412,Z586,Z586⟩,⟨Z1339,Z4007,Z1339,Z1339⟩,(R u70 Z1949 70),(R Z2619 u59 59)⟩,⟨⟨Z840,Z3620,Z840,Z840⟩,⟨(R Z1480 u125 125),Z4109,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2135,Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2910 u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1039,Z3861,Z1039,Z1039⟩,Z1687,Z2324⟩,⟨⟨Z417,Z3254,Z417,Z417⟩,⟨Z1212,Z3949,Z1212,Z1212⟩,Z1839,(R (R u112 (R Z2485 u80 80) 112) u128 128)⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1372,(R Z4042 u115 115),Z1372,Z1372⟩,(R u71 Z1997 71),Z2661⟩,⟨⟨Z878,Z3668,Z878,Z878⟩,⟨Z1513,Z4127,Z1513,Z1513⟩,Z2172,Z2785⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3026 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1073 6),Z3884,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R u112 Z2357 112)⟩,⟨⟨(R u76 Z463 76),Z3318,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u121 Z1255 121),Z3969,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1875 u5 5),(R u121 Z2531 121)⟩,⟨⟨(R Z682 u80 80),Z3545,(R Z682 u80 80),(R Z682 u80 80)⟩,⟨(R u76 Z1409 76),Z4060,(R u76 Z1409 76),(R u76 Z1409 76)⟩,Z2049,Z2693⟩,⟨⟨Z907,Z3733,Z907,Z907⟩,⟨Z1549,Z4151,Z1549,Z1549⟩,Z2221,Z2805⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3100 u122 122) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z3909,Z1110,Z1110⟩,Z1754,Z2382⟩,⟨⟨Z512,Z3357,Z512,Z512⟩,⟨(R Z1293 u58 58),Z3987,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1904 u69 69),Z2573⟩,⟨⟨(R u1 Z795 1),Z3578,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1439,Z4079,Z1439,Z1439⟩,(R u121 Z2098 121),Z2726⟩,⟨⟨Z965,Z3784,Z965,Z965⟩,⟨Z1573,Z4167,Z1573,Z1573⟩,(R u76 Z2259 76),Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2847,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,Z3792,Z976,Z976⟩,Z1586,(R u76 Z2264 76)⟩,⟨⟨(R u71 Z311 71),(R u57 Z3106 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z3918,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,Z2398⟩,⟨⟨(R u76 Z557 76),Z3378,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R Z1317 u122 122),Z3994,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1920 6),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z809 1),Z3591,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1454,Z4085,Z1454,Z1454⟩,(R u121 Z2107 121),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2889,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1006,Z3830,Z1006,Z1006⟩,(R u1 Z1653 1),Z2302⟩,⟨⟨(R u1 Z379 1),Z3204,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z3936,Z1163,Z1163⟩,Z1822,Z2424⟩,⟨⟨(R Z601 u5 5),Z3424,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),Z4012,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1967 7),Z2650⟩,⟨⟨Z856,Z3644,Z856,Z856⟩,⟨Z1490,Z4114,Z1490,Z1490⟩,(R Z2143 u58 58),Z2766⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u57 Z2926 57),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1051 u69 69),Z3868,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1701,Z2329⟩,⟨⟨Z440,(R (R Z3259 u125 125) u128 128),Z440,Z440⟩,⟨(R u57 Z1226 57),Z3956,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1847,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z642 6),Z3508,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1379,Z4047,Z1379,Z1379⟩,(R u71 Z2004 71),Z2666⟩,⟨⟨Z889,Z3708,Z889,Z889⟩,⟨(R u96 Z1519 96),Z4133,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2185,Z2791⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3041 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z3892,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,Z2362⟩,⟨⟨Z487,Z3325,Z487,Z487⟩,⟨Z1263,Z3974,Z1263,Z1263⟩,Z1883,Z2548⟩,⟨⟨(R u7 Z704 7),Z3560,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u96 Z1414 96),Z4066,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2067 57),(R Z2698 u115 115)⟩,⟨⟨Z926,Z3749,Z926,Z926⟩,⟨(R u96 Z1561 96),(R Z4156 u115 115),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2231,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2857 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z3806,Z986,Z986⟩,(R u96 Z1624 96),(R u112 (R u76 Z2268 76) 112)⟩,⟨⟨Z315,(R u57 Z3116 57),Z315,Z315⟩,⟨(R u7 Z1130 7),Z3922,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1795 u115 115),(R Z2406 u48 48)⟩,⟨⟨(R (R u76 Z575 76) u80 80),Z3385,(R (R u76 Z575 76) u80 80),(R (R u76 Z575 76) u80 80)⟩,⟨(R Z1321 u122 122),Z3998,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3598,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1465,Z4089,Z1465,Z1465⟩,Z2121,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z3839,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2307⟩,⟨⟨(R u1 Z386 1),(R (R Z3209 u122 122) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1193,Z3940,Z1193,Z1193⟩,Z1826,(R u112 Z2462 112)⟩,⟨⟨Z612,Z3445,Z612,Z612⟩,⟨Z1360,Z4033,Z1360,Z1360⟩,(R u7 Z1976 7),Z2654⟩,⟨⟨Z866,Z3653,Z866,Z866⟩,⟨(R Z1502 u32 32),Z4119,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2161,Z2776⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2936 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z3876,Z1057,Z1057⟩,Z1710,Z2337⟩,⟨⟨(R u76 Z450 76),(R u64 Z3265 64),(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1234 57),Z3960,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1851,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z653 6),Z3515,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1402 96),Z4052,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R Z2035 u48 48),Z2686⟩,⟨⟨Z896,Z3715,Z896,Z896⟩,⟨Z1525,Z4137,Z1525,Z1525⟩,(R Z2195 u59 59),Z2796⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3070 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z3899,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,(R u112 Z2367 112)⟩,⟨⟨(R Z496 u12 12),Z3333,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1272,Z3978,Z1272,Z1272⟩,Z1890,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3568,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 (R u76 Z1418 76) 96),(R Z4071 u115 115),(R u96 (R u76 Z1418 76) 96),(R u96 (R u76 Z1418 76) 96)⟩,(R u57 Z2076 57),Z2706⟩,⟨⟨(R Z948 u115 115),Z3763,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨(R u96 Z1565 96),Z4160,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2252,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,Z3816,Z996,Z996⟩,(R (R u96 (R Z1637 u80 80) 96) u128 128),Z2281⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),(R Z3928 u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,(R u112 Z2412 112)⟩,⟨⟨(R (R u76 Z579 76) u80 80),Z3403,(R (R u76 Z579 76) u80 80),(R (R u76 Z579 76) u80 80)⟩,⟨Z1330,(R Z4004 u115 115),Z1330,Z1330⟩,(R u70 Z1944 70),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z832 65),Z3610,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1477 u125 125),Z4106,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2128,Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2906 u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z3858,Z1034,Z1034⟩,(R u65 Z1681 65),Z2317⟩,⟨⟨(R u65 Z403 65),(R u64 Z3220 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u96 Z1200 96),Z3946,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1835,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z619,Z3479,Z619,Z619⟩,⟨Z1369,Z4038,Z1369,Z1369⟩,(R u71 Z1991 71),Z2658⟩,⟨⟨Z873,Z3661,Z873,Z873⟩,⟨(R u96 Z1510 96),Z4123,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2168 u122 122),Z2782⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2943 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z3881,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,(R Z2351 u48 48)⟩,⟨⟨Z457,(R u64 (R (R Z3288 u32 32) u48 48) 64),Z457,Z457⟩,⟨(R u121 Z1249 121),Z3966,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1866,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1406 96),(R Z4057 u115 115),(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2043,Z2690⟩,⟨⟨Z902,Z3721,Z902,Z902⟩,⟨Z1545,Z4148,Z1545,Z1545⟩,Z2218,Z2802⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3087,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z3906,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,Z2372⟩,⟨⟨(R u76 Z506 76),Z3341,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1283,Z3984,Z1283,Z1283⟩,(R Z1901 u69 69),Z2568⟩,⟨⟨(R u71 Z732 71),Z3574,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1428,Z4075,Z1428,Z1428⟩,(R u57 Z2083 57),Z2719⟩,⟨⟨Z953,Z3780,Z953,Z953⟩,⟨(R u96 Z1570 96),Z4164,(R u96 Z1570 96),(R u96 Z1570 96)⟩,(R u112 (R u76 Z2256 76) 112),Z2824⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z2873 64),Z35,Z35⟩,⟨Z1001,Z3824,Z1001,Z1001⟩,(R u1 Z1644 1),Z2297⟩,⟨⟨(R u1 Z370 1),(R u64 Z3172 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z3932,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1810,(R u112 Z2416 112)⟩,⟨⟨Z590,Z3413,Z590,Z590⟩,⟨(R Z1344 u59 59),Z4008,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1950 70),(R Z2620 u59 59)⟩,⟨⟨Z845,Z3627,Z845,Z845⟩,⟨Z1481,Z4110,Z1481,Z1481⟩,(R Z2138 u58 58),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2911 u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z3862,Z1041,Z1041⟩,Z1693,(R Z2325 u125 125)⟩,⟨⟨Z421,Z3255,Z421,Z421⟩,⟨Z1216,Z3950,Z1216,Z1216⟩,Z1841,(R (R u112 (R Z2486 u80 80) 112) u128 128)⟩,⟨⟨(R Z628 u69 69),Z3495,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1373,Z4043,Z1373,Z1373⟩,(R u71 Z1999 71),Z2662⟩,⟨⟨Z880,Z3670,Z880,Z880⟩,⟨Z1514,Z4128,Z1514,Z1514⟩,Z2175,Z2786⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3028 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1074 6),Z3887,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,(R u112 Z2358 112)⟩,⟨⟨Z466,Z3319,Z466,Z466⟩,⟨(R u121 Z1257 121),Z3970,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1876 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z686,Z3546,Z686,Z686⟩,⟨Z1410,Z4061,Z1410,Z1410⟩,(R u112 Z2051 112),(R Z2694 u115 115)⟩,⟨⟨Z913,Z3735,Z913,Z913⟩,⟨Z1550,Z4152,Z1550,Z1550⟩,Z2222,Z2806⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3101 u122 122) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1113 7),Z3910,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2393⟩,⟨⟨Z516,Z3372,Z516,Z516⟩,⟨(R Z1294 u58 58),Z3988,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,Z2577⟩,⟨⟨(R u1 Z798 1),Z3579,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1450,Z4080,Z1450,Z1450⟩,(R u121 Z2100 121),Z2729⟩,⟨⟨Z972,Z3786,Z972,Z972⟩,Z1575,(R u112 Z2260 112),Z2836⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462271 ok2462271)
