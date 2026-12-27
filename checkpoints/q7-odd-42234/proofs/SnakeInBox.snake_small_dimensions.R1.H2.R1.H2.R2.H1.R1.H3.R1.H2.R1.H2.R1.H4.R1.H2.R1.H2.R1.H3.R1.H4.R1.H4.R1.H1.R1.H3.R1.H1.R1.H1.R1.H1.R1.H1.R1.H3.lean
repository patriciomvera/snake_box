import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 69826438291503) (lf 548883) (lf 548883)) (node (lf 8560081976655523119240) (lf 102264782405656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869298094524989600) (lf 122610379350227)) (node (node (lf 1677910035) (lf 16980476092) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715651750) (lf 136352327729216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035945575865450695) (lf 69825364418639)) (node (node (lf 4093878293) (lf 3522841) (lf 4093878293) (lf 4093878293)) (node (lf 8120705081) (lf 2080894) (lf 8120705081) (lf 8120705081)) (lf 8707854109071898132676) (lf 55531981545509)) (node (node (lf 12013854883) (lf 3359063) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 121510599237781) (lf 128108474212521))) (node (node (node (lf 147339658756124) (lf 1007699) (lf 147339658756124) (lf 147339658756124)) (node (lf 102815948431523) (lf 105564391079976) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 53332555817045)) (node (node (lf 117658348609682) (lf 140203706269886) (lf 117658348609682) (lf 117658348609682)) (node (lf 3557187603) (lf 123159530176596) (lf 3557187603) (lf 3557187603)) (lf 119310502109321) (lf 140202699579599)) (node (node (lf 2080595991) (lf 3522857) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 14966972615) (lf 1044961022799544484)) (node (node (lf 99517413499043) (lf 3375461) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 122610110882003) (lf 109412288176133265261609002))) (node (node (node (lf 12013707411) (lf 17114783975) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 101715094446217) (lf 3227907) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464594523139899412) (lf 139652339056726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113813212455107) (lf 123710025113761)) (node (node (lf 35736342749209) (lf 3359035) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559979) (lf 1728595) (lf 131407277777063)) (node (node (lf 56628003282983) (lf 3285391) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 136903762043093) (lf 1071986469458493610))) (node (node (node (lf 10182836931263069331474) (lf 8389615723) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 9298167940976811344028)) (node (node (lf 10404368998033204142098) (lf 3293453) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825524759) (lf 128658162139236) (lf 3825524759) (lf 3825524759)) (lf 5167996997) (lf 6913024067)) (node (node (lf 1008911880453079196) (lf 3408201) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723839311931) (lf 14430134419) (lf 57731273498665)) (node (node (lf 89464347790445215167578120) (lf 3506553) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96716463925156082222497824) (lf 136904298930329) (lf 139104127639725)))) (node (node (node (node (lf 1597603) (lf 131407411994831) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 121510733439131)) (node (node (lf 5838675991) (lf 2089087) (lf 5838675991) (lf 5838675991)) (node (lf 97318524526761) (lf 117661166649416) (lf 97318524526761) (lf 97318524526761)) (lf 12101532526851584983048) (lf 140202833862875)) (node (node (lf 10537361557) (lf 3178785) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 5302214727) (lf 13134568226422340206628)) (node (node (lf 1351717) (lf 3490135) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 8117540287063797563540) (lf 1049465172316979368))) (node (node (node (lf 13691617436) (lf 679987) (lf 13691617436) (lf 13691617436)) (node (lf 129204361715875) (lf 119858042454056) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 51133398294605)) (node (node (lf 10330428900450345598984) (lf 8523849793) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 1736788) (lf 3959840803) (lf 3959840803)) (lf 7969930299079227113608) (lf 9371954918371161194654)) (node (node (lf 10805829787) (lf 3375413) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 1712209) (lf 57731273482311)) (node (node (lf 125905692598437) (lf 3506533) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 135804250415255) (lf 109412288176132714901618730))) (node (node (node (lf 14161207443) (lf 2039929) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 125356405981236) (lf 15906218155) (lf 15906218155)) (lf 954875284611965122) (lf 121510733455517)) (node (node (lf 119307817394313) (lf 3416479) (lf 119307817394313) (lf 119307817394313)) (node (lf 103915996995749) (lf 128657491050586) (lf 103915996995749) (lf 103915996995749)) (lf 129206375243971) (lf 1013431976714764496)) (node (node (lf 10625612834976808796184) (lf 3178813) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 103916399583387) (lf 5704933395) (lf 135805726941383)) (node (node (lf 6912598055) (lf 3359091) (lf 6912598055) (lf 6912598055)) (lf 140200551866543) (lf 123709622509721) (lf 68726792478821))) (node (node (node (lf 117108525670547) (lf 8523833435) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 1523770) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 1826911)) (node (node (lf 120407060603027) (lf 3244303) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103820838) (lf 139653278580836) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 7315497029) (lf 106993846205060452603936802)) (node (node (lf 2885984291) (lf 3195211) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 1744981) (lf 66527500738633)) (node (node (lf 101716168335525) (lf 3375485) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389105) (lf 9150593986187843240088) (lf 1135037413930598572)))) (node (node (node (node (lf 145138219417609) (lf 140203773452495) (lf 145138219417609) (lf 145138219417609)) (node (lf 58827026554915) (lf 126454038577176) (lf 58827026554915) (lf 58827026554915)) (lf 14161584323) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 69826438225983) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318457409704) (lf 126457259802696) (lf 97318457409704) (lf 97318457409704)) (lf 128106595147973) (lf 123710025162911)) (node (node (lf 12684894365) (lf 3522851) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 7449862223) (lf 130307497681093)) (node (node (lf 29140078370853) (lf 3440987) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 990910679573102740) (lf 1925227))) (node (node (node (lf 1695903) (lf 2023603) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 128654135607336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 68725718605853)) (node (node (lf 119307280507029) (lf 8389599329) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 119861129461846) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443753096) (lf 1843297)) (node (node (lf 10671579287) (lf 3506485) (lf 10671579287) (lf 10671579287)) (lf 1116998273120665752) (lf 114912858317001) (lf 13208364209916567371814)) (node (node (lf 1026915284316102818) (lf 3424615) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4228341791) (lf 9076798002144061571270) (lf 130307900334251))) (node (node (node (lf 1220629) (lf 136905775325369) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 1026937276964864197) (lf 139103322218709)) (node (node (lf 7969822186296669536392) (lf 3547567) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (lf 129207314800843) (lf 1013431976446263456)) (node (node (lf 123705863954585) (lf 3547567) (lf 123705863954585) (lf 123705863954585)) (lf 102816351084699) (lf 6107586627) (lf 9076870068535266394278)) (node (node (lf 127005338443943) (lf 3506547) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689374) (lf 123709622493385) (lf 68726792478765))) (node (node (node (lf 117110136316053) (lf 8255135803) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 116561118134336) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 53332690034719)) (node (node (lf 120409073901723) (lf 3490067) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149972701069334) (lf 138553901154406) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14832738507) (lf 15369789603)) (node (node (lf 6644097059) (lf 3211601) (lf 6644097059) (lf 6644097059)) (lf 68723839311925) (lf 1531270608053633044) (lf 136904835916005)) (node (node (lf 101716168335497) (lf 3473789) (lf 101716168335497) (lf 101716168335497)) (lf 106115557171361) (lf 52233044189211) (lf 1135037413527748780)))) (node (node (node (node (lf 11275534473) (lf 1076488969238724782) (lf 11275534473) (lf 11275534473)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 999920078253801626)) (node (node (lf 86871620378770) (lf 140203773386943) (lf 86871620378770) (lf 86871620378770)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (lf 128107668906183) (lf 140202699612375)) (node (node (lf 14832607389) (lf 3227943) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 16040730831) (lf 128108474179749)) (node (node (lf 10773348923201055662114) (lf 3440993) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298023808194401697964) (lf 1540282755446358038) (lf 59930565173291))) (node (node (node (lf 1812127763) (lf 135255098540210) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 139649252048936) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 68725718556749)) (node (node (lf 119309428007063) (lf 3162371) (lf 119309428007063) (lf 119309428007063)) (node (lf 29140480991253) (lf 128657222615126) (lf 29140480991253) (lf 29140480991253)) (lf 58829979639883) (lf 12986944728738600452128)) (node (node (lf 14966579351) (lf 3424567) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665770) (lf 1008921229322191048) (lf 131407277777123)) (node (node (lf 1368103) (lf 3359083) (lf 1368103) (lf 1368103)) (lf 8523341871) (lf 9076798002144061472918) (lf 131407411765419))) (node (node (node (lf 29139004497941) (lf 136905708208312) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (lf 47834058006599) (lf 139103053717709)) (node (node (lf 50031738724379) (lf 3227913) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 136354475212896) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398221003) (lf 7181475939)) (node (node (lf 123708011454621) (lf 3162439) (lf 123708011454621) (lf 123708011454621)) (lf 846779546229620890) (lf 14295916739) (lf 9076870067985174806694)) (node (node (lf 126455515512999) (lf 3408249) (lf 126455515512999) (lf 126455515512999)) (lf 1581121) (lf 119311307448473) (lf 139104127639781))) (node (node (node (lf 954862087250813074) (lf 8389369917) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040452267) (lf 125357211287616) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 69825364451415)) (node (node (lf 981886983952629915) (lf 3375385) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639449) (lf 138554169589866) (lf 3825639449) (lf 3825639449)) (lf 15906513101) (lf 15772442819)) (node (node (lf 11476967587) (lf 3424597) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 119311307530389) (lf 136904835915945)) (node (node (lf 128105521160357) (lf 3441023) (lf 128105521160357) (lf 128105521160357)) (lf 869299194305118384) (lf 104576584825608357357961242) (lf 61030076833839))))) (node (node (node (node (node (lf 141841429446674) (lf 13503584176538449985582) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118005452542083208) (lf 105563317338136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 122610379350219)) (node (node (lf 47830433718291) (lf 16980345020) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 138551351017536) (lf 1450033) (lf 1450033)) (lf 1035945575865442498) (lf 69825364418591)) (node (node (lf 6241361941) (lf 3162395) (lf 6241361941) (lf 6241361941)) (node (lf 3825541145) (lf 138555109113976) (lf 3825541145) (lf 3825541145)) (lf 1695823) (lf 59930430971941)) (node (node (lf 12013887651) (lf 3408215) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 119311307415701) (lf 136904835670185))) (node (node (node (lf 1417373) (lf 1007667) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 109962437656616) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 53332555817037)) (node (node (lf 1253401) (lf 1148553160883421374) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 125358553464916) (lf 483379) (lf 483379)) (lf 128106595131529) (lf 140202699579551)) (node (node (lf 4228112411) (lf 3195179) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 16040714439) (lf 1062975421309026468)) (node (node (lf 125905692565667) (lf 3391845) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 119311441748167) (lf 109411845445267746617638954))) (node (node (node (lf 14161191059) (lf 17114783959) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 123709890977949)) (node (node (lf 119307280490633) (lf 3260675) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608667668) (lf 123159932829786) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 123709890961617)) (node (node (lf 53330676293663) (lf 3391803) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 5839167571) (lf 135805324288199)) (node (node (lf 6912548903) (lf 3309935) (lf 6912548903) (lf 6912548903)) (lf 140200686117051) (lf 119311441764505) (lf 1062978719843958954))) (node (node (node (lf 99516071190675) (lf 8389615707) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 9298167940976811278492)) (node (node (lf 102815008792731) (lf 3326221) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228276247) (lf 1867876) (lf 4228276247) (lf 4228276247)) (lf 5436448837) (lf 6913024035)) (node (node (lf 1008911880453062808) (lf 3457353) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 33539064504365) (lf 14698569923) (lf 66527500755017)) (node (node (lf 89464347826474012186542088) (lf 3539321) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421881) (lf 136903761928345) (lf 139104127590605)))) (node (node (node (node (lf 13020446866) (lf 131407411994799) (lf 13020446866) (lf 13020446866)) (node (lf 25841543503907) (lf 119856968712216) (lf 25841543503907) (lf 25841543503907)) (lf 97322144410151951708749891) (lf 121510733373595)) (node (node (lf 5838659603) (lf 8523735135) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783085) (lf 119860189937736) (lf 106114751783085) (lf 106114751783085)) (lf 12101532530700077023240) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3211553) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 6375989323) (lf 13134550210374361710628)) (node (node (lf 29139809902627) (lf 3539287) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 990910679573217428) (lf 9150634525732254580904))) (node (node (node (lf 647199) (lf 1666398938913718322) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 123156577386536) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 68725718605909)) (node (node (lf 10330428900450345582600) (lf 8523817057) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550840499) (lf 136353669906516) (lf 12550840499) (lf 12550840499)) (lf 8560226109437932765320) (lf 9371954918371161129118)) (node (node (lf 10805829783) (lf 3391797) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 53331750412361) (lf 57731273252903)) (node (node (lf 125906229469349) (lf 3539301) (lf 125906229469349) (lf 125906229469349)) (lf 4362592287) (lf 122609976631495) (lf 131407546245347))) (node (node (node (lf 12013756563) (lf 206716307046456) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 1026932878649893058) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995733) (lf 1785946) (lf 103915996995733) (lf 103915996995733)) (lf 129207314784459) (lf 8302034753247350751392)) (node (node (lf 106113677910173) (lf 3244351) (lf 106113677910173) (lf 106113677910173)) (lf 105015911276715) (lf 6107619411) (lf 131407143297191)) (node (node (lf 10847144907794660253730) (lf 3391859) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200551866527) (lf 136903762043081) (lf 59930565189709))) (node (node (node (lf 117110136283283) (lf 8523833403) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 138550948364346) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 53332690034775)) (node (node (lf 120409073885339) (lf 3260687) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973103820822) (lf 128658296356966) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 7315628109) (lf 15504023779)) (node (node (lf 6644080675) (lf 3244363) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 46734814781461) (lf 66527500738601)) (node (node (lf 92919941079177) (lf 3391869) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389089) (lf 9150593986187843141784) (lf 1067481769849749676)))) (node (node (node (node (lf 145140366901257) (lf 140203773452463) (lf 145140366901257) (lf 145140366901257)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 120410684874907)) (node (node (lf 118207768879251) (lf 14093884496544365527102) (lf 118207768879251) (lf 118207768879251)) (node (lf 105564995961004) (lf 128656283091016) (lf 105564995961004) (lf 105564995961004)) (lf 110514274869385) (lf 140202833862863)) (node (node (lf 14832378013) (lf 3178789) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14027448523) (lf 130307497681061)) (node (node (lf 55528357437477) (lf 3342685) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 1761367) (lf 61030211084387))) (node (node (node (lf 1695919) (lf 1859795) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 1376296) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953940561512800755778) (lf 53332555767885)) (node (node (lf 101715631349911) (lf 8389599297) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824083) (lf 123159664394326) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 6510338129)) (node (node (lf 12819095707) (lf 3522869) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 123709085573325) (lf 108202919607636519910162470)) (node (node (lf 1026919682362613922) (lf 3457383) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8523341883) (lf 8191327264458147414166) (lf 130307900137643))) (node (node (node (lf 29138736029715) (lf 136904835801273) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 123709890928797)) (node (node (lf 7969822190145161576584) (lf 3383707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 1013430876934635680)) (node (node (lf 123708011454623) (lf 3457347) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844221098) (lf 6107586579) (lf 8781695141208057757862)) (node (node (lf 127005338427555) (lf 3539315) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751483038) (lf 136904298930389) (lf 68726792429645))) (node (node (node (lf 117110136348821) (lf 2072701) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 117660629778496) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 69825498701911)) (node (node (lf 120409073868947) (lf 3178773) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 15772475619)) (node (node (lf 6644129827) (lf 3342673) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 1531274456545656852) (lf 128108608659657)) (node (node (lf 128105521160359) (lf 3359103) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 51133398278171) (lf 1957999)))) (node (node (node (node (lf 13423018121) (lf 1144045712696787118) (lf 13423018121) (lf 13423018121)) (node (lf 96218878664867) (lf 139648178307096) (lf 96218878664867) (lf 96218878664867)) (lf 14161633475) (lf 990912328639266970)) (node (node (lf 963857191877664914) (lf 140204243271902) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 434227) (lf 139651399532616) (lf 434227) (lf 434227)) (lf 119311039013061) (lf 122610245099679)) (node (node (lf 8117414157133615939732) (lf 3375401) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 13893198023) (lf 130307497435301)) (node (node (lf 95119098552483) (lf 3490145) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 1540278906820018198) (lf 61030076801067))) (node (node (node (lf 82814444134824463330082835) (lf 17114800375) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 105181121531399715726917660)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782372) (lf 1753174) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 123710025212113)) (node (node (lf 14966841503) (lf 3473719) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665754) (lf 114912791199944) (lf 128108608643271)) (node (node (lf 2751782947) (lf 3391851) (lf 2751782947) (lf 2751782947)) (lf 8523341855) (lf 9076798001593970114710) (lf 129207851638955))) (node (node (node (lf 46731190542357) (lf 1121531562716496056) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 116560715481146) (lf 3288719403) (lf 3288719403)) (lf 56630151028807) (lf 139103053717661)) (node (node (lf 50031738740763) (lf 3178765) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 138553498501216) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053962173398212802) (lf 6778806339)) (node (node (lf 123708011454617) (lf 3211591) (lf 123708011454617) (lf 123708011454617)) (lf 855786745484361882) (lf 14295916691) (lf 1908841)) (node (node (lf 126455515504802) (lf 3424633) (lf 126455515504802) (lf 126455515504802)) (lf 35738356260913) (lf 136903762026649) (lf 130307900350669))) (node (node (node (lf 954862087519248530) (lf 14020088513050138345532) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (lf 963883583378350274) (lf 52232909938719)) (node (node (lf 1286173) (lf 3408153) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 139653681234026) (lf 8120639541) (lf 8120639541)) (lf 14832738501) (lf 15772442787)) (node (node (lf 12013838499) (lf 3473749) (lf 12013838499) (lf 12013838499)) (lf 106115557187741) (lf 121510330785989) (lf 128108608430249)) (node (node (lf 128104984289417) (lf 3473791) (lf 128104984289417) (lf 128104984289417)) (lf 869299194305118368) (lf 104576584825608357357895706) (lf 69826438324303))))) (node (node (node (node (node (lf 1335443) (lf 13503584176538181550126) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123400) (lf 109961363914776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 122610379350171)) (node (node (lf 2080579607) (lf 139104060407996) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 139650862661696) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 123710025195735)) (node (node (lf 6241624093) (lf 3277083) (lf 6241624093) (lf 6241624093)) (node (lf 8120639529) (lf 139654620758136) (lf 8120639529) (lf 8120639529)) (lf 5436465227) (lf 57731139018789)) (node (node (lf 15235113123) (lf 3424599) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 121510330671253) (lf 1117020816129425608))) (node (node (node (lf 1679517) (lf 811091) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 116559507521576) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 68725987057755)) (node (node (lf 10330428900450345598996) (lf 8523849849) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417827) (lf 126458065109076) (lf 417827) (lf 417827)) (lf 128107668971721) (lf 9371954918371161194702)) (node (node (lf 4228112407) (lf 3244331) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 16040845519) (lf 1062977070777794724)) (node (node (lf 125906229436579) (lf 3424613) (lf 125906229436579) (lf 125906229436579)) (lf 4362592315) (lf 122610110881991) (lf 109412288176133265261412394))) (node (node (node (lf 10403111059) (lf 16577781975) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 119309428007061) (lf 3326211) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740197) (lf 125358956118106) (lf 101716973740197) (lf 101716973740197)) (lf 129206509478091) (lf 123709890961569)) (node (node (lf 35736342732825) (lf 3440955) (lf 35736342732825) (lf 35736342732825)) (lf 103916399648939) (lf 6107603027) (lf 135805324288167)) (node (node (lf 3154436131) (lf 3342703) (lf 3154436131) (lf 3154436131)) (lf 140200686117039) (lf 123709622509769) (lf 1071985919098699946))) (node (node (node (lf 117108257235091) (lf 8389615675) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (lf 12027736546106405347394) (lf 9298154428528259072156)) (node (node (lf 120407194837147) (lf 3162383) (lf 120407194837147) (lf 120407194837147)) (node (lf 3422871575) (lf 136354743648356) (lf 3422871575) (lf 3422871575)) (lf 6241787981) (lf 7181459523)) (node (node (lf 1335331) (lf 3490121) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 14698569875) (lf 66527500754985)) (node (node (lf 89464347826477860678582280) (lf 3187075) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421873) (lf 9150593986187843240136) (lf 139104127590573)))) (node (node (node (node (lf 1122313) (lf 140203773485263) (lf 1122313) (lf 1122313)) (node (lf 58826892337187) (lf 123155503644696) (lf 58826892337187) (lf 58826892337187)) (lf 13356277955) (lf 122610245066955)) (node (node (lf 5838725143) (lf 8523735103) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 123158724870216) (lf 106114751783081) (lf 106114751783081)) (lf 12101532530700077006856) (lf 123710025162959)) (node (node (lf 14832345243) (lf 3277089) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 6375989319) (lf 13134568226422339960868)) (node (node (lf 55528088969251) (lf 3359067) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 972894631594852500) (lf 1117020816129196200))) (node (node (node (lf 148439304618014) (lf 2023651) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 51133398294557)) (node (node (lf 88520954929301) (lf 8523817025) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170915) (lf 138552693194836) (lf 12148170915) (lf 12148170915)) (lf 8560262138234951729288) (lf 9371954918370892693662)) (node (node (lf 12819112095) (lf 3424565) (lf 12819112095) (lf 12819112095)) (lf 864792845361676440) (lf 1513254010252525640) (lf 56631493189671)) (node (node (lf 125906229502117) (lf 3359079) (lf 125906229502117) (lf 125906229502117)) (lf 8523358271) (lf 122609976533143) (lf 131407546245323))) (node (node (node (lf 14161240211) (lf 136905775456473) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 1026937276696404162) (lf 139103053766813)) (node (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517816152213) (lf 138553095848026) (lf 99517816152213) (lf 99517816152213)) (lf 120410416439491) (lf 1013431976714764448)) (node (node (lf 123705863954589) (lf 3350935) (lf 123705863954589) (lf 123705863954589)) (lf 105015911276699) (lf 5839151171) (lf 135805189808295)) (node (node (lf 96218610196643) (lf 3424627) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299262110) (lf 119311441666201) (lf 59930565189677))) (node (node (node (lf 99516339658901) (lf 8255266907) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 53332690034767)) (node (node (lf 102815008776339) (lf 3293455) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396146674166186006) (lf 1884262) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14027432139) (lf 15772459235)) (node (node (lf 2886000675) (lf 3342667) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 1531274456545771588) (lf 57731139051561)) (node (node (lf 128104447402149) (lf 3416479) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 9150593986187708924056) (lf 1135037413930401964)))) (node (node (node (node (lf 145140367032329) (lf 1144045712696983758) (lf 145140367032329) (lf 145140367032329)) (node (lf 58827831861283) (lf 1245208) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 999920078253867210)) (node (node (lf 118208171548823) (lf 140204310388927) (lf 118208171548823) (lf 118208171548823)) (node (lf 105564995961000) (lf 1638472) (lf 105564995961000) (lf 105564995961000)) (lf 119311039013063) (lf 140202833862815)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 14027448519) (lf 130307766132933)) (node (node (lf 55528894308389) (lf 3318163) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 47834326425623) (lf 61030211084363))) (node (node (node (lf 13825851550) (lf 1859763) (lf 13825851550) (lf 13825851550)) (node (lf 1053944579064422562) (lf 136350717116456) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 112713432342723) (lf 68725987057749)) (node (node (lf 119307817394327) (lf 8389402689) (lf 119307817394327) (lf 119307817394327)) (node (lf 837768498751226002) (lf 125358687682646) (lf 837768498751226002) (lf 837768498751226002)) (lf 50033081294923) (lf 6510321745)) (node (node (lf 14966579355) (lf 3359031) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 123709085573321) (lf 13208337187768711561254)) (node (node (lf 1026919682631049378) (lf 3506535) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823216705583) (lf 9076798002144061571222) (lf 131407411962059))) (node (node (node (lf 46730922074131) (lf 136905708339416) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 47833655337027) (lf 139103322218701)) (node (node (lf 7969822190145161560200) (lf 3178761) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163571364) (lf 128657893703776) (lf 846777897163571364) (lf 846777897163571364)) (lf 981897982156300482) (lf 1859683)) (node (node (lf 106113677893785) (lf 3195205) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844221082) (lf 14430150867) (lf 9076843046387410583718)) (node (node (lf 95668787273890) (lf 3252619) (lf 95668787273890) (lf 95668787273890)) (lf 1144019871287591070) (lf 123709622493337) (lf 68726792429613))) (node (node (node (lf 810733705035423890) (lf 8389501021) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 3195157) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543157) (lf 1917034) (lf 4362543157) (lf 4362543157)) (lf 14027432133) (lf 15504007363)) (node (node (lf 87650737709102135901454371) (lf 3375445) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714830349899919622172) (lf 121510599237843) (lf 128108608659625)) (node (node (lf 97318121808009) (lf 3383707) (lf 97318121808009) (lf 97318121808009)) (lf 106115288670369) (lf 51133398212635) (lf 69826438324327)))) (node (node (node (node (lf 13423149193) (lf 1144045712428351662) (lf 13423149193) (lf 13423149193)) (node (lf 102816082665643) (lf 98967321215016) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 999919527894007962)) (node (node (lf 117657945956498) (lf 140204243271870) (lf 117657945956498) (lf 117657945956498)) (node (lf 3959857203) (lf 117661971955796) (lf 3959857203) (lf 3959857203)) (lf 128107132035269) (lf 140202699612367)) (node (node (lf 1302559) (lf 3408169) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 14966972619) (lf 1062977070778040516)) (node (node (lf 99517145063587) (lf 3514795) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 1540282755446259734) (lf 61030076604459))) (node (node (node (lf 10134659219) (lf 16712130791) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 101715631349909) (lf 3195139) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608782356) (lf 136353804124246) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175256455500821782594) (lf 123710025212065)) (node (node (lf 8191210140627843104918) (lf 3506487) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178115550791936065562) (lf 123159329751244) (lf 135805726957799)) (node (node (lf 56627600613411) (lf 3457387) (lf 56627600613411) (lf 56627600613411)) (lf 96114251527134608856825886) (lf 123709622509781) (lf 1071986469458690250))) (node (node (node (lf 46732801155093) (lf 136904768684216) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 117660227125306) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 9298167940976811344076)) (node (node (lf 50031738707987) (lf 3195149) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 139653010145376) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679437) (lf 6778806307)) (node (node (lf 864779649745649816) (lf 3342663) (lf 864779649745649816) (lf 864779649745649816)) (lf 1548349) (lf 14698602707) (lf 66527500755045)) (node (node (lf 1384489) (lf 3449251) (lf 1384489) (lf 1384489)) (lf 35738356162593) (lf 136904298930377) (lf 130307900350637))) (node (node (node (lf 954862087519273109) (lf 139104127525053) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040452263) (lf 128655746220096) (lf 16040452263) (lf 16040452263)) (lf 1035941177416278210) (lf 69825364451407)) (node (node (lf 2214830107) (lf 3424537) (lf 2214830107) (lf 2214830107)) (node (lf 4362543145) (lf 2031736) (lf 4362543145) (lf 4362543145)) (lf 15906480325) (lf 8634112179769926238370)) (node (node (lf 15235063971) (lf 3490133) (lf 15235063971) (lf 15235063971)) (lf 139101174472891) (lf 121510330785941) (lf 136904835899593)) (node (node (lf 6789194545579406164104) (lf 92369177608216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305052832) (lf 104576584816600607743361050) (lf 69826438324271))))) (node (node (node (node (node (lf 1597587) (lf 140203773485287) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034107016) (lf 116558433779736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 121510733439179)) (node (node (lf 47830836387863) (lf 139104060407996) (lf 47830836387863) (lf 47830836387863)) (node (lf 1369129474381430828) (lf 116561655005256) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 40136939708425) (lf 123710025195727)) (node (node (lf 10805813403) (lf 3408159) (lf 10805813403) (lf 10805813403)) (node (lf 8120639513) (lf 139654889193596) (lf 8120639513) (lf 8120639513)) (lf 5436465223) (lf 13134568226422340206660)) (node (node (lf 8338730055520019054755) (lf 3473751) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 990910679573217476) (lf 1117020816129425576))) (node (node (node (lf 1679533) (lf 811059) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 117659019165736) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 53332555816989)) (node (node (lf 10330428896601853558792) (lf 8523849825) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417811) (lf 128657088397396) (lf 417811) (lf 417811)) (lf 8560262142083443769540) (lf 8265145767599913156766)) (node (node (lf 86441664369572614550798358) (lf 3178801) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184553) (lf 8781650092566125297862) (lf 1892455)) (node (node (lf 99517413531813) (lf 3457381) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 135804653084887) (lf 109412288167125515646877738))) (node (node (node (lf 12013723795) (lf 1144050661371723990) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 123157382692916) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 139103053766869)) (node (node (lf 101715631349897) (lf 3350935) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973740181) (lf 126458467762266) (lf 101716973740181) (lf 101716973740181)) (lf 120410282221763) (lf 123709890896033)) (node (node (lf 53330676293657) (lf 3522875) (lf 53330676293657) (lf 53330676293657)) (lf 103916399648923) (lf 5704933443) (lf 128108608413863)) (node (node (lf 6912532515) (lf 3482023) (lf 6912532515) (lf 6912532515)) (lf 140200686117023) (lf 136904298930391) (lf 1941613))) (node (node (node (lf 99516339626131) (lf 8523833451) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 9298167940976408625308)) (node (node (lf 102814874558611) (lf 3211535) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228177943) (lf 138553766936676) (lf 4228177943) (lf 4228177943)) (lf 6241755205) (lf 7181459491)) (node (node (lf 2617548835) (lf 3162443) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 8043744303020015894674) (lf 57731273269289)) (node (node (lf 97318121824421) (lf 3219847) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 8265118743802991411352) (lf 1135037413930598604)))) (node (node (node (node (lf 40134926082057) (lf 140203773485231) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 122610245066907)) (node (node (lf 10256777031044749778962) (lf 8523604031) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 106114751766697) (lf 125357748158536) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 140202833862871)) (node (node (lf 10805813397) (lf 3424547) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 7449731143) (lf 128108474425541)) (node (node (lf 55528894275619) (lf 3391835) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 990909030104334484) (lf 1117020815994978472))) (node (node (node (lf 1433759) (lf 2023635) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 126455112319016) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 68725718605901)) (node (node (lf 101715094462613) (lf 8523620417) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443769480) (lf 9371950412022486253726)) (node (node (lf 14966595743) (lf 3473717) (lf 14966595743) (lf 14966595743)) (lf 1116994424494424216) (lf 1513262256791076940) (lf 13208364209916567371846)) (node (node (lf 810742502202319010) (lf 3408231) (lf 810742502202319010) (lf 810742502202319010)) (lf 4228341807) (lf 135804116066455) (lf 131407546245291))) (node (node (node (lf 7748434236364146507923) (lf 136905775456441) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 1474612) (lf 15906250925) (lf 15906250925)) (lf 1026937276964839618) (lf 123709890928845)) (node (node (lf 7969822190145161576596) (lf 3514795) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 139652607492186) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 1013431976714698912)) (node (node (lf 106113677910169) (lf 3522881) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 5839151123) (lf 9076870068535266394310)) (node (node (lf 127004935774371) (lf 3473779) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287689390) (lf 136903762043033) (lf 68726792478797))) (node (node (node (lf 117108525703317) (lf 8255266875) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 69825498701915)) (node (node (lf 120407194820755) (lf 3326223) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149973103722518) (lf 136354877866086) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 13758980293) (lf 15369789635)) (node (node (lf 3422871587) (lf 3178833) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 1531274456545771540) (lf 66527500509225)) (node (node (lf 128104984289447) (lf 3441021) (lf 128104984289447) (lf 128104984289447)) (lf 106115557171377) (lf 1794139) (lf 9298226494919463764140)))) (node (node (node (node (lf 110512261243017) (lf 1144045712696983726) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994520702001000833058) (lf 136349643374616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 999920078253867162)) (node (node (lf 118208171532435) (lf 140204310257855) (lf 118208171532435) (lf 118208171532435)) (node (lf 105564995944616) (lf 136352864600136) (lf 105564995944616) (lf 105564995944616)) (lf 128107132035271) (lf 122610245099727)) (node (node (lf 14832345237) (lf 3211559) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 14966989007) (lf 130307766132901)) (node (node (lf 55528894341157) (lf 3408225) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 1540282755446358086) (lf 61030211084331))) (node (node (node (lf 1812111379) (lf 1728691) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 101715094462601) (lf 8120967233) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 53332555735073)) (node (node (lf 12819095703) (lf 3408183) (lf 12819095703) (lf 12819095703)) (lf 33539064422427) (lf 123709085556937) (lf 13208364209916567142438)) (node (node (lf 1026919682631073957) (lf 3539303) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823216705567) (lf 9076770979996205891734) (lf 131407411962027))) (node (node (node (lf 46732801122323) (lf 136905708339384) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 105565599039546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56629748359235) (lf 139103322218653)) (node (node (lf 1269787) (lf 3211529) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 1835104) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053955576194228418) (lf 6913040483)) (node (node (lf 123705863938201) (lf 3342661) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 14698586323) (lf 9076870068535266164902)) (node (node (lf 126455112851618) (lf 3375481) (lf 126455112851618) (lf 126455112851618)) (lf 1144019321196232862) (lf 136903762026697) (lf 13429788191944845393964))) (node (node (node (lf 954848893111279762) (lf 8389500989) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 52232909938767)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639465) (lf 136355146301546) (lf 3825639465) (lf 3825639465)) (lf 14832771277) (lf 15504007331)) (node (node (lf 11208532131) (lf 3391829) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 119311307530437) (lf 136904835915977)) (node (node (lf 128104984289445) (lf 3408255) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 104576584825608357357961290) (lf 61030076833871)))) (node (node (node (node (lf 630829) (lf 1007715) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 1810525)) (node (node (lf 117658348617879) (lf 140204243140798) (lf 117658348617879) (lf 117658348617879)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (lf 128107668906181) (lf 140202699612319)) (node (node (lf 2214846487) (lf 3457321) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 16040714443) (lf 1062977070778040484)) (node (node (lf 125905424130211) (lf 3342691) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 12617996332616565440534) (lf 109412288176133265261609034))) (node (node (node (lf 10403094675) (lf 16712130775) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 123709890977997)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363446580124630417428) (lf 138552827412566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328513094859710530) (lf 123710025179297)) (node (node (lf 1318945) (lf 3522871) (lf 1318945) (lf 1318945)) (lf 105016045559987) (lf 123159329734856) (lf 131407277777095)) (node (node (lf 3154452519) (lf 3342701) (lf 3154452519) (lf 3154452519)) (lf 106115691405487) (lf 119311441764553) (lf 1071986469458690218))) (node (node (node (lf 46732801187861) (lf 8523849851) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 119859250413626) (lf 7449485359) (lf 7449485359)) (lf 47834057990211) (lf 8265136760400524181660)) (node (node (lf 10404224882845128286226) (lf 3244301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825623079) (lf 126459138850916) (lf 3825623079) (lf 3825623079)) (lf 5436448843) (lf 7181492323)) (node (node (lf 1008894837821505688) (lf 3375433) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738222026805) (lf 14430134467) (lf 57731273498697)) (node (node (lf 89464347826477860678582308) (lf 3473785) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4362592305) (lf 123709622395033) (lf 139104127639757))) (node (node (node (lf 1237015) (lf 16980476124) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 1572928) (lf 16040583343) (lf 16040583343)) (lf 1035945575462789314) (lf 69825364451359)) (node (node (lf 1946378261) (lf 3490073) (lf 1946378261) (lf 1946378261)) (node (lf 4362543129) (lf 2064508) (lf 4362543129) (lf 4362543129)) (lf 15906611405) (lf 1876069)) (node (node (lf 11476983971) (lf 3539285) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 121510599237829) (lf 136904835899561)) (node (node (lf 8560118009301034123428) (lf 98966247473176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194036617376) (lf 104576584825607806998102042) (lf 69826438291535))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212a58cc82b1632212a67bc641110533d635786ce99e7135c30e4bdb90862f6a678c86110f5253e37e883891a323444a74cef8fea1cba676c2a305d533ae22e873499d31a3c44d4ce78fea1cc2672c42d0e0d338e04483a505d533863838cdf8f8e21fa66ec5470a922cca66dc6d90f9610c438348f9926a27d447c4cd9907620e266bc86f054620aa243c59b090e029a45ec9e71179237646e802c99ab02242cd4cd385360baa02cc059057930a602e8c2899a30c3414e835f0575333e3f9889c91b7236c0104ccd8cd21b3a665c543199301742b74cc78ed210bc38348bb97e61c1a45cc8bb1171331622e859699872784467856e9983017415e4cbf885e32f638389a70ad930962ae8c249977083c10a85f90bee036465cc0dd196f12ec25b8b32996b2f8c384439b881e13bc22743998736008c1cc4cb38aae185a658c04701312fde1c88bf6995f13e427a871c995b32b432a87e310fd32b660f887f1102195c5fb4cab971a1352654c89b113e0f1c5d34ca789fe00a432b87ee994b13ec2244ca395a2171c55a4ca199422a342e38a889943172c2ee8ab2993f13ec2274c9d94662a543b38c7715d932466488ae2993332543f187e51931326e375872099332d4c0148c978722220a64ac87f11020e3c5a94c93861e003c0554c91952a1db45194c8f991e2a443b68a2e991f1d7c3b08a22991b04ac09b83fc96a719345a94c8b864a056c0694c89871a0b5a643c46f0e9d31de4088034925731dc4954c138b86304a5c3cb8710953216147820699070674640c1cd0405258e4e3896298ff09440144c7d8646216263dc32310ad31e6179885898ef27b448e4c7593ea26824c2c9dd130931ce5ae859698e327d44c04c6f864631b62e7885898d72edc4d045338a661402634c3931101319e22e872e98cb1bb441c4c638a8216ea630c58505b523be155837705a9231e01688c711dd317e1b3833a935b26b44fa895e98bb20d43df4c3b8aba30ea62dc40d08f931661c1888498af03cc1ad4c55871a220a490c8d11241314e4f989a098a32fcc5d94c4f888a1c72626c6d70e5d312e36b87349893268c48e4c478d423116408889a988711c43a7494984f600d21bac94906e9310618e8858987f27b44954c3d8ec6212a61dc6850b69268e4f689a291ff267447f4c39907e2eaa4edc64f0882161a465c8cb13b5240e4f28902986f1e0c5f24c358c3e0d744414c338d1e227a618c2ab06a930be1c18354985b0b4c3914c2b888e00a2614c5430ae1247e49781e3119b233448f4c27905624a44fa89c8984b1a5c611c4d10c39308621d8586983f1f940144c079086301a60ec77917f1306e32c887e93d727b44f54c198b82216a60bc5c110b130563ad8856982715542db4c118b962152607c779181b0c8442b4c0b965a24a2604c3c31649232646489ae980f15542de8c058d1e16d2601c69b0b7530061c1888097fb155c5fe4bff89a618725fec63d0c2d24ce468893297f7171c42a4bf9864e215a5fbc38f00512fd62b888cf919e25f25f9c571134f269c4e3897a97e30afc5f7c97d17db26744984beb92c22fa64f6897697cf20fc42b4be58642216a5f1cb77125d2f862e38bdf907e21525eec319035607fa4f9c9f513e52f6e34c85ba9233275448c494191a625025ecc47117892f5e3b8885492cb233c4b24bd58fb222025e9c5d710a92f4623185970a221cba5e7c893130a27744fc4bcd863a215a5e5c4710ea92f2636f882a978f152c33b84630b2d2f162aa85bf0b6d2f0e2e2868f0da12f065c3892a977f0e344404bbd853a0d9c15d4bbb85360bdc0e182bf0e6a2ee64948bb793ea26b25dac4fb00512ece217870a97631b5c3844baf9076178442c4bad90da15144154b8d89e22e325d5c5550b8216d25d4c7210e3e13f42244ba78a462e6a5d2c8131747148c01a4ba1845a1f125cfc1cf0ef21d525cec83d107126e64fa89b8973709fc01a4b999076226a5cbc1b9030d2e56113835a972713cc30d4b9183be26b44fa891a971f16640448a0c971b13cc43f4b8b843a0d5a5c4c3cb079200d25c3c9ed13b12e16046808b16fd2e0e1748731170324ec4d9c9c713652dfe0e381c9163b2c740014b7d83121c8a5bdc04710712de6079861696ef23344d34b7581120baa5b9c42f0ad92dc60e182e896df117450685e315192d765ae898096db13fc3de4b6b8f5e22025b4c355106222725b3c69f16cb1a7401a4b63919224ac15e4b6190821bcc41c4b5f919225dc2b74b5d91a625d25adc7230e3a1dfc0d74b318006065c5984b598c362d5e2b28b558ac6002a5a9c64b00512d461c38b28969f0e1c1c28028969b0ac45a5c2b300152d263df87c504aa2d1e2798028968b2ca44404b4381d62ca25a0c83b113d2cfe2658028967b203c473c80d0069237647388bf804222fc46e4b3b9176015c45cc8b900052ce637c84d30f852cde37c86fb00152cd602f8b3380062cc601088b913ca236a597c9e511712cb64fa893496572cac472496792ce2cae4f2896e96531f843ef8028964f134434e8614964b0aac1bb8354964711c42d84b21885e2a3258fc4cd083d2c7601688bd13ce239a58dc8e700592c664e489f513ad2c5e209840f0f792c56035858c962710fc2c64b11833a0b62587c0710b192c360d5872096170bec1808a3c96132bf4571875d15d9) (q (ReplayFast.packedGroup 6 0x216a4e6c29d0612065415d49c989a6107a4e3c5d713831df442d499f8f7a09243e2499d848a06ba4cacb170dda111c26a87bc931f064c5d8498d8ec2362a4c4c55f1add253641e8b9e804325340104003929a000a016c9950059237e4e088de9187270446148c193aa230248ac9d5122923664ea88d892d3279c4b4492393ce248a47ac9e711e923c64ee88f082eb27740ba495393da367a4a8c9ed131d250e4f6894291db27d4476494793ea2632471c95111c524464a8894692032544480403b933a00ea487c99d1311102e4e3840a9057274c415490793a220aa478c9cd105523b64e4882a91d7273c41546e9933e1ba2205c953081505d6487817491c724440ba4127920e049a01dc8f1007500b6476802c91bf23ac016402191c60082462c8df0041000e46280029187230c00148c19182000a71ac75b0eca28cc0d58763152a111439088330dde1bc4005806b0b1e20d416d81190e4a0954719c4ff00512e8637d8ba0997721bc65d4bad8db22eb268bc76d1a2d31ae36b8c6a997f1d7c65f49e580962792661c3131985350e2b28d429c131bb47044de9865637a26ecc32b1bb12eae3b98baa97f31dfc5fc4ddb8656376a617c2ab185d31d63b08c74973f1bdc5cf4de1848a37821e8c83f07a138c618e88ee9b930c646e44bd9908a2f626c4c4ef1b1138be3bf885a9c5b009c1d04e2b802e034a714c4d10c29389e26887c29c4b14c42544e2386fa33da5e4c15b0da5272e4f689cb1791388626886f310121ef270fc4d10a4d387617c8b749c3710343aa49bd938e26f270cc4710b8a129a70bc01701a9307641e8c1c98872114621492d93ba24b270ac8451071384e33c8a9e937727b44dd4e11820e0fea707c6731be53836420889c9c1720ec44e4e098fb61ef4277871c9c0f04341aa4e05826a0d52701c54b15393806112835291cb23940164dff849208c26fec841113d36de22e8db69867210c6194d3788ba34da6fdc26b04d20ba2470c021132a23826fcc54b0b2d37de3128a9e9beb20ec42b4df38536022417c82ed1a2616726f8c3f907f6093c27f8def822600a26f6c6d7154522f645e800298bb31741a9495593ce25526f5c37d110137a63c18de78bc621726f2c78310ad37663c18dd89bc700fc084807a9bc305e40da4ddf802e032a6eec18102fe0d4a6edc0170bc6034a6ecc5e310b5375e12283529bab1d540dc82ec9ba714dc3654b2b965600b26e8c22d06a5373e41785b29b9b0aac1a94dcb907e216a6e4c1ab11dd371e23485b09b8b1a644514dc38aba20e2690c83f1a413706094810702bd36fe0a980f1027936de6db872e9b7b1dfc42b4d218f0634826ddc4cf083d36e62a58a9e9b6f20942cd4d2d88861c723f4c35b06a6042c5a447e78fce009c3f449e5809a34b24acc9e512b136d615183b3067536ce01280230fd536c62ab8647110632cc6d7c61504aa042c6d6cb8d00512eae375846f0ea90f4609b813b17550f3e1e8802f079d36ae13c82309b53196c32c80289b4f195432b80289b4b009401383969b470b6416a811500ed32fe36b8cbe9b430bf415183a505d132f62a28cbc9b3f272c4154b838dbe2e0a6cec19f0e3d2fae5f584889b37070c6be872e9b330f2444e4d9784f607525b9c54516e536562aa85c10b152eb62178bad0e0e2ddc4e74d8b832a362c63a4d93826e16ea6c8c007001235926c7c6170c32106c26b4d8d8dae1b645754d0f8216186a66bccd71a1e341a624cc4903c523964f288e49b172f8c15d4d89881e135a635c72f18d61c1a6c3c82b1a1e165a6c2c29d0575360e2b689a70e15360603f859a9aff359c2cb4d7d97020ba26bdc83b10a935e63038838930325d404489f51302166a4bcc9dd12f126964ee89a491fb277447e4d458b7e35126bbc6df0fea34726bac06b05ad24fe4a8893e9ae71eec1ad4d71809603d26b7c845000e11dc04c85ba9adb0c941fb4d45908a35126b5c45d1ad3165c3978d679366261a6b2c2b51071358e3b887509ac3210c2d84d5f855e20e26aec5550b61340e1c68d0297db1bac0d587750e4125f64be8bed05792e1e421889a92ef2e1c4bb4d5b81120bfc68383ad1a260baa2b3c0050012159a6accb2d12e9355e1ae88809aab1b6438442e785ce1cda6a9c2eb170a0ba2474c8e9005935460448d4f88ba166a6a6c8411135352e42983fe9a93152c3358d069a8f346c175499b933a266a6a2c5551645350e00380f319e5350641b84d316720d4430e4d3f908616d269ec54b1a0d2cbe0018b2f1211305e41f8c169a7720743de4d3980e2035269bc6df0e5d34d614d82ba9a670e8c44e4d2f80a234ba667c7310746333a698c06b05b534be210858c9a5b344441c4c75832a2ec249acc75126934ae3db835a9a531dc440e4d278f8e1c1a692cbb712e9348e23887770b9612ba690c5cb10b5347e02e82be9a3b070c39848c9838620ac39888c91395346e4fc893993ba24e268cc9f9136327744d84d17832a0aec5f18bb299870174661884a9a2b1bcc3de4d139312267449e4d11800a001c37e4d0f930627b44e54d0d8a861174217859716ba15b2685c419082612aa639cc7319f5342663889d69a0f02242cc4d0592ea234e04488d31302166267eccfd0579340e1c183cc9a03187c3674cff8a8615b267ecc711251314e629870899f7150c2b74cf993b2) (ReplayFast.packedGroup 6 0x16442c586d30d9a20bc28b84f510aa127429d4fad8a8628927d5c5130a753ea612a83969f4f36542c6864f1f4b1244206844a9f47155c31e858a97af20f45eb4fa19f1e2aa27cfc6cd0da6145c29d4cad97de15c264bccad0cae325a7cec5d310b13e4e74b86571f253e6e5bb88ea983f1f8c60f4f998ca23e5e2aa858a9f2b111c29d4f939d2e2d141c78da69f23151414e805701ba00ea7c7c65111053e3646a80129f17190434286cc9f1300844b94f338bfe17dc06e80d90c522cca768c29d06ca3cca59dc29d1da23bc415f8b3b11b53e1e00186e89e871bac7a14f8582a60ff27c1c5d10c7a155c79c4b238b8a2c8a7c0c72f104a165a7bfc1c31cfd06f637181bd0e613df62078f7b89de112a7bccf470b1d3dde46c88c49eeb11547b14f71888a3dc27b9c0510b1d3dc62aa85bf0b0d3dbe375878c84bb09740f24f6d8aae191c2c549c18bc627027b5c71f0e461df42244f69861e33027b3c0510a8216327b2c4450b193d8e2a685969ec331c44af4f5f8b821dc46e54f5d8b9e372a7adc5430b2d273e2f189ce9eb3172c5914f578a2a14f27aace570c353d4e00e80d49ea3175c79c490d921a18527a7c7231e9b26743e14f4b95ee1b645724f498df620e2486c1350c35237e0a488df12193d1e084803f00e93d16084858e9e871dcc6214f418fb222121dbc7d90e45016614e836500b10ed61db83b516351f563ea898e9d6f0a8c75b4df78c6a37da79fc5550b190386090803901c13cf617c89fc9e7711143924f39888a161a79bc18b16653cd621f85869e67017c1604f318a92015c2b74f2f936623aa796c8591e571df42f34db18c8e21fc44185571b6236ba794c83d0eb13c9e36c8a4c9e4b016c0554f23910622043f28b529e4310bc2444f1f8dba1b6c45e4ee38ce63bca35bcee31992151c2a488bc84d324c447f88cf125e258c5bb805d001e10bc1348c930d6e123278ec6ed0e3d3c6e3758eb308ee2ea278cc17f045d3c5e46c81bd0026078a78acefd16523252789c5e31dfd3c462a18ac09e1f25f467d4f0d91da26843844f0b8b9a11c42db4269885e1db42b688251765097e12f826903bd3c262b686d508421c8a783cab918da284a782c5cb1d553c0e36c8ab89e0310bc2b94eff8efa215277ec64d192d3bee41f8c1098db0ca441f8c6c9df30ca46f34ef78bc63aaa77ac6fb04461efa779c5430b313bc614e83651ddf017c15e4eed825e0ff2769c7210e3a05dc7694eeb8dda1f743914ee9801e1232772c1950e1936c61c88bf7171a13f430d8ee50b1d36be441887f1b5e185a687c647110621fc12a85571b62343c3ec87e30052042c08a861b0b1e3b9e28e8d889a1f191c441887f04aa155c6d88d0f022a00a45c6861b1dcb00fc72b4d0f84aa155c323858b0b1e175c27e844b0052103c6874ee38c6e18cc45f4ee186223b4614e8ed08ad70afc412856b0e15302e60589cc97e301745f88cc8965f151c2a488b8937f2cbc0a447a78aa6230219bc7a7066e17ea3ebc7d7004226fa5efc5c117bd3b7e0ca8d2f934630fc3858d2f057d3b763728edb8aa2254a76cc1c1037a2c7276bc7e511013b56390871d1da7094c0d74539995e14e2768c3631d9f064415d4ecd8cde2b5a655c7d919563b2e6d4887e9d93154c2a880db163932ae3f286ed1102094412387230f7e1f0c21f851f19553b1e1ae8886997725144c88cbb06713b1637687d910fe220438e84fb1d87046432f48f7918623da760c1d51d7f00240bb8ba89d7b0174310856e9d77117454a4eb98652217275bc3b305d53ad6291847a9d671bac3b8883d0e9d3ac62ac843f083d3abe375871c9d5b0edc1da88dc9d5720f47514ea99a0e286a753c0dd16653a962ed8e9a9d471ddc42a4ea19d2e196c32c8b2917ee220274fc5e310b13a765688ab50cd62b124abc4330006255a74dc32910b1047e08f803901fa037a74cc86b10e22b3a74bc87f11063a561c88b289d272e3420f84fd09f621fa747c6dd0db61b5c2b68cfb085e015c7474e918a123a3e232800312b93a36218856c9d171b5c4a94e89948a19ac5214e8795422a7c3358a9c862f3a1c18b830d14393a1e510831114793a1618282fb143927361af89cc9d0721ac4348a5e9d033a047418ac30cf22aca741c66f0ce62ac2740cadd158219ac5674e7f85460ba273ec21f0f8139ee3508e798d4600d273bc5170a4212ba73ac22d0fd139ce039838b05ad39c6044859c9cdf0c1c18289fc9cdb04bc0af4e6b888e1c8a734c27904fa061a733c1d30eb13996019851d1cc71f144cf822e9cc321944308a669cbf148428e841e9cbb04e404f4e5b8a42120a673c6df19cd396656a86251591395e09a80f49cab1b643834e5395ea1f245714e518a4a2074727c02f0d59393637d86a9855a20e2352c6a900621a92725c86510be29b2724c5590df220e2723c4410951391621b84a89c871bd43a74e4185ae0b7415681b09c7f0bf417f89fc9c7b00240c184d50f8938ee71c86630b0d38e62c681170b0d38de157855b1071277632289dc9b3f218c4328a5e9b170a4412782430f7d35be207843b13d9275600282af13a92e7e01280f493eb254c39a85958b2a0bb24f6c7bd133e1fc24cec1791339279e0ca8bbc93bb180c324899f0051275603589d385b20b5c12881b093a3155c26984cb0c06112c2c349cf8eee))) (q (ReplayFast.packedGroup 6 0x40ae418835506b6046412380289f032edc6388f810b2e16743ff88250a9a153c8154f81976e31c47c0511786420c8c00c511586f603ac08d51138bce0064255510d8aaa4432888c6f10e45443e2b2869b01de185a886c5c10b0d1e9e27f8119005115462a887a6a2170aac80a5109820e03da883c10701e944161c28880a207151458c510196520e5444150ff934a24b47f2870aa1fb07443a84ce58fa6339287dc813078a2272825c83f209543e687b8a83115a2c1a87bc8a511662a1287ac2af0de620c4156800b0556398c279840f082a1d640ea8bed0fe143ce035807301ed40762ab901d196541e614d9078a1e30a6c17a82e8a01f12c480784aca1df045403a50ed9efe0ba417581c3011228427bfcab71efe2972875c49f194943a64388952a19b10bc45d4f6385b2010c6d14405880a3d8a35bc6f3100e1d3a161c05d028e433416180ab0d6e235c00a50e7823204341ab50e589fa112a871c4f309ad438627784d4a1bf042c07a50dd888e163a86dc65110fd4366122822ea1af043c1fe50d58226057a869c10d01ed434637988410eb1433e16b82db064206c2598c8450eb1263e2188429166108f636b90d1131e097c11e450d8b3614342cc498f9762263c867423d9db22c6c0ef823d117d097e0e0825f0e6133362cc8ccd014943460c990cf831a2cca866c18f053e0afa865c089014943262ee8eaaa18f150c862c05d17e5414e379880b20a5430e403889c97e71db42178bf3195943062ee885485870db40cb82c2a17f117485ec54b0cd6165a85dc69b0b690a16142819303bd42e61af829d131942de2a590b6995b0654656882717651b6e21286db0e1542de33c8598a16b051c05250b391aa0042670c61f19c142c62a5866b0b3142be31a8cfea15b1854855c5250f7942a6406869d1145429e138829282cf05bc0b382ba876f1bb41db42a7854e15244a950a58a0e14ba851c423166542860448ef2a13f1a4c44d503d801e24dc49d893d17d2258c47f890f19fe3ba4054903d1de5333609f8ccca13b21844e5509b8a8a18ac2b7509180fe4242767c36d1d9d3cfe2e18f3ea13309fc1ea509784560f241ad43ab85360bd41d5808d05d53cde0c88f369ddf0dbc77750958d0211642cb50938746227a848c13f0199423e06880d5211b04ac050508b8ef2216a5e0cbc11095422643686df120d121e02e85431ff20af4494893118e223fc243497d80ba25f4665508790b221543bf832ca10b151466586791a0909a602e82689feb070c7fa5083838611746f94cad832a1db4656508183aa1d621ddc3bb010a0baa382c9071056254c467893313b215c415f8705109541fe323907d8aae163a83dc679127a243c68350798dae361a83bc82f10b13f162f08fc4a0eb0b641f182daa0e724fc176503988a640e449e4fd78a8a3f5a838c3eb0d9941be1948baea0db20bc44d506b811a1662834c69f0c29419e34a889e9faf01747eb5065878e227a831c37706a5418636f88c8a0bf09cc148505d89c6139467f505b864a39b27d5c15b0d9a1b3c2ef8faaa0b320c41e190578d12227a82ac19706da0aea829c22b0f7d41461d682e8a09f04ec09a8356a09b04dc065504b8b8e3102134c19504d20afa824c203040e09bc1494cad885e2ecc15f88251959411e2e7904586562162821c831106e1a3c7ec50419f6e029a81fc45d001e1d6c02e8543125e24a4498896318e2233c47f848b198a15bc649903d8a5219a430f813f0d9d40ee4188858a073243c66a4cfd8a86017467e8d06a06f396c25450359062215a819c4ad1eae12c2818c033079940be3bb847aa05b0f0c44f502b8e6a021c76c50298cd2227a813c43108522cca812c5432047341c5ae8cc8a0431b7c6b4501f9012398a80ec51d0c35406e09983cca033058c0ae86bf025a227a0b0c12f02c13e5e2de8f969aab065c6aa50178fba1f6c014501580e20b5a3f7c02500461fba809c59b2023359c39a49ad88ba1d9c0078735135a122a1eec1c3011211743b3800f19aa261c4c588cd120224fc0f280a907ba0bba7b0c45d001e33547b0848aa01f105c28a8482a01b11842318b1ca0170e4c1ca8028976b220443f8393072a2ed2804c88110fe1c7c08c8c7ea0070e141c39002a00f0bac802c93f1055400e6d4802909fa21fa800cd0f0c8e220c43f8385070e3ffe27e80289ffb151475e4ffb81d6186a7fcc54300ba25f42b84ff7881a120a7fac9af0e613fce1758ff196c624da7f7ca85074a29b27f6c83106aa0d6c12383a09fd70d54123835a842f09840b682169fd330c41ac82771bfd3f9e0d5871e9fcb209c15d49d18aae3e8c31e8f470c2e274430d4faf8ca221fc44182551f5e00a427c86c90da60fc47f1c12f02b93ebe08881151f5d3f8621785451f373e6c3834fdf83563f763ee87db05aa0b647edc11500512cc60c78b308dbb1b7414f89529fb332a42d84fd786ce18ac7eac2bd17de15ba7e9c31b11dd3f46098809884cf0bac13382ec9f9f153422a859a9f9b014c15082bc9f97162c2c6811918553f263c0801709593f1e38b87190a01398e41a8e629f8b056c06a4fc383122ef27e0c5b70a42316a7dfc67915693ef62a285f89f7700f403a4bc197820af27dcc169047208627dbc901131503860708ef29f6b15c47d9c8cf120d3ec60ad86cc99830c2c6604faf8ca2) (q (ReplayFast.packedGroup 6 0x20b44179220a49f1b3436884f70a7549363478c33170e09fc1e691d9025a16e424b86d0a4971a3c6198b8707962e9c6b085b90ac20262924c25504a60b72923c06d06363902922c7770956129c2f18018a4872ca43df52418b6216ec2e68098a47f0e1c1c2834300522d4c26586189c0b147c2ae861d17b61854490c10d23a50f6e57e88b115ad0dd64598a7e84bf08ec2da85550ac201da11dc03d0131077e09d8e0482030bdc0e187610dae065438589a113562edc5968921126645a439a82e905da097c0ef82bb057e143c092823b07b604044728374a47b20c441a87551c8648ee13e81d4980b171c60252398c9e194c01452358c8a186a918d231160e218c567523190be21a4566522f95fe217c5805223a44a489c91887d910fa2ca43f0810d022e195c91782ab244630c41ac82db05e61ec43d78277045a06240d890cf06320c7c0f481f9246a2c0491bc869159548d61d18ad70fb21f1c1e58035246a2c244208750a46b207c91b8843246948de40f91c1246b48d43848ae5116e29e291acb7713be2684596882310962af45ba8a16a4671f0c3de8279045d48c64408383245f48949139228a45b1ef491687c0912b20b444a87bca45b1bec915c277045d48a653488711595489e325864d20162d12912d10110fd488e1c18b451106045c16b50f9a1f22c0a910c4451e721c743908e3909fe487e1298028a11720f4845521d9076216290dc1c30ece1cd290ccd670b39485e28d841509a9485626580290c86039430b5213907a1de43a84bcb8ef62f2a908c8131145483e36686cf0b8a14ea8e9c13123a54836087815ca4171dcc3a8520981d60d62903c46d0b6148163fa8a4ca407005c897520182b61b428ffc6d9163147f61e391fb878a00d28fcc13b0d9d47de09b804ea3eb0cac70b42f187660a8c17851078262011488351f38a761b225f5c00f17d547c62e59136a3df073c10151ed8b8e16c28f0c42f23c147ae4a989f7112531ae3fa8c6aa3d3134c23d51e7885e150c36b845d0ebe479c4c189af198a222c39751e793462fa438388750ad9479621791e388ba47863af8c6aa3bf150c65f51dd854628ea8edc4f109ad476609b83cca3af187430a810d01e947560118666a3a7011407a514d913e453444d51d18ebe2a528e7c761146537de6fb8aa10c562b0a8e6c09300f603528e5c547031e2cd28e4c51309da14f28e3c39b0c3a185408684fb0ccd42d602e830b2169471608a83a0a387150c6c3882b08c6118449f8d52a3831a848dfc80d113546f6407889ca37709fc40c40a585ea0a6c044805d028e2dd447c80a4999b0a6c2a1808900ba0be45ba8937127a2fa447f890f0ade187c6664ff19fe22dd28dcc48322a312b425784f5089d453609b8ba6a257005c10350b9802e08127ebc27d00693cce4388f329d1f150c7474269861e09a2260c6f909813c6e2aa91509aab0bfc8a64cfd853633f240bc7711e3520563e68d548eaf042401447538eae1d4a330c8150066205a32ec65d004a1982799c5451e6532b63b68cac84d31db413443dd85fa0f72260c4c122553d0e14e8fd699fb0be467e4f1b9e863c6a6b7c4131add38f641a8e3c9d9f0c2485c4e9186123b3a204c4091d213b764368edc9ccb14947324cef8dbe33ba3eac7610fa9311e4218c469e17211478549cf907a273a733c6f71ccd36d64358db4a2471bec89151b790763e72868c80721a13e662de8f98a2cb20ec5804eb18dde3ac278cc2751e3144de28d91648e231c4489b50d982f243627e8c0451fa1321e6438034a36b20445d289490ea946ce480897ea3630df444151af85460bb28d6c3b31cfd3bee3be8efaa35700140d28da29a6b0bd469a4e1b9c3611228d4c2b11071469e42191a58aaa20e28d1cbe919fd46866c48614a33f168c42a441b883613528cec00500e9247e007891f1a3d466e4218dc2a333017417c82bca32f01c48cac31f05b1464e4208838a32306040ea518f83aa46360c088388b2b1654683518b82ee07528c4d073136d461e3b8883d10b5461641d8ea49b0b0bdc0ca8ee517c636128c1c179036146062ec858aa2ff014416e517d845a1efa5edc55d17b533b61d28ceca2f70c7c2ec80711c2d45e61e1889ca2ef0024227517585360bb28b9c2b106a5387614d8e1ca2e33a946208074a2df001c03a516d98da02628b5c5d71d5545a636b8730a2cf06dc0c35165882a11f28b1c561107145862a58679198935be21f8d6ea2bf18e4215856ca2bb1dc442b515b87aa05fc1ad51598ac620e28abc2ff00ba0dc414d8ff12299455604386830b312de62b28b78a2a7069416d5151906e15848a7c07705b545361d68b74a297134c30a44198832120a8a4c0f306b1451e3e48708a28b01942f551438cd245062a18d6aa27f104c227513d81e6186a89dc413089544e617b898ca26f104c872513592a644ce49b8b7496f737740ea404980922dea898c5591e691d5e4168756a25f034c06a803d014144b6038858a9fef12bc7fb84b0a2571f6c21e87bd0a46107a894c7750fe132d63b68195196a27326e6c3831b99430e42090c28b2b20a42ca4f7b962e3dea893c117194a44960038076a24708b43e1511b85b20b5408a911aa2430aac16a911f86fe0e04014511d855a1bc416c82d50e3e1c8408a84fd223709540145119905a1efa5f2c77917c9) (ReplayFast.packedGroup 6 0x31ac57f537786424a629b5c32105a931ae7298b0115da2bd45718abb1d7631aa7d5c7452696155c80e8343110a03ac1a7933b006600c400480050c2a130c28d844b00524ab424f84a30f06162c9b581a100ea0f547d59366a6eb2b9c5788a3714a6040614d8100a6e74d5457f537196022aec3398ad6a6d700cc0188257052a0fa41f68e31225e01d29afc6f717394d2e3a2933b006600243ad935f0de21df438c87710efe11249a584ef0cd21a5c891936b0a824dbe55d8b0115da2bd475d87f520414db62cb8ebb9d762bb29b5c2b10c360d3c9b4c1d9030d4d7e3a2933b0012113c1cd844d09ea12443bb935f0d0e4d9443f8afe9b1b363457086df15bd4d9e57f936596024d564538ad6a6932c049a2c8a914fd4cd642f886115f51d1699d82b100624d143788719269240742ab8445088e0d3c1a180eb1072061c0148745266a095c147878ca6934d949a2935526924d2a9afd1230cc2149a9a5d35f0e321bc499d82b1001211249a584ef22461864330834f0e82061a9afc7190de20ac401980090aba20e430a8617108a130c1a78449030e1e040ec534580124d1480e936709861844289844b093e1b249a2935f20394d9e9a2901d068622142ab86150d0e4d0a9a2d34526cb1a1c9b1c87f26854d8631a8ad6a68b0024226844f093e13d49aa9344a6bf0d0c4429342a6bb211c41c535b85aa0b6c18f8076a6b331649a1533b856200cc004869d26aa4d4441d933b0de21df438c87710efe20e40ec8557030e11241a784ef0c314cee34e935526a220ec99d85570c2a4cfe28f889aa677002434e935526a20ac401984210eb6113c1cd844d09ea185430c933f093e1ddc3c188330a820d3c99d81d9030e06249abcaff15da2b8c5548ad70dae18d46c15355a6a6130c93f53538c320d0c442535187864d3e57f934d86ea2bf29a5c7190de20ac4004844909de13d430c8527069e11fc3a38186a69312749a3c49f268b1b249a1c3db15fd4d064208c44a67f18542ab844f089a13d42488526a67b1a2c09686caa6773c943645339908a16da99bc0eb022a0d62904d11f24114cd613d83d4a66704c402280a0a6631b647cd532f95e218ac563532d804a009c1cf532b81aa38bc00e5329832a0c240f1514b8ac6452a993c3af07622c6a992c1ab06320b72991c31318794c860e087f90e614c7e27a84fb0da5472e21789a317d2336c5d98f310ae6472c2b64595930624dc2ca531d8aae40746c4861aa637191c2ab8f2310fe1f6460f810b022a407430d8d890b1d43de87b8a8111522c1298cccff0ada15145585317886a12ac276841ea62b00a495d8dcea3df06748f7531389f64aea988c0170bbe035297cc5d125f14c3e40388a2a61b4b1c41c530b855e002a984c83505b14c1e375874f0eb21dd40ea53058ac2025c2dd53038dd61dd4980c19f17514bfe0d382dca5fb01c479f52fb8dd61dd43a84ea781b23a9a940c6eb25014be6375877324414bde56b862515950e4643f88830722307a903c5bf240d4bd60af83fea5e7006c0fe52f18b1a38e403a52758ef649d2977c28d03f949d64089274a5db11dc0054f3388463cca975c53b0da54ba65fb8886a5cf13c426c4f258a4a04ec5cd4145828a3c92972c47900694b8e088815ca5c329cc45b8ab2a5bf045c03b50a5891242942464293840a080c1258292a5bb00a42238586a5b70094087853b0d954b6637b86f500154b5e01181b0a5ab092c14852d38baa48e42c552d1834a0b62967c811102600d2966c2d905ae274c7e392baa59706b488d8722a59311b42dc52158d164852963c2af055a002a962c75d05f6212a961c5431b0d4b061378290a57f13fc95f83fd07f2044c194802904920d5c1a98dc102520acc32080f6a57f13fc127802921ce09b41484def864e0fe41fd828f1bdd4af61e3889c9b9f01b416b45b99b9e16e22fec62b0bf94aee1c5838900513ffe6ca910d022a3ffa59fcb3f0c2d4ae62ab8cb3167f18540758b3ea56f0e1441b88810492434c0268358a56b20cc959c7c5133e3c62958c56500154abe63d8c7d0bc61e22956c83f0b823572700c3851c014aae183830114053f8e3698fe30d91297e437886d14bd4aa660f8715022a1642953c88110fe4a9632c900aa5470e3441882d511024a8662a825309fe1faa94fc83d0eee215a94ec19f0e414a6e3ed87711d661d4490b817f0f894a660ce82d49d6b1d4475a8754a52f06943915067878e419a94ac01909514a4e1148034a52320bc836889d251f04ec34991faa51b20dc0d0839305b54a2e0bf8233006639a4944c7590ea21dcc23d5285905e204c44e4e6ba50a0e4c1ca8e6aa50b20dc16d92850afa307c442528786b204cc07b5285906e01cc16d528386f60de401452818ee6321a93fcb4f110949f6441887f070e307a46ec4b711b939ae4198029183e39aa93dc8ed12520aea93cc6791ad549de17e82a5037641428c0c0652301434e1ac83530266434a120c75d032e2ec412082baa4eb11bc3a952738dae1d7438352718c921914014526f906e15642ad926d85b249ae0ce800aa4d301c40888113202a20dc2c551478db2451a933c10b01ed49961858fcca4c7402c440926184a60b6a92fc69f0069497645e88bf053e3a4292dcda90fd9496627e84ff0b1d495e0d58fe70e4213f488d52559602494e1d68a7ea4a3)))) (q (q (ReplayFast.packedGroup 6 0x29a455d8aed1466293c75d829d0dbe1fd417b8d9aa7cb16ec2d885cf1fa14f8e11a93a8a7b70b743a2861aa68f13bc2078448846b40c45cf871903de0f1411a93470aae1114223931d27b6210441d88970c2a362428993cf01d200a43c6828f04ae0f9c9eec6cf26854f6e9e89031078a2e7c38781ef27b54d1e1e2870f16ae4f7441d88970c2a3624277840f0a264d1c2244f7f9efe289a9f0d2bb05b54f7e3659342a7bb4f449edcb6522cd40c681883ce873301ac034839927b3095c0145031a0621a2443f93bea6c71a249b153d1806236249c95379853a0d7c19d503183de2d5c30b8615026640c46c451679072185c30a804b279d2e7e0f78b9f0aae4e8c8b3931d01e60d0c44293cf0c2a4f441df83c327aa4f5c9e084210eb61ab400585250a4210dc209908126f14f5e9e08faaa7ab1a5c01a53d1973e459c0f7931d01e64f3c1a1888527464f449ca53d38fea224a9e8c3c927654f3e207800aa2cf21fc5cf93a30aae459c9b393c927514f362ab93cd0c3148169028a4aa793174c9e453cd8e8a162a9e4d3c90b154f2e3a28fa2a7931d1498e53c7881a11ea8b3cb9f263a04cc8b393c58d3a1a249e1c035078a4efe57f93bd94fe22d456b53bb863e0b5a8b3cb9f263a04cc3a285570c2a13bc2079166973f21fc9dd8b9f07364e4c0f793bd27864efa840c779107a42029e1d36727831a1c01a53bf87362de45aa8614a77b0e6c9c993b2a7772e7c1cd81ef077e0f245ab861b068622149ca53b596160bd45404b9f83de2e7c9da53b996022bf49dbc8ab15ad4ed61cd939307ae0e6c9d9c03527631a745ab8614a75f0f9c3694b9f90fe2e7a9d0d3a110d6219c53353a194da21bc57d4b9f805e0e6c0f78b570c361d145cf849f0c2a4e5c210875b27424ebc9d4878326ce1b4c1f3815901ea001c025844f004e433c0f9c1f3149d1d1601f8744a75f0e6c5ab861b0c2a0f3c9d0d3ad005e2e7c251849f16ae0e8c3ad86890d32225c9a1877715fe00bc2108e53271a27949d08d8d2666279442c883901ea1d141798299020e03344158f9b127e2ad45ba8a0ea75b3984535886f15f14e86209800aa73b21641f586d2973f11342288007173d4e5e24e84f508a14e46012802707393d56248840d089907be0f78f55274600d49ce939103de3d549d1803507924c741a18885077e4e529c8c1ef1eaa4e8c01a827704fe25242ab8009272e1bc438c84450f7e061c9d08d8910620ab498e86152722042c3348885274a399c9d5877f0bb61704841ca4f15da28cc54a8a1521062aea9d5d39927532bf49d3caff114b229458053a58b4a11ea9d1c13b026632ca9d0c557000a162c3a2931ca72f4e5c9cec6fb27354e5e0178f550aae0024002931d01ea1d140129167a706112a7aac1ef00123d548b386f10e322e249a9803501e204ec30c8d89099608b422487bf0ee620729a9c2b104f64d2e1138186a67b0f2c01a51679eaa0ac40f78009089e0e6c2268025004e13d424f84a3267a04ec01a8949044e0efc1e4934b0f064e5462c935322cd4e569a48afea6af394c57f534b827600d41e483bf044e2524158800521ee316403d9353030e06dc0fc934b0d5a02840688fe29ab70a6c6ad534b8aba4d2a9a9c833269722141a1861aa67b4d4c30c80f1006a0f2436493669a3334646bb5335a66a4d2a7aac009000a4cf4419870f089e0e6c0128f550c294cf60f79395093a127c9ab87190ee61e04221877d272e36249cd8035267a04ec9cd80350266185c9ce83cf25d24d0a9cfce4b10d629aa9cec837273607640c387b920d94e6e13f82770f7d4e5e9c89397027600d44a48277030e20dc30d810b020e22143699342a7331a249a153978c32039401a894904ee061c41b8614a6af07bc9ca8491093e0024210844f07364e4c0129391004e001401a80f504fe1ef49ab861b105e157473393970f0606dc62083cea72f21fc6c681890eb64e643c3819d272d4e66725934ba6962c1a9cbd39715ce2ba44528ae4a72f1c2c4d08a4f05364e344765357800a03d430c803504fe225c344861b1cce150443f81890eb64d5a9cac009089a11243788719004a13bc9c8d391272704ec0998618a723001401a894901ea09dc30d8837030d1d1608480f483df00c43a2803303de0f5a675cac115e633ac54d5381948e229c52a41efa702155c3a280330062001434e8b270c2a4074261851b0a3e03d401181090216041c11981ef2707127c2c54c5f853a317a0f9caf514d22b8c57f8a330f920d9c6c241ef8aae002422586f10e3246345cc878d2706061c0f981ef08020f328c6c841231a1d629c1c83111354e0600493810de21c649c184c30a2614747b58449093e1b249b1538f8dbe1cc29c6caa90a862aea9c5caa70dbe2a929c4c55d1ac14e0e3a2803300624e0c1eb538794ba150c52d5385893e12442d85383a7021c643788745006600c400480050d3a4dfc30a80f5106e00940118449092212743b987810a4e20341199368a7031d14019803100120014227839b004a03d41eb937f8d3a18629bec03300620f529a5c85f10ce2be287cc31b202943de87b90f89f574d2c7d58b0311562b6a9a5cadd160a22c45834fab914a229c56c4745856200cc3a2934b203a155c1a7935f1f564cee37887190efe4da27d5d34b203a0d0c442933b1f564dee3439366a6f3) (q (ReplayFast.packedGroup 6 0xa413b827104ae366c95d83cea7eb04ec9fa53f78d0a4fdc9b353ff96022b5c9f7c8af14fd0f4e44b8399155604ec0f793ef27521904356803319320f4a9f7c89707324fdc9f753cda79a2c029fcc8ad14fd4fbe5558685112e3eaa9b6c64300514b8609d88450d2e252401a827f0eb1225e1cc91fb087e10e42068aab027607bc334870f0c3e108434c8899112e1a744a4875915522aec2a18cff12ea31c49b651fb955604ec0f7860107321c3c970863d088a15fc8fd93f90ee24fd409d883f0d2e20e423e93ef0b6d4fe68fd81ef27fe4b828fdc1ef25c2191c2bf85850c920e64222863d155604ec300870f0d32225c34e93430efe216400e91fb027605849fc52e1955607bc1cc87190e1e13ec3ad8ca51ed61e0497093a927ef32641e752e18c3e1a6434492e127312aae0f78aab000e158c9fb541380ee0c6c16a533f822e046416d4aab83de2aac99f9404a7e700c49f9533f83de2aac32483990aae1c3c9f69413107620e46b8861d267e3622a09d40b03dd504652e80891401503e95d9324a78709fc44d4aab87321c6438781ef09f6187c3ad8ca521d63dac248849d0f022aac9d486410c9a4f0c970540d87d61b429e1c55d27852aae27d8f6b0c3e4e24555864125c3326418bc421176a2aa457e92e1062e501e4bb8cfe955713ec7b593430c862aaca03856500ee48049a75407a7da1d1430e8d890a3e00cc1e686d11136056c1f583e710620b5403e4aaba7124d0c30f83a30da24d3c1f5815b07ce0b745cf8aaaa747294c7a0cccd14312e7e5548a15271a330c5274aab95562af45288ccd142d128e1ba8afe87330e640f784a30c062e7c09d83d702762d92251c1ef1e8218f432384a326cd389e11180350df6389a251c1ef07324e8c7a084370b0a1274251849f09f63e94a0683c7078a239ca03540d8aae502c41d8783173209fc1e691d910b204b409980cd065a187472687b51c6e002aa05c6470c7a4d0aa04c04f0015501e70f8034a74713ec9d18450a80b191ca01c63d26cd500695d82d6a7ff191c31e8faaa7fb4ff456d88af15054ff645488a714ed4e8e2ab8f7d0896001c9f8439983de0e6431e93a327f7191c9b353c3a78616e46c4813727e54f0e2dc91d30c394e8e0f783990c8e18f49d1813b0d3a4f0a9fcc83927f638dc02393f8a7f7002c05082ad27f3033419653a38732155c0f793a3000e4fde20793f0a7470e642ab93ed03de191c324863d09f6112c9d193f7268620ec3bb889b0a3e18744f280f4a7ef4fb401a53f1846a18729f6c0310266362430e53a383de0e64323863d04fe226c41d9342873307bc27d839b1eaa327c89f8451000e158c24f82350732190430e813b27464fb49f893f58d5a4fce01983d6a7e320fc2db883927df32c463683cea7db4e8c9e8c64127714f3653f88ad15f94e8e2b18009000e225c9d18880a793150c6c153a3a01635921ccc1ef09f6114464f839b08420e649d1875b27521ddc57f8d8d26ae4eb49b2868514d22b8c9c693c585463e6a9d1c1ef1e830e6c64f8007046a38a62b1861c9a531b441f588588733001c11a85630c3a04ec9e24235821a04cc07a41ef83de08d41cc8e290e1e4e6c7a08d29087e4e8c9f793c900153d067a08385070e0d0401484ef0f8534a611a8e290e1e4e6c9e693ed027634a43be93d69a534fb409d8399046a38a4387939b279a4d1c9e885251a524f5a9e6ce290e1e0e6411a93ed1132225c9e887bf0c1a0d2c6325181a23e0b6a714ce2927460e649f69181279208d40f793cd086e002a9e6cf7d1e4a4f428c0d3ed1c524e8c2ab8399046a07bc019827f077e0f249cd93cd27a220b47be849f092212748c0858b047601a45e28fe30d594fbe5bc800aa7db07bc11a839916f2452c0054e29873208d40f7839b272644f471493cd27a24fae2928034a7cf1ddc40e53d18f7a1f04419834f0c354f3613f8b17001538a630a861910660d3c3e14399846a0e64387939b03de38a49c1c13b1cca00d2714c23507321c3c9cd81ef22964e0c00585651c5200d29c1c1330016159430b5031a68e40c42244399873207bc11a93cd27460f5c0f78235279a4e8c1cc8557164e00d27bdc5570c2a185c7be874527050e660f78235279a4e8c2ab803304fe09dc138939b173e2c5c7bd882d0996002c24f8491093a46042c5874500d600f40348cb3178a00a41cc86ad27a21e0c0d98257275e3f8a9e8d3a925d20f3a1ccc06b04e209dc1e2868910fe0e640d9878326854f361cd9393173e00d45ab86151cca149489f8027245940c60139232973f09fc73e922c846b21fc0f78b9f046a40c421f931d276703cc005503183de2e7c38c8235279a4f44818877d268e44f49d9800b0ac600d49bd93d8a06307bc5cf8719046a4f349e8903127ae4f8e5bc8b5527b32de49e78614a79b00cc13b827116ae362489e861b00160d0c075843d27b14f2601a851d227b159489e503187922d9c1e493d116f24f3c9d9423590fe4f445cf81ef046a40c421f8557088a4f8c3b883d70066002c6c4847d279a4f9c9e486aca7cf365441f85c1007a16da9e6d3cd20eb174c9b34d31855e34c2818c23520624f445cf87190e1e07bc1d1875b07ae00cc5ab8d8927c61dc43bf877d27ce20c441f861b0e8a41d46cd53e7a7ce19a49b3868527d34e349b753e796ae459a6cdcb0115ea) (ReplayFast.packedGroup 6 0x35c2a4dc28f07f942b626890ac843f087ca4ac28b04ad42ae26890aaa8e351c43a25031a68e112481887bd0f8651fc0128005290200c440e546d821635c2131c2632751514e26886870c29098e43f8262a89b185c30d869d1b11511e5698c6715194f7655b8d07142141a655d8a151d763352131c1ef289a1a7ca4a906884330cf419d826304314a2e4329452a0d307bca26869f07324a2c987802f00621c6438790690c2e13bc09480ef288e002c3dc946d10624da43c0853b27b951b6a26869f03de227a945c69f005e00c438c870f1b12185441788370aae15742b288a3001620643b987410892061c013928aa89b0e6438781ef2936155c22393430d1232cca518b27289a00d4074946d0051528e34494890c2938460858e10a943521c534549f9366486aa4eca5d14e60e947bf549b83de4d0c344949526861a2430a942d268d52661518d86a92f2a9454e8cc5150d5256417889ea92720dc7348b56a1af045486b5491956618d454e548fa68e5236a3f8034a9170fe41fe83251b8152266c4945d0d3a2282a43c3a514fd51f601a8e6700150e669ba839928fa20cc2ab8565193e113c226939707360094013849f0f7a1f0c9199481268652163459468a9070c6416c548181ea4a4c2928618a8fb4d0ca3e93a8a8ff1ef413c87c2a8fb2d9434493eb0c2a185c24f849d07361b2c0948f7aa8f7087ca3c800a9cfb203c73e5479839a061aa3bca4f05f60af2a26c035101e51340055475957e2ab45298c29143151ce17983fea8e300bc40e9446a8df00bc40e546d901e087c3df546b81de002a9efc6d715d94c3e420930e87330e642ab8c9f089e11349cb839b004a127c9ef54698c321b2c09480f4a7bf15949d5861901ea04a49ef5467902607443ac439983de0e649d45465834e0b52a31c6851ab9516e14683f8a733150c7cd4399a8b64e641cc9459093e2d9c3c2946190263832a2fc399263a50ec2c5545d8a3e3622a2dcb65268551661cc931d0b161a7c3a25399993e0e6c9cc8614a8af0eb452b545587fa0fe418d90d4a8a70d9c19e54518b6e513e01e800aa89b1bec94987bea8971bec11187c2a88f039407794470051512630a943b0c35511e77a800aa88b2afc5788cc51531477614d91dca87f4c747b6943b826a1d12846c3b314d5275606a89d5211a0342a16c49f093a1b229f6c5bd18754fae7be844b09f618529bac87f26a3191c64f4b658c7a327a1ccc6151ef600c46c441ef8eb607bc27d839926a24dd42b1840f081a104c9f593ed28761c6421c843f0ee21dfc5b28661003a50b4011943f006a0f546f583790cce1a1c30e8527069e0d3429486c30d8e095c41c83e9107e44bc7b0caed152a28cc55d938d1ec22852a21caed152a2aec69b8af4a8832bb43fa8af4a87f0efca1b8385272950ee1cc937527d6158c9f68413081e4d440f7943b0c7a191c5b29366a87b0c7416b543b87324dd49f5856327da104c206840f26a207bc27d8451272e1ddc5b2942d004619848828667272a0efc01a94398d0e149aa16cb530052190c9b34b658ac62d9441d942ca6eb4d441cc81ef09f64dd4a1c870f0e321dc43bf8f6b0aae49c414a9418a8734dd40f784fb07323e94227844b0c7a191c24e936707920f2c70f8034a6eb07bc27d935107324dd438787190efe3dac2ab863d0c8e49c414a9366867f070c519429587920f0c41d8295067e20e29bac1ef09f64d441cc83330842113c22585570c7a161432392710f061ddca1c936707864ef49ba54398556447c8c082d70342213c4a754238556508aa1bc27704e2095aa1ac61d021a199a9f5c413081e158c3e1939b162e0d3c30e813b27d54d460f7839926a250ce8828b52a86332549ff535187324d449d4542f908a16c25b2c3c916c950b630e834d107150ae11287c2a7db04ec9f65429908a509e5a68838a84b0ac40054f039e062ad2a11c2b10365508641a86fb2811507e34c9389174e2e1a458c8b115b62c0c45b8a82a83b2afc5298e1d1431387e34e880d1c3d22c64588a81116a2b62458c8b1116629da9c4c699271146061559180a83708840055419a73608943df87c3282f134440e5415826e00d219fc34b067e095a9c1cb53112b0e1479143d38d32225a1ccc1ef09f60e64387871907a64e6c44a9383282a50147b5538380124e0c555541583de22541cc93f7a3f619049d453f18c061ef4292881ca1d715fc87551fb9f56366e64c93fe912b0f4c1cc870f27361c640f784fb1b362aac44a877f0efa3dac41d801d0aae19242c2857f10724fc49fb83c723f54fde41d83cd23b204b40669086a7e320ec7134d9b8c0622643de489587a60e6438781ef09f62aac6cd86430c7a00a465290eb093a22542b286070f86088c0054895a7e24e6c1e691fb1072225426891fca7eb0b5416e82af00ed4fc609686d09b3707bc1e98aab1b364c2e3239342a3f735c49854aab8ac62aaa6cdcd9b07a60e6438781ef0c3e1d6c652878127e2181c3de880d23fa47ea9f8d39b09f6187c8fd83c71932199c086930b8c3a134401a51fb862e4d0a713c8391c9a4c2a6cdc3d307321c3c9cd81ef0aba210c41c8aab112e15fc93885b5026e011c713800a9557001c26993f0912f3294875849127110f4e1cc871903de13ec1d1875b155604ec8fd8439112e0f4c3b8877f27ee4fd43438643006a))) (q (q (ReplayFast.packedGroup 6 0x4f6434493d69b4707cc0f78da309f6327c652911f186203cc8184da383e607bc7279285093e113489e8449004a1c648a78c591b464efa9f4c55d297218526d1d285093e113438c81f303de393c89e82ab27d2214c2f08da2a7d307bc0f98e4f227a4a1424f844d0892009438c914f18b24d6487b53cf85b6031416a53598d12227c4178614a59b00d40e6934aa50b07cc0f78e4f227a3164942844f089a4e5c7aa8025259a1ddc9ac800b279e0ddc9df53cf85560d4c0bc83d2a6b344f462c82ab062e4dd400591230cc250e401a822706a60ddc9ca52cd83e631649a19285089a4b342278027004a07cc0f78e4f227a4dd49ac800b05560ddc1a9913d02f2453a9acc77b052e50b4343800b05561bdc01a81d3044e0a041ad873d0c1e20e2966d2cd26b207ca9d1c60f06b54b360f981ef1c9e4a14227802518b24e5c89e8787259a002c0ce93a2a6eb03c43458618a50b07cc0f78c590e324a1471893bf1c62316418b9394a50b07cc0f78c5926ea0aac387928527514d2e9a58034a50b21048c98e0d113e4a14408925ea74743dc8a7c2ab06ee3f4c8a7537583e631640f78e4f227a40c43c68dc926ea43da9c8d12300154e263de947f10394dd60f981ef1c9e44f462c9031089213d49a192cd8d121b22818c7190556110c88f918106a630c4a0d87569c9f0aac277839b223e1c641a98c31230203cc3ab8221279d07ce39c937503e5026ea53809a8b2b00cc72744918aae51242c541f3892207cc9b342639062213c818825105ad07ce13181f30aae1ce45b285d31f4616543bb92cc8b2b098c0f985d31f461ce45b285570b2a4b367be9448a3f70c9c42c459584c607cc2e9873916ca155c248875b093a1e0c2ca91fb29561b4c0ad8b0123ba293c5348ae315da28cc55d8a150dae065417b83b31ca32dd469789368b2b07cc22082630ba63e8c0f780730052165418e92bb18820fe4418824b05a9165613181f30ba63e8c03985570e722d94896849d1fc507ce24893670b2a098c39c844d0eee1e0c24f844f004e00941cd9397193e1244210875b23f652ac369815b160207cc728882d10b20bcc9668aad211a4e8c55f52cda3ba293c5348aa9157628541b38ff89ca334ec3de92330f861594a4294808b2b12449b382630e7211343bb8783093e113c013802507364e5c64f849103de4b349c88e510b2a05f40d852cd8f06127c18e8c41285a20bc41894490c364b340028e569ca3327c1cd844f004e00949c882970b2a06c40bc8177000a1f0ca4294690cc21a1c14080348e731ce498d873904c61df4652887e8e73124439c94031ca140c6418884f05b1394639c84470aae098c3be877f0ee21c3c2488e5123f64e2483a90310b154e2683a8557215a14ec2c59471196619a49b386d30d0a056c84153619a3a28728fdc491272940c62ab9449263a362401887449ca31ce422382630e32394418e92bb05ba0b542c188311881394639c855704c61dc438784911ca234ec2ab8719263a2434a24903128da162c8b3c85305b934eea3f90ad1a75394613184910e1e1c643b8877d0e72111c2ab8e511b1200c428e91672063155c387931d10721d14426858a9ca3155c268853b206220c4426883f109e162c89682d500e651c41ce8fe31966091c72887bea06338dc726800a8e73098c3be87710e321c3c2488f6b194a40c439c503fa07e0d9c7b4473989ea00943be9347194a1dc4387875b07321ce441c8615107e19a49f447398ee21df43ad85410aba15949b394a501ea1ce430c4df38bc2310239cc66926dd16561cc83d305b61594a24449184c607bc41d859509221dc43bb8f7d0896113401284fb0aae0e6441c8739113916561318d0f10fe220427d8c9f16a609443878f6a892307bc131883b0eb647ec2ab94912976127c248878326c24e2490e918505e60c7444f866923ba2bb45718a331576293c50a86d7032a070c6f98d2f0b2952ee2ab883b1efa112c9f58025246a1a7c34e8e57006a46f44f2549184c647ec9b0883b0e32111ca4881ef113e1a6433491850efa1dfc841549198820c7495d858305b9523e3349082a3f707bc13183171076523c227844d004a009c24f878323f6310444f889d265a1a7c82f83f907fa0ca40af53c9832a4f22a47c263107607bc38787190efa3dac6529347004a0e6441c889f113a1a7c34e9493291e20629b0c1ef04c647ee18b93bea1d7524455f4d7195520fd69b08afe87a70b6c16a832300ed0e6641b861b121a35c218bc83b20ad098e1cc826307ea19048fd839904c60fd43238ca50f02190430f875b19320f4c18b43f587ea4ea26d0c47d0b710fd61fa9342912f070c6d043f584c643ac1cc871903de1d6c31e8689194a225c24e8afd09f6190c014863d0d12187c368889f114220bc41884a32402054c5cf92bb05b60b543a283f50c3a095c3dc945c84c721fc13154b98b4e20e2a5bc0891d6d52d62ae86850c2933ae5368afb15e628e478882a303861b7c67588eaa967175489654b18c3252c407a50af95f22ae456a90af154d52c62b28614a95f148423e43ef85b20fbc16d54ad85f6293a8b3c831055a459aa55c55d093a124424f86850d9616e40ac91d30c2d0116022800a99d726cc6754c038aba300aa53c139294d52a609885baa94f04c430c4f119e222abaa52c68b0c3204a436754a3820e) (ReplayFast.packedGroup 6 0x513434f8e5721be008c08393db27f21e0c9df944790760ff482f889ca7f3513472b8025062e1144a2c885329564efa9edc69f0ac651340038e57004a0c5c207883b00121c647f68aff056a4f6c9de50eb93e2336420784131ae62c140f790eb26cd4f6e18e92bb27b543ae9fc840f0ac6001c8759397288d43ae8758033081e158c0038439087a14eca23d3950c36395ca55810710a61b4a9fcd367087e5252875ccf126cd42be292881a99e31a1c56cc68b006927c666c840f082635cc582856303de10843ad861b121a03ac9fc9367277e382c34e86990fe600d4a5c94bf28c209cc9ab8d8d15b252f4a45878315520d7457f8ae30e0e26844d48b77176e233c4f890af19e243ac31a9446a98f0aac41c54bda97200240d98789086a4bca56cc437087646143c492831b822b629fcccd9081e158c30d80eb121a19a42098d73160a07bc18b86870d0a00d49ca93f9297e52f4193828d07fe0fe40ad835d298b530c52754bda72a52fc9fc94bca9872aa4a60cabb19fa2852a5ed395266a52f2a5fc2ab06ee0c74a5d54bda9724d5c209800908421d6c0d992f3086a1e2441e883905322bd49c6933115c552ee1a9826d07f1431e5498a311572293455390c7142552e638c843d25e74a0c9798028a7f3001c2e9843b0b164fe410e8028a957384472b53fda7fa2c1c56e88b5150952562b185d328bd45c686b9170a9230a6c4c653f9a50645c44188352960b336420785632922185256cc28d07f922b69fc8b00915722ac5828a81115e2b62455d495115a22ac53b549595ba22dc54254679082519aa46c3471071506e88f8352a6b34bcca118352a6770de4979c21d292942b68508a029eab150c6624dd786020c145104d738ac62434856948c99b307bc0f98dd71eaa21fc66c8b790c2a506c5a093671ae650b49ec8d891efa0ac49af822100664cea6b9c1f303de4e5400583791ba133660f98f5510fe375c3c581ef0cd235cc773913d0c362434075935910760c5c34e86991c163f5c00582b126be00d47f6822706a64efc66c928302fa4bcc24f8441243a529e1949485949e2aec5548d71204a2852979d2f308994d660f98dd71eaa21fc6b98ee70c3603ac486913d0cd21e2c0f784210eb64cd400582b126be4e549b386610d0e1a1401a822706a64a0c9ac93571b1a4d8c3c48441149e2b8c9c6948185363e6a9b1c28d26c54d663bf877d1fda111c00e884d109e01ec99980d1210535ce0f781f3290235cc9ac546995ea219c58052f388961e2401383a1230a0a3419392f29fdb1c3c41c4d7383de07cca40940328d207bc0f994811bae1e2c27786111ae60e6c7be9283093e162c5a581151fda20e2a34c1ef03e652047aa8dd70f161c3c3be9469268e2d2c277861106b631949418225109a3fb408a8fcaa8e30d443e15359a8e2500a7aacdd703e607bc7aa948529222cfc9ac8379269d524643f93aaa90b221c9d494851b46228430a88310f720d4aa42cdd128063744a385481a24618444584d73906a18446b94dd185623742a38c61116960d52a34c61b06921f0a458c2b111614d8e0e682809eab4d8c7aa541b8c2a185c27780eb00514d8e6eb81ef29124d8c30a5403a27a002a9f4c03527af03c41ad53599bae07cc59f838511094d2e00592cd856620e2942c5210a4a1d6287bc2b10dee4d2c0e98034a06308840c34f5590fe4ea26ebc1f30aae159487b839b272221fc81893672062159487b85571bae393c226800b0cc23d541cd9397106e07cc0f79375287200d4113835b0c1e50b2818cdd70aae43dc2268783089e009c727878b03de06dc2b28837105e20cc818800aa1ef155c6eb856503e61df49a3939110fe43da8a7caf314722a6c5608a8507ba286a87bc8331bae155c38c8f6b09ea1574727877d08fe4d1c41b854103e61e2c0f7875b256243dc3309367272a5294a1c8035044e0d6c30786cf02b6293c9b38b0126de2aa455d8a15111e333287bc719106e20bc4199030a0af0dc453f5031913e382c34e8e691031393e3b887770899375e43f81ef275220bc6d1d0572685316641b8833259922c6116835a8f1707cc0f782ab1b461e2c27d858524e2447c6eb91808f17368c2ab81f305561e2c4588c59093e160c429884d1efa0b6441c913d02fa002a62cc78b03e6368c62c8e4f26ce155c2c5806b055620ec41c800b18b205f471893be9c9f368c3c585d31f4601ac03981ef0aae52cc0f988b1229e3df422593eb121a13d4343800b055600d4113835306ee3f8a458c2ab0e1e1c642238839109e44823c5c1f318b2368c727849f0b0640c47be913d21ee1e2c00582ab0dee4fa42f5878f033a46523c5c2ab0f1649ac3c59483116143de6d185571c9e127c0f9858320624fac7be890d227a1a1c87b941b0f1d43de0f78da303e6393c24f858320620aac7be913d18b21e2c9ac800b033a520c87b50318e32111c8c04e4f9b46155c2c58e4f03e63164818806b00160aac37b91931f5540c60f98da30aae07bc2c5807300d60aac94282ab088e40c2727c1ef03e6368c62c93d70aae162c727806b28063df43c793eb121a1a1ca0dc00b05561bdc0ce81cf2695500e2ab858b00d601cc8a7c2ab229d4f5e2ab858b1c9e01ac03982ab250b1e148a7c4412063447c014941b06a5393e03985570556111c88f802906a630c410e822101e2)) (q (ReplayFast.packedGroup 6 0x4ae693892b8a9b71be426994daaa1b402c442550ba23e0aaca84c35506a603aca8449c98df227220e0c1c1100245a2a67c02902b2533aa84c2250051541e2658500a7a3155c2e893d0a30709148c1550588621f4c3835503820e0572a80c29b12a553fe83e85d91e8d53f60ca9146a9f711a40054ce795da339c57a52cb804e4b2aa7cc06b20f953de9d48c99279953d6018868b1b1d16ce2ae86850b8a16caa6fc6ed09a6537c8a5861d021a405aa79c5d9161d53c60d586ed1fbe1c8a7eec7171fb953be03682dca9bb0c145194b0f8aae2c3a6dbc5bb093216d25bec7c716f90b9e22e82e71b6d3de6a7492711ef125ce2ab807329b912264638973091153b68468b7089c70d9c14e833884bb070412e44898912122c271852e80f71c5403d54eb86f209241a954e9a4e232caa73ca99150e18d454654e5869a133430e54e3838635dc14d8b8120a145261599148a9c3158ca6fc4d3083e1ef42919388a9bb49c42c754db88d2107aa6cc5630c2e185407584c70051535e0798b791fd60d5430e927126da04642788666a9ab1bbc00554cfa6da1292a5ec3791bba40c2252c6cf094a1b32a4dc31b262951662a18d4ea6db18fc9b654358b924802a02d1370b754f4631e85868bd7161c2c780710bd54e667f59270a70723944938286a3ab1fd46b451c7899a00d272bc02723a930c65158d7715a927c6618835904ee08c2300c2f70536070c48f41f3863a274a0f7c60103e607bc5a089f09bfb1b6457149f180f618044f884fb280a48625cfc7790eee1dc440d8e568c0301ec0f981ef1bfa180244ac563006a03c430e460193e24f449d4407b83e607bc03d8b41173e50d44f8407b8c0201ec1cd89f109f6113c2b181f3173e18745a9864d000e07bc8e3910501ea00c401794591129471e300807b073627c427d844f0ac607cc5cf861d0c8219345a9800703de471c07a81290f0e22ac5fb949aa38f27c4a198b9f93e213ec300807b089e158c0f981ef173e4e0c18b91c6a7074e6430089f109f601ec228844f0ac6001c24f9397073607cc8e3861d0c864e0a9c2c83f27094e6630089f109f601ec2288b9f0f06113c2b19397227e0e6c7d281f303de471c30e864301e200a4a1586610a4e00d49ca94bf29792e7e300807b13e213ec2278563000e114424f9397073607cc8e3861d0c864e0c0f789f109f6180403d844f0ac607cc8e393a91866190c014839b08a2127c9cb913f0c3e10843ad942b1b1a1e1c9ab934f25062aa4900828f07f20c645cf8ae516062bdc55e8a5110c20a6c9cc538381ea04a4368407b83e607bc9c18b4113e201eca1ac64121d51ce641f85ba80f74e0c03d8739081e158c30081f313e213ec0f794cf062e50d2a69c03129a304ac92754cf93e213ec0f9860100f61ce42b1840f08724e0c00381ef0c3a043407a80290cce00c40949395249e214c1fd824d07fd5336426924ea8b32ce41238880a70751649c153f787663fba9e7d00b279d4e0e03d8739081e158c00381f313e213ec0f7861d021a03d40148031005e04a49d488951672091c12183fd269d225640c88a0865f289c55b8ab903864e3a03dc1f303de01ec5a0832e8f1720dc3048fea865f0cbc9c189f0865f01ec0f989f109f607bc44a849f093a10e43c0878b269e4d0c9418643005241649008353065e453e12183f8912b01ec30081f313e213ec30f81ef08421d6c9a384490f1a158c30e810d0052199c619934f25062aa414783f905e62bf4a038aba80f71c64387860103e627c427d93f70efe1df47b59347000e158c206861d021a03c4014942b0d86225403d4f619e22453a294d371210501ee086800700f6198400e875b0cce532c999939525e600d429485268d87447c15583d28a5314a436186c7019a3d82a65c83f23d94fde9fb89f0a0af415c52754c983862892300c1f303de18045a094c8a863069c16c541ba3020aac122941a96971b5c6334601a81627c2144c6df0e6907ce4f884fb051207cc90c86010d322d2a90cc7710eee11425a5c9f109f60a240f9861f03de10843ad860110760c5c34e869f113a2d2c2288783006a50c44078bb51b1a48625a5c6010d3a1a7c0f78289107622743f981f30cd21d6c3be8035101e2d2aa18c667277e008c0898119288d18064f884fb051207cc0f790eb286244fc228844f0f061802a18c28913e213ec0f990eb03de1c3c38c877f0c023daa875d43126cd180600486030c82190c34386bd19e24e5401493890cc243aa0f9c9f103de191c31e81f320b64d9a0f9c9f10c7a191c93886490afe0a2430284fb03de532441d8859277e18048c283271cda1e2421b81f329164a0c12183fca99350144f854b9848e1f0aa4acb81112d522e9418356a4332aec810ca3315522b8c9e48a4e96972d2c55d4cd99a6e117490c4b4b95ea2bb49c68ebb204118064f8927103de0a2441d86050c023fb421f81f319b22d2a875c28b07fa075c1238280966309e413a8b30851327c49d586410c9a2d4c27d81ef28b20a249dc905b8d3a1a7ca30803485131e1c57e93b716021a7434f8035051243ac5fb83fd20b60fe2a2cc9f10c824fe664c93db95fa43ae56b88b714fd2e2e1c28b8a99b30ac4110835a93e333642b1840f10fe27c430a4e57a1021e22582c5d30d9927c666c840f082635cc5828563000e07bc4f890eb062e) (ReplayFast.packedGroup 6 0x33ea9fcc2612afa5704adc95d327f21e1aae0c5570c8e36baadcd57d04c21d6cadc878115fa5634ae98a69116e29fcae08aec916f22dc56b55c195ea21bc6c695a315c6276442592c5060e293c50a95d118a956e6abe82612ba64fe43c2558d90862e1caf1889eaaff1f8c325887eaafb2bf49d682610eb64d0c9a7957d2b722bb45e08af514d255fcac68a33060a212aabfcaed0eb61b7cabf9203ab46276442582f3060e28542ef815b24052f06ade8bc0aaff1b7c55d95a3271a3aec4c189af13b2166cabf884aab7357045c3557d84c216243c2807b2b7255f4ade88a0abc738148dd49218c2a248430e55e181120c0c1764e1f8dda387cad6936cabbf2d4c30387e128951e8602f87a09fe7022c02b8ff296db20cc3038b6d13d957763f281a30e45576e28f84d6985b30b444255d994d22bb4aebca7f112e28caae9c6412b8e56f4aea882f0aca33dc44f90df2ba646eaaeac6411b5d574e28f8618aba3005caaa55cf8062001c26680f50c39573632084a52b8e2034407958f2b971864ae4c7ad10fd571e320906d1b5d53fea7f9522a9b736dca6d80970069536ea6d800aab8b292436b8a4aab8729fc1af8a4eab8338148dd8c32ab7f148c28f841f001556f6018802f103156eead189d8ab7318f4ac25479a02e1eb43219478ab6f4db430b559d901a1344ad6936d2b3951ae30e944b28d556d69b692150c2945fe9b6914b105e185430b84cb242a00a4074917ea8f3039430c517f8dda20c401a800b033e4a4ca3c4f8380f63e0c8bf878cab671b7ca9d4e058a463812ad8c469248145fe2ab917f2b0306a477554f18dda56028cdc31929e1387e376803309a256b43e287bd045e060c3ed80090a7e387c8cd847eab5f0694005558d95762bd4ac68a32ab5b13444cf5583a02e560aad5c107296150b636b88ec8b1318f45fe942d094a04a42c455a99692091c1ce55a78632067416e540186325002ad2c6d715c5568e9c6957a96db132c5b655a1851e0fdaacfc3c70069567629a80310a4e4dfca588499020e1b2a2c4c5570c7a2ff42e887450b11566eacb88a2ab33009427f94b0ab2f00cc01883ccab2b2ab455f8ccb14a5564e44b8b81243556461e5800b2a231594a88558f825200d2ac6c6df13e9562e09683ccab13130c014558789e21872271c86509c55616659907d02661d12ac1c6ed273656063df90d90e4555fe1708734a6271344989557d8c7a55c289cc2a306ce44e26e2c8431b8954ee437953aaaf70a8c4a949f593ae2cb44ef89b313b20c140e182a313e955e63f988a09acb359454753998c0a4e62172c73505ca23b26b2cadf15463d5455a441d800e002420e8d64a397298c51d8a6714b2472c52d54058d3204dc099861d108636dca0255778d12190c0ac86ceaaeb0c941ff5573879239d40054f7b9ef655c62ab86170e8a163a6b9c6f909a635caaafc6fb0f7e1ef40c18d78a9ef091c5a44973804625ca9ddc83105ad4ba6418806d277533be34c8b8697830f1c34f88a09393158c4e4426184c22c023d0c057131d0986a7b8ae3275253dc3c2878715fa1d6c45693b715da557c32086d7142a315452792e917821f1c13084bda36236c2130caf510ce51041898aed0dae17bc554884b13b2277c4eb89a3137626cc638927319b61e843cf8ce719de10a413084b30a1212f4a5a896d15764e348aa88c69783190462a8a4f06261d6c0f7888727a20d741be8aa914d2017414e8bc0a5d3190462a8a4f06264ba475087df0fc255ac55494cf14d20174342886b053a4e34382556f8c8e155c441887f0706402c27e84f32a0f512483e52e98c8207bca8392e8aadb1b5c2b7897512f623b45bb82a12acf1b5cab3556b96521934ab4cb511105559e5d8898f0e0d55967a3931c972f08245cb51c9a39214f428c87bcaac708948a4556196a60a3c1fc555f864a005c320815b0bbe12947c5868b225d5576269800aaab7094412681fcaab301bc7d1555796522212aaac319071a2d4c0d3828f2a520b5415681db2aa709ec1fc555186320e343238b530c9a4fd60d393f4aa9f130c2638482aa0f14dca835227a44e4892989c99f25714bbe924927093274bf44c98437258d264e97e9545262643e231dc1cd25dd008601089930c75553617d8cd2aa970c1c50a5549845a061a883c10f02220b5a2d9c5c50aba129436484970b66441c30b4dc79062371c96355478c7e14dc36455458bb244b2818c2b12061550e1588358aa831c2c5f18d349ddb04ec776553f8536219c36b819505ee35dc2b589aeaa7b09dc1aa553b853a23b2a9cc9a718e954de49f82eeaa6b24dc1744fb18baa3ec2a99c6bf02b64a52a98c9d9258954be8e985baaa5b4a0c1df83fc8ad7268c61f856b12a554ae0028076aa530c640d381fc91af3444966401191ae0042a93c385044a50ac41a8358aa4b297414e8a42aa13298414e8a4699bb4a0ca8442b9857215c22b9c5730ada017c66e55238aae161aa90c37f034e0aac16a517fa4e253a430a84cb0eae41f2246c18922fd0046008848caa3f0c940ad8400aa3b1be4269899ea32b018c8ca54d78996448a8fbc2b329ae47dc01a551ba412132c3e15209855648240145519a016220aa8bc55d01e60acca6b8c2506b61a6ca8ac22b006939d637d82b11ce9544e8918dd109964a0aa88c2b329ad543e3ff84630e5d))))) (q (q (q (ReplayFast.packedGroup 6 0x4db42c487890bba2164416882f106220fc4b986c715565384127825507f11b1e2c4863f26da1e242ee800b01de134424186c7252a093c12a8400a52b4ddc145939b07fd1b1e0ad86c725294dde3c493e71b1600d43df8153048e1002077c61d13da03bc8a7824f04aa0fe413f83d6a29f4e243e193f3048e453a4b9c223030e0764137827d04f62d241fc424d8b1209344b9807b26ee20eca7c937712e601ec126858924e206b477594172b530c74a185417849a49c44b9807b0b1206b477586450efa4ddc7c1877f282e53ce5348abb15ea28cc54a8ebb14fe1b7cac9537792e6093403d91c90b111aa637886a89a6306b498492490e4525ce12685891a621e0c190897310764ddca7994f9ab0a227aa79c24d1a6225cc2c48321236e191493881a7282e4efaa18c83b2bd1505e90e92bb0b020b729bbc55726ed25ce2c48d31049a53cc2c483210f06155c4b993779efa4fac0f7861508761fc42c2924892e716243c18f830642155c4b98e272862002c37d82ad1c9a06749bb884d0b0e191493892bb223651eca2594172b5150c6a7c82af00d650c49384e279392573c2404d31849a16243c485d71c4e34c43f381ef19d656bc9df55e99682226cacb91baab5f0c7490e4d319076155c72695af03de110421b87f104aa094c698800aab5f20ec2ab8e4d0bae161c2c6806b00162aac44f4e27849a162471394f38fce537e0f791c999d64d9a713c7890aae162471381ef088210dc3f8825504a634c400582ad1c9a213c88d4e2783e616243c485d70aae33aca7985870b1a0064322927100d6389c4168831109e537c16a911b048e4724a7087c30952134424154df84a60684a70800a9c4f155c2c6806b1c9a002c72482c710b133ae2ab863d18d7174c2c3424d849a31ac675958d275a162441d877f0eb6226c3f98f6099d709342c4883b18d61df403d86ed19d6481418b889b101e203424089c929be0f34a3c8e270e461594ad754df907652568328034a657070ca9b4d5f8b121d6c5348abb14663aecaf181c30e6e525453f4ceb849a57942c4424d849a357c9d6858918d61dfc3be875b19d64c56a208f60a5971b2428984ed0a753d865348af50dbe3fd26afc58918d601ec6af86ed107e1574a6f930c9abf1624635877f0efa01ec9658d5f0fba405c9b3936d22964c549958f61258e0c747ee532b8b121df4965807b1abe405c98a877f2655359e52e9387143e280422e81c319aa359c39b54f1863a46ae15691aaa65729a455d938d14663aec50a81c3076654da98ac3230bc201b40ab932aa5971624376877f0efa007403d882f1062213c42694df25963f7439181a5246613442659315005200bc005910700ce03a48979405813e013a6afc6ed0e4653840d28b571abe002a98ac81d29e133ce98a88371c4d31ae6358cf3173715742c4883f168256345c3940523822e6aaf3d14d1ac1536ea2789d2a70b10bc54d4cf398d609362c4936720964e520f9c7890aba162441f85cb0b6211a42368dc71b6e4e1472688391242536c0eb944f0f6a1eec0f983cf05020a5c125824d05b531ae57f95e72bd21f9c0f78cf318d62b8a679c58910760c5c44d95bd23762e9c3c285190a3e33cc19088592b2e4aecabb802929620a3c362840099e71e2495785dd252931aeaf485890eb633cc3c18aa9152a10bc6354cf394d257a46c693ad2bce16243c495d10bba0c746209547105e20c4a6792bb0046098c16a824b07f210049f9815b02a601dc3a2800719e557a657195e70b121b5caf48783064257cc5d795f794d22aec9c68ebb142a219466a95a3130557ce2c495e90f0657caafac42f278957ce55d8b01155257c68f38a94abdf009401384cb0c7e56d4a5855e98b121d6caf495ed9076226c3f98a690dae21947fa55e98b12579c3c495e914d2392caf5c6d72ba157a62ee831d1882551c4168831299e4aec16a824504a6092c3df87c307f2100413f84d102a600d2af3ca6915c61624af487832bce4d5c55d8aa9152a35c48ef55e98b124dcc58095e7275a1d6c41d8d8d11361fcc7faca332b463fd2af3d3730b122c04af2d3bf2bc720ec5a089771135574651995a314fe24dc44b55cd95c6222455d8aa907ea2a549b88d0c93ab01c419185db13a956e669789aea07f0a7481f553799aa02241819537131556764878906ab0304dc1fd448d885e314414c88ed134225d45d9848d0ae1314621782d705aa01440c48c50aafb05dc0054fad9f5a289a901c55d240616d27c1c55718723e0c9565473800e02629fcc3b314b5481641f85c70aba30ec901c5b11f0744dc4904e1fa40a29523facaa70fea2aba3c2c031004a18fc26194b08b1309849fc8589116e1904ae687851b471f6443f48b795fa22dc78a8a7e92ef203c406959e8b134fe49a189771f0616243c24977a69e4d0c9fc826112ee01ec70f957d23fa368c450882f101e00d4ada81531dd645fe125825107f9387e4bb807b269e4d0c9fc82610f1a387c8bf91fd1b4545feac0917e9c3f4fe4130880d09a2387c836861492ef2bf413093f926861e14abe8787269e2bb453491fd1b462284417880f18662aec3ad92030eb600d455695b502a60a3c25283ff0c3e0bcc192831912ee286402e8a52a40721949c68ae305461b5c4a9920313b256d40a9884b051e51caabec80d2b3a20b444d497792ee) (q (ReplayFast.packedGroup 6 0x32541938f15078e47743e388591b1a46ec2f3851f049a566430f8b5310fa4f9c11b828f04a608d4200861d019215040fe81b9239629945528adf15222bac217886f1acd472e39889af2396254c4378ae1154e32fc549546b8c0e2bb29cfd203273e302aa0bd5cb17314fd6a3588330f85302e5198a6915da2b8c5278a7f1816575a9f3c9e524094e7e3c481f3012e16245a08b99107632546548efd1e2a0f1c8dd851f0a3209345a9887d049e4e7c4298329003212a464f85632b9d4e7e42c84010bc6057a98ac8590196179a902c0070aca576c30e520383e6025c2c492272406030ca185203812e16240f9922712e650c2126cb4110fe36cc12651e18c962d4c80585b384a622020f9c09703e616cc3208cf72afe21fc3ec8c1f1b6f042c0888d8f0c32144c36745b3812e366c0f944a59e4655fc80541f3812e07cc2d9864119ee21fc12a89ad1b4a0e5c3f5810b0222186436784d1094a14ea4d6ccf70c823bf45fb8b8d09f25294a5845b3812e16244d6883f1b6e1e0c2d9920310a6173c00d93ff16a6192c64a8bf7051e094cab081fd21c710049f9812d129136de4d6855d0b1220fc04b87891b6e172c49085b1082a146c9ff8c951e2a438a4d6c1f323ba16244d68783239329a45808aed15522b8c43586d7229d26b64d68aeca29f2aec9b8903f9d764b0a6b3cfb30ad926b60f9809714d22c045718a4f14664e3443586d7053a23b44d0892918ea27343e38c9514fd07ce2c480970eb629a45768ae303e61b5c3c18d67135a2a527c1c64119ee21fc80584f309f25294acc40c38642325462a95512aaa4a8c5a98c7d018649226b3c58906421e0c04b883f0b66480c325864d16a6173c80593f4935b0a8c580886b271a2aec0779227288109369c994b083e716243ad878903e609324b9cc95063a3bf41c68c5525462d4c957817d84a649240be82d4849b36349d08a69160228cc57a94411aee3fd44db883f0b9624fc62095d683e7025c0f98f1514d22c04571886b2bd5025e04b8aec82fb010403b4097849a162404b807b12e633ac3be817d0efe359c5cd8589157628cc54a94f315ae2bd48c281c30dbe420c50a86b31359359e2c4809702fa01ec4b98ceb2bc925ce2c4809702fa2e6c3bf883b11361fcc3ad8973275a3d826afcd6714b125ce2c4877d173620ec44d87f30efe357a0bec9730b12025c3be817c92e7162404b807b23922bfc1268589012e1dfc3be801d26ce25cc9ca8e518bc2056c194924f006244ba713c6df01dd25ce5278a6915762aa45198a95207e2852077cf2f18cd025e2c4809701de20fc61c92ad229a025c713897326cd389e2c480971f0603be571824d0b1203bc3c1809712e64d9c2eb86d70aae1d6c5348abb1466293c0ca829d277e461490e8b41142a0bcc1d18e5092e718f49e8849d0d9e2ff40948f7a81df162404b897301de09343ad8abb15c62a5452793bf107646145a0889b142a0e8c3f98e1d17022d2a4b9c0970b1203bc9b3459d8cea1672077c5570c7a33ac7bd8f7d1219025e04b8b9b012e03bc57f8ae30b121e0c3ad95ec81df2bfc57180970b1220ec126875b01de226a1cdc9eb10f503be3f986d714d22aec9c68a95149e21945a5829d1e5d025e2c480ef0f06025c0bed20526cd025e2c480ef0f0605f44b9863f012d03d65718abb15522a5475d91e0812f114404b40ef81de4d9c2c493950f121774aa394cf0046025c64f839b03de001c2b1861d049e03d24b9c5890b662bfc55d8b01155257c45714875885e3e6a2d9c83f0aba185c30a913727c903be1268789272a4d9c2d984a502b62bfc5348a3315c6293c17b913910ea25ca04bc5890c3e025c9ab93670c7e03bc3c192050c0f2aec5548ae323be2a52077c5890eb61e242ee80ef107e15748f68c3b08da11a426b892081df4eb498a8b00812f162404b9395064e025c9b3936d049a16243c19205272a0a3c32186071c4e03bc41686fb10b21784362801b08020ffcaad8d7984f6076a5b6c6d72bed060e018946e81df190c2c48783240a4db41478183106203bc268860b299a054c0ad8035013e01f4027800b033651ea077c6430c7e4db430e80ef229e03d612a80f483074db4147883910b21784362801b08020ffc12a955b2736060c0ed4607a6da20cc41b85650ac62db4303800b0336512ca3d824f04aa20749f983f92729323689b87388307060c0bd955f03021f0c28f81fd04e62072363d5951431087e27f87f082fb573458040978c3e09342c486c705e6213c429939526ce0ca49b68097043e06cc129817d02f635e4a2540978b1209349ca832926ce214c42782f30f1200142b281d7191a20e44b991ed187611b424b8097124200d4a0687b50f764dde145828092e747744b98a37160e2864aca8d5929d93e165548a3315c62854527819500ba2eea646d36723ba011c61d937692e747747c2421f966e093430f936726da4e548ee858912e620e415a821f049e09549bb8c3b191a45b29bbcf8515ce2ab45838a19157e565436b939f0a863eca7c2ca69149e3bd61b3929481eb08d47c280f4843f4d9c8ee878928963bd426893e7005e087c527809906ba30ec94acabb155225f450a4973906e158c5b6800b2926088c9b446c78f1209342c4936726da4e5436381b31bc2094c125817d04a21efca2583f90a3e09fc9f346c78c86) (ReplayFast.packedGroup 6 0x5082954c87d25514c0e0049302a6431b7c99045fd90c617f291ec009247946d642091b49d8b32ac7624dc7906e371aa18c5d52ab1264e2aa8992a82f203cab953f7851e54a2945c29d25154fd62de946295572aac8a54c5f90ca317a7ffc2551ffd2c8e4228b22a40f1554903520b8dd6482a9e7c75d1095496e27f925aa46b155c91a521190824842602c83f18092f2e4228bcaa76b0ccc9fb53a587b2572a9cfc685273d4dae37895dca6a31a24ae352d18c8e548a94ac2b7276947c64199492a39714849d251c9855a4b42893c585224d43ee42090faa2570d1ca36511d8252528a884c1292211438620790e08f4f09543d34f1d864a44aa3dac05f0c6e33ea243c7d91e3907263fc81c9271d08d604b84870f6a08d478a86411f0633dc43f8daf1b4a2ca4417810b0222215430c86cf0bba134429d4235846a121c3da8f1527fd444e37687d90e3a556c38f50e39066158c5d45065907e16d48f88738a06b2614714d38d157628549b88d069b6f2a745388ce3140d366e27987ea9737568c4fb47b5890e1ed44d6c6411f0633dc43f8255135a36946db83968f6b08d424387b51b36121c04b8daf105e215442b887f110609542b1855d1b661fac5c684fd09f252c4018848317363694191832122252e6e194832722251ed611a84871b36121c3258235012e1ed45cd832318f6478442e8831279d2e6e8ee93ff065231b442e85e323911ed6243864b046a025c3da91e120162e6c4b993fe97370c8481a936a8f6b187c11a8487012e47743da8e29049a2e6c41f88550b963fe6554826995c6293c50a8a9504d228ca714cb53192a093c129864b17ee0c9cab090e303fd2e6e5278aa9157628549b890248f6b08d49ff424d849a2b4a11ac487012e20ec42b8235244e56a211ac487012e20ec42a8b9b10ae0bcc5cc8b4104fe08d478a83cd0266505c30f864b0c9a2d4c5558b4516520d7412393f50f6a40247148ff18656302a714d1dd252a293a11ac487012e20ec42a8b9b10ae2d045cc95d3286246ecade8c99192a0c9c1948ca907c6146428f95990032179c44184ab27ce08d47149350890f025c243883f17f6121c68d93669deb2e046bb4d1b907e025c5cd88549a03346c75b4b9b907e2e1cac68b412382203c5cd4c8d952a1d9c5194b6d92ee06ac1038203051a076a243cb6d012e51e4243831d191a480c5e6885d105a20bc41885dd1a024aec31f8615268e357e279871c9a030b5416b81ad15ba56da64eca5b154a2a745578a0727f22a1c51294c901121174178953712762094a4f4c8d812e51e4243831d191925de0d2911c890f51e45b68ff9090e2bfa341d47509ce0082243cabb12ee1a0c5348a4f012e480c55491dd06ce32741b386ed2406472c50d842100ba0be4044871d1e1e121c80b861f153605642ee86cc8d0729a44bb809724061a0c5808a4f012e480c8ee8367193b3fc450a46838d062aba4bbc097240620ec18b90651136215442b8bf9078a0fac2ee82f3193a25dc3f98d5f23ba46ec52785191a023bd26afcd5f14c93fc61d987f580ba0be47f846839c9647745528a4127f22a9c3fa8a0706ce387417c8937127230fc4a1909d13f23f345de84e30a9a224c0b482130d021a0c58e4ff995fe3fe49b351f58bc647d27fcd47916da025c41d8b411136215442b8bf919520f1419485e712ee0ca400c91dd1032293c28c84ab08422aec7fc836714d13fe619482f315523fe450a51cb955e29548e58a1aab9b1784ae655038bc20c8c42e5479a72a4efca3c8b6ca9e71b3ca818618a8f3025c41d88550bba0c5c44d827f28620f3437694790e3a1c7c9a394f2ab9b0cac42e55cb9a4a0bfc4ff55958dbe2bd2aafc1a51751556e9a39555a8fe53ce86c87c2a9db0c8c4e054e1822604f2a3dc32b138151be55088b514e12db65b68afea73f157441f91ed8b8e2ee62da914d23d92db65b6883f1772171c995c09710a92db65718a6916da2bb2901c5e11d71472e151836705f23fe25b6c6d717722db404b91cb2406217419495f6a4071b5c2f095f6a3971b5c4328bb916da025c2ee885d05e60c7419391dd271a293c41589332387279c5195157a81a14d401a4b6d95c629a457691571772025c5b685e12385455e8ab8bb90bba025c8e1c85d06560c8c6055157a2ae2bb2671c2a305fe338a8abcabb177217748e186d710ca2aa404b9157064257428abcd7b22ad470e5dc85dd012e21728abcb0114fe28548ab8a4ea18b0c3c862500781120c0c8034d5588ba4caa692c2f505f2280a5dccaff26ce20ec9df889b0fe63494179831d064e29a45718aed149e28cc36b89e70ec22ee468e4d25812e32366fa9366973715742e58035026604dc646861c95d70a8c4a989371aa92b7601f810900ed162636b842f1acd09365688aa115ba291c5158ad50ec254fa11bc2f7238507ce1c58117277503263b38a2c812f162404b8d0f012e16240f980c9046e55fc7918b41173236bc43f85630fb2307caed91bb02164dfa11bc589019207cc04b8f23193201ec5a982511dd650c2064c589012e07cc90180c90c8233dc43f8255135a0e5cae9810b282d032604b858903e62e645a0827f0fe61d6c9cf878317360324a1883cd0266505c30f8aed15762a545548ae3085e2d2c6928cfe819316249cf81f30f062e6c901809716822e643f9883b0eb6))) (q (q (ReplayFast.packedGroup 6 0x63457641e1880209c41fd418d84b2030c18e8b0115760a8c5548cf315fe0634ad2903e831b0f6424285dd1da221743ad854305462b8c51986d70386254c4768ff5123a24dc4c189af13421ffc1788d070e6a1f54046808b11ca4e0c80688d5031a004c0f04b9ba5761002481ca69149e2e6c25289029737293c11a86890cd2240c32092251b1a4e845809441276a2e6c4494cf390ca21ac5834903920608d2670c93705d92e3e0d5897716dd1cce3998afc96df081c101826f03b51cce5768b8f19c21ccc52795cb26ce1b7c36b95cb0daa08d441d869d0d3e453c67991fd16de2be2679d5af046a1a7434f831d1bea1d6c41d8ddb0cd22b8c6de877d00f6179c2408ad70c6a2bd45198a951d7627240e18f551306261c5f489b319f61cdc02887f31a622274ac1802519e52dbe8de80348e672bb4527873312e7030c9b34733818608d4334869d0e6629a2061cc991e2a030c4b94733863a37d4ad78aa915761d6c41d854316de36f43be873310ca5742399d1fd146e511454c889d0386261c22e87f313661ccaae8d5a314662a5475d94bd935e486a5b7c54315fe2194a5e82a3275e2dbc6c354bd95fe219431a854315c634349d78a950bc62852670cce1171e293c9df9227094a3632670caed14d22e3c55493ff046a19a441d93bf19c22aea6f2c3211bc933865279227094a3384a5e5561a956283aa5ecaf510de5742670c32110ae1d6c3c18ce0a957341c6898ce2a75f0a8cace8d069ad309f444e4b8f95fa0386a5e8b8f01c235a45344da38c82368a6b4c68b0cd235a457695cb104e1b5c55493af2b4a2bfc1b38abb152a3d544c18c3f295600745198f69142a3b3e0ad83291d9d52ae3bf95e8a75f2b8c3be920315fe0d9ca614ed1864e1e0c42e4ecf8bc244ba6b4c9030c8221fc57686df2b4a1f6457a4afb95d21f6457d49038d124e52070caed14d252f45c786890d0e19a4070864110fe220c12a890319323c545fb8d9b09fa13e45548d692b6e2aea6b4c6870bba1b4c9d783f110ba21643c1882f293e186c24180072955240e320887f110609541ae829d056e36941cb8111022a2aa4481853b0da6178455d95e510d62a6cab08d6892071774767938d12053b3e3e3886b27422a143ec8ae91d9e28e43c18eada2ca2152481c29d105624fc48195d692230cb442e4903a3ea530a070d4bd171e2bfc3448669272a2aa414e85ef10ca2aec2a18907121e3d5454a8865053a2aec2a188eb136620ac48888ed12522684483890f06ce57a43ad877d0f062c045198ae32a1e06543ea95051da2236c756890301c20ceaaf4d2032985579614e903eabbb3aec6c3558d80323fda6b4ca851982286a5c7d4bd171e2bb4ac695cb1ad24d9aae7cd131c3956369ff8d698d3a1a7cac68d68ab97326478a8d8c9bb7376c55c558d90761b7c01a83c5113a203c57a514fa716376e86f80349ad31a7c34e93bf10761b7c36a80352b4a2bd43ec880f273622725c7caed297a563455d8a691552150c5c7829d1ad24d9c64c8f15192a4e843e388eb16ee453c5718ddb18ea28ca6b4c29d0a8635a478a93a12b8f254c4c18e289ad32bfcae38ad6971f29a434e869f155219a45c78abb065220ec6b48c9910ae48743ad85e319c135a656b8543065220ecae591fd1bea487444e875b0bc61fcc6b4845d1531572e2a18329053a20ec1b388650c6a23b46c389e91d7621ec4e080351ca6437e1e291bc971f1a7c34e8669056e2e3c77e8e6d006a325478a8c9910760f1444e827307fe0ff41938bf7071e1e9c0db84f323e2279630d89e521bd2e3e55d883b0a862e3c01a91fd143222744078cd715f12e3e2a1829d10ca254c4c18b8f2b8f0a742a1886511da25d431a8ccb142956a66658a1aab1b29a4a5e8669056e2aa49df93ff2b1a20ec55d8a7f2b5256dc6f48c0aab6f2b8c8e88ce09bb7178c00b87831cee1ab409c812f1bb556a6789957314662a5475d959299c32b8c54a842f1eaa34346708982ab1b52f4334958d14fd30d667e8c35204956361af94c2aae70cac6de4ce193463382ab0c92918e23d52aadcf312acd55660038009056954ce27c853caa53283445a8a02aa4f15342308d86aa472acc45a8a72a9ff146483654e3851e06a478e49bd937a23aaa64c5df02a21b3248ac44300510b0646d88c51172245402b82bd05820c240cc463780be18dc2b754bf80be15baa5ec23515f9517e2ab945ea49b210c9264aeb90d62baa173c76305cd4a6e41e929a8feb0a6c3fa52db8c8e4b6a43ec87d1bd5491e1c59246a9771f84a934b4b8ebe2d2a970c47725c1508637c94208bfb15142fe4fff8f4e3ffa8e0c843238132ae98d8caa99df201c67786f32186311c421889b0d4600d413b87c5273613cc4a492170eb1528e403883b11361a243798693113a04ec4a48f29006a09dc3e2939b09e6485a11ec76104790b0e18582c2997721b465d545fa8be161a926c5c5249927d63b289f4a3ef03cc8fb529b8dee4a6a48fc30f123d3ebe2e98faea93f1b04a9954938c8e53faa3cc7a72ac151d618494e2a8db0efca5d49f1855627c2a1fc2b129794b6ea1f92d0a31b1bdc8c652bf822e4b6a43ec87d257d498e0139262a497210c92552478046491a7f4c2ab1fd1128e8fe84a2a8c70efca5f41c18ec20702a0dc02728354b8637a92e0a7cb20fc9f254219066) (ReplayFast.packedGroup 6 0x1bec15895130fd21f1c3f9919981ea2bb2305c29b2331130605296190dda1304305914b08925114268853b0d9e1b249f28159109a4dd401453e58c16511426884c127ca20dc66e8d8b8782362aa22d14b16f24e44a2286188c171304376864326da405c11294192856182ca455619814a585e06193948d8706b43615601a6da2cfa4e4c00b0df2134c8a5863f08a227b44e495bf0901535e30f946aa86718647f5835b268e089c0bc80352222130c3f653e5a2962de48d4800aa6eb1c84129871ca1530a6c52749e5957e2bc454c8a1907ba28da46bc69b01e25444458800a8d3700bc0189416849b0cac71740c38c8233dca1991b1070e2d3c27c8b8d0d9e1b249ba85e102b90296052883f01861a6411a902d014a030c34c8235277e1a6441f8b9918a2227c30391bb174e147c9f240c3a6ce535c9ff80a5049a172c46b90a9274208d434d8669107e157464a80c31dfa31b442c8ed110aa27948ee8e6d05e61d6c5a987a71552093c1fe83a316023634a208893149e2b8c51989f7032a15aa126d0a9014a235c11a869b27fe20fc2ae94d726ce32540618efd18da39b48ee89e516a61e9c1278401064e3fe412649e591060e3c6cd89e4a9af535c9ff497387ae25ca854d0a927fd572e5348367149d545e01280230fe14f5627f87ec9f0b172c41f855d0b6216d423684691e921574005944f2a2e0efc8fb48d791ae4d9a6c5c3bf006925ce40e8d8b07f1235e4b993ff014a20fc2ae8f15193221f463688d707820efc7c285cb27aa58027c2c0a527fe31b44b9887d0782157441f8c991e2a235c04c83bf1f0a114c9ea85ba9f0b4ffc4b995f7018632640528c6d2b963e14576561594a60a6c5298a192c270be468f4973814a4ffc4b99366a8f3076c1024973864e32541be91b118da2d4ca3c828f12e521f643e91b0ac072bc457386d72c055846075953ca3531bc48d4553daa7a0d62618cad314561d9c61853e58aba4f9430e56038ebe2eca7a4c2b11e9106d60da8b6eabd715742d885b52bd611b4b0155e98aba16c42da91372bd1583e25784ad09ea14f2b06c9392bb1582e5308aa114ee2834523835f198158263c1960786563d72b02c77f06422e3ab01cfd123b718748ed8616ac0315742da95eb1fa20264affc61d0c2e00c48ed55fd895a104c8a855fb85ea0bf450e4cd3949e0bd466955f9822a01f2afbcc8d15d9247e0e1891eabe72bb45278a332be351d457a55ed83521c7aaf5c55d0b6216d420a95e99fa21872af2c251036d57762ae85b1226e1852ae8c5cb2ad71e0c42a54e784e60812a53c25507412e4e12a8b92a08f20fc823514f89fa1142796c26915ad3146ab5943292e710041e090d4814b029455d42379f6633220afc6d70ebe3142052c0a510921ccc0af8e3106ee0c7411b83c31bea518c1fc81f725a908de052897302bf3cb405288490e66453c11b883b0786227c5e0889d0d3a206413995b7155220ec1e1889f0cd22bb4a53935710760f0c44e87f31b1a37d490e83f907fe1d6c1bd815f2282178ca73946aab6f0f0c1be91b10c96559e6f7887c846f4d9c56b8aa9014a212439991b1192a2d4c1278efd229e3cb45808673046e0ca4a23ca4f186a285211bc37d1b1a0fe420083a30782057c5768af510ce293c33995b7053637a411b8a32a29f3cb405288490e663c54a23883b229d511e05290a99e2a4d9a796c0a521520c74424873305560ddc16b8e31035a3724ab3883b2b5e0f0ca2380bf1e5956462688b58ab070ca42f350a995522bb40528c992152559c41d88490e660f0c44f866915fe150c57a86df10c2293ca42829b244e5772854c0a510921cccab3883b0786425c3038bd1a15200d2260cbd10981559e05294d799324d9aa22c0eb202d13065ab84c0a44f0ca44e04bd18fb6535a052c8490e6602949138bd1277e0aac1c18881110636cc5a991e1049245241e94c738a8631ca913cbd110921ccc05293ff1076489c8a753f1a30606c4128914897271fc410f8b92a643009401187eca4cb0aac88f912105ae06b492ecadd13e13cb6796885689831bb43ed84cb28fe4e2469d93f1098218740799390a3bf1dfc19092569bcf1df46f350b58fb64822849c72303de1c7a810cfeb046102960528bd190921ccc21493be935732bc29e46078d3e0f2c44f44299e460b0eabf8b4e814b02949ff414385360eb417a8d52814b2b8c52793bf10921ccca19956b0f8e29fc56b8abb15520b0c4cc8d8d15da2bd40a1861f11060d7421480a514660c24a484429ab6e2a5433491e50fe62e62052c83b1bd22854a6180a50cd2424a0a1c54323be181c5198c75134226a44d58bb718e2233c49986371e621d845198543204210c42148bd12642497458d8971028619d429686b88c0f181cac18de912fe2854480808921690b0e6c6854312f218dc49688fd134a2bb463a8a332b06187c441835d24ca1d7c8e882c32889499663a8a330e0e559c2179265288a2a52ac1cccb0c0e51166f48a14a86750cc43f53b1879651128a7d14f1712511401a9097a7620acc0799096a88b03c4458802f0d3e5644a0bc4d311294ec6407822b282e1be48dec4d30f89453e34e90a909a220345d08b572762187472b821f069e1f0281fc7a11a693fd614d88f09bb71be48ac4d318f420aea46ac5dd0efa21720c6c2350d161a1c3448669006a)) (q (ReplayFast.packedGroup 6 0xa6c42a88590eb607bc17983290692006430f837305620acca1180790016075c979815922290dce34383731cb610648ac4373a93e12a429b92832a5a09b41a9436f8336029407a85dd1da221f414082970fce1984a88954725060dbc416883110ea0d4c07880eb1bc200a4a1f933b0016471c01a436f8336029407a85dd2a8e4a0c768887d2a220a0414b87e726ae293c14d885510b21d6ca6782f306520d2404e861f1b7e1b2429a803503f64d6214bc19b014a03d42ee8ed110fa293c5548c8f06de19a434380350456315c14b80a110620d4c1ad835d1bc64794a6042978336029407a85dd1da221f41408c8f06de1a1c01a822b06e61f1c62b8669052e1d6c527829b15522164179832900320d2430f83ad106a20dc158800b09a6186c3e2834704e60ff409f84a708a6527c2108a151576150c6828c28894f293c50a8abb011201742a1859f1f6e432a1d6ccdd1bb614dc27e903686e7315ca898b3900150dbe05280f503360a5c3ad85dd1da221f41408a4f05365444aa3928319ba3744418800b10b2452c6a082f30652187c3e3834995520d245808a1510be2aec576897d00ba150c57183732ad90d265788ae7146e54e436342978bba3b449018855003220bc4188cdd0c7e14dca298ff6850302940cd80f50bba3b443be920310aa006441882810d0e1a2c7fb85370d824a0c1fe835304da00d2140c5dd0efa2154418882d1da2551c941887516b20d4c0758439133a00a4a758f6a833702940cd93950c820e0c44141d78a6e131c280419b81ea02940eb819b052e0a049ca8641110621fc99a8385169e0d0c27981b70c3620cc9a98b56852f075c1d180f5014a1ac42f792650692415c14b436daa7a4524a124349957e2c1c5418a5314320eb470e836f06da24dc5f486830d8d075e07a80a503ae1c0214bcabb1552285492a87f5149d075e0eb939485031e0cae641d7a6c600cc0cd80a501ea1774320888310fe31446f4835d070a2d3c3e386611b360a5c29b84fd06920a040eb80090906129c3ad8c9d15e62a145748a55147257eca484c9dabe629c464e8a788e0349949ca43ad95060eb438051c78a6a119c8e39438a6c702949ca933599e2030a932c5dd0c82220c1c38b4f235714dc7f1419b814a066c9ca5199abf254f2856d0ad14e545ce62b800aa18f1bbc378800aa0574c84a534c8f8d16235a62bc2b318ad066e320819a96b31c8476a899d22e5032664780c9151d0d26113834916b12b868638ae08193032456f47e9906220b411587e8993b29ec5108a3d2a7e29f24b9d36d29b121d6417902b0c2d1c0655f8aad14a61fd450c42c380123b520fdcb79044e0874a6c800a81eb029442480f501c2240c52781fb031b063453441fb814a21240708903149e0c7411a868b0d0e19a48cc801b23565814afb8c9d03f62aec2a1936e83f71bb40fd8973058609c49cd840102b2405a161c6ed07f60fe40ac827304da405c3df41fb8dda4aec1c484cb0fb648ca07ac0a501ea1a1c34582c303f61af431f936d006a0a2e145952c83f7029407a86870d160b0c33491b110ea00d455483bf28c62bfc580885f1576150c0fd8a151a0e260c5f48c3f149e30a414d805d05f2254c15f870115c507ee901832902b61784897878903f60ffa43ac0a5058603d4345866919e2518c1df919910ea420c92ec32728b54666901832902b61784897877f003921d61ae88750efe480ca624875803a3b3c84142c3814a0b0c320939485874e5443a8b01058621fc3e39441233147262f0904513931e2442a487598a24e52260d5a515d90b0e0cd9394836b24a469a419b8586220a07ac0a5018613044e4935729ae029406189c91552130458093352c322de443a882f0c2e185407880eb16b62b740cd95f701ea0ddc18e93ba833720c4193819b06ee4eea0cdc01b16022aa4330933501ea1d6c0da9283005251b414791c7040e066c00541b5804e130c0da8035077e089c9b14b5b82b617843664875814a030c4e48aa909822c0499a961910ea57dc3c48bcd01e921d6052961913922d6c0618aa909822c0499a832710ae1d6c07a82ab1c620ddc0d382d7033a497207acabb0a8636349ab80f515be292c548829b10e903d6a20935701e92d6e90185e1208a1e224e4c4c1014a586406189c924ca18fc9b692cb003a39448e48b5b25970c9c3bf828f0352480c00d8206a4cb20bc41686170c2a03ac9a38b47109a4b2a5a3d375168e1c728f2c32902b6178406749c989820294b0c80c317f200744e4863f1ca22d6c8e4c31d235649925add38d16b52726052961917f2007426080c313920f041df8e51239215045ab94f116b547265bc91a90c2a471c00549c996f20294b0c8bf90982198406191c9235253544e451c9814a2de400e8e51013a36fc2a0883716ae50cc56e8b5b063a47225add33516022bb4a2095f7149e0a6c55d8af51c4e2a524e4cb79235220e430b861527b2075c15580f101d60d443c5802900164ddc8e3478b804e13cc5ad44c1ac32029406184c123ca187c31f936d2506558c3c593e510661bec4e453e5a8324e463e3946a8f174db4ab18dd10f1627228f2c0a509822aa4b0c8b792296002c15893e507460f041df803509a24e4430c8ba10f8e0d0c3f985190d9e056c1f58add142a0b5c55d8ccd147e29248f28a4aa7cb2de48a5800b045a) (ReplayFast.packedGroup 6 0x74728807d280906365a1800a81870294253818d036600c4061829700122dec2ae8d43183a0fa43b887771c9e1f9c00e8ecf089a130c2998e3102f20684904460994922ad470e8a0e8a672d64527444d856218fc9b68609250640aa1f4c2b10012029441e828b10ae21540bb817f0bba438c22687e70a660f8c1f4825706b24db407584c3005114ce145817706de50fc9b68d408987130c2994b9f818e00625bdd057052d2d66554938d163f2b8c50a8a33218a2a52481c4792995235e29a8de0852f0294253818d036600cc0618b571a860a5c3b887e703de2c7c00580f30c3a147c711429796ae00cc052883d05160dbc30a861d0c7e4db40799283001611d420f874f0a32235c228829725962dea46bd2030bba12bc7688018843b2abcad48ac0836740dc26888092b5a2d5c9b68614831b129c052818d0366002410e855d1a86307448187710eee11ec5ac803521ee518caf288d696b30ac40048005005e0f0440d86c2920720f459f88550bba11ea46bc2b102ee05e47948fb706a5087682b81b396ae129c061818d014a235c3b887e70ef2363c5a181b30016350c4b9933b06f200d40788b4300161de43b88d8f0366030c3f3861d0c2e10549b68b9f043a50dc1ab48d7831a129c06180a5107a2d5c59f8d8f1686002c6f1840d082a18fc9b68895005e217c9ba87e71a864cec9418def03650636052883d031a00140048b590eee34142ae847b11ae00d4405947c91af0294253818d0186240c46b4b59814a129c061818d11ae20f45ac4c8f891e1b2a46bc8d712f92d6642f890387824e520c6cb57014a2d643bb8771094e030c0c696010a76323c4818b792ac600d43d390529207240c00584d313d9323eb008023014a363c061802f0d36323c00591f7025a01f42f086d096b3129c06180a5107a2d5c0c6960116b2323c1e08d4296b3217ca888b5900161f742698035101627b26a1d617094d2d0e0798b4316f1199e0128e2c894f029425380331a8620cc37a86f70de6002c0798b790c3a13c46ee8e570cce08c408c91489bbb129c6a18833014a1bdc37a800b01e618745bc84f10de600cc0188ddd169e45246ff8deb07a9431e0ca8a329a87350c9b350b98652273a81bc4d1206d415e158935f014940de4048ba09a87350c15880a5107a20e481b91b10c1240c281bcddd26fa129a818c2b10c962d4c5a7902b84420d62711c51b2101350e6ee84a7014a20f45ab8f85107253940054b43ab0e350a253c4a726cd217e1d68949174e1d42253c0a510be3774052883d1f0a129c00482b126be370c5a18fb71c461ddc23d947d1e5203c40bf8359169e192c5c686189c47377405284a705624d7c5a18fb7107a1d444a480f11c453ede13f881a9c47029441e8ddd094e0ac46e1935f16862cfc229817f06b20e0c5a7864b01ea2c045548ae315ea219c36c8a4f05362aec9b892c296870ac491f95df045a22145a18358894f20f47c28b55107a3e147118839069a185c30e864d094e002c20a8b9f04fe09ec79444a7894e002a7c2c5652599388e41e800b0ac620e46f1834d0c9a18742538415167d378e30a861701e20eb420a800a9bc311bc9224b1f88ea2c7a6eec0a527fe36fe6af93669b1f0aac5ce4d5f983a21f26a0c28b1bba4a0c28085190a2a1d3a682c2b126bd327637b800a98a32abc54d8a551472286c8628ae896b3235c8298034967f1d543a7827d10352bce41e877903a21d524bece751207202c01a485f8de6217c3258d4325b1217e0528b7925b11c06235923c8d8f1d440e9817f27d11b0e41e8f2928fa05fc9eb46839e5a2aa2253cb291a810eb63aa8fd70e9d0dce23d894d001508d6375847b046a2ea21b7c51f0a361d3a145c7510a461d5211ad57d0ea903d630c8d8f09de357a052c0f5014a1a2411a8317079620ec44d8ba7205a030c14585dd10aa21643be8b890a6a203436486d10fce190c0f7815d018e12a2145c0a501ea1a2411a80c3051620ec44d8317079640b49cf91c91712203428f851926ae535ca79428b851603d40528689046a0c5c1e583c9107640b444d8349006a147c28c94f3052e18fc321936d0aca1b0a1a4c323175d0a2e05280f50d1208d40618317079620ec816889b051617845c4880d0a3e1464a79936d052e20dc2b18b570c1232940d18221222240ac1ac42978c3a03cc1a690c710710a2e3448317079220ec44d88550efe01ec0ec8b890a321b249b6828b10662d5c0d190308517147c8d4861d01e6431cadf42818a2a1b420ebc783065642e20cdd28307f50636013863f167d03d605280e1107e1a142e38235018603d463695e91f0a57aa07ac0a501c21a14b0b823481c3029442480f5033603844818a4f063a23540c6419b814a066c07a85dd1da2075c1558e3106ee0c74a3192d511aa100416b918302b62b741ac41d7814a066c71180f50bba3b440eb83c1077e0a0401a86870a6a1b24368940d0c3e4db40ad885910ba20b43ad828b0f8e50649ab428b949e0a6c1a482f914290a061df83c10bba23549e083bf0782455a0ebc0a5033603d42ee8ed110fa0a0414b87e706de1a1c345803503ae20c4145837303de213ca3692830c7e1404369954f293d0dce2ee8ed124065632145c5370d824a0c14596110051075e14080a506de1a2c0cd80f50bba3b4443e8687006a0a5c3f39357149e)))) (q (q (ReplayFast.packedGroup 6 0x155c896807106464bbc2ed8323161e07bc42d4c578bae30da5e8cc571076415c303909717a2315c82b883b215a41c444d50ad8d3a2e22838c80d1711415e41d8d4b0ba61a249954c618f4e094c63050319efa1f04388cf7d0e221f1262bc4cd1076155c62b869d1136147c30a863d2061414e2ed9044a06f0c84a905031ab824efa62bc83b18ae206492f889a9a23393c41483dc883b0f3444c81330c3a10748ed4c579a22315a817c71103dd34462ab863d19d61a248d04c57899a20ec62b889d0792344262bc4cd18ae176c9df8f59a0024b4262bc27f04f2315c75884cd277d3ac62ab86472ade220c80090ef0b1d315e2668c571a21395e2eb956a9ca3155ca26907c9a971334688cd0f277d13362668d111a371a749a04d11899a308e87d86039c5a00d2266d1851076133436a86030d3a40b468d8097179a37d442a83270bae2aec57691dd146628547278a948c07180c2669031184638b48c2883b006a0f1486f8f59113e227468886690d3209cc6a58bd38efa2f4a6a5ce571a9601ac84146039c5a20ec2ab86030d3a40b47584603a05e13348188c231c5a461441d8035078a3d6444f889d003219a434c82730832180c00586f11ca2175cb0791711a9539463c48e568c07133441d91851c5a00d41e2889f0d32106444e82730cd2308c7ac85571ca2180a818d5b71b6140be59b84cc984718f42e98689062e41c48db44cd9c5a20ec2ab8839099a00141588c23006a1a74758c89b0a3e475a611c83b1c5a1334611855710720ac468782ad000a46141e28317113e22747ac86690d3209cc7589021a1ae01d2611d0df006a1a748df44cd9076155c41c8e2d099a012c61190210d3a407444d8645240940862ab883b1c5a133441c804b18460acc68780411c6e001c8c2803523b60f1433486990d1222747ac82731d63352c42a85d72105352e2ab8d4b00f61f9c0f74d4b8b1e163486a8d4a9847437c01a869d18451336716883b0aae3ac434e800b099a40b48eb4f859c9e11744128cd49d6338b48c28eb1064e46dc01a8f59864e20ec1e2925d051a227c1ff81111cd93ac641d85571c5a461401a83c500160c5c44f889d0cd21a641398e510902180e3018e57979a420a301c5570f123ac403d86030b1e161c86b885325e939468c284370bae56bc9784e4f88ba070c18180892312486a716c69f078e2d02711c2af1739377640590fc9b7f11ec1d64d43907a3d626a0cba91daa06bc013844898a30dbc20a83ac96f302945bc81ee9727296c9c38a5914c6299c217933096f742b45384b5590161f1256cce7f14d1130e052883d009e181c261497d801200d423d88131ccd240e19189ce8d8f1bdc15880351712204c363460f87925182261c04f09861a74052883d006a204c6cc44c3814a013c228803510222e62228c3c92421063640884750e9d013e05280c3031a1bd437b86f3009e03c409d83e8816f1bac419883d08e2172cafe85b710b602dc00c404f809e130c05280c308a21a5c01a83bf1b7d1146052804f0986063437986f70dea030c2ca800b26ce32541be8dff2291013e26180a5031a1bac37b88351066030c3428687183a11443bb801d1d9e027c96c80f327e200d40278e312331130e9ff80c30d0e02940c6883525b203cc01a953d272a19045a784a7971a44f2228c0a5031a1bcc37b86f501861a14343845108f6129c4a48fb70ea5129e25380350ea6002c13a8c56894f42bc13c917288a3029441e90c087d300bc00582b3052d0db6ac1885684df13ec228418d818609bc052813b031a357c345936684df030c05283e904de158c2b2855d06da002c81b86ac86db183c2ae8563106e029434384c316ad09be0c683e91e2a030c052826f094e1dc41b68903206e00d2481c0a5018606341f48f1504de129c3b8836d006a3c543b8836d0ef220f446b44a7907a18441d684a70d5909be0528f15107a1a1c137877106da00d2137c68710be25f4343826f15b10fa60c680c3014a20f41f48d5f23620efc3028035215e40c429090810c210fa606180a507d220dc2b185650aba183c005937b09850fa61f4936691af075494243e9831a029406186851b1e0fa43b887770ef2007476785328d873c4462843e98186029441e8611006a217c0d083e9106e4e8a1f4c0a51a0a029441e80c30c22217c01a81a118ae06cc1d6818d00160fa420a86c307fa1afc42a46c3814a20f40c692830c7e523430d46118a4214943a7418d8186029441e818d1f0a184400482b126be370c30784c3005e04ec458881b0d8e40bc3614611814a20f47c28b55272a063406186110d164ffa321cabb271a165a308c0a5018620f47c288390c86002c01a89030d5a4bb4970844d0c222e2c1ab8b5311ae2d3a308c0a50c0a184443f841f16f313f490c49038c8233dc5a7912b11af131c30d4643907a002c1f483ad0c82105467b912b0c35130e41e8035044e0d6c42f827f0eee11ec73344a788ee50a21b6d053101608ac3e2861109a62e4c1b6444d84ea09e479443e98d5a4bb41d64297a0420d6a137c80b04561f1462b955c836709cc1378750834309d413c8750831b030c052883d00664a1429085250e9e1de48c78033006220dc5ab860f22b5030e25380a501861bcc37586f70dea20d44198d43183a063405280311206002c0798b7927e2190c64f8e3111ae) (q (ReplayFast.packedGroup 6 0x1d49a18ea127b53dee3b58a329ef306545274e518f4e4982715cae7189a2bc2585c03109a2475a528d295161629426f1c7812539362617d830713fd271602580750aae27149d593430c7a174430a86c90a6a36249e849c5a63627126e2c2af05ad36c63b986eb26e9146e28d841523b5363eade8133114535361928e2a9a6f051c17f90ca988b1bac8c947a5ab962bfa3d1c7a30f492716323956f10fe220c4e282550fd52f4657c86d915cd2e16235841e964f1b548c98d8c938b155c22084f32926186a079c3c5101e2282025c04b00ea2bf2025c0f32b82012c03a8557268618f45fe8b270c2a128c26588a10a76203cac786ce936306b477540f3809601d40798ea127550dce370952681e71a2403a93da8097012c03a83732b8203cc42193430c7a16f4aee40f380ea2bf41b989b10c7a2e147d88bfd01ae155c30a95c100962f040798745188a2bb457a86df14d2477457f8abb152a28545278ebb0ec60c1c991836713b2277c61f8943213a26cc7e68c5f0a9a1cbc39a83b113892e161b995c100ea4d3a4d8c07506e641f22cec75f05461b7c430845d06ce21ec4f789a5130a26c44788d370e6a15342a787f7170a16745e84c45aae213bca44945d1b124aec44d851327760fac36741fb8ec62a52079c5570c7a18545fe83c301e6416445094890a3e20642c3858f03f609cc2ea835306ee4082601ca7f1576338c50a4bd18ebe451c5a5818f0ff21fdc58e49c58fee2dfa401c9c51005277600e80ca903f307c014888504a21c7a1b9c07527564c6c03a8bd106e601d49d58db110fe220cab786c79b663ea22e1c2551b350dce03a8bd100ea1a249d591b127b50ad680188828097012c15a86991ad9012e15a85c3103e204440986c710821a64025864700ea0dca025c6eb0aae20e430a861728ba40bc025957125da52a2363c84122ad170e2e1864700ea0ad41b9c3732685170e40f86c7056a1a6442085570c2a185c7be9571221e04c496c8c030b6a11dc00585c32bb6009c2ab8839055a3de240fc9dd05691b1e15a8373103e1a6403a855713ba20445a192d92616210430b8de301e21b1a4eec6991a990dce34c88410aae4fb45fe93f5026211e423b8ba506e62e246e2481f80ea4c2c4ee47a3903e1e8a4eec2b50d3221042ab86150c2e3df44ee8c450e7e52a47bd4c458d3239424eec5570d32185c420845101e2311401a42b5856a201c42089dd113535b64038d4c93bb0ad434e869f16ce2774269847b21a2252486149dd8de62d5413b90c2856b21042ab82b51ada27746c7863d2b82185483fc6eb06de362438e9321168d277615a89dd1082155c6c7863d0c2a3df4a7c507dab824d0a6b6c075281635b47518841056a2774a7c502f801205ecaed84f30e453a8e38a81ee9adb01d4a058d6c9b332104409889a9adb0ad44ee85570c2e35b46cc4e51908239426c7c0751b1e4d0a728d585114536664208d1b113e04cc01a4d8f856a57026b6c02f1ef5352e420881303a21d448cc8752856b2d9c34e8d4b0dea11ec15a88410d3e204c3a989491139352e15a869f0d3a21041d6885f174a227215ac075056a2f4632393aa856b1a7434f82b5006925f62798884856b210434e869f12fa1a244ee8075056a1bd4375902f28be002c8a2907c856b204c420869d0d3e25f434489dd00ea155c5e88839056a11ec6a5947c856b155c15a4bd193ba2f4403a869d0aae1e3c3f3946703de11ec20a950697a3210434e869f12fa1a244ee80750aae4b6c41c8bd128ce1e3c15a800b1a9701040258e50856b001c21f85eb05692f462ab91cb081a1054a24907e93bb21048b88451113620448ab49218dd610fc8d4934a831b210437a818c899b053c6b6444d83a24bea03ac83b00ea175c7518bd080eb20ec03a86991872453495643739242135c8ed802523a501d65e884cd0aae01d4379880706e6352c34e869f13ba00d49e3844d1d661c443df4d4b900e1bcc41d930f23422aac23d90d10e9e463413d908093bb01d41b98bd10aae2d8440386f310761a7434f89dd12fa163ca2480412ab90dce5e8855716c220ec7a49097056643f40058b67282d01d65e884cd1076155c8c48d4b0dd61dc441c80751b1e10fc6cc91a123b64f1c6df804b0eaa00bc1b991909b331a7434f8dbe9b1f155c9ba872124e20b140bd858f0853010415a40759076155c5e886eb10721dc468284291b1e0acc005843f26ea1c7476a92712222163c99080749a9736646a5918917a220ec2ab91f722b244549f5800700121bd441c923d06420ad28accd4b23ee36647be8bd1099a20ec34e869f278e456424880351026456a6cccd4b23ee36646bd51f783de40043f351598c8a191c89d87e703de0eb26ccc55717a234146a5883b0afe346c30393d91b32204c5b34d4ba2b233ac6a5515b9a36226c44e869f079a09ec8ad885e9b33366401a51cf882a390a8e3c47b0e9d4686408959aa3331bd423d5189a2b246dc6a551738dea20e28acd15917a245c63078b66a2b71d4c37a91caa2b32f44228883b1a36455e3038034a2931de442b513da39e2bb27bcc5571ef144ae14e8a68a22b10349f551118bb60932848c051212143f62ab869d101a1344989861d0df24eca87bc6d70536486c0ca95b8a1af1bb491050c1800e002415a8e48a15b00d47eb94e6a0af01942c64b0f8bb6) (ReplayFast.packedGroup 6 0x12c05284c3294626b457f40f597ae1bac83f80f50bba187431f936d0ac611249ba424b84962bf220ec2ff142d092e30383d30d12092c019880d0e562c2c44d424b8c0e1e141e986890a362bfc0798d6d0d3a012c576803509464ec4833815314d220b4417883110ca56d4af783ef22fe092c20e8a4f15c64b1436b95ba8f0b181c28d934e87df093c12a83fc84970f4c34495b502a603cc6b6804b25760ff41fd828f0496090c12783ef06364da459c944f15ba04f23a2c1ad0e3d1a761e986890aba210c61985c3006a04dc0998c3b17b618742e291368a370f4c344851b0d3a227c01a83d30c824d44ae493928e57134440683d30d122e845ab96010c3a54749d9469f8eea3f9a34cd09d2a69181e57e83d30d12181c34c869f1c0a2e1a34fcaf515760f4c3448b670c0e1a6468d80970f0a1a7c43993ad00962bb4534938d0dbe568c15189371306276439582f305f60c141838a4f1466285495d951f0e8a0a3c9b6472b87a6212c584876503f628cc29a957700520a3c0d48f1d142a0224176872b0b351d1601883d30d12218444d906d0e8a4eea430c5190a3e00c41e9868926fe56ac367469990c21a6434f887310e9218645983d30d32210453f8733a0ce00d2303c69907a61a2430387330aba30cc45b8b868e67012c34f88730d320f4c344886116862d9c1e19059113e2284a88882d105e147c3998aa915761854a7583790c3e0d4c1108245048656fc20e83f908422c24179940696cf4d3434f473387a61a243994b438c0e00d2459c8b30d3d2186303886092e70c0453f48b7806a2e9c28f941f17b618742e48fd090eb00d45e0934e8d3f1a7c57f4733a6da18548e986168c0f0f4c34483cb01e2181c43a882f0c7e185a34fc69907a61a2434f95d307a64d4439988188d3f1a7c430cd1b00691cce1e986890a36227c32093510a3e4dfc1a18cf68d3f0f4c344851b113e19040999393171a53d234cc69915f91a761e9868926a2146c13f889e8d330f4c3448d990d3a21cc57686991cc2012c04b85c3006629a457a8aa9271a4d3c25182a322ae1b7c45088ed0fe609cc13e89290d3e1ccc7b0884b06320c1c1ff815b14291cce584876517ba28ca34fca6905461e9452782fb0576212c30581890eca07ec50a807514651a761e986891b321a641e986892ba62bfa34cc3d30d1236642e1803300960f2444f88a1105a20bc418851b04f22d0c1a9934f15da2bd41ae837706f21b7c4b9800b1cd2062457f8861271a293c14d82fb24f5170e619827f170d146e41783d30d12575220ec82d21250f4e02583d3083a029441d90c3100e226c8108b66883b4d0c45b83d380960f4c34c8843170e227c13f851b006a381426183c327b50f4e02583d3083a029468d85c3006a38b49df45c3a1f64efa20ec3d326850fd60a7957487a7012c34e80a51a36308c025869d014a346c6a583f516822e643f98813079a406c94485c30c3e2d4c326864b240a10748f0839311020f4c3e388370532187425989bc883b012c0528aa91026346c41d8a4f083a150453f91dd157629a457a8ae32b8621bc17a86d91e1e20ac6b38933207d0fd6025869d014a346c6a586690d3e416c1e690970e6629fc5548abb271a29a457a8ae3295621bc36c8a1512060fd2399caa915764e345348af515c6511c43786d91dee0fd666f83f48d3b4f6c64c869d259636346a5804b0e662c245e08af514d24a744378c55071a22045a9824f28aa3bf495182f32b76212a77ecc550c962d4c77e91e1071a2f0464c804b113646ec9f3851f23ae20dc5ab941325194b2e4208d1b21f6525234ecd4b00964f6c34e87330d3e32645b383c5253a31541c6888116a6093ca2a529d94d22bd44378d8d15c6293cad1953115d91a7634f869d253946663ad87529a974b2c8cc869d0d3e352c01a52cb8096130c9ed529da1f600d294ad33f07a54a263b886eb1e4655fc07a87a7201126f65348ae3271a2bd443786d9137a1e7a2e1c87f1106170c9c9526194e629f49308b74a4cb2acc56a8a77141a2b44151886f19c6498636c9004a4bf243c2cd525d92864de2922c0f123b5146e2ae81370266146c5ed4d3197d230fc698856c96171344416882f2b5a1f145858005045d48fe0bf81d4a4333c740bb81daa4230bec52152098e3a4dd49ea51e98dee274a8e9c0eb2b1146860d28b56a3330f0c1be889f110220c4a758b53236146261228230a2e31bdc0e7828a9ef72bf47bd8ae2a2b72bf4571876915292c865508b2115a1456600395b0a0d729841d28a768e8b1d1430b46758cea41aa8abcaf510de2bb436f804b2b75453600b831f0409451643786d91b0d44563759288a22311ec3ac510f8ee21bac1d650fd8de61de46ee502180960294379883b101e1a7c34e869904f609dc42f90d10f8a1ddc8f4439f87f20ffc94192bb04aa04441cf4d4b878a0df4810888299bf352c64843f5952a10bc1518d671f36187c66f83f4a1971b6466b50978096029441d869f0d3a1dc4375885f28c1352e3bc8d4aa0fb1b64a9d4cc7952a331c57146c791061b1c43f502f83f62bb2810cb530c0a2e2a7d8c8410de6321a66ec02f0066210498786f310bd27161fe80bd07f1146e28d861c80eb005c100404b809601d42ab89c51f6218f434485d117fa570430a84cb269e1b340a993cb0786416466e4fb1938a))) (q (q (ReplayFast.packedGroup 6 0x254049899307da1e0c3c080b1064a005c24b84130fce30bc9a193a90b5e1a3c9cb92008827024404a8093095e0fb43c1826101622f0407b8325002e320431d8c83051a09ec0fe93f7033a00a40058435099211a4209841e990700d41eb846d06ee0aac1ac8225045a00a400584351c4918ee04a8093064a157c005819d0c763f4c1eb4c81878a470401a4c2f81622f040488993095e0fb43c182610f02005c00484690abe104c44a84a9086a4aec01481a727ee50dc0ed4bc1864a01b40aa8e16912b4e5c20f84ed0a261362209c0910abe11a404a84af07da1e0c13080b1002e20b441a841322b212a428b803512920f149fb86ab0a6e526a24bc3ed0f06024404a809301620c9400b84970b5e11a425488950a6e4d0a44ac0b1064a225470b81550e992256192806d015a0b222d7d2c70016067431d803508da12a429892bb05a9125e0488095012612bc1928017092e02b40aa85af006a1d3421a800b033a18ea2d7c0330b5e002421a81db27ee00a22d7d2c724d9125e048899307da1e049cb8783092e4ea22d4c5451595125e5e19342812302c4192809122f601c4937814f0b1a551405084fb19bd02461f6878301620c9400b8091225e02840ad80ad0b5d0986025826081230fb43c19333095e02c41928017006200bc0488137029e04e470b806d0b52125c2418415178248046408895185e1972640c0970cba308e1c683fa978304e43658c55268516a609b82c90f0616a4a278435095214dc27b84f926862e6e1c688848b5304dc16481390f061e0400483f30b524d0a2a1c5450a862ac22d4c5370952327c36543f3833a0ab41c6935a87db12bc0588325002e0fb40188095029e2db48bd83f3001246e21f9c0b1064a0fb40a78e17095e005c09b8b6f05a60fea1f6c4af01620c9400b8b9b1c2e0fcc5e0815b186e16a401a846d1cee148c0508005055e32240ed820507da22847d545a981622f042578325002e0a3478e8205033a16a404994fa973712bc0588325002e01c4031806d015a308ca278b9b095a11a40504c23801206744bb8c81006a028423691509737513c21a92bb00520a3c64144af81620c9400b877b23de38b45cd803508de2f0425784ad00e2018ca278519087257f462180a097371dec192801723de02c40488137029e002c70b846b00da12bc25684f505934aecad080288163178c2ef80b10062346c61140b1802e0c94164877b1c5a02c41f980b5006a11bc6e292bb17360b740f38755106a50026e2c2c90ef6005c6e28e149c5b07441468204984702c4164877b07e60c9400b91ef016a0b746118035012204dc00592d907ee11ac0f387549c2b11bc702c5310955371605882c90ef60c9400b91ef0bbe178c21a800b0b5f0abc2d74d4b95962b5c8588aba85930b2419280b10b9a02d46a583fb078e37140504d4b8bbe178c68dc38d26850b2619280b10bbe178c16482dd071a3eaa164c3250bc6177c05885cd1a9638147d592bb19120abc0508137099a07dc1648d1a9a9720d46a54e058bbe178c7d5819d1c0a002c2e680b1064a005c1c68c89106e028409b84cd03ee0b2498b4e058162177c2f18325055e352e6448faa9a3717340d580b1016a176419280172576346c255844f000e56040504d1b8b9a177c29e80310142337e1579400990751e4611c033005e0a34102894907ed2f0619280171c2e12bc256815509ea1d3695d92ff00510b2619280170592024c2368469012a002c64180348b53076c019802f18450b261f98325002e30342d482af055a2dbc05082c9026e053c1fd45a9864a32249d443f3864a4eec00b85a907e608122d7cc89268516a6192883105b206749dd8377280220b4417801703ce16bc2d4884103a21d3498b800b17820f5c1ff45a9864a20c416c81e7033a16a22d7c32510620b640ce93bb2802005c0ad814f07ce37a42d780d10b9a337c0ed803304fa211c67bc04b0d4e228266fc3251062056c6448de910823eaa2d7c017016a16bc0e8874d006a14c425745af83b600ccb0785af1847120c5eec007014116a6192801723ea032c70b85a9108e076c1e283fe87e720c464483f31bd2385c5edc5df26852f06048814f1bbd2e4637587730e392d9e43f84f90da52d0e28c85250da12c2e3be85d724a126f603983230bb649a406a48b785fa070c5c88d1c9167220443f88ad8caa402a43ac2ab05ae4484039921e90c320f43758771051644523c2c8371e691cae41888370d1e47b20c0c181106220dc41a828b0ea2202c3d6890d00691a766b085b70d421a8c023800b006a203c71e4689901a201c23e46038dda405c39181ad034a48cc27880288a373e3c43f8115183d12f63758e1487a72bf402593a90cd222b464c83170d0a19041258c5516022bd4571938d15762aa452788670db20bec14d870511da254c028805d13ae260c50a884b0b32056c3b5876900fe28cc54a83251bbd0c5e9db8b008497190425e40f5955e4e14574404b8c06012c12580a507a6346c3448d990986528c4d683171076406c28d877101e9146e02583d30d12092c05286030a364e7c9c68317098636641e694a3135a29a441d889b0fe64eb49ab8af514fe2b8c1b082a30db226f447884b313de4e4c30f887a8c07092c1e986890096029468d8d990c0518fe53c8a0305464982303c6d92be9146e1e9824b0d12) (ReplayFast.packedGroup 6 0x50c5634ff1874e20f442880a524764594741829b056e20fc6dc8f931076381443f87d912a624dc55d8e1d1fe22852428c851105e0e9c7c986511f5e46e4a5988831f5321fc0378fa8a47748ec9128a4ea477195c6d38b450726293a531cab514f255845315233ab2e2274292889e8afb36a42be928ca43f36a40148885243313f42c35205885e28128fbc0731651442e2c3858b09fa1d5a122c3831106442c122804b23eb191c027510b8706220444184ff13e20aac00290d3168a00a47f4803f24c5434e0118117219d09161c18881110613fc4f882ab21a609246d48029252a045c0bc90ce80c70aac1c1832322160b5416b84c300da018c8fa82450052220427f8882a3eb0aac1c192871b9947be73b960e93e30aac1c1888111062f5460f87e5021a4cfc0d289f0a3c30c7453f44179d6a105c3aa4a01941e282c5038a01085e21c49e24f8d94b22a24a558a049e9f0c745df838d2b5e31547c68f4f192e17743c44f8d871a2efc18e883b255e307c38b94ee9e9f3d3c1fd8b41022639b27a7c3c7078a4354200824f0521272e41f90df238200d41e386a316811cc634785c284bb21b44e541bd8fb21bb47a7412593ae2cb40e1830513be26cc3b28731104e0bb417481250dc21cdc0de8c71119a0b9c044808b201a22e47c6825c9e132fa47848952a3af21043ba86eb0ea90e9e1d386a69a9f18842a28bf09a1306aca414a3b9a9e342499143a796a228ea0a0c77f0fb21a9c889412790e2036c0a083a70cf6021c92e81269aff35fc39b51d393a247da688cd11104a0f727c2c1c305ee0a6c0448f85238f344c8ba48b7832a22da4e3cb0b138d47167c7865104aa21fa723c5371c8d46e6328858aa367480c7a391a3863a21728bfc5d10ca23ce28bdc023044a490a8acc54d0dca254a8abc58d09f636528a4c5c508e216e289bc1190cc9374e3278dd28b5b21142d681390759448630883ad02724ce284bcc55177e41fe6d985ae98df20fc637505b907a1bac7599059a4761d5282bc831105a0c6492b503f89f60b6c99f85850cbd2a1641f920302b63b3c01894cc94db2b0450d8a6d150940ae7fb80311cee408636486d12037044c0ae479f89721fdc3cf4fef8bba3b427e8c7a702321be47e84fd38f4e046437c87231fa313ec20794b9005117f62ac843f0b1e1e9c391450b86325482000c863000200dc2fe8fbd0a1612fa3c2c5551c6e1aa441c94c7001610fc30187849f8313f45fb4ea39d4633aa7b0c13901a53c762e98fa29e23008c3314efd84260ce2730d1a31305395e8e78c9d06de471a71ec8af14e938969328a609c2b1b6453e4e0f9e22012c6dccdb90a862a72702cfef276a515a177ce7f28220bba6fbd09b0ae2377e54c842f15cd29b6a558a6c9b73150c6dc4dc5a76a39fa6bcd1b3015534b66178c5b006208ea68dcfeb238a0d52685c6870a6a1b2266fc65105692c762aa85b70b6204e458e4cd3978208ea645d25519a629fa641c2b120553206a328028985f17042aa883f185d2f6e2e08555107e395c5ef885920a61dfc3bc8321007a2f6c617cfc118712f6e2e08555163a2f06018813918b64ab258ec23b0132162c0038659089500f62aa883f0b1a4bc401e8007187252bc2db4adb8bb6156c82b4a3b91061f846d349c58ba6215222dc1771d69115e22b845b163925f66fb8acd15b6188455649158d1a4b223b4c2fb05361da488146a7910221fc1c28da68a631b9c4a944d78aa223a2257d015254a44b224fc83d229112662f785e30bb62a54554842f0c424c62233ca6d14ba298451d8e0f1401104e1b784d687e704e405843eda9c62452164c46b087212aa102c029183e34b2048c0ad0bc62f6c25782c90052081419280170ef647bc71685310122018c005846b086a12aa164c2050ef60fb2102c4af015a176419280170826081424f849908ce1d340148063017e4fdc1f98d790591119e1c6832508ce3224ad382af0016125c278897c88cf018c1f9800b017e0e34192846705aa20d441b8e92892f20d441b841e88cf07dc200420588260e3425780ad0b9a17642f18325002e0814147828d0052024403180bf07e6002c29884351a16119c2558417092e4d7431dc3c707f5125e1668b6e81230e340488325002e32246ef95a7055e053c233800a840b104c1c68325002e0814aa984968a630e3427b84f91109119e21a803508ce3812257c091064a01b40aa8dde892f0c9400b92190409104e05685df0bc64d0a1f6c1a7051e3c72056cde9015a024400b8c8b2685076e031800a83af11a423380b18d4e012c35640ad815a024400b832501a2018c0388bc107e6002c6a6814f08ce00d41468c8b01620f144a481d7277102c60488d4d002e0c94068806300e22f041f9800b029e119c01a828d071a2712056c017064a0244068806300e22f041f9800b071a322c0568029034e4fdc1478f1d0ef6076c13d89c4815b10d425485312a6613dc4424091864a005c05884af07da1e043c182610122264c04980951782125c1c683f3001611a42af863b1b8e490464482d5105a02b40d381f700520fdc21a8413112a12a231dc0b1095e0fb43c182610122264c5e0849701260fcc00584690abe18ec1c68095002e30bc01a86ab051a547a617c0330a2e076c25493f7086a00a231dc38d18aa3584440868f0b5f13fc32f44978122)) (q (ReplayFast.packedGroup 6 0x3d8a3a1c6f3100e3c64868473d8de613cc90b873c8e832ba4568866f158917ae5e4934286df04e4897428d90620b520ffc3c106a507b63a781ed0eb107d60128023071601b499287f083a30c641c685eb03a21f7c59487e102aa4ba4036949b05ba569c15582af001610041fd828d03ee07d4826836e83a317ac0e881ff071a012c62a84ff0e82045c9928db28e8300a432f828f2a3d07fe2f5838d063207fc3ba8db30e820aac62a84ff0e9a00a4147840107f202ec0a793f312924fda3a0c1ff0eea0c641c692a105a907fe2f5874104a606ac0ff87ea8e830e3418c82dd00da315427f8029051e081c05d84008bd70e3418c85eb0e220e3418c874124920b7499282d72776569c1558c55001613fc6d3874d022610046d9828d03ee0dbc31d93b88e83074496f8c548bd70abc64482d500ce094c0ff802887cb1b6457a439f8276364a1b7c6f3006a314480f424b8dd6495a101cdb302fa1faa0e8c31903a2079c27e84f309f213fc3a08203071a0b5480a819d00161bd42ac8b85083e006c23a92ed06de38b401a824b0bd620f45e6424b82a647e41fd420383a2079c27e84ff0e822fb418c839f0496073c0ce86f7232e061c3f387af2426080c41787510ef6006c0fe83e521864ea2101d21304051d06035855b0b1d1c4641e877917990e7e0e8831905ae0b54035819d0497092c005436f8e8620e2125c1d10dea15645ce81d10ab2079c27e8bed0fce080e5b093a883cf0c6473992bb1901074618c82ad055e079c005820303a2092c21f84fd0fde1d3403882cd0e21092e0e881e704062fb43f341d183ce080c41882af055a20d400588370632092c5f68db303fe1fac3a6825300e207420ffc4ff18a907463f5828f040e07fc00d81d108d62e143a7836f1036012c26c424b863210fc27e8db30fd61d3412980710e21079e18c877b0eea092c27e839f03ce36cc3a68071224e31520f3d1f703cd0e7e3bd877509fa112c3f391291ade079c3a0807100364fda125c77b055e0ab441b824b004e13cc27f858f00e20b3400d8c55073e125c005439f8eea1f9c18c87470e7e07f414690f484971dd43bc877b055e0aac1568831106e0c6495d839f0fce36cc3f5800b0e9a0a3c038801b27ee1d1c3a084970e9621d426c824b07a655442f5952f196521d69f983f88e9720c441b88350096136472f889a873f4aec3bd82af055a0c640f3807300e22ca4014801b051e4fdc0e887470016125c2678035080204b41cf420383ce0b341568831106e01cc594807100d61bcc18c800b0e22080c014828f040e006c2358b850e7b1eb43a7471189fa10dc014801b1909080e41886f31bba20dc01384f321ea107c5c2874b0036080a0f3c6f30e7a21d474a88311bba079c92c87109d2b0c6416b94010f4e38de27e858e90eb20dc2ad926a8e230c64924940f0fe1079e39e831924921bcc3ec8b291d2a1f7c6d48c8905ba4eecad38875106e0abc00590d90b1e10dc20687110eaa20240f38fd70296046c09983f68e7b3a84888877506324924379821f0fe24c2c27e873d0b1e38dc41b926b8ab249aca4151118eea1dec18c92490de600cc40581d1261e087c3f884fd0b1e20bc2ac855522214c3e92486f31d2a1f7c6d48c89277620dc3ac8fa50b1d4c2e3ba83192492087c3f890f509fa520c2c792f5833a4bc62ad855900154ba6012900b25d13d76072861a9d5300bc1178e21a5060f041fe4cad80ba065417b829b1a3e2f8c6564acf86523d7207ac6d70dfe2b3c31085450ad22a6c07a8cbf1ace1f1c6f5923096bb0bdc68b4ac19c1e2b0410e8b5d1d511a5e61284d10d2e157430a810d10121bcc710899f1652087a977c86b10e22b040258ab0a5c3299453d8ce314214b6e5048a2715122a748628ab4a59b090c14852cb8546297279cc5d11e71385670a8a78a59318bc43d52c59a2642da80dd01b0d91338603f8ce0a53b01fc603529580e217548dc5289a4e2551278ccf190f894a1e02592870f7e1ef49158027242d4a1e02587db0fba485c91587c498470c6c61149238efe37d210cc923117a037410c527b8a9603ba93cc83b24df419c86f926d806a46fe34991bea4d30f0c43e526590763d3c5e652618a8a49e22e1d24118661a3c2e18c972b2e4976ac5924ea4831a9c60f8657070e220a8eac67923a9098e4179503296601c41319238a4772c2c5e94e1b8e3e1c740f4857f09f6386a7f8c6ed0fb23c0643f871d1d0713ec8044d27952a28546f48a32828715a41d3829b10a20d747c9860b1266349c2ee8eab0286029452b8a7b14ea1b5c2a288711055349e7c9885106ba0e9c14d860b1262233c4948b2d125e2ddc02e82b70d623a0c41e8d2714b229bc7808ce319422152693c569085e349c2b8875b17f64e32741c56905360294741842f00ba16a42b84e839d062962780cb2d014615a43ad8d2719c62a24650883f10b20cb43bc80a51d05349e2178f010c3e15c443f88251a4d3a0e5458a910a8a21c4a16414390a20d7414d8cc112522cb42ee8eab06160e9c7c98e830f06215442e93df02853a0e051829b056e0cb442c883b107e38145ba949c90a3220c32b8b4482870e9c7c9882d107a20ec41f8e0510a202946dc923b22ca0a6c7418ff10caa195c6d38b451652091c3e187bf0a3e13543f9840311e2254c4fc893711262aec33c868114ea) (ReplayFast.packedGroup 6 0x299e5338a311a26284a52bd0f5113d18fe31f8a569e4f3c9c5245333913a04ec44d5331878e0ff252fca5f14ce21c4564532b87664f4a98dc32105ad27764ee85e6a62f2adc33c8ac69f7f3efc5624e839d0621fa989ca5b153a4e2c9d7530f8cf252aa2d6c5cb0eee11c46a185250b5945e641d91788e7f3014347906d0e7e16e28f9d24f004a044c8f9530ba1f6311c974d59f15f5481621f87229e6b13fc3d38f348e6b056c2ef86d282df1b8c4a9816f0e69428e9028a06a0b341643a74f6b910616be2d788809d130e548514e41871a3a5c5df8b450fc239022e1c83f17f6171c3be85c28ce7290c744867300962952689c0890606341c6898eb6837b06f47b5504990763c4a103c6eb064206ac34f8207049e4122888c5c71af541260d59048971f0024378955e8e8b1df4a76882d10621d148888395171d1aa62b386a8a5bf00245d452dd8efe3032950d4ab15753b0e43f8ec3110149d637881aea47b085422b4f539102220c60f8717267d2ed692e8393072a307c4f8400d801a12a24f8cda710fd01b615682af00160c6c0aa806d05ba1c5c91e92ed08d617947a9460393e21f649128bd5176a0464301525d9102220c3f28da680cf019c00547458fca1d1287ac69321e9416e8648c330b8e1a3c3988e79188e49726a0c6eb1daa20f442b832d1dee416c6a08475278d49ae5a0889d2b7a498629280b0a4bf2e9c2dc4dcf905a20c48ef4b8f8646373a250c77f171e38bc39084a10035496608791f987f6100413882909c83045c18e81f31bca39028fbc66b29553dae37687d917aa21fc08c802904a23f4c7b551638de61dc488984870fb209145a7871d110a4d1c07a8f4ca2531de4b0341bd8fbe21fc5c684fb037944463be8204a1eb1a5401a50d7a4be241a856c0090dee3ad2844c5d721ad4066870851f0f7d24864908ed485870a2c3aa8eb5278e0b0a78bc761118a3c5c8134e9d896606f21b6c77106da2f5a73fca01097938363158aca926b0bdc49a4427917a109c45f4935853631d449a8b709aaf0aac1ac4b819702347269dc2a3200a39fa698c8330f7e147c3e14bcf8f7e1f1427984d4940315842af800a91a713ec2c648ad80de04642c540d18bb60c8c03880d089df34ec277881f1ef9080e3bc877f0642080c426d225115a2142101c5d30bc22b8c1018da70cae0e4c0be8c68840736342c985d3014a36e42f0884d0eb609141018bcf10fe315444187c71b66402c500901909f21b3c3348aa9085e1c1c46989a0979f2aa49d08d8d0b2636e4246838d159636342c98db91602510453f926114d22bac50842038b2636e41018a8a958319e456548f796021664a208bce840728141228a5910e20a8c9d789530cf224dc54d8ce314de22cc62a9279071a195410142b38566458a2d4cd210035023e47b808e83e32a545b98ae2831b0d641a9813307a903d65548ac101ea130c30f818d03e2411c6dc8de9208e0cac2d48a948cbb2fa47068d3119f516a62d48ae3085e4c644ba8c711576331457645a99b7a20ec9ff41f1831a2aa4261865d048a187c0f88741142a293c2d48cc912fe233c499860b06ba22043e38a9515da37bc65f8bd515c507c65548ac10986197412281f1142934c63e38d571a6138364d18be92ab52dae5b5904e83e32aec61a8a4e831b03d4261883d0ef2127c42a832b1d3a179c9ff9089031a38345a09461102202c409a81f105620a5e2b3935e83e319741f482970dea11ac41b87551d2607c432f8b4f0a7a0b24851cdb3110106361e583c9006a20448b892752682148428b818d260e07c464f84aaa1131de441e88071ada43f437990c30276321a811ca471566408c5064e9d81ea4ffc73ccc4717122bee6238b4128c239e2560caa90cd2130c32e82450c3e2b0441d889b113e09fc1e580351022203457d8ad71b723a2484490a31d3a282c3358a089d3b36e46f495731d3a15b42178a8b0cd62a22851cdb920994226664904d919e37ba57dd0470b522bec4678e3d9bde293a6b2ca0b142235945094def95962bb457a8d658536422257dca4f19922852560cb01098603d47668ac095d315bc2b6805d164255cc5064ac19c7a2b0a3a0c83f2ba103d62618acb15ae130c32e8245155230746f584ff06fa37bc1e1832715da2b043378e8114aa348441f829b01ea36f43a04ac195522bec05184c30c3e19741228c1d1bd613fc1be8def07460f0c1938aed209a27e46b28a5505362b04690883f01ea36f45744d658a8a21a46b286d7149e0a6c11b504d92f23c1e7fe8a4e95f7285455484c30c3e197460e8deb09fe0df46f783a307862bb46f48c6d1d022bec4fc8abb152a34345808d6590d2224c5718bd528812bee12284c3130a359457d8a3f1eaa290a57dc5451bd60a6c478886910da03d457d4d658dae1b7c6b28bd51e0e42fc5495041a506559a79ac35529d604340144c818ba632042c58f35203f01a40054f638536584a78cd0411de53b6e2a2909b0ada457c02d805521452ffe2b18bfe9d2b08b4aa14e5f8dc23b6a149c293005e42b2716c55b0ab2002c4198d93888a378a642c6f703a639a43a84b1588962c5400545ada67216b4a174c81a4724b72615c71f0e3a06b46154bc980e6194c2c548d79b4e1b24912887f09f21faa43acc9f0d7612a23f7c8d700691d3612981b084971dd41254747906e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f601c85cf0aaa15745008837106620fc07e8ad7023e2fec3ad885905e60a4c5809255149e28cc5658a9515522bb4434829b0ee22b8c0db842f097629a435383a70f8e2eb457a44bb949e065414d8a7f2b86273487f8929128a2cb419c8b9721e10a4e41f8bfb20b6170c3c4411f95ae03f408f803884371a3c5c3411f94fe2bb457f811f039b22a4580411f8b9e35ec3478baf0e7e311c059924e81fb31b401cc1cd15ae0a4c580855515521574565854114020a4c5278561039a059443486210cde086c58f936715e62a5450a8a3315ea01747fe830f001e25d44bf8947120224cc2fb85f91926029c25d84b701fa00e44618f371676241408f421b8c4221a42aa855f1402150419385b30436233c2d19367152a2b8c57686d7197e4ddc3e38deb14d1168e500894d0b46422a2d9c77f0565158614981cd27fd089e14d8bf0843733242b690a3141d07360e685c7107e21641938be10ac2089c64b8789036e086c3468d1e8437353c5008837106600d40e981871662086c2d58da7249e0fc444141b7836e57942d942278b8e07346a7883f10b20c9c1798be10aaa15742b08a01106e150448f877117de1a341134bef8a8215542b0855d140220dc68f8227806a089c6d08a19155a2fbc54c4d4f8062054c348924e923f1e242ae82f30eb615542b0855f106e20cc04c8d4f0b7211f428a940d0da21b241f8815922123294332835509fe247c3914d4f8aba15542b08a01106e1a3401a82271a9d247e0c491dd15da247c6d0cc591551247e50c8a53155a2a6448f8a369a9f2aa457f8c59959628545278f4314d1168699683f1226e4baa113c227077e0d6c9338352839b20fc5fd85a10d1a1a4401a85c7140220dc419883f1a9e1dfc0e68ec310b207e40c38c592526086c6d386c68b4336842e385610abe16842dc94d301313b0e14993949b43171c41f88550b8e20fc3bc93629a9f171c41f93629a3f00c468f46018c0234965a1851920352d7e30088fb825a493a0a2c1450c5a2d7c47d4bef94a628dc8628ae68c03493c8f9815c8b4311f428a803120410a4e2af82930c0234942d085c70e621a3c92591d92b2e3682564d12b1596285453495c31ffa2fbc66045a18aaa0a4c300855d1a9e2bb46928aa9149e16840f48ac91d862e2407a91c110fe1f1c6c68a9515962b8c14d91d11fc13b0e5548aed23ba3b0c3e38a9515962b8c8e886d71fc12b262ae8d25209a47045c492288b430a4c6a78a4f0aaa18042ae8aed0a8234941d1883f065a216442b85a10f122e1c57987f3209a2b5c14d8ac8a09b2b2c7fcc86d15e939a656b8ebd159535965058a051fc2283a6a7c293277d349669286a1168134965a08293140220dc419883f0b421a8c01a889d10aa216473481f90659347e23c80990b71180641f82930c020cb442c85c71cf22b5c3008555107e0cb442b877123ba3fe254fc6c720fe3b0a300ca01107e1de48cf894c85274c2c5e585550aba280441b8541106620fc56b904d0cd2168435186a110aa487401a875b05e60c9c86f83c5113a1fcc13c8e69031218041498aa71426293414d8d4e8c03282c5638a9f151629143008a288527293c554886d0c42347c14986df0536349268fc97512fe233c4a389331aca3ef468f80d706b64772826c83f16820f1c1e28035238241b481683a30fe615545e58ad70aba15045768a5f23ba2b245fc8d8d11da25d45658aa91d7b18840f84ac9abee2aa469286df1462284c5648a4d061e3ff46accd5916e134964a988ed135e25d468e936113fa3ff45144bcb8ac220fc8338c330b8e1a3c948916d24bd2bce0f48cab0f17180c0de42b38de24c020f4c83f0efe2fec56b877f2c0e07a42d482b30f162f6c05287412226293c50a8acb0a8a2ba68268ffc94ef4e946928a3c93132b2c50a8d4f149d16a63bf96072c0a0c842d4478b97b62aa2159cbdb107e1dfc5fd80f524f90a4e5088ac715a63af452541e997b620fc37581e905660a4c0059303087b073c5e5429383d239e41228bdb107e1dfc5fd80f50dd6581c004855f08ee390c2d68af305261bac8b187d9087a32bc3c58500852742bc40d8031131107a6375883f17f21dfcb038bfb17b607a47598af3129a28042d6801b2226081c8578d9100164c1496793fe83d31dfc41f86eb2c0e11c45ed8477175206ac5fd911323ba2aa40f48a0d14ee2984b05906b148e2b5402e892912620d7c4378941119e0ce419d820f042a4ffc546804b1586151457485710c52108c75341e997b620fc3bf8bfb2c0e11c43758477175206240d581e908f2358c00d829305e62aa48ee93ff149e012c5658d4f142907a62388bdb0dd61dfc23b8ba903d2127a857ce7b215d4bb615792ed20b1237625c88dca6ff430c6b6813b246602c27d7c5d31f5e21629bdd3ff1d422bd270fca431c3e35aa9bbc29d120d404622e9011198928e6514867914714da61d98d3aa6b72b7c9ad8a90a6c70cb442c4ec391023694761535d874a34ea9adca4b145e43145085359958a15145515353940e15145054b1d8b6216dc58e8139047616329a8c829104a152c5458a291416393c5634aafa7f22aba9a6cd8d14be254a78bc6370fad197621881951d223bbc15f865d00ae247478b534b904a3c0c36c8a66a197152c865533b958a2a2c5148a45141632b454f53358c42359a96dd2db1485) (q (ReplayFast.packedGroup 6 0xcac54a85cf17ae32445808a7f065628cc2e788a915fe03f441e80a327fe023c5658f8b016630ea047cb01149e0a6c53f925517ae2b8c0ca88a915fe164c434869914d2570c4e6892f12522ddc59689410db649dc645833b01b60374047469997ae2b8c3539429074e1f1c23b8e9315ea2d3c5d68fa081fb173c894869706460ca45eb8a4f14661554554855d159615043938ae3032a1a647828a9501fa3244217862119de0f946c1469994fe1c9c5808f05115e03f234bc5cf107a2162341c13b10bd1936310842f0eda32f21ebcaa916021ac41eb8a150c9a01743ad87790f061dfc57680a5152a2b8c36b8acb085e21a47fe854527fe233c45d93770f8e29a46f5936687af582455483d7159615143108b0110d220fc2e7824d15c607c44ba912915da1b5c14d88ec87af20fc2e7824d014a0f5c252869721fa00d2326cbe716020c9c9f746098bc6175c50a8ffd155116b625287888b2b175c42c44a58566013c3f384a489e7229c58044a580964d9c9ca85d319d60c9c0f7885c8927012c580447b906a35d496c446799d618f4ab244138bb60cac84543d78aba173c04a90ba85df16b462142b3814a012c0278c1d272909a602780d780964d9a03bc2ad25d9013e15980d700ee192c3208b530c3e1a64052804b009e1a2464c8c9517ee093c60e8233063a477413486d5155228545278f2d046e3c149c6426980ee190406b864b17ee2d4c64a824f04660bcc34c80a504a6092464c883d0096013c3448269107215042b185651602002c0c381b915ea29a457186d926d109a603b864101ae192c5fb8b53192a093c34c80a5183a3264326883d0096013c41b82992ab209a41f793f305de217c3bb868285df3bb409991da84d339b46e095ff21a908ce20083f9025a435206bc0770c9619045a9861f0d32029441e804b009e035c11982b319323254636885710b22fdc12785c30eb610041fc80bf029e49241778269106e44741eb93f32ab216548ed4269809620e42b1856527e609a2177c6d515522a545718a331576293c21793c8856701dc32081b2846701dc320804b06524ffa03bc699014a20f4025804f00ee08cc2f08bd710b231f419486c684d311ec7db947c8467012c03b8233046b31b49ff42338d3201dc05285c3009601dc06b8699009e1a240d98c99192a32443e3888318aa0d748ee8b931922293c5548a9515c628cc2178d848367012c9ff40d78d32029402590b927fd026e41e8be480ef035c03b80070d32029441e887f03661dc437584a52afe307c42b841301360cb20d9c699014a20f40258077000e035c02786c7258e303c2b2887f110609546cd94491c4647a436a93ff296a47845808a69157628549c68aea81af01dc2b28699014a20f4025804f1932325460e87c71b66220c62a8daf00320d745fb8b8d09fa13e430d890d0732035c41c86d523ba06cca5a8d2314662aa41348a4715a22d7454641b3983a08cc60e86c3192247743448b930daa307434481b28467378486486ac836732440d98fad076636d44a289a5127218247bc8708836723c44a28db480ef1a64052883d0096013c27992d900ee326464a8c1d1b6631541cc8dc303661ddc29941b38d32029441e92d909e6012c0278077193232546d983991072158c005854111062fdc27c8dc3071e307462a95e506ba1a2442b8c8523ba0bcc1198187037206cc59f803508a652942338b0107662c4411a80d70c3219a46c38dfd14cd08d68ee833b128a24e417741b380621844acc40778d32029496c84f3107a012c02780770ee206cc60f8399103e221438f8839234236920d9c699014a01dc3b892d9107a012c02781b30c2226b49ff41b380961a642798077036600249ff80a50ee220f4a5a90c90469026e34c80a50096026c0d9cb570c36042c791409b8ee220f400482b3033e45c40e7894d1bc6484c249881b0366080203bc6990096013c36384f30d32029441e804b009e29b403b83990136247c5314a6d804a36cca86409b89e61a64052883d0096013c1cc809b14c7002c2b1917281371a6403b80a509e6012c027839926be4a34014883d0dee370c04d854100121a24598875b0eee2cec4598f830f8e19a4343868b08f600d4a3e8e0514da47c43f98a630312224c9a58c5296771a64052804b009e0e649af928d00522cc43bb8541107a1bdc6e180190d12058c7028e2516024c5417988af0c7d2cc634c80a50096013c1cc883d0dee370c004887f09f24ffc41e90c91f0652943438dbe96233c0c69d8a5c923f0c8458844f390fe1a64052883d009613cc48f87710fd60954441491f923e473c64e841295e711dc721491f8a3e206caed802f25b2314234cc4a71a1d0b4e08a825105a60e5a344d04d009651a2253c04b23ea130c7ac88830bb62d3c2538eb08b870cac24f45b996824d046cc933c8b6746c46f583c309fe41022d1cdd92391158693e8da90fca441225dca7f149e2b2c5198af52bf60a6c12e81c328ea1b7c49b89af1602333c5b8429384f6076208fc03918da00e42e7883f208a03f439380390b9e155441f811f15ae293c53f8c8d14660a4c0db95f11601047e07e80390b9e157c2a08ad7149e29fc57f8a3305360bd445481c316021a3c5d78c33170e0e8c08f869915e906de42a81bd0f11047e34791c10d12493c05985b881fb00e407e912915d9) (ReplayFast.packedGroup 6 0x176c81d80710646176c8cb9015123e069c0058411087622b401440d18bb6001400382af0ab62b6c8ca912d035613ec58a40a180e20c8c2ed801d137a34e4068812b05e231bc05089d5055e111c80a8c7f05b10bc606883230bb634e40958adb25fa0282056cf7d01590a160f78d6f21c902b66b790e50f79003600680ad1596023c0528329138e2b8c1788a4f15da155c2f1848501460a14693830985361b5c17b87611dbd0a1600680ad1596023c05282f1149e0a6c0258329138e2b8c580848515da028c49b89af1a4e070c17b876105090bc62ab832925122c3c0388389277502b60478aed001a0ca46f38ae30dae02b42f1885d0eb6028c2428d2705ee070c14d921d18da2c0455d88690a96254c49b89af050b0ba44469168815b00341948a4f050a379c05682639c824a8a056c08f15da00341948de715c61b5c2f1885d0eb648745808285107e2aec33c854b149e02b451981c310d22bfc9b3815b04c62aa431583ab14d20a8c1d995a323d624dc4d7880105e20c2462543ab86ee23bca3192d508010c2603f808d011647948068051054a3ecc67d4285801a06361948e9e82031514554400d9bd229fc2f18a33020200340c68ae3011e2bb43b086d7074620ec1ef8c7d113a293c3f988b6831b4124080400d801a040441d8a33011e2bb40e18a7f031a293c1b890f1126e30fc69a81951e262b8a0c6c00d02020d249de4101a6920032031c02f0319004e2fc85f701fe101c599400d80c62aec0068c6f149d003657f8063157658245198a7f06120adc41f85e3011e2bb4051885910aa3c4c3ad8ae318160a6c0e186d7032a0ccc08084a708422b2c00684bb0a8215145548d2f1e7e26bc0578c4b08a6304a006c29b03860a14199810108422bfc0ca86d7061212143c885c3155210c400980fb1dde017c5a28b29125e2eec5a7887f119a114c27b800d2651004e46287d711b22ec40098c48850b0c24748892b0509018e57f8a7f0bc612140478aed0146164c0318a4f07562aa49c680a5159637a469382f50536070c2578b011d5a20ec824875b15c6302c25d869906661e4456b81010c4210c432e892f12622ddc46688cf18ea0a1478b44af949e0a6c4349051126e254c12e86d715ea06f457140638b26023c576874515c61b5c0318a690646178c6f48c7d20765764417883b126e12bc0708e992b45190e2a58aca87570eac57182b714fe178c242808f15da028c6f48d271eb2302c3b08acb0a96170c57a84bb28ea45922e1c3e5070a2d4476543e59106196c5a243ab96163c4a047c17f1602023c55d83e514fe109457185c305e60cac1918a33149e22a457f8ef7152a32449ff85e10d3229a45808a7f149e06544548aff15762734497892916ee2cb463886db191649dc6e283ab011623040df88e908b21a0484a86430a963d645654699894e1a9c1d38acb0f8e1a2457a86978a961b6435645c387ca05fc41e88590bc24ffa24cc8af15ad0f960bf8b01011e20f41948ea501262aa49c68ae307ca273c54a93730bc231049018a4f0ef228cc00e82f71f8a01445f943e5811e05fc194883d10b217849b88ad70b8628cc42b875b253e3a949c68aa901262c0455d849914d221ac1f2449995c62a542178deb2362018c25387c70c3e293c56581f1134e3b921f2cae3152a10bc41e8a6905460ecc0da86f31d2e3c5430f8acb03e225d44f98c71128e224c2cb85f70fe6114c25992b30eb106d657a804f0db24cd4565417f811e2aec41e804b1596152c34b8aff0b863bdc54a81b506524614934906f06da21645548a6924522b5c571842f0cd6188424c897518e2251c2fb84b30b2e0a8c2298d6702fe0f920dac5c3011e06d434c8688836b023c34b8aff0b8610945718a7f14662aec0258acb0a9620f436187c710fe220430f835d0d322bd436c81b5149e31f41a4806315ae29a43358499290e0a8c4bc8cba836b0a6c0ca88ed03691b0e04785c31dee00742128c9115c62a545198abb00962b2c2a5869915ea1b643568a4f0692275456b864d15511ab614d81951e191a6641e86f3100e430ca518d6d26fe4ccc1e487ef016214745d04697811e2aec0258acb0a9620f443988630d2e29fc9de84250bc2528c5718c7d15ea4d5c52786d906e20a6c7fa88ed13de24a443d8d350c560654554841314651a5e047804b1596218c4398abb0a9620f4194918520de024c5548ae31ae21a5c63e885d149e1d6c3bb877905362a540f88a33085e25ec4bf82f7032a359c5bb89331fca21dc3864697a30a2aa40478abb20de2b5c0258acb0cd621cc6b8832901262b8c431854b107a178c24c8a9512ea25ec2178c71128e2ddc2cb85f708a612cc0bf8af526ae1a5a0bfc83d0de6201c86f90d10f8a1d3c0bf90808d2f305472a442d87860fea212c83d17ae55cc3b886eb1e26176c63d8d411d7e0b0a07ec5db10b1024e41e915c811f1a5c3bc8a330ee22b8c2e780fd0d321d6c049808f00962b2c54a883d1cf231f4677883915f629a48ee922910b231b45278af52ab20e8cae182f314fe065436c89cd2a82345c65a8929084210b42128aa90f9a250456d800b26f20594753469781fa024c04788890b9e3ab2049c7771e160bbc04992d8811f173c41e8c7d0b9e20f474d808f0d2d1a6696c873b01264ce2047c0fd0b9e20f404792d9012616dc39d8854811f))) (q (ReplayFast.packedGroup 6 0x10ac21189851332261c4d989510cd631cc2a28fbd0bee05bc07f803711722304484896b065606dc25f81230242036c3c88cd914d223dc3f99178865700ac29581490d7107c603d8aa9001a2a5406885e115ae173c55d808f014a2b2c3108aed08ba42f44c18be919fe108c3358d0d15c6262c49f898713662544639854501464fbc580883b2ae632349df81bd1f7a05bc07f8037117223cc2ad8060837b1a2491181bc836f25442a28fbd0bee05bc01b88c11db225ac47487370ff212fa068c3711602034403d8aa9011e0294565854515da06dc42e82f306560c8c1948a3314fe070c25741b7811e01ec0528acb06e22c0443480d1155215140068a9515da1d6c0db883f157611748b0867926de260c4c58be912a224fc25d8e970c3e33fc0f885f708421dfc3018e9c89772bb49ff83a714d25764a4c877f2b4906de068807b1552023c0528acb0a8a00345768859208a31f40db437181a201ec554808f014a2b2c2a2800d15da20ec42a8859208a31f43ad81b7865206dc25d40d181a2217419482c190aa04ae41d939481a3034441d812b18fa42a2095c07b1552003454a812b1576023c576845d01a21d6c0528acb15fe18ac1ef85450b122b8c3bf8a3309de0d248378baf149e29fc17983711e1e017c1608937135e156e53f8a3315da070c878873707461fcc70542c186e218ac2a2858917d230fc4a98e5f22be3a4437182c089df034441d8aff1d364ef20d1c29b0b1104ae068812b18da4efa095c83b001a1ac41a4868f023e2ee2068d39506522c04047807b014a2b2c5548aff0c56003454a8aed26ce31b455d845d0cf2479c6398ae300a21dfc00e8fc480f7003404785db0346093453f80d11596012c2ab8285160204ac0f7807b0b5a2ca4277412b849a29fc0688acb00962c0409584ef91522bfa095c5db01a22b2c2ab82850096068c006808f1eda013c3238b2900ca2cdc27740d181a209340d185db0256156c56b8d7b0bb64e5442a865119be20bc2c58fa91f1d156e095824d14fe176c4578eac852b2bb454a8939130a45d485f807f185e2aea111c07f22e904ae0958b0110761d6c2f7824d14fe068c0688a4f0536023c57685db001a2a548298a330f121c5438c870f04464efc32e85611956220449b893b14d248a457a835d128626cca4386df26f20ce490d81c901b6037491e4223834610fc223883b20a628cc2f7824d01a2293c14d85db001a2a540478aed044615ec91c855b15ea0a5462d868115761a3c2d8468188ba152c32442958d2620ec9198295113d156e8df90e11cfa43d401a8151249d088e41d90531466176c42c85ef03460344527829b001a2a540478aed080e02cc05e8157185e162c0148abb0a82156c22e800b0c922bd41118d3121c2512a324c6df04ba52f2203c6cd0da61a4c29d412b849a29fc0d180d1149e176c006808f11124ffc9ca865119be101c095877f237201bc43f8b290d8d101e3ad8aed14661e24a3a8cab15e909362ed832910b20ca42ed824d10b90a1603786490b15093641f8abb049a068c210800d152a023c5768407159607bc03d87c715c61f9c14287f323c5101e41f8abb01a2293c12691851602068c14d808f15da176c006854b080e1b5c571877f003a4d9c41f83290d01101e3ad8a9515da20fc55d845d105a0f7c07789530fe651044d780ad24361dfc519424da30a2c0419481a301a2293c14d85db001a2a540478aed18da3a84800885d15761a2457a944115961d6c2a58e268347176c0068a95011e2bb41268c8d03462bfc9688acb080e46146368ea116022aec57a86c388ba152c34cc6df23a9101e0d18aff049a034452785db001a023c32e8937187e101a32eca7f14660bdc57681c30536576482891650ac22722203c1a315fe0344527824d14660bdc14d85db080e163402882bd057e570c0ca8a690ac22b8a203c5db03462bfc96880d1149e093451982f7001a023c5768c8d15b60a6c2a0882f0ab212ec00584070b22014403782bd06ba555a203c5590cb236a43f0944b044634c426a41a3801a093400e808f15da323456d80d1149e176c54a887307be101c0d180511e7e16342c8865d157620cc2a085590c3e0ca422e800b14fe0dc434c89e9125221ec5be8d348d3329fc5768a3303860a6c5db8b2d11da1cdcaec90f10dbe1fcc1d18e7515e9068e126840710e60f7c0688a4f14660bdc006801d15b60a6c0478aed0bb61a642c685910cba15042ac8329001629fc1b882bd277a24a491c88ed03461b7c7758af48d330344527824d14660bdc0478aed03860034646829b0bb61a6441d918510b229fc0578371057a24bc49489b3165a43c41d1889d0fe61cdc2298ebb18262aea34cc873001a093400e85db160222a453f832918da3a949b3868182b63b3c7b08a848cbb3cfc847440781a2293c0478aed1466003464685db152a2b8c3c482f710aa2f7c4178abb08ba43da126c0d1149e0a6c2ed800d152a023c576812b0b0e38e41268ae30ebe1b5c8229047105a20ec55d8b01080e2bfc1ef934926ce33ac91c8acb051e49eca8f87f329ee5102203cabb08ba2c0432892d126e22b2c2a5886920f109362ed877f049a20b49ba8e330e390f7e57f8863245e0bc60258aca82570cac2ed907681a3176c006807101420344095858d106e156448f800a8257003405080d10646) (q (ReplayFast.packedGroup 6 0x4cfc18e8371080e044408782da86e31f649df432b8fb20cac18e93bf06e20cac18e800d0dda060441d883923be01a43ee90170fb61f643e391111af648cc2e9853b171e106c202922b079e1f1430f880f11321b3c0a68034880b20ec5a0889d101e43d21e7c83b063a20e42a083a307ba27946cf83ce87bb29ec5398a031442355453743cf942a0f3c5328a1f14ba0f7452c43cf86c206dc43d437183020dc42ee8d7a86e30cac3ec831d277d0cae6fa8180864717042aa8bdf0e2a38e20c0c7d903024e52174c321035612842f08e2e83031f6c95d831d03021f7480b8bcd0efe1c5c92c82dc85bf383455441c5a65e2a920dbd60d13dd060641890170fb61f640c0911b1062441c6e793952576068620081b707f506063ec8175863a4e52034c04b0fb201a49b340e99bba05d2072c04b2751030e2108fc880f333cc7258a6a80d31f6402593a90fba4db480b86ed00d20014003856501d2185ca298c810d0a1a2c052883d0ee243246df40698fba4db437680690016158c8a584d319e23204052883d0ee206845aa406980d2012c80b87db018601e415681a522360c8c18e83cf01ca02940398f1c81cb069415686ed107a2e743b88c851b86155c10590e3013a05d40a6813c81871f749b68069202e1f6c376875701ca3c74052883d0ee2060441c8613038a202495a828a80f31f749b690170dda01e441785570aba02943b8820b0c3213443d68e571ac63acc06185dd02ee00d464d814d191d082e34586870c1a071601a929316a901e63ee936d202e186c30b9453242a1eb4342803501860294a1880791e39030e00481d310c101e680b810f0fba4db4a2987db00f23d442e992ea80d31f7480b80eb038a082c261855724e2030ca188f1d190201a48778e948417012c3ec93a883bf22c47928ba08187030c80b80eb0fba155c938861b203a134c3d98b4d06b60d6499b8c6502763f2c2d380b08187405c075804b0fb21f74a7480c32751071680b80eb0fba1f6c88f820b1d2a1ecc0e2861d17fe4ac20e2c7dd04161ebc80b80eb0fb6447c74a82ab2a7a012c0ef803516ae30940e295910a4231946e481f3267e462c18e87170ea6211a105c6ed216a546a0e2c6ed009642ac3ed937d2a1505d601a8809190d05262e289148247164c358866b05e24dc2090c76b23fd023e379899f0e8501b61c681d11101018604785d91552003457e86b1062e012c56586210cd64d0c2c9938d07b2028c03682df217a19d4030808b0a062f1c284850708be2bb442090fb006a053c95e83c7100e308c57a904d149e17dc14d899112a223c44bc89970dce18dc4df86b880db023c09085d91552003457e86b1062e012c56586210cd64d0c2c9938d090a260c4878be912a2278467f884b0eb601b4527829b1e62048c87d814915ea413476e85f7120e12dc37386d912ad0526420880726663ec2030c08f02421764554800d15fa1ac418b804b1596188433593430b264e3424282df217a022c229806112ea2fa446789d910961d6c0368a4f0536048c39388410d6e251c5658af5209a17dc47686e7081101b6025800d15fa02441c68c55110203ec519865f0eca008c9238aed00da526a07dcc5509fe2202030c6b1001a4d0c57e83170096023c2ec8aa900c203ec3da8a4f071a16bc62a4061801a2bf4358831700962b2c335808f0bb22aa43108cff080a0b7c0458593271a19d485e9343090a0f64051806109ba10c482e84e117ee2b8c5ea904d0bee26444a889970d72052448489591172119415286e311e101860068afd0d620c5c0258acb0cd6023c2ec8aa90c4233fc2028cfb05be022c2c9938d0cea42f40909343090a0f64051832b05d214b435c89991336232c4258175149e018404888f3146625643b2846482eb2b2c335862119fe101416f808b0cea42f4358829b02461c9c232895b12ba255445f88bd118e10cc0cb820b038a3a3c0ba41238eb6048c58442e992de25c44ac82e911c90cae0a488df1212242c4ac82e9917223d44aa88bf08ca0a9437181c7041601842198197279e238c4f142df8d62164c77184931a9507c621c800a836f09c496a4121801a2bf418282fb14660244527408f801a1ac42c985e5011e28cc0068afd060a2a543b786b126860c5c750804b15ea4134565854b0cd6212c4eb8b2d18e242f485886751eea116404580d1149e0a6c47686e70db2230445e8ae311d215840df8a69264e0ba2068c07118aa0c6c95392491b51023e00686b10b2617940478325152a2bf49a183171d42012c4208af5209a034452782fb05360484425875b22b61bac2b081b71952472c2ac8d90836f1bac420874f0eaa20447eb8539029e18ec5fb8b8d0fc6111c32c850082432b2c2a586b10b2627644eb895322b22cb463886d50dce1b6485e8d4b15c6114c22c808b0eea15843aa88bd14d206e49938ad881a30744953408f952a003457e86b115da3aec3b19343062e3a840258af515961b7c2a5866b217a40444c1890f13c2012c565825d05be212a006c0a3011e003403d80d10b9e178455d81f106522a540528acb15ae19ac5548aed0c423434571845d217a243c2a281210efe2fe4491905726ce293c091cec51bdd048654a80a5159619ac5548aed0c4234345718121037a0f7a090ca3315da32341ec8aa9152a0294565862108ba42f44c18be919fe) (ReplayFast.packedGroup 6 0x6ba3cfc77122251d8e9638b9c8eb3178463e475788e21574342942e8e8b2dc44138d1c8a7b1114a99853d189e1c9401392748e8717046e5472d8dde002a395c83b1f5d1c661f292a524491c5632885d3105e161c4418fc110fd1c3618e92a28dbb25d42b746db9076472235cd55521251ade2ed885a8d3b1dfc38f4681904e1cb41764603831e180c36e465d983e4022306c60d14bd194e08a8b2880574b1c16d40018a8a218c2fc85f70002037c01584be8c7739ac0d292f08c270c94988460d80964e8215fc2a100ae0afa301c821104a20a42b544279e3e1c24383818f084d179680b8c2a8b5f16fc91045ad8546230445e88e9264e3bf22d3c53b0a2a1a346ae45a1a36e1704058457b80962b2c1ef81b710760c848db885915ae0a4e2e08abb0246152c9d741d9852635a40ec4565a5e220e22b1cd790add156e70f8a4a828b016c0a2453980961a72114c593045114b6433932a8a5304d46c7451b85363fca283d2c729b50ba62af82e8811f201c04745038b5a0982277c6df0f3d0fa607683e889bb2804a2842858aae0a1225dc6510a35038602580e08943012c8754433900e345207bcda3009d01ae78a804e801701ac00540e781ce002a076c0ed00150196032800a80830104005404d809a002a023c0470015010e021800a807f00fc0054007800e03da002c00501ed02660028098845f097457a419b8eca28ca046c67b011a3bca0c0c7d9202e01a40c0814d058210cc250877f0fb657340cd8d7b24f210141e785dd14ee0e8cacb853b1b4208765298aad1e822afa0cdcdb9272a2bb41938fef02b22b2c0cd821d1551066e583822f0746066c846421d957618ac10e8a4f210a285210eca551536286c10e845d130112869b3883b17f24efa219c7d9094210cc9b344af80ba293a250c14d0efe2f821b8cb4d18c90c8eb0a8aac858305341b8877f202e1f6c3ec84a10646174c16044a18fb24efc3ec814d064e248c9b344098aee21521b8c77f1c5a42220f8c111020e3a520dbc00d1429055e028909a829b1f64034814d0302055c0db81f10efa4d9c2ee920317c221545859165045e2aec5278a1515521194565422f9b722b34a0e8a1920f62afa0f8c1b702ae1f640348181202e1f6c0f8832315da2bfc0068a4f146628545548acb05ee017414d8d59213507c60a687d926cd06de0a687d926ce06dc00681f106e20e8c0ab814d030201a480b87d902b21024557822f0f4e12846f8422f80d206040a68371001a055c0db8be1074607c480b815908121f743ed86ed095e12ec33486cf0a76144c28c87c521b24b7c11744bb97c2420a257c033005e14ec67a44098fba1f6c37692831ba20ff476a829120be09b49a387c4836f00340f883710746055c0a6818100d21f7480b87db0fb21bb438a8409250612bc0ac83fd052209b48fc90e710a606da257d283095e0ff4083814b06aa522c5a6822b0f6600d424b84730a5112be148905f04da00cc01783530f8a1aac41b8cb120ca14a2204c3a3155e10249b3815923f2128617984a118b22c1a250cc592119102689b811108120ffc42993670b421b4c28b86cc88130a44019802f0a764d9c36986cf0b8e1aba0f8c157029a1f643be81f124064d9a0f8c14d0fb210243be83710746055c0a681810fb23bfc41f81f1155e459455d888f149e28543d28cfc88cb18ac84241f19062405c3ed86ed250637441aa8ed501ce07c2204c5dd26cd0dc60ab83710efa2c2c2eb84452112489c2aa8019201d0dc60ab814d0fb2405c3ed93670647194c2e981b782b23e7a0abc7d9272a05360db87d9029a055c0c08371243a578c4e5832906450dc6006883b210d0d86006832c85d339ec2d841b7829a06dc4e58370836f0ba40ab814d03021f642f185cb036e578c191c66929090ba60ab814d013b00342f34049809202720abc14d1076060480b8bd3064600740ab8b41113a19a4406926107e604bc84182af80de176c0664157a02e0c8c41d8bd3003a06041498157036e437c1e38035101a523c44d4229a7ba16646628089140906de0a6837082af20ec80b86ed00de46142ed88550e2e1c5471c8adb0b2220dc2ac800b0f4e043408981871d2a033411491d8829b20ec0c090170fb649e40a691b70ca6174c5e9832d02ae101a0a6c3cf080a49e441d8069202e1f6c3769233029a055c2f08f13003a47cc203868f21ea1a5444c811704ee1f140668bdd09a905360c083cf080a0e8c93c883b00d2405c3ed87d90f8e421c2e381b70d7e053444d880f0799060603487dd202e1f6c3ec87c70dda0604444883b065620dc15582ad055e0ba493c8349080a1cac1d184091c1e0d840a683cd101e226c33486bf1dfe11941ee44098ca632021b0c83b2466222470781b71af61df429d91f307ba19a47c68361081227ba0dbc8891c1e20ec91985dd0a760f740db836193ca367c23286690d9e187c43d836114d1119653492a11429102620d8939130a527466292e0855f060441d92dd06560ab4157800b106e1f7480b87d9081201cc21f858f0f4e044c9df845f863a47e2204c00d0fb20604204843393964efa20dce3f14060c0c510440990764efcad78f2b17990cae0c087db0fb20cac88f83cf081245e49df4409901e20343d7803507960d4a1e7c83b080a0f2c1e4926c8657060480b87db06561df438b8fdd10a6)))) (q (q (ReplayFast.packedGroup 6 0x152c36b8d3a852f367c55d8acb14662bb42a586d711e905fe14b883b00b221646bd817f0552168e193878885532b8c14b883b00b205fc10e804b0552168c307868f0c7e190c55d463f930229a2307c8a12b2e2d7a154c29700b235ec0bf8788852f20ec0bf821d0cf6382c84f9333006a0f14605426f8d1219ec02c8d7b0eb62b8c0258a4f15964d5c6c6854b11da26848638708843b227444d83c921e905fe0bf80591af61de4519417f83ba016441d889b10b243d487d817f0659083e3288f8f0e5620ec02c885919be05065a78591017a2d9a09fc24500b220ec620923311660d2487a889b16be235c86487e11031016641d804b11121ac42e385d30bc2177470782a90746183c534814129461a2402c8c0f041e087431f8a8f1946283c516800f0546022418182eb226a24f436a88ff121e02a466a8d07027e114c3349059268209bc42982968c7f171c2e985e105520e8c3078a690282528c344883b00b2303c107863f0e8e22cc3e388891c1e17740db8abb19220a8c044885f0db22a4c518842f060640f45ba485fa26a3e6c181842f14451d1e4448e0f154e2a745038a2515461b6415190068c7f05042ee883b041e528c30785c70ba6012c554890315fd127eacb83cd1292204c794426f906e4b1c44a86cf04de4b9c20f4297973a274c3a3804325ae449210ec2ad052d083e0a080592946183c15485dd0ba6171c41d80930ee21bac5da831d1216565c42f868312564f1c09692090d9d016610e860f0282528c15483a31112171c2e98e0f0bba1784025849f0daa23a48ee868914d2016460e8a770c7e44d45448ab1153a083c55c48e98bc2285202cc0592675127e10e81410b8e174c2ee85e111d2127c299405980b20c0c17c8a1c80b34b6c0448ae116ea44d449b893d1e4e1b643728be9187e2a8c5168ccb00b23d8c7c886291e6d23a610e860f23ba0504a5186891112171c2e98e0f0bc220ec17988531576285457a8ae301121b64484421d8282528c30782a9074622242e385d31c1e17742f0883b00961dc43758955132e565c495821d11ee23a24cbc6eb0ee220ec1e28c1d12b125560a086eb0ee2024c30782a90bba178441d8c972b2e0cb442f8683025a24ac3678da70fca386a495ccaf0a751b8636b842f07bb2fd49bb41418b8e050455d420fa5de290ca92805d06be330449489311282251c4679379067215bc2b885f10bea083c10a8f328283183c53482a9074622242e385d31c1e17742f0883b0096265c4958937130608a433481410546266496e8bf914ee50749708db707ba367c4aa8a0b0cee18ac6a986e10846359a4ccc8891c1e266451189fd1aa228ba4ccca69054643b418181b68283183c15485dd0ba620ec44d8c97246646ec0a0878a92572bb44cb860f14d20aa41d188890b8e174c70785dd0bc220ec4cc82a30d12254c36f892b1426262c044893f05d60f741818bf9146126662e388890ba6383c2ee85e120d20aa44cb85c70ba62224707860f0bc249e453483a30bba20ec4c5893f036e0f766718e1d07ba4b7451e49978b8e183c53488890ba6383c2ee85e10096265c5478adf141e11741518cd51306262c9a6893f19c649e453c49978b8e183c53488890ba6383c2ee85e11303012c4b8d22915da41a436b82a32b39183e30788890b8e174c70785dd0bc225c44bfc9b5121e41a24b8c2a907960f2401a883b21ea226c3f985190786183c1d185dd0bc2174c2e38a7f15762bb45548a15152a34446668b4b1466293c96e8ae292df08a455d4967a5ba28ca154c5c70ba617742f0883b0096101447482a90c1e22745a087f32b7a19a487a827915522574155835b06a6042c0038005009a20e436a86fd25ba57dc54a914115d925765a086691112383c114890f009638f24adc2f7060627fa0e9c2c312b200cc01781d31b7e443c2068ed492b33b041614955951628fc5438f43140924e61518bac925f054c1fd83ff07120a42495ca931aa2284a48fc62b1db5242e6078b8f20b1242641590d7127e114c6ea42a994d20aa44798aec91ef28545548a690d12240c37580930ee223dc179882718b2303c18e8b8f290e416481c8b7492072b2c3158873152a2bd43448e5315c610bc3e49319192225e460789ef0f4a21ea47bca15155229a437580930ee20bcc62c8c0f171e4164151808908a6435a3e4c42f0f924c644d38e548553177454a85d31552101457a88e90dbe0aa4571875f1c162d043f991428553101457a88e90bba2a542f08a1500962b2c2e98aa90d1222242e38e0f11ee0974154829d15fe2ed452748f7952a11744c18cd4855318ac5f489eb04ba0aa476d83690fa221ea47ac1c326b923cea3090f5168123a62e38aba8c1f16e430790f48cf717743c18d7a8a5f259c29740878a9619ec043859891bf1a3490348d989f644ea465c1ef19d522ee2a58b188ec31d8414d8195057624bc49489b3165a34744468b70916f0a6c613860a884f2114213488f81e22c9243bc2710069218634686910069216e1948df48a63193c6ca42a5854a14c2410d0f5114113ae1518305024104c62758131000913ae0228131000d13964178c6a884f16f423c85b0803f054c9984011803e13ac27284271dca004240fce2d2441200648180a08fbb393400547d78ba631042aa910d17923f8c27a85a68f6b176c8b7417782ee) (q (ReplayFast.packedGroup 6 0x1d9412e8cf8879f210487d8a5685b30f249a742cf85b20b3c16e43c990e64e5401d93bc872711143be85d7096212b428a853c87032d34622437f8dde17f2167c8350bfa4b1a154c2a9035b36a41c981ac855318ec1548c1f00e60e542c7871b087e00aa154c2cf055230b41a4c6f10e590b3e31d858f0553111ca8641ad8cb636a460f81ad05520b6c163c835240a4b1a154cda9035a196c60f85850e464dac39642978d1e483a140c6f7107109f64218b87113a0f2473d425795963c1c0db4201835208020fcc555001a171c41f8257299616dc34881f9047614c2139d16f233a137212bcbdf04ae15542e38fa684af20fc5ef82570aaa003413e840d1f4a34b4012873b04e509f641f85c717be095c2aa800d007a38e439d847704e74674020883884af155400685c7107e2f7c42c87d70642193c3c481f9041f1cec23b930c83f315542e3883f299616dc348817f847651cc225858c82bb04541ab403b801a00ea041c35f126624fc46882bd19da42441f040598d1e3584140924e8077020c0ae92791076016401d885917ae226c5a091bb07d62d0a0aec0590076020c41d8c411af61dfc3be8bd70cd21a3c8414083807601646bd877d17ae020c1e7840503021bb4acb939b21ea2d7a041c03b00b235ec3be8bd701061a3c0ae860f2b7a18020aec0592495020e02c803b17ae2bb453f803b00b235ec3bf8a33157600ec02c8d7b0efa020c54a40c7905624cc7b44083810600ec02c8d7b0efe1df43ad8bd71076012c0638a69043a4d443f9897f18cd031e22e95930107016401d8bd72b2a2bb201dc059107605fc01d808318820d240638813102243d45af889e818f020c41d805910b20c846bd803b0f11020e01d817f00b2020c409881111e643d401a80b3806223ea041c083168220ec02c88591af600ec0bf86db0f120c9c5af80311a49020e41d805910b235ec01d80b302fe1a5487a8899101e09f413c86db0f120c9c0ae820f149e01646bd803b0db63634344875b01662b8c02581f91552031c53482570106520212bc42f12ba2a220fcc83b00b221646bd803b0f1207e436d8d8d0d121d6c571872b26ae52042108587106620dc3a3420f809615046dc858b0b0e483498f840682bb00ec0bf90f50db602cc34a883b00b221646bd878903f2203c6c6868904f209cc44c82f30eb62b8c30f815d26ae1f9c57f946b2472095c1ae887b13de26944968707149e108414d88f11ece0af20aec17f04f200ec0598ae3009621cc32b8da70d76031c534838517160d4c09fc0071699031e19989708077083c527813f14d220ec02c885905e635ec3ad867b007605fc06390f5101e204c6c686890d261a5405987f315c60d2488b82970d760aa439588b31d12057416388831b4e0b3c8928e5105320cbe4a989372bb10b1e80587a716cd04fe41d805910b200ec0bf80c721ea09e440988990d261a54059804b058e04fc1a4911705560d4c1ad911f07024b8c00385370da60b3e2418874858f083c01d817f018e43d413c827d1132293c41d805910b235ec1a482ab06a60dfc167838124720b1c7f1426f8ca21b1a107c2b7027f20ec02c88590cf600ec1b040838f8e1a9c9ab403b80b23b4441d8c4102fe031c87a880f1026363434480b30fe62b8c0258d7b10b241bc3ad82f3027e21cc2d9872b0d7629a48ee88eb11da2aa44d98929065e293c778803b0f8e22041c789f0807723ac5bb89071f361c243d08195131e28a44fe80dd010600ea09fc0b302fe031c87a881300b220ec42c8d7b0eb641bc7688c41101e1a2413c827311321a543f9804b11124d5c3f3813f23ba083a09fc0191b1a04fc41b8299169a508c137802502b254b2137c00722de4bcc1ab8537086a0d741f886d30952163430f84531c1e23ac47689b313d221ec715413f86a60d6c1bd8007000a01344a740c782fe016441d80c72bc62164755813f113d083e1378aba827f503429a91ba818f05fc5a0827f00b23aac33d846d027e302c5a0817f04fe11b409f80591af61d6c33d8eab107621640598ae3009622241e783cb0d4e083c34491bb1b1a0cb45d387c71c1e14d45a186c9018e369c32a84a9256e44fc210883905323e6a236c059168211b45c483cb0a6a0034810446d9076016442c82f31af61d6c33d8eab02fe02cc3f98ae314d20a5c154ca8315e228dc36b8b81112d052613f9414816705fc02c883b0d1e21641548643006211b429a8149168635840598bcb2041190e154868f2222190c6028b4117962e249264643855244443bb817f0c861cc401a4643ab7a04dc20242a980b205fc888868f0552204c408873f29a200d2154c059222220ec42c868f0d621e24190811f23d905fe41d8ce9055205fc41d805910b20c846bd8349188208745348ae300961e24a51860f0cd2190c53a8a0314e6432c53e46bb809636e43958abf0a962b32321c059107608740bf82a918820d24025860f0cd229a455d8643295606da154ce0b1076087402c817f188235ec42c83210eee0d241548ae305e60a5c534804b05461aec5638ab725c22bc42a58937109a4d3235dc83b043a29a415183a300b231046bd885905e60aa402586d724522b2c0db863f15750b1e35d849d0b22161c16388330e8f061c978463f8a9644d2154c83b043a493214bc04b14d2521c6cf8297144229d453d8a730386) (ReplayFast.packedGroup 6 0x1dc43bc883d036e28cc0dd821383f2050455d8a6903c719e468941bb8932011a0a0c5d310b2194466f8f8f02823eba0dacaf5008e00b40278acb0a8a2aa42a58829104a1504a208777152a1dc457187790eb61ff43fd81b714662aec00785c1036a293c0ca830f1a5e247449b81e3077606ec26b41b5808e00b40278acb28821ddc3b885451552152c55d81f915ae170441e8c4127dd02ae0da802d015607f65278245054629a20dacaf5008e2aa4a20877115c61ddc3bc802d009e1d6c34486d9036e2b2c5198a9512a63f84007842f12c21f343e581b51ace42943168f888157011ca2087790ee21ddc55480a1801a2c7a023c047014200b43f98b011c160e8c01d804f015629fc1358147907600ec0278f4f06424b7484b8c55177e414c0c940ab960200ec3f9883b005a4ccc5cc80470162382c1d1804f07b2565c054c24504d502160db8acb15ae084c55d4047805a1fcc5808e0b07462e6441d803b0eb61a2413e8e7b14d209641e28a7f008e07a43be8a9503fa00340db8af514662b5c20d800f028e1b7c44b82a32b26070c49b893b127a114c4a188cd11fe078c05480ab031201fc042808100a2115c0b282150316280419c8a4f0b6e0d748b341fd81422bb2023cb010fe6382c5cc8e7b078a29fc00680a115c63634580802d0fe6382c5cc8e7b078a09f453486a110764ccc01d804f0eb61a240fe87830b96006442c832d1d1209c495385552a663ffc441921f04a62bb451995d9038624ec4d98c4b08a612a45e28e45207e0264023427188362aa45768a331596151447a41fd805a1fcc5808e0b173239ec138827b078a09f4050803b009e1d6c00d878917b60cdc19081fd03122aa454a8ae31b1a2ecc4d488cf1cd102863bb8a950fe62c045cc80a11cf643ec13e8a6914fe0a8c01687f31602382c5cc80a11cf643ec13e883b26660a4c1b5849f0dea20d47338a010ee2013c74480f90ef231bc20d8a690eee0e8c334803b1596117c02889d324c6502442990cf00fe2c741ae81b715ea28cc56b8aa9001e051c2a28621015223f465d445f8fe62c047058b99014239ec87d827d10764ccc149836b093e1bd441a87711cce1de4637841b007612848f4800b08bd128601687f316022e640508e7b21f620ec149836b1cce28043b8877918de106c3bb803b10a62c7422fc1b714662b5c554800f028e18842a2856286d711dc2d5873b0ec50a4e3f98b011732028473d90fb04fa1a843bb87790ee220ec99991dd05250cde01d804f153d0a4e41d803b001a3cb41968aa90b422162050c7770ee21de401687f31602382c1d1883b26662e6401d804f01620284135c1b715962b5c55d8a4f0427573c6a440a1907600ec02782450426028484b92328467152c17c829b2269064e6d487a70325084e019883b007609147448d03246639b4441888108be0c740c9c24f046503663be8ae2805b00b424980d90ee200b40258ae315ea1f9c9ab853d0eb62a540c98e55085e537c5544193805a012c4d4896526ce00b40c98abb0aba03643bc8a330a7a2a540db800f0ee22b8c3f3875b11961a14a658aa908a63c820c9c0d90ef22bd4519853d152a06dc00787fb0ffa00b457f877115c64d5c3f3883d0eb6164c9a288a70942180446589a113522aa49c68c71119e2594217915522be2cac852402d95ea2bfc06c8779146603643b88dfd0a7a2a542bd860f01b21dc49ab8689036e1dc43ad800f0fe645e4534803b0e4e2b8c5658ad70c9a2aa40c9802d042609ac1498a4f29fa138c4a089a0852700ec56b917914d20a4cad741938c4a14ac33684b90a1e122c4b089eb12a226ec19b887a805b00ec56b864d155218943f9917914d2222440289c3005a157c4d089e9228e339443d819306d623822afc7f322f229a406d803b15ae19c43128941128e17e42fd854b0f3a2aec945855e8c1f15ec06c877126ae1de441e853d0eb62b8c58081b7152a28cc56593670c0226845bb8b2d18e225ec321862b155207e43078abb112234f2321ca95111a183c5b98aa88c1f06dc2e981f918822aec70e8a4e8c0353f472a8a4f085e17f662085d3155116762e98c408af74efc14ac03b27290366a208b01007603649df42878e1e163206ccaed0a7a2a54a208b0100762b5c57f804b1596189457a86df10761d6c3f9868922f229a415180d914661dfc193935715c63f84554857b10b2293c2e0859d157503663f99441160245e453482a307b22bb40258acb15ea1b7c3fb87f9152a06dc57f8689001e070c1818e4f15760a1c3e787d10f2e03642e08aa90a8a34ec47683b112364e0c0f240d98fe65104580917914d200ec56b804b15962bb457a87f7001a56bc5278c59155200f414a894509c64a2c99380d9117d157e2e095af149d0a1e54a87f328822c048bc8a6905462bd457686df036e393c55d83030386003c1ec803b15ae2bfc0258acb0c4a1fdc3fc800d0d120a1c2a28aa90b8256bc52787a5007a21ec14a89ee850f0a8c69d88f111da0ec44f7891b11ca21ec0f2892706d20a1a29ec7f30eee1df43c194411b1a2bfc9ab8ae3036e2bd45808a3315da012c01d8acb15ae4efc8bc8a692272293cad785d70b962aec707866b19ad14c628e87c488db171c2af883f299616dc3489472886b0d9c30544058ee23aba1f5c83f0de6370c963807709a611dc5bc849687c3))) (q (q (ReplayFast.packedGroup 6 0xaf40288fa3177a250c4f588651d4a21545fc875b03322b2c5768191031606dc54a8e5f1f9a36d41d981c3001e3a9c46084e316e218bc492893b10f623343e781e504b63ee20dec73b26aa4d1421a85d3187e06f442c832723862b8a0ded355086a174c61f8367053a1cec15e80511f46250c4f58865105a20bc2c5858d0c3e0ecc43d84e30f8e394c10481bc833330fc1b3829d0e7e0af45de894313d621944fe8a2f145236d41d980531cbe138c11c81691d4e22e4317891310f61f4c0cc473f856e256c79e473b85f206da21acaa9187e10d40db472d955233040db450f888a17442c685911066187c287872289d313a4273887a8e57009c01186648e1f10dc8b7858c8e0f18f49fe470196ae4f8c773861a8db720dc8a98a008da31c749ba87ec84c31dcc13043b78fb22f547f883b710fe3f4c3c08ca48d7755a443f46b796ae046408a8f5d09a6502235ac63d01e21a2c65946af80ca1632356c0090df6120a350c2511fb519ee1319394889f29cc2278b7a8c9b3efc50790a11569098e2af8b0104c6412c86480a51b720eac55d8a6915822c0400685a484c7157c1318777014a4d9c1c68e411d123daa03cd231098601e2131c55f26ce0c741318bcc8abf011c168855f063a1932330c5dd2345193646a93668abf011c2af80a521924d9a321c25715ad157e023855f160111960db8aa91596119455d455f95963bec57f81b715522aec2328a4e829b1df40a686ed0e3e157c38e42d1808e4e52033c6ed05a2019c80b871e8c1f14dc22184b08ac7384c54e455f933a110c21c8482808f0cac02393fe837b40643e140478ac60cac2af877d160237ac43e837d23623fc40de8efb0fca307c1d18113008e3a0444991f913f20ca481a4601a0462a822b1c32b0abe2c0453485631df616ae6dc8e810b4b28cc50a8d1315750cae3be8c970655158e3be85e30ac6480c19545639d724ffa2afcc9901ee4ffa243c6ed090e1f64aaa871d21c2110c21c803321b2120a2aec0a516ae2e72177c7770aaa0bba29ec701258d14d621f837082ff15542e0883f255a16dc09c817e8a570c244d7450f8f8e21ea26bc0650b1512f612387c0875717746208831063a38c4a3183770756460ca1e8d5703fe056c56e90f3006a18f468544b982660012241c7bf0f86147c26a432b8bba12e429b832b2192215441682950d4e22cc8048c0a889f19e453a432b801a12e429b85dd00760cac488951927290cae3d38019097214d42ee90c910aa24444168831107e0cac2568483089e4dd40a6925d27a9113e00487a70076434c3a682db224a19449ca432b906243243d385370076135c25e8661065621442278c61043d135e3d38009087210dc869874d224a0b6a25ed0c9097a12a45da8c9e897b14d429b84bd2476053405293210cc912f641687e7043e2d9426a899e8973177442e84b90da22e7c8648855107e003481544b98972003400c44b98bba39dc2ee90c910aa20fc7fb44af806600bc35742b58ca21c5427282b50d8d12a632884e51f1e22cc27e900a89431df4222874301823cfa228c033005e02c4228449f9cc23d6a24cc83d17321a0c705445f95662b0c52382331419115e2908b9887af002c16b43bb86521ada1cdc5550b82365446c858c86d7017486640a18d1200b457a804716020dac1cd87f301422bfc52781b705f20b640258acb036e45e45348bdf1e862aa21cdc7f301422bfc0258acb00762b5c31281b715764efc335854b22f229a43d28d4919ae260c3c9839a86d700b40238b0104261a243f98af5014209ee16c8afe84270c746fa40a180962b2c41d803b1732382c999885510ae0bcc0508bcd048a0c8453f8a69079a48cc519827b01622f7c2d28aa90ea6151405bcaed0dbe23d2050ce0b074600ec0258a4f010a293c7058b9900762b5c025800d04fa39ec5ef83c515522b2453f4047805a510441e81b7036a2bfc0278acb008e2aec04486790a9616644c5893f01422aa44e28ad7115e29fc42b8bcd05e6293c75b8e1d14d20e8c6af40a1808e2aec0da8aff009e2b2c33c88890a9606dc0448599131624fca20883d005a028456b90c9152a215c05b82f314663adc0078a691e32091425740b7907a303460e8c8a8143011c55d81b515fe013c56586790a9606dc044859913062fa4a20883d005a22bc12b8bcd14fd011e4449441107a00b45fd8ad70426011c1eb8a4f179a4fba023c213288200b43f98047016e310a023c1b515fe00b4a20883d17f62b5c0278acb04262aa42a287f315e600340238a69048a2d345278039097a0282023c1b714660c0c41e8bfb001a0a8c9f78bcd1312011c7964213805a2f7a0dac02d036a2aa41098a4f111622249b28873001a0dac56584c30f4a2f84a61436b91124d940db862b210a2f8455d433792ea31c485b4213a88220f401681bb979a4d120dac889005a510441e89c526c902ae37a86f70015011e0c48816805b06dc0239441107a06d4055802d037629fc752804f15961ddc54a877115c61de43ad868915ea28cc36c800f04262b5c33783370b8215546208b1d149e114c356829b1fea1e544a989910bee258435a848a866f2aec02394410eee00b441e8771009e2b2c0da80ab037629fc3bc8a3304262b5c3378d1314d209146af8293949e09c61d18084837706d4055802d009e011c56594410eee) (ReplayFast.packedGroup 6 0xa8c4a9879506ba4aec1c4853724021cd434987a709e2128c1ff905f03b22bd436f83cf15d91e5602591f903421dac1fd872b286e43d4366442d86ee10b23abc84926850b2e4249343063602441658797047e27643278983009636e40ad884b0eb62aec3ab819b83362bb23abc9770dd621043ab905903b6114c6c080ca8c9f28cc1308ae2847f0c6c42485d900e208fc3ca8c89257611042c8864f26851e5e18b8793274d1e5611f90f88f270e34048831b02b61e4a399cf6b110205543b542cb860a1e5a067c15b258e20c418d87950a1a033c5a182cb0e651e5e0488a328f2b20c4821906717b91e4e440876b8802093c8fc423fa58e20dc038823e8e6720c4833840110ee0fea0f0c15b06361b3439987350d1a14dc01a92bb03c11d8e34786cc8eaf1bbc3b9846b108241623a6c23b19620b6a3a3c3831f1d1d0e2ea91c50ca23e3c94a8587115a400c1cb473b90860ddc155902d28da39ea399c691299116fe2df8f648d5f3cec0d48da88d3b1bc437786ae8d07293c39f8c588ce72a743108ab28c8729a46cf887115990cde3398a4681173cc404583368c731c842068ba88c631de424cc6f3100e115e41e874f08ae1262317c873205a0b62312c6391d1900567bb80148beb16fc2228e2d1c7117ce408909e882f20cc20b402b835a163c223843f201600aa2f5ce831721143e1a4858e89d30df441891b109c73cd444044b58f0249421f7c9d9279d0cf619e83c9a5ea465a19ec071232e069c96942fb886e161a130c76b109508fe21b858c84330c6447742098dda01a41308c4e837b174441789da82d3170c687402d8b8a1d5a009c013005a21cc9d440cb8196033c2ef801c802700b4439934f005a004c57e40f38d1e03cc1f741539082201c28640138332012c4a88943187e27ac4328367053a05a417d8bbd057a014400990f5037a35b41f784e9105a20bc5658aed1576397c2a5895302d61b5c5718153101a22841d183c909c6317c3e3823925923a9a0a9cacb0a960624432803502a6143c43d87c7047e1c8c10c90e10f86082419c833d264e3a9c33b84b50bed143e30f862b0d9e1b3455485d11f2a163a274c50d20ce239a1f7c84323821cca0dec16915e9004e0b48af5078a00cc61f8367053a21940cc82fb057a2ef4025880f218603cc86f87310cd220bc0de805112a227ac5f48aed15962aec2a5895302d61b5c57183ef155218ac798856d10f613a411f801287df056c2ea92d30b1a0fbc4ca41bd987e0d9c14e82bd00a22ef40c48199009627ac4328a1515da2b2c55d94c30112152c9d78a3b0dae2a542878ae282d30bec025836713d62b2c0cc89bb128630fc432829d177a0af40de887b0c5e18c40b488c51dc2065c11c8a3315c60ce419e83a30be617d484e87a315da1fcc420844d104105a60258acb0c562aa430f805103120a7476e8199005a250c4f5886506ce21cc0b489530dce1b644608ae300a6143c50a815b0baa17ac20384f50b2106f61b3804b15960a740cc88650f9e06f44a985410a96151455d8aa90d1e210c2de8fd8837b219437387d10379184636b8ab48a1b2274947889a87930e8c1e284e321ea082488c889a867f1114716858e837b250c76e8799037905a62f9855102d24a2a0ecc7c10f7a08244168d33067106f6753833c83330f6c016c02d03322b8c565802d13d60d9c432850d10f6394c3e381bd107600ec4a1829d0792272c55d81d90a96201c19f460980762b5a286c1bd0076066497b433f9d162bb20ecc1d911350a1e3218aa883b322741d1813b09c602c4104851d0f8106660cc8492837b0664580402d8332124c0168aca830f430caf180878c221a0a016c865033200b4580883b007630fc439829d030e25f431285c10bae176c5598a0d151a152c17c8953177a1b540c4808715a61b7c7c28e591456060434e40878a96219414e8953187e0be45de816b03121b541b38fcd011200b42eb85c10dfe250c3938771193610fc75a81b922ea24f4487850d010e3f3c2d68f86830f30fc4f5886506ce21ec3e381d9030e024c3b8833e830f00b40cc8b01030e0a1c0de433f8e3e0bcc7e1428780762fa415b83c915da1b7c56b8af5001a18244e58ad71576048c84141bd90ca00b414e81bc83b32194016829d0daa06f64a985450a962aa42e08aba830f27ac1b3886510f61f1c0cc802d160220ec01d8c3f053a1dfc6de8bf92ae60bcca948bbd0c160624a37871f0b821b544a9854b2a4500b61e48199056e0ccc580804b243a0bcc1948da1033206f40f28b0100762f5c7568aed187e0d9c14e921d05e60af4028877d0652012c4f58865056e061c016887b0c3e36542c58541213a3964a4795e2830f20cc143402d8f8e06640de81e5160200ec5eb8ead15da30fc1b3829d243a0bcc15e8051177a06243be875b0652012c4a188730e46111c0c386630226046401181d9139630bc016807f067e2bb48ba825b927626cc9c78af483b30664580803b009609c41fe829120be00cc0178cf6830f21941b3829d056e36542c5883725e207640c3820906720e8ca478b4083cb0c9c71741bda2ca066661f89eb10ca0d9c14e843526aa174c39d8bbd057a06240288fa3037a0664416882f107e162c30f887b0f8e2b2c55d871f001a152c33c877f0b49066621a9355268a174c0de8bd7247630fc1b3829d0e76)) (q (ReplayFast.packedGroup 6 0xb8c6dc43099486152c52242e384d6057c750870c81df00040ba80ef01423a8441d883f05c6241c487800d1c510b8e070800102ea03bc0508ea1056a20f426042b59d8a1dfc3c5417590762c041d183b309d229a2077c83b107e03840008e81160220f48f5889313f225e44c28175036e42845598ab101163ff40778a4282eb20f40ba8d8d1d42098e6f68aa482eb20ec41f80e100023a0441e815f292e4e2c3be8ec482bf0e4432c8da917ee3b5a077c31d177e31540f98c1e8117184455b400181c220ec580883f107a03bc6dc82b500023e4c64b868901163fbc13181751552057c0db417581de0ad40458fef1076098c854415f81463634483882b149e243c499864d1ec606545138a392141022e41e82b50002325c41f80ef0116187c6d3838f27222202045c83d056a000464b8f931b1a0284344883f01c203bc6dc883b1602220c43f91b118aa0d743e38a6923ba0ecc41591eb126619a498b85631f7e293c5ad91d10c16359202fc1dd21050006006830905c600040e1815f01c220ec580883f12b605d45278abb142a02248e390a0800303bc554815f107e0384077883b160200045668465148900060af82b501de038441d8b01107e00047f78a1d08ca28da000c15f149e20fc55d8a9510762c0433c829b05c6057c0709231056a20fc0778db9107a20b422e8f5520f24b0c1b989830dbe1b8c61f800115ce2be451b81810efe1c7c9018189064500065f489510cf218ac009909b22be022c02f8003118625b4482800085c7057c41d80e101de2c0441f883d15e2119452541c5976e2cb43a2415f907a20fc41d80e102be03bc15a82e3146657dc57683ab1595057e184883b01de0ad4171883f01c236e4580883d106220b48ef815f156e4c5c54881c515be10bc67f897518e20034114415f905a20c48ef8309107603bc15a82e3063a0384918883f1b722c0441e8abb152a05d422e8f551306268c5f483f914d238c41bb818902be580a1fcd5a52931057e416883123be038498d815f00a2426c562430981de2aa2171cfef0cf50ad60708acb10762c049298a7f056a2bfc41d81cc856b20ec580883f01c203bc6dc82b5157606dc52786791ab50ad641d8b0110d220fc07080ef1b7220f45da8245109a29a40508d8d054647ac33c8aba82571d9c22e81c301120c0c66a90131316209c83940ef907603bc0959394837b38740db4169905e48e490c8028825704ac2e9882f237212a4328887f1106194c15a412b8ba620bc09584bb237104ae09580ef907a03bc18e832702d22bb441f8b0b1466293c55d81b71f0a2a520b4c0ef064e28cc077831d107a293c2e982f3107e2aec1948a1501122bb414d882f038606f417640ef9076038438a92310ba62c0441f883d10ba1d6c0b480a107f2363455d817515962bb4184854b14663b4454a845d18ce26d44d9890f13f6167c44982e301dd0fe62e9885d0eb620ec070883f107a2c2c3bf8acb15da0eac51941698ba621743ad80e1107620fc41e816915962bb41848b0b0757070c5808abb0cf2152c0db8ebb2a6e22346bf430983ba1d6c41e878915c61c540708acb107a20fc55d854b15da070c0ee86d7061206dc18183f8861320f441d8aed038607742e98b01105e22341d9916914d226bc1d58309149d0fe641f883b1576038491891351a760a6c53483ab149d05a651985d310ba1d6c38a8ed10efe05a20bacac1157505a641d8b01107a2a5441f8abb15da11740708acb0a9619e4918882d15c61b5c6b5949920f21fcc5348a4f015a40dc27240e1907620fc41e80e10f2605a43cb85d3272a05d45198ed1064e217441f883d01c21e4c0b4883b0f2e4e543ab882f28a6174c6758831105a3a8c465884f015a3df427e87f1103a124412a946c82eb1e5c41f883d01c207740ba83f91d461e221fcc7930f2e20fc41e80e102d220ec0ee81750eae4e543cc85d31e3a46cc8d1948f17f905d641e883f01c21e5c3ab879302d220ec9ca81dd0f322bb40e185d3105e3ce455d8a1501120c0c0ba8661149e45d40dec93706122b8a0bac83b107a20fc07087970eae1e4c0b49395105e3ce40de8aed19d6232c42787c70fe2008c12a824f02ea0fe452783a3126a2b8a3ccc5d319d6480c0ad8ea30f1212743694797907e20f4070879302d21e5641d93668f2720fc41e883b009e1e4c3ab93668f27013c41d9395107e20f4070882f0f2a161c2c5931d0f2607bc42e831d06523d1a3c9c793009e1f9a3cac04f107e20f4070883b20e91e4e027883b26ce013c41f883d01c220ec78e8ceb0ba63a8c98e91b3272905d641d84fd005209541298175051913ce2798afe89cb48e427247578c7a0382399d12309e21ab2395d2391f2d190e55d81e3836e28cc565854b03c50ffe0db8abb23ee2b5a1e7c13524c108fe42b88590b961e220f0c7c50a3a2f3a0ecc04b212d03a63bd86f301d1039611f8793109203940ec823f10921e4c0ad85cd1326024418d81e10e564ea48fc8bc30a6e4aea18bd177036104c609885b6847f1d5c11f804b062d08fe04881d9132608fa165c38d23f21dac634423f871a0c6c39941d981220c6c3cb804b047e07641c687930e65053e025831b06ee0aac60483c3085a38440a78007000a076c16b426d84da4b320ecc797009608fc6dc809106360b2c4a1875702b6177c216864314d2) (ReplayFast.packedGroup 6 0x2c0443583b310ca114c57a8aed1466192454a45f98cd2224c4fc85f9125a3cdc7b140a785d623e405348658b8e00ec5808001299616dc334807f1a8e224a42fc00d0ca21452429c54b1575214657f884914d229fc1ee8203007601ac565800d1602325c5248a0f156a0be4a5b8089258916960008bf90ee227140e9420380d600042ce8c41179a412c6dc8203063a00046208bf905961b140ac8c1f1735080e006803b1602283c55a8fbf1a26080c51643dd80d62b2c7c9800107ba16746208bcd20960c741c68db90eb61bfc01d8b0114d221ac2d28a891e06123454e45a580762c04534800d0cf2080c2d243dd801a00047d783dc909f21ac1d991ea87bb29a4554800d142a2a5401d806b1596151437f8f93160221ac217884f183a3634527805d07b9213e527867f995a28ca1dac86b076a2c6c33f91ea86d715141b54849801a20f457f483f9182249241ec0010bba21543c1803b160220f441f83a310fa0ecc534483fa192177401d800110aa1e0c42c82f3107a31047c98aed0eb62c0457a8a33149e35dc0e1829b1af920f601d90c90002177442c88550f061d6c580832d048a21345348aed15ea575c77a8a3290771b5c4644829886218a467f45f993ee25444fc89790c5a15bc07f85f890470ca440cc00110b1205e2a28fb4900b15546ae933902720262295c6d70a5634723c9c0011d4627123a8cbeb0ae100b601680a483fb00040f281fc8a0f012c37988070ea21d3c237846b179e09d613a923e81330264a3985068b47305c2d18bde8d37114c62640ad815a0e6c37c86fb00c902b63c980ad0d362cf23c9c03b00961e4c886802709e2087c3de947f101a39ec01a80951871066650a8ad71576293c6a481991305200e004847510824c1a156c2ad22a51ff668280010dd61dc449043fba58e2aac5ff911d07f51fee37680010ee2201c66e8eb31ac6382490b87bd253607523fcc05716691fb65698123156d1f865158123144d1f4e1788b008f9f16e474047a590e64d9c55d804b159619ac56b47a1a1ae26bc1708c4a8f3b072480643f5878e0fd23ccc9d913ae397c5968d52824b1d94092884a8e6b485c23e85230f7911ce2398dba82d30e340e88884825f194408a825500522d9c27c86c9025e13f42c3855925e205a439a92e318aa467239ac6c9025e0454014873500e202ec1cb8e47043a2e9472d469d90661a723cbc8330b151cee3f98c4c8b4322046d98f6a811f578c109831d2b5e0f3c2eb878921860f1c04785a0879f0c7401d8001181240b439d83cf22f11d864f38be329f90bde36b82f70ec11e5618e838d059648940898f6a8a2b443428a8d948f2715542e0910d1c72198a3a2c4150e8912b69ba871d096212b465787ec895b1c7425884ad0fb63d5a3abc6ed00021dfc31882c10e3e1c740cf843f169a1592103c1ab0efe0c841038b6e8e4b1d5c6b645778ee21bac00080870ee2084c5eb86eb00022fe487d8afb0e4a25640ea91911da615dc9af41878002061a3abc08721851d1623993888e4b0004375877105861d5473d8ca8856b32ac15a4715918e200a386c49716991c061559062827f012c172948b06a614a409f408f8a3a148404746e3822e0e5416b40ef9052208c5db8c7101dd1ae642080331026445222dc6eb08b61c7a0f3d19b088e079a35bd19d0b1d14b668c852c8d6b0c9c49146af8aa22b5a28accd3185d106622284ad0962145420c900f24411a6e5e08c2e8cc3000493544e589ca12fa329c0011f5d12f625e922c8c9b000432885d3138a4974954887e8943413c355432b97b60cac1c984a100311426000803b24d614248dd93328c8f2fdc44146278f02196c31345f58f023dc42fa8627983e1aba2bec57d25e118460138f108bff01a435c4281855a0a0218fc31f25fd083e422820e8b3f002c2c54563806600bc6df455182462aea145c033107246441454509800202c401a93c3168102165279487010914162c8858d1b524dac97844a189420e4a1e4c837079113a689e8ae289cb25a458d44a9905e12a497844c78b6a4afc7dd4201849e0802254c1cf2159122e2848505091512463918f6f0e490fe6419929725e10b4e169872287ef21fc440865917ed0fa62ec859087a74ecc38042438dde1bc40ed418580022fe2070c19d0431031607080f1018a191c02783d31965031602580c50309038607085570d36134c37c890d24e20894a158255209d031635a80f1009603149fd8cb2817302e4057858c818b0fa41e0888f01c200240788557025e12444868701098e163c2c383f92506522c011824322de03141fb4491825e0f0407892710c8a522c1218e2087d30f0407080f10aae134c486923524e20894a4540e181e20384659864729d2012c5a68feb0782061635a93fc81c303845a68557027604e49cc8491121903865a680f10062155c922813b06b60fa40c284a901c220e2254c557169a00c4922813b27321ad402588ab23623eaa248c0f106aa3fac26588b10d6e00a21fcc009005e155c9388231121a163c82784c7169e045494183a0875746a41b883e8871f155c21f837126390c8e2ff85fb0aa2189c46242e5878613a2077c2e50b35000600080ef0f2907f691d855e81df03bc14d81fc85c7091452740ef9076038458092371076000407793fe82eb230c48240ef907e0384000817501de))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6424f897512f6115422c894712c617dc77484df0a5e12fa02dc09904ca412c0008c410eb200b43588569014a150c02d8a8f141e2b7c516812b1945016e2b480a5159618ac04c82652096150c01d8001179a00b43ad8c41063a1d64439807916021ac416e8a051522288c650805b134226a40e088cf0c49016e33c86d70c5621cc3ea9505038225d46fb856d00a2015402d902702ca274c11482992b39070633c86d7176e31c44a38f810382543c8aa85f708c2139216ec569014a2b2c31580992096150c0008759005a10bc98c897518e20b7401d8b01156e4c5c11442dd800202645e6875b20960c744398569007601e458091e70dae1624246837725950b660d0802d03450b562f088228347293c0068a15152a19fc57141a1813200ec58081a1183a4d120d0c2bf013200ec58088a9005a21cc2b48079014a2b2c2a2862b03420c9c51e8a6f14f2068c53d41a1813200ec580802d0002068215fc09900762c0401680010642303c0d0c859152a2b8c57685c723ce2aea040c0a5183a130c0008c411be60c7404081450342056435f83fb287a54ac2ae408187124aec1c5936d09960e6441c8081296200bc9c9892e828b0b7416a8145258d089e4ad873f1439074e000803b0dda0604a13874508d906fe37587710002074a06cc6eb0ee22f842d2402d90e602642ee803b005a07f49ca40c7a10a29ca016c1bf14d202642ee88730ad200ec03c80d9044e00b4565854504ca3fbc7828a4f053a0d9c5198aed001a285457186d7018d089e1138265813208f601d9348844f21cc2b480990076177406c81bf14d23fbc5278abb146606dc2b48435126e026401d8b01061e52da0dfc09900762c040df8fef268906fe04c90c910e615a404c81bf0076293c2618acb0a8a01e4106c29b15da003450a8ae31466065436b8c271ec506fe2ee803b01b3000461b867a813321cc9b281bf01b202642e595af0af5026604c8aed01b206fc9b2804b1596218c2a28873044e16a451995f70386083453493bf0546272c0508af50dbe3cbc9c74227952a2b5c04c8aed01b24d940258acb0a8a18d44398ae3197e394c4e5857a842312e41ac40d9837e02649b2804b1596218c43987a5041a29a40258acb0a8a15a45768abb001a28549df93af042656bc36b80d90bcd08360df81e3a6ca21cc1e7857a837f293c0df809926ca012c565854515ae4ef463689cb15d228520dfc00d0ad206fa0a6c04b1596151450889ff13fa1cfc0f18a0f03860a6c1b98953105623c44768d871ace260c4c8897508ba08a433a85f71e6218dc0a684e112ae3cdc50988e30422083446e41e385360dcc36b9079032a254c475882b11da359c231891d130626bc5bb893312ea10c433a82bf0c6e08f204cc1e3013200349b285690406084cad787770bcd080e43982d883c700342b48099037f1e944399484813302644398c1d277d026604c8771037d02669b2800d277a39e40f180991022204c9744099ab5e3c141018099041743ec73d4099863a41b44508739078e0262101c47908ee472c8fe88a083c74d940258682837f4d9402593bd1cf20034109868281ff293c62c830f1465037e18a8a3280d3029437584c300d100de01b80ff01bd05ce1818195044d0536025814c80d301a42ff934708090516892802324b1050e17f88b515fe0a8c438862107b215140008a9507fe07a4571858915da303c52795c300ba3f5207bca05140e283c9a98a0d0c42162205bca07141e1b5c6b240a7a2de4392040cb570de6082a001c00300762c0404080a714d20ea4435884915fe00040db8a4f152a2134050804f15ea2b2c07b8aa90a8a050c5fd85c70eb6216417983211466003c0a2817315c61dc405b41738546151443586d9175a213c69d87cd0f9619f40df88bf0769050e0db804f15961514580930f157503de426804f001a00ec58080010ca2174c3eb885915760c840f14003814e29a40408aff109200ec58081430dfe03dc5658a950c9a06dc185835f053a0ea44358aa90e5a04042a2805d125224c47ea89f31282233c9bc83390ae2036c06e85f102e6108c44988bd000609943cd8b1b0ffe1ba20a1c081014e29a41af829d00762c041d4886b15fe21240068ae3036e080c32981431551080e01d8ae3160202840278af515961b6408081f91576152c33c91ea82032aa43968545184d029e57f8849000209141d384a7248205043448acb149e0a6c5718af5036e2a54554842f0db2017440b408195fe2124040824521521a9c122800d0002029c1798a7710b20df48d886c51b4e1004147876a814f129c5658001028204041228a4f248200040a083a71552129c56586a70f8e029c54a800d00020f743ad8c9110ae0c9c53f40a78076129c5659241001a2c04358800114f2080c55a8ca323f6029a1eec6891fc22eb46c68a7d142630748628a30840729e450791b10c3e4212053c3a701421a249208245001a00045fd85c700721e2442c832d10fa353c1d183bf25ca2192040caff1092003401d8b01000229a44358a7f1f2601ac0508acb07ba080c4288bfb0b8e00e43ad885923ba0bcc19386491492283c54781f9145a0ecc5519359001e219402e80a708a601fc04087510b6a108c21585f88c9300042e38859064e0bcc53483dd040647745fd800d00d62b2c7c9877110be040401c80a10076) (q (ReplayFast.packedGroup 6 0x6964c18be9187e332c43c860a819b0ac4aa440c181761dcc375804b1082021c06081a5236a04dc1e383cb03d6033458681ab1fce1aa42218439258e20e402182db20160954990839c819b02ec37588410ee6021c0d291b5026e07ac1e583c70746033455d8a15149e29a4ae187f5155107ae21e8471140216ea066c1a5108251ec3b986eb236a0f1c0258087026e04b400b93db01761dcc37594c90bbe183c06681170cba19920d2c7730dd62104043889a81ff003c57f40c190821dcc375880701d24bec3a783cb039e4a1a05dc7730dd6313c2228c9b01764be491085d7017a0afc06087d9034a03fc7d58841100e0e0494381ec81ff1dcc3758c4f01821f6405d92210bae4be407f8faa834b1dcc3758c4f018202ec2228b850f5a069207fc7730dd6313c06080bb2442175c10480bd057e21045b088070e7a113494081a50756398a060c7730dd602ec91085d725f203fc06083812771030607f87730dd602ec91085d9088a02f45f68c4f1b62496c19f8f47057e326c2358b8522de0abc0d280c103d636ac28f835723ae3eda0d2c0bd0ee6111464d846b055e07ac3a940ff817a11145f682bf0ee61bac6278db124b60cfc21487730dd602ec91085d725f220e442093b8818304543d3833e817b1dcc37580bb2442176400c84451b62326c62782af017a307c6d4858f203e05ec8c987730dd602ec91085d725f24ee205ec7730dd602ec91085d900320abc2eb85af088a36c464d8c4f018214f40d280ff0bca1f6c039858f0f4e044c08682d728120b0405e826d06623aa404f42c19b2e4b041fe8330855f02ec97c84450ee61bac62782c9170a144ca9940ff8ee6111464d81a5017636c43758c4f24b64c842c78b47170a002a060c7730dd602ec91085d9003211146d88c9b189e05dc76a899d001205ec05e925b26421ada05ec7730dd602ec91085d725f211146278209017a1d4c2378bce817b202441c95330e9212aa05dc4451b621dcc64d86eb189e20bc71682c102ee482c05d80c10a0a164491d925b100e02f2060c5d70ba215d43b986eb189e03043f1864727b503062eb85d1268502f691c8faa817715e471684450ee61bac62780bb01fe1f8c00c84bb206502ee2bc8e2d0ee6111441786eb017612b400c80c113824d0a05dc5790ee60b0471686eb189e0b5401d81fd138e02ec19680c1017a02bc157901685ab38b44178773058215e42aa855925e20b549d440bb8af220bc71684451b621dcc64d82c102ee482c5d585550aae4bc43758c4f10364c8436884af233a183c05d8dd285ab1dcc2228c9b1b6205dc3758c4f0a0e1ae499086d1233a32bc25880bb268643d46e942c1888a4bc40d28c9a82d30c640b442bf8de2364a159d2f10b0e162c220901f00510996978859e848703146b98b4d27660d6c80e951483a71b6445d41cda8c243d20e0c651220106ee37988410e4906d69198508835321cc00183930bae11140d6863b0b0d068e2e4815b0ec505a60d590571fce495c39084fd258e503c21c843f224a103400d912716da05a47219321100e1c449d441a184864c22016c02d000505be4078e7a82cb20c4286411f8536099a07fcc1f00de1412064c4b70c5217da063c1a91e7502de000956a8133111c21f84450aaa012c00082c10dda20e439a8538810308b46e886670d5901e6589837080d3174c000863d19d6155c1c7913123524eca02dc00f14e200b601d81cc801f026401d8b01268a003c02d809900762c042b48069005a0acc15f8465149d00b60348569271a020404c8069001e016c729803b005a21cc2b48079000202dc565862b018e2f343ad80c9152a1f2457140c9801e2bd2063ca3f1492293450e876d0f9102de2b484c314d22a545718c910c0e2bd2040c09901021784034805b005a15a45ac4081805a016c0008c41034501a602d800f013200b48258069094a068a034c0992096293c04c802d2096171c007805b1ca621cc03481a3064e422a034cacb0b8e3634034832710ba003450a8a9515c61d6c1b540699b1a2b2c2a2904b0ad200ec03c80c905aa4d6c14d85450ad202dc476805d12ea37da02dc00f013200ec58085690002016c2e3885910aa2f5c9a281b515ea2bb418e83270eb6029436f8a4f14662b2c68e829b0a8a09744d7405b813200ec580934500022fe40348569014a150c02d8aba80d300b404c87710102036202dc09900762c040078af5005a15a40528aed2bee3aec34c8aca801f026401d8b01005a21cc2b4807900021e4402d80691596151431580c701fe1d6496e811f142a2a545768a332bee2aec0078ebb0cf245847c08c73093e260c4c3895f00aa10ac2118951136617dc0b7848b097e23044b5411f81fe026401d8b0120964d1207fc0c70ad200b402d80691596026401d8b010d6205943bf8a4f001a285454a8aed00ba03fc84d897518e2458455d811f03a5059602d80c7030215a40168069159618ac376809900762c04454800110aa1c7438f85e10b8e10849a3931912ea31c47a6803b160200045fc844e818f15a4016805b00d22b2c315809900762c04454877117ae17842e3808101b228f40638a028103026401d8b01000206ea02dc791013200ec580802d10e615a403c86b10002068416c875904ca412c5e6875b00b61bcc50a8a9515c628cc0408abb271a10bc56582df0cf2) (ReplayFast.packedGroup 6 0x13fc27887bc825b3a842e992391ade161a04fc001008639d402280c5045608949788e490aca319437987bb025a0d54099838f013e09942c3858b056644ec27a944f0a2a11fc0ae866722f2060c09c931f0d49057600080431cea159437981331c920e3c0228225013e0acc28a847f25e2162ca27901f18ca161c89d84f5025a1eec062822b0282382c75086a502c604e6293813d0069027e2e18001008639d4724812d25e2027ca0487dd1a3645e483a409f8ba6170400080431cea3924099838f013e04e40ef4133808604b41aa80011cea4bc47248045044a04646d49239005204cc0ae9409073a0fcc0efc8a326cd06f62a5959d0b3105760228001008639d41128da915fe04b491c92f11c9205720c1c00107e22162099c001008639d402282251b522bfc0968355023200a491c92f11c9200c4099815d8fba346c8bc936482674bc41d09408825b011400080431cea159437987bb25e23924062822b044a039c01f80ed005200d41ce8133247213ec27b858d0bae04b2099c001008639d42b286f325e2392401f8045044a039c014839d045603b401a87bb018a1e5c2c785d30bae13d4096c47f0a4e382c35240c58456089406292b924e200d428e901d28060d446ed4045808639d40008045017a20d48de8b4c817b39249d9835a808b010c73a8001008a02f407ece49007e0d6a05ec0bd008a010c73a92f1106a0aac5a687c5081e161c2ed916f1e8e057205ec0450086000487380fd005202f412a8b2906a60d5c33182ab1e8e00ec7529394817b39d462e87bf223e2d3c94188350df200fc68d4045817a011407ec4ff09e21f02022c043017a439c73a92f1008a3a84941866306a6174c5a68d6f0b1902f60218e7525e200042c5858f0bae14d48184045808639d49788001008a509c9218d6f0b1e16342e98662808b010c0148e7525e220d43768e01008a02c614a86628087170c02140458f2e163c2eb9030808715ec0008043069a02c42b286d51c924ecc56592f118ca039c022803f06860e8c7508d8b078650f491880fd149e02f455d40fd8b8236541cd839d122a198a05ec29b0a9620ac49f81bc81630004021834d1c920d3c7a486fb0aae12e4012848301623a846c580bd10120604a8b40bd80023d2405883c30aae3a845808aff008612e41a68d8b021a07c437d8e49069e2e840f0851307324d52058c043069e00047a48557069a392437d84b9004a120c09980b7179e07849be85c30305010e1d180010162010c07e8f490df608b474a8555026e02f43569123062a4e6c69884ed1e4a00d4096839904d502f605880fd1d2a04dc11686fb16a22bfc05e83c306f64a0c1f38b01169213e479286cf26a902f607e8e9516a208b437d8009008602c4a5380bd27fa2e2440681e10307545c0c087570ff502f607e8e9516a2010ca53811503e2199c0588137045a1bec004803b0ba64df42c884d5179e077c05b83990306545c29d848f129a02f209bc22d0f4e1cca07ec04300024bc407e81371c921be41a582330b820f4405b87c5081e105471c858d0b6e09cc057903a8467000402180b1074608cc0a0826a846703f42bd413781fa4bc402180b100022d34a1381370f760d642e18aff0752199c26a851d0c5d04de09b85c3007603f49df4137846600049789427169a03f49be83a9297636a41d58035026e508480f8b292aae0d043e043ab84ee54f45a887c0875303f414a93fc8467000497894270de603f405b83cb030503f6978804301620e8c0008ea107862bfc58092310752509c11986d507c603f442c8c170ba6229c22f43a987862c047508aff1b16000472486f9099e0d2c3e28f250a32229c56b85d31a5108ce1e180b11d422bfc1e08d8b25e2010c0008b4d284e0d6436a82250f621eec1199409049a027c395936487434bc41ce809f0bb6234c1c7439d8b82455a119d23115960e8c000901f289e019401482330a2e14841ce92390b021374352439d800214042c184dd273a1a92119cc39149e28541198aba808700041558e49073a0ddca1e8e9500861f721cec2450af50e662e986ca816f2cf484c40b18002012c2ab80c51e9202dc1ea80b104ee355c88f84cb246902de2ab8d8b2b22134432292710c3a4a0c1128f2506b220d4ad640b18002155c7a485c315fe012c9be83991966186c2699427071e1bcc11e8001018a02c428a85c1016d0e6602585c30e0d02de05b832d0b290e4e08c83a08103529c040438fa5e2176c26b40cd8df60332177c2ef03f10e2e7038f6a871327e44bc828687031be43d880e706b10dce57f8371801e2aa2108c21106a50cc6000833086d7161c3da858e867f495413543318dfa159218fcda905650c3618690548057163c01584470e36543218ac6fb22f90c3e41981ad088e143a185c6810b350bee4eb8b2d13b20a6caa6895300fe318a172d0fb10824d04a4a42df86fa0f0c172902d113a2dac930413f86fa3a841e191b1110236a432c865b049204fa0d8c37705560b6c16b831903610b7609483fc85b337444588135021600120e0d0db1f1e07041c1860c85ab2394859848885674bc417d82b2818f1e0406342c1908243ec8338c770a190596420816521f6419c63b42b19f262efc62a8253194d0abe038833d106e4b4c1c4831e84134bc4610826483db1e04376881e83d716f434795e7180d))) (q (q (ReplayFast.packedGroup 6 0x240449f8457169a0bac08f917524c2100c0b8811d0396245c48c88bd1296014c69b83bc808b00040a093fe808719a43e74039959600943448ad5148e2b445598a0d05361b64044845f037a0e8c3348b411d0100c6554800f15fe000c01c8e79006203d4441835d001e2bfc12280030086293a018c0391552003c57f85b9000639e42d98025048a130c01885a1070e00340b08001065a397403e885710b21ddc4ee40399552003c57f82450006130c0128001008a01bc6af837d1b1616843758771008e0db41458acf007101be554800f00064ffa022caa9001e000c60e93fe806310941968092804b00c4001800f004a2aa2018c02506e600c46f5804527fe09f4838816f168101160128031048a293c440835d00871abc00694c28063010c1228025098600045a88b2900de1aec018883907162804149403196521aec08687d916a220dc04087af06ae09fc838809500f200c42928523008901e63d787ad169a0094261881d094201e204ac0250986020459486bb021a2d443d78357074602a2040cb290d76043401280f500862d44037808127fe2da45cc834b0a622e22040cb4d10fa0d2c6c584cf0f8901e641b84771a86453c24b406f906a0e02022c0010b621ce42e78cb08087010c5a88b291d2a043435d4043804a130c116873310fd00962e1806f00860094978855705b22bfc03c80452bc64d9203cc06f004a155c02192f105b208b40008701113e4ff2037c043004a4bc445885571ba2042c0028129026e0b645824045916237440858080804b011402180011e9200940378b4d284e039c9d980ed0f6e2cf41a98079012a050491c83790529025604a865926cd02565a7866280f300047a4806f004a00fca138797008a03b459e85c320e901be01280430002392437c8351012a1f0c207806f21ce3d12037c025000239241a886f9012a1f0c20784c91e9201e4155806f06d6170c331406f804a000472483510df202543e1840f0556174c2c6806f22dd025601280011c920d1c1a88043012a439c27f8b2900522bfc127809f0af602b4331804b26c902b678e82dd000d027e0218025000239241a8809521ce0aac594916f049a15ea04ac0011c920aac01280950b1e161c08487b4812b0004724843b087e02545948029049e027c2c580011c920aac8b78ea50af5027e0008e49004a0d1c02185d30bb637041fe857a812b01143d6802506a20aac04a804300463fec04f80e30ba62cf43f88ea1067d00960008045008603f472482ab004a1ebc1ab82550f4e2d44056843b087e1fc2056c58f0b0e04543da40258002010c02280fd1c923d2401280ad016216342c785c30ba602ba058c43b016200a2057c5d7000201e457f80951c9201142bf866309921c342918481100e4d92056c0010086011407e80251c920aac006916e80f3031459c406f80023a94024c23d000500960008043008a03f472486f91e9202540128079022a045c037810f06ae090c442804904561ee40578437087e160c05692eb0a4a146436540af8002010c02280fd1c9202543868e390a46174c2eb8481006a201c09940798002010c02280fd00f2103c3dc90e70b1d01e60008043008a03f472486f9012a1f0c1a280790ba6175c05785c308662cf44068481092e15fc08d814b277d02be00080950086011407e86f900f2176c02485d31e921f0c0628e49068a51fc35280af110a41d2057c57f02261c3409e8ba280f30004021804501fa008c7248e390b1601e421b8da9247202b657f9365000210cc81d88550f120c9c9df4095808a010c00085551e9202b4057809501ce03f204ac5550b8238e4011802500021be421b843f081e10340bf947f0b6e16c4142806f25a60ba404a85250d5502be05680010aaa3d240228043015e00a41ce80b9017a03f65a68d2b284d02f60008555015a02bc014839d008a392437c843b09920aac886847328fe45bc91c8035012a30e40b78234817300fc72486f9099251c2057c0ad000215547a485c10086089405785871b2a03f4058c835169a103ca1540af8002010c2aa85c1015a02bc1c28225004e02c47f58835169a50ac59c8fd1082a198c2db846d01722162058c001008615542e080ad015e0de41c28225004e3d241a380bd016102be112835306ae20d45a6942b1672105409840ad800215547a485c1008a010c3d5815d0f5e1eb47ff8565298e509c1ab809f00522ca480b80af025a1c342c6846908ee3d1c0fc80ad046904b62e08555000210dc20681f90b62181430840af8b82155400085871b2a10347a385b7015e216204fc02321ce442a022c043000239d49788045044a08ac04f8835169a04b42e0813902ba00a471c8437087e10342d882e902fe218411a415d89fe486209cc7bd162e132471c802882671a9409e412d8b8615ec022809f06a22d3415588350002010c73a80c5045608949788ea122f204b435281330bb6012409c858322de0094087813d006a133c3de870d08ea06044f641398002027c41a80431cea4bc40228225018a2d3409681330bb601248bc86a506a208ac09c858f02ba1ef426484cf0052538401a415d808639d497881390b1e000404f8835008a08940628b4d025a04cc2ed804922f21a94750835104561ecc27f870d0052044c09e803508ea060410f4139813e2d347508d6e82673a846b785871c76) (ReplayFast.packedGroup 6 0x13e0278aa90056013c0528acb0a8a0314054804700ee00945348871000237945768a7f004a02f453440df941e20ec4fe40c5815200340008de5083502a60128a69054600ac02780a5159621c4006809f009202a4310854501ce037c07182ff0189039e006801b009e00ac02396050f150316015804f014a2b2c0548545013e18840128a69054621c406280e394f629bc2c48a78818b0124015800d009e02940128a69159621c415180df018a02a206fcacb01ee2842062c02514d2151404f88710092050c57680bd898223d451940a9809e2aa203bc0250efa121a027c7190af500ae054857b0002013c0f487710dd601dc782802b171e39fa05cc3230c4617ea027c0a90af6003402785550b823c14000828100862c7423b800a809f0004607857b15c602a47828a95155210bc0db809f009200945348c911466013c56586210a8a3af44bd897927fe258c6778ee90b42521c57a86b306ba0a8c65d404f87d6013a054cabb0b2602a402480b11b722b2c0128a6907fe29fa058c04b00924ffa054c049036602a4057c413100102a60548acb0a96164c024802514d202241ff8a02805700043b886eb0c7606b441c802b258e0b3421f8c9a815300046078acb013e42c44c5893f004a29a420d8ced14fd027e0248ad681331b5c31f405f804a29a41af829d10e20402020c0df036d00b60168abb0b8200e490e8327146500e62bd8bdb146500c60128001036900b60ee802d1576009400085550b8200c437681810132469c71c858d0e4605ec3c290c1008100c62e08038805b00b457f8abb03ba57dc05081c3004a29a45ef878902be096caeb402d8c12070c55d81b701460c0c45a802d0ece00c201cc001139100b62e081c3004a29a40518303116a00b453e95af149a00f40098c2f126e088a018c5c1004a29a41518a6f2b5e00f451f8c2f00263382016c0a10b82070c0128a6905464e3c4db893f05da01fc617803d2b5e29fa012c031004a2bfc05780a926c90096057802d0062027c01c8025009e09c443e402d805a29fc018805f01ea2aa48d880fe80bf00c4016805f14fe02a49b3405f80be176c018802d14fe0c9c8d881931bd5017e0168a7f00a700048fd40318002000c11e800f00622aa41938f9c806302c404f82b7004a01f42e9803108ce3e8a018c03115da2b2c01c88530002000c04f807d138a1d6c15b8039004a1a2402f8e5300a5017e56580010062027c03e89c50eb602c401d8b0105360adc01c80250d1248ec0508a3300be232433c86df157102c6001800f047a00047528aa8813f027c0578a4f0006003c00085fc815f00b453f40ad82f24622054c03900620094054409f807200c4012809f05c64d9c054c3c30cc100b61ec802d013f0b8c2bd402d87b200b49ff804b007200c401282710cc102062eb877d083101e6149926a807301e404080390af6305c12283608073020403c8039006200040068aa9001e2bfc122832d047d020601c80810b82171c1b984c3004a0df42d0408180f200e40188025010221cc027824518da0df48d8887d1bd6000c2d08da907a236cc2aa85a30492027c38782110661020657f800f155200e401280a100f200c40008555010227142ce8a4f0eb62bb4519852b15c502060409366813f1554018800105562d3465885b708d2103401e40818aaa00e40188001205a46142d186a301022d3465881d70b6d02068bc8001205a39ec13c918507860f3c2aa835b06a63d1c1ce928280f300e403c85c117b6020404f8327243a4d9a04fc079012b2f6c2bd408197b62bfc0fc8fef047901e6554803115da003c57f800301ea09142618031004a00e46c686890e82411c441835d149e2b2c2a2829b116e03da01cc03900f22aa40f480fe80fb0dc400140799df600e42618acb0062009434480a12bee0dcc1228a4f15da0a6c5548af514661514830405b83d2011e57f8045801e016ca374039801a170401c8555087e163471c86ef0002531c8b740398aaa00048d485550072513c2e0858d169a00047f68bde807317042aa8031000230e42db8521247611f2018c039008a011c3e380790dd600c43b880010176101421f807d169a469203ec6eb08b60b0c2b181d480f301e402387c7004a394c4408afe80f3011c3e38031004a01e47298aff18362d3a03cc0470f8e011401c803100021bac05d8771080a1c7c223843f0d4209440d79283169e116c1c98d94808f011c3b8803101761bac022803900021ff42aa841708123b4a037c361182d011e023803900620094000916b04d201bc2aa85c11cf208d49ff936710fa2c7423c8d8a80df00e4018916b19220094022868900a701a45654047808a00e401880250d12011c565806f0dd6014c78281f880df00c42e98045007201bc05d80d906c2461a037c04715960094018804500721a24177805380a61d6c034cabb14662bd4527869715c5014e01880011389011e0188001028200ec01285570c7a33ac0348d0527c60f4c3f386870dea10340f78b3e808b09140188045000216742bd4045848a078c57f403980021de46068c1d0071010e2e08555073a1634225840d02fd00e62bd8025009e00c45ed80010282104c53b856122d600e402180450b722aec5278031053622245ed8779095200940278acb000205040ee87270d120ccc0db80891a9206f44c586d5164e)) (q (ReplayFast.packedGroup 6 0x174c4e84039800600c40528015090a00043c98503138900c6001804b005600b60359366800700c455480030d6200ac000802d007a2c0401c8ea100f100e6016803915fd00f60128a69076600b400186b104d500e60018acb15da00540128a69157642fc01c8a4e805b000c358802d046a000c0168b01159619bc2e08015090a00f4617807f0092009453483b3005601140008ea110b202841798d01112500b62c98015090a00b457640038062005424280410b26000c5508ad3008600b4580404380f6009453483b30b8254245238015090a00ac0008a0d007a145417c8c2f0b0a01fc02182eb03ca24dc49d801313662bfc7508c308007000c0188aa88007000c01d8b010b8e00ac00a8485004a29a40008c171d4a0bcc01e91dd185e0ecc03f82eb126e004c527404180622b2c00a800100822b5c01d8b01009e290c5208a4b149a0c2433c89c50dbe1d6c2ad40418082293c027c03b1602000c0188acb002a1214015802514d200040098983009e152c33c8053154a3a941144053959600ec5808031009e009453480030026260c8b08014809f00945348003002624dc01d8b010056000454e8ea50ba6282442c83b305f20c9c7bf404180622b2c00a802b004a29a45508a4715a62acc750854b15fe1e940098983198900c6565802b001e2bfc2b4800100622b8c5fc878b001e000c2b48acb0a8a00945348aed050e293c57a95b312e900c600a8545008a00945348aed036e293c02e86e0802b2a54018802b00a600ec020800100be1e0c3bb806f002a49949578aff001e1e9402a40158082014c444806f1c1e00c402f87770f0600ac01d8045004a29a4000807706e6063400a8081009e290c4ff95c5275d013e01d88891c1e020402a804b159602145068a090c42013a042cc35156a19cc0b94015808200945348a2b144e1f844fe8a1d002a289203bc2270002178c63c406f805600040c6804100a600c402f802b139602843bb8d8d0002172c62087830eb6009453482a30076012c565804515da0dcc2d0835d1552151452788b701bd017e000806f1822020402f406f9df200aa02fc06f1112383c01582130076012c02f8aff00ee16841ae94c280ef00ac000803b1112383c109805f15fe215c193806f09323a5c02a861f2046013c55a8a0902e6289a027c045186a05340278a0e80df2224707802b042600ec022802514d2290c19b885b13fe4ebc36a8f27030e5712018c02b00a600ec0258acb11120104022802514d2000437f92270efa3bec1098e0f00be2bfc1c880770c3e2aa4040806f148627fc5268cd721421b9c372898317d2254498c856f019200c2040c03b0d5d01be0158df505e6009410991dd00762aa44448e0f00be2bfc1c8861f0d6a012c565804514d218040378a09144e2ae402e8ffd17e23f544ba818b03220d944a385f719723ef2037c03b0056084c4448e0f00be2bfc5548c35036d017e0128a69001e1e9454e8a07148200e468340538082014c2af81850055016e01291dc80a70104029805b06e62c04020802b004a29a4000806b2192063460e85aa80b7014c015800106e6063441e84c1014a36e40128a6905460114ae34055814a36e4022802514d22a745038263275d014e0158f05014a2b2c2e5800100a631045548545008a0834527404180822a5402d8abb000200ac02a85d7188101560158f051602175c02f8aff03fa229c02a405f80563c14580802514d221cc0358bdb0656000c2748acb00aa19bc576937b0a5a28ca02dcabb0bae000401588550eb645ac91d8ed12b5e15544e580a115da28cc571852b149d0106015802514d20004020805b151a00ec0018ea50b3a174c5808859140a477451f83b305e6004c899405ba2d6175c015859310320c9c19480190102182402ac02b0bae2064012831d064e29a45808ad70006293c5768a3306ce0bdc57140418056000475286b10b2600ac0128a6900022a542eb805500d63a84620916b00b60e8c1d9804080b71ac42c9826a80ab175c015802514d21ac42c98aff09e6012c56595af0331013e36b8a108093229c57f40479d42051a020d26b160100e60098982802b022467e902500ba18cc1b18365002a3c62015c02b007200945348049008e01045804047a7de027a022c02514d221c443587d28083012c04240398082015401c805a8083015401c80470e4e0294027802b004a027c0248a692bee011457f82b5014229fc5548a330082095ca4381c512e9015601c80470e4e0294565802b14fe293c260805e808f2bb400680470072013c015802523ba01241968aa901263cb2023c04927fe00e43188047009600e40158049004a07a454f4039807200ac0ee806e809f1d042e5802b00020d8442c403180aa255a015c00d016200ac04a8a7f016202a4018804f094a027c5658049004a29a45548143036d00c605883210152006c3bf8977040d00ae027802b009200c49ff40b18152013c01595f708362bb453f802514d20a8c05083a51466070c5c18af4815302a40008de481530064054804f005615ec0d482d11df600c2054c02b15da00046f280b1159602a42a2804f0d1200ac6c6802514d20a8c19740a98bde013c344802b0092009400080a90642315c6908a071b723a1c98940a99466009453494870836009453482a3009e00ac5b8893b1366363405084e91a39) (ReplayFast.packedGroup 6 0x174479c86df244212d47b2861f247220d437783490d3a0144063803f149e1f1c124825506b229a48ee80a500b62afc50c8d890c7e152c1d1902919ad02961b3887b13de24b447882bd0a960292058c781057e17d405880ed0dde513c03e8c07001d05060988184827b04f40a04173800e00fa0b6c6e502e502762a088250a92151c04e84b30f52085c0b6883e82e71b9c3fc4095a4ba27c4128802702e61bac420817f012a061c224418b8dbe117486b4187882236420c2c12b0139060e0e195e083031bc46ce417f8dd61dd4af6417d9aae54f4056413b910221fc09d8bf6826b1b6410a818f038e238a07cc13501f1050e04e943b0285019637b86f500c905ee519876f152905e642081cd113d05ce3b986eb0bd500b64038841213e00b4861417184ea07543df87c500121f7c28e8146818b1bac07b89ab018905be14c91dd06fa138a03bc30105fa01da041c29b0105047e08f90da81df209c07741638ca2064a07ec02301f9032643680c881ef204407b40e78d1a039a0b0c5ef0cc905762f7865e800b17bc00240078bde001a0a6c5ef0acd052e2f784d8828f17bc26a41458bde136a07cc5ef01f1050e30d8aca8283185c565413da7662b2a075c0eb159503c60788aca8277192c56541398d162b2a09bc687159504ce3428aca82631904565412f89a62b2a096c4cb159504ae5ab8aca824b155c565408385ea020a008c4e7002100ae3af802a824721bc2d6411f825e3e3a08dc3050249043e207874a821751dc00a410990de13aa080c5a70a7d03fe32a8b6681fb09540be40fb998e0052064c545019103de019880280c707fc03140b3827602ca07ac78107d903b62aa85ae81cf155421340e3871a03ea06fc7a71be1036643684ee81af1e04a7140c58ee60b2205ec4a300f902c62aa85be815f25cc00a40a98dd61a7a052d21100a502867428076813f488c1ef409d8c2a2b2a04dc619159500060008a50812f00047bd409580021242049c0012799023e0008f4a810b00048ad408180024f6a03ec001275101ee00093b880f300041ed4077800228d2037c001150101ae00085e880bf000457b405b80022c0a02ac001152d014e0008abc809f00042f6404b8002285a024c001108d011e000878c808b0004577404380022b9201dc0010f1d00e6000878680630004584402d80961bcc6b6813b21ea252413b90d116aa10545e7402b8dae152c45d845d12a61e82012c00125561074540401580022bf2007c0012685003600088212685000e151900519d900060158015090a000c006800f004a000458095e3183a15dc0474001805600340128ea1000600042ce9372804b00ec012803100722b2c0168a69036e2aec57a90cb15c500ee001800f00560c740494039805601ac0008003001a167406b400f801e2bb2018c00f15da00ac001800d0b820c740008c190aaa02bc7af809b041e2012016c00d0056000c18e8025000219a401c802d0b82155460c92ad2b5e2c043378acb041e025a016c669001e00040158003001a16743f682e5000200ac001800d0b3a1e940188e80801f00ec00a800f036e00b42498acb0a9604aa016c0010056000c006859d002a121400781dd0e4e00b43c49373001a000c015838d007b06b44414039800200ac001800d0b3a2b5a016c00100562f34001400f801e00ec001802b001a00e4000859d0a9600b456540398056000c006831d00962b2c2a58038801f00ac001831d001a003c01c403b8056000c006831d0073305c55d400f804a29a401c8b010766003a01cc001000600e436b896715c500e600a845d000200ac001800d0b3a164c393803915fe1e940228025293229a201cc0030056084c023800c801f00040158003001a16740078ad6806301ac57f400f911200040158003001a167400a8045024633144c2936726f627e49e9400d801a00ac001831d00022aa40078aff179a0e340188185028a1c5c5df403195c6000c000802b1552003c57f8bcd00d62b2c2a280150eb60e3418e8045091a1b5c36c802b00d601f40018aed15ea30743ca4003806201f401d802b00d62b2c01c8b011d9a000c00a8485006200e4580802b00763074035803d18da016c5548f2d004a29a41d9879f014201141c48892807b00ac01d806b00722c04012804314d100ee01883728073000c0158c1d006200542428041037e00e41948532807300ac001804100620054242809d243900c6015803900d62bfc02580011d4a00c400a848526ca27142e991d319d500e6001802b183a00f40128a69007200ec3218b0080870ecc135403980562b2c01c8ea1000630740214039800200ac752803d004a00e4534404387ee1f1c0188015090a324401e804500d100f601585c1007a2bfc00180411602009453483b3002a1214018800110b20bcc8ee8bdb19223a84050806b159607e42aa804514662b5c9bd866f11262b8c4fb86d91dbe293a020c20b05c900f60188015090a00ac00185c1004a29a401e89cb183a487464882f314662b8c527876115e900f60188015090a07e49b24031802a1214001802b01b200043b883bb17be00940188acb14d2057c01cc19915fd00c6000802b00061dc45fc8015090a2f7c37582c30372024c17980d9004a29a4025806b16022bfc8d6893700264e02001c0390062000c0528015090a00ac00087931d4a)))) (q (q (ReplayFast.packedGroup 6 0x2764425875b010e1b34367892b092a126c060875502ee1c82059cc3f1286254c15d82bd06720cec0b5823901b6015c4a8894315ea2aec76e816d024619dc064406f810200540378003012600041788009016600c442589d913be26cc1d391dd014e03ec4218c33043602dc3f984c112a615042a2839f15461a6c55240fb8062212c4ec89d718e22cb407f40dd84c643a452d40b380de024c05988431866086c06e92332375037604980b318660e8c10d868f108601bc6c68003149e00041788009171200c4291884b13b203742a2829b1ff2254a06ecaa710da0bea059c06f0006024c52782f1111200247078d8d000200c442589d705363fe4476406f812600b408c860d14d2000c8ee81792b2e293c00082f100a61514037868f04361cc40a483cd22920214059884b0b92276461f89531c2a0d7c3058a1480df024c029802d023229a400181790746002453f800115c6293c178854500de183407880dd13b224a4425870319a101be8ee835f0a8a183457a81af01ba2aec36c8121134225d4494851b0e0a34ec47580fb146601bc4148cd1061a059c3fc85df0ef6005c4c78cb70806102c229915081df3a240774119824e05e208ac66d02c1000e001801481372b545698a6105460972001c003176a0202013c6df0135000e0408ae301260bc4004884d1552151474480ef14d218344598a7f15ea02bca5080f10db2042469d893713b2000c51981b9109601fc3ad8031010a05e401387eb049e094c03a818f0d1e4522013c02709f213f48538e19229a063a078caf50db255ea077c8b305e20e0c15588831b4e09247288dcd1aae0f2c075c00502e5034e2888714806f15145f48036813727644a989df1366275c07782a7054a1e7201bc9510ade00dc7de407799b601da04cc7d910fe2f5408c86ed0f7e1ef41238dac811f065443685450db2212c09089d9053e0a844d18be9102a1c2c037902680ef205446d406f8a8a18b4a5f40638f86051c1288fd280ab1b64a80405380122aa2025c3830556369c0988e5100c6064c0ed8042808b268c5f4895305722eca012c6f3026200940258139026e45ec0228035070e03ac115953d0f8a04bc5a6404b9016202402581390069009609886f3009645ec012404b9016202401a80f1013604b43d6927e808b2ca4069402582620114096812f169e00a401280eb1d2901165d08140808754ac56e8fe8804b04ac09e4009804a01542e183e51b4a024c17880810ca247141cb81150222010c2e886cd063e1e5c349869500124a4c0a38b3d0f89010e02a83e50b8600940498081238a0e5c08a91dd018e00b402f82f11956023c03b806f008629a4029804b008a0e94438809880ef0214063818080ab020402a8093004a19442e8805f023e16442228cdf04dd015604080770ac2009404986511f1e471402f8da5072e044420385d502a2031c02a902f0303066442541518ca2017c25d887f1f1e05e442085f30dd6210429d86cf0d2a43d404389490e2e0dfc35c4077802a02040a880931f1e0d7402f8651004a293c00080310d8e01dc66f884b13b2275c61f8c7105360af4028858f0a8241a20a8c0930ca200940bc86c7024f21045c48811043903fe5348abb15da52844388bc71cbe354a06eca6920fa2bd201dd0d1100e073c01d874e807b00f4594811507c9023e328887f0baa06143a1405f8aaa210c0f5405580de3e3c1ae865110fe009402a85d500ee307c3f18111080d0156178805f10da014c2a58a4f053601540258089011e49f45348ce3074a52ac0938937127a19dc4a1890f06760ce47e780dd042a048a047c08905e2017c436854b149e0a6c047818b226a01141d18178814f21c453440778e864bc441b85d50ca221fc8e282f1004a1fac3638db309f203fc36481510d2643d40028b89172900f66d980a6804b009404086511f1e546403b81ac804b00f404086510e32009404982f10e8e064445981c12a323a2453484f91fc616f4151818d00be023c0c0418d854602140c68a7914e6074c53e418d874a06ba01ec0810ca2063401e4191832222ca0dacce7160106ce22c86771bf106be3068ae314d22bd450a8abb05461b6431f41ada01619641ca85d1235506a6229828880c7088464180630009067e5478ab5217e2b7a0ccc9d7165a063a0c9c0091fd2001c0178dff00c5064603885d5252a06160c28590831f300c534407780e201da0c6d00b070618ec3f18447061e0b4c2c74187841200a20c2c41121c9060603783a510da012c7f185bd0c7e014a0bfd5e71a7d01de22083e8804b009403b83c9252a020203bc0771bae01ba0b0c6711635055603980a90eea2fb4223843f0052002c0e7820081f3211489085b081eb4b1c94c800a81db20d437d86f907ad035e41b929925e102fe0d582c703cd0296178801702b6177c70b80bf014a44bc08b81610d2a14dc90040bf8bbe056c70b80bf034500fe0f6803e817f045c2e68017239a02fa066c19f039e0332069c7bd025a00a2063d4ad002902fe2e68d4c816b0a3c12a951e8163173470b40a581a60dbc36640a182aa0bc400b80d70f020e4407a8c1f005208140c084f7096212ac6f5882d106620d437780bf016a32a407c940880b70adc18880a0807f00fc716917f010200fc3138390807f02ec1ef80b10f020afc716844500fa003c5768af505e2) (q (ReplayFast.packedGroup 6 0x293c178804b15ea2bb4554829b10da1b7c2a28907046e254c4678a1513b215bc192884b00a207ec05080b08013004400b803b00020b94334815f111201047078c970dd6210487d83910c3e293c17880c700a6015c08e83c702de28cc57a8abb155200244c189d90b2e212c229875b20b21d540a6918e801321b45f48c3f12a20a9476e8cfb01921fe4770800880af2104178803524c21fbc290814d2319014e000801105ca19a400b815f00821bac42083910c3e293c3ba80871e02037c1928abb142a4094554403b900e026200bc011149e005c02d809700020bc401d82c100a62b8c5198af515da0a6c0e1886d00aa018c55d40559866086c1d187f3170500ee0088a4f002e016c04b800105e2015401d8ae314662bd4436808f15520fdc02b87c7108601a202bc29b15da000417883f7027e1f1c534898d126a31d41b2836307460ebc1d883351342227446e89b90fe61e8a01dc0550022293c00b805b012e000402582df23ba2b8c9ef803a80ab0044527801700b6025c00082f10082011402a87c707ee2aa45718a33011e2bd202ac09715ea21b403440459082000417290fb05e2201c379933302e24a1401a40178022293c17880c715c60a6c00b803115da1b5c01d8af510da015c02a801105e2031c527829b002e00c45718aed0dae00ec57a886d00020fdc7c7865110960d745fb89d909fa011202ac01105e2031c527829b002e00c45718aed0dae00ec57a886d00aa015e8818aa880ab2b5c0638011149e0a6c00b803115c62bb436b803b15ea000417883f7027e1f1c534884b10da1b5c14d89d913be278c4d18c3f128625444dd89531dba26cc09a824101b2154c0e488bd1d924c9c08a80b906760d9465b403b8022000417888891d42012c0298e0f05be212c53490e913b1005e0088a4f05362b8c063800105e20b0402082e500762b5c2a88abb15ea152c43686d912a6361c0de89d908a602244258a150eb6021400b806123dd012e42191c121be39eca4a403b90820004172804121f60b0440381bb0de60b7c999877b006a148401d8e64808b30fc4a982bd0a823dca008c01100f500f6000831b059500de18d815b0595009e5548af515da29a45278a330a8a0a7402d83e08023000464b80108043293c576829b1d1500460298b01007a51046c68031002200dc0008aa915c62bb457a8867004e031c52793cf053627644ef856b0042268c61f89bb054e180c4d981970a8a151c66d88b9036a1fe446d8131026602741b2810a804f2bd401b8aa900020e3402b80270a8a29a4078810913b228cc9e78319060e123450a80e5152900f6008803700022aa45718af510ce00f40638a4f053600842a085450a8e04cc5918085152a212c21789d913462fa461f860319b6205459785730ff201dc082810a80432b8c36c88670042011201ec0371552000402b8545004e29a4084806d1465009e000804b236100460298b01002200c401b8027018e0152013c011006200dc0008057004e00f418380e51429009e01880271095015e000813118a9009e4eb8c7113be26cca208aa9271a2aec576944315ea03944338a1522aa009a022c085152a212c217804513b1014e7c98000804b151470140118022014c063803700022c045548ae3271a293c14d80211f262bd2010c86702421b64519870500a2017450a815b0c250046580806500a600dc06380851096275c6388b2d13e6277c4b189d9187e2fa44d18aa915c64e3455d8a4f152a0a6c217909519fe15c4614810300ae004401088690cf202343b48f1f16360ee46fd889280431ac44398025004229a40cb83630575019601b8053018e021402ac84b13b2293c5808ae315ea4e34433805480a701bc0008f93006e039403281310096014a037c0011f260e3401b80650262012c306808515522b8c57a938d00a62a5436c831b0919012e32b80011f26012c600406580023e4c01b91b1173607445718af514d24e340848a32807b2c0457a8abb152a1b0c57640378002325c01b806f000219448d891dd018e15542de858708423e640288ae3007a00c4576884b13b2268c61f927302161f1c763403d8ca215542de85871f320004422803d02b60194369931f0202123c24e80f8807b293c00086512362477406385550b7a161c7cc805100ea1a4411d8bd9010a00f4425888713b20d745b14075908a039c2de85551a8a131a01bc08100ea00dc0008ea10ca246c430680311b1a01bc06391dd10962764429895280a7552c029407580ea020664b800080eb00dc000865123623a8403791dd018e18345808ae315ea29a455d8a4f0db20ecc33c854b228a54ec69d91eb08a6275c0dc87f32332212a037c0010ca23152031c54b0241014e5808a69076606ba01bc0010ca246c475081250276325c7c782551b362fdc0a18e368003000400a400997d200dc7988174800708bc576400180021ac4040400194fe2b5c00480030126293c000806f05e2490492e91dd014e0d746d2805314d2528403a8af50fb21bb404c887f13e22034123806280eb2bb42a286df07c20974a9d935d105622dc51989d9125206e450a884b05761d6c817818900ea177c00b828301050026040809302f20e8c0379241000649746d2835d108248cc17880a7005a29a48ee86eb149e00044448009012a1f9460f87a702220a5c7078aa90166) (ReplayFast.packedGroup 6 0x2bb471a8a690072016c444803f00de174403a8a33142a2bd436f80710386008449d8abb1366210c34781a91ab90076000801d05e229a403882a300aa06ac18c8003059e152c0398abb10861a3c2de8d4f04bd01d6000844524de26c441792391e7101c65768a69142a28cc15181c3030646bc94e8aba80bf016c01c803100be01d4425401d80021754038831b02b6033c06a833d0039017e1788ae315da29a454a82a30056017c55d4075800200e42e880e50062277c4d9805b11122b8c5768a69142a1b5c0108abb10861a3c46f8d5d23fa114c39d88a080df000422280710bb23d942c892f107f21e9c156406d81ca0002009c9eb17d218ac2a2806f123e1f4400940478546011c67c405b914a008a02ac001063206ac1678073202e02fa010c2a30112212c4ec89df13ae011c4d98b2d18e2153c2a68b75235e099c1d881c716fe40343978e710fee034a009c3690041003e00081a7033a48e40c3400180ae005401380390582008c01c8027149e2bb40008a15001e28cc3b2805513b2275c0098b2d14d201dc03a4055942a0c4c425400f949e2854189800f004e0bc402a8a6900ee2aec14d80890a9628ec54a803f155218ac0d28ccb1986166c4ba87290095015618980131e8627645549323007e2a52000c02705e22bb4527803900aa2aec2a5800100b628cc14d806d0026000c534926f078601f4040c7f3023501f601387e9001901b63b28cf88003009c17880551576152c01c8aed149e031c007829b000240bc54a884b13b2277c4eb8013136631c45348bc7198a0f0c03686692af20b9a000c325007e000202acaed004e00e40798077018e477457a807d14661d940e1805480fb293c01c802700ee29a400989d9018e003c0d1868f0b92480427b8843064a01f4000902f109501f601f810080ef0f0c619407580ea2aea01fc5d1007d01d614d818280230044784400180020292015c01100550036000800c80df0044152406d80221e62035c00103e901a6008858880cb00046ef406380022f42030c0012641017600080bc80af000413d405380024d5a027c0111f35012e00888ec808f00444a9404580022ab2020c00115e100f60008a98806f000455f403580022b9a010c01110f5005e0008a6a801f2b8c000800f000209ec01b803d004e293c576875d002e0084421868f0aaa16f46038d61205a01fc2298035126e26bc62687f311420e8caa64021807a2bb41f78027007a0bc442980110041005e0138037007a293c576805f00021b5c1788abf0a96005c9e7403d8002003c01180270582080a01dc84101d20f2c86140178022005a004c159001100de01b80148073000400740378002003c554803706ea008a01bcae3018e004401b802705e21514576802107dd00de1608026806b004c5344027800201f2011c00115fd005ea8089d880130dec004401180020f7a004cd8b07f9000600a800100222224178800918aa009c00b82c1192e21340778651014e363453480231c1e00dc737864f2af62762011c001002e00241c68011177e31546d3824f003e325c1588657109a0b0461988430d1e086c65491bb0a3250d478d874d0b75005e013800100220024071838d18aa0bc4444801702ba008c08991f905e600d47078039007600f45198aed07c22bd201ec03b0002004400b8009007207640138c5501c60bc40ae8113007a00d403588891c1e00641c6802323f20bcc0868c09177e0a649658f53267e1c6c819817b109627644eb809b18e219ac114403b801200440008c55177e038c178801702ba00e40ec803b022e0e341568023004e43ec172884105223bb43f740398012009c000801118aa038c178801702ba044c01e803500d622247078019071a008c8fc82f3021a30245df87c70c3e1f64022809f012e193c01c89d913ae268c63880410532209c99f8189062e40cc384819f15a101065f4806b01ba254c2b6808b084240cc114866b164100d600480270002004462a80e305e2005c0ae8113007a045c1c6802323f22efc421804b03b21b6c01d8839006a4b1c2068439009e05fc2db86a3196100ee41a8713267d00d600080110096210c02080270012038c1788839258e0b14390804708d2107c087851f0295005e0138001002200241548ea1002e0bcc01a803b027e36343068ae314662bb455d8a6913ea098201dc001177e31546d48253049e15f41c690fb05ca21041408eed0fde20d405582da806b00240008011177e31546d48253049e15f40688ea101c60e340208843006a2e1c654817f0b7656f42c08cb127c100d673d86a3078a5152013c001002200240718bbf18aa0bc418c8017004e057401480b501f9009e0008011001231545df831901be0f141e3803507860e340f986e3022e20d499295a71b66399459e889a802f00045df8c5501a2058a004c00100220bc44448a4f002e057c1c880090076016c0138e0f00ae28cc5768abb07c2046c57a87f30131009e0088a4f0076016c0048001002e0e440af82f1009628cc5768aa915ea1514013805307c100ee00480110002005c1c8861f192e057c52782f1111200ec707805715ae2bb455d8aa90d5e409450a806100ba2bd443686df1b0e359c22980c31d750176000815f1fe2026459e83b703ee0fd202bc00123ba014e1e1816e807700440008017018e00241c8861f02be))) (q (q (ReplayFast.packedGroup 5 0x1061df822b00c9003e02b80030042005c008806700b60104021806f001e009c17880550786001c032802f0159003e0018021002e0044033804300de01040078e4900920bc402a80070252017a007c003001e015c4218021234e0bc400b801100ce010402a80710dfa14a4003400f80060084049807b0022016c020800e8087013c035400f8b7a003a006c00d00ad0006021800080eb035c000407382fa0002038c0ed000101be07a800080db0554000406b83620002034c24b0001019e070800080cb1c040004063855a000202fc42d0001017636d800080b70864000405980ce000202acc090001002e005800080a711ec000405181520002027c50b0001012ea0d8000808f46040004045a23e0002020ce73000100fe6e48000807b2fb4000403791de000201ac073000100b616d800080570b5c00040218556000200bc3770001004e0d5800080230c64000400d8002000c0a780268007014400194dd0025000e009954b0046009c00b80390006059401640038002012c01382f10122005c00982f303560684010803900b2009435880a303ba2bb45348aa9152a2aec31582a308ba000c4b08983135e0234a2c81b305aa0b8412c81c90e6e2bd43f9926f001a20c4146805d1fbe4aec26284bc800700040d58003007e0042010c001035602443ad902f20ae2c3438f8639175201ac27e80f7257600a41d6828f078e133200bc0010122012c01382f1010a008400b8035008a019401e8545054600e402c8037005601040a9805300c6013a010c00101220214025802705e2011c01c815300a600845344047800202440258027008e0bc2025c0132a96012c01c4051815e004a025c2af000100fe03590168027004c011402d80020c64125402195ea2a54571893915510076013802d00f1004e1018013004e0b0403c40138046080c00e803900b60154010902f109627644eb8c7105e229a45548a15152a15148348aa905e203cc0098af48043000402d8039003a00fc02a82f111122bb45348aa9142a18ac2a282a300be2aec010875b0eca28cc0d5831902d21b54984804b00a21b72010c089109600844eb8b2d18e20c2a02fc00105e2151434785c501e6371c57a86df07c2012c519897502ae342202cc15b0d1e172402c943529fe493a02ac00100b600e4036815b063600fc00e82f115da29a45548a950a8a30f415189d913ae000c5f48c7101e649bc84d8abb10620144a2c8d0900fe032a023cae315da29a45548a950c5615141518068807f00c400e805b05e22b8c5768a6915521b5c2a28046803b080c000803900b6017c5768e35007e212c4ec89d7165a007201fc00100be) (ReplayFast.packedGroup 4 0x13f420880450002011a005c027000e021400d801d0016015a00ec0090076000a00dc0270012000c01a80568003006c03080008037000c009800900a200f427e8047004201a4003875b019a0162008c00300260024028803d09fa011c00680bb003601b2005c0110006005c0068021006e00ac56e8072801300240cd800680130024001803f00ad002601880078046015c0048005004e003c0018021000e3114006801700aa0f0c160835315ba018c025805d08a208c2004c01d000d00160028056800f008c02b8003004e0bc4007800d0042005c02a83c3007e019400c826d000a010c56e8063005a012c00580ad1b5600cc017803900ee002401283fd1142001c014884b0cd21b0435f86bd028a275c7e38ff718e225ba005c00f000600fc0208026800b003c001803f004e0f0c032826d00aa005c1788039003e0ff40838005000e4bc4005804b2472437401440438006003401f8e6e801f008c0018027001e080c01c83c302f100d600b8021002201d40299192801f003c01380350406000c0068021002e01541e18add00ca460c016403580ae003c013800305e2008400b8055078601948c1802d006a00e4136801f01d50106001820300722bb451983c3008201dc41080811575003e00780270406000c0068021002e004402a8add0055)) (q (ReplayFast.packedGroup 1 0x1c000817b000a003c006801900121d6c0018021002e009c62280550582031456e806300990006004800d00060084013800b0026014401e8011188a) (ReplayFast.packedGroup 0 0x1500ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h120 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u27 := (R (R (R Z4073 u56 56) u91 91) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z2824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z4018,Z1000,Z1000⟩,(R Z1639 u128 128),Z2303⟩,⟨⟨(R u27 Z477 27),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1158,Z4099,Z1158,Z1158⟩,(R Z1797 u67 67),Z2399⟩,⟨⟨(R u6 Z650 6),Z3439,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1382 27),(R (R Z4164 u56 56) u120 120),(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z1952,Z2551⟩,⟨⟨(R u65 Z832 65),Z3716,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2156,Z2689⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2924 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1035,Z4035,Z1035,Z1035⟩,Z1693,Z2330⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z3261 u125 125) u128 128),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u57 Z1226 57),Z4115,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1840,Z2425⟩,⟨⟨(R u7 Z697 7),Z3515,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u71 Z2002 71),(R Z2591 u122 122)⟩,⟨⟨Z876,Z3775,Z876,Z876⟩,Z1533,Z2197,Z2722⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u121 Z3036 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,Z2358⟩,⟨⟨Z567,Z3321,Z567,Z567⟩,⟨(R Z1294 u58 58),Z4131,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1879,Z2470⟩,⟨⟨Z745,Z3589,Z745,Z745⟩,Z1456,Z2064,Z2627⟩,⟨⟨Z905,Z3823,Z905,Z905⟩,Z1563,Z2252,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u57 Z3110 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1122 7),Z4082,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,Z2378⟩,⟨⟨(R Z602 u5 5),Z3378,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1330 27),Z4148,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u6 Z1912 6),(R u57 Z2502 57)⟩,⟨⟨(R Z789 u72 72),Z3653,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1485,(R u121 Z2106 121),Z2651⟩,⟨⟨Z974,Z3863,Z974,Z974⟩,Z1608,Z2268,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2844,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1004,Z4022,Z1004,Z1004⟩,(R u1 Z1653 1),Z2309⟩,⟨⟨(R u27 Z484 27),Z3211,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1190,Z4103,Z1190,Z1190⟩,(R Z1823 u44 44),Z2411⟩,⟨⟨(R u70 Z664 70),Z3469,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u7 Z1971 7),(R Z2563 u58 58)⟩,⟨⟨Z845,Z3722,Z845,Z845⟩,Z1518,Z2165,(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z2928 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1043,Z4039,Z1043,Z1043⟩,Z1701,Z2334⟩,⟨⟨(R Z552 u44 44),(R u64 Z3268 64),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),(R (R Z4119 u56 56) u120 120),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1847,Z2431⟩,⟨⟨(R u71 Z714 71),Z3563,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,Z2011,Z2597⟩,⟨⟨Z884,Z3782,Z884,Z884⟩,Z1538,Z2206,Z2726⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3052,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),Z4056,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1741 u66 66),Z2362⟩,⟨⟨Z571,Z3331,Z571,Z571⟩,⟨Z1300,Z4135,Z1300,Z1300⟩,Z1884,(R Z2482 u128 128)⟩,⟨⟨(R Z760 u8 8),Z3598,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1462,(R u57 Z2074 57),Z2637⟩,⟨⟨(R u27 Z916 27),Z3833,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1575,Z2256,Z2758⟩⟩,⟨⟨⟨Z454,(R u57 Z3117 57),Z454,Z454⟩,⟨(R u7 Z1129 7),(R (R Z4086 u56 56) u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,Z2382⟩,⟨⟨Z613,Z3385,Z613,Z613⟩,⟨(R (R u27 Z1344 27) u59 59),Z4152,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u6 Z1924 6),Z2511⟩,⟨⟨(R u1 Z798 1),Z3663,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2117,Z2661⟩,⟨⟨Z979,Z3873,Z979,Z979⟩,Z1618,Z2272,(R Z2801 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2849,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1017,Z4026,Z1017,Z1017⟩,(R u65 Z1675 65),Z2317⟩,⟨⟨Z501,Z3231,Z501,Z501⟩,⟨(R (R Z1212 u72 72) u120 120),Z4107,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1828,Z2415⟩,⟨⟨(R u70 Z673 70),Z3486,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u7 Z1978 7),Z2573⟩,⟨⟨Z856,Z3737,Z856,Z856⟩,Z1523,(R Z2169 u122 122),Z2700⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z2938 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4043,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,Z2339⟩,⟨⟨Z557,(R u64 Z3276 64),Z557,Z557⟩,⟨(R u121 Z1260 121),Z4123,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1851,Z2435⟩,⟨⟨(R u71 Z723 71),Z3569,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u91 91),Z2038,(R Z2616 u59 59)⟩,⟨⟨(R Z894 u66 66),Z3787,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u27 Z1546 27),Z2217,Z2733⟩⟩,⟨⟨⟨Z421,Z3088,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1745 u66 66),Z2367⟩,⟨⟨Z577,Z3339,Z577,Z577⟩,⟨Z1309,Z4140,Z1309,Z1309⟩,Z1892,(R Z2486 u128 128)⟩,⟨⟨Z772,Z3620,Z772,Z772⟩,Z1471,(R u57 Z2081 57),Z2642⟩,⟨⟨Z931,Z3840,Z931,Z931⟩,(R Z1583 u91 91),Z2260,Z2762⟩⟩,⟨⟨⟨Z463,(R u57 Z3124 57),Z463,Z463⟩,⟨(R u71 Z1144 71),Z4091,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,Z2386⟩,⟨⟨Z622,Z3408,Z622,Z622⟩,⟨(R (R u27 Z1348 27) u59 59),Z4156,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1940 70),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z808 1),Z3690,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1494,(R (R Z2141 u44 44) u58 58),Z2675⟩,⟨⟨Z985,Z3877,Z985,Z985⟩,Z1625,Z2280,(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z2855 u120 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),(R Z2326 u125 125)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3257,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1216,Z4111,Z1216,Z1216⟩,Z1833,Z2420⟩,⟨⟨(R u70 Z679 70),Z3501,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,(R u71 Z1994 71),Z2583⟩,⟨⟨(R Z868 u2 2),Z3760,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1529,(R (R Z2193 u44 44) u59 59),Z2707⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4047,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,Z2346⟩,⟨⟨Z563,Z3317,Z563,Z563⟩,⟨Z1277,Z4127,Z1277,Z1277⟩,Z1866,(R Z2457 u44 44)⟩,⟨⟨(R u71 Z730 71),Z3575,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1450,(R Z2059 u72 72),Z2621⟩,⟨⟨Z898,Z3801,Z898,Z898⟩,(R u27 Z1552 27),Z2221,Z2742⟩⟩,⟨⟨⟨Z433,(R (R Z3101 u122 122) u128 128),Z433,Z433⟩,⟨Z1110,Z4078,Z1110,Z1110⟩,Z1751,Z2372⟩,⟨⟨Z590,Z3353,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4144,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1902 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z781,Z3642,Z781,Z781⟩,(R Z1479 u125 125),(R u121 Z2098 121),Z2646⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3859,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1587,Z2264,Z2784⟩⟩,⟨⟨⟨(R Z471 u66 66),(R u64 Z3174 64),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1152 71),Z4095,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,Z2394⟩,⟨⟨(R Z630 u69 69),Z3432,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1378 27),Z4160,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u70 Z1947 70),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z824 65),Z3710,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,Z2147,Z2682⟩,⟨⟨Z992,Z3883,Z992,Z992⟩,(R Z1635 u128 128),Z2299,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2830 u56 56),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1001,Z4019,Z1001,Z1001⟩,Z1640,Z2304⟩,⟨⟨Z478,(R (R (R Z3207 u122 122) u125 125) u128 128),Z478,Z478⟩,⟨Z1163,Z4100,Z1163,Z1163⟩,(R Z1798 u67 67),Z2401⟩,⟨⟨(R u6 Z651 6),Z3441,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1383 27),Z4165,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z1958,Z2554⟩,⟨⟨(R u65 Z835 65),Z3718,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,Z2158,Z2693⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2925 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4036,Z1037,Z1037⟩,Z1695,Z2331⟩,⟨⟨Z527,(R Z3263 u125 125),Z527,Z527⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4116,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1841,Z2427⟩,⟨⟨(R u7 Z700 7),Z3519,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R u71 Z2003 71),(R Z2592 u122 122)⟩,⟨⟨Z878,Z3776,Z878,Z878⟩,Z1534,Z2198,Z2723⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u121 Z3037 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2359⟩,⟨⟨Z568,Z3323,Z568,Z568⟩,⟨(R Z1295 u58 58),Z4132,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2472⟩,⟨⟨Z749,Z3591,Z749,Z749⟩,Z1457,(R u57 Z2067 57),Z2628⟩,⟨⟨(R u27 Z907 27),Z3824,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1564,Z2253,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z450,(R u57 Z3111 57),Z450,Z450⟩,⟨(R u7 Z1124 7),Z4083,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,Z2379⟩,⟨⟨Z609,Z3380,Z609,Z609⟩,⟨(R u27 Z1334 27),(R (R Z4149 u56 56) u120 120),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u6 Z1918 6),(R u57 Z2503 57)⟩,⟨⟨(R Z791 u72 72),Z3656,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1486,(R u121 Z2107 121),Z2655⟩,⟨⟨Z975,Z3864,Z975,Z975⟩,Z1614,Z2269,Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2845,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1005,Z4023,Z1005,Z1005⟩,Z1661,Z2311⟩,⟨⟨(R u27 Z490 27),(R u64 Z3219 64),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1191,Z4104,Z1191,Z1191⟩,(R Z1824 u44 44),Z2412⟩,⟨⟨(R u70 Z667 70),Z3470,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u7 Z1973 7),(R Z2565 u58 58)⟩,⟨⟨Z847,Z3724,Z847,Z847⟩,Z1519,(R Z2166 u122 122),Z2697⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4040,Z1045,Z1045⟩,Z1704,Z2335⟩,⟨⟨(R Z553 u44 44),(R u64 Z3270 64),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1249 121),Z4120,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1848,Z2432⟩,⟨⟨(R u71 Z717 71),Z3564,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2016,Z2604⟩,⟨⟨Z886,Z3783,Z886,Z886⟩,(R u27 Z1540 27),Z2207,Z2727⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1742 u66 66),Z2363⟩,⟨⟨Z574,Z3333,Z574,Z574⟩,⟨Z1301,(R (R Z4136 u56 56) u120 120),Z1301,Z1301⟩,Z1886,Z2483⟩,⟨⟨Z768,Z3609,Z768,Z768⟩,Z1465,(R u57 Z2076 57),Z2639⟩,⟨⟨(R Z921 u3 3),Z3835,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1576,Z2257,Z2759⟩⟩,⟨⟨⟨Z457,(R u57 Z3118 57),Z457,Z457⟩,⟨(R u7 Z1130 7),Z4088,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,Z2383⟩,⟨⟨Z616,Z3386,Z616,Z616⟩,⟨(R (R u27 Z1345 27) u59 59),Z4153,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u6 Z1925 6),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z802 1),Z3665,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2126,Z2662⟩,⟨⟨Z980,Z3874,Z980,Z980⟩,Z1619,Z2274,(R Z2802 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2850,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1019,Z4027,Z1019,Z1019⟩,(R u65 Z1676 65),Z2320⟩,⟨⟨Z504,(R Z3237 u59 59),Z504,Z504⟩,⟨(R (R Z1213 u72 72) u120 120),Z4108,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,Z1829,Z2416⟩,⟨⟨(R u70 Z674 70),Z3488,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u71 Z1988 71),Z2574⟩,⟨⟨Z858,Z3749,Z858,Z858⟩,Z1525,Z2170,Z2701⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z2942 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),(R (R Z4044 u56 56) u120 120),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1716 u2 2),Z2340⟩,⟨⟨Z559,(R u64 Z3277 64),Z559,Z559⟩,⟨(R u121 Z1261 121),Z4124,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,(R u64 Z2443 64)⟩,⟨⟨(R u71 Z726 71),Z3570,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,Z2039,Z2617⟩,⟨⟨(R Z895 u66 66),Z3789,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u27 Z1547 27),Z2218,Z2736⟩⟩,⟨⟨⟨Z424,Z3098,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4061,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2368⟩,⟨⟨Z578,Z3341,Z578,Z578⟩,⟨Z1312,Z4141,Z1312,Z1312⟩,Z1895,(R Z2487 u128 128)⟩,⟨⟨Z775,Z3627,Z775,Z775⟩,(R Z1476 u125 125),(R u57 Z2083 57),Z2643⟩,⟨⟨Z937,Z3841,Z937,Z937⟩,Z1584,Z2261,Z2770⟩⟩,⟨⟨⟨Z466,Z3158,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4092,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2388⟩,⟨⟨Z625,Z3412,Z625,Z625⟩,⟨Z1375,Z4157,Z1375,Z1375⟩,(R u70 Z1941 70),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z811 1),Z3696,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R (R Z2143 u44 44) u58 58),Z2676⟩,⟨⟨Z986,Z3880,Z986,Z986⟩,Z1627,Z2283,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2856 u120 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1031,Z4031,Z1031,Z1031⟩,(R u65 Z1684 65),(R Z2327 u125 125)⟩,⟨⟨(R Z522 u67 67),(R (R Z3258 u125 125) u128 128),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4112,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1836,Z2421⟩,⟨⟨Z682,Z3508,Z682,Z682⟩,Z1413,(R u71 Z1997 71),Z2586⟩,⟨⟨Z872,Z3762,Z872,Z872⟩,Z1530,(R (R Z2194 u44 44) u59 59),Z2713⟩⟩,⟨⟨⟨Z391,(R u121 Z3026 121),Z391,Z391⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2353⟩,⟨⟨Z564,Z3318,Z564,Z564⟩,⟨(R Z1291 u58 58),(R (R Z4128 u56 56) u120 120),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,Z2463⟩,⟨⟨(R u71 Z732 71),Z3577,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1451,(R (R Z2060 u72 72) u120 120),Z2623⟩,⟨⟨(R u27 Z900 27),Z3803,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1553 27),Z2222,Z2745⟩⟩,⟨⟨⟨Z434,(R Z3102 u122 122),Z434,Z434⟩,⟨(R u7 Z1113 7),Z4079,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1752,Z2374⟩,⟨⟨Z596,Z3372,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4145,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1904 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z784,Z3644,Z784,Z784⟩,(R Z1480 u125 125),(R u121 Z2100 121),Z2647⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3860,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1589,Z2265,Z2785⟩⟩,⟨⟨⟨(R Z472 u66 66),(R Z3183 u58 58),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1153 71),Z4096,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1794 u67 67),Z2395⟩,⟨⟨Z633,Z3433,Z633,Z633⟩,⟨(R u27 Z1379 27),Z4161,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u70 Z1949 70),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z826 65),Z3712,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1510,Z2148,Z2683⟩,⟨⟨Z996,Z3884,Z996,Z996⟩,(R Z1636 u128 128),Z2300,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z2831 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z4020,Z1002,Z1002⟩,(R u1 Z1644 1),Z2306⟩,⟨⟨(R u27 Z480 27),(R (R Z3209 u122 122) u125 125),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1174,Z4101,Z1174,Z1174⟩,Z1799,Z2409⟩,⟨⟨(R u6 Z653 6),Z3446,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1384 27),Z4166,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u7 Z1962 7),Z2557⟩,⟨⟨(R u65 Z837 65),Z3719,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,Z2161,(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2926 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4037,Z1039,Z1039⟩,Z1696,Z2332⟩,⟨⟨(R Z550 u44 44),(R u64 Z3265 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4117,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1842,Z2429⟩,⟨⟨(R u7 Z703 7),Z3521,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1418,(R u71 Z2004 71),(R Z2593 u122 122)⟩,⟨⟨Z880,Z3778,Z880,Z880⟩,(R u27 Z1535 27),Z2201,Z2724⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u121 Z3039 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2360⟩,⟨⟨Z569,Z3327,Z569,Z569⟩,⟨Z1297,Z4133,Z1297,Z1297⟩,Z1881,Z2474⟩,⟨⟨Z751,Z3593,Z751,Z751⟩,Z1459,(R u57 Z2070 57),Z2629⟩,⟨⟨(R u27 Z909 27),Z3825,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1569,Z2254,(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z451,(R u57 Z3112 57),Z451,Z451⟩,⟨(R u7 Z1126 7),Z4084,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1769 u3 3),Z2380⟩,⟨⟨Z610,Z3382,Z610,Z610⟩,⟨(R u27 Z1336 27),Z4150,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u6 Z1920 6),(R u57 Z2505 57)⟩,⟨⟨Z792,Z3658,Z792,Z792⟩,Z1487,(R u121 Z2109 121),Z2656⟩,⟨⟨Z976,Z3866,Z976,Z976⟩,Z1615,Z2270,Z2797⟩⟩⟩,⟨⟨⟨⟨Z141,Z2846,Z141,Z141⟩,⟨Z1011,Z4024,Z1011,Z1011⟩,(R u65 Z1670 65),Z2313⟩,⟨⟨(R u27 Z493 27),(R u64 Z3220 64),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1194,Z4105,Z1194,Z1194⟩,(R Z1825 u44 44),Z2413⟩,⟨⟨(R u70 Z668 70),Z3472,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u7 Z1976 7),(R Z2567 u58 58)⟩,⟨⟨Z849,Z3733,Z849,Z849⟩,Z1520,(R Z2167 u122 122),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z2936 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1048,Z4041,Z1048,Z1048⟩,Z1705,Z2336⟩,⟨⟨Z554,(R u64 Z3271 64),Z554,Z554⟩,⟨(R u121 Z1251 121),Z4121,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1849,Z2433⟩,⟨⟨(R u71 Z720 71),Z3566,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1422 u91 91),(R (R Z2034 u8 8) u56 56),Z2610⟩,⟨⟨Z889,Z3784,Z889,Z889⟩,(R u27 Z1541 27),Z2214,Z2729⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3086,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1743 u66 66),Z2365⟩,⟨⟨Z575,Z3335,Z575,Z575⟩,⟨Z1303,Z4138,Z1303,Z1303⟩,Z1889,(R Z2484 u128 128)⟩,⟨⟨Z769,Z3613,Z769,Z769⟩,Z1466,(R u57 Z2078 57),Z2640⟩,⟨⟨Z925,Z3837,Z925,Z925⟩,(R Z1581 u91 91),Z2258,Z2760⟩⟩,⟨⟨⟨Z459,(R u57 Z3122 57),Z459,Z459⟩,⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2384⟩,⟨⟨Z618,Z3388,Z618,Z618⟩,⟨(R (R u27 Z1346 27) u59 59),(R (R Z4154 u56 56) u120 120),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u70 Z1935 70),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z804 1),Z3670,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,(R (R Z2138 u44 44) u58 58),Z2663⟩,⟨⟨Z981,Z3875,Z981,Z981⟩,Z1621,Z2275,(R Z2803 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z2853 u120 120),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1022,(R (R Z4028 u56 56) u120 120),Z1022,Z1022⟩,(R u65 Z1679 65),(R Z2323 u125 125)⟩,⟨⟨Z507,Z3255,Z507,Z507⟩,⟨(R (R Z1214 u72 72) u120 120),(R (R Z4109 u56 56) u120 120),(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,Z1830,Z2418⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u71 Z1991 71),Z2579⟩,⟨⟨Z860,Z3756,Z860,Z860⟩,Z1526,Z2185,Z2703⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z2943 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1056 u69 69),Z4045,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1720,Z2341⟩,⟨⟨Z560,(R u64 Z3280 64),Z560,Z560⟩,⟨(R Z1263 u91 91),Z4125,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1854,(R u64 Z2449 64)⟩,⟨⟨(R u71 Z727 71),Z3572,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,Z2042,(R Z2618 u59 59)⟩,⟨⟨(R Z896 u66 66),Z3791,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1549,Z2219,Z2738⟩⟩,⟨⟨⟨Z425,(R (R Z3099 u122 122) u128 128),Z425,Z425⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1748,Z2369⟩,⟨⟨Z579,Z3351,Z579,Z579⟩,⟨(R Z1317 u122 122),Z4142,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1900 u69 69),Z2488⟩,⟨⟨Z777,Z3633,Z777,Z777⟩,(R Z1477 u125 125),(R u121 Z2093 121),Z2644⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3854,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1585 u91 91),Z2262,Z2771⟩⟩,⟨⟨⟨(R Z468 u66 66),(R u64 Z3172 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1148 71),Z4093,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2389⟩,⟨⟨(R Z627 u69 69),Z3413,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1376 27),(R (R Z4158 u56 56) u120 120),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u70 Z1944 70),(R u121 Z2528 121)⟩,⟨⟨Z814,Z3707,Z814,Z814⟩,Z1505,Z2144,Z2677⟩,⟨⟨Z989,Z3881,Z989,Z989⟩,Z1630,Z2285,Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z2857 u120 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1032,Z4032,Z1032,Z1032⟩,(R u65 Z1685 65),(R Z2328 u125 125)⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z3259 u125 125) u128 128),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u57 Z1223 57),Z4113,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1837,Z2422⟩,⟨⟨Z686,Z3509,Z686,Z686⟩,Z1414,(R u71 Z1999 71),(R Z2588 u122 122)⟩,⟨⟨Z873,Z3763,Z873,Z873⟩,Z1531,(R (R Z2195 u44 44) u59 59),Z2716⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u121 Z3027 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4050,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2356⟩,⟨⟨Z565,Z3319,Z565,Z565⟩,⟨(R Z1292 u58 58),Z4129,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1874 u5 5),Z2465⟩,⟨⟨Z735,Z3578,Z735,Z735⟩,Z1453,(R (R Z2061 u72 72) u120 120),Z2625⟩,⟨⟨Z902,Z3806,Z902,Z902⟩,Z1558,Z2250,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z437,(R (R Z3104 u122 122) u128 128),Z437,Z437⟩,⟨(R u7 Z1118 7),Z4080,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,Z2376⟩,⟨⟨Z599,Z3373,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4146,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1905,(R u57 Z2497 57)⟩,⟨⟨(R Z786 u72 72),Z3651,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1481,(R u121 Z2102 121),Z2649⟩,⟨⟨Z951,Z3861,Z951,Z951⟩,Z1595,Z2266,Z2786⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3204,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1155 71),Z4097,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1795 u67 67),Z2396⟩,⟨⟨(R u6 Z635 6),Z3434,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1380 27),(R (R Z4162 u56 56) u120 120),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u70 Z1950 70),Z2537⟩,⟨⟨(R u65 Z828 65),Z3713,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1511,Z2150,Z2687⟩,⟨⟨Z998,Z4015,Z998,Z998⟩,(R Z1637 u128 128),Z2301,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z2843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z4021,Z1003,Z1003⟩,(R u1 Z1647 1),Z2307⟩,⟨⟨Z481,(R (R Z3210 u122 122) u128 128),Z481,Z481⟩,⟨(R (R Z1187 u8 8) u56 56),Z4102,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1803,Z2410⟩,⟨⟨(R u70 Z661 70),Z3462,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1385 27),Z4167,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u7 Z1965 7),(R Z2562 u58 58)⟩,⟨⟨Z840,Z3721,Z840,Z840⟩,Z1517,(R Z2164 u122 122),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2927 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4038,Z1041,Z1041⟩,Z1699,Z2333⟩,⟨⟨(R Z551 u44 44),(R u64 Z3267 64),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4118,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1846,Z2430⟩,⟨⟨Z709,Z3545,Z709,Z709⟩,Z1419,Z2005,Z2594⟩,⟨⟨Z882,Z3780,Z882,Z882⟩,Z1537,Z2202,Z2725⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z3050 u91 91),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4055,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,Z2361⟩,⟨⟨Z570,Z3328,Z570,Z570⟩,⟨Z1298,Z4134,Z1298,Z1298⟩,Z1883,Z2476⟩,⟨⟨Z758,Z3596,Z758,Z758⟩,Z1460,(R u57 Z2072 57),Z2630⟩,⟨⟨(R u27 Z913 27),Z3830,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1570,Z2255,Z2753⟩⟩,⟨⟨⟨Z453,(R u57 Z3116 57),Z453,Z453⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,Z2381⟩,⟨⟨Z612,Z3384,Z612,Z612⟩,⟨(R u27 Z1339 27),Z4151,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u6 Z1923 6),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z795 1),Z3661,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2112,Z2657⟩,⟨⟨Z978,Z3868,Z978,Z978⟩,Z1616,Z2271,(R Z2800 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z161,Z2847,Z161,Z161⟩,⟨Z1013,Z4025,Z1013,Z1013⟩,(R u65 Z1673 65),Z2315⟩,⟨⟨(R Z496 u3 3),(R u64 Z3221 64),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1200,Z4106,Z1200,Z1200⟩,Z1826,Z2414⟩,⟨⟨(R u70 Z670 70),Z3481,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u7 Z1977 7),Z2570⟩,⟨⟨Z854,Z3735,Z854,Z854⟩,Z1522,(R Z2168 u122 122),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z2937 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4042,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2337⟩,⟨⟨Z556,(R u64 Z3274 64),Z556,Z556⟩,⟨(R u121 Z1252 121),Z4122,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1850,Z2434⟩,⟨⟨(R u71 Z721 71),Z3568,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1425 u91 91),(R (R Z2035 u8 8) u56 56),(R Z2615 u59 59)⟩,⟨⟨(R Z892 u66 66),Z3786,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u27 Z1545 27),Z2216,Z2730⟩⟩,⟨⟨⟨Z417,Z3087,Z417,Z417⟩,⟨(R u70 Z1099 70),(R (R Z4059 u56 56) u120 120),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1744 u66 66),Z2366⟩,⟨⟨Z576,Z3337,Z576,Z576⟩,⟨Z1306,Z4139,Z1306,Z1306⟩,Z1890,(R Z2485 u128 128)⟩,⟨⟨Z771,Z3619,Z771,Z771⟩,Z1468,(R u57 Z2080 57),Z2641⟩,⟨⟨Z928,Z3839,Z928,Z928⟩,(R Z1582 u91 91),Z2259,Z2761⟩⟩,⟨⟨⟨Z460,(R u57 Z3123 57),Z460,Z460⟩,⟨(R u71 Z1142 71),Z4090,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2385⟩,⟨⟨Z619,Z3390,Z619,Z619⟩,⟨(R (R u27 Z1347 27) u59 59),Z4155,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1938 70),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z806 1),Z3689,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,(R (R Z2140 u44 44) u58 58),Z2667⟩,⟨⟨Z984,Z3876,Z984,Z984⟩,Z1624,Z2276,Z2804⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z2854 u120 120),Z187,Z187⟩,⟨(R Z1025 u5 5),Z4029,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),(R Z2325 u125 125)⟩,⟨⟨Z513,Z3256,Z513,Z513⟩,⟨(R (R Z1215 u72 72) u120 120),Z4110,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,Z1831,Z2419⟩,⟨⟨(R u70 Z677 70),Z3500,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u71 Z1993 71),Z2580⟩,⟨⟨Z863,Z3759,Z863,Z863⟩,Z1528,(R (R Z2191 u44 44) u59 59),Z2704⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u121 Z2944 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,Z1721,Z2342⟩,⟨⟨Z561,(R u64 Z3283 64),Z561,Z561⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,Z1860,Z2450⟩,⟨⟨(R u71 Z729 71),Z3574,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1436,Z2048,(R Z2619 u59 59)⟩,⟨⟨(R Z897 u66 66),Z3792,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1550,Z2220,Z2739⟩⟩,⟨⟨⟨Z431,(R (R Z3100 u122 122) u128 128),Z431,Z431⟩,⟨Z1105,Z4077,Z1105,Z1105⟩,Z1749,Z2371⟩,⟨⟨Z580,Z3352,Z580,Z580⟩,⟨(R Z1318 u122 122),(R (R Z4143 u56 56) u120 120),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1901 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z778,Z3641,Z778,Z778⟩,(R Z1478 u125 125),(R u121 Z2096 121),Z2645⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3858,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1586 u91 91),Z2263,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R Z469 u66 66),(R u64 Z3173 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1150 71),Z4094,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,Z2393⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1377 27),Z4159,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u70 Z1946 70),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z821 65),Z3708,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,Z2145,Z2681⟩,⟨⟨Z990,Z3882,Z990,Z990⟩,Z1634,Z2297,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u57 Z2923 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z4034,Z1034,Z1034⟩,Z1687,Z2329⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z3260 u125 125) u128 128),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u57 Z1225 57),Z4114,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1839,Z2424⟩,⟨⟨(R u7 Z691 7),Z3512,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R u71 Z2000 71),(R Z2589 u122 122)⟩,⟨⟨Z875,Z3774,Z875,Z875⟩,Z1532,(R Z2196 u59 59),Z2721⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u121 Z3028 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4051,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2357⟩,⟨⟨Z566,Z3320,Z566,Z566⟩,⟨(R Z1293 u58 58),Z4130,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1875 u5 5),Z2468⟩,⟨⟨Z739,Z3579,Z739,Z739⟩,Z1455,(R (R Z2063 u72 72) u120 120),Z2626⟩,⟨⟨(R u27 Z903 27),Z3817,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1562,Z2251,(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z440,(R u57 Z3106 57),Z440,Z440⟩,⟨(R u7 Z1120 7),Z4081,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1757,Z2377⟩,⟨⟨(R Z601 u5 5),Z3375,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1324 27),Z4147,(R u27 Z1324 27),(R u27 Z1324 27)⟩,(R u6 Z1909 6),(R u57 Z2499 57)⟩,⟨⟨(R Z787 u72 72),Z3652,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1482,(R u121 Z2104 121),Z2650⟩,⟨⟨Z973,Z3862,Z973,Z973⟩,(R u64 Z1596 64),Z2267,Z2787⟩⟩,⟨⟨⟨Z474,(R (R (R Z3205 u122 122) u125 125) u128 128),Z474,Z474⟩,⟨(R u71 Z1156 71),(R (R Z4098 u56 56) u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1796 u67 67),Z2398⟩,⟨⟨(R u6 Z638 6),Z3437,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1381 27),(R (R Z4163 u56 56) u120 120),(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u70 Z1951 70),Z2541⟩,⟨⟨(R u65 Z830 65),Z3715,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2154,Z2688⟩,⟨⟨Z999,Z4016,Z999,Z999⟩,(R Z1638 u128 128),Z2302,Z2823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
