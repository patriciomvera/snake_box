import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2464016 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132506789224625) (lf 286739) (lf 286739)) (node (lf 57728185999397) (lf 3416479) (lf 57728185999397) (lf 57728185999397)) (lf 11806208975238511067168) (lf 999920078253801626)) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 43435608825923) (lf 123160269275294)) (node (node (lf 1286173) (lf 3309867) (lf 1286173) (lf 1286173)) (lf 33538661720085) (lf 6241755211) (lf 1612349146718060582)) (node (node (lf 123708011454617) (lf 3473749) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026805) (lf 1080987069898670284) (lf 139104396091627))) (node (node (node (lf 368669) (lf 8389615707) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 128654135607336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 68725987057749)) (node (node (lf 18143619768341) (lf 3211535) (lf 18143619768341) (lf 18143619768341)) (lf 12819226791) (lf 12101424440460528091144) (lf 141302345490641)) (node (node (lf 10805813397) (lf 3522869) (lf 10805813397) (lf 10805813397)) (lf 1515671) (lf 15906480325) (lf 128108474212521)) (node (node (lf 93469629776035) (lf 3318163) (lf 93469629776035) (lf 93469629776035)) (lf 95507501207548606221221916) (lf 1531274456545771588) (lf 9298240007368015970476))) (node (node (node (lf 1204243) (lf 141304224653501) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 119307817394325) (lf 3424537) (lf 119307817394325) (lf 119307817394325)) (lf 11216124835161333661736) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 6375596055) (lf 3408193) (lf 6375596055) (lf 6375596055)) (lf 12953526441) (lf 14027448519) (lf 109412288176133265261609002)) (node (node (lf 125906229436579) (lf 3506535) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 188022797254726) (lf 132507192090831))) (node (node (node (lf 46732801122323) (lf 141304224686305) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 128657088397396) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 6510338127)) (node (node (lf 10404224882845128286226) (lf 3195173) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959857203) (lf 120410416455883) (lf 13134550210374361710628)) (node (node (lf 53328528793625) (lf 3162443) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 62128917192781) (lf 59930565189709)) (node (node (lf 11745435815) (lf 3408241) (lf 11745435815) (lf 11745435815)) (lf 106115691405487) (lf 51133398278219) (lf 141303419363565)))) (node (node (node (node (lf 1335443) (lf 9445818464107209818288) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 3539325) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421857) (lf 122060489179290)) (node (node (lf 954862087519248530) (lf 3547567) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228243499) (lf 5302198343) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3178801) (lf 6241361947) (lf 6241361947)) (lf 11363464594523139899412) (lf 7315529805) (lf 7047258185)) (node (node (lf 1008911880453062808) (lf 3408215) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 33539064504365) (lf 5704933443) (lf 130307900350669))) (node (node (node (lf 1417373) (lf 1007675) (lf 1417373) (lf 1417373)) (node (lf 58827026571307) (lf 105565196386356) (lf 58827026571307) (lf 58827026571307)) (lf 9445602264933327044768) (lf 68725718556749)) (node (node (lf 31338296188951) (lf 3326223) (lf 31338296188951) (lf 31338296188951)) (lf 1450033) (lf 12101532530700077006856) (lf 123709890896033)) (node (node (lf 14832345237) (lf 3277113) (lf 14832345237) (lf 14832345237)) (lf 1368215) (lf 5436465227) (lf 128108407095464)) (node (node (lf 55528894275619) (lf 3490145) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 1531274456545656852) (lf 7584211051))) (node (node (node (lf 5570207763) (lf 140754468700348) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 109964048269376) (lf 837765199746654370) (lf 837765199746654370)) (lf 42336097181763) (lf 123709890928797)) (node (node (lf 7969714099905612644488) (lf 3162395) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751783081) (lf 8560262142083443753096) (lf 7181459523)) (node (node (lf 10805829783) (lf 3391811) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 14966972619) (lf 131407411765419)) (node (node (lf 125906229502117) (lf 3260777) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 1540282755110715414) (lf 131957436039342))) (node (node (node (lf 46732801187861) (lf 141304157569248) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 6510338079)) (node (node (lf 102815008792731) (lf 3211559) (lf 102815008792731) (lf 102815008792731)) (lf 3959840787) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 53330676293661) (lf 3293515) (lf 53330676293661) (lf 53330676293661)) (lf 94905178124558541550600218) (lf 12396716473473078771788) (lf 68727060930661)) (node (node (lf 26940786663461) (lf 3359091) (lf 26940786663461) (lf 26940786663461)) (lf 12819325103) (lf 52232909905947) (lf 132507192074449)))) (node (node (node (node (lf 1122313) (lf 1007699) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 3441023) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 68725987057755)) (node (node (lf 2080579607) (lf 3227913) (lf 2080579607) (lf 2080579607)) (lf 7449600047) (lf 647239) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3195187) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 14027432139) (lf 7047028777)) (node (node (lf 6644080675) (lf 3359067) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 679955) (lf 139104396091621))) (node (node (node (lf 385055) (lf 2072701) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 105181121517887267174711324)) (node (node (lf 10330428900450345598984) (lf 3277077) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 62126769446959) (lf 119311039013061) (lf 8302034753247350751392)) (node (node (lf 2214846491) (lf 3440955) (lf 2214846491) (lf 2214846491)) (lf 35737953542169) (lf 5302214727) (lf 61030211084331)) (node (node (lf 55528894341157) (lf 3424613) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 120960776315076) (lf 7584210991))) (node (node (node (lf 3422773267) (lf 8255168575) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 139103053717661)) (node (node (lf 7969822190145161560200) (lf 3440925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132503030833321) (lf 50033081278531) (lf 59930162520133)) (node (node (lf 12819095707) (lf 3195205) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 16040845519) (lf 129758144315562)) (node (node (lf 1026919682631049378) (lf 3457387) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244511) (lf 123709622395033) (lf 62129722695729))) (node (node (node (lf 86321931657363) (lf 3162371) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 131956428636256) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 6376087631)) (node (node (lf 120409073885339) (lf 3424553) (lf 120409073885339) (lf 120409073885339)) (lf 31339638579237) (lf 129207314768067) (lf 129757943210148)) (node (node (lf 10625756967207516225564) (lf 3490127) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 103916399583387) (lf 132505178595529) (lf 68727060930605)) (node (node (lf 26940786663433) (lf 3506547) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 104576584825608357357895706) (lf 141303419347177)))) (node (node (node (node (lf 110512261243017) (lf 679987) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 1245208) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728433) (lf 51133398294557)) (node (node (lf 10671562903) (lf 3260685) (lf 10671562903) (lf 10671562903)) (lf 16040468655) (lf 13826056386) (lf 123710025212065)) (node (node (lf 10805813403) (lf 3391797) (lf 10805813403) (lf 10805813403)) (lf 103366241058964) (lf 14027432133) (lf 62129453998121)) (node (node (lf 6644129827) (lf 3539291) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 51132995625029) (lf 139104396091565))) (node (node (node (lf 1433759) (lf 1711436586065559612) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 109963645616186) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 123709890977949)) (node (node (lf 119307817394327) (lf 3227927) (lf 119307817394327) (lf 119307817394327)) (lf 62126769446953) (lf 128106595131529) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 3244351) (lf 2080595991) (lf 2080595991)) (lf 1405158271937216536) (lf 7449731143) (lf 61030076801099)) (node (node (lf 99517145063587) (lf 3359079) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 120960574849172) (lf 7449960527))) (node (node (node (lf 10403111059) (lf 210014908956734) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 138551887888456) (lf 7315234859) (lf 7315234859)) (lf 55531042054213) (lf 1826911)) (node (node (lf 50031738724379) (lf 3178785) (lf 50031738724379) (lf 50031738724379)) (lf 1080961229026328744) (lf 12175256455500821782594) (lf 57731139018789)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (lf 33539064487979) (lf 62127843434569) (lf 68727060930667)) (node (node (lf 3154436131) (lf 3309933) (lf 3154436131) (lf 3154436131)) (lf 4228341807) (lf 123159866572952) (lf 13577312605488510795824))) (node (node (node (lf 117108525670547) (lf 3227907) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 1867876) (lf 15906349229) (lf 15906349229)) (lf 1026937276696404162) (lf 123710025195727)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (lf 29140480991253) (lf 1053962173398212802) (lf 7449944135)) (node (node (lf 123708011454623) (lf 3342673) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844155546) (lf 132506252353741) (lf 110016824881924623630434348)) (node (node (lf 31339370061861) (lf 3187075) (lf 31339370061861) (lf 31339370061861)) (lf 35738356162593) (lf 122610379350171) (lf 141303419347121))))) (node (node (node (node (node (lf 548883) (lf 9445818464107210014928) (lf 548883) (lf 548883)) (node (lf 57728186064937) (lf 3441021) (lf 57728186064937) (lf 57728186064937)) (lf 11806208974138999439392) (lf 122060556427418)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 1966192) (lf 4228259887) (lf 4228259887)) (lf 4899528771) (lf 122610177917086)) (node (node (lf 2214830107) (lf 3326251) (lf 2214830107) (lf 2214830107)) (lf 11363464596172608782372) (lf 7315497035) (lf 1612349146315407398)) (node (node (lf 864779649745649816) (lf 3490133) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738222026797) (lf 1080987069898653896) (lf 132507057873101))) (node (node (node (lf 630813) (lf 8389615675) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 1376296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 53332555767837)) (node (node (lf 13745439023113) (lf 3244303) (lf 13745439023113) (lf 13745439023113)) (lf 16040452263) (lf 99135754491495030974873608) (lf 123710025113761)) (node (node (lf 12684894365) (lf 3178809) (lf 12684894365) (lf 12684894365)) (lf 12819161239) (lf 15906611405) (lf 132506789159081)) (node (node (lf 1351717) (lf 3375457) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 1531274456545771540) (lf 9298226494919463764140))) (node (node (node (lf 1543675923) (lf 141304224522429) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 128655343566906) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 139103053766813)) (node (node (lf 119307280490633) (lf 3473689) (lf 119307280490633) (lf 119307280490633)) (lf 97318524526761) (lf 8560226109437932765320) (lf 876643)) (node (node (lf 6375858207) (lf 3440961) (lf 6375858207) (lf 6375858207)) (lf 12953526425) (lf 14966989007) (lf 109412288167125515646877738)) (node (node (lf 99517413531813) (lf 3539303) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 188022797254678) (lf 132507192090799))) (node (node (node (lf 29139004497941) (lf 141304224686273) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 131955623329876) (lf 7315365933) (lf 7315365933)) (lf 117111478853827) (lf 794719)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557187619) (lf 129206509478091) (lf 13134568224772871192612)) (node (node (lf 53330676293663) (lf 3195211) (lf 53330676293663) (lf 53330676293663)) (lf 32439015923739) (lf 62128917192777) (lf 59930565189677)) (node (node (lf 11745419427) (lf 3441009) (lf 11745419427) (lf 11745419427)) (lf 106115691405471) (lf 51133398278171) (lf 132507192107217)))) (node (node (node (node (lf 1597587) (lf 9445818464106941382832) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 3359103) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197744829) (lf 1810525)) (node (node (lf 954862087519273109) (lf 3383707) (lf 954862087519273109) (lf 954862087519273109)) (lf 7449468971) (lf 598087) (lf 1585320401457348688)) (node (node (lf 2214830101) (lf 3211569) (lf 2214830101) (lf 2214830101)) (lf 11363464596172608667668) (lf 6241755205) (lf 7047258153)) (node (node (lf 1335331) (lf 3424599) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 5704933395) (lf 130307900350637))) (node (node (node (lf 1679517) (lf 8255266907) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 109963242962996) (lf 58827831877675) (lf 58827831877675)) (lf 9445602263833815416992) (lf 68725718556701)) (node (node (lf 10330320810210796666888) (lf 3178773) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 26941189365801) (lf 128106595147973) (lf 141302345474209)) (node (node (lf 14832607389) (lf 3309881) (lf 14832607389) (lf 14832607389)) (lf 104465954029718) (lf 5436465223) (lf 131957033337000)) (node (node (lf 29140078370853) (lf 3514795) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 121510599237829) (lf 925807))) (node (node (node (lf 1812127763) (lf 1153060608667254972) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 116561118134336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734143692867) (lf 139103322218701)) (node (node (lf 7969822190145161576596) (lf 3195163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132503030849705) (lf 1663051) (lf 7181459491)) (node (node (lf 12819112095) (lf 3424579) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 16040714443) (lf 130857723322570)) (node (node (lf 810742502202319010) (lf 3359083) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298010295745849426076) (lf 123709622493385) (lf 131407344681134))) (node (node (node (lf 10182836931263069331474) (lf 141304157569216) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 6376087631)) (node (node (lf 120407194837147) (lf 3227943) (lf 120407194837147) (lf 120407194837147)) (lf 11289668610479358230546) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 53330676293657) (lf 3342667) (lf 53330676293657) (lf 53330676293657)) (lf 94905178115550791936065562) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 31338833174565) (lf 3391859) (lf 31338833174565) (lf 31338833174565)) (lf 12819325087) (lf 50033349713947) (lf 132507192074417)))) (node (node (node (node (lf 40134926082057) (lf 1007667) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 3473791) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744801) (lf 53332555816989)) (node (node (lf 2080563219) (lf 3178765) (lf 2080563219) (lf 2080563219)) (lf 11879702699) (lf 113812943986883) (lf 1585320401323032608)) (node (node (lf 6241361941) (lf 3227955) (lf 6241361941) (lf 6241361941)) (lf 103366442524836) (lf 13758980293) (lf 62129454227529)) (node (node (lf 2886000675) (lf 3391835) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 6107586627) (lf 132507057823949))) (node (node (node (lf 647199) (lf 68726792364093) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 1474612) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 123709890978005)) (node (node (lf 10330428900450345582600) (lf 3326229) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737416605737) (lf 128107132035269) (lf 9445746397716005191840)) (node (node (lf 2214846487) (lf 3506491) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 6375989323) (lf 59930565173323)) (node (node (lf 10773132750418941878306) (lf 3457381) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021021) (lf 990910679573102740) (lf 909419))) (node (node (node (lf 5570256915) (lf 7449862207) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 1572928) (lf 3288703019) (lf 3288703019)) (lf 55531042021443) (lf 8265136760400524181660)) (node (node (lf 1269787) (lf 3522845) (lf 1269787) (lf 1269787)) (lf 132504104607917) (lf 58829174300739) (lf 59930162520101)) (node (node (lf 14966579355) (lf 3227973) (lf 14966579355) (lf 14966579355)) (lf 34638710399027) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 1368103) (lf 3539307) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 123159866671304) (lf 62129722499121))) (node (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 1835104) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 6376087583)) (node (node (lf 102815008776339) (lf 3457321) (lf 102815008776339) (lf 102815008776339)) (lf 31339638579221) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 106113677910173) (lf 3178833) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 132506252353743) (lf 68726792429645)) (node (node (lf 57727649128487) (lf 3539315) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260897) (lf 104576584816600607743361050) (lf 132507057856721)))) (node (node (node (node (lf 11275534473) (lf 1666398938913718322) (lf 11275534473) (lf 11275534473)) (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728417) (lf 68725718605901)) (node (node (lf 10671546515) (lf 3293453) (lf 10671546515) (lf 10671546515)) (lf 11745452199) (lf 1646665) (lf 123710025179345)) (node (node (lf 10537361557) (lf 3424565) (lf 10537361557) (lf 10537361557)) (lf 846777897163456660) (lf 14832771277) (lf 13282160193960214593576)) (node (node (lf 11208532131) (lf 3178845) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 51132995624981) (lf 139104127590605))) (node (node (node (lf 1695903) (lf 14020088513050138345532) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 6644392003) (lf 121510733455565)) (node (node (lf 119307280507017) (lf 3277079) (lf 119307280507017) (lf 119307280507017)) (lf 11215908654132681343016) (lf 128107668971721) (lf 827491)) (node (node (lf 4228112411) (lf 3277119) (lf 4228112411) (lf 4228112411)) (lf 12953526453) (lf 7449862223) (lf 61030076801067)) (node (node (lf 125905424130211) (lf 3408231) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 990910679573102740) (lf 7449960495))) (node (node (node (lf 84672462880915) (lf 1720442135247568958) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 6510338139)) (node (node (lf 50029859659795) (lf 3211553) (lf 50029859659795) (lf 50029859659795)) (lf 1080969475564880044) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 62128917192783) (lf 62129722712141)) (node (node (lf 1324083581899038754) (lf 3342701) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 4228341791) (lf 1794139) (lf 13577312605488242360368))) (node (node (node (lf 117110136283283) (lf 3260675) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964839618) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538930286629) (lf 1679437) (lf 1612349146718289990)) (node (node (lf 106113677893785) (lf 3375445) (lf 106113677893785) (lf 106113677893785)) (lf 103366643761306) (lf 132506252353737) (lf 110016824868412175078228012)) (node (node (lf 26940786647049) (lf 3219847) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238779568176) (lf 121510733373595) (lf 132507057660081))))) (node (node (node (node (node (lf 548899) (lf 9445818464107210014896) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582308) (lf 3473789) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691421881) (lf 999920078253801626)) (node (node (lf 810733705035423890) (lf 3482023) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449485359) (lf 138554572243056) (lf 7449485359) (lf 7449485359)) (lf 4899528771) (lf 1843297)) (node (node (lf 1946378261) (lf 3457325) (lf 1946378261) (lf 1946378261)) (lf 11363464596172608782356) (lf 5436448837) (lf 1908841)) (node (node (lf 1008894837821505688) (lf 3539285) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738222026781) (lf 696403) (lf 132507057873069))) (node (node (node (lf 630829) (lf 1007723) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 138549740404776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 68725987057741)) (node (node (lf 31337759301653) (lf 3260687) (lf 31337759301653) (lf 31337759301653)) (lf 16040583343) (lf 12101532526851584983048) (lf 141302345474265)) (node (node (lf 14832378013) (lf 3211577) (lf 14832378013) (lf 14832378013)) (lf 1564839) (lf 8707854109071898132676) (lf 131957033566408)) (node (node (lf 29139809902627) (lf 3408225) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 1531270608053633044) (lf 1957999))) (node (node (node (lf 1812111379) (lf 140754468831452) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 1523770) (lf 129205167055019) (lf 129205167055019)) (lf 111063963566275) (lf 123709890928845)) (node (node (lf 119309428007061) (lf 3490073) (lf 119309428007061) (lf 119309428007061)) (lf 106114751783085) (lf 8560262138234951729288) (lf 811075)) (node (node (lf 86441664369572614550798358) (lf 3522881) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12416524441) (lf 16040730831) (lf 109412288176132714901618730)) (node (node (lf 125905692598437) (lf 3211625) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 188021991850006) (lf 131957436268750))) (node (node (node (lf 46731190542357) (lf 141304224555201) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307651620) (lf 1736788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907571876035) (lf 6510338079)) (node (node (lf 10404369013426501148690) (lf 3309861) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3557187603) (lf 120410282221763) (lf 13134568226422339960868)) (node (node (lf 35736342732825) (lf 3244363) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550665770) (lf 12396644407632502292552) (lf 68726792478797)) (node (node (lf 95668787273890) (lf 3457393) (lf 95668787273890) (lf 95668787273890)) (lf 12953575599) (lf 51133398212635) (lf 132507192107185)))) (node (node (node (node (lf 1597603) (lf 9445818463007429755056) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 3383707) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389105) (lf 53332555817045)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 5302181955) (lf 1585320401457348640)) (node (node (lf 4093911069) (lf 3309873) (lf 4093911069) (lf 4093911069)) (lf 103916265447589) (lf 7315497029) (lf 7584161865)) (node (node (lf 2617548835) (lf 3473751) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 745555) (lf 139104127639757))) (node (node (node (lf 1679533) (lf 8255266875) (lf 1679533) (lf 1679533)) (node (lf 58827026554915) (lf 116560312827956) (lf 58827026554915) (lf 58827026554915)) (lf 1597507) (lf 105180088500219139439820828)) (node (node (lf 10330428900450345598996) (lf 3195157) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737416622121) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 8117414157133615939732) (lf 3359035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515577) (lf 6376005711) (lf 1925227)) (node (node (lf 55528357437477) (lf 3375461) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 119311307415701) (lf 7584210991))) (node (node (node (lf 3422740499) (lf 139104060407996) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064430763) (lf 123158187999296) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 7969822186296669536392) (lf 3244315) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132504104607919) (lf 50032947060803) (lf 1876069)) (node (node (lf 14966595743) (lf 3457347) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 14966972615) (lf 130857723322538)) (node (node (lf 1026915284316102818) (lf 3391851) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808193998979228) (lf 123709622493337) (lf 1974385))) (node (node (node (lf 10182981046451145187346) (lf 141304157438144) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218155) (lf 1785946) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 778331)) (node (node (lf 102814874558611) (lf 3309863) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 10625612834976808796184) (lf 3359055) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 94905178124557991190806554) (lf 123709085573325) (lf 62129722662957)) (node (node (lf 57727112241189) (lf 3424627) (lf 57727112241189) (lf 57727112241189)) (lf 864796144299262110) (lf 104576584825608357357961290) (lf 141303419363537)))) (node (node (node (node (lf 145140366901257) (lf 811091) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289445) (lf 3506559) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728441) (lf 51133398294605)) (node (node (lf 1252017190694215698) (lf 3195149) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11879702695) (lf 13423403202) (lf 123710025212113)) (node (node (lf 6241624093) (lf 3277107) (lf 6241624093) (lf 6241624093)) (lf 103366442524820) (lf 14832738507) (lf 62129454227497)) (node (node (lf 3422871587) (lf 3440987) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 6107586579) (lf 132507057823917))) (node (node (node (lf 647215) (lf 1711436586065690716) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 138550545711156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 123709890977997)) (node (node (lf 88520954929301) (lf 3162391) (lf 88520954929301) (lf 88520954929301)) (lf 62125695672361) (lf 114912455598217) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 3522875) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 7449731147) (lf 59930565173291)) (node (node (lf 10773348923201055662114) (lf 3506533) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138605) (lf 120960776315028) (lf 7449960527))) (node (node (node (lf 10134659219) (lf 210014909087838) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 119860189937736) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 9298154428528259072156)) (node (node (lf 32437673631771) (lf 3490079) (lf 32437673631771) (lf 32437673631771)) (lf 132504104607913) (lf 58829979639883) (lf 59930430971973)) (node (node (lf 12819095703) (lf 3342661) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 1712209) (lf 1941613)) (node (node (lf 2751782947) (lf 3178861) (lf 2751782947) (lf 2751782947)) (lf 4362592303) (lf 123159866671256) (lf 13577312605488510992464))) (node (node (node (lf 117108257235091) (lf 3195139) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 954875284611965122) (lf 778319)) (node (node (lf 120407194820755) (lf 3506473) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834789) (lf 1053955576194228418) (lf 127558718357668)) (node (node (lf 106113677910169) (lf 3211601) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637226) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 57728185999399) (lf 3252619) (lf 57728185999399) (lf 57728185999399)) (lf 35738356228145) (lf 104576584825607806998102042) (lf 132507057856689)))) (node (node (node (node (lf 13423018121) (lf 1024123) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034123428) (lf 109962437656616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115288670369) (lf 68725718605853)) (node (node (lf 86871620378770) (lf 3326221) (lf 86871620378770) (lf 86871620378770)) (lf 12819226795) (lf 44535120453701) (lf 141302345490649)) (node (node (lf 12684861595) (lf 3473717) (lf 12684861595) (lf 12684861595)) (lf 1564857) (lf 15906513101) (lf 132506789388489)) (node (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 46734814781461) (lf 139104127590573))) (node (node (node (lf 1695919) (lf 14020088513050138345532) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 119859250413626) (lf 129204227498147) (lf 129204227498147)) (lf 97322144410151951708749891) (lf 139103053766869)) (node (node (lf 88520954912905) (lf 3375385) (lf 88520954912905) (lf 88520954912905)) (lf 11216124826914795126824) (lf 128107668906121) (lf 7181475939)) (node (node (lf 6375596059) (lf 3350935) (lf 6375596059) (lf 6375596059)) (lf 12416622761) (lf 100949364644900102929465414) (lf 58830516477995)) (node (node (lf 99517413499043) (lf 3424615) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 6376022087) (lf 909391))) (node (node (node (lf 1220629) (lf 210014103650366) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 123159530176596) (lf 7315267629) (lf 7315267629)) (lf 11953868503918762827842) (lf 6510338139)) (node (node (lf 50031738740763) (lf 3277089) (lf 50031738740763) (lf 50031738740763)) (lf 1080969475564880040) (lf 12175328519692063703115) (lf 13134568226422340206660)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (lf 33539064422427) (lf 53331750395977) (lf 62129722712109)) (node (node (lf 96218610196643) (lf 3285391) (lf 96218610196643) (lf 96218610196643)) (lf 11732417495893935505438) (lf 52233044189259) (lf 13577312604388730732592))) (node (node (node (lf 99516339658901) (lf 3293443) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 131957099724906) (lf 1433647) (lf 1433647)) (lf 1026937276964864197) (lf 123160269373646)) (node (node (lf 981871590655615122) (lf 3244331) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538930286613) (lf 5436448843) (lf 1612349146718289958)) (node (node (lf 123705863938201) (lf 3391829) (lf 123705863938201) (lf 123705863938201)) (lf 104466155389082) (lf 1008921229322191048) (lf 110016824881924623227781164)) (node (node (lf 57727649128485) (lf 3375485) (lf 57727649128485) (lf 57727649128485)) (lf 11806208975238779568160) (lf 122610245001371) (lf 141303419314385))))) (node (node (node (node (node (lf 141841429446674) (lf 8892402629997261095088) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347790445215167578120) (lf 3506557) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691421873) (lf 120960977551514)) (node (node (lf 954848893111279762) (lf 3514795) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3154468903) (lf 2064508) (lf 3154468903) (lf 3154468903)) (lf 5302198343) (lf 53332690051153)) (node (node (lf 4093878299) (lf 3522861) (lf 4093878299) (lf 4093878299)) (lf 11363446580124630417428) (lf 6241787981) (lf 7584161893)) (node (node (lf 1008911880453079196) (lf 3359063) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723839311931) (lf 6107603027) (lf 139104127639781))) (node (node (node (lf 147339658756124) (lf 1007707) (lf 147339658756124) (lf 147339658756124)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 68725987057693)) (node (node (lf 18143619768329) (lf 3293455) (lf 18143619768329) (lf 18143619768329)) (lf 8781505959783715651750) (lf 12101532530700077023240) (lf 123709890961569)) (node (node (lf 12684861589) (lf 3227961) (lf 12684861589) (lf 12684861589)) (lf 1564823) (lf 1695823) (lf 131957033566376)) (node (node (lf 55528088969251) (lf 3440993) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 12544200348022960848916) (lf 7584211051))) (node (node (node (lf 3422724115) (lf 140754468831420) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 139103322218709)) (node (node (lf 6789122479188201341064) (lf 3522841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030849709) (lf 8560262142083443769480) (lf 811043)) (node (node (lf 10805829787) (lf 3547567) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 13893198023) (lf 130307900137643)) (node (node (lf 125906229469349) (lf 3228009) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 188022797156374) (lf 131957436268718))) (node (node (node (lf 46732801155093) (lf 141303419248833) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 6510338127)) (node (node (lf 87421711769747) (lf 3162407) (lf 87421711769747) (lf 87421711769747)) (lf 3959840803) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 53328528777241) (lf 3260747) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124558541550665754) (lf 12396716465226540220488) (lf 68726792478765)) (node (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 12953575583) (lf 52232909905995) (lf 141303419363561)))) (node (node (node (node (lf 13020446866) (lf 1007715) (lf 13020446866) (lf 13020446866)) (node (lf 97318121824421) (lf 3408255) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 53332555817037)) (node (node (lf 1677910035) (lf 3211529) (lf 1677910035) (lf 1677910035)) (lf 7449468967) (lf 581699) (lf 12986944728738600452128)) (node (node (lf 6241394717) (lf 3162419) (lf 6241394717) (lf 6241394717)) (lf 103916265447573) (lf 7315628109) (lf 7584161833)) (node (node (lf 2885984291) (lf 3490135) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 680003) (lf 139104127639725))) (node (node (node (lf 13691617436) (lf 8255135803) (lf 13691617436) (lf 13691617436)) (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 105181121531399715726917660)) (node (node (lf 10330428896601853558792) (lf 3227925) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 62125695688745) (lf 119310502125705) (lf 9445746397716005191888)) (node (node (lf 1302559) (lf 3391803) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 7449747535) (lf 61030211084363)) (node (node (lf 55528894308389) (lf 3391845) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 121510330671253) (lf 7584211023))) (node (node (node (lf 5570224147) (lf 1153060608667254972) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 128655746220096) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 7969822190145161576584) (lf 3277083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106114751766697) (lf 58829979623499) (lf 57731139264549)) (node (node (lf 10671579287) (lf 3178821) (lf 10671579287) (lf 10671579287)) (lf 864792845361676440) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 1026919682362613922) (lf 3441003) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1564735) (lf 119311307448473) (lf 62129722695761))) (node (node (node (lf 10182981059645553156114) (lf 141303352131776) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879686309) (lf 138553095848026) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 6376087583)) (node (node (lf 120407060603027) (lf 3408169) (lf 120407060603027) (lf 120407060603027)) (lf 33538930286643) (lf 129207314800843) (lf 129757943210180)) (node (node (lf 10625756950164884652056) (lf 3457359) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559963) (lf 123709085573321) (lf 68727060930637)) (node (node (lf 31339370061863) (lf 3473779) (lf 31339370061863) (lf 31339370061863)) (lf 1581121) (lf 104576584825608357357961242) (lf 132507191877809)))) (node (node (node (node (lf 145140367032329) (lf 811059) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104447385737) (lf 3539327) (lf 128104447385737) (lf 128104447385737)) (lf 106115557105825) (lf 68725718605909)) (node (node (lf 10268893331) (lf 3244301) (lf 10268893331) (lf 10268893331)) (lf 12819243183) (lf 13826064583) (lf 141302345490653)) (node (node (lf 85837127663781805736280084) (lf 3375413) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101167217803412) (lf 15906480331) (lf 57731139051561)) (node (node (lf 3422904355) (lf 3490139) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 1744981) (lf 139104396091597))) (node (node (node (lf 148439304618014) (lf 1711436586065690684) (lf 148439304618014) (lf 148439304618014)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (lf 5570617411) (lf 139103322218715)) (node (node (lf 119307280507029) (lf 3211543) (lf 119307280507029) (lf 119307280507029)) (lf 62126769446957) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 3277117) (lf 6375612447) (lf 6375612447)) (lf 1405154423310975000) (lf 6375989319) (lf 59930564976683)) (node (node (lf 95119098552483) (lf 3539301) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 118761551593620) (lf 7449960495))) (node (node (node (lf 10403094675) (lf 210014909087806) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 1638472) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 9298167940976408625308)) (node (node (lf 50029859676187) (lf 3522847) (lf 50029859676187) (lf 50029859676187)) (lf 864788446912544936) (lf 58829979607107) (lf 59930430971941)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 53331750412361) (lf 62129722712165)) (node (node (lf 3154452519) (lf 3195245) (lf 3154452519) (lf 3154452519)) (lf 4362592287) (lf 119311240331416) (lf 13577312605488510992432))) (node (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 131956697071716) (lf 15906218149) (lf 15906218149)) (lf 1026932878649893058) (lf 778271)) (node (node (lf 120409073901723) (lf 3522857) (lf 120409073901723) (lf 120409073901723)) (lf 33538661834773) (lf 1053962173263995074) (lf 129757741613220)) (node (node (lf 123705863954585) (lf 3244369) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637210) (lf 132505178579145) (lf 110016382146554406048989228)) (node (node (lf 57727112241161) (lf 3449251) (lf 57727112241161) (lf 57727112241161)) (lf 35738356228129) (lf 122610379350219) (lf 141303419347153)))) (node (node (node (node (lf 13423149193) (lf 8389615723) (lf 13423149193) (lf 13423149193)) (node (lf 8560081976655523119240) (lf 116559507521576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695665) (lf 53332555767885)) (node (node (lf 1253401) (lf 3162383) (lf 1253401) (lf 1253401)) (lf 16040452267) (lf 12101532530700077023300) (lf 123710025179297)) (node (node (lf 14832345243) (lf 3506485) (lf 14832345243) (lf 14832345243)) (lf 1515687) (lf 14832738501) (lf 132506789388457)) (node (node (lf 11476983971) (lf 3342685) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 51132995510293) (lf 8855504637150434525356))) (node (node (node (lf 13825851550) (lf 141304224653533) (lf 13825851550) (lf 13825851550)) (node (lf 129205167038635) (lf 123157785346106) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 101715631349909) (lf 3408153) (lf 101715631349909) (lf 101715631349909)) (lf 11216124835161333678124) (lf 8560262142083443769540) (lf 6778806339)) (node (node (lf 4228112407) (lf 3375425) (lf 4228112407) (lf 4228112407)) (lf 12416622745) (lf 14027448523) (lf 109412288176133265261609034)) (node (node (lf 125905692565667) (lf 3457383) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 6375923735) (lf 909359))) (node (node (node (lf 29138736029715) (lf 1720442135247568958) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 125358553464916) (lf 4094009381) (lf 4094009381)) (lf 11953940561512800755778) (lf 53332690034719)) (node (node (lf 50031738707987) (lf 3178789) (lf 50031738707987) (lf 50031738707987)) (lf 1080969475564863656) (lf 113813212455107) (lf 13134568226422340206628)) (node (node (lf 35736342749209) (lf 3490121) (lf 35736342749209) (lf 35736342749209)) (lf 34638576115755) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 11342766243) (lf 3375473) (lf 11342766243) (lf 11342766243)) (lf 12953575611) (lf 52233044189211) (lf 132507192107241))) (node (node (node (lf 117108525703317) (lf 3326211) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 1917034) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 123160269373598)) (node (node (lf 981886983952629915) (lf 3260715) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339638464533) (lf 5167996997) (lf 1612345847780524070)) (node (node (lf 123708011454621) (lf 3424597) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 1080978823360118984) (lf 132507057873125)) (node (node (lf 31338833158153) (lf 3391869) (lf 31338833158153) (lf 31338833158153)) (lf 11806208975238779502624) (lf 122060556427466) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p2464016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bc57c4c6b835e1b82624c825189131a60f487d698cf1d5436e4c6582d61a32631c067060d31862b1868a98bf28444dec9f7137931761a180ce98b7042c3464c59931228044f54ac78b0a122c22c85c1158e168262bc37f1071221e183891f110e260c6204bc19782310262ac1af06152c5e0d78b1698a72b1c2e14c5185721f5a627c7a5100d31362c285a098971e9437d4c498f522152623c63d0bfd311635e87570f522e8c36f4c43972a1b7a620c5850b4530fe0b08690987b18dc4244c3b89ea18224a2ca1707fa2226444894498731ecc37d4c378cc6215261acb2d0dc530ce5c1883c952f2a5c4d84c318ac61f72617c7b30df930b619d842a9857115c36e4c298b1e21ca613c6590bfd30963af883c98471d545834c2190c2213a60fc7550c16213260ec623183716242c58aac98331af43b0845b0db9305e40f875f106d305600388e910eb27ec43a4abd82d2240e55e80369103240c26c888112d52a9624585630faa277c5068aa498271d143a0850309b130460318304968f019c5a348939126009a607c585181b019c2d14c0b88b21b72604c2e510e52ace59686dc90e721cc5594c0789161702602ca071662168a601c39710713006033830497ff116436e89b30b412ff611582310bde17b45fdc0d901be2fe626b84cf1559216e1e9885a92c327e44b043c78882144c23d43c5878e00a41e24b3d90c62fdc599879716792fde42488470ca22e1a5c6c57917192cce1de8b3297eb147428c86ee97df2fbc5f9c64b0f3621125f7cb3f17dd2fc60bf864d0d652fbe42288470c9a2cca5f6cadb09e51e8e291802f0c9a1e8a5f5c51f08e92fa628f847a97cb2f843cd879d17c92f9e5f087990f2e2f96445802f17c70ef44244be1908a211c1dd888a95870ccc00980b2943b1c243858a1c93971974536488b8c862b0a2f3c83d13fa222c4e589e90e7e179c40d4bdf869a06040674bdd8ba21ada5edc3b906292f2632c885892332f2448c4b67824a148c5b34bd985aa108a4aec9e712b92f5e3aa86ee97ab11c42dd4bd384ea00ba588cb110df52f4641a8bcf963a27f25e6c7ab16d12f2e59d8854979328044774bc78cc62dec5e2cb0b0b812f0e4fb898a97832b1c2e04987941a261a5dfcac510a92ef615c820c97772bfc4d64bb982ba033a49dc03707ba22944ee893a976f071c5dac71f0de12ece3cc8bb1877e211a5d7c48b0df52eb60e3871f17571dfc3784b6d8a5a2db259cc34716712ea61d18312974f0d1c16a8420915300dc44088a8974b0e341b34ba3972a21525d0c9b9141a255a5cfc58d0cb617ba441c8830b5125f64be8a0113492e763de885497370ebc4264b99875221225cbc793005d23de44488f691e327dc4784b95963a26b25c9cb8510712e4623886ee971f1e5c4064b8d8f2620325c5c791108d2e261ef8376970f1e5c5b34b85952e246a588cb1113812e0e54b897e97031eac5bfc6bb0df52df635d86fe96f7198c42c4b7990aa2dde58e89a296eb2dac45f4b73854200fa441c97f0d26220c4d34ac5958a282a5b8c47f0df52dbe5b5894096db14bc42a4b6b940224625b4cb1d10ad26be50089ae96cf1e6401748c5935623125b2c37f06ed2d8e3d9870296c319145afc46d0b6123264fc88c896bb216429d8856919727ec4654b5b89be11125acc3b910912d5e2e0853910a92d563d7885496a70b542144b51875e0dda5a7c4730b722d3618886f69697071c39086f0969311cc0174b478b0a1692479c3871071221644288f2968b206c48b8a0d13d12d0e1d483769683119c2d84b3f8f3a00ba59ec64f108927fe50089fe96772c7448b4b3985aa10aa59bc34706252cd63198602924322244904b33877600ba598c88713052cbe3708b2d8b4a26ce4d989e713012cae1838b2993062c9e4d5891e964b28044be4b23963a255a590cacb12392c7e23886470b612c765068a0a9637184441c4b1989121bea58bc6bb0dc123ae4fa88ea962b0d94496c88b12592c4e38e847109912c46252895f910e257a587c787108d2c3624885c10a761bea585c98b13ee2842584c6470f222c1e43088448cd7163433584910b812c161dc88469607124436187b50df523fe4ee88fe96030b841c6830295ff28344dc4afd8a3e00ba57dc4590dc12be635d86de95ef0ed40174af59056161c40d4adb8a2a2b6a579c27f04652bc621884ff09b2117c577c96113f2253a576c6f50de214843ca802e95d71af43ab874095d31af43af873e95cf1af43af8a9f0e7e2b964fe8ae3941a272a570c6bd0e892b7e28b826d005d2b762ff8adb8a2e21124dfc9e7137d2a6e54d800695b30dcc3044ad780ba168a56ac1a30ded2b4e095837695a303e43014acf88fe154a566c4530db92b2e44289b2959311642d04ac7958a261a43bc87700c221d40034ac5911625ea555c00703622aaa561c641005d2b061d98aa2957f1d343a982790a2e00ba55ec8a11577009c55cc87711292ade3d386fc956b21cc0308ab390e2001a558c4f10ea12abe0348aad800e2aae013887113f2224a554c9f910e12a9e1368374954b26e437d4aa38f1e1e340174aa187460dda54fc397106d2a7624984eb08892a6e01b887513f6228254cc8a1006d2a5e4418a02952b11043a54a93868a033a548c0810b6d2a3e2388a8d838e1bd2545ca790e0e2a0a544c11b005d) (q (ReplayFast.packedGroup 6 0x1d324f6c38d10461da44f48b85106d27ae3a686f7138f06744e349e9835e2c024f3c5f70c7e275c01749dd85c20cbc0d7830293af1d2c1368752939305ac19a8402938f09a40e549ab835a2be24d0c70b1641265e4328bee93271c1c5c0493d87be2d0a16dc29305b5009e49e8026800f24f400348b3927a22ca01bc9a1006d21f64d0887c92d326844b4489993ba226243fc9dd10fd21ee4ee887a932327744e4496793ba259a468c9f511a121e64fa8878931f27d44e3492793ea249a471c9f511c522e64fa88b8915f27d4457489193ea224246ac9fb11a925c64fd89d692c727ec4b148fb93f623ea470c9fb11c122b64fd88ac91a727e446948f993f223e2473c9f911cd22d64fc88b4922b27dc48a48d793ee235a4b7ca0113d52416500890492db28044c9492f940224ba489ca0d1225241e5068906928f28344c84265928e09920a2c9470289045e4a38116926b251c49a48c7928e231a487c9ab121d22964d588a4929b26ac4cb494b9356263a29ec9e70a7910f64f3843c914f279c453481b93e6206a4a4c9f1103524564f6881a922727a440d491193de206a29ec96f0a79243e4b8853c920f25b429e443d929a10f2482c9490879235e4a5843c85d7245417548d592220baa469c90f05d5234648982ea84cb241c13248a7920a09920a2c8d70289229646a8144822f234c08b489d91a2045a01bc8a7006d22664528036804f22740134897912e009a43fc899004d001e43f800690fb21f4003487b90f6001a43cc879000d179e40f85e697fb20b45fe4cc18e0e330257ac6bd15e931164128c4499af1aec66b4bff8e122ffa5f3c86317cd2b9e40f8ae690b720a442d4b638d862d8a67cc70719f131b63858c6c97e321945f84d93903a2a7a574c81f15d134be1348d2e95e7094c5794cd98a263362438c6bb0d8a1b1c00381b510e227e446f42db84ce0b6a6c8c16b06620ff26c7c12b0cae00b41e64d8d8032033a6c5c4ef0bfd362627787509b0f1ad435781810bad361650588569b0715442a1880a9b0320142a2880c9aff00642634d7d89de154a4e8c9e713a135ee58e88549af300640684d77838a08926bac7470c0d356e181891b93ee246a4e6ca011399228608c8424912b20746af87b9006e22844fd88951ab61d9c3b280269ae71e243a585130ddd35c60a983769adf15e435a4b67908e2d9c4244d6d8f061e140174d6b9546211a6b4c23f06e9227e44f80369acf138c3a54d6584da092a6b1c48b1a19358628f86f698e7122c6394d5f8c4e35761cf88389ab720dc41a839f073a18940134d598cd221626abc063073e0c126aac1130609226e01389a11135354e3368d518b1a17026a7c8150db9353609486b09a97207c6a4c759106d351e3088a5a9a8b201428e880a9a8727fc4c44d059a0a1f526a0cc49179e325269fc17f084d34f640e883690eb21d40034d3b85762ae60138ab91215254e4fa89529a7309141ba4d3780ba0c1269ac97512a327ec4a84d338752211a4c5c9f71316170a698c05702360222697c19d03a134b600c80c69a57067c1ba4d2984960dd2693ccc91a4b282c3eb4d239042184441a4d218346074c10e4d1f8032132268ec26906e9346e23786f29a331ecc42a4d17848e0dd268ac4650ddd344623f8d109a27051c08c81849a1b343437d4d118aaa1302687c22706f9320e3ea89b9990626e2686c8150b89342e433857b101534261a081c71751341e3eb8d05906e340e4ff89e09a0311bc3774cff83a602341954cfd86fa0dd408e8abe99f700dc44f888c972f1e545cb4cf98d761eac37e4cf78e2a314267ac02b00521e7a679c63d109233c630185ff04f2047456d802e99df280c4d38627107204343464ced8cee2162675c813102e32f442b4ce985720f4c1fd4ce78ca2193c0174ce58c96193401746618cc21a4429585c099c700ac01683c299c3158c3d3870d0eb21f5266fc3170626049c0434bff8d762ffa4f5c9eb103533760dd86f0947328ec51c8a3d1593161c5644cdb84e20f0a57ac45915ea1b7456589ee964306bc5908c6c913f27e444f4b2196420c0a66cc44109e9335e37d8bbb0db933560938b8698b3206c62c85c099a700dc04a88a513ba22ea668c2e10605333e2d089b393661b82666c0a11881332e40f875f1069332640e8c36998f207441a4cc58e0e1b72661c835170616824bfc9f712fd26c64fb89b0918327dc4604cbd997a284a635c6bb0e1631aa660c81d0ed22e046448834997f280c4adc9f712b532f64df86fa9977209442b4cb98f4a1d3265bc34d084132d60d783069967122c658c5c10df632be4df898c995b317c42a4cab8f5232146244ca988fe1702653ca130fb627964f389e4994b122c6308c8b0b812c9e38e8b909307260c59383049947111c2d04ca187a6215a64fc757192d32763d5848b19372f1442a4c998e3a203264bc6bd0dbd228e4518036935326ac4d44c95903e1d6441a4c3b801603e461d4ae595ca1d02649c1a30dbd3246645868c991f1d543784c8d90460e3441c48f3904623ca645c98713452aa60038aa911b1322657f89fc990f24841814c858faa282e5058c83941a277a640c7c90e9531fe5e7883898fb20d463dcbcf10a931e6346883918ef27fc4d24c758f4e31ce36186fa98e3034c2f74c4b88fe312a637c07b06310fce1f9868c98db) (ReplayFast.packedGroup 6 0xb841e9838114c533ce31e8a2319e60cbc52988a714be2f945f3865914f22a0c0d78a01188933ce511863d108a38bc71a865919e538d642c83d314a6229c5f38c4915051b960d786e49c5f18f4424837f0bb62844678891b14a633446f5cbe5035e29e26f4c3bd16662b6c29086071c5e16e2678ca171112283c4978a1112360b841e983811bd118c6013899f0c61298e182836707f636441fe804502060ab403688af1145297e4248cf11089292e17085db14c6297c5f28a4b07a60e041978deb10b1298e0d78db914962f9c5318715188a29846e3cdcb0c82190c6e34e338a923362718ce2b06cd38be02b8b809c5b1b2c43a8a9907b21eec42b4e2b926a285a6dfc1af1b7d2cae306858705c22cac60681a5035625ec5928947122626942f785ed0d16036406f843b09fa2ab2714c6230c3e2aea704c2e11c11389e18388150b3a1b82712c1a50356306a595c06716563032155c43b141e25b450b8bfd0d96133c26a873310ea21cc4498a99071206ac15582649c4710ec6dc86bd0d8221d400388db12d605b434784fd0a52136a710c5890b1621ca70fc71715f52aa6554816c9c3b165443c4e1b8ef2009c4ed4e19846a23fc4584cab8eae158c6554e17893a1a2a70ac6c91c27164c4b74e1183ae075454d4e0f8c1e15762ae868a9c1b288c6f68a829c170ae41fd4e098712381e0d5830293930ae44e44bed8f0e2fb4702cce71089380e15c87da97db1e74423827504d61bdc3a6875108d6152c5f64e01922a17b42f78de70d8a13f429480d91bb7136c51cc9611125221e4438ddb14722a1a6d8c585142228544bf8bc31b62245251cc8291b5e28e26ffcde714fd37e64d4868a947328cc5368a7305c21b342c68a3910aa1e946f38df914fd28e62c68a11142a25fc5e1891513521704532860d147137e63c3874b108a211c56d8df89bfb24c44ca8bfd06c937ee3d58b7918c137e609586529bef2c2c42a4df58c1a168a6f9cb7b1b2237c64448a169bdf1b0c6594ded85720cbc1fd4deb9422283c50b891b125e22246f4c30506ce36441fe8103008a04c4071806d115e23326f3c6c30f66377e4b78ddd941e21526edca871466288c6d78ddb105237745398a6d142e22246ef892f16d60b842cb8de707a60cbc1c08d91060a0d9c1b28cd107f6036406f818f03560ab403688ab11f221cc36482349bcf294c36188a69bcb01fc2dd4de188d611126eec8291bb9376e17088291bbe25bc2c68a6c910f29e41a88887150e28cc6d788291bb637845364de387b60f644814de185c216344b78ddf941e377642c83d314a6229c6248b3d1505376e6d78829144636e452986bd114f373453f41ad835a0e0c159822b114d376606f8aac9baf21d445b80949ba322bc44b4dcd9b9619443278dc79546286e5998846910f221c1e78a1a9b6326a42e08a3994721a2a520c45f000e255251cc4390b461684030849d0a0a371a50dcdaf147220a442c8a11141e28544bf8bc3135229cc5368a790b1a17042e18a6512da18342d185ed0b421a340858043086a13fc6e686bb143628f6170896e947336bc51f8a3b1482289c51e860d1b62216451c858714222c944b68bc3189a31042f7845300d201846e84dd5928e2b8c5fe87409ba736dc0704dd18b861aec09c896f01c20b8c6e7c879119928e651d8a3f147a161c6d8860d1312269450785c10b861a2c346885910aa14ac0998291115222644bc88cf1b9e17bc4ca897f1472168424d845b0f56159a6e7c1330096040c07048a78ec6229a6e6c9af0a621aec4b782e710f2259444b870b09b61d8c4d54dcb908a21246e4c3bd1545371e22f894f0d8e21ca6e2c3d919a5370e4b78a0e9b8321fc46e496782da136c4b388dc9b7f0b845928b6b12de0c1c66886bf0d8201a4030838910e6224c6dec61f1b67116c2d048879b5e36c45328a73144629e45368a45150e28cc306858705c236e44438a11141e28544bf891512da26a46de8c40910f29146dc8a5305c218340d78db3065a0d0c50c8067110d36f635f86c10bde1a34022810500ce21cc06e8dbb91b205b26d9cdb905c2161c30681af10b221541ed83d91b660ccc6dd89a7134a25fc5e1891512da168c2e086bf0d8217bc0228539153536ee2c3860d0d161a345b6889911ba05b4081810b0bde168c4bf89949b6721646dd89a7134a246c4b68db319a136ee42c83d907b60b84345868d16da057454c842512c60dfc5998cd109f6245c4a389130bda1afc35e84da9b730f4c4ee8b3b10b136de4658a989b6b16342e14db386ae17ba4eec38113b936c64148827147936be331866d14d136b6539861114d936ae2a1854d098d36a61238cfc9b4f29cc5418a190d1a1a2c0b381610ab715842ad89029b4b12c425b88069b47020c1db83149b432e5c0178d9f88e61bda6cec29f054606826cdcd6d0e95275e01e85490ea6275c1244d999046207c5214d978a9a15242224d958a9a1262617c6c3185d2fbe3d3873e9703054c07d4b438d761d7c36e4a778d7a1b724fdc9fb14fa1d7c53b4b218aa21f2433fc0390d0119f633f803b0cf929d63f387f10e95283623684c094031c5453c49fb8eb21da453a49f980fe16d24fbc46b09e216e43a589d70c0e1e2454449ed9446291451989ed14f127d62db81290b61279e31d89e693e720844118a3c93e30b6413989ef84ce))) (q (ReplayFast.packedGroup 6 0xcc09c813100da08d43ac86910162004c2b34ebd9d3e01b40718309027206942e385c3086e21e271dcd5f140627f448d892d1c753aee6af8b851aad2c561708b149ba3374403641ff83fe288a749ca0713521a322aec6250ab914e645b8e9315322f0c29c804f8b8e170402780949d6f2a5c41b4eb580ba16d20ffc59d06a2207473b84a114ca0ccc50c866307a6294c19683d907b60f3c170838d10623a544d8891b12b62f0c75989fd140e2c744d4852f0c1618943138eb51d6e31b40ff4eb3903a0cb41998a651d2a2f0c4ad891b0cc60f4c1ec83db05c20e346468d5f106e182c3128eb5134a268c4978b1d1d66215275ac3331432299475a8eb78b9e295c75b8eab915a2aec7558eb983560c2275bc8db153205b42ab86909d6b0ccc0ff81af0eea0c2455d887f11b62a64458816d00da164433041ff94ca29e47568ea700ba16c452b8309088e08040d581ff157612a42ab8a989d6720741c688370eaa3234312860b1abe299474a8bc31236286433183d314a60f641ed82e10f4a225453f8eb314f227dc2e7874d0e96007c11389c709de0dac37b80d30b5a180c340815702ea031a759c1af0eea0c2455d887f153222c429c806d0086171a4fbca6514f23ab44fb807f00ea16c43a6800f08e608f40174e959432198c1e983d907b60f3c2ed82e1071a24c45018a1119de3a4c646883710aa3a5430586250eaa1e9444a8abb14fe09643ba836b14f2034c07189f70c06181c020874d0a92003c0cf82430656026401f4e9b8e6a08d2250ce9b1406246c50389a913fa2c744968bc312b61282758c4710de512861c682e1060a1284313810b1d5f198c34644a1871a33440d282e1060a38242ed8eaf0c1618942504eaf87b20f6c170838d1cae2a6471b86631a313a6e6468d5f0c16189474d891b12b62f0c2504ead8b6a2992250c2e11c1221fc458838d060a017455d89e907b20f6c5328a791532199c2dc844708e2295c2ab8eab00be004c752848109413aae0368ea98092010c2e14ea1923e23140574e9b9d4228441c688370eaa32343128d5f07b20f6c2ed8ea9123a22143318cc90f4a225453f8e9b03561dd43b8825d14f22a0c3a689c70de21c1438e820d0026295a74dca1107b20f6c74d4ea9942224c464686251abe0f641ed82e1071a33447048e99034a2aec44d836b153224043338235112a2152750cc8d0c4a0e3441b8d5f0bb63a82753c4710b613a966688e091d4706945564ea18cc624c41e983d907b60b8474a8e931576382412c891706d6261c0718e9f8b22012c2e14e9d88d616c274dcabb173a2a6274cc2e11c120c1443f80451d2f233c0714d379a6e16d2749ca11134e236c7498a989d2b28444d388cf1192226446c86671d272db40b686909d2304d43464e778b3a207473b8e8b14e51cee1708a0313fa246c48a892d06ce0d940cc873b046a00840d580e31d1f01841844e8585c20e347468b5d1422283c48d89ff125e39047048c8d06ce18a474288c911253a36170838d1132227c4678e8d191a20dc314862b11262c567048259162a245a746c2e1140627f448d892d1d0a0d9a745c621191a3a264fe8b1d16f53a1e03483089d03176c7404e8585c239041828e8380c2038a740c621191a280c48d897f05c20e3454c88cb1cf6038c73fc0690612168c73ec1a51b8939ee2c580610b4539de2ce881d1ced39e64df891096af19d45ab4bc58cea2f145ce4e77944629cc1e983d907b60f3c41883510c4232344fe8a07163a26a473a832d0666294c331852f8d1a2154345815d0a5e1094214889f04e223641e5810102d939d63108c8d140e26a44fe8b1d1406246c4bf83d907b60b841c68cd11c82382418281a500c239bc72bc6671cad39be44f8e6f153116762ce8a329bd318f442288491bd2297a739c2e910e539c642488470f3a222a737c893089e21d2736c25906d539ae36086bf10e939a63318e448b3b29cc2ce8a869ccb38a46068dc58b12162c43a4a4b833e0922443c3db1b891676525888710521672726c3070d7a2d126f5c913135a1b7a5f0c0e306cd1676511859d065e294c17086631bd621547268be717c22a0c5518e5b8f5229fa6f5ca0f1cc21614629c6bb12dd167672d8a231cca0f6c1ec8deb0b3a198c42a8c530f5e399e5f38a8298a737ac2ce866310aa3984170889f114622e46298e63922e161435d891298a739841708e411c120c1c731889300c2019c22d80950b0a314c6264e659bd616745bd4e638c1638246688e2906fe2a6442587bb0f6229fc3c08a828b3b39841708a11141e26c448d8dbf0b3a0c1a730cbe514f1167640a859d0dc61d545f04e539ca6212a227c589089e168272dca230cc6396a72fc5a11cbb111c37b4e5b8bb6395442c8e5987a6294a72bcb6d0d15395652988ff9422246c7048e4105c2285c4448a0f125e0f4c1c08e4307f60d9c1b28cd1060a0ab40c7806101c62334467887911fe392411a4e5386fe0d9c728c0d30c05393e22c85a89c9b190c5f14e4b8fae1f54157855a9c93162436489149c8f08f43a64e458b0a170a721c38102c60ff2720c2e1071638fe0348304949720a44438a4b150d38f60a684269c770c1408283669c731d0428187449c6f232c47d823506d601140714e358f161bda679c0130951292e6798a4a9c5f1dac2b087d49497287c3318a4a94c7) (q (ReplayFast.packedGroup 6 0x21b4511813106660cb453986270c4a20a4331885907b20f6c42a859707de0e341708e950a72246c5e18eaa826329cc5118829026207f47458a64826329cc51183ef071a20a4170813114da36b432e8ec7191a0f6c1ec8a0313fa281c48d8947163a26a458083051c12069475d8dba887721d476c41fd905239d2098c5971052128471d85971052128409840a194e63b840508a23150e07f419783330cc629945298a151352283c4b68a1112fe20a417089cb14da161c306896f1b4e17b42f78e7b01ba10ea4e5ca111786283c2c285c112de379c24586bb14fe295c53c8db10f0e182c7758b3308de13a447fc6f70ab7271c3a842ab80d231020fec0a11dc229945438a23142a26a4507896d1422246c4bf882905c239040fe89cb14da161c3068b2b12de17b42f784cb01be03741558e2314fe29e43c38751138e397a0fec1ff1dc202845438663144620a453285db1caa218c54182e11052284448d8e4103fa23fc7048a151352283c4978bc30b0a17047228dbf1bce12442ad8a7914fe182c30f8e291dd6224c76c837f11923b0c1b341fd942a26a4508891b12fe019c182830706fe06bc0fe8a7914c630346f3860b1dd629fa531ce250b32158434541fd8b52169430f8e248143198c7708a1313ca284448d82e103fe316c5118a8714da028450c81fd065e294c4318a8315521c3c3d58251071206ac15a8ce706121f6c3eb805d0ac61db452b8a790b9e2f520fec829150e165c50b8889141e24bc50889bd12360b847048aa910c6294c1e983811c86298c1b3836507f63344182803501b2037c0d281fd03d201b46178e1895532a1c50989e5141e25b4497882910de2a0c1f7870f0f5616346f3896f1b4e2aa453f86bb0d8e1b14305860f14f2224c44d8eeb10e627643bd837f01be392c1ed8366955328544d48a0f12da2844414896f1b4e17bc70086c70d8a037c06e8aa90d1d369e3098efa89a32aec4498a9910e61ebc268853c99e329fc35e8a788ab71a34345813302da15846e040a194da288c50b88891422246c41482e103fe0ccc6088e09196a294c4318a830f562a0c3878a1313ca28445e18a0f0b1a170c4b7808f01221b1c36280a110e60abc44985610fb502865418333013e28544d48a111236369c2ad860f0d22224c0508ee510e532d61e983811b21316e54381ff1dc2165c2ed8a2319e2294c4318a831dfe286431e8a1313ca28444de89b10e1e1eac62d8cb514ae158c24587db03de1c0265ac5cf162f16c47538447162e29e262dc70f1432176c2cb8a1112360b8465a8a570ac6122c508891b1c1228544d48a1313ca2f0c62d8ed70d2204cc2e34cb58b9e16d4753805d196a29e2678c829065e33c276bce4b1dae143c3184c5b942a26a4508891b05c20e2c6aa8c5b06093bfe0ff8ee10b2e20a42ed8a23066633c452988631422246c7048c11013e18f450a89a914262794507892f13623c045418e0910520b8438787ab1dfe392c3aa884d06fe2ccc1b384fb1d313c06541809f006205846d386910ac218c277fca830b2e0f6c1ec8da70c6213ec285850f1666392c372884d0f5229e43c38a7e9dfb157c3ad87d49df703642f74ef98bde14042fa4ef78026129277ac1530c0d3bce0b688dd91322372778c6910a0e1a32777c4cb0e953bb608d8057010935561708d549dc33b845394eeb8f0e21326aac38b1aa93ba62878aba9dcf23ec11a4ee5834a0c1a771c7870ded3046170838b18213b860ff86631052215442c83d3150e294c4318edf8f562a0a76ec36b044e1d3276dc38f106e09641b24ed987b60f6454c4ed78d1a1a2c0b685091b8126ae3ba89aa9dab0f4c2ce41ff83fe28ca767c85907b20f6c41c88350d16395c1c7850912053b362e78ea692cf14442be459d870e14be0b583fc887710ec346868b02da14a446c89670d9621ca0ffca2303fe16742978a73103a3b3a297ca731d9a0cb419783330b3a07fc33183d907b60f3c1a8881d106236b45298c8d13fa281c58e89a90a5d259e2d0868d0d1614144b34d478c42351a39cc3d907b60b845328a6d1b5a161c32e8c8d140627f45038915128e2c744d485ed0bde215429a873908760364454889912d6237426d816d09fa1a3a766ca231d9a29ca769c92f1d113b360ff859d103a3b34767cec714d936ee72b868d113e042c6dd4ecd87a60f641ed83cf05c20e34418835114da18446468a0313fa281c48d8947163a26a46688e09060a06947668ebb9d76017c7674ed188e216da767c65d1cae1a2c54c8abb10ea13f42c985ec9d9b294c32e8a19068614ba765c12501a13b2638286f09d8f184432e8c8d1d8b2f3c42c4e759cea2992761c1390096038a760c6bb0e161b8275fc13b1d313a26022804906d625bc1448e9a83ff07fc5394b1585c20e3464688370a1e2c5473b810902260d9c182891b12612dd6170838d191a20dc28789191cee043c0898d5716ea02ca73bc62d10fe267248cc1ab1c12097448c820c83ff39dc2ce81ff14460b841c6881d1d120ccc33188591422283c48d8bc3125e0d9c1b289ff05c20e3440e8c8d1abe20dc31282591d7b176c44b887f115e233c75e4e89826238ee170838d1c7504c674485db05c20e3464688370c4a2c5433188591422283c50a88c1123624bc4d48cd1060a0d9c1b28abb112621fc0d280451d3225d447c88b10062) (ReplayFast.packedGroup 6 0x323476ec93514113b4e170838d060a27fc4978c8d1aaa38da62dc38d10520b8448b8921125a2c74504885910aa312464688371df61e943d78a7f0eaa1dbc6f181091db913461c6882905c21a14182805d1e16134442c8a0f13fe316a268c2e1071a0c1402e8b01034a38242cb882906a23c7c5078a1313fe323441b89ed14da182c6aa861b0b76224c43f847111f222c452b8ed309a201b2799c0df01b201b262dcc5b19193cc62d28f2f96622522796c1810d6530061988c009e5709e41e14f29895610fc23b4f2190522a6476c8ca69e1718cc2da4e618e2a327a706c64d1091371e4de8bc31e05327e0d78c9e97e32ca42d2426584ca288a425cdcb0c9a3ca2145cb95189109961328f0f10520b84145426590963c2c5418a8710520b84773835104ca295c38c8bf0988b2b2c4884bf18cb219b453686371cc237a453285851b0e15546e58a7f0f521af43ab891113ca1f5259fc82907b22ad63d8885694d71e6c59f473d83020d0c21246e59e362f94535453d82421ae2132cee714ae1c641328a79035e31147738a5704ca29e40d7871910520b844538a650b0a116478f8a11136225fc48d89151e421b942d28e870d7e1b043b68ab484cb1c6441482e11e362f9453f8a6d18921ea42c68a11141e284c50b8915125e25b470a89e504ca1b2c77e853d17e2378c449887301be1cf41b64bf185c20e2c06c836b0e7b1cf42fa453d8ab2121c26a853c93e3191c2da484b9c1a3c2c41482e11dce0d444f88a870cb219b453686371bd2398453281af0b0a212c2e88a190666019c183891712261af46e38a7e909706bc5f886b30d5e06042ba8a1916660ccc033884b060e2a8c48b8a7f0d7a244a794cdcb1ad63c9e1dd8ce49e4b191c4244f158a0a378a58fc5cb163d3c36106820905020afa6ffc6c312dd27c67858a83150e20a47738f15143206044f88dff141d27c642c885518920f3c3d28a7f0686109421483bd157e0a4c4f84dff9dce0d4417088291e1a29942c2896f1e463c6c6ff4389804e25e2132c38903560ad4115875d04c93c8e35d8a789d0f0b841c58e86956b2ad44494f2188b61dac3724f1f90523c763d588549e1b229c7868a0f18913c6e58783bd132d3c56773833310520b841a887ab10aa2844507897f12362f0c7048c111e293c6635e8f178eae1b7278ac3331e1a29940338c0f0b0a391418385a512de023c0d284330a162ab2786c5cb0c8e229c6f48a6d0b1a25bc35e8ea714f10a2e7868a8314a60f4c1454f138c2a1682786cf0f1506294c41483d31e1a37c442c4f118b9a18cc2ff86b109de13a42bf4f0b9dce3c2c7064f0f865e294a706ce5910523b7c42b8a1711123832145ce0d0702250c4a0893f123624bc58e8e0919a20d9c14583649e1b0e047054f0b90ca2a1a784c19304693c1e2e58f058c663a9a706ca5307023832781c48b1e031bec40a85c09dab0cd476a4ca78f620abc6534eff8c4e0e4441c4efb871e3bd63b88836999b2f0c4bf8ccd1c8931a667c876918d22be2773c0a114653b96142828f04153b8615f825d071e20da653cca710ad3b5e04a85c29d8f0ba41b34ebf866a05ac2004ebd8eda1f5a75dc6c703aa1bf275cc4410a2611da759ceed0b7114be1e9852e98ef31dc3474eab9d26323274dc9a90d1d224644888969d1f05ac0364b2b9656127a6b0cd611d1d3a562b0850d0fa93a3e37b86f10fce1c7454a84749d17161c2d0448389063802740c63d0b6939f60cc8e9a9ceb246c1824e5f80d211546f14e5587b60f6444f89730c5218ac6f18dc10ee20ad438c85650fb1221e0d78e8f1cd507f6170838d1c4618a43158de303fa01844438e449553226c480838d05c22aa2725c38d1052245c4908b1d1412215464688370f5e18a431587711bc5390e3b787d49c770f641ed88291db2378c77e8e3689a30f641ed838d05c20ccc39c8d5716020c1476c8e77112e069402f855910f21204268428b96ba215c0d2813d0516389654c87a91dcd32a62c28ca88e770b844fe892d06ca0a2c1b38a03123600dc44c8a991202233c39d858b1b8a038c0d28e86970b2e146464e238666300270ccb8506092aa65808ebf155132f63de8489197a2e72700c58f0b8137b60fc87da9b830ad43b887d69b7f1c643ea4dbb9786172262dc60b0b692cae4c3895695530dac0d2823494c716142e049cb928e268a39cc3331822382455d4539870237b20ffc3d310b107f617083891d7104c62a384f482073bd42ff40a1905207fc050883110da0fbc5118a7302620ccc0818a6503fa29b439c8ec683fb29cc3108c8d140e26a44fe8b1d125a280c48d897f071a20a417081fd10b2215c1b3836516ba19a41458e8083fb29cc41482e107b60f643318dbb1cae0c242d18e7d1db1040e51180a103fe20c44368131066629cc1f7838d0cc607f46d68c8d140627f4503891b125a2c7408144a18efe1bba0feca23014207fc418886d026229cc19986630b2e0e3441482e103fa2844507891b178627fc4978c8d1abe18942508edb1d7a0d9a250c1ff014220c44368a23026207f450789ff14e6165c75941fd944602840ff883110da04c453983330cc60fbc1c681fd191a280c4fe8a07123624b4081c9a9105221641ec83db10aa0b846dd8e570d1a0c2476c889f034a06ac47d88d902da040c1b587b3046907f60ff80a11062)))) (q (q (ReplayFast.packedGroup 6 0x2c4c1bf8b330c9615e43cb86af0d72196420b8181101228643d28bcb1c452c4e430873d1432019c1998be7109629b453f8587162629e40d78e4c98b706041a1842904e20f2c09581270d7203442bd801e971715e435c4b2383020d0c06845df90ce2e5c0bf85de962b0b4c2134b1390c22e2a4f6c5870bdd221e1e98449150e299459e8a5290ef0154042473b85a6202239cc57b1625177e21387fb0d7113464308848889306645114439831e095411a42658f5e121c64d420186123a0c1b54191832206d20fec887153107e603380ae833309941c688291dce07e45418199040219b40fe8333143217442e68a5714ca19dc33a843913fa1cec5b444398b0a0e3441482e1191a3bec315862910fe2aec4678a99167e28445078bc3125e0d9c7618203891617120fec201071a20a41708203140627f448d892d163a07f4580830506ce2cfc5ae8a65034a04f42248a988407080c100c68510a619b41008333143217442e68a5714ca1c6433a8f39140628144bf89e51b8239546268e5f18810806429838d05c208045018a0513fa246c4f2892d16020c1470481a5087229947118e411432174452b87190cea38ea21cc6750e71080641482010cea3ce2100c68514ca172c2e68a5714321c640098b7483330664268866d150619641c6882905c229b433b8675040227f44968b1d06ce215c069873b166a2992100ca6d1e1e0ccc50c8181071a20a41708c8d106e3bec305876f0ed21d643588a7914fe155421c862b10fe2aec4678a991e422cfc1008a11141e246c49783091d060d9a268c19915060e3441482e109a219c433985df140627f448d892d163a2c047048365167e215c0d28e248bbf19cc338838d10520b846468efb0bbe186c30e8367157624d454c8a17167d1346541838d05c229b42688a0313fa246c0fe830514ca017478544d19506080e1c688290d0a323441b8b150ede18ac0fe89170cee0e3441482e11d0a3a647188b3e83fb0e3441482e1125a2c741b38b3f16ba04f47464199950607f42688a03123619b45418333143213444fe892d140a279450183d314a606044298659071a20a41708a6d0cea2c8c4f6858512260664101876f0ee2378c74382011bd906662c28ed914da25fc1ec83db10520b842aa86b10c7218d4017825118b614140cc85a71c921b2c43b4c5b9db20b8473f8de28333232c17080230a0a169c0308e3701c606641b542038faa080c3ec49ed94ca18cc4f64b2387a6294c342860b1caa27b6358855513da29e450087690fa927b653284391e0a29fc52b87591b7d13461c68829191a20dc77d87690eb229fc62d84d114f107f6541838d10520d444f681fd1242282464688371df61d645918c5b94da19c479b4b2394fe134630583d314a6196421c86751da510e65328ead0c063c1477681811e2107f61c68b01034a07f44fe866d125a0b84182805d1c120f641ed882914da3c2c5328e4100c219d42c28ed9122638dc364887483fb38241c68829191a20dc6aa876f0cea378a0fcc265071a20a41708ee70d0a07e454181fd10b2284450788f112362f0c4ff892f191a20dc77d836506ce1d543b7875902122aec44988b7119213441998a190b9a299421c8ec31c8907f60fe8333143217442e68a5714ca161478f8a11141e2f0c4ff85c1090e3ce20fec38d10520b8462d8b01060a06940fe85cb0b9a295c50c871900261ce43d78559090e215459184a68e730f641ed88291db21126451838d0b96173452b8a190e32017c39c88790ede157c2248837197e33ca268c10905c20e34414835116020c140d181a513da2aec449887f12ea23e445886f1046a1c140188035055e329c1438e990aca082c30b80131e6507e6773826515060e3441482e10d0a134419981f910b2284450789ff125e323441b8efb06ca0d9c3aa876f0eb2089c0848abb112629fc45b88f9087239dc3a685850ea2152c48a819913ef08d413e87c888732f0c2c680dd01be245404a81990b9210e443941f989a20ccc50c838d105207e448b89211c962c7450488551892323441b8efb0f4a1ebc53f860b0eaa1da479b89f714d907e61ec83db09a20ccc1c6882905c23a2453285851e3e28445078a13178627fc49789e5191a20dc77d8f390c5618a43ac87af10fe226c46788bb12023b5c30b81f906113b5e2c280611dad07e61708201034a07e411a87db06d614ac76185c89e7320a46468efb1da718ac3148de29d131344199838d10520b842cb8ed314da3c7c5078a1313fe24bc4f28c8d106e3bec30d861d0eaa1da479b889310fe29e43d788f911623ce4184806d00023a2279cc1a3040207e437b87db08e2156452b4f378c3618746f14ed38b2e0ccc50c8f0b0c66017403f85b10612068c0d78a791e0a11cc0178ed3141e27fc41b87550e561bc2769ca7910aa31243d28a7f0f1627da268c38d10520b8462d83051c1213440fe88591422283c5e189ff125e32341b38a650c5618a42cd86171126170c4648ec283fb07f42c68ed3141e3cd64ff8c8d0c2e2992769c82910aa1ebc58081a51c120b841c683051db2299472080610c2e378c43a8c8d099a2aa64fe89470bd907f61ec8e09071a20a40fe8a0f13fe24bc646883714ca18ac3148759155107f641488550f5e31241ec83db1602069470482e1071a0c1476c8ed31312299472081fd1c6e) (q (ReplayFast.packedGroup 6 0x329e27f845c98d3311436e4c5b838e30463c5878906260c5c5e5c127005d2dd636082e312292aae0d48aaa962f0e743ba883694c31b04171896e8d0f20743b486bb0e0e1eac58b885710aa050c53086870df6335c66089bb137a142c4d789ff13c62be441b87d5022a097c4498b6d113d1a1e3d5881d162e215c53088550e0e1aec3b4868713c627844d889ff15f21b7441a88370a16045412f8ab68d0f20743d58b1710aa14dc245885714c2050c38386bb0ed21f5444f897316ea1b745658a05106a141c343856496eb14dc28286630ac92c5e3d587070d7620743b48a11141e284c4d889bd13fe279457c86dd19f231a441a88370fae097c0c6850b0502045455d889b1216239415d8d9303652ade55d888694c31eac3838769051a0a0c67c89b993721f5a48cc3051652168a462c3491751221e29b873d82862a6239cc05f05ca0c1221dc5b50b6e04ac5a444339b462bda104c72100321312101c6c3156d07f637486eb0a4905c6443838d10620f641ed83cf08920b84773835108760f14433820902e229e40d78433143217442e681810686007c52b8a650852116438b8271059a0f2c09380c7011a0264101803f135a245c29381fd0dc110ce3e68a79071a20a41708cbf1b8105c61a88831078a219c1e78171143217442e681810686007c532842904e20b341e5812b024e031c0468099040627f4646861714da00fc2b986791b0d080e532858514ae261c1014171871a0f4c1ed882905c21a141998bcb00ce388c48b891f124224b459888c51412323441b86170c5218ac3aa843314ae004c56180af02e2236446d88c915763b0c736420988923b9c1a88887106210ec1e28867079e1cf439c8351110e20c421d83c508923b9c1048b168e7311247738351110e20c421d83c510ce0f3c39c873d98b6286239cc4491dce0d44443883108760f14433838d07a60f641ed82e10d0a027c00d873900ce388c48b891f1242261c4628a09191a1cf4305862b14ae2b0c0ae81710d66236432c889f090e298a39cc4491dce221c04f801b06660e3441482e114ca1ce452b8919140627f448d8b1d18222c047048305034a017402f8f0b14da16dc2238a5b1db2378c43a8593099a121436288d694b719c45ce4a558b1a295248cca6514b6245c4c38829071a20dc04f801b14ca1ce452b801306661a14388891916e9296e646838d0c160ccc69b473d871a11244148ee7191a20dc305875514b510ee443838d089220a41708ee708761cf45308cbf14f11cf61e983cf0e7929861c683d307b620a4170868500ce388c48b891f12422cc45048c8d106e18a43aa8a6108672c741e98a5310ce1b34414849b0af61c7440185850f4a169448988550866117c33a89511db108261c683d307b21f3441482e11c46294c53c8917124208244338b1d141215ec64688370c1618a431587750d5e378c32c8b9c8e7b294c433873c94c3298452b443b910e11247738ca7087537061e983d9066629942e58dc0994f0f4c52983cf10ce1cf45e5ca6506660e3441486850b96295c0098bcb1242282441b8ca70e222462653c9211412245c4c38b75991a004c19988290e22329c5ba4bcb80260ccc1c682e118223824182805f1bd22f2c6464de9871a382441486851bd220dc5e5ca0313fa256c58e871109162f2a6f4ce091052143c73b8ea51bc616342408bc488770f4c52984491dce219c1e7843b0e7a2c5e7738449110e0f4c1ec87cd0666299458b8dc19b820826199838d10520b8448e8917124222144968a09191a20dc2878a5714f2004c0d78c170e2e1dd4104820d1dc2242448588f915760424784836a962f2c5c6f4860b140632326f4c333123637064f48a78962f15ec433838d10521abc32c8dc1123a245c4908acb163a282442a88370f4a1d544018705162d37061998dc09a6f0b8469b443b88923b9c43383cf08761cf639e8a189b830b841c68d369b7f0b4c589c6490c8a00ba21dca651dce112404f801b110e10ec4908a09191a182c414838d106e1d5452d8a5710520e344908a09106e2c4c6464ca78cd63cda589c60b07a60f6c3428eb514c30ccc48f88c50026143c561810f02e2236c38889191575296e433857b0e3a131c35c880d1006153c2f4c1790bbf0b3401f443b9dce112404f801b0666221c1c683cf05c22c0418281a3034a017402f85df14ca3c2c2f485b50c1632344fe882905c2261c489843b14da29563368c0688772954362866b087517a6433838d10520b8478585b50c1619243228c8d172e00bc4fe82d3125a2c74213827b0d52089c404836b0f4a21542f48a6c8bbf219c1ed83cf105215ec38e87390de21d543bf8b970bbe2c4c41b8a610c7205fc3058a0313fa296c35b8915128e2c7432c86c90bda215429a8e2c9627219c1e788290eaa1dfc5cb85df106e298431c817f13fa296c35b8b1d0b26196443a88550f723b62443c4491dce221c5898a8706fe0f4c41482e114a60ef459e8a65132e329c53c4cbf9cc6388a653c1af10c22f9c4258a6d14fe161c35e8913135a245c7118a190ba2387c52b4c9b8ce22152589cb13150d2f2e41484a7094a2db478a4b1387a60f3c41482e106a2294c5e58b1314c92f2e43085cb0c8e229c6f48a57109e29b42c687550f2229e40d786bd0e2e37aa443c3d3079e112441482e11dce221c5438a5310c2) (ReplayFast.packedGroup 6 0x1d326a7cb25135e353a83ac0590c0541ce1fe840305060af26a7cd4f0b4141c64b685eca0df1b040c686de982b30540ed506d87522132835c3491cc541a662f885ca0cf31fc42b50658c42331a831c6630b0a18842e08d43198d418612e82630805417e28785090d25417635d86fc9eaf0cc47ab505b8ebe1af460b86df06fe068c18950598336073282bc76d112541565088bc31c89414e3c0884c9b0b1ea46c28cf6a0a31e04422504f8eaa2b52826c28f1531412e3e4874ca093002407d504790b204fc2e150458736410e315883888ab18a422a85a0a083111c2d34e0185623802368c6d108bd40fe04886770b852d5e4c38b1d16ad2ef638c8013066a2ef281eca1110a92f5e5088a0f12fe27fc5eb85a0a077208c1c38836a073021c18c452d8a5a14ec3ea503783462be281ac4f10bfd40ce26585fe9eeb3dd4348503182c21a32817c86316b140b612e83faa05703e41bd50298ebe1b7a813c3890acd40663b490190db9330e3ac8cc2a04b26fc5098cc8a0471614659502186fe0c2a7c3cf8707f9302e3898c0aa03f03e43034ce199c218844f089ff1929407662f8856a037188422c8bff0dba204480ccacb140a20d280bc8c100ba02ca80ac2e106662682809c58d1b863e52808c81110a90bae43d82eaa01f111c3774bd7888e2f5c41a500d810216d2805c6e1102e0c1a71bc4c71c6e1322804c03711da076a803c3df200a046c550500586760c52801c2d5100940061d783749fff1d5c39f4ffd848e1d427fac3170626049c7fa4ffb86263fe61d583ad005d3fde18b83130de21bd409385211feb09e40174ab585062ad27f9c83510721dbc1c888929fe30ddc1be812b04d600ba74ccaff130e3c042e085c70f7a20542c785911d313c0657f89871e013fbe4a68a1498171d5c6054fed8a4604ac0174e1d8b26387229ac96d104e17b44f688590a6a04ec0228105052222644518a99119e21e473580e105ce25ba7f5cfe70c9a33945c38fe98762211a6e9c5f50bda04ec0848dd29fcf212442283b3170d3f9655183c110913f8e2dc86ed06313f864d8891b19821b827efc57b0b961aba615c77318553f762ae868b0d1a155c08689029bab20ac6ea4fdb90c60b544064fd990ae2d747c5828515313f5e2bd88670d713f5601389db0eed3a0e74186029fa701a47e7897d18813f462b0861f1f5d3f3e0b486230d193f3625b8bea9c030adc481442f885e38027e5c06702d63eac7d280b31cca3f2644780169f8f209c33688549f8b173c0424fc38b9e03227e0c51309e53efe08e80fa9f7b093c13d4fbb8c8e2c1a7dcc26904913ede1dc812510913ed609281848e7b14b439e4fb382520c527d8c67707ae21727d7c6630d153eb622d84531555212e432884a9f5706a417183069f530d041954b85970a2c027d3c14f01392fc63368c488fc71f8c35a4b2d8e2e11645968bf09f4b0e4c0d8830a87a3122c2c6865b0b81051606e83d102893e8e17089a09f430e7c031830a9f3f19d45ce4f6183ca0a8c7b04f9d884a10843ff88689f3316347cc4bf1835e2fc440b8afa9f371ecc65d46bf889a1afc3704f998cda170a056c16b01593d5e3108f57103230327cbc3d712053e56413866d10b13e4e2c6865b0b853e463108c4c9f1f17fc7c6c5510e953e2e09a813710b13e2615c83971a0d3e1e4ff89409f0b0d0c0c084209f07207c41c4f81828624ea7bfc33d062d3dee1468f7a9efb06540c683029ef70a041fd4f798a5615a27bbc6930a5a159a7bac7d308053dce1d783189ee3114c2d04f6f903e37fa7b6c617104220e27b5c5870c2e168a703c3931c0d3da61c9830304b60fea7b3c62119193d96122837c9ec714dc37d4f6185361d327afc39707f53d76125837a9d4706ac7514e3f872a38fa7adc675090e17027acc7a919753d5e1cb80670c420c1448f891b1662280c2d188111805260e0338983181d2fc60d7871717e13d5670c88369ea71ee444f4f5196da15927a7c863108d3d3602280e09deb0e7477a455f8abe240a7a5cc89185d3d2632e882710b217bc1e78f4781a60dda5ecc86317b13d163148834880b0c5c20283189e8710c426c4e9198ae0dda49bc6651d210e8643f89370741311638a8c449e830ea41ba4f3f87460dd279ec82907b6356279dc401021a0fea79cc5050a0e3132085cf3907fa043c0858c409e7304540888c409e6f06a46e242658cea0992799c1e107ca0caa790c2450e9932864148ca08da327fc41a8b2512de1b442d04f1f903a300a78ac15902a60de2788ce2111be06ca784c6bf0d8221ca5f8c45915f60c1c40a8bf09e0b20743d58d069d433a841834ee1891631d2769c0d1019a05240c34ca58b0a329275ac16b181e3a964be868c9d331bfc0488e109d1b116c744c45315593a1648989fc9d0715243034e7f829a061a64bc1b1192d39b63c58789005d398e04083149cbf32bc37f4ba19742129a72ac48f09222a6a726c3bf078200ba57ec847108a0efc1e08afc9c97211c42286f102562f4a720c3b10766339c0178521108938ee07886069c6f10fc24c4e3184da0dea716c37706fa09ac1e64e2586ee09ac1be4e09828e1ac26f6c287032608ca6f5c37706f60a746b24de9838e1bc26e0c397065e06bc69b4c9f99ee26bc4f04c458d7a311464f4d379362246c36f8cc1902e0c0a65fc14d0305))) (q (q (ReplayFast.packedGroup 6 0x46c6741837323621bac8cc51b7891630e2510c6e1168628bc0d78a20a3633a0c1b7884d079e111c38291b10a923ff45ca51b594fe29e45a18a86a36720744128a80a3633a0c1b787050bfe13bc223884d235f0f3c5caca7f14f22a1c7cd8b95168546ae67891ab235b1ecc53f51ab90ae28444d891a98dc229e28d3c2d7234b21b440451a386260c6419f808694e3198c53851a1a0223b828cfc825226946765ca908aa3372a1c8c7ca8314fe29948c78a72a3330c940d051978cc629ca72dce5b0fad46565ca86dca327213442283a910dd464618983190696021a8c7c6211985463688e884ca3170ecc01744b18962146423a51898c663f7c2e5857b10ce3c2c87086b0a30f00bc2748d9aa1b33fe486c51858916161424f895f1291460e015802d079538364e689ba932f21947068996a303075c3dbc7b70df92e2e4338b8aa1471b0c851517f859245f61f28428a1532bec73d85a9215216828bdc88b0776190c31b893d07be03dc2118427068606128bcce8319b2181a8bbc63d1ce221143c38a6b023a049c741860719b216e28bac80910060a4c133871f05ad45ce23084c30a2211128b8c02f15ee450a5eec57b17b945be17489129bb303646ec4c9f9cc21d5c64f4edd871a3ccc76e8366a2db0d0c195516b803a086a8b4c1e10655459e2dc80b70b61459634e86970b61458e278874aa2c30e5c1fe515f868a007c064515d852e2022896c845225a13428adc2a5007d4566167824ca2af238c44b515589e243d28a9c2b91a0d454609181829ef310b426d44a9894a3de4254514f805e453623985b0a29727fc69151498b9a2c4c2da50eb8cf643aa8a3c7c30596201a5bccb790d1d45162c28c589ea71eec7a9514380fa0c528a0c6170be544fe3ff87f104f52bde1db8af69fb3180c2ff80f11dd313a4017410f872e20744a18a0314223d7c1fe8d93180609747ec810f1dd135a61d88d68a27b0cf47fa4cbf8d7232fc357513b908e21143278e4ca2730db41b482e705d20e441c78aaca26f06ec37a51358f6632b461751338c9235b275fc2b91d7d44c60dc8312a25f2124422912d8f2e39325a2c9dd0d762d12895ca11141e273448a83590e8144a6121803ea24f077c395512594d62132891c7fd0d6544861bd815101f9447e1d383a5005d44761d9911b876200ba88cc849108a0ecc5355117899e240a6cfca6b1b3d3fae4308feaa22b1af460b875f15c940b6131902ca2271f0458dc7c3007d27ce2ed89f316354446539860d14d9443e13183a0a21b18fc31d802ea2070cfc040910281ab225c06a88a2a0531af481441d184ea0742885c3310e71442613b8318a20f21d455d82e31c0d44160e38de90dea14847fa51039cc60c5c219827502560f22880c621199543fe551874ca1fb0ecc1d8836f005e222c27486048fc71f843f14d039a061f526b8c1591ae143ee2da85b90b9611da87cc85d18be417287bc63b0c0d43d63a8874b053e092275ec2b71d7943ce320864321e339346b54fe59fca2112877c7911a02392a4fac4711d4e1bbc37a89f50a4609dc0175011937e284c4e0894b0f56198c8088c06995f32bc2e350ed801a13b412550eb89d200bc31c90e981d6180a873c1bb1b394396005809c998b053c66250e3834609ea870c1210305437e0ac90daa1bb185c66350db82a2180a86cc0f106f541f6391907ca1af172c2bd86b0a16b056485a50d59bda434e47c88929e9b17cc2f6813d1e994346391880ca19f0b4c21550cd900a200c169857919ca2ccc42750cb940625fc62650c98eaa155440150c78c42198c5638585103a28445078a1512fe2f0c4ff89a9189a31042e08cc710723ebc22d811109221dd481349678a7e259a63ec81d18f9431613382d6a187014407050c199422f3c81d50bf92de283c42f50bd903e31ec66550bb832e08d285cc67710b204fc2e450b789161ecc66b50b58cf200fa859d03b21632f3c0ff50af88b242b6245870919ad42ae2c28d479d0a20d2662c05901f529a635d8cc494bb351c52e861714d142a62c481a9155d429e29f85110b0142961e386090bfe047c28f8656a14739e463a50a182d63a9460640ad80ce0cc40564b2b8b0a1c1c24584590ac62cac603509f8032089283ec0190445406e151803e82e30bb40b8419983ce066264bc7092035028617680a08f8f1d8c64b47c58f8a00f43e34ed780ce3b5a0b8c1e702e136e64148db89987207c661444985da112276dc8231db535863bf8d609bcf20946f34fff8d7a3ffa0ffc82903fd381e1978e069dff208c77f4efb90463bea6d3c82f1b4d38564158e1493af15444eb4c398d8630e2799c82320f926ae38589aa9dc31c347704c0b8d7a302a52dc82714b539f61a08f32994f10c46534a4b84b239f214dc29b14953ee60ce8fb88a8313142a084c89f4f01647d3509d80ea016a84dc1cb0ded231e4638984a133068c22386f2a12f11c42dc5095879e215a849c7050ddd337e00481c119bd3c06331848b093e3c044ab4abd82c62af27a7c3b91e9d42465928c4ca11f33642ff508d938e0dd2641c5630e1a1e9c6418ee0a117198c62450898b8e2c2c5bd408580120212843c00b01f54216411838d1ea9420e3338b9ca103020483fc34b062d41f61c68836966f071c59b501b8d76406a83dc19d03992dc65b884c0a0f302042dc5077848e) (ReplayFast.packedGroup 6 0x48ec91b83e5007d48ee0aa923aa47b35f401f4a29871a0e1c51450198d76406291dc1512473016c007523787da21b48aec2a522b947fe57b8314a1bf147c75c90df08ed474e7738a44880f0934203863d23a547de005844121b53c5e53c8a8720322a0a203c24d088e0f1c8f38be90016101c8fb860902b2196444591ff007e0fb42a88f17246b0b4c8f751ff8c6e05648ff52338b0a333a918c9b51662487e6268a64a3ef09348f383cf1b32487c0ac91f71b32489e5438297054a00f40ac86590c160f3c3408697101229ec7628834a43f093490cc3c717d2437e00590db8c12101e08f815101f509361268407244e487c8ea90db08d6437c90c922ca45f14f42da522d95a2003a86dc407243e4754913824d21b6056490b922d08ca003a916d0db02b2101c8ea920d0e9648ae2a8803ea4533fe418c521fa456437c91390db243e485c203824d2452118c00752299d7248a2915d227080e0f1c914c75106e6181a913c40723aa093486d922593ae488e0ac803ea1b7101c8ea90db1b17362c01f521ba41a486c23a52218bfe180c75c91eb2395487e8ea8406a43b29145298a3303fe0b8473a8a10a3d329e48f48a86a43700b487a5213854a1d2a8dcd179216b03e4007508f98be3e6a4dcc2b90f4e1d644dc4407849a101c84790b523720f3c1f4921308ca48660079217807e152480f5215a03e003a8f8c31d1ff542d6568840b0bfd423e84790b523e221128edca4514fe2a1c54191db1465484e3828a5098df2bdc63750b5880e42d4908c47124171c148e4c3cf14a110ce19d843306252c4653f8a571446286436187b30916004c5884ce194ca29fc6708a86a16b423c20386eb079e111c38283e523922944390846f0e3a470c85a51c9a3721bac2ff920b241a1c748e4520f8b06154a85ad0b51475476652291d9144547262238cd90a7e483425b872123914836289844108e9482e8e1833b0a260c5c8f58600a40b2bdc18c508fa372101c37583cf14860fb401e8cd9211e1964902884d0c0e0dfc06991eb063a0c5c42c8a0f125e48265228a3305c20d9a902d1b907da00f466c824d052e0a7420386eb240a11ac239800f24160c74303831701de4822905c07b00f248261e2920784f600ba902d1b907da00f466c8a43080e1bac1e7831d0c0e47ac18b8dc299c3295c5398ce11505423e8dc908f07d9294653f8a571f36122c62f8c38949329247708a50a37300ec66c91b8a4070b841c083669b8729945228a7f14660b842c286c31b863e6a1a7c0c9069d101e203824d22f203e420585ff06de213438291b4a3bf477c508520190da202439251b5a36619641e784472369102e220800e880f101c86f91d3109a45e442291eb08163a0425b8eb90bfe1a748ff83eca16f29e453f8a8714ae1d7c85b51b590b228444d891b4a3ff00f434051fda3d645e28fdc69b0d3a20228e8d1d103fd423e01e908e80b3016404e51f9896614642be51ed878a09ea203c407078e47b4303836f109947d63d99022a3db47b48d983c723720f3c8fa51f7a3e600fa8f6c3e9080f0f1c8dc91e7088e47b48fb83ed007e17fc32c8551080e3c5e52183cf0e0a3c5a203c86323de101c42751f7878e46e41e78d9923eb00fc8f985fea28b0b842459144a3e7196433c8859141e27fc5328a7914fe2a1c8808a72a3e3102c42651ef90c620228f6c039078e474c2ff8a430cb20a5c152803d23ce0f3c223870523da3c5e6788859142226c453c8a7f1e2e2a0a521c829104a290a8f6c80910c21a028f5c057239936666cc8a47105a2a028c7ca65150e16148c751d3879e111c8e949fb93f620da8f4c6871505479e259851908f946c6015802d079109368d8824d21be47728f2c9b10db9478e0de827aa363093486f803f053a2dcc8d886eb034146c68ea91b0a3bf26c437051db8eb23cca8e8cdf11da946c601c91b10012474425b85b5239a45e28e8c24d19b200348e8847694f727ec8ed8a7aa363093400691b123be1bac8f1803f01ee05643008cd909d2091c23a874d0e3a1f228f1c2a123c309040d051dfa36209341e385ff02b247761f4803ea3b72a043ab8a84a3a71c145ca51b1849a474c37591b119b2475401f815923aa436c01f51d7903a20a45234a7190b2215c3d58a70a3ab0a9414e874ca36346c48eb815923a947660cc8a32a3af180407591d5807e2dcc14e81a0a3a7003423d83c723a300ac8d851bb90ce20228d8d1b1237305640a88600a36300248dc424da36246ec12684b70076002474191cd0b69473e8e18083037a00ba8e6c11b01f5093601d91b1007a00248e686eb239e15242a8874b0499473e6c5803b007a0024126ce8301f600a41269198a2b31cac89383410342456410d51cd807646c4006800908ee00ac07d8e82a39712dc2da51bd85c22e92517ca2f1dc228aa8ddd1b1007a00ec0068447237a1bac8dd84e109de14fc2a48475096e1c8438e83ed2386466c8e4ca3b0d5e104c35851c786260c6419f90e0a38b03340678121011146fe36186fca37746c48de803b007a0fb43758447237617fc33c85510e9646fc390846f238628ec8cdcb33109928ee8cd8ee71475470e57b91c186760c4a51dc585147546fe0068475224e0684016824ca37700ec8d891bd001a002438e91bb08e946f68d8803b078e0024006847b237700ac8dcc0fb0c0d)) (q (ReplayFast.packedGroup 6 0x496c007809b00b5496e0de81a1063e0c5a92bd257001e03d4304925982ae016a92bc23d0ea1494e4369252a4ab21b4889925393de202261bc0c9186e48fe86f8723005600b4289923f2421491e07580f5248d39fe1e3874a986f032439484b70e0a490c23685b5248a494473f87a50e921f9c929867b23a601ec0078083186e00ba929c46d0e0a180c90c8a8900ae003c8e98c37837a06840e98a4514f2294c82e8c5f1941293652691d7186d39fe73f92498cf649248e9525181921ca425b92430b6a4914277846d16361d34894924d249f08e401f524d805e492e03c800ea493020c03d9247974600ba922c5ff2476181a921c47b078e00ac01685ff247f181c5c091ab801243d273fc6031512015c5d1ce47001d03265d191f3160e2e8c8f99189235612dc39184b9011647cc91e83c70c0e11ec0158b8100ae00240a98cc50cb21a0401e81e506560cb45f3884d1cfe0dfc0648a4514e6294c50c81ff1be214ba91ed1791d0248ee0a991eaa3572e8c8f9918901163ae423b84790c0e00ac4268b3d1702331467180570e520cf47bf821106552e8e38291ab088e19645218a7914fe2a1c5a187b3174548ae6628606a44f0cec8e95225888e1c1485b51aba426484439191ab10ce46d490c51aba422429423691d315ee0cec8d585af0629486625b84b30d5d46262ff91ab078d3d7680685ff1eba4622909c4470e0a47da908ceb908ee482e28f85fea3ef291452983d3172928d60d78a34a3e718f45f451f1859a20228dac63317d146ae2ff92211ebb00ec66c4a7d9362299e5a18a7e85bb1eac3d98a7c849b19e42a9408b85ba093404591ab14cd330e5328a7f1506330c5434d8987d23d72126c08b05ba46ac6c4824d08c61c928d5c4410ea2475454a83730c120564915424d849a362430584470e0a3c669188a7914fe3c645414f17a36629e453f86bd1e2d438e53d92310dba29e26c4c2dd0882022c1268d89221a46bc1268d89221a0b74231872905a2111c04584410c7a46cc1e78705236a18248d5837306de438a8d7c23f0ea136266c4808b049a222c32186370a3e11f425c84b723ce0b7421f84410c162f9c1d883e900160fac0c3803f108e1f9c18e83270aa6033c32c8087062a29945298a7314663ad450c4d8981160b7422084470e0a36243048373156246ba8aec553007d43f60d191a29b130b748f3824d02b236248ea8a950f8200fa6c4c159079e46cc8f99227007d0b76045824d0a3e182c16e863d221a362486f90fd08e2436c7c450fd849a0b7431e851f1b12437c886808b079e111c38290db1729437e38f872308ed36266c482dd0e4e11c43954d8981160f7c12682dd0c7a022c86f84710c664434382886d21fa0f3c1f58d8914a143f601e91f922b9437e04583df049a147c23b84b305ba443431e86330116111c382886d22ba0f3c1f58b951b1308fc6c44f8994fe295c5418a87192a32266448ee085bb0934045851f0e0a2fa45f586eb0e421c7416e8639005e3e2486dd1d5047e3f363a6875109de1f227c4c63723e235f61ef840f85422a1a16ecbe90a3e111c2078d7d23aa47dc16e49e782aa00fa16ec3df05ba0c9c4f386571b1e03c4094837b00b6091c007440f8a3e29c47fd865715fa103c4374d7d87be21bc8c78a3191160ec473849e7911643f411f827a854329fc5118a8314a628cc40f87590f4e3e22045c24d01164754150800d244a436a150c24d01160a843198d7d02b2279c203c5510d010a861268fcd0116101c8ea86eb0a3e2fac25987210e3a47dc86f86390c6e00bc8ec91c3054228c28fbc5f70e9615443e44fcd8b563f326bec08b080e1bac126851f088e437c23885af221a47543828a3123a61c7c2c1923b092a00fc6be87a514ae2a0c53991ed8ac63c0286fc6eb0a3e2fac390871d23b2470c538886f21bd46665228c8d1465437e8798656a1b7002c27890da8117101c0458a6788ca482a52cc639005d022e52c808b049a101c375851f088e2fac390871d14ce18dc8ec8ec595fa470c4374a679486476432c860b079e0c74189831706fe017486f8ec50b0a299a762cec518ad022e12691f70115330e2c28cc298bb29945228a7f1466161462686c305c23cba5b4ca81150b20e45434a8196d227f2538c1292331022e0458a59a422101a518c31d062d28be5178a3087db2a0452c8ee11509022e20386eb049a147c1e78beb1f9a12e425987210e3a022c31b83ed17ca2ccc2078405862647621f6ca4310de2bf45388a17111229145118a8314a614e4519408b8a3e10140948657005e0a848e18089011601540c08c5c854321ac35b814b21c20fb4150829d052e09ec1e280731477068400744058a3e111c51d8639005e47b420291d8a3db21ac35b814b03060fb44eb829d052e47b251dc657147646660958318a1bf2a1c41c8a0312fe169c53249d7867e0c5a203c407049a437c2fb921302b24664886863302b248fc4eb8680a3332fa400689d7007d437e203824d0a3e3ca486f84b7097212cc90c86330c7e16bc31e910d08c6466491e923b807600e491d87c91c8d48f6434923d054a0fb401f84ef0e4e18241678341198a0334689842b248309ac3a8523f847a36266c4803ea47b475491e5199a21a18f43198723247e1f0c3e09199246f0f9c01f5199a46e48ec11e9199037a474a91fcd7d1c8e) (ReplayFast.packedGroup 6 0x122c6508a11141e246c5e189bd125e2ebc9048365102a034c30186590d3a1724740804b00ba0c2412a8870a1c32114426817306fe1bac3958be70fce29d43a68513241a089c1358e4d1b4204743018659148a28cc529882907a60b8492a81fe82e71c84237871d1c9a476202cc0c900b205cc87087050dd61c7438f84730d36470c51f51298b9a4032870c0c900b21c740b98705241a3d2e6138b1b94fe295c5328a4d8f661b0c811469b948a288c5288171146510ce3ac87d681770dfc02e83188173438435940598d3605cc06486eb0116293458d91291cb20d0421991fd0b6a016443485d90172025c05d917f22b2003a02cc5cd00b245e2219c0c901161bac0b9869b149a2c6c89484731cb210cc3828fa903a629fc7a591daa25312543e2920d08ea00ac72c922b068214649068e7d1f52084c01f824d248a21a47bf9183084539663828a3e96371cac526c69b02e60324375808b088e12dc25984710e4211bc8d8886b231e1abc35c867923b2471c0918cbf13ae02d419f80730656003c0f1803e947f291472c8a508d3705cc34d414f82ae053c300469b807633640814173819244a4562847302e61bac0458a3f0d362c6c3a68c3723f21a04301469b958a1a6c4338b1b0e9a30dc8fc8603149a1cec13582d30d46109a526c249249a0b348fd85b48d372b1458d874d186e47e4301869b0b6a499401f469b8d3a1a6c52651f9a356493c6d04a4781de180a51fc0c922522b1423981730e3e1bac90d91f9147e470c8e94a3fa436040c38f871d0e0a21b452687a50fd6291c9038a3e949b45d43a64a4782061e943a48a47147f180c32c8a3f14222f0c4de8f0314ad291e1e2811d01ea3684007925b010228fc50b8889148a288c5438a7314a63b5450c4a3f949a32845238cc9147d486e33d8603248e051c3f387e90d6944a606481730e3a483490d874b0ea21f040819128a40f491c0758749240d45ae7ce8219084d3e3e03f9148958b13bc7c74239847228ee162827a82e728ec06486eb01162b14395860524a60d04239916b10d23e7421182c9059e00bc450817324bf3a0c01f516b8e56412c930916b001e449c89481a0a4a7494c56284470e0a497a7c6c4ef1f19497e52b8a731506158c3d58f00a4a721ac5628a3b01921bac045872b0c0a11cc82592610afe494c2d685cd24be1a7c01f92630bfa04b40178239058609ea92fc86b0c061ad408c8c6ea4a716d435c90e1017e01d405a832b224e003a928c33d06252b1651d80c90dd6111c25b84b308e21c842378ac52363470c8ec4ac5a362465c56251b190d61ae4357867b238e4762540c27107951816906847524361d2c3a8926300560024302803b0f9128ee54080c90dd6022c92991b10e560d0492f918324a228ec277874b164217fa928c03b007249443e486030e9a055c135829b0655494e54080c90dd6494c395925f2306412c9308a3b947645ae1a0803f03c239f4164809722d54986825867b24a2180a92fcaf71efe144c9225253950203248d8c72108de2bdc8ec504b89de19e42ff4a3b947644a40074a3b8e9a406c51d4a81878a46c406486eb24a62a0423a872b1efe4914093807b09de0f24135925f20952a062388a45150e29cc5328a8314a6208c1e987ab0c422a0462b4ac5948a2a1c5398a6514a607fc5628f90a4a70f148d8886b01921bac92984750e563dfc2d69245024e0204277857f197d494e1e286eb011612dc25992190d7219ec33c8123079232fc13589d7067e1d3405a901b065548f61b2813b01c548863ed825d0fa948761b58367051208d28f9c82324a5441e8838a989143047445051ab81de003a8c4c423084e0d346894e09a2ae06ca064d26123e603248c4803b020633642748eb9109a2ccc25b84b3108a21bc33d8e090c05462693091f30192462491e91ab109a2114910884b06fe1a7432c86791e160174922812709d23ae40178e4d097209c413a826b0e4e43fc80d821b065a48728d5d18924c247cc23d83c7005600b430391ab01f548f68c4926123e60324392923d08da490e422919b10dd015602a800ea47b47cc9214f7582d63dd28c4d26123e60324045918924ce19e466c8607247a11ec01f802b005a1c9c6628845109a21941e1833d22d148f691e869d1089499e93091f323121964064808b0e0a1c9439384b7247a11ec1e3802b0c0e33145218cf1108a21bc7d482dd10aa074c50889bd0df9181607d91290aa21812932d26309d230dc3a682392499498e3a5829f0ea1498606491e8a4bf08e4007925783ba06827e1c1b70341061e7e180cd069a061a928c0390f92491a924c0390f9148fe11c874ca36b03d400750df952e3cca73fc1c3062531be43586b5028e060a23bc54b19b10326064847723e648fc0648729096e11dc8f9905117ce21343f38e7f08da3a047268127078609ac87f44778192022c23b92490a3e2fa488691b521be0b4c8e98af718de1f9c19d842298df474c723800f18de09a43a6524988ee0324928810309d20f1c75c90df096e49243f5874924ba474c92b85b4a4bb05e47eb5257810601ec57b802f23c6003a924c0c924a2040c75c84b709d2437c1e392470c0649242da5251819248fc92852559c560d92929c38d06d530de894874c88ef032461b851f17d216bc88691b508ee437c259925524a6495c2fd874923a6))))) (q (q (q (ReplayFast.packedGroup 6 0x26b457187409f8716146034211846e084413d4e2d85260dd26cec26706e9361e2a1855110112b16382846508d64782512ca110d8627ee4de8bae8bfb040c5629263007d11e60938e2c84830904025808b08f227ec045804b048211e42fe92150116012c51284788bfb3ff42fe829493f727ec2898d2b93f617f414a837d047e09140178127001e496490b4a35a36228962fe837693f7181c1b8875088f309040258fd9047e180c07b85ff09de022c1ba8ad104ea003c6d48d9d007d0c7e4d78ec0848309048dc818b063e012c045870513f6196471986070206289451a81e70e4611e44268b3d1c820dc43f387ff14fa00fc2938a7f14a6294441283d507ae402489a4a7d83ba0a9a51aca25009627ec18f814f0e0a213432c844706fe0ea45198a7f144629e441281af1e1e1ecc51a4a2584820c7c2238705144a1c8c85b4a25863e053c02589fb1c66181c0788103237233c404584470e0a1ca46c383751a56271c11d91c7005e19e4236925314f2289453e8a0314fe29cc8808a649b0f111c68ec37f162127ee02591b9063e053c04585ff23fa132c11d837507620e945198a7f150e294c53c87b315cd090618f8725009646e40458fc31c66181c08180f104822134045804b063e46e43928fc31c66040c30380f104821f143938371232619e401f81dd1a3a40e2120c659088e46cc543912713f60dfc1ba823b048200bc01f846d1b0d449e4fe8b1d207b0b7442a4fc38e4e47f411d81df1f852c4653f8a87245629e218fc04b029e111c38286eb23720024893871f0e3a007c81e8feb109a0ec41d98da1241a181c1b881a10ba60c7c19491c5162140f637591b9224e1c74025808b0e0a40f471986070206480411d837504e20e9481c85430aa219e48d2520181e236848f0c659163540f68d9818b06a217fc8fe84cb19b2094411d903d0a4e0dd40e983a514fe294c52886c307ae0f5461787b3006e26ec48089cd04661d12893c04b23721bac0a7808b224e464c42683b123fa19e433d9038a24f1bac38291e10e42449c8fe86591c66181c078802f08e62c6a8fec5ff0c06144c8f6c0f1005d449e893903ca3c31c14395847108de4784719860701e200bc11d8375074a103a8f0c72b088e180c078802f04760dd41d2886b2432463a8dcd1b9009543de87b802ea2b331243d48d24a1ef0ec4426503d847606826c3c679231d2b9640f875915ca352251acfe12079084610882a6944b28d45124d1d842a0a9a5d3c8671b0d23164e68740892b08ec0174295848e0df20a7c04b01160a540a7851f0b5e4434109cff91a3a48a20a7c04b052a053c25b85ad04263ae480f849489630e8c83544958e5212540dc800e892b3dfc39442138dd611cc914414f852a16d403d800f00960a540458b9b201a16d4041807b118a12c424a85130bfe43dc689846d003a1ca4081851922b206e48fe8551029e084c5d3831304324802109c72907460c3c90082130655456625891e0918b0a54025808b0b6a231403d900d23da456475c8729003a48440818679001e47f60dc803f048207741658375061e086a8acc5b500f6020c8ac51ed918a01ec04191e18e4a45662368494918b01ec04184b188e612567fc802f06ea102e11d800e852b012c04582950a3e2fa45f58ff906ee03e48ac4295918a12dc2e9808b0096102c80f88c5096e11e437584b1092a003c8fe82950bfd3d2e18c80c506250a5633c869d0529125624a901f0e5647b400791fd23c123167a5804b23ce11e4045840b0e0a48149278723118948ae5a18a97182d23165cd8447203e11ec0078ffd005a00ac91588c517363ff492a886d052a00f48d3855121490a5601f91c71b3a0a544045255807600e43e591a6a4a729e4370923114ca2a1c3108a72a49f48140258b9b0116102c80f8447001e3ff48c752059e96012c5cd808b0816407c223870523da4814915d1b319e2068c53c86e1135a2c742ff8659240f46b442a52058096022c20591fd203e17fc33c9039001d47863e2824d23c147f607b867b0c0147868e381dd007d471e8f0803e9e97012c045840b0e0a471c38e8f4b23f3407c8f65039807e09040f181a0918b0e8c4629038a38f012c5cd86eb0116102c80f91590e5611d4684802b0a3246441bf91c719c247b67fe800ea38f21ac35786590cf246c416e91b310aa284450789bd13fe0fb45418d4914fd46c63a592630f914566375846f1ff20ddc07891a28817144c1e38ff90dd60dd41bb922901f22a2411d840a829f053c04e467f807a19fa870d24506293b1601d91ea9903498c5628c808c0b491418b40c9952e1b72025c0c90dd6012c302863d17d61c8438e91d90c6e147c7624e81911214e2302c04b0a3e182c06486eb0c0a1c7438f8beb0b5e18cc7408a44a16330bc53f4f019616301a740ca73150e3b9c9028a530cc628de85888f29453207441c46058096147c30580c9088e1c1454187ab0c0a2fac52b863314e6158c5398f0114ad181654187ab150e2914375872123b205cc8e18a5282e723cc5e78ca080b3207441c8a29144e300c51b404b8096032402c8845109a05cc382860514e629fc22387051d022f9c51f4e818f66295c38291ed150518164328a3e8097032402c8845109a05cc1bf870521c2079c38f860508e63934599886f148a295c5418a3314a620a43d582e107a6) (q (ReplayFast.packedGroup 6 0x9d41e6424d81f22a82120c6f707be072484641038e0a012c38f871d0c6a18e4081802e842309d41bc41038dee07244e3827501f747241ba408b987229fa02cc03f01ee1822025c05900960f1c081851f08f6101412686090c86002c30584470e0a022c07d803b042246c478c421180b2012c1e381030a3e11ec202824d0c12002c321808b01f600e4445860b04222ac413590f6842311ec00684470e0a33c4127923104222bf4726913f034646a2108ca4318b9022e02c804b078e040c28f8405049a182444591e71e52022c1d891af01ee090439387c50aa600fc16182108483016402583c70206147c202824d0c1203dc44583b123ce3ca40458241108d107e5118a7918d628ca120c7e704810d3e0e19190849b040c28f8059009611ec20290a50c720f1c304800b08fa12dc8f3860b088e093407d803b028e1adc1a78a7523610d3e3828cf121c61c1443391f6849b040c28f805900960f1c20290a50c7200bc8d7860b088e1c145338a86829f294c1cb8a328097053c0258103049a18dc23280590c160d3c8cb841e869f0164081824d0c6e053c02584650ba6147c375800d0882222c0058643080a182407d803b0072160c0a38cc501161c7c00f81e506562a54044834e952b39348d1458397ce2ccc39591b1059e3ef2259cb15005d12ae86588f2849b053c0258441080a18240058103023e03ec01d84650c1609348d88f88849b053c0258441080a18240058103023e03ec0a380590a3e00bc232800d0dd6182c0458705049a358454a8ab10f4a1fac135842708172a1c522817314a50936304811f01f600e428f802f0c16111c521824f147e0b4c13d8af718b909062058374829f09343758059080a040c28f808b029e222c3218637076239c443782410b0612ac2598d1d0f8a3c5c2328c3b1701160e90684750b0646bc21f87c50c12154c661c0f7007d053e081851f0116053c01780f11fe1053e12684050206022c66184ab096634743e2814f1e2f43f42a9414f8116040c1268cc308ca34740a7872100521bac202851f0e0a30ec54382a104822e0601f80f71702003a661c059020609343058447241a46bc66142c78d52109a126c6eb00b21014081851f0e3a483423a843f0c12047c07b802f049a0ec473887fd0fce102c89f424d80b21c7490681030a3e101423a8609023e00bc8d786eb0c16111c3828a87049a1e9416389bb164a487a163ca7f18e6295a126d1b300b2040c28f84050c12047c32b802f01ee10fc305808b0e0a0b1c126803f046e0a9c13d81d306fe20e450189bd216109362b9824c858f2004163915c9a531aec5d74059820618f4305808b088e1c1402c8d290e4a118c02591231e2d347687e91ae881708dc8ae4059820618f46948633221a16bc30584470e0a102c68e84630e5242dc2208a95156246bc3d282691efe465c02c4d1d820618f4694910d0116111c382804b2246389407c800f047634741ba5123a21a08fc891440b820618f46948633221a101404584470e0a102c22084630c121ca485b82d3156229d413591888817040c886851f0116012c88f837706ea03e420541cfa23e08fc68b81cf1f7d34a6081863d0c16022c382847108d6012c694912323662a1c1ba837f1072280c4de8a57236e29fa891d10d0ea243f62fd8e249f7f0b4c88f827a9a5311ac886851f047642d47f84cafa23e0de2652c97d189931ee639848b195d10160818fbf21fa31ec30584470e0a101478c441f94e629945418ca514ad10166948465020631ec28f808b0e0a45ac51f8c7b21fa040c89186370cfe022c28f8d29001a45ac12786eb11162ccc5f2827b059e107c202516b8bf23fc287ec1032246190c4458fbf18f634a42fc851f0c16022c00584470e0a45ac6788e251486299462e8a792466393487e516b8e0a11945f38e25147d448e0818fbf18f634a432c860b088e1c14543912314cf29e49188a66a2471c142328b1a9f7f31ec081863d1a52118c23592249b8337045014c7b9a52003408185f70a3e2ac47c69263149e00fc63d8fbf21ea00a41358657236243de53a88469f7f08fc017812b1ae131ee08185f71f1a46c469481030bee498c7c6803f0c7a2ac4886826904ce09ac11f846308d616bc0a68a950f4a1964305808b14ea1ca42138f7f00b32a1c40e8c7b00b134a608185f90a3e022c7f8804a970308ec1be4a4f8cf219ec01f4a499492293a562c3a31a5128ee13883748483447c51d802e8207090422081030bfd11a689186b082070904220800b08d22b1430381031f7e2132562c2410882181c234800b170204642fe81030116111c56291a521ee21ac39284b70966118c35c918ea1ef002c5c081191f7e1c9c87b886922d543de33c803f059243da8d2c08b048211a422081030bfa181c0058fbf17020464562921323723e748d28723244d46e643386790bbe109a8d2c72922370b5487bc341084128b68118a64943f28b40d78a1e851729fc53c8a830eae0a2a588c84d08ce446a234c2410882181c0788b1108d217f438290f708c2119c678865914fe295c8fa8a64a1ef0904220860701e243dc588446988d243da145ca7f14f22a0c1458a76a2030e9451dc23714752c4612084410bfa111c382910106fe2b14588512783c20a9a880c08b06ea089c5628cf12366111c3828a8714fe29e45a1875f0f66) (ReplayFast.packedGroup 6 0x16c0468321062a122c2c283b70256171452986031786196450881fe99ff020c81941eb81f6475c161877f0e3a1c7c3e6869b0e0a2a1c0f58a5695ab2ac400749eb915225e455341eb94662914170838d14461cb4366817118de246c4de848b15aa27ac5198a4505c20e3442b8701141e07ac4ff892f0612466476d8d3d022632e62878fd495ab246c56a8b0098df24c4508836510ae089c65c4137828204da58dc05f1c21067e0cf8f6095a70e34170836493d71e944f54137826e02c2553c4a5094e14142b4455f8cee217a161ca870abe03ec6cc871d0d361c1453f8a57148a1ecc3618a5118e626ec4df89ff139a284c42a8f9f0cb2465c1aa8a45145234f430587550a1e1d9c6f1862b14ca2cd42dc85ff00f60b0a1aac38f07220d5471c8de2946b0f3c67f469b8dce012a2afc70501f61c7c38e869a81f71c1408187550dd228d407d87891cda03c45538a9d0abe1c845418a871446294c0a782b91e09157e0788a9d154e04043aa8a83150e295c5198a53029e1eac40e8d931e0a28144fe82b70562279458e87d51f623e7c2af4aa781e23fe4538840e9493447c207c60707db1d1c1bd40fb946a040c37487550e0a03ec1f68721081e00ac28b85230a3a29fc5118a4906762ea2524ca8314a60ae48ac8659232e2b4c300440f8f423fe47fd826d063a0dd21f6d1b30eaa1cac89e92510a2e148c1bf85ff0cb240f45088a0f137a27fc41b83ec856b0b7442b40fb946a46cc08186e70eaa1c1420780fb0e420f7c51787a1005613ec28b8523203e3e245418a8714fe288c5198a650b0a17fc32c8f1d22b244d46f38a11141e0ad40ea82e5137a27fc0458c95091e18ac5564a2f874a2a9a07dca3502061c1407d87a10a2e148c7de85fe881f46cc51a81030eaa1c14207872101f61e8428b85230bfe196481e8a11141e26f44ff83ed14922a7c51740fb84da09e407d440f8e0a103a569c86b0d5e17446374a3582061b9c3bf871d0f2a28d45cb4a9da23e2e2251ac705146a19640788a9d23920dda54ecfed024e16e458d4a358e0a472451a4a95a21a180a51ac0f10c0603c45694a319a86300a0fed21715a1040e025810303fa1bdc4408a31146a2f4454a888b1dd60ecc01784e923f12a5613a90db1a3a3baa51ac71f0fce271c3a64a3194622112516c4cb0e8907f654a82dd0206012c38286f714fe1b0c51a87210376071452b888b108a464c42683b3005e07f40078ad122ca19645164a358206012c37b8881152a1f143958a352326222c13a81bf1ce22a744374a359102271c31b8845109a21941d983b105be00bc0e58575033614942708a35211b0fac8ee41fd9f8a139435081fc953b271c0e5827520562a740aa8f8d87c60f8401f4a9582063fac38e870514fe295c3d98825232e2a5251ac37d054e330a440cb9b0392222a127c5fb06f505560e582752119040e0258103049e22040aa8f8d19c228d2695cff906ed33868ea922291033ff4123888109d213bc3a681bf005e1f2407891d5052905565e88155001d28d67c691b109e217dc2748d2b1469055607c8d7d15a2182486d91d509d213bc0178155007d2f4627884450e96153c8d848819ffa091c0d084ef0e9a0a8c3e442a197a2215a127c2a102060b748d9835100961c142ed86f7038e093c32c903d1422283c50989bd139a27945118a83150e29fc0458ebb0eb21b0c8ac873f0e821f54579852909fa10d4440424f8542012c37b81c1039246cc081870515062a1c53f8759150e33840078fc519c2003c305824f0bf620d42228a0308fe26f40455033a21a16e2670c0f9049e2b42150c2a10e42040c6708fbda366196481e8a11137a295c5418ee114fd338615087210206012c7de86f703763384568800f1f8b180c2ff80f109ca00ba670d10d14b233827dec2a10096071437b4f178c1640ca6bec0f915a238941bb8609221a296409585150cad0a8638281031afa3c5c38281030542072c0c589c705ba46cc1a8837506fe288c5418a8714fe35243ac86c3140627f46838ae5137a2c7415a82af0466022c81e885711f6221a7c4d10d0b723f142d84f2994b20842150c9c704ea2a1c1508f2187be0dd254eca9d001d3c5e02586f69ac327fc6a4430d8d5e106c35842118d6a12ec35941038206317461d871f0096358401f80f702b2055c14a81e504220ddc18686f68423056437b89c70422072a186c30d065536261a491709ac3040c62e8c3b0e3e012c01f80f71b121bdc0e481c10c061824875910d09d213c47f88657001e05560aa8d609b1330ec62e803f01ee180c30484e90dee271c6c4802f02560dea6c4c27506f53586094805a995b29647ec4c5d8f863c8252cc63514b130ee27787c10e952e06776837c962b0f7c8b64103820619648d9871d0e0a295c53f87b3152b32b46394a4d8c6616c2081c1030e3a2932533c5b10b7202042ec4a4d8e0a2a1c52b8a7f14e61ecc512ca2519911bae3df889e88fb072437b41038206012c3198b3515a217fc2d885b90b9a3bb4161c6f7039207041618a8882071c74382810308f9160e3d98cb088fb299452b8a7f232e2932127c6090a2a3fe4120cd8906ed040e081871d0e3e012c1278ba70af2447c12091ed0c05101639d802e849f040c38e871f00961c1456886f70bfe180c078824f0392070401782c389ca003a127c9c701f6))) (q (q (ReplayFast.packedGroup 6 0x26ac54b9042a17726bc49789ab11362aec4808a99027a0da485d8366998729141c3872d103a1aec38285db145205cc50189fd0a761efc4d88e810cee161454c891312c60ba417384dd10ea395422988d695633fe45588ad1206a17fc00784ef048e3174661837a9563296411f8ab120560dec00785fb1ff944f68868fd8a25b08f48f14a4981e22922895d10d19fe020c8e5512399fe00ba5d1c78309d215dc236863b0a4907ae301903503d616e492391cc849f0f3c83a41838cb23fe40c1903515a22e8c7ec4183a21a08fc127874e828f172c3198b351fbe11a482590350fe21f9c4338119028e012c0c18c3721fb16cc03ac075001d414e88e9052a1ef1e0427485770c821492875c68d0d163e2c44f89730ace116c28486dca1c715dc29250e1a0ea35a48c550db9c9a2132865ceff1bc542de4b985669a73447c69c50b1a34e2024149874ea14b35b4202507b9ff241d61bb837501e23e5a82dc78300963d82827ce811575410e3ba83991a7940ce40e86670cd22a6455d8627073620e2810c1d70f7e41727e6c50f0db93ef62bd88671e521e1439d4f29805e05fc7944f97847e00ba7b0c78309d218d42924f5d91163f627a8c63710c2414278ec4e90a493c5e1cf90429e0f18943b98834949b172c5264c678e0a111c633804a9dfb09a483d4ee9a08a3e5a740c45b0ee61b72738c63710c244b272cc5331e8528e64128855141e27344ff8a11136242f48148b43182e2ba4285825f022a14c451c8f429c7326bc4ff905a91ab258c47d88d49ac3172c3198f5d0b6134364338ce983022f7264ac3a9109d30266048306982318f42dc884d00ba40825f2c1470232060a46ac8d50006136439f87450ec637b2513c42f1443255422e4a1f90ce27de3198fde91d71d7c4d789ff139a28848148ccb182e287c1bf87410b32089c4b782f506b23c84513483b939a27fc6658f1715d11a6e59a857b0b9618cc7ef84690fe2051c08c804b0306130405e85b28a73283c8958d6083d701ec2dc410391d627da02dc05b0d3607ac08185390f0e1bdc5418a450f5620ec39081bb038a295c87a888b09d23bac8cd802f14a6049c08e8ca10b72180c5088a650cb229465e18fc290772914511883b10962944773483b948a2a0c3c38a53107632841e988eb142e3a045194a51877227de0e4888b1dd523ae13a87870382393427490f48a73040c0f5805b0e0a176c52182dd1506291453f86c30a720fbc5f2886514e623ac0f3872114ae158c4fb8a11141e284c4de89cd13ca022c6178efd0fb64884242848905020aec48488e712c2076c26c82310e8927de5f288651486465c81e48eb80b614e44fb81eb0206476229cca7f020629140f58a8305ba290c3828a5307a632845088a0f1426285c4de892f13ca22240458c2f0a7228cc475872114a123ae5298a8300b61a6c382872b14460ae43eb87db0eaa155441d837f1c9a0fec1ff86410a4a0cb419a815d108a139437b8a1910de070418885d11a86032a29cc70505c2480c1c0853906ca288c143819304561c840ed8a5711d63bf424480d493ef0cec1dc83130dd20724445884c90772134738863710dd040e02d810314d60ecc32180f106f60ddc14e83eb24bd0b0e4e88a1283d7016c34d8791020607ac16186f70392070444590f51dd613a472642c380b61e440818be70e3a39620f5c05b033e1e44081871f23a5067e3c88637160d03ee31586291125016e34d883b00b603ec19e8d9881f7016c3908a5703d62a0c3d580fb148a2a1c8eb869b0e0a28cc0cf848b058628445078bc3137a27fc4978baf0e021b1c0e989f7079e0cac0468d628587016c3908a570d3607ac54380fb148a2a0c3d5883b1466122c0f391d70e0a215c6508b3f1f3e0f6c76c8899006e24a448682c3071a0b843d58d3d1e0a280c15d891b178626f412d8b0106123434052833885871d543b8876f0dee2aec0dd81c502023ba487a419f865a0d045298ca10586283a02dc0fb148a2a1c0f58a8314461124519819f142e222402d832d0676294c1c38ce880b7067c50b888903d603ec52284491466288c41d8a830d3630445e886f70392070487a800f09d200bc03b80ef062a016c1bf83b7012e294c50c82b907a60cd41fd419f907607ac07d8a45089228cc54187ab23ae1a6c42b8ca110aa0f3c5298659232e0cec6088bd10dee067c0e481c10656296483a800e907707ac54187ab150e03ec8eb8a7f0d861d6464a872114ae38e40e3833d1efe0c4c1bf8ee1137627fc4e6883b0e7e182c26592449c73295c53f8a831912476a6a4c9bd1dc132560f58a8701f6475c52284491466288c3958a8314fe1d6436187ab0e0a38e4529833b1e0e283c4ff89cd192a352439f860b06fe132c8704f0789362a0c53f87590d861eac81e8857167e422c7cf91970cee3c1c4548a6512f216141aa89bb13c23aec04587d51caa3d4417486291a8d0d564ff89cd06aa352271cc38722a527de5228a871506476c51991991df61cb479991bd15a6143c3aa8109044e1d343a8889b09de24044fb4a918b9e2a426ccc1c718b61bda6a1c097001d30463748c109a3b1b1437d452d8a5a14dc4f189bd1871067e7b0819f03c63f32161cb6b13fe3ccc8278b0083d70b0c3bf871d01f61a6c0f586f70392070487a84e909e200bc67f8a6514ae291400780ef00ee) (ReplayFast.packedGroup 6 0x288c53c89dd143f2f9c52949dd94fe1ecc6508a111236277450f8a32883f23ac53f87b3104a060c0258a2300b629e4394841f0c7a2cf45cd8a4d1466465c0d78f0f10aa2cec608441f91d629fc3d988250306288c02d87290e0a28e489a885503ae07545088a151362246c4de89a90116107c43183a9109e222c169917a883f299453c8c191446126c3e68a531fd629cc56c8a33083e06bc78787c708a63f3c56a88930b3e302256cca7314ca2e6c305888b04a22b567e7868b157614ac4ba8ce09473060c7f59196943f39c48cb48eb83062f9c02d8729030623ac02590f7144629e45298a1f148a36e40ff8a33142a39c472690db108e26a4539860b11161f9c7238a391563319450c4a39867e0c54189807304d22b5250fc05b0e52060c02590f7143e43840ac83e92175287e0c1805b0e52012c87b8ad921c123ae7a891968307288c02d8a790e521c142ed8a870306221c32c824f0d360fbc29b8a4511aa287c77348d58cb235848cb45378bb6221c32c8a7f0f661aec1a8883b0a6d1a6e2ed8705110e196453f87b3107626ec045919708fe1a6a443ca7f0f66207451c885518be022a127ca6500b629e45438a7f0ebe288c382824f14a6235452288871466437c636488794fe1d7c3d9881d0d76176c19d8e391376283c04591811d763e6c4438dc50286258c72a82e918d2245422d8e59139e2ba246aca53144629fc3d9881d0d760d4429b88eb067638e229bca7f1376283c04591811f3614dc7c0424f80b629e45438a7f0ebe1ecc8608a45049e31b42b8ca971b25093e02d87050bb60d4453c8a7f0f662a1c89f881d0d7619d433b8585049e0f5454c88fb0ae208cc75d81971ede26ea2b8c75f0e8244544e7839b1362413a127ca7f0f662a1c40e8a790d762e547cd845b1422283c4de8915139a30bc8c08ebb11aa2a620e7c47f0115060e543881d00b6012c5118a790e52060c51981af039e2ac42b88ba3148a3b9c1c682e10b9618cc12785b31422017448d8308974715c402d8729039e2e8c88f83df20e915c602d87290306288c53c8a33039e2ac40258a531b7229147448f290cfe15c4340815901ee35c4712910d079a049c2dc457190da13bc3e085711b0e1d3c13391a69e532b646be8f070f821f0c01f80f71c4a2a52783cda922c6003a56cc3eb07d200fc27787c115b21d3a744c04b14992ac632c8147232d073e0c18a33150e207402d8a790d76288c394849b0f9a1c1453281cf156229cc310916b22ba3a244bf8bc3137a40842c290c71cd2170473d8b7510b204fc72a4e89903a269c5018a111abe2e7442a802715761efc4bc8b699532159c7c5868e9563060c02d8729039e2ac45328a33150e207453c86bb14461c142c2824f142226c44d58e8116d1093e42c824f02e229125b4ca3314f21aec5088a0f13622dd448a89ff083e0b9478b8e88849f15ec82d911f049e2162558c05b144629e451981af150e1c14542ca53029e3c3c89f8a65150e207435d8585150a207435d8ab114222e745484ab192363f845ba89150616114c1728aae839f465c32c8a33150e20745118a790af6416c55888671f7a3ca43d287c10f86073c01f8a4502f20e340b882110c162da20e7cf8d039d2ac65328a33150e207435d870514a6053c78786750cee16145588a858c523a0454b8a84956344fc0d7881d0d762a4448d89bd1fc22454185902108a60b94034910695232074501810f144f0f547744183950e207402d804b14f21aec511872909361f343828ab117462a445268a1914e6060c5228a271f3a28445078a15136226f44ff89a91356408477f90b11e0e30fe0138abb12f230fa858c7bd09221bea61fca990ace30fa7ceca23150e286453991d114a62bdc40e8859079e0cec6d18f9d062a06140a491cf007207941954a27949a465a0c1cba3103a1aec83d83cf030621645088a15142e26c45e189a9111226ac51390b114a5289e5268a73152228642cb849b066a05ac1fe839b0d1a3bc44198027144e1b720c1cba320f6060c748c7c10f860fac01f4ab1950e016c53c8a230e521c145328ab11d224624522918b14e6457440e849b0f9a431c5ce86bb14e645ac310881d10aa21643df90cb1406281c4d889a921d5462e02d8a790e522ac47489196a2bb26ac3ba915ca3130e8c8588aa106ea03dc12290bb987600fa858cc3b1f193a462bd88671d2219ec33c803f0f8647c2748c57b20b62bdc4338f291f7a0b4c3e087c3007e05e46164ab194ca1cb4543881d0d76288c38285db14a644fc85d8ab1148a42cc0ff8a370ee62844507862b137a009c44b896b1d22137429887bd0df53a4635d858512de0ba4173887908a6123c46b4ab194462a1c529913f103a1aec24d87cd0e0a2ac4539862122d6462483d802d09d215dc85887a50f821f0c42a803f141e03dc4ff8e90a16321b485851898c4220741e788591422283c50a89bd13fe26a48109045004e2aec4bc8ce10a4e4232670ca990ace058c3474ab18af6416c83d8ab10cf2338285dd0bb0aee416c8cb516d9ffa42d285dca8714ca42ec8cb5095950e207483d90950f4a1efc54c8abb020200bc32b8e47245945ae3b98e8122bb2a5c83250bb8cb244fc396881d0e0a2ac452283d3070e330c31586291576454c5088a0f137a408433a90baa2a70f4c40e8b5d10ae1efc33b8a98a27f)) (q (ReplayFast.packedGroup 6 0x1aec52287050e46295c40e8cbd135e27fc7408b390fe6207442c81ff079e432c529824f14e50936543872314ae093441dc9891f850936382872314ae207435d8cbd08b226bc4ff8afb1d021b741308755049a1fce5288a10849b207442a88590f4a1efc1e78ee91e0e093452946eb835248722b8c2f90b49093e11c824e883f2ce4865424f85aa0d1c4338af7084508e62bc905a8177016c0a387230e0a29e405d823914fd090e3e38a97162d08e63d98a8714ae20ec4dd8c728193070c92840bb950e207432c814701760324519824f148a0b8411c910d152a40d42ff80d309d213bc01780eb01de00fc00787c30596090c53e8a39079e1d5476e423980b6196411c424f8cb244f43c28f28819302ec32c81470e46016c064910d206a17fc90884e9224503260a386590176032402d82398f0a15c48cb40f58c4a1dcc66340c9830644f205dca87103a016c53c86bb028e1c8c52b870514ca116405d80f5146608e458b8775019108e652282e1103a1aec11c8a03136225fc48a8c2b15f6162c2c481a910f2225c31580691c9d08e652282e1071a116435d8a290c1618a411c86e1135a26dc48989210b360c2211ccf17112623e4170838d0e5a1aec32c81a91c4224544988e51243903d605d8a4514ca2a1c0a3872314ae016c53c865903ce1c142ed82ed047229cc3f985db0e0a051c0f3805b14f21c8c52b8a8714ca02ec52282ed047229cc32c80f513ee093a11cc4590d7645ac3108c970eea107c3758a0313fa26c44bf89bd125a08e220fc4590d76284450789b112fe26f4497823995f608e42d0424f8096296412740f581762a1c8cb825105da29140a3872314ae016c53c8a6508b2207435d865903ce1c142ed80f5140627f44d8897f137a24b46158afb0472168448a862b05ce382211cc81d1e2216240c6818f20ba214c29d9139027a2b5207ac2d104a20bb4522872314ae299422c881d03ce1c1446a90350472294c07a903b208a003c3b9889b0316391c47287a50366477c65040bb94ca2a1c0a3872314ae016c53c86590e0a02ec5198ba314e6107c3f9c7f10fe61e1456c8d6c883f107c6564ba388b21aec333866922d6188464b8ba30eea280c4d8897f21512e8e40e86bb162e3c5c449889f0f7e29244dd8a0f172b41741468856949311644d78b252151107e02c8a33028e1c8c52b805b14f2116440e86bb0e0a0944168823d074a294c20f8c03140626c44bf8c2b2151291e2d485a100d2306a20fc0590c1618845688a73001e391c51c87e70fd203dc35a814b1c4902ee5328a87028e1c8c52b805b14f219640c180bb0eaa325c6568a728177051c3918a5700b629e45328459150e207435d86590e0a107c539916b0c42325c3ba8b951422283c4d8897f13fe2bec2d48839034602ea0c1c78503051bae40e86670cd23bfc86588930dd6215a11ec23f205608f4007424f849e00bc5248a47001d2e5632c8059083e29cc3338669212a13a48b6860891ab182c62b88f311aa294a5b4c3ab1cfd2cee28b85fe96731dd41c78d3c907719643d9883a95b3296435a81190c052b5640c858b1e2206340c7905d10a61efc1b683651132041c74b4a85962e224a524d0e9147330ec4eec9dd007d27de006915493bb1f0c61b48d590ce1f7c59c47f589e211146258d9a8ae300b43198b35206a486c8f590fa847b06dc11e827a8473070c0168af70ae208e46c540f58c06412c07a803f222648fa3efc1790d52444c8dd469b869a0604215457190ce05e459c4537825200ba02cc4f11876317402c448da1b200ba20fc1831959093e2bc8f6083070eac168823f038609ea0a3c05b14f2288c0c187550fe2051c3c087990f2e29fc44588250f66093c42a8a11136231b45198e4d1091093e0a381830f32222c3c087f100b63f9c4ee414783061fc402d8a790e521c142ed8a87083e29140a388870cb2093c4fb88d51dcd051e20f8a45150e016c0c187df0fea1fc43aa8a2314f21ca424d87cd0e0a1e146b687830202051c8598a530a6e29cc773848d02ba15c48958a648ae3207435d90650c4245ac8ae89fd140e2aec58e89a912ea1a3c5ce85668a6f29148598a53144629640bf8fd70ba228642468a33071a4052246c3b71859051e0808a4514461964246912b028e3b9a246ca8714ca465c32c8a451f7a294c89f903b198627f43148b1d1576454a20fca8700b6288c53c87290e0a176c20f8887049e1a6c1f78536883f2a1c0c187551446016c53c87290f9a1e146b68783083e44348958a33149231b42b88a52883f016c3948a7914462a1c20f8101103a1d5435d849b0e0a29942468a7320ca18848b5915d140627f45038abb137a2c744d4897520422e745b448eb826a1a3a246c05b14f2288c543841f01e21c1452c840f149228cc0d78a85150d103e7fc840e883f03c408087550d761c1432c8a9514ca32b453986670cd241948b5915d14062aec4de90211531060e511805b0e521c14025818311d629fc41287b3083e29144ee8855142e2224246863d167a21342d88a53149a0dfc2e78a7314320cd4297448d94fe20943d98855142226f404589b1144644d40ea81d7148a29e424d8a651832287c53288250f66215450a89a9142225fc50987cd1b7206b45198e7114e63f3c449887f112e38844588de705d221e4229848d0b4a30fc03549dd948a) (ReplayFast.packedGroup 6 0xdce024806c86df218c427842b02f62e1a180c5cf2019093e710916f10e5093607886070a9208d211cc1591c7908d67c6837683fb0a741bb41dd85c2244a0a3c2771fe904ce02e8c4081f3447c1f08426814f26bc5b58e2712dd01660048086809f016c38281470e4601646788a5714fe1ecc07c804f014e2cf431e8059028e1c8c02d87050bfe297c75c87f1147e18f430185b900ae21342d885ff173603dc1d8911d06de3bb47e284e122ce0314007803f03ba0caa053c05914fe1ecc0a3872314ae016c6788705014e03e632c80a313f62842053c70500b6051c391804f00b204cc52b8a7914ca116453f882519e2079c0fe8a4501f229cc10c8a11141e26c44de8c1915f629dc0458c2f031a1d8c24280a703663c4446f8e7312dd086641287b3232e215207cca5714ca116453f882510c239c451982e10432284450789b1137a24bc07c8a7701161d542448ed91ca508663d98ca1143d07f6382805b028e1c8c02780590266295c53c8a6508b229fc41287b319e20d440fe8a73232e028c89a8a11141e26c44bf89cd18322bec53b818d0eaa1d8c5cd8a330bfe291c265862321aa1d120fecfeb009d04ce5328a5714f2182c31b80efa32e2b1a053c2e10352292460e896e8147209468c4059809e051c391805b0e0a1e0402580a314f2295c35d805901de291441480a7026628445078a17137a24bc4448219146607f45328b3d109a294c67188450b720f4c90187e710c2049c0698a73005e1fd465a8e47001e286402a909c84331e0402590db1fca1ff478e41fd85c207ae2c28914826703bc0f540a78c7a04cc5324059828e1c8c52b805b14f2028c0278781014e299402c8a45105204cc0f58a0f125e180c2ff80d309d2436c8288a3310c6294c1e9920283d729140ff8a1e8267182c563405980b23d72077c781009603bc829802b005a3c743f4918681df222c2fb91ae8147016c53c804f0cb21e040a380a3206a180c2ff84e909de41443f39247147200fc00780ef247e00ba051c72314ae19640538a6508b2079c38285db0c161904445863704a229cc333866900b2291409981eb079e0f4c0518a5283d720a435d88571422283c4d8897f137a24bc37085a90b42417402488190b122b540c6887b060201a44678be0826719644458059148a20a40538a650e46295c31b8a730cd2199c12886410c161aec22c872d1062079c3e6870510a61efc44c88a9006e2a6446788b113b6240448682bd17ce294c0998931126626c44bf89a90dc21b742d485a10ef201246e2802320be06a40b5806a8267016452282510e46295c0538a6508b21cb438285db017628cc170838101f20d944a0823500020e0490183ff02d2038a07cc9af12de3cdc37040bb9c9a032202cc2d10f0201641d8823c814f1e04025863d0c0617fc4269035108a16e427487e71512491c1d891ea81472ccc1a08bd8809f016c38285db0176013c53c8887150d013e05d805b028e1c8c382824d14f2295c54386bb103a32f40518a73014e2914245804f0266284450789b1178626f44ff892f01f2319c6158f030b8e2ce477f8a670f7e2aec5198a99027246f2099c48b103a1aec65e885903fe0f3c07c8a53131226ec53e85c6809f122c305910d04a2013c5088a0f142a2f0c4de89ff13523c0c2e38a290d1a1efc0998fdc809f122c40e86bb197a215442c8f3d0f7e03e444c8989134a22ec2ae868d009e059c6f140f9935e27fc615841e814f028c5398705028e1c8c52b80bb150e207402d8a790d7632f412680a71422283c4d88bc3137a27fc6338c2b0d5a03e45338f03180e120c51987bf0b22357c58b8897112621e444f818b025e003c0fe867f15a103e6305910d10721e14168837f0479029e0518a87103a093405d81470e46016c42a88590f4a0f3c05380f91afa389433f910d03fa103c0ab909d0bb216c2053cda91e0e003c3c28d6d09e2443471d40a38e0a051c3918a5701762a1c40e805b14f21aec12685970bb61a1411c848b014629140538a11141e26c448d8bc3137a27fc4978c6718562df45d781d30f4a2ce40f58c070b8e28cc8cc8819011a39dc6aa8109065a2e941e7832a814f215442c81ff0f4a0f3c5288a528147051c3918a5700b609342458633209608e438280bb14f21aec207824f014628445e189bd16fa2ebc35681d30f4a171c046908d1b5216c4195800f043235f480f8cfd0e8e47ea051ca33091618cc3428a87103a1aec65e81e70f9a215442c87a50f7e0f3c2d885cd06e62864529814f06620f5c44c88a9006e26744bc890d11aa25044ac8989154e301c2e380a70146206483987751ea923563428a87103a165c2ed89af13fe30ac6018d930c5a1d540808f2911aa00ba53ecb7d011a074c7d441eb8c6616c42dc80831ada00bc0f588d585a247ea356c4f10fea03c431f8606881f012c75c8e3b1ad9093e0c1824e86e70b54433911f084e1ab40bf90a4849f443483d848d005e0dcc67f840f0095093639680bb00b6051c39187050bb629e452b8a8714ca1aec40e8cbd049a28cc127898911a929461a082d50e4608e44338429084605fc0bc8181005e429400e82750ae6086c0f0803e91ab299441dcfc314ad093e22c86bb135e27fc57d8e81162e3c5c0d48893112e258471084dd12de0b9443c8485120909365438a650e46295c126883b14ca)))) (q (q (ReplayFast.packedGroup 6 0x126c4378a53108a02b60b583310f56182c31e8a6500ce093445f89a51376278450780ad01661a3467c87d71cae050400b828119f5093619889af164a2dac6a78af9181a39ec7d688191c7d08f653f8757104a1eac35d8637149a299411e8865109e2ccc1d485750a4a291426582e11ffe273c4e889cd136224547248a1313c22be42c58b3f10aa215c3ea81a910ea1cf211eca531432293453280670c6e1a1453f87570d7620c42ed808b8b0a2a54559845301161614412913522b2379c14082e305ca3052045c3950b0a0cc453f88250f56196433b85ff09963ffc4e789d312fe246c4de8b751112042c885808b149e33e203cc04f15061eac35d80bb146616a402d872703ce1c1403c8a73047a1d54551878f020212346e4824d148a20a48cb8a3910aa16442c78a11142626c44f28af91c5e2aaa126c643049a3f6225cc6bb097112365198a8310de294c2468a7d1489123655186431582212211ec0790b52013c025848d047a18f42dc9193233613a492244b995f23eb436e423d847a12342d4804f10a6287c599448d80f2013c54180bb0b52016c39381e710de294c3f4837f11aa10da11ec07914ca012c0278a830f561aec05d8a330b52016c393848d047a29148cb85851471123603c804f150602ec2d4805b0e4e079c4378a530fd216241bf843680f3013c54187ab017628cc10885a900b61c943f8875515462b442e58f0b149a212c77680790972118c5298b35001e123432c8ca110ba29141e7829495a32a8c08087550d0a286441887050bb6299454a884b14a52a5603386bb0b0a2acc22d87ab152a26244dd89e1207e33e43eb8281056e2a9e44990b1113d2a561988067164a2dac6078fa50c5d29f61c084368fe316a431b804f150602ec02d872703ce1c9402587f1109a212c1bf911d086e294a528c5cb1e1629347769178949f0a3472a4a1f89d232022c4c641223a211a108c5a900b6013c39287270e0a00642c4834d04222a0c50f8a7f232e29263ab8825207a44d48ac8a1103a60aa44d890370435287e0278a830f561aec05d8a3300b61c9c39285a90b1208448cb8a1f0f1a2a8c52485cf14ca161451c8a4501e22a72524c5890b5202ec51986bb143e2a8c0bd86430f1e1d5402d804f0e4e1c94108919715061eac1a680190e0a123406880cf10aa017403f8811105229946588a45156611fc7ec84470982150c51fc1570d01287e02d804f0e4e1c942d48211232e2a0c3d580190e0a012c50f85cf14ca161451c8a45232608f61d4888b059e2f4411e4a1fa32e2a0c3d58a1f0b6229942c29193147b291451cc8290c0a377250fd19715061eac539860b0c7a19044458a650b0a32c423f84c10aaa429c2c08faf0a8a26943a78605047e29124fdc22715d5214e42685a88c0b20a451e4211869a18dc4328181042219e433d917f007d162605d805b009e1c943828605150628cc5298a7f104a1d5c2c48a7310a6173c5329197051640f42c28a11142a379c4d889a905ca2be47e78fac90a716240278a830c0a29fc3ab82dd00b61c943938019091a08622c4c04f1506181453f875714a60b7402d87250e4e006405d85a90e0a18dc2e8848d1942028c7cd8a450cb20f3c1a289fb06ea44742ba85891082012c2928853098127ee412822705b634bc575821b139e074c4cfc9bd185d1236382848c910f077c10d4605817616a402d804f0e4e079c3928a831466294c302837f110e21bc21b8ac111a910de3d586bb1466291441483d305c232845088a0f137a24544978cf9132610dc904836500a6064c1438c1491ab44743208844910f00642e88887154605f4093834501a1221e31b87ab0d76012c3f88a4d223a2994522882905c232843fac1eb142118160278a530b52181443787e91546190c42447e9908e16a2302c04f15061eac02d87250e4e00642d487050c6e1744302875515461e3c3f48a45194212365088a13136226f44f2848c8fd303c47ec86790cf600fc122837a8c0b16a431b884c891b1f542aa87050d761eac6338b70842f2a8c42641cf90520f4c1c082e118dd02ee2d4805b009e1c9c38280bb07720d1c4cf884d143e0d1c1dc848d062502ee02785a900b61c9c38287e901760cf40e7886f109221141d78e4d0782145c4fd8604839f016c02787270e0a2a0c3f4833d0b5202ec53f8757104a294c3d586bb039e0ebc5228ca11422283c4d889cd0dbe1cfc0d184cb0c09073e02d804f0e4e4944027805b0b52213467a8849150629fc3ab87250e4e1c140e18217039e00bc34e8b3a8177190405d888a8fd3294c0278a830f561aec2d4805b0e4a1c9c38287e910de18dc3fa802b110e436c5228755194228444d886df0346235250fccf5062627ee53f88250eaa1aec0d181c30dbe00bc4d68517163a309c81e41cf8d76068c0e186df005e26b42ba852115fe073c260448d868e06e45ed83b9109a1e34551878f091a01dc92284f1001d12360788d750919267e320888b0386470a46ac3c124a1221e31b802b005243842468fd9053a293a429c4e109ca12623fac6371546012c3fa884c8ffb17441a5807d02fa35e23fac6371fca393442087f18aea3c723f4d0f31fc91de617c86e08d5b39fc017462f804e267c31745f7848e0682090c12102460c522d4c05b009e47a22c4c6350aea1aba2aeccd51089103e1a083df0655) (q (ReplayFast.packedGroup 6 0x246c24c89f700d218ac2d149f787020b846e1862902e639ec51b87bf0cee39ba24cc77f148a013c0b681cf123629945b88a1918760b8417682511c0e27dc51184990ab635fe2e8857b1afd370e449889710e6238c030830506120cbc0da488b9116294a65ac8cf1d85222e5438a450702208c532858505c2244c4fe88370eaa245417683d318de370a0b6ca65148a013c1768e670d761b0c53c8a7f196a0fbc788816d10621e1c67d8e971dce1bbc23781c51116466a0b6ca830d8629fc35d8a790d8e1b144078a73150e0e3431088391e16280c5038e6d12fe26a40808f911cf621cc46c894f02da14142b1845e9e230fbc5f386bb14f21b0c53f877f14e62a1c785c621071a1b1c36286bb101e0b842c2883917de280c503897f13523e447838e7b088e21cc37988d9129e068c0b6850517c2117a733ca65148a399c65a4b8f8aee2e3a783c0690c46168a733c5851cce465c774c7ab14713b763b681b115f1399e5398585161a399c5434cb5948a0bb465a4e97950e320453c45358b0e14d244ac7bb112914e63ac85389ccb3bec73241878032061a6c2c7571b093a2641390129cf31c748774d298e1234a2713c5871c4d39d61d6900697db45dc5f64bf390c22ecc672912e932f21944cb8bf3166539c61988fca86ab20741aa4a27903a289a6fec82b1bf914e6416853898df20a46374e6590463fca0c3c5cf030d36164128d84978b12445e24c679052319a02dc70700b539663118fd283330bb40cc4243903e090a729c70b204139460168fbe842700b41094e3d8d86460271dc81f222938ae8af80ca9c4f20848a04ddd90ce43326ebc2e1210937263cc92349b730b848f94d8b904646f26bec34122fd104e2098fb68dcb21943724d7589fe39626b0c33b17b5353e01e90ec9a3313fc7a14d0390ca3c6a67fc4411f81323613c8fec8f5b2aec4498a990f5a21ca586c2e10c42208c7428c8c8d272c340d181a9035e06c45118abb11260b544398665091e286437f86fb0b8a02448264665869a427a0b6c585181a1a2c349866502d933ee3c386f099c31994667c1630d191eb63d681d90df932d62ed8cb499870f543df885c996b29945398a3314a6465c2c282e1070220a41e981ff1422283c50a8bc3122a24bc4d48e690d8a1b1c9048fcf1d863a7c6e74cad8cc6028a61dc77f1875325e022921c99031e1c3778bc7978e1bc2633c3d3194238ac9014c4b8a2e1e7a61fc1c90de109c6138857d901a36042be4c3d860a02b448b4c298462304a613c1c724a130762c88c28983707047fb4c118a3e1bba5f7cc8d1706303a2adcbef0ab530263d590c08ab71dfc37786f1241a156a5b8c3d316e12fbe3bf86ef0de248340e281bb21e92f86245858512362f0c48a83091f86171436286c700c205046eb4bd1838e41fa5e3d20d174b498c7dc8750974737c45bd4b358b0a1aec59a4b71870e0b845b84ba18db60c2259ace7916692dc61988067167739d40874b3983fe18145074b358b0a1aec4888acb08b21c2469491850dba1e948644add85321f2a043c0570236021a56bc81915ae0c5256ccb831ead2b5635d845915292b4e1db8fb295a330f431b8add16652aae8ce8e60952b3cbc2d04a7d88b2333a52fce79175d294601d9248949f2e8437d453f8a7e14442bf4a4d89d218d42ff4a1f9a0620d24e9c94b129125160cd800e91ab122c5e34853940634f23f8c26f04ea109a3f4c1c504f51c9617090a28bfb188485544f58a9613d22d4cb4d1099162e0e38f7e8b133bac3018275023a00ba25ec50b1f9912360be86b087931b1422f428b838a38d2126c6c317dd08f655f826b079108461a391fe83bb0b3c21040bb90462b4a056c82d03b9022e0bf86b480f313c42fe405b937e27943d6905d05021f5a027c05b14f216a402d804f0e4a126c39381e70e0a02ec1088a83146628643d5807914fe209404580ad047a0fbc3f88a65232e0a2c0518447141e16e44e68eed1ffe132c303423d8e0a016c02787270e4a126c2d48a83017628cc1088a1900f208f404580ad19ea29fc0f3886f14a609345328849232e09e4145802f0786111c28b901f1f110936539816b06621d5c03387e9014645645088a0f056e230412680b31c523f22056ca7314fe1d5c41281e70c1618f444580ad0b11022e03c8211017616a402d804f0e4a18dc528804f150601e453f8757104a1eac05d8a3300b61c9c0f387050bb6299404583ef091a0a2c89a80a322b2116c5088a0f14260a044d889cd13ca1f1c7ff87d5057614a47a18969121912362d4808b10ca196431b8a5e8117084450c80bb1466299403385a90c6e1a14027805b00f22a0c53f87570d7620c439381e70e0a176c0458a52882b25147cd423d809e2a0c03c8a7f0422286405d8a330b52016c392872703ce1c14025823d14e612341f7858b0fe2299442685b1108a10548cb84bd14911fc65398757104a1fa489a80a322b2284414089b112fe1f1c83782bb1cca242a3f4ca730eae20943d586590bfe132c7ff89cf13a227344d8897f137a284c4f08af90f8e33e442b87d503520a34732873c8b170fbc53f81e70c1618f4445858994ca09443318757104a44d4051915914220a0415d89b112fe24248378e2118191236382805b009e1c9439381e70b52084454180bb146601e4025823d14e629fc3ab88251432) (ReplayFast.packedGroup 6 0x6471b4ff7991a44227fac721226d36361a68d8c9fe7070437b447988f20dda7f6c2a908652bbe6538aef1a313f6686d8e4d22113f4e28585050d153f3600d84c29f97173c2d94e35839238d221bc6c5086d3f26149874c9e5b17347964e0d8d86207c3d387591c1a3b827e2c6b50b9a2f926bbc2cf1aed3f0616881c304493efe2aa8c4e837f06fc3784fbd95ee41aa56fca6b005e213413a86f086e30dc456f884c9f6f058c7004fb385a2089413b88069503109454084289e5733d47954fad9c8221227ced11f06ed1c4e3898a78996f05d465b4f8994fe29e43af8a869f0305a41fe4f7fa4520eac134837a9a0b207c3d38d0498af00fc80d8c5694f71d543778a7a9ec30b0c3a24c7f903a31fc42a4a4d949a0df27aec23f0f0a1d327abc23b06f53d464128f509eab1ea441287570d7a3d4639f82c319753d0e237911c9e6f447c2124f2f8d861d02794c70f18a13c7604383149e37207442c8bcf1a793c4640e90669e170b5c1338a3a9dd30b446c042c5858a03e276bc23f1cda1d42706ce0d0e7d0a8640e82a09d871c3468e4ebd9f160ff275ac6f504ee1bba74bc067061139c61658e6783c2088a0fec1fd06f53866406880305320b5a56cc62115b23c7a68ed08f187133de3ab8cf699d32134292911c99471a44637cb770145315e14c82229877386441c4c379e5e3032604d0550145301665386e2978316145e04be18f2634025e6c02903922bb259ccff91ff60c540e4807d005d22063c3888100971bdc02586f0966b0b8c5204a598cc6188478f8eb51406281c4bf8bc3135239ec7348ce119a52936712824a9317123c68e495b93523eba45cc6231117059c346480f82c61a42372c97f1182246c73846938d7616143838cb10922269c4f18a111fa2330c7d8889f1d7a224a2c0c85910aa0f3c3d28da88ab72f3c60b44498fb61dac2b24201868e44120f6c7212209073e5088bc31cd1067e59289ff12de315c56b416d840219645328a450b0a05b433d8679007e013c414819f039e1aec3618a7914fe07b454187ab0892215473e8a11011a262a0f6c867059a1dfc3e18804839f20a402782e10b0a19642ed860503d6244c4dd8a0f139e280c4d681cf132e29e45f38a8315161eac4c990b110be123c76c896303da212c53f41ed9ffe306426c41cf8cf619e401f85850cb22a1c0e78ee91505073e1c685850c0a26247e18a5705c220a44898917141e26ec13e8867059a15ec685880d0f4a1f0c3aa885f14fe20f43a083db0c5218ac11582311136225c6f188ed117212448588ed70e060c240f681da833f08040b6804f148a0b8453285850cb2294c1c0855b0d761b0c36286c714f229fc2c088310c6e067c3c38e9700f221146ca869d0d4211240e784c712fe246c00c89f71431160652983d307020b8454390b3146e07fc287862b1422283c48d89ff125e3b6c6e1455b9672294a25ac34522d1129650781fe893314742c044378b1e123c62c4201809e05b421b820109322a0c52285db0d7629e436186e5150e0e3453f86c70d8a203c1f782e114ca0bb48ec87ab033212d404f84a50eaa3ccc50189fd12362c747cf8b3f10ae0f6c76c88a310ea249c0308339060912961c6855b013e16141a087ab05c21a4c52b870d04ca12945018c6f106e3c5c77a876f1bc51296245895b137a2f8438081a303a61bcc110844700221292349d03503020d042e880190d6235e45ef856f0132015401f90e7186d156e2c2860b0c72296441c8e6d038a280c379897f194512d617691d9148a28645f78a4d0c1640d482586031f4e39f43e4803f248e03ac73644998d7629e43618a7f14ca0bb4433877f0932247c598855b1432403c5a3449994fe29e43bf8867148a176c3728a87071a0b8453282ed0ab628640338e23060a0c24511832d03460b543798225101a12d400e4201886e05b424c8a79132e29141708a650b0a2a1c411838d1226206c48a89fd122e24d4349888b106e1d541004ad1859e0714332488b85da476a349ca65148a0b842c288231226245c4bd838d093229e421b816d009e0bb443386930efe222c4fbc067168e4264184488b9432156e674855a84032844522838d10460b8417685db106e466478b8f9f18de18a46f18ed907b6098412c88cb04011a4e5328a4505c2161441189151422244c4fe8a7f071a208c41b8f171f363e7c3b387651bc5126621b816d148a013c24c886515a116264e8891089331b341708a8710460e348f48a650b0a25bc4c48911137e244c45e891712f6219c59a8a5719d215ec50c80671c462d1c60783050612288c22d860b0c560cb40d186d90d260b5435a808f044a057400880aa886f05b402782ed093218dc21b86bb0d8629e453f8cfb1dd6338c2c4443782da12645298a4514ca161421b8a79033e2a0c30287ab141e328221bc16d093229145298a65009e222c5418a4507020bb40cc8436911718dc1c082e10b0a21844148b351226295c48b857b18021abc2e88a188933222c5438a530d8629fc36386c50d7629144118a650b0a176c24c8a8313ee01a43158c05208927de36386c50d861aec4fb8771181127de411838105c227dc3148dc3122e0f4c5e649f790460e0417085851806280c4fe897f178624b473d8879119a23f490e8ec301c604f42e1449994f229144118a650b0a1dfc5e281cf12fe))) (q (q (ReplayFast.packedGroup 6 0x1e1c42286ef0a3e392a80cc8490c9a35aa7e0c5210b613eb62d885b50a422a227a5c3af1e953e4e04185b49e9744848004f49963a251c7a44a71875e211c4248b0f14d61e7408f8a7103820902752c65d03fd3a4e3b3839d1a79389e3b28cc69bff3f4c2d04df9802627aa6f8c7a71e5135164158dfe91ff1e1c47f4d37875e309a697c57b0e46131a685c2d50e46342a696c8571be23d7a5a2c2e1168932de7cc866d1bed2f7e2c688270cda32725edc64720a128362ba8a0c96b700a411f90fe8d93163c364896e9677122c808899295671e947ae4a6f8b9a3a7252ecd2f05b6086a524c0650b4514d6413853510a925160418fe2918f147c18c8a710b5e194a3dac4d50da31ed439f429d991a04ac37b851f08824904017421593fe2c9441085871eda20d42d0826302221434449887f004e22c44aa89db118e1b4403582f7042a0a744b746d18006011c36848c7964a161c2d0850d104225b422c844b0eee08540358047008a25bc3998e26842b2c942d0850d1cf60854439488b9bf22852429c81d0f561c343328663102a3272332d025175d16ee69b885287070e141c144c58cc62dec5858a62896f116455944ad918e02ca24cc6471f59118688e837688371dac82b436f839200ba1a7c791164d0c9e0d1830a85672b0c159806315750c8e24284891535096e309888a83d32be43eb906f04b607a470442c9908e21141d88ce4853b3c243648776842b298417187770d9625ba108c3971675080e646913a830f11b42dd40c1805e29ac68040978932080c2e785d10032061c1dc8211012e1c8425b84ad0182083e064802e81830d345ed804f0e0a0ee41a680c1041e0b2421082a5053a36bc87f8214841f01cc20d800f01820ee41a6820e842b29fc5418a4914f1083e8d1821508420f9c5ad803e812f061c1dc84990406173c04b834d00320c9c16782c9005e3514039841b001e0c8c7a5820f07ce0caa193c187069a2f6c24c8665038600bc1a680190446061c1dc820300e603044a28b73064e0c8a108c3b90932080c2e785d1069a0b543918be7170e0dbc7ed851b0ca5061e10185cf0ba2025c1a6821100ba162c696815d030e1c8c0278a73150629945368a8714f21da4888865b1d26348a191c461007e124c5374211869a07b404b8019069a0c8c0ae80c700e60d3c23f91e909320d3416a872320fa0844332800d12890d3e10185cf0ba20d3a191c2030b9e1744191847f069f29945438a73232e18845e04327841e0d3a191d08f0406131406080730932173c2e8834d00320c8c19382230cca066c188821110d230b2262c2030b9e174419181868933025c1a6807d02f634b21a7c3e7196d0c9e16a91e88647013c1a74211869a00647e0802f003215dc2618461001d080e04b8d8d040605d41914203864e00641018211009e1264167802f0ad6138490584c88933025c00c834d019a013c0398203044619940cd800f0386124c8b9802e8423084404b8d8d02ba00641a680cd010201745ef834f94e62994536911114ba196c75243278422025c00c834d019a02045ef83271b5615342a187050e421c8c02784c1088e2a0c5328a6d150e29e4888882120310c9e04b8d8d02ea00645ef86808423084404b8019069a033403980810406106c0078d8d02ea124c191ce7d007d084600c834d012e033403980810406106c00783b917be08441a7802e8423118426284c10e4615ac24c851b1099080e1a6807d016f05ec6bc40b59506080c53f4097869a0c8c04b8211016e01f405a83270e461c848f443278772468c10a83270841399e24984c0816f0844191804f016e02341a68e671af1084605b80810b6e0c0428f82109ccf05740c08a6514e629b4888865b19223e4a52ec58514ba168a20dc1b907724642191c099030e02dc1a6801900e601f405a841b00aa0c8c2628493007e0b24733441b801a106a191c05508c22bdc01782cf064507760ee802e94df15ac26140b7869a02dc2c5902914de0c6c1dc91e8a0530b543918a6f0cc935161a68bda94df071c05b834d17b647a4391818694bb29743068a6e8647088c191842096e700f401c82c904462dcc210441b801e0ca60dc81df0441061e1a68019062a0c5c10881b9030e088c1648417018e026401f8097001e124c8b94187869a00640c38329018d061e1a68317041e06e418a83b7076a0e8c1088bdb220a00640c0817508360ca40c381e1007e15ac81484c30a9e35148f45029888e0f1c29090f5101a463a3e3c9af205206a43e389ff0d7a332c60b84bd05ea0e7c4b788971c3a39da2a2c5450aa21ada3f0cbf70fc221326ebca451bae28ca84ace6d0dee07240e090f50a2a00ba847c34b03d942168108a64a0ff1af43ab9195189127be3c289ef100941d62b78d1e98030b8460050678eca1d9c44b505b8aca1f5282ac98b08bd3d163b78f44a0a707043784efb85c606d41854e659296171207dcefb01f63992827caa30ea14136071836aa0970cf4882424b84d2092a81bc2b70eba1f5a81ac7d70faa3ce4700502b8346012a500ca831402288a389ca830e26295a810ca5708b229e280fcaed1f6f0714017438387062aea618c4230852447c57b827902460f2a243c563090e30c47db86909e5721247958844a02b099c3a74fc98ff23f22809cb97164d40361a280191ce10b2e1659126a00f) (ReplayFast.packedGroup 6 0x2440478a9aa123298c8488988a3cf33b4585903ea2c30f5c0af9160a3c711fc6a94145812205127ffca97198d34b641287a91ffd0cbe19782ad07aa1eec6964c9ba346227c7a98c9a88773bb423c4317862e072421d8314992f01b40008c969fc7441462f8cf88b5316a44a2cce7077e25122d4c5a914d6020c1e08fe28b53479c8f185a8a3cf16e48f1c47321b5251667381c90632339c0e4865114d616bc37b48c78f3a2514673863d107e0724463494597362514535509b805a1e6c84d49b993723b824f3c2a513cd382e19a8e0aa3c3089c1bd51df98a2282e5058fc6a3bb283c65651db90623e228ebc58d0cde02442e142158c2e0852769c403055220226bfc34b1da535661eb8d5886530064194857b0ba235fc264843f00e6350c06651d58a9e1f2a8e6c6ff051e1bea75ec3d71d79472e19f8e629f0f3e1c41c51c980ea0332868c86705aa434255bc76701463e6c55b8c38a1a315ec8684d5d8c3a35728e3cb131e591fbe0bc88670fde15e486a4a318b1a184451885c0a38b20146c087caa37b1cbc2f651b98ba23f5a823c677208d46de1f29236a367219c57b8425084605fc8d4c2d3005d469e16890d0a34b1a2c346850915793d8e5ce87bd1ec52f6e4308bda96331ef458c51a38ce60f5c42c4b538302219c5a9519d872e3db2407c669101d2d5633a8b549b8302342e44c918c22196c64883d0840735ac1018fe493d7122c2c6895913121714335809113d51c1e32e860d0b0e1c1c8828a1112fe441c2d0457f92f6168a05cc57f0076150c05c4a9f9b822a7a053c1a9014e29828cdc181068610a28cac491196146464148a44a31f18f4921453b8a760a1444f4d3588be34d42b3515b8682108a863c2d50af61c8c685880d0f021e443cc8b870f46022c0bf82398aa208e48ad8426a06307146724ced87ae33b274ec7b107aa215a735c6692061085659282151ed5029e40888151032029a228ce6b0dbe1b740d48450837f27c4323807f1d3a29ac87581bf00e9039e04d80e7247142262e685b51d3a01d27e4c49d0b413b3e35d8bf6895b12b42d1482d903a3b3a0f4c02503d10d563d483548e4b20b43924edd8d0e431a552c66321111ed63868aa485331b0c3da40fd85323f2203dc7071db9003e03d800e81db03b400740e781ce003a079c0f3001d01c6038800e80e701cc007405780ae003a020c041001d002e00580fc8013002407e409d80120272667c60d199d2f5603f864917a92a4e00c8a92a3171884606518990a629ca692cb3f055e34928c3cc1b230b01dc18a51818376495a8bfcf65007d45f62e789f4a2f72134379837f064d45e60c085d10d613d2e0948ce70c7a01ec1348f4a9df317d477c84daa2ef0f7c1d48b99108e45ce291842508460494139802ea2df19b43f98f94a2db122c2c1c58d0d86160a4ebc08113ad36ee6dd8a1098fb184463e516b81ba240a8b4c5ef0bda04142188aac9c0b35ac1d88ac11c0935ae42486511ad5356e1e0831497272e4c181410f821e0e5c6ad4595929e255447c889f10e6009c579865f0b2a369a769c0811da5459e0b486909f6b10ac211814b1f69458e0158cf521b53fa6093827506220f0a3ced11919ce1e747f4515f8ee20e6478251558cba028a88bc4d5222d397e170894897ef122c72f8c068abb2fdc323855d13e1454e01d80390f95026e04d800ea29f2e9418b4c9f993e28ca4b4c533046624044b480370ce635d2716c18110ce10aa5f0c71d17c10de641089ff12da20e42f7837f01a60de26cec46b0ded28be2918c8d145d0b662108d9d1c5a0b62867d0cf19c90226093808900120792867c3bb219d4506166917ca27b244c4d6897b15f60bfc2d2513b8302174435c51398d8e25bc0ca86fe9843191c61048c7918e1bda499c36d126617ca89bc3b9226b2194427512b8e0a1c3c37981c71445222e44581fe839f073c8454ecb80fa3b2a893cfef0bdd448e16b8806a2430f3c5a8511580fa425619f8314918f231c4264afd94e21e1c7f28b0f15fa04ac84a407780ee003a58dc79d187d02c619980b1015e058458d511186de0c4a14bc42508560a5c16c510d95b6399628f88fe92672534499406f9cca2522021c0b10166010c0374aa9955220d2228c87508a22aea884c74d0a961d427b2c3e91ec9441e35d845308b626f42c3882719f21eac4c9891510aa0654507896d139a27b42f680510a6221e447e896509b61d5c8ac8aeb17fa2bca0f4c7071dba1db40f451058f563f1a63ec65d18f928be1bb8a2f023e00ba87fcd3108f106160908184a1ef091c1bd50f38c222aa4691408b90ce022a709c6c51c2543be2049150a1db11c47fa50eb9626453a874c1490d612d2637886ef03922d22873c0830c9216d2619cf6b0c2e30ca870c3e306e9437e1a38da315ee1ab286cc5210b711446288874aa1ab447c1f184269b1b06042e88d8ca19b299430b8a6ca1971ad4359857b0bad157e76c855f153143264328b33084942ee63f8a8684cf099c16c50ab810600ba854c5cb1d4d34be2e880191a5d14f629e8cbea14f1e445db50a58102427e2e689f09f573e545858f989ba306a40008fab060604446e8509d867a2da46738b9aa1332154148885896a70d345a9506f91f621d406f921ca0af1c845c850298b0e19b46595025859229ac32683b31091160e33685829c97)) (q (ReplayFast.packedGroup 6 0x29b40d28a230e3e1c8c53c8a57036206a470986bb12de30ac70e8dd911fa225c90e861d18490696024804f14da1c145b589ff10460e3417081af066629e46ab87390e3a202c52b8cf30c36004c41e85090a06069424486710f7a241c4ab84a2834b01240278b6b05c20e340d78a7913fe208c53683331aae1ce4405861b107a1d940d581a51c2621e447e892f243a0374439897310ea1c7452b801319e61c1434281911db2384454d80bb04fe082c47a895f0951202e7098ea2864b219c2b983250a4e00ec024819113fe208c1c68f3310721d542878261009e29b430e8de3244629fc7ea9113035e20243f1c2d514450c962b9886716d627fc411838d05c20d4450c832514ca388c51182d5101a1d5441e816d21990c96024882305c20d442b9886703460bb41928a23035e29e43f186790aa229b4401858d1e451f8e2b988670fc6360437982d308e62c4c045802e864b15cc433883105aa0d04406821d064a48923f1c795172e2c4c045462d818e032c2e8801e814b0b548db8429244a05e4868803f003a39c204dc5731b02202c6c18c8d0fc501261708049032227fc411838d10723ccc2878b6b06120294366811301363dbc7ea409b96d60b841c6830913fe208c41c81131e66334449782591db60dac09d80450136185c74b80e3119a249c1e9862c8ed3219c8cd409b96d60b841c68309104624bc4ff8f3304b20dac0228edb1072044c6688a6507a6026c03688ad124a18b60b8833881371da44ff8f330eaa029459382e1125e3b6c1e98a5307b22dac1c68309104609641b5804501a604ec024805d19a20cb404f8333003a288c90d871f03761bbc738846b12de1b1c3628a9b2472149c04d803e809302945b582e1071a0c244ff88231072044c3058f330a1e1d543b4805d19a20644497859b0092205412c8edb06d604ec2f180e3119a2324457899b00da18b404f868514ca29b40278ead1722176240ac0490b361b34089860b0a1e1d5402e832d10fe3f54458872d00da027c198833314ca294c51182d50e3e16e42da8471003a39c48e288670bb102965b582e1071a0c244ff88231072044c799850f19a224bc8ed872d1496166c02488ab00da029453c8b171136240454283671b7248746f181930f7a32dc40a4c97a2261d3240ac7bd102a39dc8418491142226f43814a8590fe233c30580d30bc639dc0718a6d0d0a04bc3018e830d0122ae4ff8823071a20e4799850f125e0b8445588b1119221fc12c8edb06d60f6c2f180e294972dac170838d061227fc411883902263ccc287896f1496017c53c8f091509292e41182e112de27fc79991db0e5a2dac1c683091072044c2878191125e325c7ea82591db60dac02286c70d8a21ec43e88cf116224045258f6d00d9325e4ff8823071a20e40898f330a1e24bc1708b1714c221fc44d88cf1162240464b921d0c2e41323b4ca83032324bc5b589ff10460e341708f331072352c77a87550a1e1da479a8597205618740c88cd106122aec43f889b1162240464b80a5066629e4511905714ae16341328ed91f550646815892f13fe0e343e68d4b10463bd441c8f330a1e187444d8901245a178c47282e112de06640c852178d0a39da815c35105da27fc3e68f330eaa1da4411838d1072182c79a85970a1e3bd46a5892f16d60b845368a7923b2415c02786f12056068c7568309022621fc44d8e77116224043428c97013e176279ac9ff0f9a299407d88f91192208c78b8f35071a20e4799892f16d60b840cc92170612166c030904d12de292c1b3521793fe3ccc3b48823071a20e42878ef51a9624bc170887f1136455c46788e5120225bc0da922d00a6063c91e504d93fe208c78b838d10723ccc49782e10b3601844b780e30276485a525c3d907b6292c82652178176362c90b8a4aa43f27fc411838d10721874799850f125e0b8490f9226a46310e405d522d90460e3417083671b720a2421c5227a2ae25ba70ac9ff10460e3479988390c3a419c287892f10460e341708e15243e25ba70ac8230d961d9c70a52258846460c6184f23a44a29fc4b7877f1e4548969108a6ca0071c7c8015223925e02ec6c5822f22d703648b552218b1a3dba90dc71f05aa0d041124e15925e385439a921aa43f178c70e818f1b71486e6ec836aa2af09848ab8190a42f00c4071521593fe3c7c49783d31b1604246c9850f10460b84050896f0d0a178c316502b80ba40ac1844a4f89161ecc52741918da60642909c4710b9616da679c50d0a1620f2254c01319e612a42848507107948464328dcc8b570cfc04343178b5e16ac18b507983521b8275ac38b2439204659289ff1e2e204478347a18dde3ad43d04ccf928a41e25a6c471128a16e40418a6b169a213a32fc65f199d1b0636082e712252fae3c38b0f1c963b8c422829d0e422faa7a6c87f112e233c43c84311e99482e8db8f84956f1d9455b4bcb84ea2f2a80ece530f7e0f5480e4fff8ee63ffc7405107a0fe441c5085205979e4372900c61723ff19b451b4fd18aea3ee623784c8966b28544d48a11178625fc6268fd1085e39ec59a8db099ff33ec3c38ba50dde33fc2378465007a3ee48fb51fd81020c5a4f5c48b123a2dac4df91cd13d547ee37b846b001d47e60bc90d4a3ef1d343a8854b09e547d630b91f38cda31fa505ca0b0fb547c68468374a3db) (ReplayFast.packedGroup 6 0x1504231822103be350c8e44221844209bc111456b88da15ac264506f9b5628fc340814d019d34961a28d7886531c8c19447b18f623492826d1bb0ae615e48fc803e9c7b18943138902956f38f455b502b90e638526adc1291ab53f5e2e690ea9f9b25b44c44da79b4e272c12d4fb5966644d27c7c22f0456445a756d0e5001d36be32c86011b5d2d8601389548ea73bf43a949d99d5a136a327c89b13b21dea138c64f19ce210c13846518e4219445358b609f032e1c42640d78f5619b47e38a11142628544de89930a6227943d587d700b61f5415b84fd0aca25cc4ba889f1576035c0af83d7012222927bbc7ab23bd3d9e3238b5893f3003c2da483f907e27e45514f358b7211cc57b4f2384623762784c4730ddd39fe327879708da438a6ddc33d1cfe36ea758cb87109e339c1698fb4988f29cc32c865d188e29b2756c96315312f460408bd09ccb11cc73244a78a6214a42534e978e3e412a1b7c36f238511f6041847d005d3a1e7f486f69d071c747584e0988e614925acc86516b114b629086ed238510ce36188250f5614b442a8a11141e26f44e686fb0a620932140c6c3104a1eac1408a131eb22ad41448e0908650a063d589e5137e1f5c1408c2e9cf3020c4cd4e4b9c9600fa5b9c1c7067a2dcc7fd4e658f261bca0d2c1b90349392e1f58a4c9c43476c41a4c17950e305c53c4e1b84ea06f419f8cf29c2b1d9c3b288929c1323144f04dcd8bea17c470e8613112d372e188830f044936ee673884c9b670e547c0445988b22bec36e82611c1136b688f8422828f00b40a34d8d98be34a2645cb97169124de8238c8b126d2f0640e8bc50cda185c7e38859014642648d188a912d636345e08a632122262429ac4530a69363635d866d0c2e207437c848f1ffe136c55485ed0eea25345038a269b17122c5e04d578e222eba6a5c3a321c1346e2e88fcc9a0b2c4c85590fa99ff450c0174cf380e60c52133c29304cd31ae0c091b8984b0ebc8e54bf58f8236a25f3c71f038e0edc5764b738f26346a5b0ceb1038a339a547cdbb22092a16218895112c6117c3af84da905f1ecc68e84351ea103a6123823f01e603a4273802e8dfb00ec8f8416d8f02218c5828a33105e1bf40b68846905f1e044318b0514f221145878e4b16661c7c28a8e648dfb1e044318a57108e218c6e68a6508b21aec3c08b0514660ea45228be705c229b42c3882f150a1bf416a8913144626b46354a859666218c28d8dca8dfb0ea45228b3317ce29b441788631b9a29942c38781160a28cc17084fb06fe1c2422c86bb0e5a47bc3d286051226206c4dd89ad126a2c6437d86fd0dc212140c681b11bb241bc76c836682db2ccc43187810aee39e453c816d14461c8c7ed416d8d76218c6e68b33075213ec1bf872d148a20a438581af05c229943e688310b0a07ac0b689130c0a24c453689ad122e26244dd866d0dbe3a1c71183091ca642c470d806104b239141b2813f19a52a063148db29123224400b4a4f8ae6360c3574a4b8ae600fa4cec645171506fe2e681be933725142dc84731c9a0c6247ac2d511e9249e3908a8e84031c7c1004907a1a2431c3cb8b3291eb0d3483e48ab87522e64517884691031c844fa482381da00ba40ac5cd229201fc875480b84da3eb23f8c181068217443908d8d003235e456880991fa200bc093812916e600fc2b78dab22f107b619e81ec8eef071c364457d97ea15f239cc7591a091b4e38f8b8c8387020484081c322911b261dc91c08b37019c561450788c616c2254c7f10395040e67d810316361e1c3778ba519fe144c9068ce721b5040e4408102894709ac67242bb956a0aea244cd4324710c967bb868c83570d2471641a5868e2ea20c8c1910c3a186c44d4191907220d41cd87731135038e167802e8177172c5b040a5805e2c4c5af4079972e1e547c74053888e16ca025c5cb1fad01264ff804b1e66208c1c688390a1e01241308191125e0b8452983d30176362c0c78109113621fc44989d9133a01e44b785e31c42014c0f3921480f3098436987350eed012e0c8804b009224bc4ff8823071a3ccc41c82610a1e01e405280bb031e038c0f381af1faa1cd402489ff1e66208c1c688390a1e098444982e105da38544b78ee71c42485a071c9ff1e66208c1c688390a1e0124130889705c2455c90f805312dd029602489ff1e66208c1c688390a1e0984025807910fe24a4458809f07de2dac170817122ae0ce4182896f0b360dca03cc191150624bc5b58823071a20c417082ed06a2040431381091aaa29cc1b3832d10ce06041e78a8080a701244ff8f3304c2208c1c688390a1e226c480889711c621fc467892f05c206d460b921d00a6038c018813b2461012e0c88a8313fe20c40258f3310460e3441c850f0c1601241308755034624bc1708dad14e6013c7b38d5f14ca226c48080a51446455c16a896f0682089410e801d03be3ac453c8f890352305c03c921d00822a12052c2ed03ce3b9a025c0490322208c1c682e1034a029450c89ff034606bc53c8b6b1c462994199830500ba484c52b80130e72355c0d58c8f107a186c2838a6d009629fc105c7110d86293a025c77f009506ae0d781ab0d0a27fc7518e131cee20f43648fd4814b0694192883105da0d445118867068202920d2c705009224bc4ff89af10460e341708a19009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c2e18ea914b3426466948ad8c420fbc0a7839920f60f3c42c84c5142228544bf89a91f223f4c345849d0a56409a29ec621146e29143e6853d10b20f3c7e387a50b0242642c28bc518062f0452c88ad14f2477c3bf883901d22d9209ec5ed0be604f48614169873605a463c44fd8ee6452c87989a509fa1a2a6dacdb50b1a013474f8949129a17ba43dc095091e21ec45d50078e46401a93ac7230032174471b527381b2224a837c3450e460064837522b950e29fc53c814f245538ee5438a7f1c7629e2938c575098549be1728bf881d303a43a6526da2263d7240ec81d150d49ae6b68802859709141f482caa4d3209c2fa4bfb948a2fec53f48c7875e231a05cc86b01713b3e3848ecea4cf122c2c68c58a4cb20a41e98df2a4c337646e644a5809212928abc65d146d40de2c6925f05ce0ba443e915711ca26b44ef86df206e06ca92fc58d13a6245404889cf1f1d37366e6860f0be13e3e3a08f8f0e7d496e3338cbc9fbb39ac7ee525981ba0da292bc48b21c549564ff8d3c8497067412550aba15608ca929c711233d493e28a874a93a716344e985c2a49b144c2dc521792ba37e2871d2171f29359e6b3802e9807296c87148cb90420e5c6018c7f18f227f43de8169163a232c1fb8858a493058c1eb83fca48f01b4184524599ce141a921c7510e9a152c8f8524185a209ea91fc37f223a100c27d81691125266e1d78e4d0f1a290a376c5b9133611cc37690da904736a467e877f169e208a8bac77f0e9a2c9c3a5896722e9353e72a82e51a9d47f60ed8193000a304a356ce4d222a1ab2888c33f1c9a44548884ed18b9e3b42864cfd308b940c690984d89faf21341ba823f19cd1086172887884cf1094210886304cd3f06146893a9c87173c28345618ac2390a5a7cb4f1ff13ef638086c7201134462e6833f23f9141e2838d109bbb3d7458949f98a0e27e26b7c33f16a2021c7b94d4f8b2225ba69fc02d00563f5a5c5c8671ade3ed2369c2d50da52d062bd871d1005208e411874a81d303a43a5480190ce2004599864b0af21e5c35a8417101120064338b4110022e1c3fd8d3e900315e44338ddd1f6a20041634b4190ce3724427808b170d208e1bb80e9848a08fc074803f09c6353c41145118a3a1442071c86516664324211817f01c52c1616a834708451e8e3b98aba830b21944258b0516b209dc3d14149867646dc2108185029200e40cd832a8a37437c32292230442219c5c586af02f2146c2048b4103be02741954b41968227e228dd0df05aa108c8db8fc11b0d08860c085cd133a3ef207dcb3f113e03ea0bac0970b9e146c18040b78b9e02dc0ba82208a83173c391903082eb05d42a0523d851a402291bc6df05f620da74acbcd1c31044608883a09a771f5c74a8d3aa1d3242415e441d882e107418d4ea18d8e21e21a6c34d00e2031a6fec15721d134462d885b508da4932677c99b0b5a1bda38ac6bb16fa4734804420d85ca023c02f8ea080231aec3d587151422284c4d888f1137a2794370820d13261f6c22380111a212b7e2da85b100fe11cc56f482d903a269c5018a1119de1a2c41a8839105a14248874ccf88e6333a6a2c82b122a37f25b0ca650b0e3512001c00316c148d641a8839208a098c2868fd4a467060419f83a307be109443382d8a463158c445522da1a22d4c2eb517b8b7201748bd52278e3a11c42e5857b1d4e13240e2801aa44b182c8544ea78b962c4c753503184de403401f4615a23a3bac8188cfa899f133c30a85eca4470cec2bc8573236e46ca6e4cdc919c91a6e16a869a8ff310843fc84249197207487188ad1e3e281c4d48a0312360e5c465800105c60c14632806c91973c7c4fe8947103a21641eb9099072e438c45188cb1c3a17bc8dc8c3b243f0b940704e278c4a389a90dd0991275485e5858d52a42b057c1eb8414a42721e44b249d98cda1aec57f8987128e3a6472990b1207e17b424789d8a2bf0adc8af51f982521ae2862c74d218a2022067c1770132033a8fbc66d163a251c5ab90e30bde232c07051ef928e27b25b0cb6108bd14f63108a0f142a26a429e51df8b0e280c4fe8a0712fe251c4d485a30bde31947e7804500d5472632e8b1d128e216484c90830bde04ec49d4c6181a62e22515ca151352318459a8a2aa373011408280e08a7b1a340b582148a330e446f140b98a7a146405c518f90520ba41af887510be19cc54c515795c6244c39f874105ce450e26b84cf04562ab229ac98917862c945088c4d0a6a168a89ac0f306ed445e507896d142225fc30c85a3020a17ba871d1a321322a62870c1df0bed237646e816ea19b3d4c44950b796da227c85b43899e7607961c485648337066c0f24ae5950e29fc54186c30f4e2b92220c4410ddd30463c98c10a18f0cd40b750ab91f62a62557c061155d41f64b3874e809f2cf454190ab14ae2cf453c8bdf20fa013c53650ab94ae484459d8a72a10306a418140b780fe02da83ed2110f0e33ec377847308d62ccc8c791f71dd609a46734a21902e0b8c17286e1000e2882765c71d22f935fe4d786e0816f0d3405b456b83461b82092c07f024a35e228dc01906963b2c6bf41b790561e9c1268f2f1c5e1f5c2ca8ca68343077c0db8a5d0341088600c834504de00fc0f08221005e11b4264851b0b61150604c8a9284df00641a2856b005e) (q (ReplayFast.packedGroup 6 0x180c86d8da5023a336a092c63d109a0dfc5398b9b223a049450c818f0bc3295c2a0ca7f235a3634656418f8b9e2d7a092ca53024a0f3c1b1818f14210d8e539835d995a29fa0c7c09f0c7a29cc4de818e845b293433f8602831f29fc41286bd235a32b46948a0f14ae273473f846d099616e43a28eed1a1d04965198a73013e18f453f88251b2224fc58e88590cb2311c30185131d65000652986cd1f12299453f8e3d0ec61d8453987550cba0d748d6800107aa217450a89a906c60494632865d14a60f5442e8a0f12da0d8c50b8889139a284453f8825143209f401f8a4514a6299453f908d184a0264519818f065a3c3c1958a2303be16346388e4a824b29cc32e8a5307aa2174507896d142e222450a89a9139a28444de8a4514ca209401d848114323094519818f065a3c3c5118d2914ae173c2a083b3024a21320c7c91b0d7a357c6d9887f112e233c70e822d031d12065298c6514e50d8e32e83d510ba283c4e6896d1422291453f88250c16184c5cd887f112e28cc46786130d7a063c2f08b75045b49bc48a418f80621d141168e1d1b9a487c48a4001a35a1b347c48a6506ba2914539865d14a629fc41287630ec21af43aa836309aa21545088a0f123627343a284810c16184c4268b9b10fe226c1bf8a3311622404119800105c6063c1818309066201b2240ca7f09aa19744128855141e25b42c685ec86c729941ae8a4514e6197452986cd1f1229fc3b187610eae1d540518a15142e26a444491a514a6182c309884d1736226c55d837f1466243454c83d702c649241ff8f0f05790d765398a531fb2294c1e9835114e619743668f8914fe20943b187610d7a1d54497896d222e0d7439b90f306c617bc76b90be86c7182c2f2884d06fe0da21aeca5307a629cc32e8a7f0ec21d8c88b885d142227344b6892f06a21b347c488251c7a1af43aa874521de08bc118860b0c2649846e6884d157610b406e836306ba2a647bb84810a4e393452b84f91cfd445e4b6892f0cba20943dc87bb0e621cbc85a861315762a6406e926910320db2879c8190bd60db2877c7450bda08c42c99260a16b20943dc87bb0e5e45ac2f8501381b2240a46bc8250e6249647a944818ec21d8c44b8abb0d7a0d941b38737045e08c406e8dd91c3a2a64226848111ad3dde5298a4507a620943b187610d7a29cc51982e11eee404c497836524061cc42f190bea027294c5228fd914e53dde1e988251eee3f665078ea49eef0b84497896d06ca480c5fe82310b26376276bca4505ce2fea741c82b12da3a0c26b85ec9d0b123c22990909d0725b44b789ed05ce376271eca7f15061d5c53c4cd7989a25f46324bd594fe1d645414743939a25b440c881710261d0c1b185f28f6f1b0c7bd87b68f2b1e545ea90128f2b489c75387951d0522062e5888098eb1bbc37b8721138d09fe4158c7519ae26ec4de89af12da27344f186df0e7e2bac14c8e2f0fae135c653818f04fd37462c38e851ed930f61708c3c98bf1f5c28487da8abb17342ae49938dfe4734804800119a520864c98c5f22091a4e27885fe8b2b06ec87042098ba2006426082090aea15bc52e911d23e114d612291f084ff09fc2ca42c18cc61a4a15dc66d0a6907a615d82c0804300840f4419190420642518c65b1461357e1718dd0827b206409e41698c4e05a2536c70f1eed0b661ef82d8828b057c0a24a1f805a3f62074d07701d1133e41584ce8d0700a476b45db8bb61a0a32ac5db0ca9194e2ed86528013176c004400b8bb6002a27bc5db09ed13ce2ed84f289f3176c27c40ff8bb603fa33ec5db0cf9181e3038a6c8c07180c53647d5a36a29b239cd0b514d919ee8d58a6c89d713ac536463b8c7629b231fc63f14d9190e3218a6c8bf717ec53640eb81d629b22fcc5f914d903c60788a6c81ef03dc536463d8c7a29b2272c4e514d919063208a6c8cf319ec53646398cf229b231bc63914d918d631b8a6c8c6718d453644f18c6629b2277c4ef14d913862708a6c89d313c4536428189d229b212bc70d0eb220c43d3881d0ac61f544f089cd0502277c58e88550cd2420c797873904ae38f450f481f906220746af459584a61652349c7ab0d2513f631284fc8a6b163429a47c7903e1f1a7c7c82b1f1d28c64108a30827b204c09e4c9b904a326a16cc34305b12aa64108aa8993f1ea464f441f81ea107a867c61122ad300e4138c028cdf161c88b4519871e146228dc3470a3509be2e7826e828b19bc0a2501f866245824dcc7111371157e414855e8abb21842ae40a58b96029269ac71f203d1bb64a286ec8a0b141469a44cf8b0e133a5b9c71d16e52a162868a849a37346c25f50c3904e468a194c33f065141ee43290ce996f209c65b50758ba241d27bfc02d1efd1ab619f86aca01b32348b94bd58b9e2f52483c865120d0a66415829895a31c845684a0d8b962832564c60d15913f4e391900c858b00b41624c3f8f1630fa4cdc99b1039052e0a590ee826b04d449d45ff8bfe29b2300c60114d918263048a6c9d3f077c19542c385ba2a0c53f8a79014620941618aea915b20a442c453d94e62a1c5328621103a1cb43e691970b0a05a451b8a450a7a29b441c8399115a13ec4498bc516ca28445078edd12fe27fc91a8f9096cb356484c889e90731614310883918f2280c4fe816b02c625fc5e18b1d16ae) (ReplayFast.packedGroup 6 0x29cc53f8755232e09a445d8a870c420d0c6568ad79032205c4098a11141e25fc4ff819f0b463e0c17b8a329177204c53c83a9108e2134431860b0c822a0c8888c4914661756515849b166909a61278a6514e61d543068269075224f442380d310c60b742f1426994e6093c532860d00ae465c04f8819102e204c53f8a870eb208544c489a5141e36d472290991cae411c6694267a35a42ea127c24f000229e402b8267148a0b841a18a331cc6020479a4267849e015c5398755096228cc17182e50cc60d8c5088a0f178627fc133906d150d099e0008a7914e629fc3aa8bd5103e2c9c70a8a57090621ca127c057000229e43aa824f0c7a18ec1348a4522060b84519424f80ae000453c8a7f0eaa093c52282e1068628cc731894515ee2a1c2ea8bd4849f182c02b88191026000453c8a7f0eaa12c451982e305ca465c127893d150e2f543b38b2704ce295c70a8bf910e617b47e68482849f034c305824f14e51ab631d863f005e0724728823b23f648a2127d1ad0bc5081632e882c80af206440b8813000229e453f875500ae2a1c5ea82050676093c30586ad14ca067c50782188d5b0cec6d1836f0bab18ec6088b270e0a45b452b424f950e1d5445d833b102e204c1008a230036195c5328cdf0baa0dbc57b81011cea401456b8e15148a01dc4bd82e7085a093a2eaca651432465c2ea86ad14ae1c742bb8fb88d5b206440b871117ee362c24581d500ca011c35690908caf0cec32b48bb867629cc3108a650caf368c1b784730b622c9c2ec420580ae2a1c40b8813000229e45398a7f14660b8452283df040a195c308862114ca311c303837d0c06132c1138659235a3d840514657840a015c51982e1148a0f7c5438a1907de20640008a7914e629fc45d8657181a29946238b890c060dfc32c91ad18fd311e77688958b7216d423885d88caf0b845228817102629cc4bd8b2512fe2c7457189a5140639ac7c1889506fe21541ba86590507089c3a2824b899617fa102c05714660b8452283df150e2f5450c88191026000453c8a7314fe1d543058c4714ca462c4bd8981164a25fc58e8885134a280c72b8e6b1f063c5c44a837f05de0bd470a8cbb17120dd444f811f1a2609f414682830cae446c125851f14461bcc3828204988f182c51982e1148a28641f78a730eaa22ec134c3df0c7618fc88f8a9d005e0dd4134823b177f367439c48bb85ca0b8c1708a870ece2064409865d04ce2fe42f6896d134a283c7358e5724362162356c44b2055099e5438819102635741cf89fd217607764a391bc80af000453c875500ae29141708a3306760ee44098a731e9e213416e860b128a356c532836f15ae19044bd865d1af5015e50c8a7307520f7c49e884d108e0dd4069811f1a26182c43182dd0bc6015c32081dd04cd015e1d4884710c6213449e811f01a60f7c1ba833b068228cc4e3805704761ce437b86f108ca1caa2f1c81910261974893885480af182c40c881319ce00bc5328641181a19748f7897a80031d543668f891c7a178c522800110c634ca000cc471032178c0008a7f0d9a3e243b1876114e61d5452980570d5a0b8c1728f9b1422285c4bf8bc311122efc17b82f300d2019c924887f117602547344bbf94e6168c3118e8d0b491ab63668f890002178c51986ad148a28cc2cb86cd067e0c746384ae18c8200ba356c5e3148a1b347c48755173629fc3b087630002311c02b86ac913b0dec0fe824a8d5b0ebc3058ad712f6067658e8f9a81cb00e412586fc80af29143668a7f079e2efc0728a3317360ebc19f900116a2047c18983151dfa092c0ce86ad0072015c005864081cb294c40c8a7305c60b941eb83d515c22af444f88991532224c4678e291e0e01a41ca8b2512fe22744d280e50cba3f3a570c8250f72199c42a8a11141e25fc4e68f071136224c48088730466134c5704bbf94a60f5c1ea83cf0b2e206452286cd104a29cc50c8c711466019c17182e5022e38a43118a991d1a1ee43338bbf0b49045e1eb83d52142045c32e86671b6e039208bc06702d60f5c1ea90a1181a199c4c28903072a045a638c3af20022d44043831506320cf477e4c47800216145398a7f0cc6379a5afd0cd10a92ab64128d591ea6215a524c8631929178e8cb85e28d7b211c42286411665178e3668f8914fe1d8c00087550ec238f42f186bc8eaf0ccc50c46bd8b0a379a2f1c2e114663d3c8d682e705d2294c6508a151352465c2f1467f8c4629222f1ca5307a629fc41285e194e613147e7848f155911de52982e11466206453988471c9a211430586410cba3a947418a0e80031b3471e8f8914ca2cf4000436b92da27341b585eb0bc643ba1b5c96d125e0dac39b82311b990496412885f217e283c2c9892f06ce3c8c1b240018d9a3e245328a7f104a38f4539875514a6000431e884d06fe049452283d31f36283c497830f0b7216d423b860701a64824726846d0bc10c3e5298a4507a629fc7cd8a0f139a24bc50889bd235a0dfc41286bd0c26132c2f287450b6208bc118830f0c06152432c83d314fe3e6c50b888914e619fc2a087cb14ae173c50c816b0a5e0ffc6518335055215545118723100d0c3e0938a4506fe209406991eb198a0d9c904812f02a20ba4187832b03a639545b146138bfe48ec30345e59c663364762860288ef38cc2898eb908ee))) (q (ReplayFast.packedGroup 6 0x20644098a7314fe231c54387671066189c4498a5302d6105490a83d5049f2f1444f41fb800229e408b81bb1446015c5298a73033e28640b58819102e204c53f875514663b9c17182e5148a047c127860b04ba07ec32c865d188e180a12ec37f072e213454341fb866a1ecc0518415242a28445078a1707aa230448d89cd1112418420181fb00c6225c449887911f2227c11984d30e8907ee05981fb0615093e53f8a731026206402b8a53033e28640b5811703763b9c522811f14660b941718a23000229e4127825d150e1e7443787cd04c20e4c1ca826884c30cd40b58415242a0f5413089a3127e1a34830873d12e21df2130cb1d15fe42dc3888323187109765198a53066a05ac3ac814f065e3c7c7c38a0313fa28241eb88c1163a22245b690b708060acc54c424f9432294c539816b14e646b48cb8b78823f1d5427d85090a1e140c3b28a87223a213431e865d0d1e272c2f64117833e286402b8a530376288c19a8a7302d6000453f8a65023e28cc7738067049e045c284850f0a1a220a127c26104c641845b7830a822f093c3e68a7314a62b64172881904d2188c08b424f94e6294c56c8a87148a0b9440c87551506464c3ae875b0c16045e08b824e823f299402b8817000229e453f8755023e2f54541886f150e1d743ad849c823f1f340cf8a651432015c52981bb14460cd4539816b1032000453f811f082a3e6c1318a11141e285450b897f13fe26a4444905f08020ab412e867f04d10976310903318c9047e8d6800114f2247c0e482ed033e29940dd8a2300ae294c5398a191032204c53f8755079e0f4c522811f150e097425684470026295c38e86ee823f2e6c5a8860b01a6047c2f18ae0895b0f5c1ea83d3066a05ac40c88130eca188412e84ad00ca011c70a906711a6227c4a98005032a199c929845e923f000453c819f14ca286402b8a530376288c19a8a7302d620644098a7f0eaa323c38e8a570026247c4be8a871cba09724beca5307a629141e78d6f116d247e20a8f9b06fe284480b831884bb1d9c3b28621123d06ee0cf8a1900ae294c40c8813000229e45398a7f0eaa09745ea87670eca1c7c0dd8a6515b2188451981c70de6111c48fc5a112f62c944bf8b1d134a280c72b890d944e3e6a0ddc00114f209745ea8755176e000453c825d17aa247c38f805703ce294c0cf8a19103229fc3aa8a33029e0b8c1728331176a06ec0e2890d1e1200ba486c7650ece1d645398a1902d6040470a889b10e624342169073249603b44a19239178602348cb85c2923f29141708e97146509760cf8057000229e43aa8a8704ba247c52282e11466071c4a2925119de4534726491f94a61e74463886f0e3e1bc450c8a3306621c7c0e28ce7109a4474239917b06c7245c58e836284bb0004543805714a629cc0cf8a1902d6206453c875514ca097451982e10662019c522897d034607144ed9193109a1f341bf911d061613ec48f8b6b16622504783906104d1276e30590a10cba27563218ae092fb28cc5328a1914a629cc4be9197214125f63058bb5232511de39c860684bb067c5328001150e015c5298a73143205ac40c881714f229fc3aa81c7235a25f452283d31942162c9288a11142e01741bf8e4d12fe22241ff84fb0b460974311847704d21f34437497d875e494245bc8c7075e0c5418980871139067e45b819f14ca015c0008a790eaa2c9c5ea886f150e1e7482b8b4d23b122de5398663103229fc2958a568ba7333c888452b9e0232b2282cbb71445127653884771489093e5438819102629cc3aa82e105c60b9412787cd1f3609a4508897f1e0d093e5228a73150621bc8c98f59108e2844507911d12fe25b43208f070b463d342d0419f813e067c1278a330002465c02b881314fe12745089206893b2a1c8cb809f103229e453987551786170c026850517361274305897d1f5d1416026808d14e622dc54391970b2e027c529881714f21d5452283d303fe0cfc888897d142e3f3c44485050f9a1d7443784768a0b2a1c5298a79150609a48538be104ba098c2e9801f17720ffa24ecbc30b8214ac4bf8b9b14e2182c43785a11f921f342178504849f00048cb805714a620644098a7314fe3964127897313aa175445b877d13b6481c5088a1712fe2f0c44485c10a56159c24e8fc90b4a1a24179906093b70b944be919714e6203c4ed8bc314220d8a4edc2e505c620642e0887b0b8525f640c8813134e268c5e18b1d16ae411c45d48b78a12143c2868ca51f5d17563ae875b1125093e8cb805714a629cc72c82e505c62064409800114fe21cc127839304ba113c49f85d507ae058c1ff45d5916a02547a98df71cd1113e58e8b5716c9093e1708a45150e204c5398755049e09a4284850f089e25f47d74269804e276c3be424f8f9a0bb48cb8a732326312430585d4833f465c02b8a53102629cc53f81691c2a067c1cb8838833f28cc310881314fe0cfc56b8cc90f722d9202bc00114f229fc02b824f04d2291445b8a8714ca29cc31082e114660d0c174809f1032205c409819f15ae26244d28f3d1cae22ee40c8813232e29642e148b7948a0b84519834305ce0ba4532809f14e60ee46b086c9222201740e08cf3085a21d445b919711761394320861291772064409860d188225ec4c389471c8a17bc09c809484d3093c53280570002) (q (ReplayFast.packedGroup 6 0x28640098039007a29fc361865910ce1d542ed8d572046082c63d89bb14ca155404684f105460c941958a4506760124519449d94fe295c000849d007e45b431c449da2da19e2191ca7f0f661d540008867072e46dc53f8a870d860c8c01f82cd0ed220342bd92230d2a1a8c52b8a33064a35f45228a23009226ec6ab43978ae61544401432394fe219c33c915320062d04511832194ae1c448b641378e0a1c746f78a5681d7219c4278a87148a290c53f80eb079e46dc2b9808b0d6a0dbc0ae84111466360402487050e3e1c7445f89bb141e46fc61c8a2314ae217c75d81d70666004c561813700be0c8a075ca4514fe03ac190438b90ce15cc2a5808b08090c86433884f150e0c8401f857301160dbc0178a3305a601242118d8113760d0438e8a2314ae1b0c6ab432190ce05e4212832102b503ae52280eb071600fc07f857301150e2e433884f150e05e421286b5067615ec5198a5706db01244c48a5481d7219c1b6817901d612ca1b6c867007e15cc045802f210e1cec27a85fe864b00044338a7f0eaa0f7c5248f89150e1d9c3b291ad072e12b41928b8906ea03c41c5802f05a608dc826803f0aa20db21c5c38b1466292454383ef093a29fa256c38b1466292454383ef14fe447c24ec4891446286419987cd17c2295c361848b0e22004c6ab89bb1382270c5b5895f11ee3bdc22386f703463e8455c8f0c8913219c36943978eaa29247c4800110ce29fc1cb911f17c2295c8b687050e221f8c5c642a3859a0a8c4044443859a0a7c404439780021d545248f89071646b41ef8a7f06ea110c16a839688870f7c433842306820e5e4e386f10e0a1c74361858d0cda32cc52b438b87be219c19d83a31752108c0e481c1059a2b12163c6330c6e46a4163436d8a9617fa1b5c08700b20902163c8671b0220347c682c686c703dc33c8602869b15cc31c86b4864b03dc1bb42b38c6a2e6a156cfeb000109c62bd8c9884d31c7c43382d502f22e3486a4263981e28ca098c4430261098632c860281b3161c134861901b20984498899506da1cdc2f942618b0e392448a86cb0e6a1ccc6ec8932843f219c34d871f05aa400c00e91c50546087a12ccbe1179a45c210cc60d0b0e30da0fdd19724ce295a0ecc465018205ec1a641bb8e3e33720dac71f238a2014152829f06e9067e7f886f10dee03dc39c85fb0e4210fc907803e823f0dfc1c08c27146502864548a9b12d630a202bd119108e190488e400194fe015c0008a6500871b0c41281eb14220862000c00114f229cc53f8755008602845438bd5023e29148d68b2714ae06763618cad0cca283c388804914460804519411f81422a1c5ea8043000229e402b8a7314fe1d548d6811f232e067425886ad0cad06766568a0f139a27fc50889bd17861d6453c87551466207c6f38e1520ce239c4b08c1d131e0674511819f0e36122c5b185c703a60234207419f8d86209461790b103b247f20ceccad142226f43618d570339049614490aa823f2a1c53991552442283a08bc46b0ddd02860218a7f00ae29cc3aa80a10752213431e865d0b1a379a050c0a1148a010c0008a7914e629fc3aa811f0d7a218c4268a8307722ccc77384730b62045c50c818f2342295a08bc09f022d047e539865d14fe1ecc36180a1148a010c41280570eaa2cf44268a83207a0dfc3ae875b1bce0dac5074117a0ae1762050ca450086000453c8a7f00ae29cc31e865d19ce09444a28a330c16209436187b3167a2a0c3ad8c49141e24bc4b689cd21de25bc39b84d506d643cc1c58de28087000453f8057008646b45398cad142a26a4507892f142226f45e186c3150e29e43aa8663014229143ce886f164e295c08b884d223a11cc8498bae822f295c1e8863c81432a1c529882514f21d541e98117128a339c31e8a3304a20e0409280a106ca1d6c32881c5044e2a0c920871f04e1045e52983d3150e29e44128a730eaa2134422837f10de0d9c1b287cd164e08bc12c8a57022e14242ab82690212469208bd1671116143c134404394a6000453c859700ae29cc53f875517aa1d9c3b281170c1620cc3088627112e22bc471819f02d606d4519811f008506d604f81b500ba22520daca5306620d8c182419f8b2e29fc4128a7914e628640cf8a330d8632b45088a0f123624540248a4506e60c2418281a31e1e36740da818b00ea1ce4244411794fe2f54529800114f229cc3aa81171432067c5198f1f13fa2c74656419f964e295c5398a7f17a2288c8d687111449045e08b8a7e808706740218504833b2c9c52b40438ece1d9444b88af00261c4402188c3117a26fc58e8ab6823f294c19a8e971445045e5298a7302d6465c637868c80af000453f8057033e28640dd8a23022e07ec0ce8a5314e605ac40c881314f209841e983d507ae2914463811f150e1d9c13182ad134a27fc7c1903307362d7a156c16b1d5d098e5078a1513fe26a4819868c84c30bb42cb8a53066a29cc0b58819102629e41308a45118e047c54387590ece3e1c1cd88971126009c4578aad12f2284450a88c11352010c009832484c329cc0b58f9b142a285c4d4888920be098a0cec19f1432015c52981bb144600045398a7f0a1e098452283d304c6067449f4263866a05ac8308ebf0b3a0ff41c2826884c3000453c819f0a1e07ec08b8a1900ae294c0dd8a23066a) (ReplayFast.packedGroup 6 0x72437a9229088e01742c285a682e7182c2058a650e3a2094293803d026e161c48a817316e60b5c403854f098e12fc00d846f04470cfc59c4173950e294c0b988251466053c78f82e505c642ec7888a050ce60f544e881251536135c3a241dd8d862a1c3b287670ae6149c01e860b14a61d540ee8a650816082c5e189bd0446295c38e8d81047204dc8f98e1916e6053a11cc71d0c16147c8d38f0b079e3c445e6814e8447355c5d78a5514461c14774851e8417280c508890c83bb13c43ca819b94ae052e2c68fc70cda3c0209bc02d0052195206cc13703360364543881d14ca182c0758a53000229fc0a586330a3e077478f8f8311e628cc1bf8a450392423491483130b5638920eec0eb14a629fc40e8a870296077433a8677140625fc10591ad0815082e8468e2501ee00fc13e8237113e47c470a8ff9055628ca0eeca87146e29148468e2501ee00fc11b91f106fe099a0a5c5850cda28dc522908d02960dfc1cd8e1503ba283c4b68f470bdd077684c8c9a829719b48f98f8303ba27f206cc6cd14ca161430580eb14a61f340008a7f1062218431a8ce5204a20ac1288a450cda0f4c5f98a3307020b8406c814b099e1cd44cc893506c9066e09b8a650b0a182c0758a53000229fc7c48a7919e218d467287610ec620ac336814b055a29141e98e8305c20ba41738a0f10be1cc43dd87b9216a26544cc897f126a066c1b488d724e5066e2c283850706225c7468a99115e169c0a2806a829720ac48a89950bde17b4069872f217e0f3c1e98e25148904de00084f10c8e3e243ca8a7f235a295c415866d10aa28445e18a5481d746b4000814b14ca03ac58982d30c8e3e2432484f114fe1d542c6866d026e0a8c13a8aec81d7052c532820b0002219c3aa8f2d14320c94131819b07ca46dc20484110ae630848dd8f890f4a152c70480ea833700040a58a650eaa3eec11c8a7f0002098c0bc86c30296299410588671e5a0c94522819b007e0b342118223067628ca0cdc23914fe00047c4826302f21b0c0a58a650416219c7968325148a00f41118a3306764704582900503360704756832a847329fc3aa800104c61b0c0a58a650416219c7ef8a57082e0c8c40691bb0e0a08e42a5916d0bfd0c8e53f80010d8615cc11c426382962994105800110ce3cb41928a7f0eaa1ad45c585731f1246b419188670d6a15cc8db85791e5a286421382cd01d5052e105800110ce165c0a58263064e1ad42b991b7084a0d0c865432782961d54000886704c6213c7c48597041606041928a45064e0f948db8411238a15cc38e85d70d5d0c9e0bf8597064e28cc911836f17c22e9a193ca7f0d86060450c8867109e2a1c2cb8049071a22fc26986af245a288c2c2832689a7060450c817f02ba219c2bd857914ae00bc2cd82d322b6288a131c14b0002098c269886716cd134e000826319ca0b4c31a85870c16052c4338a7f084e30b421583df14660d0c5228a1900ce1b0c056857e8547219c4068d810d520a8a131ca871f12052c000875509a6295c53f86c30c16141427a87050e3e288c2ab87a50fd6355c4dd8b2504c60f7c522916d009218cc31b836f1465098e43387690846286419d82628aaf219c39d916d0a3f18cc31b802e8a0b219c2bc85730d5246dc88d842714460b4c3888505005d13d653f86c310ce203440182d5059a1e9451187110f9613d4282d16d0c6d134e7c4820b0002219c53f87550af61c745a0880d059a1f2c6868a190f4a1d54868857b0d862a1c3b28767103a182c293854f1a3613d422381010c6e313470a8abb0cda25ec4648b1d130e251c42f91d71b6a27b476c80e0895b00746bb802e893b434400e8e7123890c9e03383331879052e2cb820b0002219c3aa849d0ae612b41938ba70d6a3e24686814b082e2ccc5c788012432152c29244ad8eaa000424e84ad025646b427a84d31e4e3e2227ac57310ce360440182d505a6153c511802f0c66147c3368d1b14ae1c4481144d38b0a1c1438f871d1446295c6ab9029137618cc88f8af7148a12ce3028a32895b1b0c53f449d94fe0c8e36182398646161411c4323841600044338a7f14ca0c8c24e83b924462bdc1da8f891d4e19145f3847314ae1ad451181790e2216e48b691eb0c0512765328323148a00048db8a33093a191c111449d946629941918a450eaa00048db849d1f6a088a24ecfbb23050c8e105800110ce447c1d28645238e0c92111d1ad000229fc7c48a870f2a012452b89bb09162ebc6ab8b630e0a288c0e9834105aa2d4c00e82228473165c10580010eaa08e451983b924462bdc7c491ad06460c9e43386b5174e105c64c432390ce29fc319866d026e2e3440182cd0f9508e61bf820b000229fc3aa8239148a447c1d48f89091246b4511832314320c9403383330c1618cc28f8c0f0cda261409b8921064e1bca191c57910ce06045ee86b514ae1c44814863284730bb41bf91b7041600044338a7f0eaa0d4417080ad12f6245c11c8f89064628640c0834323364504169803f07960264450815a864727dc711871f144508e62cb837f10ce2ccc2bc864b0d6a1abc0c0922d1432388c511420b8002219c3aa820b1f1208e4599864b108908e6433884f19ca1a6434a8dc905a608e2151d1b7084d082e0008997150e0c8c382871d0e3e127451191ad14ae00041f282cd0ed2)))) (q (q (ReplayFast.packedGroup 6 0x29fc323884d06fe265c52982dd1506288c15c870f0eaa20943238b1f14ae1cac639848b037e270c4df8ec31432222450983d507ae03642018b55113e05942ea4141891e21ca018c7550002000c71e8bd5150e29fc541875d00621e9c361875b132e294c0a0908d148a093c30586350cda066a127c99714a6093c42641418eaa00040018e3d17aa2a1c53f8a830b0a00c44cb8a53104a1f143d386c30eb6050431a884d049e291488e82b3076228cc0f18a571dc2122c3868265023f32744dd8ec314be047c33b8b2507aa0b8c1728b4708962a6a0f1c46f0aea14942728c7506fa03dc39c803f1fea078c16f82a6849f20943d386c30b0a1a146508a11141e284c4de81eb139a18144f28ee105d20b9c5198a571c9a11bc2ba912b0a4a30bc4c590b10996001c43e874512f223b411785651c06076a0a0c7550002000c71e8bd5150e29fc541875d0b0a00c44cb8a530f4e1b0c3368fc71bce28445078bc3137a25b47e18a57028221341278a450c0a066c17482e71466186472685d508de21cc895898a849f44745cd846f0aea149427c800d08821c8484d4141904a182c325819b13da291406984608063000c16e8a7f104a050424d85270b0a2a0c3ad8e3d17aa2a1c00086850f8a1b0c018899714a632845088a0f142626f40f5860513ca0ba41738a3303da288c15c870f0fb6262c2b2823390f225da018c8250ade16143aa8a45059200c430586350d2e19b47e38a11141e2f0c4b685ed0996478c2a94031948a1b0c41285850eba1d544268b9b223a28cc2378ce9099613843368fc71bce283c17182e512da27342f685f50e8a18642ea88c911f2038401882328283000c71e8bd5150e2a0c0008755028107d631a85fe8283295c293803b0b0a165c53f86c30f4e3b84245870d138226fc658894b1426196452a811f0c6a027c4cb884d0bae294c8a88ca10d6229142b6911c823f1e9c361870d091632c477089c1129617140a089bf14262094851804d132e334c74e8a5281b30cd41998a53226e28ca023c11f1801000e3aa800101d603641338047000629943ca8a57091619645838a8714fe1b0c52991ad014628445e189bd1aae31cc51187051d2e33741928117148a29542e386390e72023484684792471000e2c28755000203ac06c8267160e2a1c023865914fe1d943b3881d0d9a294c8d68de703ea028c5088a0f178627fc4e68fc3208a295c70a90670af61c744738961049e000c34e8b41101a0e5c56e424f931e1b0c3e6871b185e42c44c5819503b621e4143804d196e304a001c0a314222f0c7e18a570e3a15ec529832f195229140f380a314222f0c7e18a5714a6283c4ff9045123616146f387650ece1b3468d84c708de006c04f8003091e088c519814f1e1e0b8c55782e51d460c2a001c0a3141e27fc8228e15116a28445e18fc30b0a379c2e48003009a0f5c04a404794fe1d5400080eb01b2099c5838a870eca1d9c40e8a53235a0c9c511832f049e011c532424f948a1e5452b848b0e220ab4141404794462a1c3b28767103a1b0c0fa804703e7355c52b4047903a2a1c511832f148a1d943b386cd0d861d5424d857b0e3a07cc23f848f0922346c105844708ca25fc0f580471f36283c4ff904520ce093c43c82e50082414c519424f8b0a062c19186170b41011e5228a870eca1d9c1ea83d7144e227c4fe8e15163a011c7e3818b064507ce40e8a870ece1d940fa85850d862d8c0ea824f041607cc0f5424f903a2a1c3b3876503ea2d8c0ea85850cea379c0f9c1f3000507d64df89bd14263e7c10541f387ae0f542c28a870ece20743618047049e3852023c3d7150e2074315839b208a47cc85d8a050cea27442ff81251459000e3b287671f3634745088a0f142e25fc4de89ff11122d8c82281f303ea075470a8f5f07f6234c41980470006169a197c6c3070e0f4c6508a11141e285c4de89ff1112355c52b879514ca07ac82282e905ce3854439898b091e2d8c0f981f507f50c9e5438a530eaa0c9c3ca8a65065e0c94522432f8e3e2dcc0a791f50bfe33742208322864f2a1c5298325148a1c7c5438cdd176e053c0a58117088229948fa85fe8297295c0a58322864b1c7c6508a0f009237a451942838d861bec68e858313760f3c4e6828306e90c8e39c8602855b291436186fb1a3a26ec4df89bd07aa0f5c4e68a131f3e3f1c1058a990bfe180c53288fb099604743a2823303161ce42728bd31b390a8e5db857b0e3a3a52133c0011f1203646114239822618ba06cc00101b218d43238a6519ca29fc30580eb14a646b433686c304a2066c0eecfeb1489066e2c3882507a6217c507896d099e3a0a0b9c0d306f503660758f8901b2000453f91ad03ba1a9435581730472066c2784239800229fc07580d91f1246b40ee86a50d5605cc52b8a870eca1d9c2938a5314ca082c5e1823904c719b47e1423994fe03ac52980d90a4e2a1c3b3876514ca082c4de897f0c1646b42058f89000218cc28f826304721c146394263950e294c519814f1e220f541eb889f055638520b9ca7f0d8646b454387650ece03ac7c4800101b215cc293860b14a61d543ca871d14ca102c105897f02e618cc28f82391466053c78883cf07ae43fc1318d25181e2862131c8250a4e00f4529875514460cbc785889f100e161470a854f00d2410425f42398c16) (q (ReplayFast.packedGroup 6 0x294426802b170e0a0a06bca5314320cd4511873119ce085c53f830f14f20cb452b870901ae2e1c2a5884910de45b437a454b8da6291206bca53066a36ec51140a9875e291406b80a908da1b4a06bc3af148a00ac5298a19066a288c1878a790d761cc467382ed0eaa335428b8aa313362a0c545861314fe1e9c36983d31eaa126c2c6866d105e40dc6d380d681530ebc5228fe906fe00ac1968a5314320cd4511830f030e1cc467380a90da620a41e980a514e6465c5bd8a15142e26a4444869107fe15541548525108a21bc391821d100e07840ef854b001e139c3e546d394a60f4c52b8a53061e495c365430f8ba6286419a8a230b16071c61380831b3e39320c3ca530e5e0c3c51183351432275c04091cb0b9e09d47268ce7030d0c3e3978a7914a60cb43988ce70e6a020c052802f0da61cdc43787971cfe213484e8281061d1cde4248adb075e184a39ac3150b7211b4726473389ca003a398c3bf01911cbe529832d0d961b4e65b8fab079e0f4c52283af06ee0c54189811b1e96085c8d646cb94f2294c196863d0d96020c0408a19066a288c3698bf315061bd4522861307a6132c7aa8a7f042e0a0472646f5810618f41d78b6905662124351802f0a2e119c8b285fe8da7020431e85d914ce3ae4309860716d23eb45cd46cb8c7a295c53c832d062a16d42dc8e4d1d72148430385ff108a054c34e840714e61d2c2a046a7a35a34a2326c1810b9a2672289c3df0302466c2e68b23133a0b4c5448a9c898331ac6df919a82cb05947004435870a3bb430386030a2645921c2c5b50b721a7428985fe86c31e7c0178ce70b6a049c42642c990320d842f742a590561cb4001873f22861d0214fca650b0e20ac39680031222245485f89d1132a0f6c3a08f8f0c322ff20cdc3d3104a217c0cd8a0f04562734797427b81b2294c3d986c30c6a191c532858719ca094430588250e5a000c13d89151262273c39f8f2f09ae3fac52283d3033608c4339838484f733943cc88610592339452282e1176228ca06cc0d9132e295c53c87b30e5a000c59e90af14c9036613d872d00061b2c50c80d9170e0ef426840d9920e288c4309137109e29244cb80d914660dfc5228fa314f109ee36589070036288c2bd8861104a1ecc39680030d86182c31a864719ca3c9c6e4864d14ca0944169879922a6161c40689970e0a29e436986a709821f2c13e82a5053e09ec0d18af9135a2c7457f8ae3122630e475d873f1e5e0a6421a918f1e822912260ca7914ca161c41287b30e5a000c36185270a9e13042238be914ee31a4216800b135a2c7457f8ae31ca63aec797918f127a2912369ca650b0e20943968003084e0f3c1ef866d148a217c85f82e905ce283c3378bf90e851b2e3658a570dea31aa365c8610d8620943698b330d36288c59e8a6503021ecc38886f5109e1b2c3fd857324151bd60c0834320f51b2e36586b48da72cf4532818110c21e5c2bc864b171644dc89d8a490cb228cc52b914514891b2e32c90228d5b455453946ab81a609821c2ca4514fe000c3a0822f0e7e3e3c26a8bfb070a3b1c54d46a9805e362418a85d723f11a96319851f15ee0b4c3c287df0855087610d821d0e460072351d131001d1a665d2861306351a5e14087508d2b03a4550465789d21d2a311c77503621b7a2fec0f5152e30aa2fdd1090be708fc8d78f8d0bf632ba2eac4ef1f190b3e16783a5047e1fa22d5d263007e19e42ff459d89de1a0c197459ba23e44d22c1c81f0c4e31da2acc5590e9515b63a58f5d0ab30a04017455781ee444c074455390aa3efc34545058ab21ebc6428b5489f3484c68c44f58d761eac6ef42fb8bfa26bc4ff896f162e20dc07a881f0b1e009c17d895508ba1b8a269c9af13fe48da0bdcb9702f60e9c3fc444180321c842b785d11af236ac6a644098cda185c6a043e58cda16342458a8e870713bc2ff437189c217fa197c51f064f13bc192c6390bfd0c1e1d283a721d50b7e14085fe855b0ef406042a781e2181a127c70f144507c627890a8816306fc2388a7f00062a0c50c8a230f4e0ccc38782a7049e2c7c5399197086632b48cf9159142207540eb81f1118226f44c591ed0161093e12785b8854f06fc511800314fe01741338b1f049e42a2133ca830e1e1e9c50c8a73232e10cc656919f22b228440ea81d7015f07c446089bd015e262c8f641bf88e243b43908267163e194484b805d20ae2a3437a875514d6068c92581bf14fe2a0c51991970d861e9c412903d1422283c48d8bc3139a1cfc2658de1060e11fc40c85c0850721bc42441bf8062099c32890970e4211c45468eed20ae1d542d88b1f14fe2a0c5198a1914e61b0c3d3833114a624f45218a45195a283c4e6873f099606fc30342678062249c13390971dda42a440e872108e2415c53d87a10a2e36bc81e8a87141e27fc41a8a730c22181a133c72104ce27d2127c60b14fe2a0c543824f1a8219b427842678c16172c127ca7f15062a1c8cb8d40837f0b842e58a7f00062a0c50c8a73232e1e9c2c68da70d86497a018c72122f9000e3aa8001000638f45ea8a8700622994323884d037e265c52982dd14fe20943238a83163e295c3868c73091626fc7618a1307a640f47e38a450cb244741d985ff0c06138427280f706e21ce48c0803e837f1d5400080031c7a2f54543803114ca) (ReplayFast.packedGroup 6 0xf4c05fc6bb1d1102f605f863d026202f4005809520a21e04426854b0786336c1358275086a16e42d885d90186031455f87e7044a474a098c131017e339c31e800b104e295c539858d1ad20f3c46a4131817a002c04a80bf0f0221341bf911d024e294c52b8a3314f229cc8cb88270b1a04c402e85b9088e0f4446a86bb178a3b3c0fd898907ae0f540ca900905f20c7a098c58d104e002c8cb8a73012a28cc52b8a5307a2235435d8bc51d9e07ec4c483d707aa06548048b6b1e1e3152093c2810aae181a05fc00b061d02f600580bd024e182c05f4127817a1c4c005886f026235ac4228755154604042a58127023a16e475c8daf14a6295c5418a4514e60f4c0ff856321c6284c50a888b13ca26a430784868263025479540bd801621bc7028713017902fe5298a57150629145399197246102f652b8a8314f229fc53991971955002e005855d001602fc58480bc817f218432385cb078102f604a800b1fd62f6c521864714a628cc5228cf105c20e041e980bf1d1216e475c8feb0c8e025430384d11f7604743cc83c28017191c00585cb012a2c7c4f885b108c602f452291d914a628cc170882907020f4c05f807f00ea00641a281a1014902fe519805d14323bb41988305122e2c747ca826110b102f632385cb0b62118c23689f1163e447442682030a5e01fc03a83bf06c2174c004827704e615bc31c85ff0d6204c405f80bd098e221c39342038b6211b419b8eed077d002e04a8a530c8e002c5418a5717be29141e98a33070220a45418a5704062844507892f2412034c30186590e1a1eac6e3420395061eac650400b9506295c323800b082a2f7c101400b9506295c3238a790016173484f85b100fe111c24c87ab215a122c3aa80031042213458883852239002e5418a5717be191c18c8241109a33d400544158b9a1052101c79d0c8e0c64775884d040617960788a6a8ba7213440591f08a97049c08e85218b723ae43034325909a0ecc88e8eed0b5a21dc7b28ce909c600fc136c3eb02b50906702864706320c9410b400b801600b429085b91dda0214120400b805e09b41bd91f10dfa3bb487d800b01c914be702818f107e463221aceb90ea10e1614083851ffa01d220ac5b115be11cc373918c878315ec9178cbe877f44741b08e3110990cde7768337024e0ec40429244866f085c87b802924890c9615380f11d72459430142038c06080c8b243198c8e447421a8adb1c823acc3034283a2261d2a0b2c15f02c903fe07f85b48407181c7198602801308ec7ab86fd001107367c08282830f196c34540ff8c2617942d84039801a37ac00580391aca1bf2072c4eb0649035e32c824a812b025452980e50406035c1bf83af1c9a210c20a884101fe39341018843015228641d78a4507820efc1bf8187014a29ca0c3c3d31052061a054c081015103fe10180ff17b62a0c52b8bdf0502184c1c240ff948a0f4c4148a7316f6285c444852f1432275c04085b91d722e9206bc0e501fe035c32385cb21ce085a06bd1cb1432294c539816b01ca080c396886f0f02035c4268a790c1618f467388270cba032451186bb0e1616348f3868d134e268c5e18b1d13b236d4752802323ed03fe0728a53012a03fc19b8647109a085c775878f0f1a020c18c8315067a073400690fa866f21bc10140ff94ae472c50c8bdb0f0229cc426816b0c1618f467388270cba03243468a23134e268c00988c1163a02cc752885900ba29141e7821281cb03943238a7314a6339c1df91cb143205ac53f863d0c16197434689a3163a4552072c0ff214a03fc5298a19066e03941df83c1014a294c07f8a19066e039420a8a79075e291452b8a5305ba328450889bd0d4d105672683af0f3611cc0d6ce870b7103965418a7f082a29e40d685cb13f2039452283d31b0a288c0dc9250835b33c453c82dd1506000c53f871301ca29141e98ca11b0a28440d68a2281cb29e416e8a7f104a2a0c8b180e5144633dc6c284f793c20f3c4e689fb2001039619e873124a206e418a86a30482039400586f4882b0b745418003184e2c7c5118a570e3231444f188f1177a068c73c9124866f2fcc07fc0ff0102472c2e98e4d01520c3e52b8a790a8229ca0d6c9b11926494207fc0ff143229cc5298095035a0ebc522837f05ba14bc49f8b1d0cc6216a0d6c28301ff28645398a7f14a6025441280ff06fe0ebc52283d3030f2e8c29740ff81fe035c53c849b0f9a29cc5298a1902d629fc4268799170e1e5c080808306320c5419e8a23039a3bf4006818b232e06b45228fe70fc21fdc0c341ad83fe28445098a15178606b44d48ef10d22224c8138c1d0cc1061e8f8837b200203c41e784f70cfa2b3c87140ff94fe29cc5298a1902d6025407f837f075e29141e9841481ff17644268f93170d035e3c8894521b61bb4426802b005a0c446d040a988da3f2a04aca53061e0cb40c3808d0152275c61291cb04ea29147268ce7012a416419583cf2252063c3658a7314ae20a42c688d4812b02a404091cb13ae09d467383c11c9a309404f8a53061e061c04682ed03ce0c040dc83370b72248c23388b5008248e404a812f01fe1b2a054ca53065a286419a8a230e6202a4726802f01060c52054c32d14a6286419a8a230e62339c05483150e6a0ebc2a540a98056294c50c833514461cc467380a901ae))) (q (q (ReplayFast.packedGroup 6 0x42a1a7c6bb1f623f1c4d78b2516d601ec71f834b056209744f189bd13160d3c22d876b0db90d3e3178e7b0f59097662f825c86972a6444f8abb0836116c53442038d763ec47e385851d3a2d5444f88a3032a26ec4f0898b017e244c4bd89171c7e0c3a0caca9912c6228c35d8585135e29844b78d4f017e114c48286dd0a061372039cedf001629942c28a7915060d4400482ed00e6080c413866d14222f0c4de8a8b19f2262c27a819505d601347cc43199caa2a6402889631df10ace1408524848306540ed420380e6209c42b83cf1ad2339418c411f8fb6317c1c44073875e18d415982170f1e03c410181fd1ae218e401f40098012290c0058cf115160b74529800314fe2a0c5328a79148a0f4c6508d85105e284450989bd03d6016c05a82e705d2305202cc2e320110026004800b0d0a0214001849b19e22a2c5298a7f1506299416e8a791466209464f84330b0a01cc5088a0f142626c402c89e5183225dc82d407394fe161454182dd104a10cc7e38fb11d3a2a6401b88a312c623b402c89bb016a40248fe8b75139d01664d7896f14ee114c05f403987e23df2004c00b1516294c0018a7f1506299416e8a79104a0164511800917360acc305866d220e3f1a004ccf5001200e202cc8251b0a13dc6f8403999ea2a2c01c8c4b00b2068c57c89ad163a40f47e3811e80b30ebc02c4039875e09dc01c8a1e80b33dcc01cc31306960162004c3af19ca18d47fb8009007201cc02c423992e60902042c00b010a294c1a78238866f0ebc19b434f95061eac52b870d0f0e29942c28bdf091606b40c79191190229141bf8265193a1cac1e98ca10cee079c6758a11141e26f449791390e020d941439008866f2e6c672823f248508e653c800b14ca40843898a8314ae294c042858504720f3c1e98a451ad2339418c8a330f561aec694902313762144192c9af164a25bc2b88afa8473002c5328a570b0a29e48108a830d0a20c43d5916f1a5242bc4dd876d0ed62c9462682390b490c7e078802e86330ebc6389115042d0c3e20d903484e719e401f426b8e5a2a8c560837701a603b47bc85f484bb07943ed40f7807e03dc301424188360902123c58708b63c4a120c5651c021f72116caa30ab1080e31a81f5050213a488e802f064603c487b41cd848e44d20d6c7870b3a18d40c785ab05024472042c08514fd063e31a884c810b02145418a570f52294c5228ca11a92284208fc65903e902165418a570e1a2a0c52b800b14ca29fc412858504ca1ea40c78a3314a602143618c730916047a0d0ca6b108206820c7c08514ae2a0c3868a5714fe45b424580c322423b0a098d03f1431030e2f282b2812b151c300408580161c4c5298a79000629fc52b8cf115062994842882518160b74282858520fe3c644da89af096e19dc0898b3113c240d202cc059010e37aa005c0850016030c04a878717da2c9c4374095810a030c04a8a3314a6002c0018a7f235a20943618131148a0b841e98c6719423d445088ee7122a132c32890970bd6184a098c0850186002c3ce834f10dd030e0058a73012a28cc5298085031e1e1c5f6886f01862914170838110520f4c0988ea5141e24bc1b282270ea21d3488487e7022e1bbc23984f28263025452980c3001602140c78bed10de1e1c31e8eeb19c606b42358a4507a620a451983810f0e295c539848b24ca2dec5528a19141e02344978ee724121c7c69a80d319ba01fc91c40c3801629cc0c781310cba209c0428bed10de1e1c52b809509160f448718bc3079e28440618fc6831f02545198a53000629fc412818f148a0b841e991ad19421b0c6338f511422245406984cb0bd618f4303418f801602143ce886f14ae1e440058085235a29fc3618825000629cc8cb8cad0a562844507858d137a273431e8baf1aae1cfc3828a230996045c66e847681ff068c67d40c38f4a030c2c083b1223a0ecc6d08d730e3e055205fc2e3084102f61708e1d1bb223f475a8896810b02545198a53010a29141c083d310520b840058a7314f202f48cb8ee703fe37cc5078a19125e482406980bf0b9e18f407f86070c0613bc3408a3f029a2a4a0c4c0d30529030e42c83cf1fad02160058a7314f202545198a53017a465c0428e05026221bc413867d0b1a1e040618a11141e285c5e18b7512da222435d8173031e097450c91d71b22354c1ea8d4e82e738143058ce7108617bc11f81728187002c702886f0f0204c4413809510b216041e78fd71ad244741d988431c86062492240858016465c53c80951466294c1a880bd000629fc6788825039a2844507896d139a02142c68b75122a0b9406183d507ae080c26b84d51535080e41286d11ba5030e04a8a33039a284453f8825010a163448a82e514a62dd450b8889141e27344d8800306a2126c2cb91ad0e821cfc26b887910e623f44a78af3194e1b8c17a82f107f5021650b8889142a26a4005919714e602545198a530b2e20c431e818f14320cc40b58085079e36446d980c2839b29fc412800b232e481a0c4c46d0aee062419285b881870e4c061418f8b9e063c2da911d00fe0732042c1310c7a0254101911d076611b40c785b91dda021411642038c7a07340d0c0f106ed04c631e8e0510de1e0442681272239031675c861281871a347788630817b02f4098809514a628cc53c8a4505c2) (ReplayFast.packedGroup 6 0x3a3202bd11900ae190c5354009801600245298a650216021453c807117e628cc52282e107a6464435d878110c207ac2c28a110c0a2d144c48a23018201ca085c00b14ca294c00491ad021601c4522866d0285042e0058a6514a6042c0ee41438b0e29fc36183d3104a000c0cd90bf10be186417382e9141e2734152410b94fe46b413d800317e628cc17086c307a620940f585851262273c85f92030e7e196406984cb0c0103fe4d78b2512de15c437140858f02218404240df89ca1492042c845010a18d2061c679192d0306413866d04c6217c52b87a50af61c8c401408597e61e044308feb161e21140608ce3010a3392060c86120a2128c80c408584ea44243a8829d09e501ce430863520a101c67f58008808f29fc41280030f5607b4511824f18a227844ef89cd163a3cbc65d8ca1044e0f3c8008a4480130024042800b00e60cb406180df0f0e294c5418a65148a46441e987ab10ae28445098a171236279444480ff23b228cc390804719ba33ec3778a19038a11942e880190182350c03880cc81ff1e1c196810303da1c145118335057228643ed91110aaa00ac325846f042e3b8c7f9852506fe0c4427383ff1a86057431640df8016294c5418a65000629fc16e8a450b0a32845078a1313ca037c51986c30c09037e0f68a23066a314450c87051636444401580c0818701cc004808501861e1c0a1833714463c3c51940c386a201cc1968009010a126c342800b14a62a0c532800314fe0b742c288250f8a030c51983311e1e286451185d100321c847e8911d01be44143368a0f1426379c4b689cd13ca0b8c267824d1e5e0a6426b81da81bf2094085818f141e29ac4e680f123c23cba061c003075e34dc1898a23113a29b40614073801202140058a53150629942c28073148a46441e981650f5632845088a0f1426285c48d89e5111203fc0ca8a3307020b840cc8cd10c0a319c7b480df10e106563d5872d148a0f4c3668831020607b43828a23057229b479d8c5f205a193a07fc787148a18d40c7808f06fe393451980ff23b105965298a4507a6002c53285851506000c53f82dd1eb228445078a13142e27344f288890d863cbc794860503d6288c5198359211e309c1fd83fd143239345e284fb02c901ce0058a650b0a2a0c52980090d9a021424d8685106206843968787035a050c19b866d1446093c51980730f56441415c8a6d1422283c505891b137a25b4284898b032a159429385290f9249a40698f6483430d440058a650b0a2a0c5298009010a126c342800314fe0b7441287c5034219b47e38a6d1bce283c5098a2312da27344f28d37099e093479782991466135c0cb81db85ca21cc43e89731202159457987d8834329fc0058a5315060b743618825000629943668831021628445078a13142e25fc0f589cd13ca22241268f29144634dc519858509361a145e28af1168e31342d28a190a02017403482f70ba23494317815d056e100a0cac97512ee25c405f8e070ef5050e3c387211a02185208fcf3903c903fe668872101fd042e31a9025056a0f3c0d08b9b031e0ec488e857508de078c2708524811f15d423782b280e71e1c5ad874d19ca31d47a18eea8073209c33885310bd900460a18fc08013021424d8685001600248c88a531506299453c8a450b0a3b7c6508a11141e284c4de89e50022280451182b90fb6317c35d898b1d7642c44b7856505d208ca008ca831942284c4f28a11137a26c45078a790936079c54586bb19f2262c01090b112de181417382e910e621f446f897311da06cc0ed8af905621122004c009010a126c342800b14a62a0c5328a790b0a3b7c0398a33007228445078a13142e26c44de89e511122a2c35d8b7f19f2262c858847f03a60654085811f104e29840f5808f05ca174443a88e903b60ae40d78010832b28cc53c8a5300160cb41988f0f1432288c00c820914ba111c1e386dd0eaa1d4208fc9bd14a628cc35d90b1150633e40e98b7f08fe26c403d8bc31236002c532872d09361a14085811f102638fc1a5825d05520ae45118131068a0064104821b088e15aa098ca650b0a04c208fc9bd0d7642c4085898b19f226c403d858514c206540f583d705ca21d447481db0572047a047c66d104e28445e1891b12fe299450c8f990cde019c5a3808f1f4a3a32085c3d505623cec3eb876d04b900e6519800b14ca161453c8a8314a600240428a8b0d7600e419683311e1e286451185d10032033c08585270cea42c4248908d007e270425a894b1b81042e04280091f8e0cb42e88019019e080c7878a8b0c6a126c342800b021626ec5bf8cf908fe074c10483c703ea0a9c31c8aa32361042e7d88fc70e5a26bc5b5810b102608e2101c63504fa080c661423980f60cb401b889f069623b44b98023072a01a42b28309034606a40ed8cf9137a278c3ed82a907ea086c42e81e1040719641c1803e82173a740ca40398d76161401c8675232900e639682031026126c3428831069e25044dd89e119f200e41ea82b11ef63cec1c9825c8073204c7d88fc709361a1444f810b10ba0f3c6b48239136e248471f841b1e521f5c01c90088473227c4b986bb0c6a126c342807b0696008c0808565154600bc3ed85750502149415c844720120634370410b913e204c428810b04720c3c012898115960d2a085ce3f1652)) (q (ReplayFast.packedGroup 6 0x1e1c00086bd003a080c775820993aa190c320828b241a11d43a591b114a2154484386088407000459983bb08321a5c140829b174a086a0fac5f309de1a0a0f2c2ad1dd5078e3c3800120ae013a0edc4e50c25073e6738216835b00041dc80830c7a085a0d0c00107be3d020cdc93d1dda000449e83df0752345c6b48ce7042e16e4027846301d906662c3860d1e91065631e818481ef0e0c07b418f830a00043218641154600bc11f85fa830b00041d4884d042e0a9c27787471f1a3d02062c0c50b69038e00083410ade15d48db80e282cb0f7c455410b810a0002081c0010c6a2d6206bcc4901ae34b2060c84b000102160c286c880e7265c000406b9ece0002023c00110ca191c5cc92110d7a265c792827918962ccc30990d8808b16243a04025964a01c473d8dce8017000c72d40099c263a844b740079f8610bc5204001801600240238001000e01145298a7314ca1834413865d004a29e403988270cba3a940358a4480e7161c3c08a11141e25fc4b685a10bda111c26586ef0e3e23fa035c78110aa21643d283cf00d601ca012c587104e28cc53987cd018200945228ea505c2314c50740258c1a209c32e8351004a283c50a8165010900961a8860d0b0e209c32e90c3213221640428941134a395c346868b16ca0fe485b8025048e25ec7a483f7247d02165928e7b0109030630688270cba2b244bd8981164a2c7456589a52132395c3468e0f157a1aec38481b115f5021659285870b42114c5308dcf00e101ce074846080d72f846b9871f01810116000804515fa001c0058a650b0e209c0048a730c1a1974529804700e629140818ea514ea283c2659070808b29e4003800b14ca161c413800914e6183432e8a5305da00043968073148a3a944458a11141e2854337897f12da26a42d185a11b7a27b42f6848108a6011429484db00d622cc4b54073800e002c5328587001229cc306865d075e3d244bd89a30b46120402e90951431001e00080470012002c003810b00e6474c08587810e3e33746408cfb0dde2f845d281c508ca34d427786430cf621340428bcb0287039c34040738f022bf4081871d14ea0a0490690db1c6a01ca003c001008e002c5298a6514f2042c522882907a6001c51982e1028622b435d87f4828700248cb4007808e00040858a4514f2294c3e6800900161aec8cb814309f60f4c4568a15135228444148a6514e607ac2c284c511aa2f1417482e7091e001c4bc8567101e1a440b588ad14222f0c4148a6514e607ac2c284c50b860ba4173887a8287011c000810b148a002452983d3115a28544d487811c9a436c3058643090200bc50c833f0626386c2748ba482171e042ab810b0c82049a085cf65223a0ddc1bd83eb047e00fc01784ef0c860a9a042c07b0c0601ce321802e800329fc004800b000229945398a5300e619743068587010a28cc8d691550286379c5078a15021605964d4865e810b29942c38a730c1a197453f8825235a1b0c8aa81431bce178c5078a4501a627341d791e10e8101ce004800b0002294c0398a4507a629fc4128a65235a1b0c7cd8a11141e28544e689a90e8208c41158085232e25fc1e98a6514e6245417485e102c7187c6ff407394fe2094004800b0002299453980730d9a058c51991ad0d86465c0218cad0b0a2844507852b178a25fc5e189cd0b821cfc2478af1017e31344b2861f09b1058e53f80470012002c0008a6514e6294c03987910d9a2e6c30586430c82088c0178a19116e07247b98d6f12fa46b402e908d0d863d448cb8d8b0a4e2bc466b410b92da20ac2c385ed00e2135c05f88cc80e3161c592807080e70024539800b14ca01cc53c80470002294c3e6860d0b0e197453f8825235a45546f38bff0bc628445078a150cde01444bf89cd135236f42d082991e5e197c3458453204e065c1148a9a80e729fc004800b14ca01cc042c819008501ce005800914ca000453f8cf114f246b4026c82514e6465c0218c09195a2f140268a11141e25fc5e189cd1b7a298c797873f091e065c818407192da168c8dc89ec80af44bc5d989d4808f0024005886f008e29cc5418a651dbe01c43c388450c16021402b88270cba21546fd8072810b011c004886f00e21e1c4228b0f02562bf400591d902160f0a03dc64105bd01c653c86bb15163b7c0058a65150600245398a53008e21bc8cb85850e0e32c4038848f092228cc72c8a39058229144d8897f00f636f444b80bf09ea021459081651426285450b89e5135222240b183d707aa0d2a0b1ca8314f2002c5328a53058226f467c81d3178639a40468a331676295c383818f1432058c1968f0f0656288c846801909de0e0c52e8643209d058e1608bc31cd216144bf8dbd136201ec4de86bb032a058c407809308021f4c25c41959c021eb420087db0d1239ea0c7cebf0dc905967d88cc3069502164138829010a2912085c27517d503063c3874d0e96271c9068ee2810b2d6c1168643076603c415383ed109d01c67f286430c8243c2023c00910de002c5298a8314ca01c453f86c3104a000c5399197195a320c2c28073141e295c5228047096501c6005800914a62a2c53c8a7f0d86000c5418a73232e32b48cf82c322b241fc5078a1503260adc4d4807080e71b3488c8a710c162cd45194071904a299453991970b0a073c7e7896f009a) (ReplayFast.packedGroup 6 0x3a343bc85a481c7009c449897910e615a42268485093d03660788d6d0aad03060108324816b219c16a83410466087488981e1149646ea042c0211e6101ce2ff84e90645016e1d3821a809f18ac746404786c6389428f4021903a0006000804f132e013c0858001009e219401080730c8e48445cc8a43144628cc53c88a7148a0b8402d8a83008e163462240738002013c425807314f229945198cf1150600845118a7f1cc226b4571882505ba2bac11385850042288c73089ad015a068452240738002013c425807280f71f7c213407394f233c40398a7f0006299451980211446013c000858704f601ec1998a1918d6295c38b8af505e612da03dca7f0b0e00845118001009e09ec0ee81af05c202b44d689171c3e318c52b8c6b143101ae7c6803f02f2109202bc0b514fd013e000804f00d60cec03d800110c6015c8178f4f1ab6148c329407b80020ee4431906b1b463ac2035c04f00022cf4539804f00d601cc532860d0b1a28cc00088630f2201ec52282e1010a29fc52186c303f62a5438e900e816b46b4361829e810b00044318021161e41448868b3280f734cc000406b8002013c0b68a3319e2013c000886300d60594522406b80d61634539865d009e00040b68a7f104a0b8430280ad1cbe26244bd894d167a299414f80b50c1a086473487bb0f7201845cf80dd19a501ae039804f94e601ac03d8a7f1506021432e8c49142225fc02780011ac201742d480b58b1a29cc6fa8a64810b01ec53f800300d6013c00086c90392358402e833b077200845118a8313aa21348cb879b049e467c67f915903de099a03dc06b009e000436481c90382358402e833b077229cc77585a90c16275453282030b0e06642bf406b80d629fc412800305ba29cc0108a832116283c4e691d90342089c797406b9466013c010806b23b2209c8cb804f0f0e1b34539800107520f7c49e8d69109a03a4069860b19ce1e942f18a651b623f1a035c021030a4762027ca79004228045398a830002013c36481a300d6000c53f8cf11886422a035c04f004200043648efd0342291441481a31ac229e45008a830f561aec02e8001077229cc0108a230cc6215450889b112fe2f0c4de8e531d76262c858806b20d606b450c91ed1f3101ae5328af9183e3102027ca3314f229cc0108a231506013c5558a7e809f29e4027802123b229cc541818f0b1a209c00083a907be345c6b48663127a034c3d584f50e0e178c532860b1c86066a010c00100d6265c000802100d61e4438f8fdb10c60b5411c8b8f143501ce0008863045901ae0358a65004200040b68cf114f200041a08585004205b453f882501d60b5443187b3215e036452b91970e462e3c5998bd908560f3c1ef91b7217e29146c082e1170e104c519406b8042016e59e8000804300040108777146601ac16e8a7f0006016c53286cd0d8601cc336807b10ca409452282e1053d01ee33686c3104a2a0c53986ad0f6a183459a4073800200843bb8a3300d60b7402d8a650b0a265c8cb819f147901ae01080011a06016c8cb8a7314ca1b345418777146601ac413860d220a2f7c59a406b8f0e000468181d903c9016e01081e3037e29fc52b8a831dc240440398a728043008453f8003010a165c000834114f21aec54581e700b61634336807b10ca45dc52280b500d628ca05aca7f104a000c54187ab05c218148518045217e26ec2488231045e0f6c05a407b8cda29fc0018a830f5629e435d8a8b14e61ab459d919f058609fc83f843322b2283c5098193050e094c247896d139a27940db405b8b2e2a0c0238a73232e2cec845907f0866283c57782088043021454187ab151629e40f3800107de013c9088a73232e03040ca8a45105221545088a13136226f44f2905d00f61d54551805b02021aec0108d3b0db901ee31e8001109a2ccc140807b08da14942a191b081830004042921114e629e4545804f09362a0c3d586bb0b1a209c8828fe3104228445078a1303a6124424789b112da2794717896f0b1a000490891970682030451983b90192368c0e740c18b2e00041708a21017e29140d1896507520f7c2fb817304d62132042ca830f5629e435d8a650b0a03040018a7f048e299453c8a830f56030400190af14ae29fc412858500020d0435d8a8b03ce21940719177148a021431a8103227628cc17086050e4a01144c489bb092208c41178131016b402405a4085800219b414f82e1010a28ca060ca650b0a2a0c3d58a790d762a2c000804f018229cc8cb87071962063c2478a45105228e442a84f5146628445098a1505d20b9c04b89b112fe26f44f289a910f228646de905d004222e444b424794e61c1c026423b904e08ea027ca830002295c0278a65018229cc8cb8b2a847719b44e942398002218c3c8857c81b3000406c8a7e846705e41f38428845b1af43cc8b8713aa2f8a10dcf8d084d08264e68d2c837f078c0df419b833600020ecc1d90411067e00083df127a03c40d087c514d6464c4ea86410bf20714880823b033d08263c38185041200043c38eeb16660eec1de8281045a46c452884070705085e72b868b0d1a42dc0118ef2830b1e1c000818513aa19040fa41d980022b44390801919ba1bbc0ec84651a85080e00083b90f0e3bac87a8d5b0a2a194a0f2c18f00020d04101872119f607144ea81e48407))))) (q (q (q (ReplayFast.packedGroup 6 0x273a101c0210146467c5078ded118904f601086bb05c201241c689a11376283c2dd8f63185e040c79e81a9201104ee010865d163a21644a387730eea1844013822912d62a6409d820323910416010887f119e225c32e86bb020a26944dd8a0f1ec6040c42c902711d62a62082c02112a61aec4d781051c2625bc22e90791c3904164b68b6b135e04f417b82f5194e402a02fc00100421aec5198a87148a0b84024838d1376283c7b181031e7a228c01b8a99115e240402f821b106e375c2dd8a0313fa10e448a892d1b7204141b9421b80420e3417087750452207c31389fd18762e4c49681050dd5017e0008021150e28cc522838d043608a441b8dd70b76280c02f81b113621142114c7750f45086e010838d05c2189c0318c3a843313c434980f7050234e20dbd0d1226606da0ecc86703b1082606c81fb0baa181a103c12701b22a72101c0210b26184426d85f083f703647ce81278c761e0c09341f9804218448e441e58cb218220f1c60b18d5077688982ca83b346ec82685791a71073e0108775106e097c36f41bf90ce1a6c326911e836f172c685925d222506b64339113100620142b985de834319647ef419f804216342c7859109e221d47ef8ed91791066e6868c6b09822c4c8db878505a6361a0cac10b100505b63a689ef100a0a4c16b412d825a1a7c3014113804206a436782f5183a25ba085c9670e9503fe89a803e819b09440d88fa51626330402e80530dc503060898115061502d60bf805a814f219c1a181810b9a45041a680cf007d025608a86df097a097c73b408580423af200ac00123d2021400a83ef14ca28cc53c800100421aec5438a730c42465c2c28edd178a2c3442c9099126e24ea042c00114a600545398a87146629943108f1f13fa2c7429e835c809f00040108a73150e465c41c4017800200845438eb70dc5005653c86bb14ca28cc00a8a57210a1c2400b804f0b0a008489e404f80021f343428a870b0a008438486bb01822b540b2891318d202144ac89bb0c5226b43ba806116322bec0d480e2802f1c2435d8a65002e206417882f3165d005e00087090d76299440c80c113762c644ac82e1148a2a1c3e68017165a12dc2d28b2f14461d5400187750ee625fc0d18a9114a60f7c5a980b4802f000401082e505c6206438486bb14ca2a1c342806905f20bdc53e8fe10c52280c58b80e2802b29945198a79014e005c2c2800100420cb435d8a6514662a1c48989ad009e188c00a404f8002008435d8913122e27f4543870b1446013c04286d50db2364c1848a5306fe0e3443382d508460f7c522404f804201740338a190ba2006469780cd08fe02340374015800200845438a650d76244c4bd8a81122e27f44d6896f137623bc24d8a330f9a005404285a30c16013c0a78ba1106d013e19686bb18d628641998a230e46434468582d50eaa1e9436f8d2120b9005600086bb150e01a4033806105fe2aec370888f121624942cf8e8d002a3c7c19c8e5303aa0afc1034017800215ec24d86bb14ca2a1c40c82e105c60b9417882f305de291407f87050e16288c0278775186a114c05f88731272259444689230156111c00b809514a60cc450c85d120ea401a04ac00104a2147c5118a45065a2a1c1f7886707be434468582d506c60ce461884292226145c0ae809514fd02ae0108c32812b1e941f78095118202ac046840f203615442ff409580421dd44e78a1115d23cbc68c8d75045200cc1ee885e809f0004010870b144615ec35d8a87009e1d5400187730daa43442d28a5312f625fc5e28331163a280c5138a1917823c7c42c85d11a5e401c2ab860b0cb20252027c021009e280c41e862b1d1a30d2027c9b112fe1b8c02785a281ff000401082ef05e60bc417282e310321aec5328a87165e03fc74687751d6e12e207fc001004220641798a870c56168c4bf8a031e2d029e000802114f21aec5328a33150e03fc0538775073a06c4181891d122e246c565891314061b8c2cc883c814f03fc53c8a65014e1c2c5328a3300020084543818509361aec0f58585178a28444b78913117e26244dd897b208e2a0455d889115222a6452987bf2132215c32c828d1a1a1c0c50c85bf03f103fe000802114f22994053870b14461c142bd86bb14662a1c07f8775073a06c458b8a031362246c371830b088e019c50c85d11a3d03fe5198a7914ca029c3858705000200845438a7914ca042c40c8bc501fd042e01082e31032008c78b862b00d2042c0b640ff80020b941718819144629e435d8a65150e3a3407f8a53032a16944bf8a03152218a478f4195800220642bd8a65150e01740338a190ba200646979007068a0334264847f0926023423d85c509f62f0c54840ff8002008417182e51d1a0b8452288191446126c43390d105aa0f7c1a08755233630c421480ff143213ec0ae88bf00ce2244059418f8c523ffa0c2c021073e18ac0348c3a821700841cf862b0216168a0b9c39d036216ea053ca79014e28ca0b6cb83148d05961cf862b00d22462085c98512fe2484501830b0db620f2053c0010042161435d8a87178a029c4c489bb141e411c081889f021607ac4898a03135a2c5c78b8e811125042e2c286bb05c60b9472a8a9b0b8a1c542298cd3035e26cc5a3410380421efc5ca40a7804226bc59289ff014e25bc58b8f1705ca) (q (ReplayFast.packedGroup 6 0x12c17f8439129a0dfc630829e8097288c0d7858d0cda09ac17182e507be01ec02580bf112e0e7c2808a0313fa246c7f08947085e315203dc86716260b4c1d2807a83f7163453c86bb00be0b548688a5719661e941ef81d882871634336826b0ee61dd43aa86bb0c1620cc30e8229112e23a40a18a23035e012c05f8c8705e9012e5118867085a123c0258a57003e1afc28989ad1d322862025c8670b963f7c2bd804b24ba31ac6ca817f2226006c50684048287163433686bb03ce434452b8bf7091632cc1478241058102f62c6866d0d7628cc1358a45017a0b8451c861d1d121ef46f1411384d629e43b987750d76017c3428a33002a165c2788209148a0b8402489bb141e42c40818143144606bc4f48171170a245c456811305e616f437f414394f209ac519801500be13c41048a45009226ec50781030d7642c44ac87730eea1d54342859705aa434452b8d2909161e9437f91bb0aaa044c5c286db093d044e1358a33148a0e341708e771aaa042448b892d05e636e41dc858f0b22064c1ed8a9a817b28cc1358a4523320b845c28a0313fa06a417c892d0b2602f202fc3bb002a29e402f81130f9a09ac0a78a5314e628cc2cb870b028628445078a17123627fc444836501ea207c69e810510fe1b5c48588b106060c2c83982e51d1d050e3858a2304d6294c5398a330b2e465c0ff827f056229141e787a5235a36a4165812b0c22232a095c12701b2101c7128377005e04ac07b860709d213bc0a1411380be09e4135814f14a629cc5198a79232e1aec0898a11141e285c4de89ff111242c4082924915320f543df8f7b21f1044e35d87cd08ee1144209811309b2228c2138d930b7624245018a09036206a415e89bd11121c54201848f1caa2af405f85910c4a0ea209dc9690145044e3b987750eaa114423b8cc30562136455e8a990f4a224c0828583141215544448ed280bf017c1dd410586ca03d440f8aba80bf0054519805f232e29cc53c826b0b2e1aec3848105000629fc8d68cad217a284450786250c4e26c44ff89cd09660d945748893004e044c4aa8c04820b0414522870b14461c24382919714e609ac09e87750ee61b5c09d8a0f142a27fc4b689a9103e224444988c9148a295c3e6919714e609ac05b820714321844226820d01c2141209dc3ef04fe0f3c09d81fb103e189c2c684b713f904163858a230e12295c382919714e609ac17080491312283c23b827f08260ac405b841f0df2286450185c707ba246c8f681a91601017e1dd919714e629e400a8a3304d6165c02f8351020a04f453f91ad195a283c4ff821a827b0d441f7852f13fa2c7413f83cf03f6184409e452f998e348c3058208820b0d441f7826b000604144fe8b1d04fe0f3c09d81fb0c4e04f62c684b6820b09ac001881f04521dcc3ba83510f9a165c1ef813b14222f0c103861107a20414514413b8ee61dd4449875f06a21f341f784770826227c1c081fb192204ea02fca3304d6291402f875f027911360198161204e1a3a09dc2290cba18443b9877508ee104c813813b1532268c226452b934e284423b8413204e2a64226c3810d1d085e4d88c2b0dbe1b7444b81a9089a387405f82f88043008410b404580420112012c02100490026010800880e3008403842c980420b22291c02124b502f601080bc889f008422742fb80420bea269c02109a504de01085528003000409b431980420c62050c021014114160108b9e8a0300846ae44fd8042374227bc0010ca913d6000853c89b300845b24169804205a226ac02109f913460108db4899f000491544c7800238ea05cc0010171131601090b68973008451544b78042472225ac02116a910ee000843a8967000460b44a380022b9224cc02118f1121e0108e20890b008436041e9804207a2240c021166911ee0108f8688f300047c444778042420a23ac021208d11ae010901c88c300848f3445180423562224c021098910e60108b92886f0084676443580423a72217c02122d1109e0108a9e8843000487f440b8002102a20dc021217d01be010806e8833008489c4415800242ea209c0212131101e00084788803008455243f9800230c21f8c0211e890fb60108c3a87bb008421b43cd80423cba15ac02105690f2e0108a94878b008452f43c3804216020f5c02103d50f0601088d4847b000411e43bf80423c5a1dec02120790eee00091e88773008490443b3804248721d8c02121450ebe01090b8875300846a343958042374a1c9c02120890e260108c9c870b00845eb438380422ad21c0c0211f150dce0108ef486d300847cf436780422dd21b2c021162d0996010826486c300844f64359804231a21a7c0211c910d2e0108bc4867f008465e433780422d72192c0211b610c3e010891085ff00844a442f98042245217ac02110350bce010891285e300844b742df8042341a161c0011b1d0b060108c58857f00845bd42b380422e72158c02110a90ab60108856854b0004435429f804217ba14ec0210bd90a4e01083668517008442f427f8042216213dc00110d109e6000886c84d70004543426780020f2a12fc02106d1094e0108364849b00041e2424780020f32121c0210e8108e6010873e845b008441e421b98fa090c35d80f51996207c305889b1576240410186590cce19a42ff8a9909963d44574828d133e) (ReplayFast.packedGroup 6 0xe9c07f40f381b218242778234809700f41358a3314e604ec7738a4501e6294c13c804b14a629cc519826b0efe2c9c8ba8a570f821f0c245908d1462036414a812a81e700f4519813b1dce29145118a7304d6465c0b98a7f01d646b465686c318fa284407989bd03e505ce511877f02e62c9c5088a57178626f41e887111e0608243d2863f0ad905ce3bf82b102e609fa09dca7304d6040c52982790217042c025ca7f0006012c656410b8efe415c09d410383ce29cc13586cd0f9a042c1a89197019a29fc07591ad195a1b0c5088a0f137a27fc4e6881f1c4e3a4c0818243157623e44e28ded04062d8c245871a8207207c713810282170b5438f8a7304d629140248a0f195a332453f87a50efe201c82b810a81e71c7407941958c7e00ba0b9c3c3079e1e947ae80e9039636841d3837682771c7c3bf84a10de2065466e811708e60714889802f2496039a08cc63f0c7600ba081ce93112503ce5c88be1172e03c454e40ed87be0d0438f817b19ba045c6a1807524721bbc07684731a69033638f877f0942337408b84731a6a03b454e40119f36028c0088c2e817727f4116406da03602f2025cbcf1b2500f602f8015007a29e43848a570b961c2c5118a3304d6012c522805314a6053c036800314fe46b42638d9315ce280c4fe8a091362246c58e8889019a02141588f9b0a660494171908080db09ac0a78a531466288c2e5804b148a1aec0a1858d0cda016406b8a1901e6364c78d8a0307aa0f5c48d8bc306ce442c72a8d5280a7219c86882d506820f7c05d83f8809715ec3e6826b00920e34507810314a6219c68590d106821e9415882ad0cb20f3c80686ae807b0eec025826b14f228cc529814f0f9a040c09d86bb148a017c00a8597028619b42c6803d00b2014c51181af084e11ac89f8773023218741148897180622bc5088a17123626f417c888918aa42c4172806d203e2a62029c01500be09ac53c8a3314a6053c3e68103148a04ec0a1858d0cda1aec0f381a100a50166522826b0c162c4c51484150f0a08fc50189fd0f4a1ef43df874f05f22c744a384cb05ca0e5413f405383ce005402f826b14f228cc529814f0f9a040c522813b0286163433686bb02e6286402980f314ae122c19f8cb305822fdc230805880a7364c78d8a03079e26c421d80530db903ce2bd81430eaa067c01d83eb1bfa10ec2d9846308da13cc7fe80f32471067e391857b0eaa444c83b880705a2141a0b9c01500be09ac53c8a3314a6053c3e68103148a04ec0a186bb01ae295c0b687551ada364c0b98101042e280a0b6c01502da0fac04c81771c56101c0a980e90fda1ac20b6d11303ba00fc3a5814d1d7237920a6cf5d1acd035e2bd87230032401c1378dab091900f600a805f04d629e4519804b14a6053c3e68103148a04ec0a1858d0cda1aec3428123144606bc213913f0ee60464305803d0b9a172c06b4119945210e450189fd05c60b9448d8fe1128e10bc185403d94f2012c519826b14a6005402f814f0f9a040c52286bb0276048c51184270eaa050c342803d01ae15ec7ef8cbf0d7204640a68f652226431201ec015028600f439481b1222605b201ec57b1fbe1ae40bb91130bb6202401e8549202a0b5a091c1430b1a19b4135814f14a628cc0f3819f024606862e685cb0696286452b8461091632cc5fb82c100b31efc02c419f8c162c4c55984148247079c0a1858d0cda09ac0a78a531466067c50c812314ae122c19f8cb308c22fdc16090e305220162091c57b0e463f7c65f86b90232048c0a6837722260f3c40187551e35067e0cf81b103ba06820d8c3eb013205dc71586b302a6101a0d0d113007e15cc35c86af02fa15246cd419f8af634bc7ef854d200d050e2788112827709ac0a78a5300be1a145198a79002a165c0018a7f235a133c0b985bb0f8e2b9c26381a9128226ec50787b70275044e1b180d9064e45fa081c2e100920f4c4a08a0f115a3d7c156810f010a14ec14281af036243a2071c3df030219341a18f3681af295c245858d0cda06bc35d826b1432004c6598e99058227ac10687bd135a255c1718fa1135630ac07140d594aa295a03dc015037e13c41b182d507be0d0421180d5081e01ec10e40d586c607840ef803f149a039439c40bd85aa0d048db919b043a0cac211823300f702740e8404b87de017c3428a3314f209ac00a85970096000c53f81730f8e2784507807b15060b745f88c49096a1f5c27886770706227c48481e91cc226b457180d680f700542cb8a3300be1a1453c826b14fe1f1c507807b235a3f1a03dc05f10ce00542cb8a330d0a29e41358a7f0f8e283c4dd84f114fe1a9c05181a114ad012e1dd805f10ce1cb45198a7904d6005435d804b00f6291405e866d0b1a035430d8cc71552280c27f91e481ab005402f8a7914661cb4433804b00f6291405e858d04d605cc35d83ef01aa288c0d78c6d0b7626b41cf8b1d15fe261c17988971f2a0da408180bf1276123c1d740d5802a017c53c8a330e5a219c025807b148a02f433682d503f635b40bf83a7068210aa05ec4f1041101ee13581730d760b84024838d1e6626ec50785bb140627f48588103035226c417c892d033e1b742c7859114ae115c43c88fd01aa0eca025ca790d761cb402f8a3304d600543aa87750ee6044c336858d017a050c0fd8a23035e))) (q (q (ReplayFast.packedGroup 6 0x1c740598a1900ce303c055897b0efe02844a390d102f20d8406980ea81671c742bd8867146631ac686818100b602cc1f1815301d6454c05a880281d70f8c38e877f052a12a4379846f08ca166a059cd0d18d6174438e857b0b1a19b443380a10bb629fc00191ad072e153425f84470166283c14583cf016b0d0c80640b384d6299430b8b2513fe2d842d382f70459029e90282b0811701142c6866d0112012c342803d0f9a1e5452b848b0166286452a8989131a25b4442895d137e022c097826907c6288c388801322da3bdc05a8a7f088e129c3bf86f724d206240aa408b8f2a295c0598a55131a257450c848b0116288c388916d1dee29fc22383df0efe029c37b8bf502a902ae1358f6b12f62b8c2c38a7f000646b436180ab05e608e41ce839f05c649ba066c71d0af617440638d2f00320d142a78fd11f6600bc0be8440816b37e400981d71dca1c02045c8670912033416a911f016a19240bf80f9011502d62448b97005e071410f408b85aa1c7c2448867007e34d42b98d83011502ce43380e2814f444c433803f1f1a0b3405a8b9703b10226022826b146629140248a0f014e29141358a33009226240448045009603540bc8867148a09ac519838d05c200ec01e879514ca185c4c18a1918d63434063800102ae05641a1862d084a04a4133408981122912053ca5307a63e52044c03d00960114519808914ae0db4135408984d60e3417086850e3a1e545328617010a028453f8003235a015c36185e680b7219c244911f0d350116025803d014e01141a8826b1466299402d8a53008e29fc00191ad0d86364c5018a0513fa07ac4e88b1d05c60f3421b8369055a049411383cf04a20dd41be80f1048d011e3bf80d90b3a31748468047007d016e0538a6514660114025803d01fe29fc07591ad00b61b0c51185850166295c00f848b1aae1c4465889bb138219644e6894b079a1714113808d1e4202241d2911f0bae147c2bc830c81672994511858501fe29fc36180eb04d61b3424d857b0e3a04b450c801b00ce068445f898913760574261847f0b8219640598c3882bb11bc232911f153a3c8407884950e7102ce1ef812d0e3a219c38181f7016605745f090cb223e28bc16341a18b0a1b0c59289cd1ede2d1c607823905c60b942858431148106164ff89cd198e08e4305824a82cb3d9401f867902ee026413640c78af649d2044c3df10ce06041a18b152282031c0448424825b219c686818118d618e433c851f058a00fa07fc77f0b3a3e3407f911306c618cc0fa851e80b7122438f805b223e18dc5cb82c6808b029c0258685007a09ac5198a65148a0b8402489891376283c042812d14ae16142458f5b02ca061453f80eb235a1b0c5b1804505e60a1c115897b0abe115455d413790ce1c7c16a8136830b00f43bf8a3314ca04b4433826b0092283c0c282ad0f4a400c3a6874b138e483437b418590ce05c4511871f05aa0d0409bc233014102161358049141e25041c682e114a606145b883d3194202141fe83370f7e2372096c26b071a0b840878a7f01d6161436181eb187a280c033822d03c62862087c8670e3a15ec3bf80a104e205e433c82d30a3e1ad2061c77f178e1282053c04b007a1e54053826b1466295c529814f0186050c53f8003235a122c3618d3d140627f4504891b137a2c744448b631aae02141b48f7b1efa4022061c26b14a600f43ca8a57146613c4522824d05c20f4c024810f0422256450781a300ba32842da91ad0b9a122c3bf812d1d92030a03cc07903764222096c71f09e21dfc25081bb022e11cc69a924b0cf604b42da40a7809613c401e879510ce029c522826b1466295c024848b12b226ec09b8a230e2230e453f877f064e0684061c77f14461e5452b84f114323bdc22385b90dee3bb44e380c30c05029e278820900b61e5400f8867035e13c41b1803f059a02d405383df10ce2e5c0d8857908e6110c5c085b88363447c017823723e106be27885730c72022c2ff8b9709c20e2a0d0c5cd1e5a29bc2da867913ba01d202dc2d50912219c88f81b5172e05fc1a6805a826f0b5438f848909e21e541a080f3030205fc25640f390ce0d348db842881431dfc0d6404f809e2992025c03d00960284773826b146629cc5328a450c4203cc529814f09ea3c7c53f8003235a281436182a118fa31fc4e883cf0cb20f3411c822709960dd416185fe81e72994539826b0c420fbc09b8a7304d6188452286cd034228445078a1512fe27fc40889a920ca28a41bf839d01e506865228a7304d6188409dc47707de06842c3865d096e09fc20989a312760e0434640a1809609ac5398a650c420284529814f09ea46b48cb8c7e81432994539826b0c4228cc01e83ef01420d44003813794fe03ac8d686c320ca0a8450289fd13a22c74121847701460a24334893a800f1dfc16a8a7304d6188438f86cd232e161409b8a11142a0c944bf8bc313520b8c1728f9102c6001a09bc35107de04ec09b81f913450286539826b0c4228cc01e871f148a4664170838d00922e145018a0507da283c0d189d100c23cf423b8bab14fe46b436191551f360d3c1ec80a081e71f343968fd50a12143434585a10cb2161c07941a18efe04ea0cfcb250c2e303c10a413b87be036407f837d0f4a1d240f282b081ff036414a874d0e9615b432b824509de) (ReplayFast.packedGroup 6 0x1a9c8b689bb00f60124522401594f20094196886705aa08cc519826b222600540248a4507be01043c181d8802b122c384801510ce26244dd8a5516fa13c40e983270179008600a8a33004a28641988a5310ce0ccc51182d504d60cb40db8d0b21a2172c391805314fe2914170838d0042293c30584f1201a163433683cf1a890086012832d10ce0b54119806c803f28cc1358007004a007c7878a53029e288c01080cd14ae122c0228a650b0a0d2c0238a7f00061b0c6c98a0313fa2f0c4de81eb163a0ebc5b182e3247a3e6a023ca6514ae1c7c025898904c6011c061404b84d61f34024819f008e2912022c04500b613c403c40458e3e1dfc08b81bb0de201d40e29148804328cc012801f1e1e288c13580070d0a005453c85970096295c384802114fe1a9c3e389ba804300940038a33003e3c3c51180150096295c2458a790e121aec2e6826b029e294c0108a450246050c2c6866d00b20cfc0b687551b26134c78d8a0313760f541eb836720122df2010c6bb0b9a0f4c1708049094a3a244dd86590cee19d427886930e2a3ae4274818b21f9007e012832d000e01140108063003e019c53285851446295c388848b146609ac03f8a7f000646b43618c39078a02264dd82ef24a901fe532858509160094196802110ce06048a08a2314661dfc03f8989141e298c2e282630cb2023407f862d148a34c40b882ad0f4a1d2c277803f236e056a03fc26b0f9a01240cf80ff1489019e43381812282173432680cf01a200fc03f85730a8a2e5c2024063804a0cb40038045146609ac3ca8c6b14ca182c2c28063148a0e340338a7f00061b0c05680ba80cf1c742e88c6b0f2a0604050810f013200040658be10a6d018e00380450f2a02ac0964045800e06040108867146609ac012832d002a29e42e680e3148a01244dd8a0f008a295c00f87290d4e033c06881ad00fe35b2022c8670982343402283cf0cb246b4145404b8b9a031c391826f0c92035a022c867033501061ef8dac8043219c16a8b530d3606048db809b0ae61c7c00a85cd0a8a1ae464691ba800f00941358a3314e6465c0108a1906660cc45118a530082040c53280670c4231045f7897b148a2c74003835c808328cc012833114a60ccc511826b002a29e435d80410e12122c2a08665067e1efc02189ff009204145228a99040e05846484043931226ec50785c716fa09fc04681d3079e3ea2020ca790d76165c1988a5304d60104522808914fe000c6568a0f13fe0bec17784b280831aec1708049071a0f744d28a0f04fe0acc76c841f12a2280c86489b112360be42c8887503521b8c1848063045100865398a3304d6009402080211e1e294c0a782791446042c02740218082465c5398a3304d600940108a570086288c7738711008a29fc8d68a24808b2914135817314ca18847e18b0b0275010e2458a7304d6010c53f8003235a418c0ce8a6501da2912021c48b07de027c539826b008a29942c286211b16001c224834b05fa01a452283db07b23bcc24c40218082465c5398a3304d6009419680211dce29141ef817b164e2994310804b14fe46b402182ef18fd012e310871d0f9a012c09d819f141d008624d83ef0d9a027c8cb8a7304d61f340f3803111ea0ce453281d3125218844c8871b233e29fc0038a45071a00843df84148083027c8cb8a73146609ac012801514f2165c35d804114ae1c2424585fd0a82148c33287a50f7e022c0598f0f14a6053c5118a31094a05a452282cb016a284450789b112362f0c4de89ff039e301c5be887f112620642c88c1d031a22c492340b584fe0f0c1e7812a8167122c539826b004a0fbc19c81e71dce29141038c91026a438a045c923124a227c0828a0313fa2f0c58e85c7027e09fa020ca79002a465c5398a3304d6009424d85cf00823c3c529814f14463f4c83784a5148a022c53f855b1959022e0458a0f13fe3c7c305861101ed022e35d80250f9a1144661827f05660f0c54c88a3079e0fdc09581050c22163450189fd140e0be44a389a9017e0a7434784cd0989010624d8a790d7600545398a3304d600940208a231dce1c2c522808908f229fc26991dc81130fbc35d87cd040e04f4308858d03f21dcc3ba89fd103e0414514852b05de0be2025c15d0941011676580ed0e3e0b543bf84a1022e1bc40dd84731a8601d40e28d351cfa0924073911320fa00f2020c723016d00f63bf9113100d00860248a0f134a3aac1c08020804b0114025803d011209ac519802514a6053c02d877f0cda16340208a650c2e47d48ce87a513fa1d2c4a384cb05390106529826b14661634336877f029e0d443ca8a57091601040458a1914aa0d2c871898917860f545b5896d1422442c7e383950f4a3bba045c3eb007609ac0a785cd02ee0264715807f080e03a469f87a5005e1054341860b14de13ca020c79514ae122c2c6866d0efe31741a8926d222600fc58990770e96149c26584ed0a9201040a58a5521c61efc4c4896d0729016e1358a7f000646b43618d93140a27f44e88b1d079a0a6411c90c301463e6c14484d70bba228c05f85e6804b28cc135808906a20114025803d0cda16340458a650c2e02ac52b848b1f86362c8488989131a019c225896d137e286414e805b0996288c388916d083229fc012877f025e0a0a055c26b14ca185c33688671466)) (q (ReplayFast.packedGroup 6 0x174420180d1055205f47db822480c315940308771056e1f62030c8e1157638fc0348efa80b700543428a33001629940428a45000e2a0c3d5826b14a6053c8fa83bb1a7a0dcc1f880470eaa2f543e887cf006216748d88a15142e132c4448f5f144e124433a890e80b3001c54187ab04d6002c0a78a531466010450189fd123626f458e898b086a3ec425a88a3017e07ac18286c700c221e2020c26b0016294c0038a8322be1eac343814f14660e4c1f88047112e00c4508891b137a262c05f81eb0d8e370a018c4351f6212d454c4009800e2a0c3d583bb002a002c152805f0042283c004870d049e220452b4021800e002c1588fc70cb213c40f885ff0c0614fc7e286ae8013165c0058a53146609ac342800713fe2dac6c98f1f0eaa2f5430580090a0203042ce804503460d8c81c8bbf1ec9002613580071506002c5298a3313fe364c3b78f1f16d6457c3d5814f1cee225c336858d220a28445e189bd131602fc1828ea90011005600383bb04d6002c0a78a53009e001c54187ab14e609ac005814f14a628cc00a83311432198c63f8059003f214c52b4015800e2a0c3d58a7304d6002c0a78a531466465c4298cc918fe295c5078a15142e01644ff89a9111228647ba8d928017016c018800b000e2a0c519826b0082286400a8a2300c629942c2802114ae1c345ef848b00ea291400f8bd514fe3b8404483b080eb1c341a587ab05c201241e289891376283c36286c71ac62cfc8f6402180822864519803100160054511806314ca001c54187ab00b61b3424d8075148a02b4010808e80eb16141a587ab04d60b840248bef1312283c3148475055a03ec76c8a0312a225fc0f583c9168d0106003805b00622a0c13581810082295c386807923b201d416c837f223e00445ea8a7f191234f203cc04114ae122c0038a830e1a027c3d58031001628cc13583ef03ce018c19c8a65124a24ac2c2804706960e2450189fd0cee26f458e80370e020a341564041806206040038a830f56016c13585d10fe2288c12791d905b201041bf911f14ca47d40188575000e2a0c3d5805b001609ac319808d0d622f5453f865905be07bc8cf405b800e0eea018ca73000e2a0c13583bb0f561a1c02d8a65232e00c4664405b800e2a0c3d58a73146609ac8cb88531992295c5078471009229141ef805b0c2231f42c6875518ea0de202dc26b146633245078049148a27fc005800700b600540588a2301421e2482b405b88e2016402d405391f20eca005c007150628cc3d5807914ca022c522800b004319b403f400b9466001c541807914ca022c52285850f560eec010826b07de002c52b870d091609941c4867700a62f5453f8ee11a3a26ec49d89cd05120f32029c0a1002318cc008401f80a6147c00f80118f120a042ce85aa801728cc0038a8300f2299404587ab077600841f7849b015629fc056809b1446093c25a82b1055a004433b893b137a0abc4f1800a815b29fc003826b17aa126c532858515061eac366868514660fbc3f88a1903420d2c4c489e1141e04c4156893b07060a243ec84a3079a0e7c1ce89cf12fe047a055ca33000e2a0c03c8a65011629141dd8021011a028688f801f047e3c82046c6330119026e0038a83049e288c519807914ca022c52287ab07761b34010826b1422283c4bf891b137a27fc75d898b06e60efc1f88aaf112e254c05f845f060a2d1c1bf8a1903020b62047c0530a3e023488f802f01e207f4022408d8f12023a045c26b05c201241c68a0f004a2cfc25a80fb1406246c0f583050d8a1b1c0308a9a80ff09ac30b82b1082a283c1bf896d1712034c1b04079800e2a0c3d583bb004228cc135805f00c6288c127804100f22f5453f80b10d86295c6ab8bdf00da26ec03dc659030901e602f800715061eac03c8a5717be01b432c83df043101e602f800707762a0c0f891050cda283c4ff8007077611c454187ab244a016a020c007008101d68828a11137a1eac24583e50e0202340e98b1480c7017c00383bb15061eac135888114ae1c340318bdf09e201b432c85ff0c06132c0788eed1c1a16e453f847300a600ba036cdc700cf284415840638b9a1c343d5826b07be018c53f8ee1060e26f47c289e31fd9018e029881480bf001c54187ab077628cc13591d9148a079c440804914ae26ec507870d09162ebc0128b3f096a3ef2029c78b059d00c61358621000e2a0c5198053093612e2010c05f0d9a29cc0038a83146609ac3d580311446093c8ec919710a6332452b8a11141e284c02989bd13fe27945328ebb1316207c1b9856108e2224c44b8c1d017e3dbc53f805b0c16184402c8c4700422c84301405b84d61054663837f0eaa31d479040598c163b32018c00715061eac02f86cd14e628cc135919710a6332452b8a0f009229140298a65006202c482b87551cda31f41d380f10c7e0a9c30184ef0e8e3c5434040538c421202025c045047e147a023c37307e20efc55d404586c60c9c01f40418b9a060418382d8804b19dc1ed88ac80430f7c67e823f003e1e2431d847305021444292401f863e2a7200ac7571465001e012832d000e28cc00f8a1906660cc45118a5305aa219c00a813709121c7c24e8867172e0fe40bf91b7013610aa00ac0071466009400f8a190662294c4338333144609ac53c86bb0042295c384801514fe) (ReplayFast.packedGroup 6 0x6c61808006835f1ff400341ad80160e820d5ce39000d060e0c1800683532da400341a194ce001a0cfcd99000d06761098006833712c4003418da452001a0c5d1c3000d062657b80068303337c003417f8016443a0becff9000d05ee73a800682ef3fec00341739836001a0b8cc5b000d05be00588d082db368c00341659a12001a0b0c33b000d020e041800681030204003407d80fa001a0aecaa1000d056e00581b282b30c6c0034157862a001a0aac3ab000d054e1d18006829f0724003414b838e001a09fc347000d04f619e800682770d2400341379a56001a09ac0070efe317461f91228227147c089412f800e2f8411140e981d2001a054c00713ae472c13a83ad0151012e06c81fd00960dea096c529204d04ae00380810b9e0c042db863f0c76118c0179229037a1ce47bf41298652001a05bc00703724382014c00706de2bdc0148637200a2a2405b8076824715d40158633077a19648bc4069800e01a41b74121800e06048d9802f13ce01f4316411f937e264a079c0070386172c4fc90e703be06e405282d1043902768898d6d1011015600390df0c8a146c16a8867046603cc34f80551cfa0dc401f4055813a3e9c8728055249a1802029c9af159a014a08dc6bb196212442478053131226ec50785c320ba28d41454053935e273417886dd04720ba417384f8801f014c003400d800e488c2e5800d162619141da91b3238640148db81bd0b5e399c007400d800e219c7ef8059001a36545068af7239e401208bcc6b0302219c5ee9141046638b401f8c8d1b0d0446003822115ee46cc27b91b700fa442477e831a821f001c08280ab10ce0b3416981030a3e00bc86580df082e00fc2708f1d0c01042e00384f10b9601642d885b508da473a082c0072446219c0c0914102061ad4319851f15ee0b4c0d541038c7209ca07fc0ab000e2bdc1074075800e1dfc04783b715a60c5403a807681fb001c6d18af7238600bc18a8efd05a609dc0de8149001e442427584870c16184a062c00721be18ec07d85d9018a299a07dc00721be18ec16a872308da16e42d880fb0622372c10e84af03be003c272844481f7001c86f863b08da16e40ed86a2808335b402040f98e3a3452023c9ff008d03de43f8cb481db001c71a847d032a16e2060c61d018103ae86f800681d313c489440e7a0d6001a004c61d0c36224c739800881c700bc28f867b04c102a60038b13015200ba06fc86702f219e486540d7a252001a068c02d0149033e5a58006819b001c0408ed08197001c04089d7239609d48a440c38386001a060c391045902f638f80bc8173001c68881c703da162c37b85ad017102fe5f286b4817b412c003403d800e15ec38e877f011a128461f82a30de2119401781c100ee0cbc073803f01fa00f205dcbb7000d02d60f680068137001c0468af706de401431b811b0c0500ee003833b1b4600ec1b740858136021201dc473005a1e2405280b4805718cc015803a816f02dc2748612816f09841de4075800e13a434c403b80ea0a0401d8e6d236100ee01d86392092180205ac00716921bdc0e3872a8167001c239863b0b7216c45c88ff30976037c0074089800e488c19d82010e3a022400d80b300560edc8c391b308ca46dc24984c28167001c100808900361c749118867172e0dbc5a0827108de0b3426184a123a902c600388670676488c6d18b9706de11cc3228ff30b72149400784df0dee46dc18884250bd2108a045c0ab011502b664580068157001c433833b005605fc31b91b3069a46da045c0070402022400d808b0e3a488c4338b9706de09c45a0863308de0b3493885250a8e1f2a04dc00724460cec6d184f1172e0dbc2398ff30a4a1ccc2dc408f800e01d41b7408b800e0cec38e8c1b187e12845f0802f08ca2bdc8c24089800e0cec38e8258810b001c19d8da3172e0dbc239863b164e299a03fc4e90cf501e6003833b00520edc0908c27052d01d60168e6d050243d2034c0291b11018e1898006802b002c00a4061800e13c434984e90502341487d87851c8e003a02fc007225201642bd85cb014a44b465f8e370fce08f202dc659174d016600385cb13f1014e2e5851a8093001c2788327236e0cec6d18d6d23660106003863b0081011e3158391145101061408613229d008e0058f6d02223daa010c0072446219c19d82330eaa476c8898808802b1844102400b85da001a004c61b0c3a224c6ec8052800f001c54187ab0776002c5298a33002a00241968f0f0662288c50c802100461c143868a57003217447e880cf008227f458e8ca1055a29141e7842101a205f401781c5044a0b6c51d404184d6002c5298a65029e47d40038a83146634f4023875517aa00c45078049148a16740b28c5701d1008e0108a650012001c54187ab0016294c519826b22be01045018a0513fa25fc4f28b1d086a3ec415684b507ea227c62f88930c560aaa010ca330016294c004833114323c3c511800715061eac1dd826b002a0a944408a5700be00843868a11141e26f44ff8c731e3e29fc3058595211100260038a830f5609ac34383bb0016053c5298a33002a1a140048a65010a291402c87050e1a1c3c1278a5700b6280c50289fd141225fc48d89e5163a222421a8fb1055a12d401883cf113e108446c897300c213ec0118629181e28640b78019068a)))) (q (q (ReplayFast.packedGroup 6 0x159a006c26b148a294c53990cf07a60e1c53c86bb02ea295c38485fd232e0afc24583c1216605a4507840110321dd407b892f0525000601188670002003c006815302c20f7c0ef8f211712108c2128efd010e07a2007c15310ce0f7c0f1400184d6008c0098a79148a00345328617001e288c3368ac714ae0104000826b0cda29e43858a650b0e185c35d8a191d0a010c658849100ae0084187823b137e3aec8f6405787b241a4729404384d619b453c86171d0a161c35d87bd0f7e00840f582f304760f2c4ca89ad0122116c1b089ab20250086135866d0c2e0ba417391ed15363e6406e898912da0d82000c1610af6219c89d81171a1a0004010404184d629e43858a650b0e185c35d8a7f0006015c8d68dd505d20b9c4d689fd13562d0c0608e8c8043058401091130f821f9404c83e702420cac28a829b0ea100860b08867004235b48068c8d00fa46dc0ac85490ea500860b0924f0221003e1358013001a29942c38617148a008c4338a790d7604fc16a866d158e295c01082331a161e948898e8514fe015c6ea82e905ce25ec4fe8879150208b4060838f112d003601180130b1a19b40078a7914461c2c0ed801b10ce1aec0b081e102da003452b872919661e9493591ac801f004c0118a7905aa04fc43381e10466003c0b68a57013a1c248b68a7e804709ac00983ef14f229cc020835102a6010c532819912f627f483280f50eea008a00acbc3002901060098a45012e09ac1f78a7314ca161c32e8a790f9a135402040c592fe005204bc0130f9a025c1358a23148a29cc32e861114f21aec0628a1903720dfc2c689f3140627f417c8b1d128e0b2415f40c584d629e43858a450cba184435d80df18fa0ac463f87750ee628445078a1506fe0e444d889bd12da26a40df88971ca63aec37d81a31c3a00e47608e170189037e1358a450cba184453c87bd0f7e037c3ba8773018a03944568a0f142a27fc4d48fdd13e503961358de30a32059c24c40df84d61efc3de8a790e16197430886bb1a46452c50189fd141e26c44a38f3d04fe2be416481a5114503161358a790eea1dcc0628a0f142a27fc4d48eff089a0732062c26b0ee61dd479e827f098a107c6f18a0702ce3a6a04bc013148a0fbc3e680eb09f60102029c26b14fe46b485e404184d629cc32e861114f21aec2c6801506962f0c17c8d5109a2301c173848f10e621d44b98ed90ace0afc5bb818680270104009805300ab054c0b08b89020a07da029c26b148a004c532804114f21aec0b0804914fe000c8d6805514461c2c2c2811b0cee19d402989bb141e394c617898b0abe38444b182e903d60d644e78d7515d101560b0810514ca29e48578a5721a2015407f8517012e39f47d38606812f040c2ff4055a1a205840a3851e8093058408281e10156219c10080df021e0272009c04110ce004c0728208802701041358a4503b6286453c816100aa042c5118a57143a004c0248a7f000646b435390ad137627044df89cd12be0f34574822f094e34644b18a130abd01061358a7914e6010404b8a650c423b740a980c501b2069c0ae40c584d629fc00191ad090e3e6c50283cf13a20dd4056c2270799025e02080438336054c1ef8b89040e0822020c26b148a29cc1f78a790d76010453286210086288c8ae91970b0a3b7400582f906963cf4209897f17860ba41738e6f0cfe22ea021c26b14e601045328621148a29e402180ef14ad010e1358a7314ca18841f78a790d76025c50c91970b0a3b7400582f9115a33341a98498808309ac0b08a7314f205b40218a230e1602b452b80c51432465c2a0848b00823a644fe80fc818b05840b68a7901ce06240208540815b29e4511870b02c205b453980ad018a29fc6b680410312062c0178efd05a644240a440c584d606ac8ee40ad81ce06c431d818880870584075863b015a031453c8a570e1229cc35d81b70cc606840d1848b088e35fc02140ad82c2025c07d4083810602b2008c011029e0fa41f5859d007d053e0be837706ea03c47cb4045802213c40be8044805b00b40a781768177052c38f80bb1cca2e5c041818c826f0364025812704f245d47488136836703645c44113836616e2025c11302aa012a0d3c3cf057d06960d38e1d05e503960a984f103fa06940f1873901ca3e320fec1fd0206180a05fc2a5017d011619385350089083668c823880f701ec05141cd84522a62031c12701b205f41bd83771dfa0c7403141bd82a606f41f181cc8413054c7908efd037d07de043815683a30f8412281d0819304f405b80c902ae01cc04181f71ae200bc23384e71b2e11143408059092d081e689911a836718ec31f818d029e00ba08cc1b302321482003c6a9000d08167f9800684031a9400341fb8d2a001a0fccc27000d07de351800683eb208c00341ed975a001a0f4c41d000d07965a7800683c72c14003417582ea001a005c00b105905260a4800683c3488c00341dfa466001a0eecd11000d076e1108006834b069400341d99c6a001a0ebc52d000d074e1b7800683a33cfc00340c98192001a0e7d005000d072e005845883932cdc00341c796e6001a0e2c201000d070e18b80068383002c17541bfa382001a0decd4b000d06ee61f80068373472c003407780ee001a0dbc9d7000d06d68738006812f025c0034147828e001a0d9cf7f000d) (q (ReplayFast.packedGroup 6 0x233c1b0805101c204a4098401984d629e400080130cda005c532861700a61cb42c6800906a2294c35d87a50f7a1efc00c8a1908c20aec74288991152354c467896b0df201c40c78a0f09b63e5455487750045006613580130cda29e400b8a650c2e2b1c52b800114a6014c27a8009018e06bc6b6814c802f09ac009866d0b1a00241a8800114a629e435d8597002e29fc00191ad00a6028c6f3861d0c36284450789b1137a27fc4e686a7208606441218239004e2394480819709ae2554101845d0e16056c37140178cda16341a88a5314f21aec3e6872d0032288c385846b002e00747e38a11141e28544de82f912da355c75d898b0df642c452b81c1063202a406d809307ae28640af88a4803b1f3453c8019002e19b42c68a530f4a00e400e860b1626055411f837b06ea034c1e7829f1fde3e5201ccddd01ad005e53c8a53144611ac539826b0cda05a400b401994a61f340c1801901862c4c00e8fc7142226f46948a57016e016200ec26b007e410c2c687bd0f7e00746638a29073600e200ec26b0c3a186c55d801c807f19b450189fd17862c741e1805901a9007650c858d003900e61358a19045200762308a98803309ac336858d14e61354308834b02d2005c1ea87bf19863c441e08a150732409c4ad401784d616341a586110cda135400b914b1312269450783d119c213147d7401784d61dd48d28893089e268a009c26b00120d440008a5314f21aec0098a65006e29fc00191ad0032288c385913f08d6063c00e80530cee19d400b8a98803b09ac31580411136240400e8202803329e4000801314a6002401b8a7f000646b401c8a650b0a1aec00c8a1908c20d2c00b803f1531005e1358a650b0a0d2c0018a7f14f21aec4b180170082121c5018a0512fe27441068c4c808309ac314862b1575005e135800314fe294c53c86bb20860e6450289fd098e274458e82550472028c6ba8016807f09ac13e83d5001b040c00640198002294c0048013006e000c53c8a65235a42bc52b8a7f0072031c2e88639003100e653285850d76013201bc04b09e9004e135800906a200045298a790d76165c01c8a19007e288c031870b227e11ac19a8a7f000646b40098a73008219640518037142248544d8809500a5010613584f1235a000c53f86bb030a180c4dd8be50d4e435c52b40378146080c5088901137a2c0c01b403f801229e401f804b09e229fc8d6826b027a03cc52b87091a5206ac4dd403f84d6000400480391432294c53c8a73232e05ac0b4813d035201040298127032a00fa020c26b0d761f343058625007e29fc00191ad0a8232b46518a0f13fe2734821812d047100fe093817d019100e653c80e9010204ac539811914ae03642a0403594b61ef45088a0f137a25b401c86fa804709ac1eb86170b0e289c54c8a0313fa08a44bf894700ca169c14e8e4f1509004e1358a790d7629fc00191ad00260f5c90a866905420454101862521a5004e13591ad000629fc53c86bb0026121c0298a03140a199c4d889d115322d0c11c89631a31004e13586270c4a226c55d89011532199c101400d9f360614507400984d600045298a790d7629141e9800914461c2c89f846b006a2864006866d1f2a42cc51b8a11142e1dcc30e89bd028a2a9a006c009006a006c511800d0002294c522800f14f2008c53284f100260c9c2bd85cb1c6e06d46b68cbf0ffe017a01ac26b0012288c0068a450002294c53c80cb14ca4804011c26b0b0a1c2c35d818f14a611ac522800f0e5a008c2058a3711e61ef433b8a03140a27f445481eb090a25ac1748e5515361374229843c804709ac38586bb031e11ac89f862b1576010400ec6770cea2a62004c26b14f200040048023006a29940068a53148a003c0208659008e421400e85d7007e182c255403f827a0c9c2ff860309d22f947d38469008639c401f40478af61c8c023860b0a3e102c3c282d1189d011e391857b027a0c9c2ff860309d2021c7d38043007e451c6b6811d02ad010e09e81511d3e1f52020c26b0d7607fc8598a3714221dd43b9862b178607ac4498a6305d20b9c0a0403584d629945298a45070e1aec27e86170b0e3db417482e7081628dc50187bd0f7e19cc4bf8f711535008e0048a65001a00045298a4504d6161404f81e714f21aec0948a570e12122c0c7834b004219dc01a82e70e2a008c02389ba806b29e435d830f023e01ba011ca790e121aec0e58bbb0e2900863f981fe803315ec3918d2f0032132421f83c717d217fa004c26b001a00045298a45001e1cb41e9838714f21aec010866d1d123e548598a3705ce284450787750c1604f45e1892f01e600242418a56804300045298a45001e00342788013027a03ca009c5970d0a29e452b80130cb201843d28d8d1941004e13583d3070e07fc8598a371422283c28787751cee2f0c4978109180e2064149400d84d600045298a45001e0f4c1c38a790d7629cc27a800d14461c2c89f846b0026286476a91d102d60cd44a1894108f626c44ff84bd2065004e1358a45001e02048cb90b3146e1d5430581b10b723ae45d281b6801f09ac00191ad2181003613581e7148a294c539827907a60e1c53c86bb0f9a003450c816b232e0afc8598a3702d2285450b87550a1e1dd455d89a91112242c4ba869107fe155415482bd101a00d414287050cca) (ReplayFast.packedGroup 6 0xeec0058a7f00261024532401382c205b406881d2801700041358007001a00243d583bb07de00ec05a8a651446093c30b866d1f8e029c63f8a11141e1dc43b789bd12da3aec005400d800200341dd800903e2058400a801302a605ec016836b039d004e000826b000e0eec00481f102c200540c08013001a29fc05a824f0866288c3618a650b0a1a1424d87ab148a14e43d882b500520094454835509f625e44f0905a802b000413580070776002405a800d14fe1b0c0f88a650b0a1eac0ef8069148a14e4091400d80020eec0048001011a06240e481f10136074c034818b001a01e400d86e903ae1a7435084c88027000413583bb001207c43aa8bd5011a00360c48161039e074c034818b014206045d284e900ed0026000800704d61eac1dd83ef14e6002432e861118fa0ac43aa87590ee21dbc5088a0f142a2f0c4de896d1352033c511824f18fe3aec0058a65019a28642c6866b1316096c6ed829c8017001c3d5858706c2041c0d683571bb20d6c362841a8013001c000826b04f629cc1dd87ab07de01e40e9800914ca18848cb841500160dfc4bf8133039d00261358001000e0eec2378a730f56033405a80b30c762864511824f0eaa1e248cb85b91a4e29fc1de805d055e10cc8cf8a1103aa07bc057400780022a0a002c26b14ca29cc3109197009e0fcc15f4003a32e2ac4539400184d600040028009001a299400380130cda000c135868514a6161c3e681ed1446005452b871104c6122c8b7834b131226341eb83d5242e085200ac26b03da1cb43368a530c2e161c36687cd0e3a15ec5f081bb026a00bc3d2810123ea3f1c0538399141e3f544b685030539004e135800714a60034532800514e613d432e8003800646b40534007800a00040e28a23000e29fc190826b000a001c00191ad18fa29cc0448000800f00240a9800d000a00043bf81d10026219c00391130f8206f40bc87ef1ae201ac07c86b70276175a003c86703a21dfc0a9874b1eba07ec8268b411f1a1044206857309c6001a009c26b02a60fbc53286170b0e0d44539865d033225ec4fe89a302c641947b6868d021a05fa006c26b0012001400080bb144600540068009000202ec51180050efe2c9c52b87110cda122c00980170f4a01b200bcf5d162607d41e790e2802719b43bf8b2714ae29cc00983d10f4a2f0c033400d84d6002400080bb14460014006801594fe000c8d68016801309ac0028a45002a299430b800923fe294a004c26b000a00040e28a23001229fc00191ad18fa29cc0448320801309ac002866d0002005453286170b0e1dfc0048a5704c6122c4c4909112da111c14e81d9040a132c87a40098002001400a808907de00241358a7307de299430b871d0942111c0628e8a802b29140008015003a294c1e98018803b09ac00a8005000207140068a2314fe000c00bcc7d14e61e541904015948a001400091ad0efe2c9c52b800d14a60f4c92b400d80021dfc593800507de02c4004c26b0cda163452b8a73002a301a002c26b0002002400b8a650b0a0074529803714fe000c8d686c3000a295c245834b017a288c3888d57204634744dd867707aa2c944ff8455072634f41cc8902800b09ac0008009002e0074529803714fe000c8d686c3000a071c097802100460f3c1f4800c804705f41bb80f1010e067401740218af61c743c9863308de03e41028d1b1b2a0c8a002ca73009e0dfc002401d802e002400e802114fe000c3618153000a015453940218012054c0d9401d801200043d291ad0efe05ec2b6401784d6002400080bb1446005c00e8a7f00061b0c0108a571aae26ec4df8a1300f5008638e84710106044a00ec0010012021409b40178002002404287a5235a050c009400984d6000436687cd148a0024529838707a6005c532800f009e1cb40f68a23003a1e946508f112182284450786290c5626f44ff892f1faa3b6c01e881703e500761358a450012294c00b800f00021dfc1c3804f14ca1d2c32b8281007a295c906802103b208140714017948a002452983d30002005c00ccca11422283c4de89ff125e003c13583870d9a1f34396877f03da2c9c5118a571aae205c479903b1db60a4c0848cb8802f09ac522800914a60f4c1c380010f4a46b43bf81ed0e9a1d2c5938a23044e0a0452b80ed0e22122c223801301d213c450c8ef712b2255c4978e990d56097a009c27922e90026004801714fe1b0c8d68003148a004c5398a650b0a00040e28a230156022c0f081d314ae18cc388805b1965005e00b87a5001200041f7804904d629942c28a73232e1884664800b070a2f0c38e883a802f0024000877f0e960a040b0807500d20602002c26b14ca188483282a1140a0f3c4e8800506e9004e13586c314ca188483282a1140a27f44e88b1d048611dc118835f1db237141d44009810a0002002c227048500061358a790d760004529800906a2004c2c6866d002e299430b80530e5a0064511870b227e11ac0c78035000a28445078bc313fe25b486e839306c20a741148027153225ac09c84db091e1722002c26b0c2e19b42c684371f2a300c4518a2712c6280c4fe81eb128e0d8414e805109b600140b7401984d60004529801714f2004c3368a650c2e014c27a8ac714ae00241a886bb003247d47e380a707320e6c5088a0f0ee621fc5e181eb12da))) (q (q (ReplayFast.packedGroup 4 0x294c3d5800514ca000c05a8a2305723ca44f089df13fe2c74127800d84d6001c00487ab07e2294c8af8f0507362aec0184003800209ac003800514ca000c34287ab0936002c0048a5317aa1dc405a8a23049e0ae42c2800d0022185c3368fc723ea282c5078a13073625b44f2829d0a520972006c26b000e294c15c8a4508160e1c1e98ca10c5601045098a1711b62794444825d07f60ffc01990c6800b001c001800b0012294c44081f1144629b4000826b08e2172c5ea81d9036a0292001c0070936002c0018005016a093a002c26b14e600245328a53001a41944fe8a07163a26a4002400d800e09ac0048a5322be299453987ab00161b343b79197199205a4508889712fe26f44a990551f21000e003826b14e61eac005800914a602d4511824f0572349c003826b019a28645118a7314a6332450a8a171352222400188331391002e00083ba8013001c005800917be295a005c26b0002001c0058a7f17aa002452b87ab1dc200344dd8a45139a054c0568f20801b0004135800717aa1c3453f84330d86122c7708ec306aa26ea005c26b0002001c1dd800900161cac0dd8a5702c205cc4298a730a3e00ec53285850712196403986030bfe01fc047400b800209ac00383bb029605940048a57031600ac8c44009800e09ac000800d0012) (ReplayFast.packedGroup 3 0x9ac0048a530006295c386800522be29943d58a4508160e1c1e98ca10c5218ac5088a0f11262f0c4de892f1f86122c33a867719d61c0444f828704a5001613580070006295c0048a53000a29140078a7f002626e4511401384d6001c000800b0006295c0028a45001e29fc12b8a7303ba1eac3868009027a052c0fc81a902ee2c4c0f2916d00da147428b8659017e1822007c26b000e000c52b800b10a629cc5ef8044800b09ac00387ab00160024529838707a632840078a17111200140ee8a19002a288c09e8171002500560038e0b14a5004e000813d0172070c0cf4005800e09ac001918914ad000e003800b0012)) (q (ReplayFast.packedGroup 2 0x457c007835100222f5453f8433001a288c09e814b03f205dc1bf84fb1a7a128c10589fd137a2c7461782ad03260f5c092400d84d60004003801117aa001453287ab0006295c386800914a60ae479489e113be27fc58e800c8023001c0098a73001e000c52b800b17be0042009c26b000e000c00f400f800e) (ReplayFast.packedGroup 0 0x1c000826b0006295c386800b0012294c3d5800514ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464016 : (runProg 6 (evenMask 217) (s2464016,get4 s2464016 0) p2464016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h44 h58 h60 h64 h91 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u43 := (R (R (R Z4129 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4155 u60 60) u115 115) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2464016 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2904,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z3875,Z966,Z966⟩,(R Z1612 u64 64),(R Z2324 u105 105)⟩,⟨⟨Z463,Z3328,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1747,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z633,Z3524,Z633,Z633⟩,Z1286,(R u6 Z1914 6),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z784,Z3712,Z784,Z784⟩,Z1482,(R Z2061 u72 72),Z2781⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3111 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4043,Z1001,Z1001⟩,Z1634,Z2341⟩,⟨⟨Z528,Z3384,Z528,Z528⟩,(R u71 Z1153 71),(R Z1821 u44 44),Z2469⟩,⟨⟨(R u70 Z670 70),Z3570,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u123 (R u91 Z1358 91) 123),(R u70 Z1950 70),Z2689⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3756,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1502,(R (R Z2138 u44 44) u58 58),Z2803⟩⟩,⟨⟨⟨Z368,Z3199,Z368,Z368⟩,⟨Z1041,Z4083,Z1041,Z1041⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨Z566,Z3434,Z566,Z566⟩,(R Z1189 u8 8),Z1847,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3615,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1406 91),(R u71 Z1991 71),Z2722⟩,⟨⟨Z880,Z3791,Z880,Z880⟩,Z1526,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2835⟩⟩,⟨⟨⟨Z431,Z3304,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4118,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,(R u43 Z2387 43)⟩,⟨⟨(R Z601 u5 5),Z3489,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1223 57),Z1880,(R Z2565 u58 58)⟩,⟨⟨Z746,Z3661,Z746,Z746⟩,Z1440,Z2025,Z2759⟩,⟨⟨(R u91 Z929 91),Z3827,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1562,Z2281,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2909,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z3879,Z975,Z975⟩,Z1616,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z472 u66 66),Z3339,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u7 Z1124 7),(R u51 Z1752 51),Z2450⟩,⟨⟨(R u6 Z642 6),Z3545,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1294 u58 58),(R u6 Z1921 6),(R u51 Z2650 51)⟩,⟨⟨(R Z791 u72 72),Z3718,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1486,(R u57 Z2072 57),Z2785⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u63 (R u57 Z3118 57) 63),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1008,Z4050,Z1008,Z1008⟩,Z1638,Z2346⟩,⟨⟨Z533,Z3390,Z533,Z533⟩,Z1163,(R Z1825 u44 44),Z2476⟩,⟨⟨(R u70 Z677 70),Z3585,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u123 (R u91 Z1368 91) 123),(R u7 Z1962 7),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z854,Z3762,Z854,Z854⟩,Z1511,(R (R Z2143 u44 44) u58 58),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3207 u122 122) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z4090,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1694,Z2368⟩,⟨⟨Z575,Z3441,Z575,Z575⟩,Z1194,Z1851,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z717 71),Z3623,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R u71 Z1999 71),Z2742⟩,⟨⟨Z889,Z3797,Z889,Z889⟩,Z1531,(R (R u43 Z2196 43) u59 59),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨Z440,(R (R Z3311 u124 124) u127 127),Z440,Z440⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,(R u63 Z2392 63)⟩,⟨⟨Z609,Z3500,Z609,Z609⟩,(R u57 Z1235 57),Z1886,Z2580⟩,⟨⟨Z755,Z3668,Z755,Z755⟩,Z1452,(R Z2035 u8 8),Z2764⟩,⟨⟨Z952,Z3833,Z952,Z952⟩,(R u91 Z1571 91),Z2289,Z2891⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2924 57),Z141,Z141⟩,⟨Z981,Z3883,Z981,Z981⟩,Z1621,Z2332⟩,⟨⟨(R u43 Z481 43),Z3353,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u7 Z1130 7),(R u51 (R u43 Z1763 43) 51),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3555,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,(R u70 Z1935 70),(R u51 Z2657 51)⟩,⟨⟨(R u1 Z802 1),Z3733,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,(R u57 (R u43 Z2080 43) 57),Z2790⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3158,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4059,Z1022,Z1022⟩,(R u1 Z1647 1),Z2354⟩,⟨⟨(R Z552 u44 44),Z3417,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1172,Z1836,Z2483⟩,⟨⟨(R u7 Z688 7),Z3593,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1387,(R u7 Z1971 7),Z2704⟩,⟨⟨Z863,Z3778,Z863,Z863⟩,Z1516,(R (R Z2164 u105 105) u122 122),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u63 Z3227 63),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z4098,Z1057,Z1057⟩,Z1699,Z2374⟩,⟨⟨Z579,Z3454,Z579,Z579⟩,Z1202,Z1863,Z2547⟩,⟨⟨(R u71 Z726 71),Z3633,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u71 Z2004 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z896 u66 66),Z3806,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1537,Z2267,Z2872⟩⟩,⟨⟨⟨Z448,Z3317,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4143,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,(R u63 Z2396 63)⟩,⟨⟨Z616,Z3510,Z616,Z616⟩,Z1271,Z1895,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z763 u8 8),Z3686,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1462,Z2043,Z2768⟩,⟨⟨Z957,Z3840,Z957,Z957⟩,Z1589,Z2300,Z2896⟩⟩⟩,⟨⟨⟨⟨Z187,(R u57 Z2928 57),Z187,Z187⟩,⟨Z995,(R (R Z4029 u60 60) u124 124),Z995,Z995⟩,Z1628,Z2336⟩,⟨⟨(R u91 Z506 91),Z3376,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u71 Z1146 71),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2465⟩,⟨⟨(R u70 Z661 70),Z3564,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1944 70),Z2666⟩,⟨⟨(R u1 Z811 1),Z3741,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,Z2122,Z2794⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3181 u58 58) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4078,Z1034,Z1034⟩,(R u1 Z1656 1),Z2359⟩,⟨⟨Z560,Z3425,Z560,Z560⟩,Z1181,Z1841,Z2487⟩,⟨⟨(R u7 Z697 7),Z3609,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1400 u27 27) u60 60),(R u7 Z1977 7),Z2712⟩,⟨⟨Z873,Z3784,Z873,Z873⟩,Z1520,(R (R Z2168 u105 105) u122 122),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4111,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1707,Z2382⟩,⟨⟨Z590,Z3469,Z590,Z590⟩,(R Z1212 u72 72),(R Z1874 u5 5),Z2557⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1433,Z2017,Z2755⟩,⟨⟨(R u51 Z911 51),Z3816,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 Z1549 63),(R (R Z2274 u107 107) u124 124),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z454,Z3321,Z454,Z454⟩,⟨(R u70 Z1103 70),(R (R Z4150 u60 60) u124 124),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1743 u66 66),Z2410⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,Z1277,(R Z1904 u69 69),(R u51 Z2600 51)⟩,⟨⟨Z775,Z3696,Z775,Z775⟩,(R Z1478 u125 125),Z2051,Z2777⟩,⟨⟨Z962,Z3866,Z962,Z962⟩,Z1595,Z2306,Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2906,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z3876,Z969,Z969⟩,(R Z1613 u64 64),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z466,Z3333,Z466,Z466⟩,⟨(R u7 Z1118 7),(R (R Z4162 u60 60) u124 124),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u43 Z1748 43),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u6 Z635 6),Z3525,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1291 u58 58),(R u6 Z1915 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z786 u72 72),Z3713,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1483,(R Z2063 u72 72),Z2782⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3112 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,(R (R Z4045 u60 60) u124 124),Z1002,Z1002⟩,Z1635,Z2342⟩,⟨⟨Z529,Z3385,Z529,Z529⟩,(R u71 Z1155 71),Z1822,Z2470⟩,⟨⟨(R u70 Z673 70),Z3581,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1365 91),(R u70 Z1951 70),Z2692⟩,⟨⟨Z845,Z3758,Z845,Z845⟩,Z1508,(R (R Z2140 u44 44) u58 58),Z2804⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3200,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4085,Z1043,Z1043⟩,(R u65 Z1679 65),Z2365⟩,⟨⟨Z568,Z3436,Z568,Z568⟩,Z1190,Z1848,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z706 7),Z3616,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1407 91),(R u71 Z1993 71),Z2725⟩,⟨⟨Z882,Z3792,Z882,Z882⟩,Z1528,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2836⟩⟩,⟨⟨⟨Z433,Z3305,Z433,Z433⟩,⟨(R u6 Z1077 6),Z4119,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1721,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1225 57),Z1881,(R Z2566 u58 58)⟩,⟨⟨Z749,Z3663,Z749,Z749⟩,Z1445,Z2028,Z2760⟩,⟨⟨(R u91 Z935 91),Z3828,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1563,Z2283,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z3880,Z976,Z976⟩,Z1617,Z2329⟩,⟨⟨(R Z473 u66 66),Z3341,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u7 Z1126 7),(R u51 (R u43 Z1754 43) 51),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3546,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1295 u58 58),(R u6 Z1923 6),(R u51 Z2651 51)⟩,⟨⟨Z792,Z3719,Z792,Z792⟩,Z1487,(R u57 Z2074 57),Z2786⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3122 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4051,Z1013,Z1013⟩,Z1639,Z2348⟩,⟨⟨(R Z549 u44 44),Z3412,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1164,Z1828,Z2477⟩,⟨⟨(R u70 Z679 70),Z3586,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 (R Z1369 u89 89) 91),(R u7 Z1965 7),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z856,Z3763,Z856,Z856⟩,Z1512,Z2154,(R u63 (R u51 Z2811 51) 63)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3208 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z4091,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1695,Z2369⟩,⟨⟨Z576,Z3443,Z576,Z576⟩,Z1196,Z1852,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z720 71),Z3625,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,(R u71 Z2000 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z892 u66 66),Z3801,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1532,Z2260,(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3312 u124 124) u127 127),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,(R u43 Z2393 43)⟩,⟨⟨Z610,Z3501,Z610,Z610⟩,(R Z1237 u27 27),Z1889,Z2583⟩,⟨⟨Z758,Z3670,Z758,Z758⟩,Z1453,Z2038,Z2765⟩,⟨⟨Z953,Z3835,Z953,Z953⟩,(R u91 Z1572 91),Z2294,Z2892⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z2925 57),Z161,Z161⟩,⟨Z984,Z3884,Z984,Z984⟩,Z1623,Z2333⟩,⟨⟨(R u43 Z487 43),Z3372,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u71 Z1139 71),Z1773,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3557,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1938 70),Z2659⟩,⟨⟨(R u1 Z804 1),Z3735,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,(R u57 Z2081 57),Z2791⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3178,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),(R (R Z4060 u60 60) u124 124),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),Z2356⟩,⟨⟨(R Z553 u44 44),Z3420,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1174,Z1837,Z2484⟩,⟨⟨(R u7 Z691 7),Z3595,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R u7 Z1973 7),Z2706⟩,⟨⟨(R Z866 u2 2),Z3780,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1517,(R Z2165 u105 105),(R u63 (R u51 Z2817 51) 63)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u63 Z3231 63),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),(R (R Z4099 u60 60) u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1701,Z2377⟩,⟨⟨Z580,Z3458,Z580,Z580⟩,Z1204,Z1864,Z2548⟩,⟨⟨(R u71 Z727 71),Z3635,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1429,Z2005,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z898,Z3809,Z898,Z898⟩,(R u63 Z1538 63),(R (R Z2270 u107 107) u124 124),Z2875⟩⟩,⟨⟨⟨Z450,Z3318,Z450,Z450⟩,⟨(R u70 Z1099 70),(R (R Z4144 u60 60) u124 124),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R u63 Z2398 63)⟩,⟨⟨Z618,Z3512,Z618,Z618⟩,Z1272,(R Z1900 u69 69),(R Z2590 u113 113)⟩,⟨⟨Z768,Z3689,Z768,Z768⟩,Z1468,Z2045,Z2770⟩,⟨⟨Z958,Z3841,Z958,Z958⟩,Z1590,Z2301,Z2897⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z998,Z4032,Z998,Z998⟩,Z1629,Z2337⟩,⟨⟨(R u91 Z512 91),Z3378,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u71 Z1148 71),Z1799,Z2466⟩,⟨⟨(R u70 Z664 70),Z3566,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1321 u122 122),(R u70 Z1946 70),(R Z2673 u60 60)⟩,⟨⟨(R u65 Z821 65),Z3742,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2124,Z2796⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3182 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,(R u1 Z1659 1),Z2360⟩,⟨⟨Z562,Z3427,Z562,Z562⟩,(R Z1184 u8 8),Z1842,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z700 7),Z3610,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1402 91),(R u7 Z1978 7),Z2713⟩,⟨⟨Z875,Z3786,Z875,Z875⟩,Z1522,(R Z2169 u122 122),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R u63 Z3235 63) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,(R u43 Z2383 43)⟩,⟨⟨Z593,Z3470,Z593,Z593⟩,(R Z1213 u72 72),(R Z1875 u5 5),Z2560⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,Z1434,Z2019,Z2756⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3817,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u63 Z1550 63),Z2276,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z457,Z3323,Z457,Z457⟩,⟨Z1105,Z4151,Z1105,Z1105⟩,(R Z1744 u66 66),Z2412⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1280,Z1905,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z777,Z3707,Z777,Z777⟩,(R (R Z1479 u89 89) u125 125),Z2054,Z2778⟩,⟨⟨Z963,Z3868,Z963,Z963⟩,(R Z1609 u64 64),Z2311,Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2907,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z3877,Z973,Z973⟩,Z1614,(R Z2326 u125 125)⟩,⟨⟨(R Z468 u66 66),Z3335,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1120 7),Z4163,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u51 Z1749 51),Z2435⟩,⟨⟨(R u6 Z638 6),Z3531,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1292 u58 58),(R u6 Z1918 6),Z2647⟩,⟨⟨(R Z787 u72 72),Z3715,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1484,(R u57 (R u43 Z2067 43) 57),Z2783⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u63 (R u57 Z3116 57) 63),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4046,Z1003,Z1003⟩,Z1636,Z2343⟩,⟨⟨Z530,Z3386,Z530,Z530⟩,(R u71 Z1156 71),(R Z1823 u44 44),Z2473⟩,⟨⟨(R u70 Z674 70),Z3582,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u123 (R u91 Z1366 91) 123),Z1952,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z847,Z3759,Z847,Z847⟩,Z1509,(R (R Z2141 u44 44) u58 58),Z2806⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3205 u122 122) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,(R (R Z4087 u60 60) u124 124),Z1045,Z1045⟩,(R (R Z1687 u105 105) u113 113),Z2366⟩,⟨⟨Z569,Z3437,Z569,Z569⟩,Z1191,Z1849,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z709,Z3619,Z709,Z709⟩,(R u91 Z1409 91),(R u71 Z1994 71),Z2726⟩,⟨⟨Z884,Z3794,Z884,Z884⟩,Z1529,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨Z434,Z3306,Z434,Z434⟩,⟨Z1079,(R (R Z4120 u60 60) u124 124),Z1079,Z1079⟩,Z1722,(R u43 Z2389 43)⟩,⟨⟨(R Z606 u5 5),Z3495,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u57 Z1226 57),Z1883,(R Z2567 u58 58)⟩,⟨⟨Z751,Z3665,Z751,Z751⟩,Z1450,(R Z2033 u8 8),Z2761⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3829,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R u91 Z1565 91),Z2285,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z3881,Z977,Z977⟩,Z1618,Z2330⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,(R u7 Z1127 7),(R u51 Z1758 51),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3550,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1306,(R u6 Z1924 6),(R u51 Z2653 51)⟩,⟨⟨(R u1 Z795 1),Z3721,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R u57 (R u43 Z2076 43) 57),Z2787⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3123 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1017,Z4052,Z1017,Z1017⟩,Z1640,Z2351⟩,⟨⟨(R Z550 u44 44),Z3413,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1168,Z1833,Z2479⟩,⟨⟨Z682,Z3589,Z682,Z682⟩,Z1375,(R u7 Z1967 7),Z2700⟩,⟨⟨Z858,Z3775,Z858,Z858⟩,Z1513,Z2158,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3209 u122 122) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1054 u69 69),Z4094,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,Z2371⟩,⟨⟨Z577,Z3445,Z577,Z577⟩,Z1198,Z1857,Z2541⟩,⟨⟨(R u71 Z721 71),Z3627,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R u71 Z2002 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z894 u66 66),Z3803,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1533,Z2262,Z2859⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3313 u124 124) u127 127),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1093 70),(R (R Z4137 u60 60) u124 124),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z612,Z3505,Z612,Z612⟩,Z1269,Z1890,Z2586⟩,⟨⟨(R Z760 u8 8),Z3680,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1454,Z2039,Z2766⟩,⟨⟨Z955,Z3837,Z955,Z955⟩,(R Z1584 u127 127),Z2297,Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z2926 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z990,Z3885,Z990,Z990⟩,Z1626,Z2334⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3373,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u71 Z1142 71),(R (R (R Z1796 u67 67) u107 107) u115 115),Z2463⟩,⟨⟨(R u6 Z653 6),Z3559,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1940 70),Z2660⟩,⟨⟨(R u1 Z806 1),Z3737,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,(R u57 Z2083 57),Z2792⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3179 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4061,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),Z2357⟩,⟨⟨Z554,Z3422,Z554,Z554⟩,Z1176,Z1838,Z2485⟩,⟨⟨(R u7 Z694 7),Z3596,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,(R u7 Z1974 7),Z2707⟩,⟨⟨(R Z868 u2 2),Z3782,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1518,(R (R Z2166 u105 105) u122 122),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4104,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,Z2380⟩,⟨⟨Z583,Z3465,Z583,Z583⟩,Z1207,Z1866,Z2553⟩,⟨⟨(R u71 Z729 71),Z3641,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,Z2011,Z2753⟩,⟨⟨(R u51 Z902 51),Z3810,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u63 Z1543 63),(R (R Z2272 u107 107) u124 124),(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z451,Z3319,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u66 66),(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨Z619,Z3514,Z619,Z619⟩,Z1274,(R Z1901 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z771,Z3690,Z771,Z771⟩,(R (R Z1476 u89 89) u125 125),Z2048,Z2771⟩,⟨⟨Z960,Z3854,Z960,Z960⟩,Z1592,Z2302,Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u63 (R u57 Z3106 57) 63),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z999,Z4036,Z999,Z999⟩,Z1630,Z2339⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3380,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u71 Z1150 71),Z1800,Z2467⟩,⟨⟨(R u70 Z667 70),Z3568,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u123 (R u91 Z1355 91) 123),(R u70 Z1947 70),Z2685⟩,⟨⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2126,Z2797⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3183 u58 58),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4081,Z1037,Z1037⟩,Z1661,Z2361⟩,⟨⟨Z564,Z3432,Z564,Z564⟩,(R Z1186 u8 8),Z1845,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3613,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1403 91),Z1979,Z2719⟩,⟨⟨Z876,Z3787,Z876,Z876⟩,Z1523,(R u43 Z2181 43),(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨Z421,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z421,Z421⟩,⟨(R u6 Z1073 6),Z4115,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1715 u2 2),(R u63 Z2385 63)⟩,⟨⟨Z596,Z3472,Z596,Z596⟩,(R Z1214 u72 72),(R Z1876 u5 5),(R Z2562 u58 58)⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,Z1436,Z2022,Z2757⟩,⟨⟨Z925,Z3823,Z925,Z925⟩,(R Z1555 u27 27),Z2278,(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z459,Z3325,Z459,Z459⟩,⟨Z1110,Z4158,Z1110,Z1110⟩,(R Z1745 u66 66),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R Z628 u69 69),Z3521,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1281,(R u6 Z1909 6),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z778,Z3708,Z778,Z778⟩,(R (R Z1480 u89 89) u125 125),(R Z2059 u72 72),Z2779⟩,⟨⟨Z964,Z3873,Z964,Z964⟩,(R Z1610 u64 64),Z2317,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2908,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z974,Z3878,Z974,Z974⟩,Z1615,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z469 u66 66),Z3337,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1122 7),(R (R Z4165 u60 60) u124 124),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u43 Z1751 43),Z2437⟩,⟨⟨(R u6 Z641 6),Z3534,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1293 u58 58),(R u6 Z1920 6),(R u51 Z2648 51)⟩,⟨⟨(R Z789 u72 72),Z3716,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1485,(R u57 Z2070 57),Z2784⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u63 (R u57 Z3117 57) 63),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1004,Z4049,Z1004,Z1004⟩,Z1637,Z2345⟩,⟨⟨Z532,Z3388,Z532,Z532⟩,Z1158,(R Z1824 u44 44),Z2474⟩,⟨⟨(R u70 Z676 70),Z3583,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u123 (R u91 Z1367 91) 123),Z1958,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z849,Z3760,Z849,Z849⟩,Z1510,(R Z2142 u58 58),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3206 u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,Z1693,Z2367⟩,⟨⟨Z574,Z3439,Z574,Z574⟩,Z1193,Z1850,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z714 71),Z3620,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u71 Z1997 71),Z2736⟩,⟨⟨Z886,Z3795,Z886,Z886⟩,Z1530,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨Z437,Z3310,Z437,Z437⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,(R u63 Z2390 63)⟩,⟨⟨Z607,Z3498,Z607,Z607⟩,(R u57 Z1234 57),Z1884,Z2579⟩,⟨⟨Z752,Z3666,Z752,Z752⟩,Z1451,(R Z2034 u8 8),Z2762⟩,⟨⟨Z951,Z3830,Z951,Z951⟩,(R u91 Z1566 91),Z2287,Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2923 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z978,Z3882,Z978,Z978⟩,Z1620,Z2331⟩,⟨⟨(R u43 Z478 43),Z3352,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u7 Z1129 7),(R u51 (R u43 Z1760 43) 51),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3553,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1307,(R u6 Z1925 6),(R u51 Z2654 51)⟩,⟨⟨(R u1 Z798 1),Z3722,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u57 (R u43 Z2078 43) 57),Z2788⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z3124 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1019,Z4058,Z1019,Z1019⟩,(R u1 Z1644 1),Z2353⟩,⟨⟨(R Z551 u44 44),Z3415,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1170,Z1834,Z2482⟩,⟨⟨Z686,Z3591,Z686,Z686⟩,Z1386,(R u7 Z1968 7),Z2703⟩,⟨⟨Z860,Z3776,Z860,Z860⟩,Z1514,Z2161,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z3210 u122 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z4097,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1698,Z2372⟩,⟨⟨Z578,Z3446,Z578,Z578⟩,Z1200,Z1860,Z2545⟩,⟨⟨(R u71 Z723 71),Z3632,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1427 u124 124),(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R Z895 u66 66),Z3805,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1534,Z2264,Z2871⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R Z3315 u124 124) u127 127),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1095 70),Z4138,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,(R u43 Z2395 43)⟩,⟨⟨Z613,Z3509,Z613,Z613⟩,Z1270,Z1892,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z761 u8 8),Z3684,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1457,Z2042,Z2767⟩,⟨⟨Z956,Z3839,Z956,Z956⟩,Z1587,Z2299,Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z2927 57),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z993,Z3886,Z993,Z993⟩,Z1627,Z2335⟩,⟨⟨(R u91 Z503 91),Z3375,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u71 Z1144 71),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2464⟩,⟨⟨Z656,Z3563,Z656,Z656⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1941 70),Z2663⟩,⟨⟨(R u1 Z809 1),Z3739,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,Z2117,Z2793⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3180 u58 58) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1032,Z4077,Z1032,Z1032⟩,(R u1 Z1655 1),Z2358⟩,⟨⟨Z557,Z3424,Z557,Z557⟩,Z1178,Z1839,Z2486⟩,⟨⟨(R u7 Z695 7),Z3602,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1399 u27 27) u60 60),(R u7 Z1976 7),Z2710⟩,⟨⟨Z872,Z3783,Z872,Z872⟩,Z1519,(R (R Z2167 u105 105) u122 122),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),(R (R Z4110 u60 60) u124 124),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,Z2381⟩,⟨⟨Z584,Z3467,Z584,Z584⟩,(R Z1210 u72 72),Z1869,Z2554⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,Z2016,Z2754⟩,⟨⟨(R u51 Z905 51),Z3811,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 Z1544 63),(R (R Z2273 u107 107) u124 124),(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z453,Z3320,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4149,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u66 66),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨Z622,Z3515,Z622,Z622⟩,Z1275,(R Z1903 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z772,Z3691,Z772,Z772⟩,(R (R Z1477 u89 89) u125 125),Z2049,Z2776⟩,⟨⟨Z961,Z3861,Z961,Z961⟩,Z1593,Z2304,Z2899⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z3110 57),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1000,Z4037,Z1000,Z1000⟩,Z1631,Z2340⟩,⟨⟨Z527,Z3382,Z527,Z527⟩,(R u71 Z1152 71),(R Z1820 u44 44),Z2468⟩,⟨⟨(R u70 Z668 70),Z3569,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u123 (R u91 Z1357 91) 123),(R u70 Z1949 70),Z2686⟩,⟨⟨(R u65 Z830 65),Z3749,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2135,Z2802⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3198,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1039,Z4082,Z1039,Z1039⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨Z565,Z3433,Z565,Z565⟩,(R Z1187 u8 8),Z1846,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3614,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1404 91),(R u71 Z1988 71),Z2721⟩,⟨⟨Z878,Z3789,Z878,Z878⟩,Z1525,(R u43 Z2188 43),(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨Z424,(R u63 (R Z3237 u59 59) 63),Z424,Z424⟩,⟨(R u6 Z1074 6),Z4116,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1716 u2 2),Z2386⟩,⟨⟨Z599,Z3488,Z599,Z599⟩,(R Z1215 u72 72),Z1879,(R Z2563 u58 58)⟩,⟨⟨Z745,Z3658,Z745,Z745⟩,Z1439,Z2023,Z2758⟩,⟨⟨(R u91 Z926 91),Z3826,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1561 91),Z2280,Z2886⟩⟩,⟨⟨⟨Z460,Z3327,Z460,Z460⟩,⟨(R u7 Z1113 7),(R (R Z4159 u60 60) u124 124),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R Z630 u69 69),Z3522,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1283,(R u6 Z1912 6),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z781,Z3710,Z781,Z781⟩,Z1481,(R Z2060 u72 72),Z2780⟩,⟨⟨Z965,Z3874,Z965,Z965⟩,(R Z1611 u64 64),(R (R Z2323 u105 105) u125 125),Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464016 ok2464016)
