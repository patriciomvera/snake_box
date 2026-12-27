import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 2064508) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 1062977070778040484)) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 14027448525) (lf 132507057873101)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 122610379350227) (lf 141303419314353)) (node (node (lf 125905692565667) (lf 116560447045686) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311917) (lf 69825364451359) (lf 1720444884026638398))) (node (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 14564335813) (lf 16712081641)) (node (node (lf 88520954912905) (lf 3490135) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286613) (lf 1531274456747122708) (lf 8855504637150434525356)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 53332555817045) (lf 991351)) (node (node (lf 100616656707747) (lf 128655343566906) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956063) (lf 53332690051153) (lf 1153061708313116862))) (node (node (node (lf 1243022086335823893) (lf 3162411) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 7449600047) (lf 129206509478091) (lf 130307900334283)) (node (node (lf 1270064574955225115) (lf 3375461) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 34638307680279) (lf 778329) (lf 140203773485263)) (node (node (lf 10625756967207516225564) (lf 136349643374616) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9150418326558640242840) (lf 105180088500219139439820828) (lf 141303956299993)) (node (node (lf 89464347826477860678582308) (lf 123159530176596) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 123709890961569) (lf 141304224686273))) (node (node (node (lf 954862087519248530) (lf 3424567) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416605737) (lf 15906513101) (lf 62129722712109)) (node (node (lf 1946378261) (lf 3408241) (lf 1946378261) (lf 1946378261)) (lf 1107989974287311014) (lf 136904298930389) (lf 132507192107241)) (node (node (lf 11476967587) (lf 139649252048936) (lf 11476967587) (lf 11476967587)) (lf 12752216234) (lf 139103053717661) (lf 208915598770236)) (node (node (lf 8560118009301034123428) (lf 125359358771296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260921) (lf 1876069) (lf 3482023)))) (node (node (node (node (lf 17717067785) (lf 3195157) (lf 17717067785) (lf 17717067785)) (node (lf 1053944579064430763) (lf 138554169589866) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197630113) (lf 1908841)) (node (node (lf 18143619751945) (lf 3178833) (lf 18143619751945) (lf 18143619751945)) (lf 1080969475564880044) (lf 15101206733) (lf 130307900350637)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 66524279119897) (lf 121510733439131) (lf 9445818464107210014896)) (node (node (lf 125906229469349) (lf 1490998) (lf 125906229469349) (lf 125906229469349)) (lf 95507501207548606221221916) (lf 123710025195679) (lf 141304358953183))) (node (node (node (lf 10134659219) (lf 3277089) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 14564237449) (lf 1117024664621449384)) (node (node (lf 119309428007061) (lf 3391835) (lf 119309428007061) (lf 119309428007061)) (lf 11363446580124630417428) (lf 121510330785941) (lf 1957999)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 51133398294605) (lf 974903)) (node (node (lf 100066833784994) (lf 139650460008506) (lf 100066833784994) (lf 100066833784994)) (lf 69823216705583) (lf 53332555800609) (lf 141304359002337))) (node (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 128656686547147) (lf 131407411962027)) (node (node (lf 102814874558611) (lf 3506533) (lf 102814874558611) (lf 102814874558611)) (lf 93696104703966975552176150) (lf 6510288981) (lf 1080995317913600174)) (node (node (lf 123705863954585) (lf 100066832859176) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399019) (lf 123709890977949) (lf 141303956185305)) (node (node (lf 92919941079177) (lf 131955623329876) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866551) (lf 141302345441441) (lf 141303956119745))) (node (node (node (lf 2080579607) (lf 3391803) (lf 2080579607) (lf 2080579607)) (lf 11215908654132681343016) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 4093911069) (lf 3506545) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 136903762026649) (lf 141303419363561)) (node (node (lf 15235113123) (lf 116560312827956) (lf 15235113123) (lf 15235113123)) (lf 104466155389082) (lf 9298167940976811278492) (lf 1711436585126035516)) (node (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738222010401) (lf 1603340847951945764) (lf 3178761)))) (node (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 139654083887216) (lf 3020251173) (lf 3020251173)) (lf 1153027620231053472) (lf 66528037642281)) (node (node (lf 84628054252200188107194376) (lf 3391829) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959857203) (lf 1080987069898670284) (lf 132507057823949)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 122610245001371) (lf 9445818463007429755056)) (node (node (lf 1026919682362613922) (lf 138550679928886) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356244535) (lf 140202699612319) (lf 141304358756543))) (node (node (node (lf 14161207443) (lf 3162407) (lf 14161207443) (lf 14161207443)) (lf 3288719403) (lf 15638143113) (lf 1630363545496281130)) (node (node (lf 7969714099905612644488) (lf 3277149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12349513892) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 105563317338136) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280857) (lf 68725718605853) (lf 139654621749430)) (node (node (lf 26940786663461) (lf 125357211287616) (lf 26940786663461) (lf 26940786663461)) (lf 96111964126363120197550110) (lf 12986944728738332016672) (lf 141304358969537))) (node (node (node (lf 117110136283283) (lf 3375413) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 120407194820755) (lf 3391851) (lf 120407194820755) (lf 120407194820755)) (lf 135802505339063) (lf 6510288921) (lf 62129856946281)) (node (node (lf 123708011454621) (lf 119858042454056) (lf 123708011454621) (lf 123708011454621)) (lf 34638576115739) (lf 139103053766861) (lf 1153058410315186392)) (node (node (lf 101716168335497) (lf 123159932829786) (lf 101716168335497) (lf 101716168335497)) (lf 140200551833759) (lf 9445746397716005191840) (lf 9482770506747171569856))) (node (node (node (lf 87421443301523) (lf 3195197) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 14966972619) (lf 62129722662957)) (node (node (lf 6241624093) (lf 3424627) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 16711884953) (lf 132507191877809)) (node (node (lf 55528894308389) (lf 1474612) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 6510338139) (lf 17181941980)) (node (node (lf 96218878664867) (lf 128658162139236) (lf 96218878664867) (lf 96218878664867)) (lf 11806208975238779502624) (lf 128108474425541) (lf 3195149)))) (node (node (node (node (lf 1679533) (lf 3490073) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 15369609413) (lf 132506789388457)) (node (node (lf 119307280507029) (lf 3539285) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286643) (lf 119860996235410) (lf 139104127590605)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 999920078253801626) (lf 1859795)) (node (node (lf 30239724216359) (lf 119859250413626) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211759) (lf 1144037465621381278) (lf 140203773386943))) (node (node (node (lf 29139004497941) (lf 3408169) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 127557845942408) (lf 199018987479082)) (node (node (lf 7969822190145161560200) (lf 3440993) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217803412) (lf 990910679573217428) (lf 132507192090831)) (node (node (lf 53330676293661) (lf 125354526933016) (lf 53330676293661) (lf 53330676293661)) (lf 136901614182553) (lf 68725987057741) (lf 1693419988264353848)) (node (node (lf 57727649128485) (lf 136352327729216) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117051) (lf 141302345490641) (lf 141304224751857))) (node (node (node (lf 117110136348821) (lf 3506485) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 14832738507) (lf 1941613)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 66526426865689) (lf 13577312605488510992432)) (node (node (lf 1008911880453079196) (lf 128654135607336) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 11584834534455803985946) (lf 123709890928797) (lf 1153058409375531192)) (node (node (lf 101716705222793) (lf 131956025983066) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751483038) (lf 15772459235) (lf 3219847))) (node (node (node (lf 86871620378770) (lf 3277119) (lf 86871620378770) (lf 86871620378770)) (lf 132503030849705) (lf 1712209) (lf 68726792429613)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 190221820592219) (lf 141303419347153)) (node (node (lf 95119098552483) (lf 138550545711156) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 6510338079) (lf 69826438225983)) (node (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 130307766132901) (lf 3326221))))) (node (node (node (node (node (lf 1327250) (lf 3293455) (lf 1327250) (lf 1327250)) (node (lf 129205167022243) (lf 2080894) (lf 129205167022243) (lf 129205167022243)) (lf 106115288670369) (lf 1044961022799544484)) (node (node (lf 18143619768341) (lf 3473729) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 15101206735) (lf 132507057873069)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (lf 66524816023605) (lf 122610379350219) (lf 132506789224625)) (node (node (lf 125906229436579) (lf 119858981978166) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311901) (lf 8523603999) (lf 14093884494345342271550))) (node (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 15638077637) (lf 136905372803241)) (node (node (lf 101715631349909) (lf 3539287) (lf 101715631349909) (lf 101715631349909)) (lf 31339638464533) (lf 1531274456747122708) (lf 9298240007368015970476)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 136901614297257) (lf 53332555817037) (lf 8121147447)) (node (node (lf 100617059377319) (lf 131953878499386) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 53332690051105) (lf 1148553160883421374))) (node (node (node (lf 1243039678521868309) (lf 3195179) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 11879702699) (lf 129207314784459) (lf 130307900334251)) (node (node (lf 87421711769747) (lf 3391845) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 6376071191) (lf 140203773485231)) (node (node (lf 106113677910173) (lf 138548666662936) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405433495704) (lf 123709890978005) (lf 141303956299961)) (node (node (lf 89464347826477860678582280) (lf 125358553464916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117023) (lf 141302345474257) (lf 141304224555201))) (node (node (node (lf 954862087519273109) (lf 3506487) (lf 954862087519273109) (lf 954862087519273109)) (lf 62125695672361) (lf 14832738501) (lf 68726792478821)) (node (node (lf 4093878299) (lf 3441009) (lf 4093878299) (lf 4093878299)) (lf 1107989974287310998) (lf 123709622493337) (lf 141303419363565)) (node (node (lf 15235063971) (lf 100067638165556) (lf 15235063971) (lf 15235063971)) (lf 12752216218) (lf 9298167940976811344076) (lf 208915598639164)) (node (node (lf 8560081976655523119240) (lf 1835104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260913) (lf 59930430971941) (lf 3514795)))) (node (node (node (node (lf 11342651529) (lf 3227925) (lf 11342651529) (lf 11342651529)) (node (lf 1053944579064422562) (lf 139653681234026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 869299194036617376) (lf 66528037642341)) (node (node (lf 84628054252200188107210772) (lf 3211601) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1080969475564880040) (lf 16174948557) (lf 139104127639757)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 121510733373595) (lf 8892402629997261095088)) (node (node (lf 125906229502117) (lf 128655075131446) (lf 125906229502117) (lf 125906229502117)) (lf 95509714830349899919622172) (lf 140202833862863) (lf 141304358953151))) (node (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 15637979273) (lf 1925227)) (node (node (lf 101715631349897) (lf 3440987) (lf 101715631349897) (lf 101715631349897)) (lf 11363464594523139899412) (lf 117112149942421) (lf 69826572574827)) (node (node (lf 8191210140627843104918) (lf 98966247473176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184565) (lf 68725718605909) (lf 17114800375)) (node (node (lf 100067236446375) (lf 116561118134336) (lf 100067236446375) (lf 100067236446375)) (lf 69823216705567) (lf 53332555735073) (lf 141304359002305))) (node (node (node (lf 117108257235091) (lf 3211569) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 128657491853515) (lf 131407411765419)) (node (node (lf 120407060603027) (lf 3539301) (lf 120407060603027) (lf 120407060603027)) (lf 93696104730989123407757334) (lf 8120901717) (lf 1144046262788145326)) (node (node (lf 123708011454623) (lf 102265856147496) (lf 123708011454623) (lf 123708011454623)) (lf 34638710399003) (lf 121510733455565) (lf 141303956185273)) (node (node (lf 128104447402149) (lf 136353669906516) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 141302345375905) (lf 141303419248833))) (node (node (node (lf 3691192343) (lf 3440955) (lf 3691192343) (lf 3691192343)) (lf 11216124826914795126824) (lf 14027448523) (lf 68726792478765)) (node (node (lf 6241394717) (lf 3539313) (lf 6241394717) (lf 6241394717)) (lf 35737953558581) (lf 16711950553) (lf 132507192074449)) (node (node (lf 1017906985415508131) (lf 119858847760436) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 35738222026805) (lf 9298154428528259072156) (lf 141304224653533)) (node (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 35738221944865) (lf 195720049893412) (lf 3211529)))) (node (node (node (node (lf 147339658756124) (lf 3375385) (lf 147339658756124) (lf 147339658756124)) (node (lf 7315234859) (lf 138555109113976) (lf 7315234859) (lf 7315234859)) (lf 9445602264933327044768) (lf 1621361844068098148)) (node (node (lf 88520954929301) (lf 3424597) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 14698586323) (lf 132507057823917)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (lf 106115288719541) (lf 120410684874907) (lf 24831246386)) (node (node (lf 1026919682631049378) (lf 139650191573046) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244527) (lf 1144037465621479630) (lf 140204310388959))) (node (node (node (lf 14161240211) (lf 3227943) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 127557846040772) (lf 1630363545496281130)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12349513876) (lf 121510330671253) (lf 1648379043718709294)) (node (node (lf 53330676293663) (lf 116558433779736) (lf 53330676293663) (lf 53330676293663)) (lf 106115288604825) (lf 53332555767885) (lf 2039929)) (node (node (lf 57727112241189) (lf 1572928) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405495) (lf 12986944727638820388896) (lf 141304358904033))) (node (node (node (lf 99516339658901) (lf 3391797) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 3441003) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 8120901657) (lf 62129856946257)) (node (node (lf 123708011454617) (lf 123156577386536) (lf 123708011454617) (lf 123708011454617)) (lf 32439015923739) (lf 139103053766813) (lf 1153058410315186360)) (node (node (lf 128105521160359) (lf 125358956118106) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 9445746397716005126304) (lf 9482770506746634698944))) (node (node (node (lf 100615582834835) (lf 3277117) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783085) (lf 16040714443) (lf 68727060930637)) (node (node (lf 10805813403) (lf 3473779) (lf 10805813403) (lf 10805813403)) (lf 35737953558569) (lf 1117015867454554264) (lf 141303419347177)) (node (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 69825498701915) (lf 140754468831452)) (node (node (lf 102816082665643) (lf 131956697071716) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238511067168) (lf 128108474425509) (lf 3244301)))) (node (node (node (node (lf 13691617436) (lf 3522841) (lf 13691617436) (lf 13691617436)) (lf 4094009381) (lf 15369674949) (lf 16712016101)) (node (node (lf 101715631349911) (lf 3359063) (lf 101715631349911) (lf 101715631349911)) (lf 31339638579221) (lf 1744981) (lf 139104127590573)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 990912328639266970) (lf 16510632146)) (node (node (lf 161631296618535) (lf 123157785346106) (lf 161631296618535) (lf 161631296618535)) (lf 35738356211743) (lf 1144036915530023070) (lf 1153061708850118878))) (node (node (node (lf 46731190542357) (lf 3424553) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 127557846040712) (lf 131407546245347)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 972894631594852500) (lf 132507192090799)) (node (node (lf 53330676293657) (lf 1245208) (lf 53330676293657) (lf 53330676293657)) (lf 7084382990303170461848) (lf 68725987057693) (lf 13872496543862660726840)) (node (node (lf 57728185999397) (lf 138551351017536) (lf 57728185999397) (lf 57728185999397)) (lf 106115691372719) (lf 123710025113761) (lf 141304224751841))) (node (node (node (lf 810733705035423890) (lf 3522869) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737416622121) (lf 15906480331) (lf 62129722712165)) (node (node (lf 981886983818403986) (lf 3309935) (lf 981886983818403986) (lf 981886983818403986)) (lf 135802505322663) (lf 66526963769369) (lf 13577312605488510795824)) (node (node (lf 1008911880453079192) (lf 131952670539816) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11584825526706189451290) (lf 139103322218701) (lf 2072701)) (node (node (lf 128105521225897) (lf 136354072559706) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588483047582) (lf 15369789603) (lf 3350935))) (node (node (node (lf 100065759912082) (lf 3350935) (lf 100065759912082) (lf 100065759912082)) (lf 132504104607919) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 14832378013) (lf 3375481) (lf 14832378013) (lf 14832378013)) (lf 66524279136297) (lf 1558297154291458074) (lf 141303419347121)) (node (node (lf 99517145063587) (lf 139650057355316) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977645) (lf 69825498701855) (lf 1720444884563640414)) (node (node (lf 129205167038635) (lf 1917034) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 128108474179749) (lf 3162383))))) (node (node (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 837765199746654370) (lf 131957099724906) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695665) (lf 1062975421309026468)) (node (node (lf 31337759301653) (lf 3522881) (lf 31337759301653) (lf 31337759301653)) (lf 864788446912544936) (lf 16174948559) (lf 139104127639781)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 122610379350171) (lf 141303419117745)) (node (node (lf 99517413531813) (lf 123157516910646) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 123710025195727) (lf 14093884494345342271550))) (node (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 14027366537) (lf 16175145129)) (node (node (lf 119307817394325) (lf 3227993) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608782372) (lf 186922882998292) (lf 9298226494919463764140)) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (lf 136901614297241) (lf 68725987057755) (lf 1040503)) (node (node (lf 100617059360931) (lf 136351925076026) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 53332690018337) (lf 141304359002361))) (node (node (node (lf 1243039680132513813) (lf 3260715) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 11879702695) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 102815008792731) (lf 3424613) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730989123407855654) (lf 1540295950055702550) (lf 1144046262788374734)) (node (node (lf 123705863954589) (lf 139648178307096) (lf 123705863954589) (lf 123705863954589)) (lf 9150449853405299277976) (lf 123709890977997) (lf 136905775456441)) (node (node (lf 89464347826477860678565896) (lf 1736788) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309487) (lf 123709890896033) (lf 141303956250849))) (node (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (lf 62126769446957) (lf 15906480325) (lf 59930565189709)) (node (node (lf 6241361947) (lf 3457393) (lf 6241361947) (lf 6241361947)) (lf 1107986675685179542) (lf 16711885013) (lf 132507192107217)) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (lf 104466155389082) (lf 8265136760400524181660) (lf 1711436585126035516)) (node (node (lf 8560118005452542083208) (lf 128657893703776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260897) (lf 195720318353509) (lf 3547567)))) (node (node (node (node (lf 11275534473) (lf 3277077) (lf 11275534473) (lf 11275534473)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 1153027620231119024) (lf 62129454227497)) (node (node (lf 84628054252196339615170568) (lf 3342673) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1080969475564863656) (lf 132506252353741) (lf 139104127639725)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (lf 66524816023593) (lf 122610245066955) (lf 9445818464107209818288)) (node (node (lf 810742502202319010) (lf 131953610063926) (lf 810742502202319010) (lf 810742502202319010)) (lf 95509714816837451367415836) (lf 140202833862815) (lf 141304358887647))) (node (node (node (lf 14161191059) (lf 3195173) (lf 14161191059) (lf 14161191059)) (lf 1062946280693907620) (lf 15638143185) (lf 61030211084331)) (node (node (lf 119309428072601) (lf 3490139) (lf 119309428072601) (lf 119309428072601)) (lf 11363464596172608667668) (lf 121510599237829) (lf 62129856929839)) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 51133398294557) (lf 16712130743)) (node (node (lf 100067236438178) (lf 119859653066816) (lf 100067236438178) (lf 100067236438178)) (lf 69823216672815) (lf 12986944728738600517712) (lf 141304358969585))) (node (node (node (lf 99516339626131) (lf 3309873) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 1679437) (lf 129207851638955)) (node (node (lf 120409073885339) (lf 3309929) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091751) (lf 5973385241) (lf 1144045712696787118)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 33539064487979) (lf 139103053766869) (lf 141303956054201)) (node (node (lf 101716705222823) (lf 138552693194836) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 9445746397716005191888) (lf 9482770506747171700960))) (node (node (node (lf 3691241495) (lf 3506491) (lf 3691241495) (lf 3691241495)) (lf 11216124835161333678124) (lf 14966989007) (lf 68727060930661)) (node (node (lf 4093878293) (lf 3359091) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 15101272217) (lf 132507192074417)) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (lf 35738222026797) (lf 9298167940976408625308) (lf 140754468831452)) (node (node (lf 1342104577880981547) (lf 139653010145376) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 11806208975238779568176) (lf 195720318328868) (lf 3227913)))) (node (node (node (node (lf 1417373) (lf 3408153) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 139654620758136) (lf 3288703013) (lf 3288703013)) (lf 1153027619828400288) (lf 136905372803301)) (node (node (lf 84122774184073) (lf 3473749) (lf 84122774184073) (lf 84122774184073)) (lf 1378133375436881971) (lf 14295916691) (lf 139104396091597)) (node (node (lf 6375858207) (lf 3473789) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 999920078253867210) (lf 2023651)) (node (node (lf 1026919682631073957) (lf 105565599039546) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356244511) (lf 1008928926708908190) (lf 140204310388927))) (node (node (node (lf 945840594210685075) (lf 3309863) (lf 945840594210685075) (lf 945840594210685075)) (lf 4228259887) (lf 118761216049288) (lf 1630363545496281130)) (node (node (lf 7969822186296669536392) (lf 3375457) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167217803412) (lf 990910679573217476) (lf 1648386740300103726)) (node (node (lf 35736342732825) (lf 119856968712216) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184553) (lf 68725987057749) (lf 1693419988264484952)) (node (node (lf 57727112241161) (lf 128655746220096) (lf 57727112241161) (lf 57727112241161)) (lf 106115691405487) (lf 123710025212113) (lf 141304358904001))) (node (node (node (lf 117108525703317) (lf 3424565) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 14027432139) (lf 1062978719843958954)) (node (node (lf 120409073868947) (lf 3457387) (lf 120409073868947) (lf 120409073868947)) (lf 135802102669479) (lf 66526963769429) (lf 62129856716849)) (node (node (lf 864779649745649816) (lf 125355600674856) (lf 864779649745649816) (lf 864779649745649816)) (lf 11584834534455804051498) (lf 123709890928845) (lf 1153058410315055288)) (node (node (lf 128104984289445) (lf 1785946) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548590) (lf 9445746397715736690848) (lf 9482770504547611443392))) (node (node (node (lf 100615985504407) (lf 3309885) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849709) (lf 16040845519) (lf 68727060930605)) (node (node (lf 10537361557) (lf 3506547) (lf 10537361557) (lf 10537361557)) (lf 35737953558553) (lf 1794139) (lf 132507057856721)) (node (node (lf 1315079681447624741) (lf 131953475846196) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 68723570860085) (lf 53332690034719) (lf 16980476124)) (node (node (lf 129204361732267) (lf 136354743648356) (lf 129204361732267) (lf 129204361732267)) (lf 11806208974138999439392) (lf 125909316706469) (lf 3260685)))) (node (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (lf 7315234853) (lf 125908377247941) (lf 136904835899561)) (node (node (lf 101715094462601) (lf 3408215) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834789) (lf 51133264076821) (lf 9298240007368016167116)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 106115288719513) (lf 999919527894007962) (lf 2023543)) (node (node (lf 161631833538599) (lf 125356808634426) (lf 161631833538599) (lf 161631833538599)) (lf 69823350956087) (lf 1843297) (lf 1153061708850118846))) (node (node (node (lf 46732801155093) (lf 3457321) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 1044953874766004360) (lf 131407546245323)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (lf 31339772796951) (lf 990909030104334484) (lf 140203907735759)) (node (node (lf 10625612834976808796184) (lf 128653061865496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9150449853405433594024) (lf 68725718556749) (lf 1693419987324829752)) (node (node (lf 57727112224777) (lf 139650862661696) (lf 57727112224777) (lf 57727112224777)) (lf 106115691372703) (lf 141302345490593) (lf 141304224751809))) (node (node (node (lf 954848893111279762) (lf 3359031) (lf 954848893111279762) (lf 954848893111279762)) (lf 62125695688745) (lf 14027432133) (lf 68727060930667)) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (lf 135802505322647) (lf 12691900407449987481624) (lf 13577312605488242360368)) (node (node (lf 1008911880453062808) (lf 136350717116456) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11584834533905444192282) (lf 139103322218653) (lf 68726792364093)) (node (node (lf 128105521160329) (lf 138553095848026) (lf 128105521160329) (lf 128105521160329)) (lf 9371806279240076607646) (lf 15772442787) (lf 3416479))) (node (node (node (lf 100066162573463) (lf 3375425) (lf 100066162573463) (lf 100066162573463)) (lf 106114751766697) (lf 184724396580940) (lf 132507057873125)) (node (node (lf 14832345237) (lf 3408249) (lf 14832345237) (lf 14832345237)) (lf 66524279136281) (lf 190221686366234) (lf 132507057660081)) (node (node (lf 125905424130211) (lf 102266795671606) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977629) (lf 8523604059) (lf 1720444884563640382)) (node (node (lf 102816082649251) (lf 1966192) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 130307497435301) (lf 3211535))))) (node (node (node (node (node (lf 17716936713) (lf 3178773) (lf 17716936713) (lf 17716936713)) (node (lf 1053937981860438178) (lf 136355146301546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197695649) (lf 1062977070777794724)) (node (node (lf 18143619768329) (lf 3547567) (lf 18143619768329) (lf 18143619768329)) (lf 1080961229026328744) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 121510733439179) (lf 9445818464107210014928)) (node (node (lf 125905692598437) (lf 125356540198966) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 140202833862875) (lf 141304358953199))) (node (node (node (lf 13825851550) (lf 3211553) (lf 13825851550) (lf 13825851550)) (lf 11879686309) (lf 15638143173) (lf 16712016041)) (node (node (lf 101715094446217) (lf 3359067) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608782356) (lf 186923151433748) (lf 9298240007367613317292)) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 53332555816989) (lf 8523800631)) (node (node (lf 95668787273890) (lf 138550948364346) (lf 95668787273890) (lf 95668787273890)) (lf 69823216705591) (lf 53332555800657) (lf 141304359002353))) (node (node (node (lf 86321931657363) (lf 3309867) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 119860593524939) (lf 131407411962059)) (node (node (lf 120407194837147) (lf 3457381) (lf 120407194837147) (lf 120407194837147)) (lf 93696104730989123407855638) (lf 1777753) (lf 1144046262788374702)) (node (node (lf 106113677910169) (lf 98967321215016) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 139103322218715) (lf 136905775325369)) (node (node (lf 97318121824421) (lf 128657088397396) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 141302345474209) (lf 141303956250817))) (node (node (node (lf 30238650343447) (lf 3359035) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 15906611405) (lf 59930565189677)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (lf 1107989974220062870) (lf 14564368537) (lf 132507192107185)) (node (node (lf 15235080355) (lf 105565196386356) (lf 15235080355) (lf 15235080355)) (lf 12550750362) (lf 9298167940976811344028) (lf 1711436585126035516)) (node (node (lf 8560118009301034123400) (lf 131956428636256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356228129) (lf 1603340847951945764) (lf 3383707)))) (node (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 138554572243056) (lf 3288703019) (lf 3288703019)) (lf 1153027620231119008) (lf 66527500738601)) (node (node (lf 84628054252200188107210760) (lf 3375445) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3691421747) (lf 16175079633) (lf 139104396091621)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 66524816023577) (lf 122610245066907) (lf 9445818464106941382832)) (node (node (lf 1026915284316102818) (lf 136351656640566) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1564735) (lf 140202699612367) (lf 141304358887615))) (node (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 15638077577) (lf 199018987487339)) (node (node (lf 6789122479188201341064) (lf 3178845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 121510599237781) (lf 69826572574767)) (node (node (lf 35736342749209) (lf 102264782405656) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280873) (lf 68725718605901) (lf 17114783927)) (node (node (lf 1384489) (lf 123158187999296) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 12986944728738600517664) (lf 141304358969569))) (node (node (node (lf 117108525670547) (lf 3227955) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 102815008776339) (lf 3359083) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 8120967257) (lf 1974385)) (node (node (lf 123705863938201) (lf 116559507521576) (lf 123705863938201) (lf 123705863938201)) (lf 33539064487963) (lf 121510733455517) (lf 136904835801273)) (node (node (lf 128104984289447) (lf 139652204838996) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833775) (lf 8302034753247350751392) (lf 9482770506747171700928))) (node (node (node (lf 1252030385236410391) (lf 3522875) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 11216124835161333661736) (lf 16040730831) (lf 62129722662989)) (node (node (lf 6241361941) (lf 3391859) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 136904298930329) (lf 141303419363537)) (node (node (lf 29140078370853) (lf 125356405981236) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 1826911) (lf 17181941996)) (node (node (lf 1342130966160048171) (lf 1867876) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 11806208975238779568160) (lf 130307766132963) (lf 3178765)))) (node (node (node (node (lf 1679517) (lf 3424537) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 139654889193596) (lf 4094042157) (lf 4094042157)) (lf 14295867589) (lf 16175145189)) (node (node (lf 101715094462613) (lf 3490133) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 14698569875) (lf 139104396091565)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 101717107974297) (lf 999920078253867162) (lf 2023635)) (node (node (lf 1368103) (lf 116560715481146) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 1144037465621479582) (lf 140204310257855))) (node (node (node (lf 1220629) (lf 3375401) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 127557309071496) (lf 199018853261354)) (node (node (lf 7969822190145161576584) (lf 3408225) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148048020) (lf 8117540287063797563540) (lf 140203907735787)) (node (node (lf 53328528777241) (lf 123155503644696) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184537) (lf 53332555767837) (lf 1693419988264484920)) (node (node (lf 31339370061861) (lf 131954281152576) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405471) (lf 123710025179297) (lf 141304358772929))) (node (node (node (lf 117110136316053) (lf 3473717) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 13758980293) (lf 1071985919098699946)) (node (node (lf 837756402579759250) (lf 3309933) (lf 837756402579759250) (lf 837756402579759250)) (lf 135802102669463) (lf 53332287332377) (lf 13577312605488510992464)) (node (node (lf 1008894837821505688) (lf 1376296) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 11584834534455804051482) (lf 139103322218709) (lf 1121531562716496056)) (node (node (lf 128105521160357) (lf 128657491050586) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548574) (lf 9445746396616225063072) (lf 9482761497348356702400))) (node (node (node (lf 100615985488019) (lf 3162431) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783081) (lf 1071978771065200842) (lf 68726792429645)) (node (node (lf 14832345243) (lf 3539315) (lf 14832345243) (lf 14832345243)) (lf 66524816023607) (lf 52233044189211) (lf 132507057856689)) (node (node (lf 1315106069726691365) (lf 136351522422836) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 68723570860077) (lf 8523620447) (lf 2089087)) (node (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 130307766132933) (lf 3293453)))) (node (node (node (node (lf 18119770142) (lf 3195163) (lf 18119770142) (lf 18119770142)) (lf 7315365933) (lf 125358554316997) (lf 15638241449)) (node (node (lf 119309428007063) (lf 3424599) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 186923151458389) (lf 9298240007368016167084)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 136902151184567) (lf 1810525) (lf 8523817079)) (node (node (lf 96218610196643) (lf 1523770) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956079) (lf 53332690051161) (lf 1153061708849987774))) (node (node (node (lf 46732801187861) (lf 3522857) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 1270046982769180699) (lf 3539297) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 34638441930775) (lf 990910679573102740) (lf 140203907735727)) (node (node (lf 10625756950164884652056) (lf 131951596797976) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9150449853405433594008) (lf 68725718556701) (lf 141303956300009)) (node (node (lf 89462576903014139050622984) (lf 119860995244116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117047) (lf 141302345474265) (lf 141304224686305))) (node (node (node (lf 954862087250813074) (lf 3408183) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446959) (lf 14832771277) (lf 62129722712141)) (node (node (lf 2214830107) (lf 3375473) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 15101272277) (lf 13577312604388730732592)) (node (node (lf 11208532131) (lf 138549740404776) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 139103053717709) (lf 208915598770268)) (node (node (lf 6789194545579406164104) (lf 139652607492186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 128658163130530) (lf 3449251))) (node (node (node (lf 100066162565266) (lf 3408193) (lf 100066162565266) (lf 100066162565266)) (lf 132503030833321) (lf 184725470322764) (lf 139104396091627)) (node (node (lf 990879889489084564) (lf 3424633) (lf 990879889489084564) (lf 990879889489084564)) (lf 35737953542185) (lf 190221820583962) (lf 141303419314385)) (node (node (lf 99517413499043) (lf 105565330604086) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311925) (lf 6376087583) (lf 1720444884563509310)) (node (node (lf 129204361715875) (lf 2031736) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 1062977070778040516) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x30fe29a84a316f21d9a61ec293058d291652288c498770c641584c3987220b1a61bc7bf0ed930d632c877490bb19942f2481390ba24744094c338cc61d82618c2930e2530be3d2876c985b196c615c60b0bc929be537801e98530a3c1634c2782660e6c1f94c2580720a9a611c30305220dac1524c218aee1dea60fc521093d3076224851a9837196c2f24c198e76305e47d88ed8fce23b438947ef8fde004a60ac7210e75304e46788fa98230c245a04c0f860630245f94c0d91fa2d02605cbed0ec530265988b40948f291c47f4c07807a128a602c3090e71300e33185e4980300f42524b11962217925ffc8fd0fba22442524bfd871e10425fdc6630ebd2fe624f88910fba23f439a4bf7920a2c542514bf5877e104a5f9c37f0ec52fc601e82a697df19743af8bed92261f7e3ef8893093d1ace00f86b3100622cc46d4beb872e1e025f4c457083d0b4e0af82d305692f9e249851697cb1f045f1c7710ede15845b04be186360b825efcbdf0ab61a643b64bdf966e1dba5eec467003615743524bdb88c6107a5ecc76f0d362f4a5ebc76f17ab1a5c5e9ca7b0ee12f4608c8125082129ee2a98a7a919f1f9c467862e979f1af4242870e979b0efc3cf4bcb89da17525e4c71909752e6602a8559097d216e42d8b990e6d2f1e141840c978b0c0c5a04bc3955e1cd25e0c71104921c1a5dfc92116aa1cd25dec5710b5d2eee20d84be97730e9c5b94bb7961223f25dac39d0ef92ece198875497631d7c5d7cb0112192eb635b8acc9757196436d4ba98fce246c5b94ba78aee2e96393839d0efd2e8e480889e9743247444d4879803e0ec440088d910f12e7e0c486190c0121c64858870973b176438d4b9b89660ada58fc327163d2e663f28906972f09dc2054805864e0a0c20547db803e1f6c4024b958daa16c25c9c37506ad2e465c0877a971f15c427d4b8d81aa14725c5c38f16752e264488911116d2e1e18c8756970b03541b44b838d22006a41fc7e5107d20ee480883a97032c044604b7f883617fa5b0c69516c12df639783bf16412dee522885496f329144494b7787660b8a5bac3c906c52dce2bb87250efd2dc658088b496df09440134b6d8fbe22e23f1c8970ec61f8c48b4a819502246a5b5c3190ea92da65b2887e96cf0cac3aa4b659222214a5b1c91111852d8634b801a96bf298c41b4819917a20625aec6210ea12d6e2aa8b59882e12d25abc85d123a21f25aac7df11fd2d4e424881d921220725a8c8ff120222025a7c627160d2d363918738969704a41ed4b49803e03043fe881f9216207a5a3c4e50ead2d16581877e96871f9c48d877e96831c8439c4b3f890e1c3259ec41d00352cee396831905c520f61b787628fc31f8441e4b398e26214448e88ec966f1a6c00d4b35866a1d4a599c763166323f4597c911121d2cb63e4875096572c044284b2986561d4a593ca6310a12c961dc8362964715cc3bf4b2186260b8a58fc28308292c7624985430a2d2c6e3f2885a963323f4488885305512c5e18a82e4962b1f8c44b4b138f7a1d52588c4a5118f231c4738894961f0aa4586c897161722f442c4b0992222242583c32f0ead215e54a8856960b0c9c0c481e0960723ec580c91d12352bfe47f890111c52bf6292876295f723e44194af98f7a2bde18f875295eb0d54433c7e710cd2bce30b841b08792bc6481873a95df1a143b74aed89ca1d42575c89f12022482574c32b0f8e1d4a556caad10a52b9e396831905c92b963e2875095c71eac3b74845904623644224ae185220dd41524adf8e561ebc277875495bb12c415b4adb851e246c49087e70fbe214443e8861054e0fbc04182c695b3180c30084650d26006a56bc2030cad2b5632d863095a71c7c3be4ad18cc618ba567c91d119d2b3639587ad0f352b2e10180029593116c112801a958f2ae43d14ac594fa2b0e0fe83689583116c28d4abf8bb6000a55ec0d3004d2aee0f9836495730f341e58026956f0d841b181f7156b03540014ab38bb61c6a558c6bd0f4e1e6a557c8c3155b244447e4aab926e00f44b64aa994fa1472553c03709452a960b686049547147c24f4aa182ba04aa54fca19093d2a761b181290a2d2a6e06a851695330edc1b14a9788e2009a54ac7e1118d2a4e03582c695232a0444d4a8f88ce193a546c76f0f0e1c6a545ca3b151323f4543c7dd1122127a542c5911507163c0134a818fce223a53fc51b14fb125c0014a7b8aa2006a53cc45b003529de128816a94eb110c00d4a738d8629c6360802694df1ff4536c0130fb31f643f84a6b88e629a6129802694cf17740014a6591f6298e48e885c94c3182c2f34a5f8e561e943cd4a5d91fa296e3ee88c30bc9295e52b87fa94b307f40014a579212222252ac68d0d16006a529c4450b1e1452528c727074e1df2527c66d149b0dfc3b04a4b8ffa007a524c0370069291e3af8a458fbe244a521c321016d29063058736947f106c3014a3d800605ec15a4a3b8e421cda51cc057097528de50c8738946b26cc39c8a3385ee2622518c1890c0528a65148a20945f0c0c4bf4a29944628a40c48a2d92fe28ae18689489453288c17d82f703122532513c4c71432289620d84b494470ba41588a21943e25fc1818962943f0bc417b8966943b27fc4f7860b13f9286e26789e09433286426584cf138128664e584c913d1) (ReplayFast.packedGroup 6 0x321e1848c869997125c6654e0b8f822f5a513c733144d36ae3938daa9a871c9c6a14dc38bb2370a704c71f0e6d364e19c8d92966b187459a4d7b867235ea703c31d1a612f162678bc4969b0bdc5a64d8984463622702c7bd0edd380e19582b09c030c9c6b34cd18e5e33426ffc457089137f630e87569bf705ec0c282069bf3134c44d4df782ea179a6fac221051137ce2638571113613c44994df182760c041f74def801602da6f6c4450a2937ae22286549bd315f43bf4de792361df26f2c67f0edd378e222864e9bc3053420a4ddf88ea11b43874ddd8e1211bc3884ddb96062d026ecca190e69375e005843a91cf111423b48d591ce23526eac90f0e71374e00580b89ba323ec5808c609b9f191428d4dcd854a215648088549b9715f44df4dc9883210ca6e3c1870c01371647e88d1922223426d7c0f3081d23fe395879c8ffb244c48088ff146d1fc66d9801f0ffa242c3f88daf0cd619a40094dc38d0e193c22b85fe921f243c47e4dc181ee0d8a6dfc12306c536f63408683003536ee0fd83609b7308941034db788f216c26dac12d0b6536ce29d8db1870e1d8a6d7c7610ebe0e1c1c28539002536b6120823f058936ae1d78da98af61dfa01cc039070e0a9a459c0ef054d1fde00988b30fed369e32e87609b4b14944df4da38e1211843874da1823a104a6abcd570dad367e6308d9d975e333a6cdc51f0a291f6613480130fb2212a6ccc23504660b126cbc20106c120ce47c88330335365652e87349b27189c6c8c4f10eb1227e480889f0989363e31387529b1b00ac07a80609b1720943fdc9090ff6007a6c4c1610325361e00580ae900722cc401801e9b0b11e421d4d8382ca0d826c0c5d90bb635fe10383609afb246c36c4d7b801613c405b4d798a4a1d7a6bbc06b126535d639a88fd1187244446185ea9ae72bac44d490f9222243c3b04d71823201fa6b7c4f10ead35b611183609ad731d439a4a5794ae007a67cc57319f135a610183609acf06241584d65822e03cc0ab4d638296034c0954d618a3e333a6afc479086935763e5848f0e1d356e2bb84c49ab31b646abc761165e23826aac4190bfd2e0e03282de8d3f1a4c5c1469d8d3a006434f4d53806632726a8c60d18d5353e528877d1a9b0e5c4bf4d4b8e521c944c94d498e4a280a6a3c017002a1a821ebc54d0ee10f561eb802107a9351648988b90a761d8c07485ae9a870ebc6a0c5830efd31c638d836106ce0f1c6384d3f849e081a69ecaad054934ee2b0855f003534e62ad855d003534de09483d89a6b1cac3d687509a67132424f4d31877a01d41714d2f93420dbc4da4d2d85260e441624d2b8c46315a477c8ef0e2534a60be86009a4f1afc1e5879c9a4b09e435f870e9a470f443cf4d2185220a3c4be4c7f88921462618c729186231fc44d4d1f89ca276a68ec4cb17f1346e3d1879b07721f5a408c01f00de200446c88109a330a441524d17893e231c2f54d15816e02e4014807e9a270a3c5494d1184ce1b7a687c2af0c053436275843a912724044494d0b948a179a462c9011189205e48088169a131ec43aa4d078c9a1472682c28f17e60bac6804d0382c6177a680c91310c20b1a432c88710c933fe0178c4899fb19341b446d58daa0fca67dc6a90ca133e639a8cf796061dea673cce70efd220e472888299eb32dc3af4cf396aa1cf2678cb310e6d33be354877c99db0e3c1704ceb99aa247a674c5f30e35339e581873691cb239c4724b0b8f52175244bc89716160a9a672c3970ef9338e03582f511360e7443182c699c3000424c4cdf8c2e1c423ffc7ff003d3376523873499b71d3c2094cd98d1e311a66bc8fd19ab244445484f899a71aa43864b7196e216ba5b6c13b0b5e2db439e4cd18f562f3245dc8bd1175333e32e875e999b133c39c4ccb81aa3122664c65b0bcd331e33685e4998b01ac0454cc382da179a3f3c13b0fce226a660c6590c0132fe1ba8762997b1e4c3274cbb80ca131265cc3c90f3932de626890c996b29043368a4699671d8c0b8891916360a9248dc91b123a237a658c6cb0c9d32be5d78762995b2ebc3bd4cab8b5e1d8c654cb2f116d329e14782a4994b0e3c36c86a90f39328e02882b699430f942d74c6f89b631ba64fc33d00ae0d0a64ecc810e35326e0b885ea9933135439a4c978cb2179263cc4d718f1325601e82a899270e745d28c91858a323e490886192022182646c92519172c5424f4c89863a02da643c4d9007a32165fb873a99071364187873890c7228445e8862990300042ef4c7f913a24444774c7d89922a2263dca89168131be187813b0e7216bc5b6cb6d11fd226e3948c6e8fcf226c3f388b50b5d31e609d85ae96d71cb45b54c779522131263ac4c511232e8447d47dd894622443ee88fd0e7131ce44d87e7111e127a638c03301b131be03584c498db223c394806b0fce226c2624c6398c60a9a635c2670db131a6354870a98cf147c2e94c6582c61c6a631cba110a13186355877a98bf125c06b4c5d92361f9c44784a49723196c3558b910bcd316e19182e498b31c845ffcbff0e69315e197875297872f0c2f34c55955e179a629c5470ee131462be84f8989f223c626c7e7114e13e2625c6a10ee93126224851c988f1e9c3b74c458f4e1db2429c8530fba3032442c5df0e351f963f2888498871aac620c7251841)) (q (ReplayFast.packedGroup 6 0x37cc4fa89551d7625ba6f9ca191be6253c4b48ebb13953a961838eb89be737cc766894712ee3a944b54ee99dd223f2766cecd12a23aec4ed4df392a627a475d896c989f313c6f989c3099227826f9c4c70e563b644a789c112d2134414889330eaa0cdc47689ab10a22442627cc4f138627844b78eed13a5313e3958c4f129e27044df8969052223b44278851114224444d583bf1302226c49983371be61d52627cc4f12a225ac4ee817105223b8647688c1111e3b8424f4c4f989e3baa776c52119170a44645884e9dd727ac4a9896d02e20a4442787f9115a2a5427c8ee18a3e1db432c85ec9dab3b8476a4ee9914e3a7a76ace8f1da93b867478ee1139e3b944b44ee19d1e3b82773c3370ea93b8677089df12d63b961488ee39d421dfa770ced91dc225ec4b6877f0a423232770ceb70efe3b344f64eb785223a82043ceb7010e3b7e395879e810f3a3c0438ed59336265c4d489990a4213245438ed49dbb3a8c05f4ed5932e266c26487251332148444e88b7123e13142d7877f0ef60414120801f10463b4c27d87df8fbe22aa769c10501be02fa043ce8f010e3b547698edb8e4a273a769ced30e4a13244f64ed58e4a277a769c72513da313e2908c4f093d3afe1928752810f3a3c043897b12d225b44b5852109922a1c4b4896d0992227448f84c50efe3914032839712c63b4c4b34087938a0a447478ebf12aa27844fc89d31152021a41cc3a91021021e26485211072227445b891f098a16bc3bf8e4500ca04b408283a9072e261c4d88ea70e5a0c7c2098305010e1d4c16f82590c12065c0e14ebf85223a3c75f8ed512c222a44a984c9113a247c262877f1c8a01941cb89491da6253276aced51db313244f14ed79d42391276ace8f1d9a27b459589af1d32227448f84c51c8a01944c28ed38e5a3b4618f82e29d9f19643b64ecd8a423b2e1488ec990023b1e45584f89d8b04f4761c7f510513afe74789df13a2254475f82e905da0c144c189350e5a3b0627887549d7f2cac4d6817109923a6441c889d123e1314722806513061cb418f875305be18240cb81c104b2103275ec533093d3ade4ff8a19133e1c8475b894f12d23aee1838e9c9d73305c39c4eb792e20a4475b89e30a4227bc39089570c1e2fe275bc72113a2274c4a888a90c1e23f464c4eb592da3ace2b8896a9d632704757c571137d3ab629084a29d571c842908bf89d53209409e4ea78a4216bc00f8829027a037c07384fb0946224c4554b2b872e2444595877e9d4b183c2908cd719313a8e40f8a4a9d4320044904e9f8a4213e274ec7391d3723f474cc29111513a5e2d7853314dd3a5674a830d0606251a74ac94d060e259a749ce9305f60c1c4b14e93928e0bc44a4491186d62442747ce8f1d2315dc2be89d09d1f27b42b889de9d1b0a4c1624e479a9a391a745c1f50ca53a264f4852513b53a1e236843a9d0b0e44741c36f07d93a0639c87371436183c73fc4cf12a539f64f48a0d128239ee2d785ad026e04c60988e7988f629ba73bc421084e1c2a73ac059056539ce7398949062224b2739c2fd05f624a2738c98b0cc6261a737c7350e3e1c8c4c94e6d93da14944ef4e6b823a055a734c69f003610743024e67849e094c0b54e65840636f43284e639b7a193a730c02508e2195c47c82049cbf183c5b64e5d8e421cd272dc12700f939664978e451259395e4f2852513ad39567238e539c8a2622728c397074e25fa6a6c77f1c8a3532724ce491c9f282c33189f89c9b39144c68c611315392e09180d69c9317944fc4e47932a2e944be4e319c62281433189f29c8b1c9c1d3877e9c8711d436580210b31165e2ee871a8b27165c01185929c831ba4379864e9c7f049c03c4e3d882e10d270ace1f1c2938ee093807e9c73183430889f49c6f1c6c0b182b0968f18245a34e35885602e2719ce3312920bd44944e3386160bcc4964e318cba19b44f84e2f92ba26944bb8e1113e938b64f084db1271388670b8e210cda278429289d29c57261c61f89629c5324d403589829c3f133c269893691e723cc70f875e9c4f38942b484b49c4b12ec07e84b49c47125438d4bdf8a962f7a710ce171c3f1d841ba896d0a4a25aa70ec2870452386e11086509c33015c0594e17997e1d7c336896e9c2b27a426889409c2725b426789769c230dd43368c3f16f61d826fbc64f11f21a9a47ac16111e937d63088a3a987f05c45704bdf8a06153c47c801a923b014415948f391e61d7a488c29105fe05c4152490b87220bcc1f6490989ca240630d875691f3193c112865691ef04ec18583f491eb088c0c648f3933614944cc48f1851e37da477c4c9187d23663e18bde917b0ecc1b1487b848637d2009c87b0025007e46c801e8feb23643fa429591f20a52452c8f9114920be47c882e901f23e4407480b91f2202a3f6c8f90fd9210e4858842905b242c41648099216202243bc90910ed2106484884090632424418480192022002454c91111dd229e48888a890d324444344887923a229a437c88710dd206e443881a915b22f445648a1917a2282389c8f70e25213e47a8712900323c438947f991e61c4a14ac84f0529007e400801e80271fe400947f38fe6004a3fac7f50025383e233801a95af177456b4adb85de2b6a671c72919c5324e3938c929c1b28dc4f44cf98e3e33e267fc49719fd) (q (ReplayFast.packedGroup 6 0x283452a86ab140d3db624d8a189ddb0a8c7b68e9d1dd93a5e26a8d8b027a3a5a776c49b1dda0eac1d383a914323de475b85770ef60a443ff880f16720a441548f85007a01bc63b8d329f1702ec28b4f87846e08fc0e04f858a3e3c7c7988a4b0ee61ac43578a070cfe28327bcc1711d3a3de27c1c4d50e7223f45848f129ef32f644fa4f6d92ba3a7626a8e9c9ed302ec1ab4f5b94963cc42504f1394963cc424f4f0996aa21aa151cf091eb60bb417f83051ed20a447848f1305461dbc7bc8f6d1e2b23b446042a382e20a8c7bc876d0992147c78a4f138aee3c4a7b6c6591ed93da67c2897e9eb73c247ad8f831ed215dc3b78f790ee23c243b78f870efe0e3c72282910a3e13245878f73081e04b42d78e99116d3e1e32c8921118a3db27b4cf5b0aee3c247c1876f1ed224843bf83971ede3e1a7c4c29111d93e1e5b08a551ee93da646288551a320dac7b487709f0b24c42788ed49f0705c47c08f790edd3e0675b85771efd2116060884503dd3dfe3bf8f7d872e26ca7bdc2a710b22c547964f799ede2f647058a551eef27cc35589f09eeb26d435589b69eb715dc7ad4f73866e0c7c4964f718c361d427b7c5530ee13db62f38f6b8c1a382c4fe4f698cb2154c53d8b610d3626dc4d88f6782e218342f34f098aee3c227b2c03d1be22da41534f5d8bba07e43284f0985223d6c7ae8f0912993d76705895b0d563d727b1c84103dd3d8603682c69ebf0dac09983ee9ebb3cf44ac4f5b9d6e1dea7acc29106e63d5e01f82a69eab0a444004f53823a10427a8c66f0bd13d3e15380e106ad3d3640f884303de3d2e060835a9e930d6c0f78f479086292a7a2c5d90d1218127a1c41b09793d064108b729e7f19bc23d86d69deb1ac477a485b82e2183c42d8d18972305c42f44b2b810e2cac5004821924e1f9448f886912422154148839706d62082595cb2b07ae273a595c3d7129e15dc5954b4984762d22595cb2b17b2270a595c171165626ac70589c90c1a2e444e38f3d8ee23cee2a98c4e9e7311c46ff4f339e660d5a79bc4930a9a3cd627284b89e6721bc4934f318a6e14cc5364f2f860e3c7e1488f1e961f0c1401e8b0f1e593c163aa8f0513653cb626b8c0699cf0e5c1868ce69e5733dc39b4f29825a1042793cc2303720fb2792c3070e713c8e30185ff04560632790c26707d93c7e1b88f1782de0a92770c19d03853aee13388f69d4f1a6c3b740879d1e021c7708ebb139a27744f5897912be285c29084c905223a843bf8e4507560ea41cb899113763c4450983070e7223f44828b091176128c01e8ea69e23186c57b4ebb9e22286478b8a1512c23aec4bd4f1792e23a3c7888a191e2e2bbc4ea89e305223a843bd86a913f631844ff89c512ae27f418385210d1e1c1c39c8479120a3c7645d85ac9e2f25c430482911e3a3c5c78d89e89e3b18244ed8f1b982e1cd278bc2911d4218243bf83ab07520e5c78b4f19938e31844e44f1793fe271439a8521120a321c45d8ea69e233c445014f15894623b44474f119d1e186c788896912da25ac2648521191a1dfc722839712c62bdc4b34f119d1e3c42789cea10ef53c461488ea10efe39141cb898915ee26ca787caeb0ef53b867708a009e1b2dcc6f88f0b8fca249a770ca0312e23b844f14f09872e3b8a783c26705fe0fb2782c33712753c0e19b87589dc33a3c7704af78e5a2bda410c2a706ae37c41f780df02060304021880b10413c061d382c69dfb247c3bd4ee185223bf41cb8ee09dff226c4c64efd852222a448f8efd1d6a27ea77ecc6113fa2f944d94efb8c221aac67c4ef9899e3ae277bc4e708653bbe3308a6c9d03133c4f14087810e27ba456c72d0ea90d2e12e86dc810f164c1a3808709363a3c4568eef13ba27ac4bc8a1312be285c2678e8102e22cac1a54ef58bce292c3328a6c9ddf3a3c777897b128e25dc4b58e130c1e1cd447e88fb114e22a4580877f06a213fa777ce8f1ddd3bce1d583a914dd3bbe14888ed11f63bbc50a8e8112c13bbe4ab82911152247c3bf839711da23ec74089b91dde31845f28a0c9d030c1c740434b91fa23ec4828b65114e2e8458088bb098a0d2c3bf4eef9d6a281a456ce8f13aa22b477789709d9f1cb47674ef185263a82777c4c70522278c2688eef12c222a448f877f1ca60e5c76a4eef94060a445958ed51d42394a76ac72d0eaa0c7c1928930915b22b476a4eed85223b82775c51f09f13b9e39684e91d9f0c943aa48ad915a25c2765c06505c522b614888ad12c2257c454891f0efe0e5c4a68eb512b22f94630895a915b22b47678eca9dc33a845b94ecf8522126c476884f1152230442888a1123e1dfc7674ed989d23b9a456c1710522126c476884f118222d442888a1115a2444262834b09f23b3e50b8911137a05c4148851f0a4e148c767899305da226c68c82a900860dc440587f29d9f1cb418f87530c123b3c2f3434b82220ea400f87fb101a20a476c84fb0b5e02f41a54ed98522149c29187ef06e20aac68c830500850d2e1a5813d060a346276ac9ed12a625b45958291135e22a448f8ed51c8a261276ac72d063e3b3627287549d6b1dc42b08c4f94aa1dba043c087071e3b54627899e9be70c947604c4f989e3ac46f989e10ae2274a6f9ceb51db20a44766857112a237cc4ee4ecd852227ac4a98df382e23b82627cc4f1432) (ReplayFast.packedGroup 6 0x2ea44ae8ed512520bbc4a4872d1d993b5624984e90eaa12e438a872d1fcd2ea61848ba91a33133c39a4ba98426010c15585e302ed084614883751e9e15dc3bf8921123e215459788691a3232fc1ab8355042214e43f987f70fea20bc423882302ee0304619801d803a07ba51bc29106ea28dc5d482e905da0c1c17f83050aee1dfc490891f10aa2e8c434835706aa2cbc0f580bb092613d41488375197e36cc3b0851f0a72084c7ec8fe50eaa3b5425c8715125a3f9e01b804b17ce146c155800308e205b42cc816b004206aa7f2c4c71f7f1fd44118fbe9fb3124c27a87f30fea202c4118fbf098e28944fa81711fb92ea651b849309ea2ea47a5cf4f05220dd465f87610a3e14e457a85770efe248448f892510aa21a445d82a706ae0d5401b84b9098e29b43fb8fc31116211c00e810303de19747a54f4f85220dd47a74fcd89b630127a5c47f0b6128de27a829106ea28dc7e682ed05fe0c144c089ab0aee2dcc490891f17462cbc4348cbf1b661d841ab85391fb21fbc40e8fbf098e3d2a7dfcfbf01813f3614883751f9a26047f28f4f9b66244c486885510ce3d3a7f2c4f505220dd42bb877f1242247c42a8861165e21a41638cbf06ae042c29c8fc29f9b1cb427a82911f9a3f847ef877f1242208442a89ab187e0c7c4e18fe38c361d4a7f0cdb316f600e27efc57b05220dd47ef890d10ce2c041ab835516921df27efc57b05220dd465f87610a722bd453687f71496235c7ef877d1242247c42a88691f860d5a7efc29106ea1ac411d86af06aa19ec4358855187d2bd61488af49f9b0a441ba8b731242247c42a8b2f1f9928de27a89cb060e28dc148837511fa23ec5978b6510d22c0465f8db306ae1dfc29c857b1f85233646689569fa7245c45d85ae843b0ea41d584cf06ea1ce447e8b2f16ca32fc6d987611a3214e410e8a6e919b3e7404388cd1fa627141d3830513120e5c2728ed49fbb010c1554fdb8ff6201a7ecc6790cea270c4e48fd78c2a2bda7e9c0871f3a233418389fe9f9317643024ee182de0aaa751c9cb092627d47e485d900aa012c25a8651000610740fc801a915b0c7c45648cd9dc2233475184d106ea0a4442a82a7006e131c1cb83a71e96124c25d8ed5083638aa7a5ced51301233627a8ea31e96184e1ba829110aa0a9c01c8c3f1e3e20ec39983a907563f4c48a890d122e235443388bb1fae29bc1cb83a9074e0eac29c85af0b5a200c0448e79106a213446686129faf0ea41d5829106ea1de45258a6d1e9a19a43174fd38522215401c8f1f07520eac65f8fcf8a7229ba7a5c85506ea0a441538fd3122e22ec7a583a907560dd442a82911f9e0a9a7e9c37510aa0a447e6c2a71e3e32fc6d985390fea3f32751c9131d453f2e4898fc49dc30dd41488fcb122621541538037187e245c45d890d1602219c5aa883b1dc2133c7e94fd58836181a7e9c4c7139627d42498fd1883612ea7e7c01f1f9b20340214ee186ea0a441538ee11e9714ec07385770b5d3b8639c8375187e0a441538f1f09ea3b8429c8f4a9dc30e9c1cb83a907560a441ba801f1006292c4148835109a23347a685770b5e318409e80890c2709b43098ee09f9732fc6d985391d4621547a54fc99396124c25c4fc787520eac5254fc5997e14e46d98f4b87520eac7e24ea3997e14e41ba87611b6613d443583a907560a447518a4b14da084c7a54fc59e3e29ba0cec19d03813f0e78f87f5104603027e0cf2f1f532ab439c4f9d810e3e747d489ec9f3b021c7ce8fbb13c53efe08584c49f7b20743f74fb585220dd400f87fb10463ed465f87610a7a14fc3f78af59e3e084c57a88509f6b0a44489890d10aa219c7da83569f7714d465f8ba9975224327dacf5901813ece01f84a29f6314d45f68cbe9f3b021c1d583a707523e747d78953130a3ed41828937130a0a441ba8fb113c23eb429e853f1f6e3ecc3b04fb9997e3ede40089129f6b0a441ba8fb5126e00f459c82a69f6b254c1ba8fb113c230fc58d8919197e1d8429e853f1f6719e45374fb18e5a3dc27d7c5351f5b32fc7d5cf8912193ea629a8cbf1f4f244c7d2c8931a653e8676a892c9f3b0e5c1c78f9d12a625744a6853509aa32fc489891716aa22ec39c82e91f413e7624d8f9d13d20c1c74d8e0c9f4707bc1ad4fa18aee3e7e2d7812d081d3e7629a8cbf1226224c7b6849e9f37135439c4087810e25c27ccce790b593e5e4b986ab12e93dae28f87709e2713547894087810e278a75fc72d1d7d3bb64f386ab13c9021e0438a0096573cc479648398bb21802151c1650409037e1d58838810f2cac04382910546258406f82ff1ed626f274ec36b1ec9037e74e8961052213d47b589bd0992037c7ac8f1f1dd93dc62788f709ddb0dac148880111da21ac440888f06ae3d7c77640df89920dac148885110b22d944338b1510fe0d5c7af83ef07da037c1308eed9dda03027cac9bd0722264a74ec96105223a744a2803d17b227e47c9c17116720aa274ec9611d3a28541488f6b137a0e444c98df38e5a37ca7c8c89709453dae4b08bd90ede27e432c81711ed63e3e47688c10bcd3de606083569d3b0c1c74e4eed90463af43fa42a385463bb47bc895d1d2a2f644aa84d50522382c4ad8f8d8c163c6a7bcceed05460c1c17f89b9052215dc7508f790ef53e1626288a911393de67b78e0b0ede)))) (q (q (ReplayFast.packedGroup 6 0x3c4449a486d810e037c3e389fc8b4f1f1c14883050b4e38444368ea1060a391478e9022968f32fc65485ac947f149465f486d8f8e0dd414883470e9a1d2c18f886d1242247c42a8b2f054e2b8465f88f31c4200dc0b6851f0cb2347a436ce451c9a260c4c385d90a4a32fc489885515c205b451f45a7860a276478883a7131a1cb418f90228377037c04387c71f0213d4249886d1a16248448f892310aa2e8c597886911ca27f481283750ec219d432e8cbf0a72147c6d9849309ea0a445a38f4b06ae0d547f284b9006e0aac0dd81b709ea409c36e85a71f7d409e35781ef0fee211a5a3c3a7168d40961748f73074e3d2a78ec72d1311342e7228f730f8e27f43bf8b4787520eac27289890e5a1fec4808b4713de05c43368d0b1e39405e46285e69e3b0dd465f8db30ec214e433c87ee90db0a4475084f501be021c3e38f811c8a1dfc2688f1d131a3184436885520493c76396831f060a408a436c3051e3e0dd414883a907563f847e38e79202e3d3429c8f1d10d940961d483ab05220c147f08375122632fc3b087fb0a7219d43f7502389ca24044fe90219c2227ba74ec3011d393e0606f80871f02280280fc3971dc93e063de8f80a03b0bb4163501b8c9e40663b58514a02f0c146128f1f14d940561cb8f0786d63c1a809c3970efd404620d8438a01f30d436c500d9c96146a770c29106e23b82805c7bd1365402601b8f34a00f13945124ff39fe61452802c41b0c2e400e33e85fe81bf037c4ff4ccd8cf23bca06fc9e301be08761838956827b16b42d787fb104a222409e800f08fd037e06f8ccd1241037e06f821d16e5400629a8f9b1fff2cc465f4fb38a6e3eca7fec4970e35037e75b80de9feb149c7fa4ffb8b5e16b4082813d08f63b0a793c3971e330dac6f84ef986d63c9a410c2ff1041037e06f8ef913d627a47fd89eb12a60a4475284c71e313fee4f48953060e0a44043877f072e26bc3e089e71ff318447fbcc170e6d3fd605e84fa9df327fc77c89569fe7048c28d4ff18b5e362e6c5813c9fdf16c422785ae9df30c1c1488ef89f3306941704f8581ea00ac02d4f6d90d221fa78cc56f068e3a3c249854d096a12e45f3851501ea00ac06b8457004611245a4ca550ee922ce14888b281bf037c4f489531382216614884cb1d49184e148835706aa043c5a440df810e184c2bb89570efe0e5c1d483ab0a3e037c1828859139a272c4d584db180a3f043e088fd13923c645b18b650c2230945258a6d08a63cbc5c889c29e5f1a143ba4859860a1dfc1d483ab09ae00f45258f311e3e216474bcb150949037e3bf839707520eac14880df139a272c4d583070f8227243088e09003e23f4482882916ca22ec50c8f2f1d2e22ce1b988b29d2f04f473c85b081bf1dfc72282911eda037c7c24e7d88a629b2587c84303dd184e14880871d2e15dc3bf83ab07520e5c309895f12ba253c4a6830909aa301401e87c111fa24144ad8b6511763d6415385ad06e239e2309c77f072e0ea41d583050c2627344e589ab09b630147e087c111fa24144e48b65117630947cc46138efe0e5c1d483ab0522184c50989b90f823f1c73e816f161d39f626b80811cfa22e44498b2a9fdb1a143024c2585220dcc6124e9d85223a72309c4d7180a3f043094e9792ae15dc4e28f6d1d2e27fa7f5c35b1fd307ac3284e978efe0e5c1d483ab1f823fa4792890511763a5a7f4c3070e722ab47ac4fc1860e3f02109c3770ec2084c1aa434b8d5e0d2a780c2931e013f9e1cb8fa4810f021c4b84fd9809e03fa7e5c77f07520eac3b1875f0b5a0ddc2288a6e86b303041ac4fc589ce28927d2c36f02760fba7cec08309453c4e7d289209dab037c262461391fa2c2478942118a6a127a043c0870422184c7368cbf121a277c4438e8f09f1184e10880870c26254c76a89508ffb2ebc65f46138c260c1418382ed04220a440438f9d13a226144f489371dce1ff27cec613060a0bb41088291010e3f2c7e28f9d13063b9c49a4fc58c260c1c043821105223f127e5c2911f72369629a8da49f8b3a247dc461384220a44043861312a625447cec5251f713d3e2d780830989184e30989e29a3f12e438c86008ffb27042958fb88c27084404386131e223d3c1488fdf1dc5184e3fe83a7072e3e7439986131636246465f8525130626b4396831f1a3e1d52309c7fd1f3a3b543094ea98b5e1fec0738ea88c270e5c1d38983135a3f2c3968ee7063e24d43aa84c70c253e767ce8ed58a4a32fc76a890c9f6303ec05c4f9d93b63e744898ccd96aa33327cecfc51636241c66647fd85220dd43fe8f11137e14d465f890d10ce2c041aa877d0efe08ec2bd8fb49e2314942b98cbf1d9b2ebc3bf47fd874e0e5c3fe8ecd137e26044d58525197e244c42a8c3f1e22270a766c29106ea14d465f8913121a215444382a71d9a00f429a8cbf1226224c1cb83a71306127c39684c71e091ff67ce89bf139614943fe8cbe9f3b14d47d88cbf09aa24344ed8ed5910e3b362b984f88217042c06042118422280a5d4c115149528de0868fc2842308444f148cd85220dd465f876108a62bd445880e501de0d5c153885510d522c62a087f5116108467ce84f50522021c1ba88cd146e253c10882e90aee1dfc490891f10aa2d545978869197e36cc3b0835706aa147c29c80bb03d6084c3f9880b105e) (ReplayFast.packedGroup 6 0x2f442c89c8817b0c1c1488375054e00dc83e907680733fe41488fbb09ba00e42638ea31dc6127405e8ef9860a38be2768940817b02f426f8e2e893b0c1c81e80bd09393a8e1ba8a0d060e3c947e088fd11f62cbc5b28b01197e1d843bf88b31a3f114c77944dda092137482580bd137240f424ec8fb160212743bf44dd9df2283224ecf1f06ea40f447e8b2f197e1d8445986731de500e67dd8ff913fa0a4401c8307060a25040a98ee300720c1c182894106ea12744288b1b1a3e2c0448c877b18c232fc3b090310d52281c28f86590cda3efc75189da893b00e418384dd1dc2272a037c49d00dd3b861488fb71dab32fc81888a58a7e14f477944dd80720c1c182894105d20dd4148859d09363b544ed83a907561ffc4528ee1006e02cc03284dd098a22745978cbf20623efa770c2911dc23ee47dfc52f0a623bca76ac30720fa00dc1558171207e27d201cc375052202f41538f1f007238bc3bf8921123e2e8c5aa8b2f10d240f465f8357139614fc29e849d0a563efa717ce2f1d3640f44e5852b196e32fa717c3a91e3e0dd47178921123e2d545978869207a32fc3b089cb0a7e14f432e88209c5f31841d483ab1e3e0a441ba8fc71c5e227447e903d13963d6476a8f4d197e3fae43789189c5f0a441ba8b2f10d232fc4598f4c817b0dd4148834710a22c6c4338b011232241c3bf877b18c232fc3b09031207a1aa450386590ce638bc2ec8ef301ca3faa01cc37505220a9c01b907d1dc60a441ba82a7006e0d1c01c8921123e2d54597903d197e38bc28f8bba80730ea478f829106ea0a9c24d8c6100723ffc7e38809108607bc05e835b100221aa05ec0bd00853ffe78f829106ea276c822903d11663ffa01ccc611e3e0a441ba8039208a411c48688871de641c629784f8a08f0a4401c83a907563c7c65f852f14dd41161d483ab13b640f47e388fd10d23d327fccfbb1ff241144af90470f76314c2be8950a0a7054c2e84bf186022fc2823c95b0f760a448329052a08b3fe41488fbb20e241e48228a0f13760e5c1b582ff208d411683f87bb18a60a442c1857d135a0e5c1b582ff208a220443f887d10aa21a458082a71e3e0d5c82f877d01c2292c3558f4ca0ff1eec6299076a0f341e4500507d8926150c25c507993fa13ac3e488ad20f141ee3068cc8a0f30a442be90791d4215f452886ab20ca314c4eb507998a6260a83bc57d13b141c683889fd1366412e17f904aa0e33fe47dd89fd20e22802664c171199141d64c59073913624f2838c7c920d627bc0b8860d20ca41b449088c50bce41be32d89faa0db31844fd506b8f92236646c90698aba1dc2833c4e10ea93fe67fc8956a0cb1dc42ae8c4ea0c730b45c08c60a0c300dc2525053a0a62562823d0472089417e1d4905d8d5e1df259bc699166d416e499905982a60c742074ef9a09226dc1cb8ce70efe248449388551df1415e2ab87709ff327f47fc89fea0ab11f4009888ca0a722a448f8c609ff30a441838ff8a0a300f426684a4a09f132c4e4504d8a52127a825c397208a3c2c3bf5049860e0bfc4dc5047910221fc43e885510d206ee5808f1f06ae06ec1aa504586d63c82821cf250afa132c4ec903f13913be63f28ef8a083137c81fc5430926289277cca0d1df226da81ec6110e6d3d460b88f50a0770c2c7f350398a7640de1bc8762a06b19d4819c2630dbd40c61bb902f8cea1d827cecba311263e74262502d8a6a34ca815c921124a3d3e4498ba311763d3c2515029861604ec1f950258ffe203c037c06f09893eee7dd8970a04718343368761122640764628b909fcb3f4c65f4bc989ca186c20d8bc90c052ea65368ba89fc31fb43f94fdf8fca22fa7eec6170c013eee00e8a029f0311c42244f7d8926153425c4f4b892615345124f4190aa0a9a76ac29106ea342c1d3853d0a7e3bcc770849d1da93aa6278890090431fdc42383750522208268fc3751636246465f87610a7a14fc68f401d803a278a587c5d911e7124c38d41bb8efa043c11d8a4b0d562c3a06fcb2f10bd021e13486de803b255c7c080df010e06ec479801d0f8e3eec78889ab05fe3d0200ec01d0aee0dd4148877f1242247c42a8b2f10d232fc6d98761042614e429a86590fe62724405865d0cda271c4e185d91c4205b47ee4e218c36180200ecf11003a38843bf4b7b96f632fa710c30505223f847888fde803b0c141488fe106ea248448f8855165e21a46858f1f197e1d841ab8355139214e432e87f71f86211c00e48f386ea0a441d583a9072e23cc4d58535197e244c48b889310aa22ec68584c9094615dc7544d0b860a2fc2479c7c711e528de5bd82a691e73eac1ba8cbf1b661d8429c85351a3e2722410ca371f4506ee7c0875b01be021c0dd87d30aee2082436c4931d1d208624d8375052221b47be8f110efe248448f882110aa2cbc49889ad197e13a4249851f1e9612e417482ed006e25fc155872d02e21d5c30a89b090db126c1828f7d1e221dfc48f8821165e26b42498f4a837715dc0dd45a78c123c743ab41bb9f020dd406f8291010e0d1c0dd85a710da342c7f28921123e21845978869197e36cc4798e210a72149433a87ef103a40941ab810b204640744c150258a4a0e9c4c190238e5a24227f2c86d0efe3e040dd82911f6e0d1c65f8db311e614e468fc6751de5342e7b98337074e)) (q (ReplayFast.packedGroup 6 0x3fe607b83669faf08941b34fc78dae2bfc39b4fc3822e173a7e0c36306ce09346dc4fb9831218027dac2670c221b72680c39d051e34045264f938c1a19b4133891f12462cbc4728f930dbd3eb630686ab0bca3c566a88b6311c1332678a8cc89f470e0c09a83f49f430b1c46b839b0ff53e4e3368f798ec21d7c1c18381089e41525f5cbeb123635427b3c11d02a93d3618c872d15ce0b8401483c700f13cce1e483609e0b3c542f24ea587a201e2666c3850cf21d8259cc31905c12bd61ba852b1f212bce19482b091af0b1c11e82c891871f1c7eb48a5801610e242dc60f0e6d216646183750c5a0a447dd88a510b22ce41cb83a7071e3ccc46b4859914a230c1ba8397074e0e3c3168fbb10b22bcc57a885b11ad2bd64d887cb1e092bce1ba8291060a13dc68589f51636246465f87610a7a14fc6664859914a0e5c1d3838f0c5a3eec579885911af26e43e58f78914b3eec46b88a490b70c1c42d48d7898e0a4426f8ea5139522964618375072e0e3c3168fbb114a412472889b91356216c4d88af51262185c46b841b1e9a147c2ac8cbf0d3e244c303885502da2b827a6c41b144a12fc38b80a7012a0b8a57ac39706ea216c4d88af5135522963168fbb0f96230c1ba8397074e0e3c4528f4d1e0a3d9c42d8f789e9b3eec31688c31e9a3e4c28f8913197d3e4e182885516aa30fc4fa84d30e713d3624783050f960dd42e6856f1e9a214458d8b011232241c3bd87610d52196438386091c1227fa7a6c305187e27ba452c62d1f761f2c1d3838f15e622947a64f79931e41644a04f6785d20c1c207815312813d3682d8980914b185c24787cb11ae003445281530e22175c7a4c2811e4b15642aa801a95e73eec3168081001a2bca452c69f0ab22292579c48f0c2e10ea461c62d1f762bcc4614ee589c222b2579c4eb072e26cc3e283a7115a2622461c62d1f762bcc4614b399672342a579c4c7072e0e9c1c78ee514262bcc79288fd1612137c60089cc9dcb0e5c1d3838f05223ccc4dc84df1dca272a799c291098e3a92461c397074e0e3c31682911f76230c42c8a1313723b964c787bf20b2250401e83051dca3e4c4fa4f1f891e175a782c9b1130e416449c48a58f961a7c0a888a49df315f44e94ee58f7e3b8e347876e99830a0420848c3872e18b44618a1313962f944dc48c38c5a3eec4e28307072e0e9c1c788c319813b862be89dc998323344fb8af515e5230e0b8860f118623f439b4af58102003446b4af3932226ec4a187cb20b12ab6140870c91af123c57948cd8f7e415a452c4110dfa175a420c153081d19ee3df87708c5b00e44ab44f789b200f4602849d955a0a9a11dc4cb098906ee3058954836f132c39a410f82e6179a01ccff91f7600e427b810f036e13ac7d581bb05fe0bb4182823b052232fc818853d0a7e29b42c18a4b1d42417a11dc49d138a3c7426e89b283770dd414881bb047619ec428862c8cf732fc29588408c5b08ec65f853f0a7a14ac45242ab82da330211dc3750522167446681bb9226243442a8867037506de275810f1dc2043c27b862d06ea408c1cb83a7060a0ba43bc856f06ea0a4424e823b0b4e2bd4489891510aa23942be867b20fa150c01b82ab036e356436e865d08f2235c3e485cc95eb0e9c1cb823b0ade0dd465f87612062147c339865d1de614c433d88d70f92414a46bc397136239444da872d161d18b627b8397074e043c1ba8291047618b44898855054e00dc83e857d0cf726b405e898289bb1f2476c449d92621f247d0423b935602f44c0410f89ee127411d84ef09c224fc4e48305021d08ee2b78ee3021e0bfc18289b7127e1f240a985d10a3e3eb2087c2911f6e0dd41488cbf0ec214f429f8af50fee29b446b84dd0cf630fc428886716020d541ab877d021e08ec52544dd85222004435892109b93b8e4e48ee305fe0c1417689b7127e26343e48ee69dc70a442ce8fb7119b15f4466449d89d6127227bc4eb09ed210e40d88a289ef3b9442184f69dab19b4751c9131c5f23147b34843874e210c8258f1d060a3c143e489b290870ea41d58375052218b4489890d10aa219c4438b01054e3c7c6308a4b108607bc1ad80e114da41c47a6462d86ea1d8432e8673197e40c477983a907560a4445980e510a2219c7a444f79dca12761d38397131a26dc05ec7c9115900e67fc8fbb007202f424e84f70afa3be424e8e2f1d462434420862c9d4712747518e2f86ea0a4476a891310aa137c4e58d0b1c5d3b5676a862d89be272a27bc62d0afa02f424e85831f56276c1ba8291197e1d8481886730cda27d427b853f0fea29b44118a4b20be247c4348f789d470dd42ce8cbf0ec22334339853f10822144452c58306ea0a447da8fc31e66417a420c3750522219c580835720be043c7da462d817a12747d5862c904319b436b462d86ea32fc3b090310cda208431689f490433efc4ed462d914a13de81f89ca893b0dd41488307207a23f447d8b2f16ca21a45808cbf0ec240c482f88b30ce6197424e8355204e1df224ec8b305220dd43f78821108213dc7d140bd86ea0a44506830710b602f42638f251f8223f447d8b2f16ca21a45808cbf0ec222cc22987f711ae19ec24e84dd86aa18b43be449d91fa2cbc65f83750ec2114c5b2830711663bca05eca0d060e0dd442d89f3017a2c6c4839042817b) (q (ReplayFast.packedGroup 6 0x2f363978bcca45f019459d522d85ea00f41bf828f164e486a915c6af075a2b4a914c3810cea3752913c2170dbd4896034858309892a6e24b8a9aa447060c15b4cdd8cda182c66e52218a56127a90fc36f0ec1487602e82b6a4370e745495219872e2d12652cca507d9485e13383f4a42b05b46ba5213986a1792908c36103d618c2907cb030ef948363088c6aa417182c32d92098e422f0a903c7c10ee148163d48770a4070b9c0e982e2a40303541b351ff8cc6179a8fec375054d47ee38a831b05c5418e38f9062a3f30dfc15351f7911611fa8f6c66d23da17928fac13b16e147ce29a8ccea3e3035428d51ef835a078a8f6ca95122a1d7a8f5cea11bd147a61d686af0f05479e02b84b8a3cb0ecc8f180f506c5478e18982b2a3c30a0c38451df8e5a188c8eec3230ea5476e32d862ea3b30b9489482e292170e44149890b1eda0d528ebc2030ca923763ed88dca3ab182c73751d38bba08ac53bca7706c1474611a905ca39f1d7c3b1867306f21fba8e6c32f066200328e5c0cd01fd472600684369ee70cac7b98963180f133460351c784ce37d457f86d8a38b176c3024edd8ee215745b0876e821b13fc27c810d01ca3b728e1c4bd0bfa0ada8e0c8c50bd521de24784df0b990ec61ba8385076221dc3f751bf87861e7a2d2c5a50ec6168c2cf83ef16a21ce22d2c91312322d543f287390b4a0fba8dec77d226a08dc52551bb891e1f2c2eb51b9a2b629028dbc05100b20362838c49320e22f9a5c4c4c9007e46bc5c484a2a36b00c471f51b3851e0bac16251b188f614cc8b851af827214dc2d751ad8e2e0b84172812500f146ae016805ea3531ca4163806b1275469e1328a6e965700f409d915701222cac3f58008a34b1aa431751a3807a46862528b091819467e07b8364a33b15f43bd519b89ce016a8ccca5d1cb9465e3908f1aa32b139c058519388ae111a8c8c41d0979463e2ab8c36a31b088c102518b89aa128a8c4cc171481461e14988a8a30b03ec3b851838d2e1dba8c0c0f9082145fe07d8156a2fb03dc06c4d3d85e21c8c1478d3d0e6d45ee4909179918a17928bbc4d5093d45d615982b7065e063a671c5770992338a8b9c58307421e0a8b8c5770b5945be3d4876ca2db0dfc3b4410980d21314084808aa2d71f0c832516986360b7a8b3c62122cb13ac3a8516389d6438a8b0c6230eb13b963e48ee4996b1c8465a4b7b96f62b828afc7a70f39457608f8078a2b723f45b18c2ca2b315f463046e58dca174a8abc37b02e60ab28aac06505cd36d623c8db49b6f36dc21a457f80d215fc26251538e4244fa880d101034d45461228412a203094c880514f881e102c38087cca29b15f4262514b8276022a8a4c5351e59451e1bd825f1cf1451627087af0ea9450e1d08a6ea2831e9c3cf513f8ae213126adc7251ab544f63078e5ca277145489cc4750c9d44de360858f0f4544d608381090efd44ce3d186e90f3d44c6489912f96aa44b62658b40a2570c7403c512984a2069a893c253034d4496133837f1ab1448e1f6876122432cbc43f511d8f6a447288fc14b0b9d44761df879c846708f411983ec9fdb17647f6511b8082129288cc47f0b65445e266889aa22b14ac3b14c7d8a6a31f2889c52b09453c5e1bd8f16a2230f2c1b0510f86f60a9410ac21507d9443629a8cbea2171adc3eb51098a6a2fca883c20106d1441643f9103965e2fca880c24b0ca143fe12a83daa1fb08041e58368a1f70dfc1ce828f05d62484493885510c21f9415282c521f306c487b4ecd8a5615f47668bf2a1ef0dfc1f64f618e520a3c175839b1ec13d5e1be8f56a1eb2d045a883ee906720cc3ff50f38d561df2878ca5d168143be5988b4ca1db01ac6824f7b86fe00f429a8f7a912f00f42668897180d43ae3aa87510c3a0cea636c4cd180e15f463650e9913a2e8c873c8a71242434a872c08d10260b22871c7c70c421d62870ca370ec1437e86c88fca1bb1c9c1d782c702261dfa86dc6771721436614788a8a05f0e148174087889e021a033c727075e019c1634e979d2e213a86bc54d21ab124c25e50d38ae61dfc868c4fb071e02ec1b150cf807a136425250cd871621ce3fa8872978f1f045e350cb9152217c54950c98a7a1d7a863c153066602e2593cb27054d40061789000a18b2cc47cd50c38f621e72860c3f90ba142fe38b879aa17b01b426243898fea21cc1c450bb8b221452664c60d199142e601e8af4a16f09241434f5f872a3d7a85ac3ab1b5113de18484f6a167132c25150b18f521e6a857c44f093d42b685583ef01d6039c25150ab81e203b425150a98ae216b2853c15309da1742852c5870f3d428e3e18770a1430dd46ea509f83460eec16f509d875a36b4569509b8402194284cc39d05893e3e0b88f8e98ab183c0b88c550e6d425e2c58ab0a12b1f245b3509386721d52848c8430119423e096908d8ba61d242e7508b84ce242a631c4cd007a318c44d5089899a338a843c7291525421605c80b502320562841c4c90276301c840cb890b5d41fe1dc87b10f3d41e63138756a0ef132444d8a911e5941c6238851aa0b705740aa85b702361e7a829c11d02b1383e1158e0ea0970c445a050498d121a1c00d50478662411602b82b2a087005c00a86a4a07f188421e503d90ca1c4a813c4650035408e266803d112e12927ffc48f0875) (ReplayFast.packedGroup 6 0xba415a8e92a7631ae49d7c6bb004d4eb6025928ea75727bc3078956a75327dc307895ea74f27a429089daa74b087c1c4517d86ce0d84090917ca747305c89653a193ba37a450b539f8a9e152c00d4a3d892a28f29cec17b00054e6e18784d30e794e6618b9044a72f1dbc9cac22b056d4e4e2c88026a7231e7453482e6a71f34ec351538d8e32119423384bca71728441ce89b6a7131c5438b8e0e8e470bdc39180e50e6d4e1e6f484d31bb54e1611582b8a707448490f538180a60ca4159537f8a6a2fe29bec7211932241445d88fb160223f45978577099e14d46208db30b5e321c3bf91350482362a9bdc53517f54de63918b4d072203929bbca550ca11b9637186e4a6eb131c367873313662d0439082e9061a0c0c39a895712e2359c50e537383120ad29b8c0f725f136fe0948dbe8327000420f801903254dbe3908d74a6db2b9c18c802905654dae2a5851aa6d30e743c153678caa193c1278204a6cb33842cb535f8c9e4d7c32953638e2a1e5432753618d6e398c329879d26bf17749aec24d04094d6e3de8f3c9c1f106c51285ff0c06389470753598456006a684c72b1a11458619a87c722c14d5e221801b0a92031c28b52f9823e4be29aac16d04594d4e07c8154a6a319744b9534f8a561d7a9a6c0f30ba54d2e0668366a693134c495521b8c4a486a9a3c2fd12c54d16094931890632c046f4482b906220aa9a1c3d1079e009a9a0c38104ca0fb299fc9070fca23f4597838324861da27b1c1530ba9039648387e511f6298c47e8869165e0dbc149883d243e40c4746835706aa114c072865d0fde08cc7b1533d8d7a1e6a99dc6250e214ce60058434a66f07ac116533587864b52999c28108292ede1498c168e772edc39d5331824a00d2934c70f0e1211e432c92690b594cbe21d932d83b20032995c07100054ca63af872719594c9e3af8baf17494c961108284a64716ec0a88dbd0e194c860d18be0a63f33945d7921ea63b22a448f8784a58b14d49628bfaa3a7110c06680d50036474c001531b85263eda98cc585004d4c5e90f9315975e404a989c31f05c14c46310848f09d6438c19b8335261f003421d530d8c4213ac219530b85264c12984c9650526258a983c459089142a626490a898730bac61c53059f6e1d7a981c99d02e2252a715ce2b12914c0609283d2a5ff147428a80f701ad4bf600a856ca5f7268c336899ca5f300bc06b52f792ce258c495896525eb0bd41c88fa4a5e72714978c97113c6452449d4da59b4a270429589d0a5df07f41b052ed88d6115424852eb97d2147428a80f725d3118c2b652e783460b828a5c03d0602452a972c32306d205940d352e3824e29a2970c3cf25b94b7e360879aa5bb1b0c3ce52db84aa1b2296cc2eb09920a3c035803d0276421c409808a964f2c9c84352d7887210ec22e841ea5ab0f0401352d3801607a290dc00b03cd38be717895687630dfc1d84859852e216201cc1af00713eb632d8fac8c5b1ddc316401d852e007272fc30d1cbd43ee17a921a9a271c9c87d4d018e4e3402631c28f18c52db626d8b6c8d8f0bbc689410f8cce043a362c0f50035159e36280250d8d158e2b180170acd0ec61c383b080df00f40374859835e216201cc77700714b463948b4295eb0a4457a4f9d899a3e72316c2970c5900763bb801c9cbf136c72f521b8e4a486a85cc29121713b363928ecc9a030bac6804c55860e3152631c2ef18c52db61878b6ca59f1c7c3bd51e98e4e47a2912c7252449426639390989a271ca468950018e4640027bdc3011ef54b36266857e9e2f0bfc78b4f518c1a3d42965c4d32095398623a8e609bd31c946f4514d8e4a453211dc7210475475e2ee91d6a28b1cac8a2509f8636427a964c72b14050a8e12582a2a31b05848c652c7a05a278a962c91511aa2b428bcd17912254b0e17f8e10a2bb00bc8ae52c1809600d2545c4d50a6a2a2a95fc72f0e354af639692bb864a3aa295cc313077e0b8295bc03705654ad60c182b0994f0bac65352b38f7a1db2958c72f07920b82957c00100b5431629a875f0e3e4312956cc8d18813d3e4898f4f122d4aae0b68602a553338438d52a786ea4382952c36f21154a8e1ce8adb17494a8602b929f865a0ad294ec3750ec14a6e19382b0a5331f1c78152978e561ec476c529586de487c890908aa527133c89f529182c2063a439c87307194a3e27384b8a51b080c328528b80ae0ada944d01d12262932943c1a105c14a160178516987b0e4461e5283865a139c02b8dd2a5031adc3da927f87721e7293ec30f00761f7293dc7ab0ee149e62798434a4ef057c15848dd91ba1ad293ac3bf17c149ce3318a5aa4e31aa4620526f82da2f0a936ced916ce016a935c5350ebd49a6654875ea4cf086410f83f4a4cb114c22885b2a4c7063c1584d5b8992356a930c6630bce497e0b682b0a4bb14945fd525b82be063a92cc30d10b5495e33887ee913f227c49052558436179a6f3c6ab1bce3542929c90d16022e9a928c52517624932927c1e903ce057c0c9524d8ae62e92925c67f0ed9492644d9247974624845d35245835a077a921c0eb07dd49061bf923f851e0a9a91ec5310a5e29b291dc00101ad48e63bf923782221312368c71f111e2c244498b0111fa244c3bd87350da21d7a91ac383246714fc3b15231864a1d5a8d3c25f234d))))) (q (q (q (ReplayFast.packedGroup 6 0x240c72e89fea9530ecc14481df064252a44d889f513f20f844f054a98bca232458a92f0a94f0004a52c2b1056e0cb402e54a3941e285c5098a0920c627daa1fc9c3139e271c4e4906313952256447889516022a543bf8e48a58b2fe45f78a0690571dd4415861b0b1e1dd4415872b07720004962907109260d7c06685150e3610fc23981630f36189c9fd52c58b1e1dd4415872b07720f24012838f0c12107c5f4801908ba475c28a85192922109c313871906be1e3ca1f81ab02d606549fb92c51401524ea49893309a22702a49c4c9099a24da962ce310d5227f496289ab138624cc4e0894f0bca4f743f288caa58b278c4fd92c513dd4b2e29a8bee96a31ca44c4482b9056106c41585fb0bb6163c1e4802516a2187c0d5816b06be146428b8473217d2d462fd85db0b1e0ee41e48025071e18243eb84270846187c20c85cf035604b40b581f7003603e40a782b716a22804a4b89ff1d2a1cdc482890710321f94a2289ab126225fc26c803d19892d464b18967125625dc4ba894705f6099c1f98b51259520ae2c783b90792008c1c78609105618a42158423294a109c2e69493294552962c790710926105c1af80cd0a2a006c23981790f3608b438a81cf02d5528e000841f17d2005c8eb815900c201fc058949d94325234a4f949d2943523c509549d9c625272a4fc85f11fa39744c786c712815276597949b949a1d7c4d594998a6a26baa4bc7210e52263aa46d48d12ed52560bd949320e2105c1af80cd0562006c0ed822ca92705ec5f492eb0a321c641af82b103a605aa415c58f0c121e3c41594918a2a124c20f845d08ed20ae3c583b90fae163c1e48023071e10fc222846b17d241c424984df20fa0d7c38d85cf26a61b1402b8163025a08b412c89ff291a20aca47c721141e26ec50489f7060646e2415ce31291e2a542f289b1130e20ac18183f2a91f1c8448189150e6e2934178897ea91b1c844b1897512e625bc50f91b8a91710fc00094890a2e0d7c06687750f9e1cfc30d86270e36058c9fd54898926107c30d87750f9d521e2c4811b0b9d50fe12a943f0b9e173408d878f004e159c22291d6a90b1d7c36b844f1161114622893a4a907006c2218e62a90319449a58dbca8ff09441ed547d823e00bc03f547b940214ac4ea54798f963d8a7cdc61716fd0e963908f9a87470e8c1d28a4aa8ef0624a3ac327057151ce26c849ea8e3117423185d6a8df09dca36c3bb082551ae2a98547117a0ecc069840d08220c740ab5469892641c46ff851a9f531c8425e84b5006e131c7d482a6a8cf1c343838243044218641425465a7fa006a678c30319e2293aa31c02100461b225e5c48f179551860c282b89e430c34790545f8f4e2f8aa2ec0730689516e1e8858d0f453c5683d865b1e2951664a9861113cd515e1ba929d1fd73fac1ab5455903a02faa29c5211e59457e35f915ea8a30dd46d3544f83460b9aa26c4bb1c4a016aa25c58b21615126598921ea88f0f4403b82e695eb00f44ca8af5137551161bf83eea88739ac2085441848e1c32a1fc4750252098612a8026842b085413081c4a87b0ef4a1dc3bb004d50e6387870704520a12a1bc4790e1d50d641787f2a8672cc488a54318d3e1c2a6acc2671ab12db62928b6ca85f18444ab541389b61844a0993dc9f17147c7c54fa586de3e9443f8b2f15f950b60f381e5044e0a22a15c6c10f4550a618a92e6a84f006c20e84b4a84b0ac402e8015031d508e5978d78a843206c48c541f844e0a1aa0ec4e31e4a12e2a0dc18305695066598883ca82f1f5c3cd541583160ac2a09cb510e79172605a80af01e605642e4879aa8230f243d153578b124d5aa07c2790e15502e23387bd2816104407d801b281b08941b0540b88ce08a46e0801aa8130cd4206840f04fa03ec00d54078ca6193c0b48204a80b1ac43fd5403863a2ddaa00c3c30f394ffe693879d0d7a009a9fec05305653286159805316c10f8626785770a6a4ff43b183e1225a23ec4828b01117632845b943e18aee0f841f48b7116e54ff629a85771226243448b8b55160222ec8968b7307ce16ba38fc71f036d301626c8c04a7f70094011801b01b2111487b828b0d3a08b287bc7010de608b253aca750a2d39f62498be714eb14540668a7490570a3c3f287290e2506c61bf823307da0a9488781b1033620ac0bb421986fe2204489892121ee0fbc5268bf3043246f40758e7ca7f30c3c09d90f4a7ef13c45d953f587da2da415253f3864a0c8c00653f18aae48129f7c62709ca0c8c3ab53ed862a0ac29f5d3eb12620bdc49653eb861e0bf44bf4f678bae3d9c2e653e9a35a068400153e789ca188469a53e586d62dd44cf53e3a0f6215c61f53e182fa180a9efc7bd1d694f761339028a7b705ec158523d830618127dfc71f11fa23ec5978b0120be48f41d590311f7e1fec8e7523d91f62c0482f88fd165e40c43bf85810ff6292c91e91cea7b3003421a472387221c8a9ebc1ff004d4f560bf82b6a7a70adc9e484a927a32cdc3ba53cf8dfe17429e6c367024203629e5c52521a54f2602c82b6a78f20a409f53c58f4e1dc29e1c3c925621e8c17383211c7d4f061588c9f056d3b763df8edca77f0ecc17053bd92e227144ab92831275085610d8214a777036400d8121277307dc1b053b78f3a1e7c1278475004d4ed61af935ca767) (ReplayFast.packedGroup 6 0x2c24a8192c51389540e4e48975180224faa0bc72f077e505aa5ec2dd0bf6176c71094bca9c312944e254bd80b60b74a7085db071e1824a8195050b0a11d432794bcaa0f0c4c15855058bf6008c00086090a32035c07a80f3056e109c21185cf0eea28646a49490aa07185c16e54e185ba17ec2ed805b004a008c000838f0c12163c63280d7002a03d407987751c420adc213842b0846187c30b85cf08ee1b04104816b03560b6416683bf016e53845098a0f13d6257c4dd89431d2a504aa70ca192596533ca5fc8fd16124bca44ac72113fd0b7602d8025004600041c78609083e2fa400b8019084e035c63283dd07b20b7431085190ade161423a8d4926be22b43de94c91c622252a56d4ad13850b7602d802317d2000420f801701ae319400c838f0c120b7428c858508ea4d7ca5e4c658b1e146216ecbe9004a008c1c7860929c20f6428c856f0b0a352450c8e0b26fe52a44ff405b804a016c16e907109260d7c63285db0bf61864a5f4c6580b618846325501aa0224843bf5501918a534e4f793fb8bd6300c4b9817112b1319602d862505ba41c49fd847100b6534c2c2846d08ea03341af8c64a9ff3a4c39b54fd940e27d46018a1298cb475c2498609084e105c63254fb87f60fdc38654f9865241129fdc05b05ba41c43ba94d3019a0d7c24980010c12145421f844508e611ac00d84270c4a31942e687cb27f605b40bf8d4929d353e44ff8e9529d23822a7cca1512c2282c50b89f912f653d63318c5498cb006c3ba838f097253d41d982810e62319411654f58fa21c3411394ed1a9227fca7a8e9529ee384c50d873711fa2d545b185eb02e2253410c895ea9ef27fc74a94cf11fa2d545b18a0113de300c4da821912e553d602b82b11c2a0ba439e94f391f653c658094efa9ae1dfaa76ca15142e52c4390873529d72abc72454e991fa2d8c2f589eea9cf27bc6ba89fea9a741c406684930046163ca70843f08d6109c215862529a653963d985cca9a70f2400d83b902b212e464f8d151f0a05fc15842dd80b6188402d861705b9533e74a873ca9234df49bfca15142e273c9bf89ec85bb016c304841f17d2005c00c845d23ae1894a6994e12922161428782dd02c20d9a16ec4750ade0094000838f0eea0b74a6283b3299d538e39a89fea923016c5f494e10c12107c00b845d0c4a475c213838f0eea524435486e90b9a2864a71816d29be35243be8921118a2d542f5873513e9537e50a872129bd538e00082dd1c9e4df69be8a009c9f393c50b54e18b1e1af4a4854d3a3ae14542b785850b1e11d4a6954df942a35d44fc54dd8e4205c46ba54d3804a00041c78775298a0ecca67873118ca0b72a67cd4b14322804727877f124223145aa8e5d140e300c4fa54c5850a1f4438642db8e3605ac16d8730a6fb278c4ff89c512e20f849be4e4f942a25844fc8e4f12f620ae3908c5485bb009401182b1056e0174579831707b5016e01282dd298a41c4249835f00b6176c2fd861d299e1c6a02dc2dd298a124c8388775019a0d7c41580010c12016c2b7847123ae109c2158627082e12e400d94d302da058c38d871d29ba2802a6cc32f27b5429e19782b080b70b74a62849320e21dd4066835f1056009401180010c12145421f84450036109c21586270972534c0b6816302fe1c6c02d871d0e5a1cfc1ed8a01214e5364a6ec9fd1c62280c8368921123e231446885e913e21aac31754db942e15dc4f554d99406535e2bb89e2a9ab28442bb89e6a9a70094011822d05160fdc1fe83b31c06345402d54c585ba186ca6254d1940626cc4f1895713f624ec6218f0b27b9533e39694cd835605aaa62c82b0c12107c5f4845d23ae52542c294c50eea5322a65c9fd13de26cc4ab8fad13f553265078a17141227dc4f5865b0bca2e0462154c58ade5312a63c5e913dd5316718838f1a92225644a94a70efe2484a61c8c5298317944f754bf82d606ac16d871aa91741b4a5342dd85ba106c415838f0c12522c238858523ae52f63ba94b8a5974b2c506548b90560e3c3048775084e108ca4a8445291652e65008a1913fa3524965873511fa23ec5848b01294e52de5b989e2a94f27b481689cea597281c4e592cb13d152568eb856708ed0b7641582dd20e252e4288846b084e5254a45c5cd0b9e1004a45549590560b74838835f2972144421f80cd003611143ba838f0c1218a4a4a8179045a09f44ff94a7291e25e2a53c7211c62529ca5b8e3111fa52d45b18e490bca4bc2a53ca1113ce15dca5354bb8aee27a2a5cc2dd20e21dd4066835f092620ac8eb85150ade161420b801b29460e3c2b786091c62529c3148179045a076c13e82b113fe1c84a5a94b78e6a1cdc7098303136552d647e88fb16c62c048368e48a967286c4fa54b193da133c50a54a9977e1dfaa53ca1113e61c948bd877e85bb20ac20f8be9002e00648eb842708560b74a53856f0a1e16143ba94a3143250fc01280010c1238c431489fd296206841b38161294a52a2a58cd4b258b4b14a55c53513c5529e4158be923ae159ca4852f18aee278216ed1d70a2a16143ba856f294618a42b7943f00020e3c30494a702c6075c0bd80610e361c74398889505ba02d497854a78ade50fc50c8025294e52ac0b381a1295f1cc438d54ab9c620e3ca548d4b112a52ac2f2849f295b14d44f054ab952a)) (q (ReplayFast.packedGroup 6 0x555650a955512f555861fd956caa8300aca91536d97d229f428d85152ae2008421584270ade0944012838f0c120f54aa08a031a921dfc49088c52ad6558418c8ae726da0acc03c80932add55061ea8be90a3610ac21385150ade108c1c786090f9e528c2cc85d701e6055406b92f9005602d418b95410e4a5582ab8c7972a57354c00154e794324b2e9658a129d0700841238255004a108c38687910c4a1884741900daa621662741c609071e1e444ff87210ade4034741952b0efe05b44908b5529cd55be01780792a4602e2ab6c3f90bad55ae4fb8a091836283aab4ce310ec1559e3e98b6b2a3d55960109563804a1662aa4cbbf29dd540639089cd193227aaa74ce49142d40364ff87211d2a1cdc47e8b6316ca27bc9fd8b43934e25e44dd891112bd1c7e38f89c285bb06dc4e3405b80b60b74aad8027201a53a4aa48b42a9d3176c2fd95469687403402d82dd2ab6009c1e594690eea124c6ff85150ade03341e283b5048e09341c78b4329d2352c30495010c4655844fb8a171412283c3bf865b22f5558671895410efe248448f88c5165e17943b0955f93620dfc4b7554193f225ec50889bd1c92291452755019a962804a808a02a9d3105c00d8b4582fe08b25a1d00d05ba51a43ba849300b637fc28a856f019a556c01383c507960ed4123824d071e18244ff8721168653a45a29540a9d3109c8f3535596aa1cda5a2c60913fe1c8420b862500364d54a744b438e422d0c5a28a1696874fac39095392a5223ec5a18e48aabb24845aa94fe968b2d14a9c500d80b60b74aad900d004d556e094812117cd556613389b0aaaf0eec16787d30ea9555639089f9141628444c982f12371554e26d8944aaa3054400d554f9e1640eaa9fce312a7e27daaa6c761133a0dd44b7554b8e421c9c4c7500da01a55262ee952ea01b008416e8493000251a4a91951a85bb016c16e900d0bb617ec55c9547004e034c09485191bfe080c32886170d95551e128954583fa05aaa75c3cd004d403616e805b071e182420f8be908ba475c213900d0252009c1e583c529d618843ba856f2a87352caa0ca0313de1dfc49088c50bca38c4a9fca090cb6283aa75c129004e0f141e583b50eea53aaa9cd3eb0e6d54dea9b8a14a9d7475c2b7838f0c1227fc39094eb0c4a50fca9b877f12422d540db55378e4227e450589bd1422264c17b91b8a9d718241c791d713fe1c842b7952b02da3a0c3bf892116aa53fca73c737293b0ba41584e838e42285c4fc94eb1d0540368eb838f0eea146428a80d306be1c640138b6f076a0f2c0b5816d201a189c3109487a996280a806cd490c1227fca7384c11aea189450c87cf0b9913064ff8d4929ce17ac6ba88c1152a2c044818e8309821dfa741c96124b226f216ec00105ba1c642f8841f17d2005c806851485bb016c21184270c1252742fd861f0832186c30b82dd1bfe54bc0139487025254bc013812102360e3c28b889514321c5ca9b86cb0ca207e40b2801b1d061dd49bf94ef1242224c5aa95392a7554f6749873caa773eeca7f89a4aa730ac407f82e9006e1cf425289ca9d07286444a8125071e0ef417287d505d21db49bf94ef1242249c5aa87e50e7a28344ae89a51372284c1338e82aa6f54bc0139343078606ac0b5864b217e1dd43eb552f84aa0934328549d80b6108c2158427083e2fa4a93801705ba05b400c80010c12009c06b82550a32193c2b7949d0a361c5c6a485992a5e189c3108195212a0f545b587bb071e0eec501877f1242247c4628b2f0bd626744f889f7136227cc1b78da6aa5f05b41c786092a5d54d62f588c1152a2c0448a906d142e273c505937b13d954ce3938988aa5f27fca9794e6aa631f2c386552f8e4215bc2f58d7511822c043bf952d8996273aa95c56f0c123524a7385eb11822a5458089030efe25844de92591429539e6a489c329ce132c4ff552991822a5458089030efe1cdc50a549d8002035c28c8027048e09541c7860926860f043c887970b0e38ec38681590eda54a403081950162189ca4e55298c1205ec31493f716a254ac4d389f7141e282432d9528aa572d4471889fd13de1794a9488cb132a252c4cd892f0fca4f72a94c5e51e0a232c14987e512fe26144a493dd12590b7616e95278252048428c42dd804e2dbc126816a80b7016c16e84270046124c00090712a4612e200ec01d134e252c4ce94f513415496a83805902fe006aa91c0f501ad54864ff87212a3f3eec4cf551d82f605aaa8dc427097152f64fb94bd141d54661488b92a97b30b4504516f8e3605ac39781aa85bb016c0128023071e182416e85db0bf652f4222847308d611c471084270856187c30b916f07b21dd4962d4b90b9a10042e7516f871e4b142e685cf22de1edc09683d32a2a54464e288952a2228044ff8e95036e132c47e8907165e1f94a8c8995288a2592a8cd519136a51444b3551986de43d2a8bc957133e26cc7838970aa23268c50789b706de5442a8ac2b1056e0c5c9a95513806e271444a89ff09962ffaa88ca0d12b626dc265830d21e94b163ba92c4aa1f02d405b80f900c154363f2950b93c6267c4d989711e3224eaa84c9a3136e25d44f38e9d127d4b16a0b81ab258a2802a82d49714323c6c96552c587a600040b58209002a035c28b90bf07f6100468a82b1292e28649658e5d11fa) (q (ReplayFast.packedGroup 6 0x941ee545780b657842a685430a3e1824a2b81290f221e642c784232bd6009c12383cf07821c3430486271402527ea9f875f293e244c43f88c50bca26744c389b113e64a944aa55eb8b1e1e643c88129004e091c1e7870d2bd3525caf75457abc2124caf3805b273e15342a785430846515caf595e90e56188431395ed0f621e6c239851d1aa6035aaf6c28b0e36177c0b48163045957a628f86092bd20efca4b95ed2bdf54fcaf1949f11fa1cd450d85e5152a24543af84cf13d5527ea9f949eabdb1ed435e8aacabd30f4c39792bf2bda505c2398c812bd157b635e85df0f3605a40b18701045957aeaf38026abd33a0c28e55e7804604846ff851ca8af016caf08423273e15342a78493004a008412a824d048e0f3c1e08dff0a3a02ec06b8d53071e1c743c5872b0e1a18a4a2b95e5830a08b2af1c9f5142647b450655e197b6016aaefc7bd115955c61409570abb3270c5fc89f4ab9b232454a8b1512061cd4ae1c49f139555ce1498f04aab71d7ca61d4c31225527e5b18b2f0ebe55aa741c0f70242035a02dce832ab617c4a97949f00b6576409495c2aab755ccaad949f2bb2577cae095ccabbf527c02d824d2bbb480400155db931a256c4db8d1312e9576602d9579293d575e17b8736aae755cca4f55d58c421b2aae8c64f0ca61c641af851aa93f3a0ca4f85f12a5e016cae881291cc2009aae9c129004d5746741949f0be254bc02d95cfaa5257160018ded892e37b401355298242000c24b8516a93f527c02d8e832b8a556c24980272a5241c2ae6c05b000556ce5298026aac3124c28b9529aa82546aa4fc05b1d065714aad8493004a0934123952f2b521c542218003084e10ac21193ad09725504028804f17ce006c2b7949f0b323524a9486272af954a624984b900a2091c1288255071e1824ad983d52a62558431481df02da27fcae689210efe54a2ae6c8c516aa17ac39b95cb930e0bf449c552993f2566ca9485eaab9339bc6ba88fb133a261c4fc8b011c8956ce0148051048e093412883bb05ca56cc0eb8344a93f014424993ad048e093412a838f0c120f3c1e087910b0e2d443b6870d2b6605b40c886271c2a57244fa89770bd62d8ca4f55c9a7d635d472e899d13ee26c44c380e513e557165f495272b52009c53e851508ea107c00c935eab530954745935e9d07016c74195c52b52571eae19578ab8b00946ff956eab87000cae0c02708e247c2962d4a7142d47c624b91f09d071dd4741841b258951464d28a0714262834a288976a58b3a0c30d92c4ab7355d450155ad8ec614d44e38da7139155d64b8862d133d4b16adc92c50e6256b2aa5c8fd11f62cbc580877f1352285ca5cc97b2b5e4a729a2c7212a962852962d5b92aea3a0c30483bb2b5a1c5c39692c50c2e4d12962c5150c2e4b129a2c38f268a52e2adfc5f10e354b161c786091bfe11ac21392c49f2f3e5c4bd50c187f64302adec9a7142e284c4af89790e4200e2addc9a5142a18b44bb55b9aaea3a0c02d841b077e56a42fd85f1071e182453e871b0e561e5c3c585150a2e37fc23580bb2a82109c30b85cd29ce28645008e5d11fa2c2443482b713c608444cb89691a422e4aabac7752ae956de74a8736ab3f26944bb829106ad55d6ad4959f07b200946ff805b14fa091c1268e830bf655d420e80030a36032cad355b3809e569e116801aaaeb55d42b795a92b3e0f640128dff00b629f41ea8e830bf60e3c30495ad0e3a1cb4168851b0176550415a8a032b4e27fc3bf892116aa56caadac9a7142e18b44bc55b392e206dc18189aaab63013401a5575ab52567c1ec80251bfe016caba55af94161974508559fab3e1e5cad6ce830be2016cac055ab9bf224baad4c0231bfe549aad3cd49140627fc39b88fd16aa21a44d989712b4a08644d355a585220dac1ab52cb8e424b2aad1c0b1059e02e2acfc05b2b3e29f428b8515024237fcad0c02507a5567e74185f100b61cbcac0ca7d0e353a0e741958100b62ad4a345303a6062592acecd4913fe53b4a778921118a2d54ab587351c62179450d559b93260bc44bd5599a9da4db43bf94fd924223145aa873529f9565e7dd899d134a56564b293031ae9564e25c959180a2000aac7c4b92a8251a2ac6d4692a8241f2ac5c4c70e69553e4ce89b113f225544f089392a9e404aac4cdff0a29561e0178078a943240c48a8735243e26e2a2bd48d1a4228bcac294a11c62515aac2c9a1133a26948dc89a2ab070cb415955819d0651a409095410926546aabfc7010c4a55f60c8822caaf71cb438d55799536000a741ce832ae72fa402d956f94fa2ad428d4a2f945e263c17589b8945f287c51752b3aa5253a43bf892116aa1cdca7e4e8397d2549c02d8e832ae655e41ec8a7d0a2a15bcabd92b3071e1824ab7557b8f821dcaabccbe92a4e55e2ab9cbe92a4e0e3c304957b07ba0f64abe9541004e29f428a85852ae60c7c3138d490566547aabecbe914fd55ee5f49579804e55de2c7957594fa1452ab9c56f0b0a4db4a768a190efe248448f8b55165e1cd44e589f5140e284c9bd89e8aae31f043864e838eea3a0aab7d43f112a55b43bf8921118a2d540db89f51837281c60d8a0caadb2854aa18aaf036d550e4fc8a0b142230b450a536d8e421c9450a4e8397d2016c53e851b0a2a15bc1c786091d0655c49b683bb2a85) (ReplayFast.packedGroup 6 0x56ea280c5010e361cc416882b0ac4f14043cb871aac4b273469989eaac4732fcb10c975199e25cab0ec9a512ee0dd4b0e5511aa220adab0ec9cb134a25744a08977007a0c141488f90ac37244c5aa9619836e2712b0bc0fd056d0b66167841b05b157ae01195eaac2b0c5415a560792e227f465f8ccf1341322612a879a85b30b3c2fd85f100b6147c30484271c4210ac211861f0c2e0b6444a8c890a8e581c5ec83fb0562584e50c95bb1f76582e5fc8996ac0f1f543b755a993723c1c4bb4c89912a118c64483d52b5203f42b69603056256e2b01c3f907f61752ad4c895056e56e2644c4632b5203f42b6801b0ffa541c03080630052054c64455f782d6000aad4c8950a3e0adcadd95a9099657864cb89cf0c5a25a2ad4c89514021cd447e8b2f12e2504e65f899e8ffb1f3c2ea811b2aae0f6216cce210a3e0b642a38895143227fc5fc89c48e771eac5ec44a78e76127a16dc30f28250b66710851f071e1ff42a482d9006e56a4af0849700ba3d8c44a82db1402129c4d2836f13713d8e3db8f62894f280444a82db1a5e28a4ab38737122623f46678b09094e2722af0d5e72a8214746ff802507a61edc2ea815307f20ac403155a98e5e1c6c24b80612a23017418b82b085b70b6c76cc9cd1a3a284a16dc7631226246444987e5094e27244e5894f1e4226aa16cc51f1db228044ff889527661cdca8888fd16120adc16d84cb05b1565e26984cb1265555e1268247045954463b1943baace244a76cc7fd0e5e1c6c2838ed8a42b0c5c15a4ed9877e0e3c9a184770f1e175409682b72a211ff6231851f0ada539c50c80fd1402397447e8b09165e1d8c15b82db893e0b664b88375132d0b3e90a805b05b6140cad4812917b64e7c6f584b30a861414280842b0ffa16641ee800308ea35243298035231a088416782d91946077ca8f47fd82522a0a16dd21500b6109c215842317b6124c2a1854f096615349cf95e105b6555c3fe8ed90046008409281212baa3d74b044ed987aa4e7c24983dd04aa54bc7ae871528760cdc76c84011a291ff69cf84932bee0f542a1854d273e124c28f838f0c120f7412a8251048e3d74a1d8629066641140ef816d2bc6352ca7987fd133a47b44d154f393ee27ac2678d748ffb352ca7994b11c261ff4a7754f39a96537ca798e6eaaaf57dcacb86270e5a555c12a95d507b237ac222831f2252147497c82e4aaaf239c7ae9557287a0f62aabc72d2b52000caab9616abef008c010961d0d963d72acbd36d0a3e0e3c30495970d5209541ec8027088a18a428e831b25f202d470a95f70e6a578aafbc8fb16021df45014deb83f2009c2ee8deaab2f4db428f838f0c12239c7ae960316de091cad480030776142c0ac8629006a568c1678e1503be05b4a6f95492bc50b6e9cf854d0a86124c28f86090c42189416d87312b2e1aecb0983dcab2f0f542a1936d273e3d7455694fb080202e470a8003123a565aa1dd61907b90b6ea1d86bb0d720b6c1de802685b74db4afb811b2c3a568c0fc85dd05b605fc7dd899d1336265449789a5129626a42bb8e5ea877239c7ae961d287657daaf0c05b242a2f6c25984230856109caf0960707860f04b0256078926581cb05872b2c360954b0a561f9c46000ab0dc72b273e153c2a184931eba1e6c3a5961b2c3b04940909608ac3705641e980b92c3356a4001807d2c2f142c01a560ba73e15342a184930fae582c12a87952c2b0f4cb09c1210a3a191cb08ce232c1f165c00153f986fe4fe2b06c37506de259ab05cf5d0f361c549b1952f0a164c04b04c0350005581e1e883cf2c0b29c4b01c8e7004d578602d9215084610ac21384630a3e1adc20f8543096615349cf88e71eba5784b00c7b51559578635b8acd112a18941c78609268657841e99301023602c41a18003123a57f4affce951c6626e2afec8952ace2204a8555e18d6e182412682472a5e1c342ee80032afe247417495671226280415b816d2b3217ac54a89030e6e269441e89b8ab33267441e89b0aacf2d54a2bc73713fd485602d851f0c1257842a184b30a9a515c90a81292b32166401283d907ba0c7c3138d490566559aaccd215025215bca2b805b2bc215349cf84ad0966150c28f838f0c1257f42cc9599004a11b423a8e1507b20f742158aad0802568aafed53f29461d7c489890d118a2c04a74877f0e42578aafbc3d90fa2510612a9440a42b515c02d95e1273e153425684b30a86147c30492150c42189c6a495672bee0cac48e95fb857257e60bf8002abef0f543e98b6aaacf3eec4d0899d134e198caad521580b65784a2b854d0a86147c304936d2bde5784211842b28ae016c249936d0c1215342a194ed242a4e7c259862513fe0074ab395f523c6579c1ee55f5a6da384c9815567a6da53b41c783d90fa2049408d91951c2a53f6a7e870d044e09fc15b9302a9fb1aa4a7e877ca6073eec4d0899d134e269498186631785485602d95e10a8600942118dff0042124c2a784ad28ae4e7c2a6851f0856485431086272ace0f54afa95f70e8a147406b891d2be157de5b395f0abeb0f54123824d07f608b4af8817f2be7247400155f19a92547aab3cd490776559aaf6c16d0bd54856126825500421824af683d526da1824af78aad29f627fc4f784011a2a43dc70a9214abdb4db4123825507761f4438695eeabd7)))) (q (q (ReplayFast.packedGroup 6 0x597ea7989faa9fb53f4b2a965d8a2a59445f45653933a0e5c4d854fd988a182497584270c4a53f46a58a0129da27fc00e965d2bea479c02b851f2ca553f69758625084631143e88609112a53b44ff801d2bea594428f94fcacbb54e447d8b0129ae3952a7ec4b3273e4e6470a873529fa23f4597959d2b1f269c1cb89baa9e7300c4f754a193420e5c4da4c4580b61824ac787170926125c8998bdb083e16442c38c45002e109c2158625150a1afc53e879d0f6a0564a798a0129420ba468a95ff00ba0acaa79c8950e2e3e640d282e905ce52848da89f71426257c18b94f2acb305c44bc558fab1e3114b27c54d17b5563e21384232cae593c312842b00b6563c3da9659150a1afcb2dc27b0e1959663da862508564bac3d086bf0d7a1bb4b288dff09661474a3e9659004e045c209919506815966a7c8d650821595e2c387b30b9a59562a18bdaab1f1824b2b85910b1e37fcac747018e021c6aac7ca012cb25954ac7565994022f6c20f94a10a36005c174954120a60acc05c95feacaf280430492eb2ca2595628f84b32ca72254ace8913118a2d54b2989f514363972b29cc030bd6281c4ac816d2766216ab28c5152ac2008c6ff564f80b61cbc89985910b1e4afc380c5df02d2009c0b386bf0f3a1c0412b54f392f205c4a79564d933a27d44b782912c1a1cd4784835aa943286444a964d294227d44e194ad1a39593650389c715162792a50c66318062a5448194a10e6a2692b24c7891aa557561c889b0ab3b56643b18bfb1a5d4bde97b896caab727f435589fa859f0cac15941d78b0a11da02dc1d700b617c42fd8e2080b7556c02d846303ae1884167841f09264e7c21181fb2b3a58ec2ee95d52c67142c1b355e9878e579e1e28026abab194c12a95d508ea2e365c68002ab3b0f2c1e69642aab7075c30d805b08c6075c310851f0c12107c2a6953f2ab62802aa4c65d136d306eae68c1b1386272c4e49457985a271a60dd5cd2bb2347460d5441930e0bc44b753f983f619520ebd6330836016cb1985432bd21534a2086250f9a4e7c2598427059e0e3c304842b27f20edc1d9827d2b3a07ec11681d706ce1054a3e80b522fd4fe62a68543273e153c249851f27f2591caa4963b0bba515c1ed812501a65822a2bc38f0a3e552444a802104aa3a2c00181590a1600d403e8dd305d2515c47e88fb16c62c04a77957d93f228446638a16aa9354fc4ff948d2ab6523a9fcc8950a9a150c2a7838f078e0564b2495a31c2a4fe4aa489fea7f338544f68a15137a285c4bd93f912895106b19841b288153de1ed94d38252579aa20c6292c66106c02d96330a9a4e7c25982cf0c1251041da83b707660a04b238a0129a607ec6f5957ca9a722544ff94d329fd510602d8423085657a4b19939f0a9a12cc2a785430926109c16786090fa25104b2494f70e620f6c09280d30252579c38d964b8bba5822a7bc38f078e0564ad18e1529ee07ec01393b1088a194aa7bc89529ee53b2b24d39f2c8f0adc111964582fe5772af4d633083657a2b1fc97913221b1c4a155e980b658cc2a182cf0772153c1e6815907920f2c9cf854d0966109c28f838f0c1210ac2119645044657a4312963f05660d9c1a1947d232959161e483cd07720f2c1c78609056e58fcaf4d5e92c87009c473c58f0d82239ab1fc6090c4a280419e80b91c2a58fc0fd86b72c5f58bc32956418d6e1942b1fd4972c7e263c4dc897721da2502b1fc73529a723f45b194d2ac67016c3049632ac7b07dc001563baa5e07ecb1cc6510caa111436556338a3e22544ff962b9a3a2712ad4c35f0a394d8e092802685b3262c32e898c859f0b3c30d82d88ffb352431642d9a6c60b6416785f12a5e17ec02d84630c121ff4249850726da193c32a861f0c2e1b2c53e95eb03f2006c2a495a88ffb016c3fe85432c651ff602d842726c60b6416785f12a5e17ec231851f0c12108c30f8617112a58d4b1585490a8e006ca5787fd2bc23474add47fdaa0e1ff2b1ac5030c9e11d43655633a6c60b64167805b083658ae2fd85f108c6182430f8617112a52bcad4c51f2c26541cb0b87d52c554d8e16c82cf0be2016cad4861b26c556a628187990c9d4d8e16c82cf0bf617c402d84630a3e1824ad485490a86151c00d84270856108c30f9363092e141c32a81f900054d8e44a952f2c664afc9b1812502360f0c19e80b72bfe2804ab389132c6a58dc2658997197e25a2b1bc9a5197e25dab1ac8952bfe559c489961d29fe582c544883d13554d8ea9783d30e364d8c2229334ac674afcb1983d32c060ac2b19c11b0e361e2c2ea55a9859e106cad4562d96663972ad4c2d9059e17c4a9785fb00b6118c28f8609084e10ac30f86172c5a58cc283864f0d824d0c99a95a8ac6754bc231851f257e56a41e1873b0ada58c607b851d2c5f111401355a9871e0cf41e99301023602dcaff88951432559c44095a9132e253c4e489ab1e0e25a2ad4c8952bfe559c4409509151254f44d295a912b958b6b16871b0a0e585c327856d0f1e2bbab16c78b2c2e58ae79d856cac4f1ef45ec554b9f7626a2280c9ed139e25ec4de908312890f762a4801a85b30b3c20d82d90252016c16785fb0be2147c3048e210c3e185cb1388950a0229ec2a396130ede1f54a8383ff07ba09341164501912a15bc1c786090a02552cb14d5e1036e) (ReplayFast.packedGroup 6 0x1824622846317b612cc9cf96550c4a108ca6280211c56563428586470c96548438d82d5000600d4159807700e20d0a16ac17f02d60ad416a81aaab1b54ec00180d10a3a049c01a553b8bba07e432a4e2b912a53143e88cd31eba1c340018221044e1944b2582b700ca01dc7dd8a011c562692a62c7d127621c3411082752c5d31163128c4499a7031c0688cd2a8bb047c06882e702ca000a984c2e705c251740014c458e7200746229309298a3fcc32394aea98b4c2400e8423084e1ce4a628417275f4ebc25c54c58042107c5f480190a2a1624a625309803a4ec400e8739188a109c02d953b082e12e4abf84452bea17743269309004e06a400d827504ad54ee44a8be90a2a193c2b785dd2a76280c38f95739d42391a622c739003a2254213805b0c1255cc20b84b9188a4ebc35486e92c0215bc2c4958d1f7626944d48e951e55580644a84270c12599cac68fbb134a266c4d48e950aee3caaac6c89523ce38544ff873511f62c04afe958d133d57f64de8c21135d56366728a02a75f2254aa985892b1a547a622c01d084e1ce402d9573097255fc2228417084655842cc93af2b1a57d438a85dd0c9a31140c8801b21ee175c7b3809301460b8aafac65127ae56540fa8026ab2b4acc00d558d80b20144669ccd3003555fe28a8aaf0a3555ce20f8be9002e006428a851b0246392c97c800127624d9c329871505460b9a39cc01d0d6e1ce45ed939f0846580400e87390846239c02d86b717b64e7cabf8a012ae6007421188e700b6225435b8bdb273e3d7431296550966182489987a10e2a3904328850b03ea088c15b8027000600d403280711c5657fcafe89a5131e0e444dc557f8d6e1cbc89995738b22140c74580268e73007435b805b14a6108c39c87b50f421c342c894ec9c571c7c74994ff11fa23ec5b28a63133e38ac16383911362253461f89668e7318942118427003a1adc39c87150c9e19442218be90972554c3c4870d04864c92aa9c5170d8a00ac669cf5d00051ce602d801d2266164435b879d0c4a334c21384232cae280444a842b0c121c6c2ee930920a6554c19e8d150e72105c25c801b2a8255fc326851a8e7338545f486530a3607ac05d873915e327a44e585352c391ce6aff8e150e7223f4434871f2c9a2bc4aca5553ab2654ee20f8be90032146c0c794fdaa820ada984c017083e4c0e25c92b3809e000a669c05b003a1cbc89985910d6e1e7488e84270c4a294c38d85dd188a334c20b84b90036550428d95910c9a55fa669cbe9004e194c28d824b25f20b9a622c017083e12e402a8059009e0d141694af186b60d74b0689bb0722264238fcd212611007602d8609188a1c7c38b8493092e2f6c20f842317d24db4213842b0c4a0074705876d0f7e2bc2590c71705ce0b8418b91b495e3280c4ff8957133e535c67389b289832794a508b72803b006400b936d164215bc00e8e3b098226944fa8a071426263c33195728983280c669936d2cea59bc57894ff05d202dc0a98a011caa0ac4490816d118a53f42604cd3a6da28644ff966f0e6900762b78a03003a16242c282d313fe0ba49b692b31e561f2c588d4ed19a50b4e1708003034a009a00ec56f26da286400195f5003a0b8c17082d3138a00dc5ff89f5140e284c3318b1096434db428c80d725f2008c01081170d9a173c50c94c526062c84b3294e9865202da727c3a713011c7e38f8d71ac9e1dd2557c1232a811c7e622805b0c1235c42b78aaf2caa1624213842b08461894a9d89ff14064db4b3794e915e259d41748d1502a639545008921118a393c38f553b93fe59542c4958d2caa16242c28a0326da37fc20f851b0032005c2b78e4b25f255040138001031e554c3e5827b0e1a1aa4534877b2a760b7aaa9d2b305d20ae474a553b92420ba49aa54ed84f6009a959d2b30e6e5284b2988fd16c659caa74d4ed15e253a42718e72a9db26944fa8a071426263c331917b1c8953a65788e7323ce3a4a578d2b30e6e598c47e8b6329f92abe6b8856f188a016c30484270856108c312889529da2bc4aa98aaf13fe59bca9d873705d24112557d4e90a3e2abaaa9c56f15e222545ed841f17d22abc00b851b13fe59bc72592f90e6e00ac17480b4a9db15bcaa994ed003a59dc9cc95f4803b27fc44a801d2cd559dea7695f5123a000c71f82df02be0ad425980591c9651a2b35c89505d24acc39b88fd16c627bc4b883132ce65282aa9cbdb083e2fa428d80170032392c97c8123000216640128475034e531416f83132cd5393e7388c0305f62562557ca151c9e2abc8f3952c95e359d450a89ed2aa62bc2b3ac89513fe59bc7398736ace7300c500567193d2250426b89ca943f287c5178962acdf23f447d8b6316022804a7e877eacdb2804b34cc0313f5598e4d383a7132153f673883a72cc535c662294fd0c4a35c43e596552ccd35c621584270c124bacb3496510a3e12cca7495f52cca0ca405c891d1ae202d2b32c9ff112a5992a74c9f91416285ca748a4517f559aeafa8e4eacd34bac30494ed2bea0c4cb2884b3056557d69b695f495e34d1450a899329d2251454a82fd15e1599e21384230b99599670a8e6f11fa2d8c4cf8a01230e39c2b31d663133939c67388986955f2854a748aaf1cdd598e60189a09ce339c42f255f5abea3eec00e89a4acc31cd447e8b631402)) (q (ReplayFast.packedGroup 6 0x7402d82d503261c64249849717b6107c2118be9002e0064213842b0c9e1954a589367039e3f0c9a4c5892b913f0e011918d03d6125c24987170c12286431488950d9627fc2c8879f0a321f5c05d8117023e51747e1806100ba0c9c05b4fc38e6a23f458480b128ea1c7cb3541cf81ae4f5c23a85188327064cb2a81cf0b12145c21384231f85073e00e82d50326073cb2a805b0c12504c2b7858526da18a44ff8027084e10ac211957d0e2a17740019685082e12e49d6957f00a2013c323864d003609c412b81a32d121cd439b8cc726915a162b78be90a36561cb449618aafb009cb2a94b117d2009ca58844313fe4db425c957d0d52094c12496850e6e0ba40ef968b003605e4001802905be52bab45c0f90bae102c3e7557da962110c715865103ea5652a58c64f049e1952a09c1932caa1454ab08be8998f0bc4184892c970326745288986839f59542c385150a2e109c2118be90b9e045cab0419385aa007402d86091702109c0e7856f032622544ff900d082e331c0118021024e047409186cb2962000cabe94130e2a4b0470a873524065a22a09c89513fe28043e6856f2c6a19441108411097201440258e15282555f6010801b040a013cb258650a963105c2b785dd1eba58d4328801b054622544ff8a0109721c6c02a80590e6238548b494138e6a23f447d8b63165e2c04abe89b32026259497d8a4c998f007416a8427039e064c80686091c86166401284450c9e194c2ee918d0006331c259957e998f22544ff8a010ade12e415b851f0a0a331c01a94b11c2a52cc709807323da504c4d1898d123e3912b44c8fd11f62d8c580957d2d0f394c4cf568591fa23ec5b18b010ef655f2b3ec1f52cfa000a806cbdb083e2fa400b80190a363fcc72580011c864032b41c01b039758740134193803a0b545c0860900b610ac0e7842311ce064c2c881cb2d034e7cb3fc503004e59de3618e8a8397182400e82d51702109c21188e7039e164402d842b0326105c25c96770396006ab3ec19f02d5072e02d80270d8609c40fa8257039608b2b3cc9872cf225bab3dc98d12ea59e617882a6acef013cb3ac0270d8659ce7158002832722542c88bdb083e2fa450c80170032146cabf80bb1c96009c00086c326ce194c38a81eb05464edc121958d0fae27fc39a88fd161259340c9871f03be0cccb35d66b2cdf27344bc8c01128559ae39a88fd10d22d8c66394ad0bca4bec3ae835aac9b0c9c15941cf803a0b545c081cf25d6105c213805b0c12554c28f84b3273e593444a89ff14021f346638e13282623f439b82e9060626ccb32c27d0819595e2678984aca705e40b55651a32a02d41998158ac0b00843658cd2aaa7145422284b92ac2554cb00c0210d95073e00e82d517024bac211842700b618240e7851f09664e7cb0087150e5e5874b02964d140227fc44a8cc71c2a384ca0988fd0e6e0ba451781471ba5504e5979412998f1cd447e8b63165e331ab26c185056d331eb178e17198e2672b17c9a3197e25d2b0ec6c303ea1942b00c8e70f461b0c38d85dd0c8e147401395f581a2000aaf7c9ef140223f4597899f13fa25c4af1c66d2539073e16a85170a2a2e0421392eb082e12e4aa986c50056192c323800302f205ac0e7822caacf19b44fe42d5803a1824a9f82d50926125c5ed841f08462fa400b8427112a5544ae4856f0b0e559aae4c5190b9e045c06b5551aa7e5542ac6d587004d5536a9f873511fa2d8c59794bd0bca5532ac3c1a305c20b9c19095868e731e8ca6f851485ab007402d860917021ce416a84272a4155b60c282b0aad71f3c2e9811702a952d613b840ca94728bca46543fa53a25b216ac2d50c12107c2118be9002e109c28a851b1fe6392c97c8d53287e16140138731213e068c3e78f6706420b7aa1fc56f287e528c44a8a1929ce57bc39a8535296a279aab3d43f2ada556c3bd8921118a2d542f281b713e9558e26589c485ab182439c9563084e0b52ab1d53f0c122f6c5f485150b0e2254aa8ca1929ce57bc39a88fd16c655ac2f294acaa435944a348aaf0971537e2398dfea75f1c847954e418b124c625c0c01d0c511ce628f96552bc61c84af742d5aca251a425c85912a8100766b8801d0c120b5438c8493092e2f6c20f8be90032189432786551c824d9c35b86b902c24f5c39c8b458b12599a39cc6a9112a2864a90937f0e720ac41748313133e2864354889513fe1cd479588fb160229442bb89848e73005c15b9511056200dc1748739134a2ffc4cb47399a9e559c49042d5803a016c304873905aa2d145ed84b3273e595431282812a424ebc5c086e908222f4420681172c960c4ca574b81aa4222547ae80031946478ca7c816d1c2a2e04a6b94dea75f2f6c9cf82812caa007402d93af0dd21044206832922fd4ebe5ed939f09663d749d7850b23c653e403e9608a75f3a2c3298c45a31a0ada5a2c2d50e7200746228ff308862fa43128427275e1bb432594c52a422d1425c54c5829646ea5a2c05900a2006c5a28002a75f00746228ff3084e110c3128be90e724eba806c6532ac608125c0d4df2b9226944fa898f0bd62e047224c45803a4ec400e8423084e0b5439c8c45082e558425c957f088a16643e591bb155a5542715c5dd27ae1942622c41f17d2006428a864f0ca61774102802504f6403216ac739003a) (q (ReplayFast.packedGroup 6 0x23f447d8d1d165e2c0429a94b92ab61dec2b784091f76266a204c423084e016cb5296670a32173c23b95bf01e6101c2048027005e006c16f824b045952e6a5c89a8ad4b108c2138dff004a11c4b3385cf02a2054c2038409003608b4105800102ca01e416f5515a6da1f3ca5785cd0bae15bcad7955b0ef624845aa95152c534db4b1455af9352285450b89cf137a258426595af06de0c346ea5695a9ae5a1a5a2c01d0c2e2d127cacf95135158164d3899b0a6a265a5a2c1cf004637fc51a801d168a124c7f9511f824e447aad3d4bb14292d1630f8b44a23f047c28c4b45ab4e18242138423168a447c9bfd3451432539c72e937f11f6556c962cb011882278a5a2d3450c121f3c4ff8b452589569e30f95a70bf6109c211911f112a541caf095bd2a9656ec7dd89651342252c4cd89a3060e197486255fd98c2268aad3c7cf0c122d14a57c895258a539a89dc5bb08213876a33865098ef57f46728c411335073e00e8617039d2a2e02a84b88a1b111489d41cf80b600742f885fb146a2a2c30f850d2b4e1f3420c8e1d039e31da6f5c273045931de00e8a350be252ba0e7c49714fa5a540128445227237ac3278655039e14641438c769c3b008c01096050d9638742088143023a006c28b8f5d14f9569e00e8a35151617c4a57850d0846109c88f801d0bf617c424b8a7d2d2a11142c295bf0a31143600e841b0c3e28d454593450c121434ad35695a7ae5a52962ca192589143651a801d15161f3c2f896670b121614398871b0a1a52c40135139888a44e2b51c3972d3715dc4cd561392f60c0c4de55c593660e5c4cf4a8b946a00742fd85f10c12109c211841b0c3e225454595072bc256f4add95c51f76266c29a9612ab8b187c2fd95070836578421184270be2016c304911f2b8a15bc2c281b7099623ec5ff8ba1006e131403296a305d20b7c01381a5220157162118427223e10642fd96670b9e0544204801b045a07d40fc95c495172254b52969b1f765784ade95bb1d2a2a2c4cd569b85620ba444a8a19258a2854a5d969aad4b1f3c44a85d70b9a16242c295152bc256ec2658e950ade1cd447d8ba1098a2ffc03280372d47280c2b78f2b0d52193c715850d0a225822b50c493295d5a7e7218514ad3b11142c28514ad2b194453495f6a2571c5c169912b242d447e2c4911eab4f28644ff92c58e6a23f458492c50e6a23f458495a711f62c04b4a94ef061a0e5c4a5569b94322254b4a89a5142627a44e589b920262a0410856958e7a23f447d8b09160253bcad38397134e266c1f08996ab4f26ac4dd8211135d28d63ba8a34aafb145c28d858f1bfd50d644d893aa42f009ca1a8002a1771e8ca6f851895e327044b68c01126d28d600e85fb00b628d401085912d2a55f485d87170926125c3cf87a300062bc43db84270846187c20c85cf05165a6c0a295a6a19f565c4e584cd12810d6e4d9921712ad07be1ad8357047207ba578c895004200742fd85f10c1228643eb861f08325a6c0b581ab2a0e381c8678af114255a6e32581f90a325416063801aa19f1cd447e8b092a0e381cb37873511fa2c24b4b95051382433c49b50bb80b628d42c8801d2d2a55f401085fb0be242ec28b845701a2334c001864b2d33187c8b7569792d208444b6557d8b2200840118dff0a2a1c5cabe56958b22008c02d91330e2e42ec28b84571bfe1adc6694a35803a106c51a5693804e032cb48d61d00355a3e1bf8994ad1b1adc3d04cbd8e4219748504c7781e6104251ac01d0bf617c402d8a350b0e32f438b84970f4631dcadf851908e6009aadfc0d701e6109c21185ce997b28d42c3801d0bf617c428b9541084e10ac211861f2cce173c3db80f302aa4be405a871b0e5e0adc19e40e5932e27244c089ab20c6039251ac01d00b628d438b8cbd226e009c3618e2b14f932f650c86090c2e539c965873511fa2c2465e8a00aa0b08444e254358e2e35ae0d282e6997b271410889e298ef399c53e4a35803a17c402d8609143250d444a8a530c2e1064adf872f197a54142b787890f26144471586510006009cb0e8243003628d48c0803500ca31dc5098c752a0131de032856f112a28646b589e9139631dc1084d6b8ade01946b5568b809a0adaa82c5f114a6106428b95050f0e5a0e71596832d13032c00155bfab7e007251ac895143228044ff8a3511fa2c2451496890422279c4cd89af26f22612b44c9c9130226ac9bc8996aa0b294c02d87a1297f1b0c0134cbd997a1452a1ac05b003a52fca1a94e714324b2c3048735120a22ec47e8b2f0bf617c438d872f084e10ac30f8a0113c656b4b448dff0b1e145caa082b70e3e5412b44c72f0a2a146cabf856f0f1251f415b93b32d1204b42d785350eba265c8508968ad13103c0588340ad0b103420883331ac950d63eb966b29ce18242fd85f10e361cbc213842b0c3e50d4500566b9bfe537c2c787a0a86b146cabf947d056e0cf405a9434a97f185c00e5435943252fc72e4175a86a05d2831d063130156ae5ff80ef17f155f636487a2aab355644aa449d893a1cdaa3aca031ca2267a844d475134a28544e5898f137225041499088a8eb51d447d9538a8eb2c045d094751a9a264c6fc8944a8eb56ac4be54138052000a831c39113553f0e1498988803b35c400e42d586860aca0c9c9871316263c831898c803b) (ReplayFast.packedGroup 6 0xc1b0816121495ab64f18535138d42ee0698591217557ee9778026ab9b4db4aa84a45980629146194d75abb228642f58d752b9a272c509853513d1576650c89f7295a5762ae4c01d00b635c43ba91f12692403430489ef112a27fc4e281b711fa2d8cb36555381a6162428c554f806e2ffaaa2ca0113fa27144fd94ab17dd54d6aa28026a9cb2bcc90e54878b0e5392a41c6b729054d2600e805b1ae247c468b500da3ae000a723c64f29621b2a68bc5fb08320adc1b08d1706c535c622b8be90bf60d841b182b701aa345eb1e86c4803b5af46b8801c98ef352ca8f428d9f765454ade899d129625944ca86ab1e29007600e862105191cfe249957f09710a3639f8d17003a189caf88c77051a0074195891d1c8e12ccafd939e9c8f0a34213849309724034b624c77803a189c2138d170e7e5af43e98c772a3e1c745008755133e27f44f789572d7225c263bcd170e7e007414696bd18ee147c259903b0c4e109c3e98b6b1402182450194d71c8d40ee3a282b29c8f280c6a58e47123e2cbc3e993f72a9e47b4b564c779a2e1cfc00e8627084e1f4c5b58a031a960a3424996bd0c12479c806955b18ee28044908927118a1f94a79903aa01b0a3420b8427092612e402c801b00a21cfc68b95530006390c7ae473f803a188468b801d0c4e1cfc80652c3a826476239fc28d082e0074270907d00b6016400d873f06561f24206822705611cfe00e828d09c241f4028805909265af4b2a91e708463d9c39f960f2d890a36146801d0c4e188468b900d94063524aba428d803a5af43138621083e005c5f48bdb1a2e016c304828d25861c5438c85150a3640346a98e4aa58700645f492c326920cac50182b102da063c0b08655133e54fc6a589ef29ae3c14a9a829313194d263968b3924b6541a961c019002e4b0c0c781610caa521a146c01d2d7a189c3108427083e006400b8be908462f6c68b805b26920a349618163031d4d26213832b212a1c5cabf82b2851b2f6c5f4841f0032005c14692c3031e05840af80010caa4d24ae485670b0a095c01355b99a9656e2b62c4932afe51a46ff96c380465502b60c62d12e132c663589b28a1b52c42868cb0ad7f0a4c8d4511fa23e01e2961d0a5056e125cabf4d179a2e00743d2876e9a2f0074b5e8621084e189c68b8d0905d20cac500899f13fa27bc4ab8e1112e1345e500801d1a2e5af4961549f93de255c4d9891112e14b0e3138621293e267c4fe89ef12ae26cc9618970ad730ba4708549f9402189c4cf949f096654844fe89ef12ae26cc4c4866d2529548618c82b2a93f109c249872b2a4212e498ac5972b2142de4d98fa78722262268bc05b003a073c39586092d7a2f6c20f8be9002e006431086271a2e1ec43cf879d0b2242dc2068411066e055a68bc1cf2d72345c4cf89c5262a28047d39622a62b5b044f34d17ad720064b5f81cf00321cac38d8497262a05b40c7816102be195459c89e3293e27dc4e684c91a2d5b064f589e112a625b496189aead7f1c64abf82b702c645d2b5ec61b00395aee24f89c4ad73073cb5bd4ab13895ac6507853513cd52aea558a00a62b005c852c2b705620cc402e41cf8e561ebc85240e58ade54b4aad8f2a803b073c00e8609112a27fc2a6851f2c55007600e861701c939be98a883c81cb03944ff45c7907a2ebc67240e581ca073c00e851f0bf6182420d861f112a5acc2e396b528325aaca8382b7006e39bc57995969cdf39bc47e8b09094312844e25419a8325ac2b5acd1d132d5ac639b830d2c515aae68e89aa8b8f3474af040e5839e0074072841b0b8d59d60a38340acd70c747358bccac471d8cb06896517e62652b05d60d2d1e25922e3c4630a3e17ec304856d143222542e38a13139627a469988931226585cb1b45c78a3e582c39a96b311fa2c245978cbf2c2e5a5a072c1cf084e00742fd85f100b61824211861f0c2e27fc44a84630a92006c2a185870a3e5acc2e385d50f3e1c5c39780e51ec6052c867960b0e6a23f459796752cd6588ca7e851caceb5874b2140e59452039439b45c78a3e150c44a96b30a92161c2e387b72cea5ac469796ab26ab244c74a9354ad6734744e656b1912a2804697891316aa1cdcb1496af85f62622697c7630ebe34bc32e96ad934620f44db5675912a147cb0e88e7051608b40fc91012cea3a5439b96ad1402039668e80e4ad5b1cbc9845675ad5659d43c39580aceb193c28582b70562504c1a1812b009259d2b55c72f0e36125ca8856a992262d5439b962905f60c344bf56a78e6e58a4b52c30d136558a60db894e839f1dd40e7537f99ca259a0e7c01d0c2e073a81dc9a1141227944da8959207624f25a2c2e1012e0b9a51ac4e323cd084650489e50422271a204d5c50efd073e5a281cf146a0074204937eabfb197436c54e99c9a57f44d054af99e624829bfc61f140627fc9a285fb295e55d49bf8af300f94dfe20d861f0c124dfc9a28a032aea10ac213962902a653a2b14ca032ab618248678e6f11f62c044cf95af94a22622a57c41b0c3e4d142fd86090f9e52bcb3395af2c5255d41749513056958a62b788952b5e556c79589feab7f125c90b55bd934618b44ba5515934218b44b954b9805e000a9a8d35112e9102651a936d168a073c00e85fb0c12109c211841b0c3e10642b395152a0e5784ade95bb2c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ae30280618306000a02dc9b312e20864500401d80c2118c00e805b083d345e4dc837f12ed016e02d96bc998339447ca4a8d9982006a2fdced92d6a5064b55405b8bf617c4710806100b6345c53d8dbb00b601846f583630a162a326f5c50906c52a366f58d170846018453d85f12df2118c02d8a8d06c211dc0f997029a2f37ac30b85f1003a5be4030846300b6182421384230c3e345c9aa96b32e0a15b2b59c5492df6006a9aac51f26aa08442a4801b0f6e2f347b18361068208842065355912a3b644ff96ab2b6e23f45978bf32c4137ae2fd85f11c42185c2fd85f12df20184231805b26aa29ec2a9854717b21f546f584232df6159cb59970399965c0a9aac06108c6016c9aa801b2e0b03341b153558c2e17c4b7c806100b6108cb7d856726aa5aceb598476a6ab016c03085f10c2e5bec68b861f002a007444a85fb2df2118c28f860919963b649aa8deb2e07009c0699701adea000a9aac89513fe4d54aa456ff8b8a1042aa4c7630ebe5884b7f837f2a915bfe4b98bf313695bf60cf9652adf75acc9fc56d7956a0d8a00ec061273e016c55b801cad67142c1b154e792b6283c4f989a312ea24fc0b8830516f54b2e4a789c7138626ac78a8968851b0a34aa542119432539c96596b32dae1cd447e8b09165e333c10856f980c2016c00e96f78a0a0d8ab7ac1f706d15bce27491e6ad6335444af55adab5a27946978da72d615bc63968b38addf1c947dd56ed930a14d44c056eb86565b9ab74cd492d8d5b9e1b08243081937ae6f5801aadcb09ec208526da30249b2b71c31505654f3e9e785ceadc30d1417155d5abaa2672b6fc2770816074c12b56dd92d205c44a756db80ca08eab6cd6cb0efd52563bf949518c24e2ab6bc9c92d6234726f5c1f31bd55b4e4c7839d13715b260d18256abf70dfc4d94a2d945a0bdc17d894ca99311b423a870ca92b26d45d2898aa91725d44f389c92d62263483b893e9c9309dca814d758e561eb46934061ad9235d4030801d1a2e016c3ba8e4927734ee4abc4e499e7247c47f98e490b1e57ec0014e499e72146c0668ff30ade1824310949506c207dc0fe801b004e16146a4861b2a7e189c20b94c91c921d7ca5696b127f623044648b01162a522ab64c01d00b635a4abc805b003a35a4b69956e9aeb016c00e8d752d925b5cab7805b003a5b4cb6456d7a3ae14446b84cfd8a2233f2b6ace472da714441b156d18b22035487e95c0ad9335d4030801d00b636ec53a5697a176000aabec2850e1935d6abe86251ae9540e0cf82569aeb35d4abe88952a06345c30487730f8227fcadb88fd16c627bc4b885eb2b9b05c44ab4d75aafa18946ba54d193de198c4fd4d75aa06345c00e80612b9a3ce428d80cd1fe62254a68805b0c120d846c188f503ee05a4a9a801b0b0a105c6ba55cd803a5a5ca68557daa0655f400e94d100c2016c30493b91e72146c7f980cd0eea0d840fb81fd0036009c20b85852b993926489890d118a2c0472496c7aab61deab2dc6bf0f6a596ab4bc06100b64ee2abec01d00c255f406994d100b64ee42c795faa7734ee4b2c5503803a0184a68805b2a05596628a851708ae033400d55d993160e744da55038832540c79c96c90a35540eb648516a9a30074abc94959e7255ba9a4ca0713e225cc4ac898b02e234f26becc610d5635f285dc1f702d5018600e8493292a2fa403091d714f93656147898d158741ec4a4406189262b0ca4a862100c2125c0018d17083e0064313819517d2108c00e805b269230be069836280c32b0c24994950c4e18842158427083e006400b8717003a345c02d90bb185e073c0ca8493092e018438b87190c1254fc0018d950e961ec44f7815906c20d8c2f280b903d6143c46088c929261e8c5678b150d52084456a9502a92b186c561548f940627f4b6594d0a6931c641b18d830a1e5254a9a4d958f3e23fc2c78e670d912b0e3ba849315862fa424b801d201a016c00e8ac31b2a124c20f80191a2e18940ca842717d2108c3048a7d2d8e22546baca192bb235d473893fb118223244768b1504225a5c14e8a449ce359644af4d9589262b0c215842717d2108c24b8d17003a016c30486291b2a000c80685672b9a554c0eb8027269207f40cf81d504ad36562498be9092e403438b8493083e006400b90bb14fa225424987172d9e4d24012858f0f3e365450989f529ce25dc50387b7148a0dfc4dc4d95aa7e39c450c8d952bb139c62e787b702aa0a246c181df05d20c8439b948d11fa523c5b188a9051e39c2b67cd8906c15b361478cc89587109c561538ba7162632b65c9b3073a2622b58d6b113915b1eaa9871906c6360c28795350b9a1ba40eb56b9936627f4a48c37f1b4d4d2638c9348a91304ec49d4ac389261dd468b801d00b6182420c86171586125c0018a19112a5244a44850f06c5522638b96c71a352b0e24b80030c2e106400e805b2d9652242c285890a1e2b0c01354898846007402d85cf0b9a52240a896b8ad971c5c2c387a32d8f5b1c28c96c9819a5ae2b63d4df0a2635c610183689a2f007402d8d171ae212cc9cf8d6d9ada0ada6b8c4271ae15ae69dc801a9ae3345c00e805b092612e40288059082e006cb1e83609a2f007402d8d7117b60d8c06a8d16ab930adc05482b0a693009c0cf95349ae3007402d8d7123e24d2420f80172b92) (ReplayFast.packedGroup 6 0x247c5aa88d10c6a0b72ba5c05b1f922cdc06686170d0a1824ba589feae9b2354491574baab62254ba588bd06c63a541c7920f0e6d5d2ea7f88fb16025d068959717871e0d8aad7d4d70811016e02d8a02a50b14fc29e87ee9ab30dbc6ac405b80b627fa16bc4e71471016e30f97412e2e56bc02d86170bee225430482d70e6a4a1467d574980e6000a942d0412c3133ee2638a191472385252bc605056a1c542ed92c285af5d2450085d911f62c0447e8b2f0bee0b5c3548a570c0a193c0c581830886006c67d80031efe01348f14cfb8bb218140c586a90c9e110c00d81830ade1de4a7783dd14fa33ec0014a578cb217e490f950713650b5e2ec88fb160217dc3048ad319ca1dec1c783a907564a1452b86590c0a062c0c193670886006c00180cb092e0b5a942c56f0bee26dca6a83132e8a1764b1c860505c20b7c0c581830e2e0f749428002ae9323ec580912b140223ec58096c707560ea4aad860913fa295cba3c65d13f5295e47e8b2f120623943af86d7089e168452b847cae83016c4cf55afae2e016c30b85f7112a182430f899f2b5e5d02ba2c5f905615d063049740ae87014c15c55afae86280447d8b012b5e5a1c3bc89890d5223ec5318b0111fa21a4597829304265d1432c90490d121d7c06e972713fa1abc4ab89c505f614f486e8a6eae8b0a4c47d8a6311fa21a42ec86050ca2193c0c5818303d6110c1ae8a7d0006006c05d804d006a0acc03282e91e015d0e4cf973f2e831cdc4c482fb12ad28e62498a38ae7f556cad7c8fb160256bab8bc05b0c2e225430f9574ac734404b8b81a52c715cf61488970ae7703dc28e4aa596ca2cbc94e8ae10cb22a9216bc71b009a00d416b82b2ae4f124c02c972699f7032c28b486b90d624841aa877d03d633eab8bc16522015a861ba829106a95a5e1838311125521665698a51129221644b1537d8926150c51a4d7d946a24ea2fbc5f70039016e3048fc90cb217e402d90490d120334b509697117a58a444a851f0a9e0f7450c94e311fa2cbc9be8d7cad430334b0b9628ad2f3f2402d90490c3e27fc06686590c125a5cb14d4bb2c515a5e44a851f2e6e53fab14d1f12ad72b2c1b355498a3252ee3228366a58b0bc44c84d7d942e26f48b6897a80b7185c7e485f90bee17bc32c88950c12016c962861f2a92005c22d846708c258a4503895d2a0e285450689b904ce35f42b7956b297558a68f89511112a124c82084bd00ae145470a87350ade23ec58096c7140555aeab58518aa931a8c15b82b1002a089418b920106c2017416888f2a58b016c30b8fc90bf217bc304861f2a924b144ff5549aa921a8c00b845b08ce47c4b5094e4aa930894a069201076a06acb4b52c5912a5524351801708b6119c23096a11406556c962856f14523caa962ca032ab61464ab58a191cba4b1447d5549912a505411282e906c20e3c5018737160644aeaad8ad280b727fc7e485f72a92182430b861f00b60ecca0686a3002e119c22d91f12e2e11842b38895225615bc501955b2d8e3cac4908b552c525ce61838970a25747c41d985190a2a034c23b912aa23f0b9c170831d223d016e32c88951406016c4ff955b29fe23f4468836103d618d44fd55498c2e3f242fb861f0cb222543048a032ab65ce4351801708b6119c23091f12e2e27fc74a8f2b0ade1464ab58e950e6e3cac47e8b2f29aa536c7e39549293616844b6556b8f9e1734276956aae73280c02d940cae6f23f459797358ebe2802b99c40d082205341a056d3ada62852b96d39f17cd5706ae08a9aadf71afc13d8256a67b163c99e55dd86c61414899555d8d7a1c327e4c01d1f9255742ec86052daa2f64aee96fb2e4729ec79756fb8bb258ecb7d8f2eabbb176430c86e911ea1942aaeca0313fe187caee85f30bb6185c7e488950c125c8c5ec87d52aba000c15880d507f60d8aaaed55b2e420e3caae57238a8e1dd2aeec61f1f92007430295dd03025c2e53d8774abbb1814b6a88f52bb95b563ba818b14f5574eb84949d9b7e009a7e4d49d0bb2185c7e491392daa54bcae956d5a2725b527e4d49d0bb2185c7e48497201a11142898a7d040635c4328952f0d953f2600e8617293a3f242ec970b201a000c2218445040606043288a7500361b2ca97919eae170354b558a9b0a3a58eca978443088a006cb858026ae37475c101816b088a194412986caa93b280c30b88952e365cb4b9189ff0ade17ccaad8609293a3caab97c049157d5c8eaad972f2e455cc65d8877cae5f17cca4e955b0c121cdc47d8b010efa0e3cb90572dae360074302818303165ca2b95c4971db15ca6b928002ae4f4e7c25e572581aa4d52b8dc61f2e355c8e5068a13140e2afcb558a9b071e147c6ce877cae37185c304805b2e365c86b558abeae3f11642b6571d843a25c2b8dc6090c2e5c6c02dd55b112a016c4ff571bae265c6647a8360ae2f124c9cf84bd233612d2b8ac3dd2e1d5c4e00e8604ae23360c85d570f8ba610b42e8405b871e016caaec77d07665572b86c32928c95c2e09280fd0069426e35d909aae1354bc6cb43dd8a8a0f72b83c4450d72193ab72c3b52dc95c0e2a184b4adf30e143b156bd80020354028935503160adab59c24b05bd5aae06a8362a5fb006497e5419ac2e544202dce952b6e2d5402d535586c60d9c12682069f2b2ab400d4ed9957e)) (q (ReplayFast.packedGroup 6 0x4a47a957ab849a0d8a9a6d34d0a2d4c8e13d86bb2645317e28a8c5f0a315ea60f98360a7b316dc0a993d8af4f123cb8785cd022e13b40aa57a59b7a1aec74557a3876a1042bd0c00100b95e7e24984b4af3b07ec1b3579b81765692bccc36b06060fb2bcbc99b052225b2bcac6791786086c3b0579392ca404c4b35755af1e5d5211fc48d047d5e4629c86770ebd4f3e34193ceaf1f19e41bb8760af1b487c4d9578b8a6a2712bc3c5dd2e0e5e1abc4c0032f0f009c35d8e2aaf0b32fc4b85783933632fc4b6578185e225b2bbfc71f11d95df60bc81f904595da6199815308295d764cf883d13655d6601582b6ac530f74aa455e58886475aa91c0fd00354cc6b559331004d50669a584430ca94d2e9a5801a8027189400953cf84fe07ecaf24013802627fa795cd69000539f6489821919cf0e7cbae4c37834e0b7a009c05b002627ba044d39f1cf9004e61b80130112096e2a6867f0ee9022661b8013112a022434186f30dea36f49cf825b16223eec4cf80cd2c512c469cf84932e4e0164a8d425b89be175c07c907c8113022461b80130dc222543048b1112ae096c7dd8971133e0c1c39b88fb1602339a12dca0113c6007444a86092eb20b5c597893b0622136c39b8f2b11f624145aa86a9160222ec6a2877f071e1bb44cf96872b8a3f2c189851f229e39d4735825a99cf1dfc1c78ce6a497001c0e24ce78dc21bb2588c01d2e050226009856f0112535a370c6810886122c20b854b08d1096e5f380e521aa334ca9140898a8621dc3e593ce802730dc02d88950c1202244ab89ef138a004c33f801d2ed2492c4f18c9911f62c043bf838f28323eec376899e8027271436786091402096c226848b047e278c64c84d511fa23ec4828b551a8a2cbc58088bb24d61dec009877e84b728044e286cf0c12339c4d9825b1bb2278c47e88fb120a2d5426a8b2f160222ec6a2926b0ef61dfc33b80138cf20904009425b8f965df447d825b16222c0437b86e10efe4c8c5fe577d8c125862588c7cb091e23ec12d8b010b121614588877a99cf496467388fb133e2c04bbdc77f2ed70e3c37657698cfe110c245855108d15d9e221848b08d15d5681c8ef2ae731fec2d88bff911211fa413cdbd1f291bb61b18361019a5daa044cc370112492ca6b4089aece30dc44a860912ae2804376808929ad08f67c38ad3046a08f40e046ed8e6e5d54b9c40898ade096c4d9830d0111096e47d8b01091e08fc3e597710d521bb435c86bb15a6009c1c7814b082108fe340801d2ed102262ce860911fa2cbcbbc89c5246a241c3f288fb1602240c3f08b090b06132cb158a6d2eb6209c12d839f07e62b4c09f823f038602245ff562b938a14f4b1557798cf25dde1c08760aeeb15ec5258a6d0a760e0c3b1577388a61792bb8c48f0f965dbc3418aacaedf006c0a89714a3cb0ecc8f2976d86c25dae0fd801aaed31a04221854508d1490e48387e511fa2cbc1c192430ec55d9e02d89eeaecb29ec53a524b8a8e1efc9255763888611a2919c3872465004e0098a6d111a292c23f91350b615c0e24984df2e055d863048c9700395d7e1119290aebb48d48a14c37986e27eabadc5830996292c53697578a7e42ac3b14c37986e016c44a860912ae27bcbab975924e62804a0c8e0b0efe26cc4908b5524b15d6630488fd24b21cdc4d98311127653e4b0c575793de1824baa88fd24e62804a6b85470cf55066705838f2d9657141b0836301aa03345b0877514f615341119418aeab1cdc188893b2c324df4a6b54f58f9631560a98bca986f27ec02d94f5112a18244ab897113de315432c86671dea2714705897112ae0c1c4f78171186d3bd62a68774986f26cc39b88fb160223f45b28b632eaa30dc3bf83a11dea00fc1be82ac986f1cdc48387e511fa2c245b18779186e3bd426590ac986f15ec4f18547186d5d567958edd29ad5d4e08b975181e60552ba7d0d509ce3e12a7aca0100b653d2ba1c54310ed53d64fd889512ae25c4a7a89eeae8305c48ff573f965e52baadec8d115a14f3e2498b1d091e137c2a18877279e1bcc08b80f3003a055421a80a1096d52be4b889b313de0dfc6194859a87a0b8a31ac30d061e24a2202cb552d4d016e02d8a0281cb014486a405b8c3e17dc02d80e50d0a176430286170c6a225420288592257062cb914859a2d6547a202c685080903964ff80e500b644aca578858ab1706249f654af86260ac42fc96d490b30394895805b0bee182442c892116aa52bc59b85f90d365c9c15882e9062e433c39e54af8c2e101402d512b8c3e44aa9bfd37f12c9216631a861710b144ae30b863500b6182444a912b17b21f0ca57892116aa56f4ac58f4aab7b57847dd8c99133552be8958bd90f862254a8a95bd1f76310c4cd512b912a56dc47d8b0110b3571489540e593fe187c07244058eea2f642a387d481cb216430b863500b617dc44a860901ca2cdc2fc8405133e5cfc39b440585d25d0c73940e58eea22542a88a7b0a8e15340c58bd90c0a1f5438c85db056e0ac400182e9080a00ac116820b004a112428e856f01ca52bca7448598c2e18d430f88589f93353c4cf4859aab6225430494ff133e23ec58088588c6b185c02d85f7112a18247e486590d0a2cdc34d80cd2e825c9c1b381eb0c6a27faba5c0230b1231faba0c61f2e9518d6aad97411242) (q (ReplayFast.packedGroup 6 0x1c5438c85dd0886194c100926f226e4e4c899526f8f224ed428e423f80261adc2c387b3047e42fcb15977124dd58ae6de86830a925c540798516a4df1ecc35b85870f361cbc38a90bf0f4254bc328954f24de145aaa7ccd306be0f4a937c3dd0442123c38640138026280a5e1c0551f9104fe609800280b7041409f401380b627bc00989fe810f3dbc52a4013810e22545e180130cb225c449d83090c1249baaa4cf8528d151be26d84d91381021e0098bc3010e225430489710eea24ec28f854d190e27126dbd2ed092211bc3274c1383f64802009c01313fd2efe53d876b2cc9004e02d80130c52021c609946f112a18246db94d71d022efcb634db7a8de278c4fe833307be02043048db7098e139c39a89c529ae23f447d890516122e8445d84c52a9201943ba8a55029a553c6c34db7a8de278c199800b0c12535c740873511fa23ec4828b63174222ecbb084c500ca02dc0968db6aa93147c2a68a7b138a08342bb8d5b216616bc0738ffaa8df0ccc00585470f86054c276970f0b0a162468a946f004d304e60989fea51f139c25a5227873e39e27b4c1a103bd304e0098f692ab62f0c44a860913fa26cc4b889fb0606196c60987369ed33da44ff4fc989264a3a7b4cfc9010e004c7b487d50ee13da67e48bc3010e016c0098629112a18245a4814f0eea489c4d989712b8a267c181836b05221cdc24e88fd006e21a47b480fea90b015483e52278cb2053c00b84ed0016182406695490b0a162491382e924df297439b52279a2a009c1e286eca04f26cc18189709f93004c04385470faa3cea138c68d10f609c49bb865508e61b2a435c39706d60a444354bc393fe021c02d80130c5222543048fc9064e422491390270eea351c158865902da06145e1801b08ca33ea913c0871f92422402d80130c520c9c44a8609204e1dd432c8a550d1a2c4450c925f1785453e02680029b9f03346e7934aa04f0c9c81350898f86314a7e4c08700b6004c31488950c123f243ea8f3d2112387c4fe873511f62c04a6b906ca1130cb43b89027aada29ea7e4c08700b6004c31488950c123f2426f937d20fa5c0c02c801d082e489c35081852ec24fb454a89032a713f26043854700b6004c31488950c12409c86790892ab61cd447d8b010eea19646a38bc302da4fb47e494a5000203547e0508980b6225430480130c52021c81390cf0a8e489c3ba8659229e49bc30493ed211215bc93ec77505620adc0e9804d01ea000c28c85dd0c8a05aa8a7c547002e1dd400a80cd0dda4d2caa4824d1c81409e19684ed0016453c2a387750562061481381850036122421a52278a8e2d228a7c4ed065a014c0a78dd297530e3c1b04087810e280a1f1d385273d085e29f927c810f016c4f78087002627fc44a860913fa085c1f188af9d021cd21f1c8fd11f628045978b01174219b44f1897129ae1dec3bf875f1b66333426786af0a7248dc5374217810e0f8c009805b13fe18a444a8609064e085c39a8a191c3e212624997b500ae0b5cbd9939e842f016c009862907c60c9c304889513fe021c4fe88fd11f62cbc5808a010cda21244f182170efe1d7c1c785392eaa453c4cf8d6506c5212633697bd0ebe124c28f97b4842f28044f1893b0cda15ec26d873519ba23f448185a10a7214ec59788e50dbe1b5c3b08237042e29ba043c05b13de16741f1801300b627fc31488950c1213d44fe8a010cda021c4248971115e1cd439b9619036e131c26982e905e2124c2a1893b1312054c00580b700ea2ea4967891f12462cbc472875f0ec23334078948497531aa4aad969d2f86009a457c971140227f4336859d112a13d447e88fb165e2c045d0875f0ec2333494e92cf20da1dfc078899f0d5e0e3c6b48ba9127622bc24d88b1089a1bb25d4c33302a613b400580b9282602da424c89513fe182442487352c32134c24985432f6a24ea424c05b002618a41f18327112a27fc50089fd0cda021c30488fd11f62cbc5808ba10ebe1d84967877f01e21abc424893b115e5c0c00e84172ada1a9a457c4d3138a58ac11d81112f2a29ba424c32726fa054c276800b138a5b6c05b4087940227f42ce83df035e182427a856f010e1cd4b0c84c709a6150c49d81530a83173c2119702810f160c33688fd120623ec59788e516021d7c3b080f117521abc3fd8849115e489c24d85410022021a913c5830cda240c47288fb160223f4597875f0ec22ea435787fb11122c244e2962b2eb611f49134ba981e21b6436b8ad3042e47442278ba8a7d3125c9f457c38776068c13b82571b12077abe0c2f118513466101816a87c7004c02d89ff112a0f8c68c89eeaf7f19cc8a1c5390ebd346630489fd140226cc4f194d71a3219b447e88fb165e2c04bbc875f259e1dfc29c853b0d5e450abdec9fd13de28044e289e32956135466e4cf18bba05aa1f1c0130f9e016c4ff88950c120f8c67884df0a86124c9be907d096a01642118f6699e327f44f78a0112e233c44d943e38b3a004c02d89ff112a18244fe89ef140227144d997bd0a7a19b44e2961911fa240c47d8b09165e239458097790ec23de436b86df0d5e0f8cbad877eaf7b132c66e57bb81f20acabdcc92f126220f44a157b78a8a12242e640138026280abdac4e723cd5ece9c2801caf63063c0b1816128315ebe3ba86f30ee15eb66de97869ea7) (ReplayFast.packedGroup 6 0x1cd439b96652cfe56dab34c1cb11fa2d8c4f786092cd159fe70f82e9003a119402b93850d4944ce3979132aba32864ae88734ac87004c3d396431401599639086090e6a387c31282d72b6d590e00981cb0de600743d987210c12590c67d873511fa2d8cb2f56438e42182431295b711fa57744ce8e9912dd57765b193faaba323f45978a012b9f5674b0294ad2d5a198c90f89ab26f626baad9c9b513ca24f44c5957d82763312ab0c7b31bb31c843048dd8a6c31bcc00e87b30e42182467d8734a1ef26ec4d389790def0dac181823f85223ea20e5c0130d6e08fc0e586f30dee36f49b090f6a76b05442e95361802650049b0858f276a009c1e0879d0e2e1cbc20684112e6603cc0e9851b0c8a095aaa7c4932302546c86a53b581f64cd42085361a80242fc3d083c12c6256ca87bc01303961bcc87b8dbd019a43f435b8a85217e52ec28e534d87963caa87bc1cb0cfe196411f87210c121894adb88fd165e267c37a8a00904f1cbc97046f5ac1a1d8212dd5611a0d072e12d86f500261adc12d87b52802072c249801d104e294c013965b085a12d2683c49316a7145caa084bc904f004c3da8d070d6e50042a7939f104e1214b3f940125aa1e8212dd34d002608fc0e590f704b6573c2c885870b1e007431280272f0e0644249800316a657449b04b538d6e4ed4aab879c84b7004c87b8d070d6e072c11f87210c12096c3cd87a10e2a1cbca978651143e553c39b851f290509ae0608b5304d543de009823f0f66072c00e86252afa163c2c897870322573c01386e10926000c87b801b2ba3032c02784b701fe139c0ad50f783ea43daae7c5910b1e5a02abec1cb0dc24d34249801d00261adcabe851719a6550486a557d80261e9c11f934d0c4a147c30495cea90723f45979642a69b072c24980132afa4e7c53a96d114a61644bc441cb8c4a072a683c01700324d82588cae125ed17ee38c80d51a0e48020e5c23f002618242fd86f50d6e1ed4a0081cb2eb21ed49b086b728025e1c39087150e2e1cbc32894ff26ba0814b4488fb0f4209ec0018ba10ade161c8c08035143232ea0e5c6b70f6a500455684852f2a1c540e546f580261adc1dc92810e2a193c22186ec8bf708fc00986f529061c8411f86092b6e23f45978b650dea2c4400e80130d6e17ecbb3801b269a57743cd85872ba157763048013047e2c443d995dcaba32804ae89622ac87588c500534d8e2e57742c387b3091e4d32aeec7212b6e23f45b295cf2ba3527cb0245fb8a3e1c843048b110bf5573e74a9664a9071e9c53d8772962308fc37a80130d6e2c44ae880cd29065b6cae7858f2bba004cb6d95cf0b22163c3c8964306d15b6ebc383cd1ae1590e1008026a9071c5438b970721365dc2588c0130d6e2c44a41933d2bbb2ae43ce548380262c4435b9643002e110caf294830ca61c6493795dcac87004c588801b019a590c89995cf079a5e1ab21c7910dd9573e0099133157211145544b118d6e1c54b83864f1572116437646f58026311c00986f50d6e3d740c892fd16224ed499e879b0f3a1644aab8026a76b1adc00c87152e0e1944b0e954f276a009a588c0130dea4bf435b8f5d0322006487b81f516222a14ae7913296231adc38a87170f125c1c28b8cd3004d1bd635b85870f66123c3cd870d0e2a386a11fc23f0dea36f43418b108deb189437a5291802a5c9a37ac01d047e004c35b86e12e060b5c37f80150dea1ed4a008281155a055c24292d508211bfe588801a8deb004c11f801d0d6e3d7437a87030dfe1e6c99e92908e07039400146ff8dfe004c35b8f5d003a1c0c89b913325231644b3f470385ae004c8948003123a0d0ca2383cf2c851bd638a872f0ca2088c9e0423f80261c84304823f0e06196437986f71b7a1a0c50c873511fa2cbc37a9291064e5eec58f52918d6e5004b6d95c72e6a496c0c781632522195c222802707825beab9ad4012e6a5d663ce933d25a95cd638b82b701ea46043cb8516ab8f147cb9a46f58c4a182400996db047e1c0c3408dbd0dea1964ae3841f2eb25ece0069278aeb3014c3908a190e6a23f459782b314020ba4b329755af1a5812b45c41f08695996390873711fa2cbcb3255c78d021a0c6de80cd26962dd494882b1056e014c1a1470380261adcae387b528025e1c3128702a6c3520c9b0801aa8030f0c9dac5910f411c0e3818015031e4876b4580028e07571c00e93b52ece004c3da86b7104e1c0c24297552802006c35b87150ca258741119759243950063da94012f2b4b543ce575586521054206814725a9571e31289c52b8e5d52bacc4972eb25dc601385910a2d553e38b87970e5e553c28b57558c12004c11f96db2ea95d6ea55975caeab1c84a5585faab8f4ed40099755002e005406686ed269643f41e682032b8d574600e86b72906006c38a84432ec6574437f879caeab4ed400e9767003655f600986b71eba04fa9dac23f00265b6c35b93b525fa1ed4baa975b01f62c7cabe86510c9e140c3d0935d07865e1abadd2fd29064d842b6575587725bdc3d056db8f4e3cf2b15c03721654d8638a844326c14ed611f851f0c1258ac47e8b2f276a5996bae8a00aafb17740c79616a76b004c11f862525fa5ec49da961725fa1adca41856d0e2a122c693957cac571c846ec53b58c4a08fc97e97b100261adcb0b94830ada)))) (q (q (ReplayFast.packedGroup 6 0x5f143db81d703961824b0dc72113fa27bc4d9899f0cda586c90f472393e626744d88723130d5f1e08d8125016d5666acc92fb8ebe1d8c97d866d06de26dabe1c72f2f855f1650081cb03ae5ef46ec57c3aaa25ef647e8b2f2f5f27f44f796b70cda1d7ab2bd18713192a3e4fe8e17133d15062218a8e83af072c2a0869d003a5c0c50081cb0a82075cb2b86c90042096ca9f87210c12147c3af88af92262d54457565783961f5c2a0869d003a54fc249862900261824b2b83c30f461cbcaa888fd165e1d7c28f8be721aa12d408b84e71f0a0c9c20597a783aa0ac2aa8c7210e6a554439b565783961f5c2a0869d003a54fc0eb80130c12096c390851f0ebe009c48983c116aa1e8c39a87370e5e554667d8e1305e2595a2a0d55109be2c742a197a7022e1502bd3c54304b555465008013039618a40eb87d709261c84304955113fa27bc740899f0cda1cd447e8cdd165e147c94e8be70a2a25c422183272f6a1bfc6b2978984fa102ab9fc51f04b5554699a87d683af004c0e5955109061edcb9f81d70d3a0074a9f86290e421824bc48a00af2b120c23b5789aece1cd447e8b2f0ec226ccbb8c36f133d5d9e2639339219d5546b9f81cb03ae1c843049550aeb70a4c476573f8396075c34e801d00465cd43908d070a3e27f44f78a011d023372b9dc51f29e55cd62498543163a137caa084b683af008c0e580130d821114b9a81d72e7637dc353871914a65cfc3db92fcae7f004c0e587d70906239ab9dc01708ce317a0ebc1cb2e6a111400986c1004a193c32987190bba081452992fd0b86075ab9ac44500261b0401280230c52124c529851d0a86153c9cf954101ae1f5c47c800104fa1c543d1941707f606b415997350456077c218842b09755cd6249801d0ca612ec6c4843103bd5cce35f83c10f415c7e1e696d6ae0f1a4c34f80cd2e595b6e2ec9706ad535d6c4e25681822e009ab3ac411081a0ca46b285170a3a03ecb8f566d804e1044b3a840c8397185c0e55661887e006ab21c4590a394c1e28b93070a39553e4b4853512d953ce5f390d526f70484aa0420b8bb6082a899c5d92a5e4476328918d0c09440ea7c94429fd32a141e58f2b2dee5b42375c4450dd65cec5294be38cfe311a0e5c1cb13fd1bae6de9706880b0dbc5978869243e0d5432c8fe8839727bc5f18013080a1ed40e587210c1244742c38e0b22660ee43d086eb13f64d8488188fca267004c20287b5223a161c5e68be303961c8430482dd091e44cc9b0c735098e3d8c8675133891e18943da858711fa2d8c59791031402161c5e687210c1247fc5fd816d0a3e1734b8784ed07f239cc158871f27465b7216ec72105ba26845db898aa23b1014705872117c6182450c873511fa2d8c0e5966ca2071ed48818a00a0b70f0c0134be397c627ba601c72f22392f8e00984050f6a53cc00984050f6a1c84304862520b62f8c47e87350e6e590c7498bcd0b224ffa5f1c40500264d843da8be31805440eade86a90f41416e3128013080a1c84304905b11fa1cd439b8e1f05d221243da872129fe1cbc5e6911d267a164435f8026a0b7004c20287b517c6280400984050f6a2d8cbb08b2f26c22fec82d851f0b1e164401380130f6a0f0413d954f081a104473580a321a9416e5978bfb0a3e56f435494011a0d1bce1838c3e880b27bc9b08013080a4dec2c391330de65a0488181cb0e421824312905b0a3e5984b4496a917f55a2626589ccacc31c84b6d8734a6f71bccb4091030e42182450c873511fa2d8c9bd9360a2071bcc009910329e7161cba1510380261bcc5f1840522064d84b3085910c4a590ca7993ff87921cbc9ff5661a6c2004c3798be3080a440c31291332c8653cea7989eeac87124c70f8cfb2f6a015c00e9395273d53ce39086090e6a23f44828b6310325d8416b83431ce60acc93080372df54d860e589faa207004c37981cb0e42182431295b711fa59849b0905b0a3e590c8815133879244ca881c973136a440c50453618c4a5984a7981cb0c1228649b089faacc3004caeed3c514f61a5c6235561ae7e27eaa79c6090c4a1bcc5f181cb2bb91c061478fa88de7072c39080130c121e9c3d986f30e022864b30537ba9e62802380c0130f121e442c8858f09261c029b0ca010e421cd447e8b2f16c64dec390873511fa52b4b9946f3802610140e597350de655844fd89ef002623f43d38c0394022d8c3048c028de7189437494110de600743d987a70c124d8416b88fd120a0d0c7398b63103233ec15980372b665bec9309726a6f7198c8ff949b2dba4dec4b655dd93de280439095b72bba23f2b21c7212b6e23f459796432d114d264da837f26915d66b568a08ae6b004c3d38609080a1ba4a088a1f039627ec390873711fa2cbca578a00a8231cbca08573393ee26c4881896eae4f26c44f089872afa24e2b7dc9bb13d62644abe8942adb723f4b21cb2f2c855a264fb89b117e625bab21cbfb14011016b2184052d035ebc8c18a7aaccb527c4cf55d195621cbca43c023004a1af41e987a0880b590c0e580130c125744b32862520b6147c50087212b3a1014489505b891e161cb87948709da416c38b851701e65e9a82dd33d20b6005c0798c7eaccb004cae885872c865d0aae8c1cb0e421824b3295d0acff0f3c3ce566987a2009ab32ca0103961c8430486252cd2) (ReplayFast.packedGroup 6 0x17642fb8021085a17e482486890a92031c67f85190e2e125c322945b299a000a16ec0130422074c37f93570bee1c8430482dd0e2e1cbc89986590bf2412434485490a2e550407993b32e2a0adc39b87b706b944ce2ec86050c9e194422182232d060f7428b42dd802608440e985d903961bfc9ab85f70c121e6c3d187b7071e44cc16e8b6f0cb217e42a4937b0e36125ca7e85190c8a57da9bdc7212b6e23f44838b2f0fca1bd44d1894b12ca26541bf8f20a6af1b042229794a5ab1474a9d95f4a23b2c24b154de38d82378a67fc3dd26ae14525e8c63d0747031c28c435d91fa2cbc37a899e84230e8c0e5860906ba0842547c02f19fe147422c851686bb0d740e583a317a21b2401081d30bee341c2a58449151d2f460e586ff07460d740e98721002618240118473151e286439a88fd14022cbc2398025004617dc5e8911d14fa5adc88fc75f0cb218140c19606a23b147428a80f70a3e4bf400d80d71a5e0a1c233871b000218143c387952cea06325e8c7190be6147428a95410a3e0adcb034a8f8bee1c8430484931a0e14742a7954101ae12ec263873511fa2cbc500851f25aa17cc65196068dff187c0e943a394021bfc0e9861f06ba004c36186c10bb217dc0e58609223e1c5c39787870f2a2a3c47e8b2f004e0e8c302918d283e1954221911d0306062c001801b01a2013401a807117a20b5288ecb2f1d26505c88e511f8dfe074c30f835d00261b0c36085d90bee1c840e5860914321cd447e8b2f004e447c1d18605231a507c32a84430e36125c2838513000606040c1801b1d264deca0bd605154a553a9bdd6230786050c095840b01fe025c03d511f8bb20f443cf87d7173a125c703800309e6003421a92ed09221a1c22f860502be447a37fca010026074c2fb85d906ba1b04361861f039618240138b0f0e5e1e1c3ca8a8f11fa2cbc1d18605231a1954221941f26f6062c37f537b8926447428f8a252e9e2f9a88ed66d2c450e8e32c90490c7a1d7c063851f0a310d7650081cb06ba0e8c3048211ad6e0842457c5f305610d7600981d30396082c1d1861f0e42182450c873511fa0d7459785d90bee22bc99a87a30e2e447428f96050a2a145c221937b00425504b4186590bf24a7415b954ea6f710b482480c7004d44762ec875f0cb2193c328842d0c0a110c0fa81ff004223d4b41801b000601341598035065201f2457c7210c120e8c0e58a190e6a23f459781d3002617dc3eb90bf0f4244cc32c85f90ebe526c28f89710a2e4dec15b435d8bb2008c01284450cae193c0f5865920920d741c787a30e2e58c4529435d90d22cbc3af851f2c0a5bb428c829301760d72216c5d922390e8e00981cb0416074c2fb83a30fae1e843cd94f30e2a147c9b08d2f12262d54be643a3915e074c00981cb041617dc30483df0c3e4cd43d18715151e23f459783a31a0e4d8496a43a391fa2cbc30f84930bee10b44f192d5144a2f9c28a90d509ce031c0688f850746006c22d8dea87470a5c73988fb14c623f4597820d0c96062c29c853b0c0a19643b08389131224ec53682930746421a96ac51f0c964e7a547c72125a910b62499361144a2f9c2168a8ea6c3153c9cf90491e8a088c3284a8f818e4124bb18cd2915f074c00981cb0bee1c8430480231a0e147c2a7939f151e1e843cd82dd0e2a22bc3254a8f8026074c2fb80231a0e4e7c2a7851f0396082c39086090fae187c547891316aa4b5639a8cfb29fd2a3e0128a8f0f461c5470f864b8ebe196432586049c3f111447c4a8f87fe0b743af865903ae192e0c5960685bb4124899420b8e5e505c3d141d79e8a1814105822c83a7280400981cb03ae074c54786290e42182470f92d52c321aa4547860911fa2344325961b25f60b74361802702965c5413e841085bb54fc31782dca5f7095482d52d5951e1c8430480230d8211bc239869d2a7e0074bb3873511fa2cbc3af851f2e1e31940798c5e9c3f004c0e581d703a62a3c30487a11c3e586ca0092d49c3f004c0eb879b0e5e1c543d090bf0396074c54787210c12008c012848307a6387ca9f936111fa23ec597875f0a3e5c3c28b83f92a820accbbf4e1f94a61514be24a8f8a862c74b33970f022e5cd20e9c1d31401192e397879f04aa59a20e9c1cb00261824bde871703a64bacbe141d380265ef4397871503965f2c97d81d30d925544010973e83a7004cbde92fb0f2a072c38a872f2f96075c39086090d86009c0e987350e6e5f3470f82e9028e103a0e9c01303965ef438a872f2f964bec36180270f2a1c5c0eb862911fa2cbcb9d8a8f0a3e2f9c28a80d1018e045c221864b0006006c13e965303a6104a547ca8f064e5e9c206573b83965f2428f85150c7a007425a84c709ce4fac4fe89b3133e4de44c452fb8026072cbde87150e5e5f2c0eb86090f424cd439197cd11fa4bec5b195512ec25ceabe6c7210c121cdca9c82e91092287a97dc8fd165e182439197cd02422f9c28f92faaf9b23f4597802704b654bc28f86590ebd5f2e011825b0a3e152caa886c12f895546304869d2a7e1d7c00e891316aa5542be2c4451bed5ef60e587210c125f1450c97bd0e695f1600981cb03ae1e7c3cd82550c12124cbe292db004e0f0c09083d117ce147428f863d003a5544be4c8fd165e5d72be2c4930d8211cc28e85151aa63a0a0ebca010026)) (q (ReplayFast.packedGroup 6 0x1f94aa7951713f9075e0a2801317a21cdc0eb85171b1a072c0e9820928c6004c0eb851508e629a40a28bd10e6e1dc43c3878f2a9e17dc9d9873b0c12286432595a0885b255c65889fc83af072caa78013028a074c5e887370bee0824a3193b30c1229ec2a88a1903ae10b4ad0c99f2a7a23ec4b886ff8e423e220ebc1450aa229ec0e581d30412518c0098bd10e6e075c216c18b056e10bcaa0851c83af004c0a281cb03a62f4439b85f70412518c9d9873b2a9e29ec34d8a190c12533c47e8b6503ae18140b686ff133d075eaa78013028a072c5e887370bee082439d8a7b0d361cbc2f981d704aa094c21641d78516075a217c473089108260a2801303a62f4439b842f2a9e08226c6c775166e17e46c65551a5224f42104c5150a2e554438a93d1002e005406587750bf211240128003041245baaa8c71b0bde1dd2aa7c013028a2f4430f87369b1b03d415b4ce9a10e24f2457c9e5027624f22e4c1892c2910be0e5814500262f4439b873b0bee29ec34d861f19d210bc0c586050bb622bc15b834308630124001442f8026072c0a281d317a21cdc2fb861f19d229ec34d854d1432154c2a8873b0c1254f44cf84310e2a18140b6842e88630cf42fb80130f46516c24884311d063122218c0130f462a3c224851d2f66363409085c902b210c40594ce994f61a6c39d872f282e0a2c67481d6a76715346834737839618a40e986090e6e124c24b872114321cd447e93b32a763f0c390873511fa2d8c4ce89a3185a2682a9dc0032a3b0c549ed53b39432267c4b892058e423a6c39a47378396074c0a280130c121cdc3d583d714321dc43d583d70e42147c60d47378396074c39b94630c524ecc90285172a8251f412d927d05d24fac6c394cd81e605629d9c1cb03a61cdca31862900261cbc90285170a2a11cc96d95870d911cde0e581d3028a1c8400986090e6e4814b2e8517276633ec39a88fd2877267c7e1cfc311514cde4da82f7131549f64cf8721138a3f0c9d14a1f933626544be957d125d1cde0e581d3028a1c840098609240a59743b885170f5602ec93e93b30e3e287c39b899f28760dac9d189aa8e6f1c8450f95850e421cdc47e88690e3e4cda9d9c72f2766354c06b949b9a8e1dd2a2dc0232b4150ee39093a312d1505e3979415879e1e8a9d9c72f26f70f443d15205828a153428f81cb03a61c843048a19183546fe7c4897083a705140e581d30c52004c39d85d90d0a17dc302816d2256182439095b7133e10be4d988fd16ca10ba0e9c61f028a004c0e98bd18a8e48120e9c013028a074c36086c3237e4d5c013877517a22952085cfbd02154d5e24b8a7b0a0e1a34a9d8002a37f074c0a291bf0a2a18f43ba5337a66e0d5a93ed74f2f3d46fe00981d30d861b040a28a7b0d1a3cf43c391bf004d49e61c89086a37f1c6c32392d4908b0fb41f78231020621126ecc9851302258c796892c83a7051400981d303bb1eac79e41d3828a074c30481dd092e37648df877514aa000c0bd927ca37f376450c87750cb2267c390873511fa2d8c89982910bca25ba899c7211151376638c8a7b0a0e23e20eec013028a074c0e58dd903ba1cbc1d192790f4537660a28dd9120e1f9447e886916ca44cc4cf9337237e145c05d89712b4a26ca8dfca7b0d1a46fa99bd0b7133d44ce00981451bb2241c3f288fd03a61824397879b0f4644cc93cca53268544ce1c7886916ca147c53d876b226646fe4d989710522308c1b5979902da0d5412c9336a2671c84b5a4dd983a637620eec1dd0a2e294c28a877514aa190432280c70196000c0138b45833e54720eecf3d002629ec2a8876b030a00747ae8b450046124400182b7056201240ee9278968b06145a287a30e2a587470f8026968b555c1e946ff936610be6118970874729ec108c18527d9074e249854d0a2e096c28a80c70886295466941459402074c10881cb0dfe41040a280130746518c5a2835d22661c8430487350e6e131c86782e91ec6054c2178d14a267072c1d181450d5223f44fe88d113f63ed632e862e9f170c5c03c4b9388e629f428c818329f9192e38d842d8bb64c221d1c1d30422072c37f9041028a1c840098609133e0e8c85f87b708590e8e00981cb03a608440a286ff074617dc390860917261edc3d0879b28021c547c5851f07ba505432582e928753e2e28b970f2a820fe41594b938396074c10881450dfe2d16820899f0e421824216d6a711fa27f459789fb0cba5e321d1c5f70e4218244cf83a30e3242fc3db960d1d2a56dc47e8b2f154a10b21d1c609133e17dc39083a30e2a1cbca7f8e9311fa2a944b843a38e421e6c3d187b7071e5834adb88fd165e0e8c216c9731b4e25d21d1c291165e21a4b038f8b17250d763db8bcc85bb1edc8df41459402004c16e86c30422074c2ec86ff26ae17dc30481450e2e1cbc3c38795004e0e8c67f8605044e06040c5800301a2145c28f966d06b9051600982dd0d8608440e985d903961bfc9ab90410bee009c5ce849700060e8c302818302890e8e824863d0a920e8a0a2c49700061b0c35485d90e421824302816d231a06040af865507ba110c289801b028a5c543db878f1d2a56dc09588fd120603fc5b288e5006e46ac04c8b450b9e1c7c23c82a912ea251c7da896686bb1c84be494fe85bb004c10881d30dfe0d7416e8a0086bb) (q (ReplayFast.packedGroup 6 0x8caa082ce909305144248283066a4a54965c0fb08294a566de856d16cf117c3884849828a2bdc6a5951f028a2ba419587170eb24bac278800d04b615b4245843684b703f41594145828a096c424849307ae15343a484b917ce12d407a801d14aa5b12424c14516ce212412d908f8f4a2f625b3c14504b621243d28c53028a189c12d81451092297c3d28edf04aa4dc494a8b671a123cee1e981211e761e9452f876d0c7a14627b2d51716d32da4a4f4b679092096c0a287a51dbe4dc452f908f252a37cc84692db08e6317c39585512cda3a0c1c786a929e23d945b3897127ca26ca7b2c99d129625944ca8f1513412d9e12d81451092297c35487a5211e4dc494a8df3211a3b7c1c794f12596255c4b889e3136624ec5b382911ec95d3e4b7865b12e559b66a991acaa1325bc4a38d5112cd53c6a8489c8a52b4dc4424825b028a1e9476f8a5f0e5638147b78f3d07864b6c239846f18be29ec11492950e9e0cdc0068bdb08694a563aa841509e2055a8d6c497085e1472847c25b028a21243d283f11e7a297c76f92db08e6317c81d85f31876342262fc7a51dbe1db46a38c5ea07729ec115876e9093051430d884897d71054af5811b16dd21260a286271092051412d8deb2be121264248d4b028a096c6f5899f1406262414983a714063a84a774849828a189c4f78a03028a096c1f889fd133e21244d983191bd6255c21694d713f6556c32d8bea9bd71eec6294c5faa4e317a2f9ce050f7a0cac2f94d5984560ac25ebc7bb2075212618c8e050f7a17ce3b882b1045629ea216d35b07e2586438c84971672000c52a82b10566057c02991ac87e31ee45eb425b8be610b40a28a0126e227f44cf89ef0cda096c4b88deb2539096e5009371028a0fc412d89e3085a267c31389fd13de19b4395860912ae13945c089b31ab2487c35489190f361e8c3f2874b071e4f74424893a885b10b42f9c61b028910b69b88a0107e2267c0a2860913de096c4f185f3085a25c22f9ca0113de4dc44fe8a0307e217cc4fd955b2b7a247c62143f1828a186c1f84b6785da0bfc4c4963113650fc60a2862707e2051484781cf0e561ebc3cd82550d5228049b889fd13de19b44cf8b6712e20a443048957224a26ccb1882dd16a2009c66486c113f5423e5b3897107e228044cf937113fa0514b5b8cbf1bd7244c42a8627189327bc4b88957293e3844b1882ed13112d9e0a2861b028a189c500937113fa27bc33683f1028a1cac4cf860912ae31243d784eb0f362d9c3548d59136531261f88a0126e227f44f7866d028a267c30496b70ebe244c4628c4913f647fc0b68c3b13122d449854c49ad6e271450089e3099227f44f7866d133e1d7c4898893094600dc48c87e512ae1caca908989254a26cc3d88edf0f361ff636092fa87e30fc44b893711406267c0a28c4913de18743fe4c499402267c9b881450c1210b631389fd0cda4a7448988c51722255a1f8c1450c4e05144cf937113fa280c50083f113f6556c216865d0c12255c2758d59136602f4624442d940219744e289e324d624345808c4287e3051430d814526e2267c1f88989085a189c50089fd13de19b44ab966d252a26ca216c1450c36267c50183f113120e9c6a5937114025ebca78890c87e34dc40a28deb2e7e189c6a48a0126e227f40a28deb13de19b43968a03133e18244ab92c32cda26ccae2836f263e099c90f86a9122a246421688e50fca34441f88479211d5cfe50089c52f5e244c4868ba316025cee4f18a031a9253bc6ad922f871e48ba970c2ed060a24b2846c72b1dbe1e6c97083d114e1096e2a197030846423458e811704b55cd61768e10a48b36240fa887b248958060119600ae57119c3534d098e563b7c3cd945b25b52e061958d0894af2e044fc45f3a6e2124c0a285f3003a105c353822b1946000c2cb8745056117ce0a284e5092612d425d939f00a217cc3a295f9056117ce2499315097517be2f985ef14ad5c5624985432e1f138425a56b580fa00d26f5c5d90bee1cb418c871b2e8a125c6f556a7a8260acab3ac227056d40ee2758b6a989313ac3e4832b212a5edc38b976f20760ac4113840d082a57ac0a59541189159b627587c906564254bdb87152ede0ac4111822b044e194432a840d082a0954222814b004d2ce6396963915ce2ce4092965daa5e0f62b18c7b1179958ae396961906324fdcafa561b893e2de4bae56198e5a4b0a767c4ef1d9d57de3968b6b06324b0c27795f5892e0ac48d695a182be000a961c3190b2e4b0ca90554f96c64982727ce4f132d54ee01180170a8a10fc62f53718c420512642c4cb19093fae35b8d8da802009a658d46328012b3e176897691bf14549b8851c828b05144ff4737abea145a39ac9b9071e0e443d1872f131d17e656788de885b1c6428385411bed075e29a930483a70a4c1b7921f07223faa0a2c1450026072c5e887370bee075c38c81d314fa082453d86a90926286439d87210c121cd448188e50eea196430f842c84131a6c0c0860483a7075c2498719028a004c0e581d317a21cdc2fb90bf0412192c658972b166e17e46c682b70a32014c97697b299631c6485f864b0e2e1e8c24b873b2a760624a2d86050d32363463f464b94f61dac0c586048413004c0eb87170f460e3c24981cb028a2f4450c87370e761c843048735120e) (ReplayFast.packedGroup 6 0x1e9463b87531dbe297c68492db17b20cd419b846f001a1dc4b27843698ef0fc41ca4c4990a2527a424c83d22423f9a1fad2b5031207a40f2827703590e560a2839507ea0cac42487c918912126500814510920e541fa8c771ca2408c39692bb255b0cac39689c52bea2e74aad89e30eae131c29a92aca04739444e297c313c539460a2839507ea0cac6338a0298ef0514424839507ea0cac57493710e2a096c34f856d08c617fa633c72b0f621d4a1faca0110920fd439692bb12e2267c1ca814507ea2bdc3e489c52d6e24ec59accbf0ffb2de460343f5872a21247288a0107ea2d443fe899f12e2051478189c50f921c7c63396c1166a408c78e4c679e0631da3fec3f5028a3c0c3e4872b039e1e6c3a983f905d21ff44cf871f25b625c42378c6706ea271444b893a87eb267c0a28f0307ea280c38f89c512e22624811c93b06ea0e9c593c03d05de2c9a728ca0120463942be1c4c90a6a15dc64696869ca31c7c4cf8b511ca14cbe5288984a0470e540a2872b0f621d4c38f897120460dd44cf5023866e0ba44e29023127539464f18a0313123a845dc4cef8f8e458414184210e2131de4e7897b13265f0c4a24395872a2802202c4ef2fb10e561ca814518ee101439683192f663decafa87572ece16fc28b4405933e26cc424839518ee5f749978d492fc61764b068a031ca226244fe895705264a9443f887d080a2c04677560d865e359a997d7dd028a4cba918c4ef06621d6263bcc77133d3e462668893180131de4d9960d2fbe35240a28849072a31dc7c897e312e21cb42ec8f7b246218b419193e90e3548c614889cf2fae25127bdc72d09de48c263bcf912fbe0e5442497e5133e26cc6a481452c1a176438f89c512e2280c4c48c772b8a18b4175893b1ef60864277833900ca215465382a702da00dc30080b3029e4122bf2c99f13663e44bef97e39a925f8650189fb13fa556c32e931eafbf5f741ca57518ba65d4428c57dd828a5f6e3d7872b22c93e461ca81450f8a3e446a497db1d7e267c4e289b312e2280c63b893aafb73e446a4871f133e26cc4b88a0313120e44bb7c2eb2edd5f6619c875898ef0e5c63b561b91de0bd4495532f8f8a13ac24787510eb217542e68715265e053c1ee8ad90d3e089c3884f91828a0fd62758d34872b586c500439386d60a44264813b007a0c0474e8bf11f220e541c98b6510fe0fd452582651e61586e4e296b713c61324b0d57d78602408abead4b12fa7463432a57d186721d4a793c9c11356273c4b48933072e3c9c7858b72af9f0cc475457cd81fe5f2e08d815aaf7b49e449b569586723aa29f2cb5724f121264248a00a4e31f14275875927ca4cba7bdc29305d649c2424c8492d2a3decbde4f038f9213bc78157c385260dd41779022af7b1f240a284eb2f7a1d646a48a0306560cd4aba57bd8f9213ac3ac8337066a00340e790c12caa10e2b4ac9ef2d2a267abd9c72d06321d4ab4acf7b10920514275969513fa26ccbd9872d24615ece336921f12262d44bd3c98905262002bcac5c308755dfe38b85150a2e2fa4a3e84eb001635ec2e5843cad2b212427589c51ef605144fe89b3127619b41b787611226243442a8861160249e478e89892d2a1ebc6a48a032b8a3394aad8c7712e20c6458395f52c3131de1b7829118ed5a563ac8b6b0646527a93cc29305ea49e2b18cbe908653dee424931110921f140a28f7b0e5a45927bdc99f16a221247bd82e9028a26cc4c48391052613ac81e908712764f963e2848f179602ac21d532f8f8a123c2ea85cd01f60f740aa802300424cbc979c7110e1e1a0c3664f7b909205143e28c4989d61d62477c2eb05de24c2424ca01109223bcb1892f31ef60ba41958335066e267c98596b7133e5dfc70b891310aa3122985c9c312d22724708894e9ef72124477872b0f6205143a948ef94024bcc7bd88ef06320cc44cf89e313665ebc49d898912321f9497a48ef93de278c7bd92f3138a267c4fe89b30cda0dbc95b88ee9ef74bcc7bd82e9133e27f44f7897125f6384419c8956a5f7267c4e289e3136625c49f2893a9ef7278c424872b028a267c4e289b312e20a447bd8d6f12754bce424872b0f5a2b3476f933d25f6280442487ad0e5605143a98bad25e60c645a8899f13de5adc4fd89890cc64c2a979c8490f5a3b7c395933d028a1d4c5d695cf12265a544498b51064a4bcab4ad3430e3e3eda424c9e31092267c4fe8a01138a27bcbd7866d122624345d18b012d2a25c4148973b9a92075ab4aca032e765a52bbfc71f12ea263449f962f06ea0bbc01e8a36aedf200410c52718432218461c4c77860200f45b3cf41043121264248d492d6e2d9a424c84926e249c419a831f18ed49c64f188491a9205143e38759098e4dc44cf8a0114065adc4b8951f29ae0a4414188a924d2247c93853718f8e0514574832b0e2e1d6428b93712ecf0accbb1c02b01ea01729b8c2b3014a5504090840e9093352442487c726e159b619c8756aa2f2a9c15953e585223dea9b8c51f16cd45265bc91489093147c4248d4916cd4bae4cb899b132a4b2e497857721052d9e4cf8a011406535c73789b29093051457b8d4b10920cac19a951e90930514424828316ce4b2c2b64b6788ce2d9a424c14515ee352ca8f81450ea61c5c424825b0ada119c22c845f0a3a1c1c38882490d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x17be2f885ee8c97192caa844a78e42129aa05d40b1c092c8e3908b22ac9f34e43b848d98f862362595c3011655592ea9996c0a9871c8474b4b9380462e4a6e7cdcf003552563bb9494a66303549984e319c62530ab18c4e72ca14f0e39793c2a513183c944421789b2085ab0dc7772dd14eee6f1969295e3524c5784e1d8bb2387206dd3bb01b54de617b9378a7231cbc9c851c78c1a471a8f5c72523d53fde3908ff69f8f1c847e345bf8b7e5e529ecc5bb27b132163908c84ab6f1c84adb55f9876a5b9aa9cc7212a7153fe39094feab0f0084ac3449d8e421272aebc4072cd5129e26584a6ab571c84aa5545d8e4256aa9d1c12128b9474e32291d2a6471c849d152298e4248a25c4c537171146c626491b09ee70c7c7b9522d8e5248b2850c721214137563908dd480730a5c01c47dd8e421f725fcc72117f116f62de9322a6c317649b046eb8b1e1baa325c64b17b157461da96eaab5f12ccb624d1d8e423472a94c1292a5155c638c964aaa1b1c84aeb514b89ae452a854c52121514a9e14892a6a9e31c9c9b44c39851e30e28dcc721237133763908cdca2e71c948b944f78e4213da643c721190d31be3908c6ea90b138ca4254478a9e2f0aa1ac0152f494fbe39097c085bb163416e53e9ada22a6a9d6c6972ae14e3e3979446980b1c84602537f892a4eb293ac72f24e94dae233938ea583125496041b78e4206da986c49326d54966247930c9e031c9c780485b8e42216a8c2c72124b1100620091849f9b1c847e64e658bba399264cc7211931320e3908c8294831c8452052d387be586a965c7b52e6508262ed8208a5771534bcf4a2f852e28ba922c72d27dd47d63bb8d489b6f0ccc9694cc1807e14dc8594c778d0a20e262fc57917d304cc2d743a38f4e5744397934322810e5633e96da851b3edcb11402f872a37ac0178c77072a05146db8bbf07460cc41468a7b05660ac402495f887470e540178db717d2317c9ad83a3133e524c6a48cc126fe53ba216c98912422e8ca1a43a3872a00bc62f83192bea10b41d18eb7aece145a6dbcc5f072a00bc63b8d49028a36dc138951e9b6f2fa41ca802f26b631dc6db899f138a278c4d98971072624ea6dbd4f113452fa662f8a02977f1764342912b0c0109c619c84f10eae1c5413886850c02061cb914271867213c43ab872d0e2a002c6c9935b051a15442a98a7b0ed609c4bbe8db7248a10f45f48654805f00bc0a28bbf19c71cb49654c8bae9247625dfcc5f1a920e545df87bd18ee280caad91f5133d0a3627887570e2e14549769630805f0a346458395177e1eec63b814519c63adc017899e9d6f1cb418c95f50a2e145438d976325da0ad40c485f5239100be5df83950f7a1eec0178c5f1a924fa41cb95af1d6e259a017cce30e5a317c1468c8b072a2efc3dd87bd18ee4aec18c95f5256a145cbb18003056a00bc0c491d8a7d32faca774eff80d6356a6a7d493127e535477f428d851a322c671872d063257d428b871b2ec6177c0b182b499c70e545df87bb18be35243de8c7719c6353ca49899b134624bc4be89a10aee35cc6214d4f98ee317c1ca8bbf0f7a3524671955b0f76524c6a7937f92422e8ca6b9371a86a2622975c9ab126649e44c04ce3935225144de8993052640f493c428d98be0e545df87bb0f7a322c63b8d49051a4aecaad8ce30e5a0c8c9f485170a2a354c846801525f2035c09082e2a11b3c9c3ba4ce3a5761c7c8468ce29e4f116c3504c8b872a2efc3de8c7718be05146458f2726e24bac4cf5371866229ec39683a30eae0ac4159817f01324762975ca032ab635248facd4f2f4e2482793cc8b177e0e543b58a7b0f7631dc0a28f270316180438c90a705620adc006874d2ec61474811d2ed08753c9e6458bbf072a31dc62f85530a3e1eec3de8a032046267caad94931e4d408e39683192bea1c6c1598c8100b93c9e6a48d4f124a22ec4908ba310c23c9c4d797bd13093c9e2bb85af127604ec44d897e99172efc1ca876b14f61eec62f81452046322c9b895f099172efc1ca851f0f761ef463b8c5f1a92524c95d955b23ea4baca4992bb23ea3c9ca498c8aa577273ca8689a8a0474aec396814520464b2e1928d6ea0470e545df87bb0f7a31dc62f92cb18be0e545df87bb0f7a4aec396851f18ee05141918757098e408c6a48f272a1a556cb2791f592da24ac4b3937f0aee47d2b27c29113663a8467254f1936e0e5ca78550d928a25ec4de89ed0726284295dc395177e1ef463b8c5f25754dc619c81870c021c547544bbf98be0e540a28c53177e1cb4bd98753064657c2965cd4905192efe1ca8bbf0ee12faea868926977f0e5463b8c5f028a2fac5df8331207657243ac4bbf9a964aec5df951ea5771c7c6a58a032ab6267c846cea11a9d2fae1ca8c7718be2fac81d90a70be6523a5f5c51f18be31dc1ca8145211a56e45dfca7b1c0a08a41158335177e2fac0f0508d98be1c7c6a5949319c63c9c66088a911da247c44794ef0946251401e897aa047265c4cd899513524b2c4b24f3b8f721dba684c7b917b1338e4cb899b132a26a44978ce312f9317e1ca87a51a1242341ca87a51dbe297c684872b028a1d4c9f98c7725b611bc21b8bd914be11cc5ed8c5e9a130e543d28a5f1dbe0954684935b1e753f9e4fe8f65133d394678c8b570d8d34261ca81450e56) (ReplayFast.packedGroup 6 0x15dc8b987830dba31ac1cf86711cf1205e3068171238109c64f18a030aee35243998d37102e248462189fb04e224ec841884300d6147c03289891e3a316a40bc627035e132440b893b001613c496b4c5b8646316c17182510342452e00183c72b81210e264914b1086131262dc72d18b52caebf189fc84e3189cb738270810f27bc4b887690f4a1dbc04386592fc62cac4d94ca599023ff2595cca513c5205e449881710aa2caa652c9c50f4a1cac26497f3110222e447189fd13f64b644ab82ff04ce3c543068d11194a1ab423d837b06fa1dc4537851f18bd4b663d293351b26262449d92d92db60e3c2b78edeafeb097c36c57f389921e944628893102e21544fe89fb20f6255c5958e2f9b2624ea3b4c9712fc61da47178a008ed31da45004bef879a5fba3b4c72b2fc61ccc69b89c50ed22784a5689f309925fac5f789f0afd75facbf8cab92fde4d3601390fda69a035487e57ef81a635c4b8f4769afc627144f189b32d6e27f41bf866d2f4e1da2bf6c4f12cdb189cb3657eb8b1e44dc22286c115ae29f4abb851d25fa5cac1af86529c5f278c3e98a03138a27bc29a94d7136627f48418bf30cda24ec4898d931c5d5fa61478fb6afc70fc4bf157e7888a1ae4bf2cad700054b9639682e325ca0b9abf1c97114022714bf0c9e313665adcbd38bf2afbf1dfc1c78d68aedf0a3c1ce976eafbb18846b74ef18e5635d43d6933d27263bc2becc535051e4c128a8c28f13113bc63d68d7529d63b7a5e0c4eb0c361d622dbc02f0b1216142db832b0f92161c2b78027138a280c4c4968712422e8c88b893b02a61054123840e8b6f0cac3e4872d017a50f417085b722a2009a59cc99f005e161c6a4856f12e23bc4bec89b3140628041cb93170efe196449387e5178227f4bf085d91c4206244ab8b39254a26225e0d7d9136600bc2c38a030ade28046a493170cb216242c28bc0afb31eec5ec55f78f8a13ac2478759239a10ea7d9c4eb12013bc64b889b31de237ac5004ef193de00bc2c38a030b1216140138d490ade4c5c32c866d0cc627f44fd87c50d763eccafb8ef09a6f34dc4ff4ed785263b5abe8cb0920595ef60c49499a56a5262895c68522565c4c5df573f94f6145aa4cc1e903ca09140d6481382760bd493c881319894ab62818a7b0ed659da801c5d9200534de97d8d37005e15bc4f189c5133e25c42f98a01293235245018ef12d264ab4b9f56938f8e188457b4ef1933e26247789686a9331cac2c785910f62009ca4c96eb078226245a889fd0f3a0a4c361974703ad4ab639697cf0c364ab2a4cc7b10e560efcb789693004d4c4e989871e9a6f00bc2b792fb13c627144cf89b312e25264ab28d49140634dc8098921123e2e8c6ad806516763f0aa4cd7d113fa27144f184c912e226cc4cf802f0ade1cac2c78591004e5ef418c83cf1f325bc453e82530f3a1e94a558a012932244cbebc8932a2d5ef639584c912e22624ad697bd127628043d293f6afa326cc4cf89c513c60fc4bde8a00a8530f3ca144d8f865e363abe1c939130e56b644d886324f152661b79499107a56b43368b9d29595f065849516af7b14d441e97a792265e96449902cadd31cac1e796e8a933487ca4c875ead27094c3ce566ba852586297dcbf113fd3dfe19a86270eb1347e06580fe97832f040134bf1acd62fc42c38d490ade267c5018e99123e3dfc68f90891401347e4e28d492622267c1ba8a03052223b44868e99123e27f494e8763246640bc68f877ea03f1d443ac872d06753c7e2758f1e97831f14310848f17813ece13c96929a17218c3634bf1acd615bc4f189c5133e13241488bf11a16280c6a48e991002213c45b891f12262c547d9901f29563f2c500501fa6b6382c4fd8c4313f9342e5f8872b0b1e16443d8802707821e741248d0b16a20c7c2064d0b8b1e1644013872b17e21ec41e0879d0d8627ecb7589fd138a267c4f18d0b1f5e5e9c500962713dd2fc64cf856f13662fc45018d49203d477648f901297e326cc4cf89c50ade1cac2c78591004e08bcbd28b51079e5ba44fe8bf1064a47743d28df2a3bb278c5c48291099252ac500883d168e3f94489847b025a04cc449885514de128c78b84f1006e374c4ab4bf18e56267c4d9836b052227144f1829725f624ec500830102762fc43d28b6523ba21fc1ad57a58b22163c013872b133e26cc4e289e31f5e2804bd287a513fa0e4c49d8f71133e26cc1c9893b1f5e28043d28027052e27bcbd389fb104e26241c88d931ec95e9e1488cc91b26255abd2c72b138a5ba41c783cf13124b64b62893aa66b1cb48ee52dd87824b72685c7b10b22163c2b78d0b1ede39ac01387b10e560f043ce82490821342ea4982910f621cac685933512861e7453488a9186222744c884c5063e2e0a685c29106ea22a4389889d163613140328faf126e009c44d8d0b130a427c4a9579f866e13c48715795980e2512b99c9451136264ab75c72b07825ba63d686bf0f395b9e278800b0c4e3a1c2cc8127023a35eab6dcf6b20ed477631391dcada31ee431197d0ad8b18842788d34ad83118424856938c461c22b35c02f13fd594613e81871b6d3e0e3908f828fe31ac43f851cfa062473ab18c00b2c61169639085a49bcf196c6f353bb81a24eea70ec67d1c39036e00080daa38f0c348e34b278f76415a2f8c28f164d)) (q (ReplayFast.packedGroup 6 0xd9a90ac9c513c61f4c6a48d8f0e5a5adc90a9481940615dcb6c5215865e132490a4783838e07cc2ef878288af15dc22b4f8193c2279c4f28de712a51e0e3998d3700de071c001849701aa480438d93551f82088c3b787430561115eaad8782838f1ccc69b84571f02071c39590fd0f5a2eb499e93929f031774101962b29021ae401380d306cd071e3998d371f02000c2fd95650e6634dc0378f810e2a1c640e392c300065c2c6df85fa838f3e0438c806f08ae1ccc69b93cf000603540e3956504021474221934a838f1ccc69b806f08ae3e040e380032e161ccc69b806f08ae000c19793cf1c394a5644791b197424dc20e3c7190e2a1ccc69b8003038e0f14b3541c7a14e46c401380d50e32111428e846d2762188c19792010566190ca09870b038e2b9a8d8c3c700ee2cea7c0c06f08ae0fc40f987331a6e46c4b15971b0006125c06a970b1f021c6c01196d5009a0ac43a1874518260d8c14292952a515c6e3998d3700de115cb1591b1065e4f3c0018e1d2e1703541ed83629c3b36fc70e56d5892e4cc2b1ac04900e200d2b15c6bb04025202a91c9bd0276251222bc1f30e6634dc22b872b2a465faaab7c02715725fbaa91c7a51e79115e3998d3700de115c38a87190bba35d43e9800301aa363cb1585fb06c655946df83da9f035d7c9004d75827e29ec3ba868b1b9d115e0f987331a6e01bc22b82031aea1f4c7c0816b214e58ac0d5825106c13e063998d3700de07cc22b8d750fa6080c0bd817f2c565ec49a5972b08b62b5c721851901a643fc6b44d75840600041b094d906ce033452a90a52c765ec222bc7331a6e01bc8d884571aea0ac415b83312ec60d9c1b181fb04020f6c01180032a521b2c0268541003535d63998d371aea1ccc69b832f030a000c24b80d51582387489c8dbf0b312b06353972b1581387606a849714ea147422195230565115e79e845705621d0cac0445788ae35d60c7822b2c7636ea22bc18514f61dd43458a7d1b9d07ce3998d3700de115c39581f30c2a35d43d6933d1c3a3e042ed908fae3e009a7c0d48f25a21a4400d84490306009cb0b80cd0b22146270ec7ad0c2a34d442186b7084238720f9c4570e6634dc407908f0bb61ccc69b806f03e62afcb92801925fa47c47c08a9aa11f1ccc69b806f08ae203c0f9872b0e36125cac081830c36346263fc01718fd3466300860308ca429463fc0150d45203e395880e919317640c18d1888af1ccc69b806f03e631fc84786151192115c2ed8abf01aa5c941b1869303164bf4a9495572b81115ea47845703062b6400b9617019a4d2c1b181fd07b6008c224952688af523c22b8690a91f00540c58ad88d23006c066935488af1a4422b85fea5a31a446aa445788ae118cab75215af82247a464c7331a6e0c6439692b511920ac40c4818b23b245749aa48c986324ad48d8872d242a062446491d8a42b0c6495a8431242946c63969580a11f31fc3998d3700de07cc3e9908f23625834a4751b18fa60cc48d8508f8c365eca63fc7331a6e01bc2ec8c7f0c2a0e54421867d213618040c1818b0832006c0018497009a4cc263fc06f0e6634dcb0681f318fe423c8a5871713124da4376838f29ee278cb1a89ab1392273c4a789330aee4f74968887cac6b1324a5589b3140624ec2bb87e6a9ef0cc493753698bb21a1c22194b10a1a58d428e80d5201949be15882b30316014c00d51b18c3636428a5ca7d1739423e2ec818304065c6c3448d098d0e4d2a63fc5d906321cb47fe8b89a56a000a0f9cbd9211e2e246848c7f0ed6154c53d96d5214a0ac424b80d524021d2c1b181f31ec353dc3034c7f8eea2cdc34c869b019a4d2c1b18fc103fa0f6c094802318fd34265c48319256a0ac4b6a8b37019a3f025c4c5d92255021e302801d0c0101be04389c512e201bc84797e11401203e2ec90fd0fd20f34013858f0d82387c222879b0cae2b5c53e926e8fd343f412fd1372fde009a037c9e313661ccc69b8d49140601bc12f8a012d6e2fcc4868b0116e609049b4425f8d523424aad85d90d0a19440fd970a80df280c4f1806f14025adc6208baf17e501be5018d0913fa097c78e806f0ace17643428b9d1ffa4034283c5070ee9097e2bb8b890fd20e7414782eb1242248c49289271126215443088e511761f947b091b1221e29bc12f8bab1a6501be2bb8b8913123c74bf189fb188624844918925124e224c5d188e511761f946ad91b100ca203c8d3806f045e0e7c699851f17560ba4bf9914b05c52eae28f83f30b562eac3ba57f385d20bfc17281a112ad203e03492bd127501be69984c90ffe203c03784a4afc717643428b9d0ca25b9e1018a7ca6d315dc29a84c917e6420c489890d122e2e8c58088bb1ab62e9462f8810a5b319648e0c51f0ee9455e1cc825f07e5316e39682e096574af44c847e98aee4da20e2c7e90fde001c0b781c4919301cc55f48438c2a400a41fd33d004e205e2c88769879a1e7a138c3a1244d021e4b889ef010e26ca09bc537021304dc2d74087938a5f8c0438d490ed22cac4f1827112ae1834133817105fe280c2bb8b890992205c44088b92362210c3578c5b0bce230446488cb17422c5440c883f163607148e08007007a04248ab8f5aa383255c17f87e90fd61fec536813306f60d6a62dc6710da629bc09985b090872484471860d04ce) (q (ReplayFast.packedGroup 6 0x840128003033e05f4a9a581792fe445c49856b992e25ae44fd581580de37ac30d922f2d562afc001980f02fa31fc3018d83083242ec00d580f9a52000a917d729004e16149174fe38e5a3f8aa87c06f2a1e603c977981381aa5592977d2ef000560466b48b850005603e30d92bd1bd606acb55980b301b15b4376522f888a48bc2a497eb07b9602e55f980d301e10642fe980b0005603eb8c8602b01b5c64300580ba1761a8aa87d2bd0c3601bc275800b0672602c01096ab00fe543ac05d42d1b0606b2c04c4870b0a1c3c14083fd07ba174ac03c1eb04ad60161b18361019a0354baf90a4b0071dfc5d78760b0030b9cbffd15d06d15ff611590a4ae9726c4bb7896e9597034c54d974b0a2e2b2c38c8650aff726cc1bf8970aff335dc68057f794b20da2bf9c2470e1d296654d8a58afdf09ccbd154b5866a52d2bf5c5d903f6412432a57e38f763cf253cd76b14f217fabf0c33702a613bc059522f953640349178518afb3062c85257b18b2e000c06a96ab0a3a1114af45217aab61df2169c2d3242e0c948ae57af9566000abd5d13507dd5dae301822b0bfd5d3e1478970976b556c5da573b851e0bac0eb572981a65aac6b88002ae370ce46fe570b81a60f1c1b1562f87721e7a70bce172c5d5bae508866d13f15b5600b80150d4d5b3e23386a2ad635b3c6db56a992f2264414789791322250cb35c2ef192958e619a87c70c461d4a22bc7bd08ad58ae13c81a303cd589eb548a00abcb0334ab2d7ab06cd5206388870704920a12a35c66312e5452629a8963125a45245f9540b887610e422e8490a6d35ebc50052e7935624cc17a8980a42b187419797bc9fc70c8c83c4f9f935e279c4f589e5292225b2031c0fd00c53dce50489791376283c78a895e9de3059c1734ecb878a4b9a70ec92311ca27ec6fdc9fd12ae196c6a84dc785d60bcc4a34d9dae9e25d2614c2eb185133be4c3898b0cb62632648c3db06c128de2a98a7b166e371a461c2032c72475c3288c5b088a095436545f3845606521d8c24903cd07ce648877c83af28dc3b1406f80de1ccc69b81f30762075c70185f3077234ac41fd75f06c117ce0eb806f06560acc01b83b11c161f1c6a489c513c6280c50096b729ae132425188c316120e3c45b8f9e872b37ecbaf41d780de0ec43e387331a6e075c395883e83af07cc03783b11c160f7c3998d37068e35242f989c513c625c44f78a0313f62804b5b86630ebe075c489828f1126262478e83951ee60ecc76543958992356c1ca889d16123af22f9cd4907621b3c31585f3138a278c4b88a0313120a3c454885f113a247c6ad8c411b562dcc15f8dad0d6517ceb49806e87630ec4037832b056600dc0f985f3085b27144f184c913de27f450096b70cda128c5bc926a876307cc03787331a6e0ec4216872b0f620ee43cf8cb10f3a163c5349215101e27144f1953f16a225c450097d91311203e1dc87b108af502c3b8442d8762203c4f189c500de1ccc69b87bd0ee2381453d822928d60ec450184c90f7a1dc46a4857719de0cdca05838f085a115a677c4c90f7a1dc428f8d49081a10541c7812d0aee2dc422b43b180de1ccc69b83b10e560ee43f443b183e601bc9ad89e3138a28046a487331a6e0ec44b889ef13fa2624147866d2e7529fe1478ea08763278c1ef834705761cb41d9831f16ee1bb4032844d14060e5629a84c90aee356c44e8ba3165e22e44908d4524d61d8c2d78c4116e64e9489a8241076107ce03787331a6e07cc701832b0306062c53f87c72ba25ca40c58183072a000c70e802694ff01bc0f9832b14fe1cac3d88fe294ff01bcb1387331a6e07cc701818303160cac159880f0ada1bb400d86c5076e0ed407e8843004d230e29a85770efe2a042514843888a29fa0f9c7331a6e07cc7788842907f5bac41f484380de07ccb1387331a6e210c4f188c316a228044b88a0313f626241478ea11882350c7db87f0908718542ec8395108619f484d860119de23d4900802700060edc6b44cef8c2a33ba0f9c9c50e6634dc0378d9d03e61ec4658872b07721e743cf858f14d248545a8962713c625c44fe89fb14022624147865d03ad485618f92b09b3b07cc0379627101f278c4fe8a0313f62804b5b8d9d188507ce3998d37101e01bc3998d370ada35240f98971140626241478ea12ed652da2b6c56d242948be0669048a42b29f49b44783866e3aa22b6c6872bc90fc628e80cd0ad907ce2ec872d07660c7c7fe82e1038f360c001406f938a1e0c3998d371de207cc3c183f1038e48bc037878307e20c644f18a032d6e132490a4d2b8e561eb4695522f936627bc50189fb13122804b5b94d70cc64c9a90ad7c1113a247c6ad922f16e540ee89088f68f0727144f187331a6e01bc0e381f30f0640ec2649544a0771e943b787711a8e29ec81d8225240242923c1c1c703e601bc6a4878313c6271490a8a032a7e556c2bb877b123e248c59788e524d626ec4fb96b1141d1e0e3c1806f2aca520450155658002154c53d817f214952060f9878300de1ccc69b94d913c6071c4f780011a921dd432c8d47214a05b40bf816126960d842328461071e115c49088c50bce182421984f123911e0e6a481c703e601bc3998d370f0654fc4f187d3138a4854ab28a010a6a1d7c4868b012901559618c872d23b24fdc158915d2ebe) (ReplayFast.packedGroup 6 0x1242657ccaf0ef53d364dd839d13213cae4c386c712713bb64bd89930d8e251275bc0ab00192b7e56f89c89c8323142f6829f10013886bca89ce9b9307ec34186509ac73ddc4fc4bf181aa2fc454d4d199a261df2550c6ab1541332e0fb836698a729f45c64bf1ac86332a5e0d56526612a86317974d0ef901ee03d8aa0976b1ef43b84b3992de0a3c4c34adf8d56271a461ceed13d907663468774805f07640378587005e073c1e6872b0f5e1e6c83f8deb09d61d443aa861b0c422ae424186c10b9a175434e8549003a055405584348e8b0cc456f45f18a3a16fe06a97ae8b6f0ed4013440585ce0b4e0d28002859b1f14311840483b301bc39981d917e22ce42db897083b301bc0ec931100de07643e484eb1efe0b34701832b2ba2507c5e0841505665d7c0a9976306cd0b3603781d90f92314c27582cd076e0ed42df80270b0a120c2e685d52c06147c1ee81530eaa1c5416986592c7654fa169c2d312e116fe1da83b70f9213ac5e09319076a0edcb018483004d0b3603781d90f9216fc2c28589004e0b342f885fb0e8a57e22fdc7c909d63dfc781930e8be312242dd97ef2bca006a166c2cd00de16fc2c481d90f9213ac7bf84570b0a009c720869d0ea200749ec97a30b97090c1b045bf83b201bc3e484eb059a5aacbdb85bf0e2a0d8c1b080cd1b12006cb8880028b7f076403784eb0f92115cb5582cd1c8254fc05e89710eaa0cdc169807b0a3e358c2e6848325de009a284c46508690b4e4e28a0112761ff43af42cd80de07643e484eb1efe186c781800d059a16142c4843b0b7610441b08243004d0b3627587c90c361d4438a8f7f2f6e0d8c1b080cd11ea006ca068e2083b301bc27582cd0f8a188424787510e5a0b4cafb81d885a714242c4811b0ba9076603784eb059a18843e28759091e49c42c2858908760b4c31081d9004e1c3c2b6c24f06c1142687f97f307b50b4e80f80ab2dee3c7a166cd49059a0b4c28485cb071e15b42df8a0313de556c90b8e1d136516fe16685090b9615b40378deb0b7e31fc2f886a32fb2089490045f180de186c27585f08b7f186c46187190bb62afc06a9725031655947b0456d80de5f8c2b685bf0bf61a9c00a8c132ff917ee2a284432aa647c487f97e48b7f16fc2ee800301aa17ec565c5850b12559401345bfac7616fcb7394188b970b4c16685cb300917ce5da89b28b970b4c166806f09d6186c6f5980d0b961c544618acb0912106421e85f300192b2ea0686a2918718042ff81830316106434845f38c3601bc27594f70be312246e445cb8c365aac0378deb157e56040c18d188a130b4c166806f09d635245eb872d06325c2c48085cb071e0f14af4858509061424a9f85f114060c6490b891f165e1d7c28f82b1056657042e795a11e9a024c57345f1942e27dc50789bb12be379c504450980de161418c96192bea29f410182b106ce0acc0af850915ce024c2e745cb8e5a01bc275831912026012169c2cd00de13ac6a48627169e3f8c19787150e2e1d64b0687bb13122714169838f0b9617c450187171276485c2668921123e2e8cbe091170a3e15bc75b45f18b7e17c412a824704a209340f08657030a110c35345f187b61624069979d19fd16fea97963b07b60f742c48a7485a70b341b194d915690b366a4806f05a60e3c16688c30be2172c2f98deb0b7d17ce03782cd11863524bf189891402280c2f9897113665fa452645f3ae9626cc336976f12e917c616682d3071e01bc6f585f30be25fec79548c3859a0b4c1c7806f1a9237ac5008a032b7e15b62ec8acb0ada176446145f1939e26f44c9897b128a0dfc2f84acbaa5e579482448c387b6008c2c480d30d96230c344962891871624b1d83dd159517ce4e6899112f2250c36384cd10be2c24b3745cb89d6002c19c97c70b950b36169838f00de13ac6a483c7078a3f8c6f58f73004e16142df83c7078a009c396838f2f6211144618719092e29f4166900d040617cc0b54f7380de3dcc2758fe305a60f141e3861b001a009c241843a9ee701bc2758fe305a60f141e3838f1a924af476783250f76009c2c288c30b7f280ca9f955b0b7e2802461c72d2f62111438c8a7d15ae230c35486591402280c2dfc77d123e248c59788e50ec226cc1bf950912e90b4e169806f1bd626246a48a030b7e3dccb6595bfa42e247c917cb2f2d713dce4dd897914fe2ed22dfc5bf04026042795c989138a24ecb6585f112e1172e27586270016101419c843b0b9634522dfc06f0b7e13ac61780270b0a120cb55800306c60d84ba981f707ba173a2dfc2d3245e35240378deb131216fc5008a032d963904a9f955b242e248449195db1002239414795089c835aac79545bf80de13ac313800b080a0ce42df87571c825dfa169d22f00de13ac7f195bf302a00346f582d31406556c169953f00de13ac7f192d70c123dcc4f742d380420094396820106d20354169960eb02b1cb419282e330173e64ba44f739ee626cc4fe8971224a255aadfc4eb1fc61cb4adf970b2d5601e4a87d50f05cd56fe2758fe30e5a0c94170950f9b06069a917c06f09d6186ca879815001a407c917843b0b8616e4977ca9b25dd48bec0a950f00de37ac30d922f2b7e06acb55980aab7f5aacb85872d09d65ebc03c92e52b7e5d4c284850f0906173a917d22f00dd6056c0a9813157e)))) (q (q (ReplayFast.packedGroup 6 0x4d22a73c0d3260d4f9650389f50cc6284a97cc9f72abe59e297ac37f0939423e4c78a1312ee371c68b90e0962328344f989751056256a541c9e912da20ac4a949119232215454187e51622265242bc91110ae41ea752c8df08924c1c00b92f89c230adc11183668bf331ac2fc91da9a070e449f293dc96af124c06a971f00fa2a6c126c4af006901ee1e680d300f5073e6818d1481732d5c12687ad0f4a1ebc0e7872b0926139492295531d4a423c96180b905d20c943a593f32816294c89b84450a3e0e3ca7392f50b1e147405d8e10a5eb26ec4af89f7134e25e4133817106d60a449fa4e1192e24bd44ca89b11c22253297ac37f0ec6243448c88670fca54641f7899b027624ba8abc4e5087102e612687a50e561ebc3d68b572aa6124c9228ea52586165c84784e5039e1d5c97a85910f22340c05c95e5003a000c7fe86410e7e147ca738a010c12455cafa91ed136157d600e865906fe45b44898919118a1f94bb089e12ab224e447b8954abcb12eca26802905c502e6aed842b0006012c05c55db892656fe25d95898096000aaa9c4e51202186ca5ac41b25ef4fcc21c4ea596ae4914272824d0f5a1e940e7849325ee0c9418c8ea5296a56bc25c851f1402581ca128912a96b1cac1e4957b0bbe51160b4816730014e4e8ae82e6a5ef09343d687a50d3a2d5c92284e5039e1cac2498757003a12d497a87912dee3a9497b8a009d4b1cac65284e509263a94a2652f789ca1d5c92284930d3a007425a851f2b3a267c489885507c6527a97ac145282255ec9588167224d455e8f6896ea11f0f2487e8597226e423a7d1c2ff12513d967cc80029d4b2d5c39584930e363204752816700053a9618c872b15ce3a941704b57849a1e945ab8a00993b0dfcb9d4b5796ae09343d687af09263274272861b0836383c97a858f157e035428e92ed08653a8e274971a993b073c4d98b57049a1eb43d287af039e1cac2498c9d21fa165cb8f80271c83124c7b24c9d89ca54fc64e83e32cda27bc4fe89712d723a8c4ab4c9d8926327434e953f09ca2d447d1944d003a1d5c174898913de25c4b5c837f051e244c72090e09f4f00dc28f84b89f4754fc7f38e3313fa24ec4f1898913de255c09d82670c1a296c43f88e106b6455c6138fa30dbe0e0473c4f658b1e2e362228b8c9a07056407c80fb09712d5e5ab92f7028a1cac2748757067209340e787ad07c6340c7b289b29d8317647074b57849a1e9450081cf136609343d78b5713c5340e27292f7028a09343d687af039e1cac249900708364bd4707854b0976008ca2d85d9157e55048d687a296af09343d792f7028a1cac272875705d2340c7f38b571f4e267a5abcb511d821c7c5ab4d03849a1eb43d281cf1a050ec60138a6907612d5e4be892f12ca01ac09d8b56a5ef09343d687a50f5e073c395858f25ee13a41f18a01288a26dc4ca897f12ce59b44a682ed1c224e4c4d8544587c613a4b368f652727186c97a4f6593fa267c4c483911ec928e602584ba87c713a424991e700ae0cc41f184e9066228e400e8756a5ef073c12687af0f4a15bc4d992f7134e27ac4c8894309a256b297bc99f1d83278c49d8ec113114bd624984e5200e106c2a5926d892210ca8fcc06b16ad037e06f92789fcf13945a74ec1a7ca4bd2681ca01136627f449d8957133e26249f292a495071c7c489891910aa1f9493692f6849b1cac860824c91e7269c4dd89eb1322250c7288978902f124c28284af2c1117c62f88995254e259a2f8c8f30e3e244c48c88550fca47e497b424d8e5617c41268827102e1e7c89b9392902f1cac41383d1102e29c43cd481787a22a0a126c72b0be209343f490fd102e336c541879a99b71b0455c424d8e5609342708587028a1d42126c5f10e56336c39581cf049a4f9c1c78a671fcd09362f8872b19b609348e68ec10019336e3cf879d226e1644a5f424d892617c4395859727ce073ca2d84e50ea205142c8879907a60934ac9939f0a96140c2488653086a2e6e1158b9a95db52d44d948f38dea45b44b245f1839e1cac2498cdb004a163c99e8edf0f3611cc28a851d273e23cc2f8835f0e36340c8a28aed212713a48494aed9f0a13945765145865e55b2681c3d70d3a0a2c681822c91e7336c2c7872b11e52d5e1638b572889336e8a293e719b554264f08939130e204c4ce54b59276278c4cf88131311509642a9664a28b124c2a197150b0e562266dc72b19b60f5c2748aed0eaa029c3a884931ee21a748a24aed8ea2124c7be84bb15da542266dc72b0926336c38d526d86fe0a9266dccdb07ae1cac8608493001a2afc34e84e52816451600e84351ec212d266dc72b19b63ff2860c4e50c4e1d4266dc72b19b52bb624987510bee12ea0e7c7b10e56073c2c7907f11e7051457641cf839e23cca1287b10e56009c96e8cdb9902299e30d8aec839f50943d8872b0926073c2c7907f2aa5073e53390c1039e4f9ca1292970f621cac01383c1296a1e74006824909ca502c9368cdaa1831ec41eb4a6794ce23ca0e7c54309c2161c0e790c1228923ce39588f2aaa71e6c23992fe99b7124c66d85f72a131a7400e4cdb897a12ec8bf8cdaa96b1ec41e094b49da31cac1df8ed0a84b1ec42c883c31dbd4c663dd8750a62350941595271932e25f488b892ea01b605c4d54f738cb217fca9f4f6188be) (q (ReplayFast.packedGroup 6 0x25d44d19737047d5cee5008971133e19749534701ae021c02b9bca0f12ea0dd44d15701ae76267a7b2c4930836435451284e71f0a3d9428d5103880a124c20d90d5144a139c7c2956515091c0688189730e02262a881d10312ea2634380ccc70e01440e88188fd2b8f2d044b882f11311440e5978b65305a369c663923f13213d96c1a8448970b124c202841b21aa28942738f850a36163c5c284488def25c44d986f7133d2e1634c87748f271dd4a4d86a0880b101405c89fe880b16442c78027017210143c683d70f2616442c78493143a2e147b28f392206146cab4c51f297a23f451d8e5d05d2411470a51039aa6000c38d81632ec253f27b2cb850172101450e878d07ae54fc67d8e5d11fa2cbcae38b85017210143c683d70b224a4416b82490f32163c86a80e5006e38fc8819832970b02e4202824f0f1a1e64ab483d7170a3a04c1e4b858a0a4e7c5c29700880b16442c780271eca02e4202854d0a0a147c249973700a200d4c2b8e5b208a0ba419694bd11fa2d0451d84cf28b152f6a9f94bcb0af1cbc1e7879d23c61f5ab9bc4050a9a54647b280b92a7e4e7c28f97372b5e000c0bf82b5143a0ba451d88fd297b2d8c597875f29795cde202854d1eca02e4a9f851f19f6287499cd7371cb93d96202854d2a7e1a742c7854b0922141428f85910172124c7b280272bca615c90284c71c2a012c99c807300693d962c8858f004e10142a6953f0d3a163c2a584910a3e02e4a8c8f6530af12b400e8a1d240a10ec70a94b300162c448f6971a9ecb147c7b28e15240b28749024f6589ce4ce439783cf0f3a1f5c18e8f64a40b54fc72e88fd165e1d7c4d3920512f14ce6c2b94b326726166a9f8e93162232d4b8d58578e3e54fcc2a800b087a18248cb58559d262d04c29c8fd165e1d7cb8d551987965462202c5910b1e101401358318c164662202c0b9092655a4bda840501ca014420b94690196006ca4d953f1c2a2874b92549ba72a1dd2202c4932ad25ed42c8858f017238fc202949b079e2df43eb9390a93760c420280b92a7e124cab497b51c2a526cad782b702da2874c28d20913dd526e20280b9092655a4bda8e153062164486a92912afe055c9769379078260dc193827729361e24209549b8782124c13b80032a0605a438d4405b0620f5c3c48405293651a2202c493017255a41eb8789143a1e44bda859130625cd40ad8e3f21aa55fc20297b525da00dc70a8297093661440d7983699df33bc32d89e7127e204c4db5851a7d6613e39e984d920a612e40c957cb093182c52e8a40b08f0ba474a8e9307820b8ac21c5ad13d52a0e2678a82b07f57bc72e583d943a610aa1fc4cf287d55a6c188721017260fc9bf8e152ad251a4c1e915d01725cd4c23872f079e0b8cac38344b08f5bdca4688fd11f62d8c5318f2b186a575650e85e49e57261caea8f2aaad302e49bf8e150002163c24990d52afe112422d87750bbe4afcc2196e7308a331cab48c0cb08b25d4305896eaad32cbcab4872106ea331cac258438e425532c20cb2f0de960fec188721017260ecad794691f92392c70a8d470eea60f650e954cb077163cc1a9831092660e686a84492afd60de31491c8b06b005c20b919ab06316442c79831004d60ce70a8a1d1cba241440c88fd0fae4e449f596fb2e4e49ccad9583187965aacc17c58f0b2260aac16c97312ea369c4bc44b78096139c25b519b892612d48cd90d4aafb278c9de89892afa26cac15d761000560a61e086c30f41609e824961c81133724044582593fa25c44cf95e313dd608e7ae8025088a000c329982180a23112c0fc5150a2e110c0638dbd19a52b1e38a8ac6b03b062c7a2581b8bb25daa720c6c1088a2b5c72058198926145c7c290d4a6f327f44cf93791311605e2a681d8b01b1f5cc0658158f563ad20e9c9b31402267c0e98988b023194c110870aa68340c48909340b01b27f44cf802726f2209c4c45805862e0b8ac00c7890a9a164424990fd2b82583abfeccbd13f95fee4d989fd12760dbc32e830f1ba93db64bb959f1eda37c2bf9c4930a9a145428b80cd2efe3ccabd8c3c92f615fa69cf851f2b3a523c0c597e58bb65f8e651800298d311e463457d9861e24eabe3d0271681480606a8bf1235a1474235870b04424802bdbc9fb17f627babd8d41106c61afc35e8abcaf5f1ed424985170f421af4b4090d5096a3e14054840e85570aac57055f9937626444bc89a707223c264f589bb2bf23c245e2546b96ca2cbc38f8a0116861bd43ae946aaf2b176c0c08600aeff2b243ba576f8e5e2acaa35ca2125f20a9ca3554afa95e27eabb0c02703fa2ae41b0574d865a359a9bcc9b326f22802ba5c9fb197b25c450082f119795cee4b883751401526e6a9949b1c955cd63d583d6ae4b3974a60c8fd16c65302b8fc9eb134e26ec78c8978ae3727dc4bc882b12bd5c460689306ae1726e40e9898eadef4fac5a056e7941e182c4fb56df937649e44c856798926145401280211bfe341ab21c79b07821f5ab1dc7a907ad2d0e5b28b2f2b3a2d0c4fb46f58dea26544ce894b25122592b14c9f5142625744d2898f2e6a25daa1fd43f133557e64d395a5137557de3ce96df0fad57d60288e10a693557c9a48bfb12e539c63b1899113ee25e47388d3cabcb0f2cb7b555384e6102aa8cd39f1577141455d534997f6) (ReplayFast.packedGroup 6 0x1e4a11fc42f030208fc325929109260514513871514f25dac9cf8514944f124c5598a27273e062cbf14a278926145c6f78d068c97192c21780b92a7e2874513851f19f64ce2541c0030bbe388a513c0b90c96060421782d7047e124c28a80e51a0e53cc97694630f421f5cc1b8327273a0ac2325c42f05ae0a5c0c0823f0172124c24d854d0a2e5cd49d990d701ca59e46b28cfb006e37bc38a872f0c964fac50e873d11fa241446888192e4e287cad98cef241218dc0b681eb2afa06bc8b780028e6b54244d8442f830202e4217841b144e281c50689f50cb61cd4a288913118a575239ac0b90302289c4d2897713d210bcad7823f0926153428b97350a2a3f2405d89b929be25041b587351ed9289e217841b030208fc05c8493144e2a0c28f8a1d1c621cbc1058ca528c6537c97f4e31a97a23f451d953f213e51048bc960695070604513842f083654fc390823f0172124c28a94df0416427c50e8e31287e5532513c42f08360604ad7823f0172124c2a685172e6a3df428a8fc9098e37fc8468023002a035c50e8d531cba1cbc47d94a3291a298c79589fd237227ea217c0b913fe08fc54181cd0a964e7c0c081452ed6176c24980030e2a02e42a6851f144e082ca31842f235a550446f80bb09763d941738e83224d3d96263838f077e3c24b03891316aa4dd45a08975060626da784cf0912f13a0e38a879f23f61f5a513c23f150607349cf8181028a5dac2ed84930006153405c8a270a3a4c1c97684330046139c25796b4944f5dac2ed87150a3e00ac25d84c709ce359451381870c0e08a47418f6505d2288420a878f08153d9638f87211d713a0e3cd87a30fae0fec1e081ad03c1289e7498a2716812a0e05c8a83140e47142a6818128a2245446a953f047e3a0c8d2820a9d0702e45418977238a15340c09451121a2694a4b8f88950702e48e2854d0a3e060411f8a1d028a2a0c9768f6508652a0e8e2854d2a7e153c28f8181047e02e4249851d11be3a0c068802b240a3854a59963115053a0e2498181047e237c28e80b9143a47142a6851f25fe3a0ca31811704161e8494787d71eca1c04a264f65898e3d92947d53f30aa6164a5951c5847e073276cca1d307d37bea3181210f451c061998dee839b124c947981883031c040e696bd1db24e7c8d8818130553b6611f81cd0e02106cb5e84930a2a145c86a8ed9003206042244ed98d8a116c76c5111830647120e6c0b913fe1c0411f9111265a1a740e6939f0966591a0e6c4170172124c28a95792cb22964224847303ee05fc68d8361045a0ac438a83b9039a0a2a996c70122220a5c11f80b90926126c2a685172e6a1dd4bda96591aca08acbf9949b2782288c01b81af1c2a2874c2751118e020b5c9db869d22224e7c996800301aa57d2996d4cf03ee05fc1b0822d05620adc1dc828b265a12bc0ed8438a99f0f2cbd45111a76e1a7405c823f0e020b5c249851501ca4bb4a678019000610bc0fb817f1a360ac41168715306e07360e6965294b3296488854cf8926145c069851521aa0394362843f30554ede05c823f0e02287416b8493052e126c2a685172e6a1dd486b97f30a2a35949f58f27045633ec01b873d278224140d7984a8e031c049db84930e5e0f24b90871aa76f08fc380841b276e4e7c24995510976533c0c080d5009614749768433086a187c0065551847e1c0420d93b7273e2d5c0c094ce96af139c0008b568303009420d8493157e000cbb5818103ee5a62a67c23f09262fc48d8982a8e0302e438089fea76f124c28b8a9b019a466a8d8c3cd185d427e5048a0f13ee25e44c882f123713e7e47e8b2f2f6d39fe55e93069cf7291c72e4b8588f20bc47e347018e02147c2a680b9143a3a04a9f93388e03124c11f8517019a14549768a9b0172466cabc96591bfe537c0fb8025282228743808d1b0d3a54fc38a801d170a5c942638dd71c292e16a9f94ff22de23f40b68b630bda27ba380c0b90926145454d8517019a466ca6f8a1d28225cd4510877514761964a60440582760bd4662423f817227fc202841b017208fc28f939f0a9a1c0467d818b2fca062cbb586050c12196499c4701847e4e7c106854d0a3e16442c7856f01721c045c28e7f1c2a45fc013822f078209cc73d8b4105d2102a73dc8fd120a2cbc45d9607141e27ac73d89429ecb289c72e4e7f8e0202e411f854d0a3e101420d849309ce12ec0258abf1c1e182430f8a271cba28ec70983071cfd2e1638080b9047e15349cf851f080a16442c7856f170a38547b2909f0002009c3eb872f079e4edc3ce8a6904920b8498482e9030e2d0411688fd0cb22cbc3af8f9f2f72447e63789baa13f289cb7b4f6588362afcbb586090c3e533c47e8003165e447c5004b858e0208fc2a6851f080a106c24984e70976012c55f8b851c1e182430f95b711fa2cbc2678f9e970b106c27384bb00962afc70786090c3e533c513c8fd165e581c5004701847e16442c79519004d08fe202841b0ade124c51290d5144e139c11f929101ca38fc3808b852afe3d945be909f22072afc53c509f8c1239747d4d1b111f53d9655f92bf26f12e16202823f08360394c1747018836554211fc4050836435401b8493144a139c513858f170a2a1488186f71eca00a411f89731412268449e829106ea0c247d4423f8e021cbc84f98472e76))) (q (ReplayFast.packedGroup 6 0x1dd49bf815b1a3e29522f8c5910b1e009c0c0824d082e07fc2f885910b1e106c05c84930d86000c7158597224e427c353822904563e243c4879705625ed486b82b702ae104464f45f189263cf400187890b2d0d069dd961d2e5907fe126841b030207fc05c8cef0be107fe1a081ff0002093420b841b030202e4249854d0a2e5cd439b93e926fe032c6f68a550d864eec71887152829192e307895a868306042c78591004e43f4126841b01720d048d680b9049a106c1a081810b1e07fc2c880270d8643f420b944726fe006c28f85050a062f7c0fa96770e2a1964114822b2582287444a89ff00ca01cc38f864b0782095c0cb8a23187251042f28a951206245472e8e13253a4b1261cca3b11fa23ec5b18a630bca0b244c34a239346269c8f6899c8c971f5c511879d14760e3c47e88fb16c6298c2f282c7130d0d060c0858f03fe164401390fd049a02e42a6981526fe192c1a088950836287470a8c388c9702e44ff81ff0b1e164401380b90302093420d8a1d0a9a4dfc70a981521fa397447e8b652cca06040ff858f0b22009c2a691c5079e1cbc249958d0c96146a718c895143a385461c834193d225dc4d28941131e26e41c88e5083ff06040ff83410f1b124c72090f6868302e412681810f1a0d045f789ff1db2124c0c0824d0682000c893878d17de07fc05c8e309db3385420d8ed89e8b5414b964e31828a106c50e84e72816002c71843419e8a1e3405c824d0836287420b81810926225470a934d00061774013912727ae1b0c7c486510036055c114822b02d627fc61c967d16de0d042054f45849a139c05c841b0f1a07fc50e818109264d340a28f448f1b124c0ff854d2e6a145c12684170836060405c9205019a511c50e88951c2a1e344ff8c399cba23ec531893b12e226244d9899f00d630e2902d8170035427e2c8858f0bba009c3618bde9e8b502c001800b224e38c67a295ef29fd07fe12680b90302106c0ff8fe90be327fc50e8e81307d08fe4818a3a83ff02e40c0824d0b22163c2499815047e17c43c694bf0a9a124c71884b903fe2954b394e319c2a205e01b8aec83ff12c40ff478d8e5e583a0ffc02702b6000c0ff85dd0cae144407f45f18a9a06042c8858f288e29543b6878d2ce509360c080b90be2205c9cf854b049a0b5c7188051213e0514c0d939523fa48143609822a40b1244c1b51fd830a328a8d2d6df134d427e24990fd1c824cc2718c24d05ae06042f888170a964e7c05c84931c62051487b8491086612bcc0d8437306e000c0c285dd03f20ad40e8816a849b17c440b824d03024e7c8d281453036427a8e2c72f1ff9427e05c81810be2205c249909f1472153412691a5235b27fc50e8e15307d4696720956e9473139c51c509f830217c440b939f1c620514c0d88170926427ca2684c71c6202e42a68a1d307e27fa893c72f0b2d427e2f888170302152c24984e71c62427c87bc023088a4bfa84fc14524d93d16b148a0c9c630604677ce412fe109360c0854d0a964e7c05c8493004a008487e86c309220514105936119de38c477b871511f201f4285824d08653bdeb2187a29c630604012802121fa33bc0a281f50d8602e40018e2b045608a4c1b9503033e0f0419f81e099df051477b48178be206042498a530a2a145c22192ed102e4a44072801b144e2af400185dd02fe07e40a2916f02d610dc0e882b0944f008487e80d6902f07342f8c1810b1e16447188cef0a96140c24888170be2009c16b81810a06205c9cf96770456328c87b4817a73e153c2ec936120923d1436197d28be333bc89380b9144e163c677854b0922140c282939f0a3e38c42c88181092645fc54286c303ea59dc5ef86590e2a17740019837213e396c01a8817006e10ccafb838f078223cc2f8919b945e28844bb48178d86205c2ee8bdea24f06042738a850d862f7c2ee95da99df38c40c0849319de5ed494880e521aa55fc22192ed0036607487bc181017260dc54290d7800607d42ee96fca13f068c41392750fad3e2600b80150d4e59ca677ca851c62124c86a957f25da06042218a270b22163c05c86c31f121c543c4872f0f2e33bc84f804f304e006a84fd0d5006e124c25a84e72336000c07c8e2b0cb23a0c0068341086e103c30489ff0e3e12d42638e9321ee25c485092f513293a0e30f93e099df3e243cb872f0f1206043618e3109264354abf92ed006e12d427384c7144e16442c780b9306e3a0c677804f04ee510a7c4c18109262e747c4508d940225c4850899e9f1306043618e3109264354abf92ed006e12d427380b9144e16442c78a1d306e3a0c0148f651f1228344bb89a513ea284c4c7894105de19b49534f89896a131cc1f4f65879e513a795ccc7268e24aa741c493096a139c86a8f8523363a0c001442f8e3e28842178a1f23fa5bea741c015158238aa718c5910b1e4d340c04a27830202e4249854d2576435c26384e7047e55fc51392911691289e01b981519de1cbc5134cef8dee204e4f489a51372263c4098940944f1c6c325c6410ee910be4b6892b12c610144b3423fb0023cf20c0c4930302150c2c384df163a4104b1d85150d3a08fc6ff801d0046120c2e685cf08761edc0798155014241f211fd703030302e44ff80b9047e106c0c0842f143a105c3259569143a54fc24997b51c2a5c92325d5af0a9a) (q (ReplayFast.packedGroup 6 0x61caff8a012c46244448945f1884e35aa282c15909ce2f7a215c349031a152c0108025009e124c22492fe884f5bdc47e88fb165e298cbdc959d23490d3627388a486930634a67939e834b5bdc9d588fd165e39c20c6c1cd009f02e40c081cb0b1e16440d280270d7e013c79c818d00a2109c9cf834904ea4e543da8708869302e40c081a50b1e1644013804f0d7e3ce40c684270692579428f841b0ade517c1a685f0884f105ca3491f10e7e032c00d8275187239da1a6c1a5031a014405c8181009e106c2c78591004e1afc0e584932f6a4e7c13a93950e121e246408e22831b013c0c0858f0b2206940138493084e153c9cf8505096609d40c687b5078210442068035013639aa0c6c0b9030206942c78591004e013c21383492bca147c20d856f28be06342f8434988360d320c6c4270a9e414c0c0945f034a00042c78591004e57949cf8275009e12cc256851f08361afc2b780b90396124c44a85df238a0d24032871b0f121c3c23c84251a2a0ba40c68977134a284c4dc898f072234120c6ce81031a2d021a4c417003609d420d9195016658c4215842505d21c2c32c89ff27565c6c1a48a3a884f06042c78591034a009c027841728d2032c00d827503e2106c79c86bf0e7e108421396490e1d0d26c2088fc809f06940c083490c2e013c0728051273e4e541a0404f8172124c0d28349147238540c086170b1e164401386bf0ade517c027851f0a9e4e7caf2869f04ea181c3858709030e11e440987b5031a12de74a8b40831b23f44828b2f1176588cc21404f8302185c35f8001092607c486a804f2afe1a7c22486070032122ca07818c869306042c78591034a009c24984b70a9e4e7c13a83490f6a0f042088a391cd5204e4f48977134a2d1c509478d993e27fa1a4c1810b1e16440d28027096e579428f856f28be02e42498a391c2a0d341a444b78302163c2c881a5004e1afc05c849303e212dc3da827b0396368cc1c44b78b1e06942c8802703e212da39ac3cf0f1912de05c8493034a12dc70a818128be435401b8257069b1cbc65241f181aa0f2c1b141a58b22163c01381f1034a16442c780032ec256bc1a693d5273d17c670a8348869b163c2c880032ec256bc79c841b0302517c05c849328d25ed471f8d1f1c961cfca7e9043056610840bd965b068507c60f88a848683062c30341f1834a4a440c081f1157e1a7c7cd41f1834a4a442c882d702ae38fc05c8cfb0ade0604a2f81f10a3e4e7c13a81cb2bca0d343da8340869b0d2439783cf05c63d94174800d086e11e41a68b4113d2284c2d68ca92b390d3647e8905165e22ecace984286930d2406fc9a5142626e44c7894101be56721a4d6f711fa2cbcbdc959d223e27aa0f8c1a52522164416b8157030207c43da827b06830f0420841f1834a435401b92910b220b5c0ab8e3f017233ec0c0945f093607c412b8d1f0005095ea4b873510265bdc9f588fd11f6241459788d114c62064ad996fb143e198c619921f0c6e25fc498834d06922a4a0f8c037052e0f2c0f8872f05ce07fe125836083e327fcb7b93eb11fa241440c97272b665bec939860f2af9069654281ff083602e40c0945f0d7e000c1a0851f0a9e4e7c28284b304ea07c40d282570be21ed41e08e4903961c2432c89ff2756614ca7f45f1a0a617c470a833f144e2d0c42f88fd2dee26944dc8a23131d289e13a8625033e05e40f0425787965bd20d2c3cf034a095a1a0c1810d7e07fc79c84170836517c05c83410f6a09ec1e081cb0e1e1c2421086a5281a1cfa1a0c1ff28d202ec0018181083602e4a2f8a271c7e38541a08d1f19df33bc6b5c9a514264f94b854d1f8e5e0f3c6b54cefabf25bdc60ed56111f9289e0ff80031e72139c1a0873e8be3139c71d833d81664654005833c868316442c7976083ff2a142c78181092607fc30b8abf1c1e4b44bb584e7273e43547c28c1c83ff0604249983b0a9e4e7c13a81ff0f6a0f0420684111cd602b405184ba83ff124c0c0983b0172072c9cf945f144e27fc28f86bf193e0d041e781ff03e2000a1a0c895068217c264fd3ab2b6e2d0c47e4bef8642002cb154bdfac620cf4059434189ce0d0425d4a27aa3260ea511d27912811e367b296e08be3385438f8c172ded12c60f08d8904ad0d0601b8439001651ac9d588fd2b6d093659c92f883ff09e4b6441d1a11e26e20c0c1d10b0e2c7426f8181005641f20c0c181092607442c385430a2a110c820963b163a02ec52984df03fe2fbc00181170b2e449c2e887870f6e334c0e9c65903a507fe01380210d863e2451341d18302124c126841b082e07fc2f881d1096233bc0a2878d0682288c01180d11e8a145cb1a84ad281647f40064a23804e37b43609823273d0d06126841b082e07fc0e881810be212c43c680b90d860d0438a8ef68f1b30e435344b18002124c2a687371445074612681ff0be22f7c0c084170f1a124c0138bef00063d140a285dd03f205fc15882b702d645bc25881d128152f7e0c0841717be1e3420d8493004243f436180031c561a9c11594fd056e12cc28b4bdf8172124c2a697350eea5ed452a800300b2449c15b82b302f60d0a2f8c1ff049a105c0c080b90926163c2c885f100a2009c3618a2330ae2f7c9bf8e5b006a1444065801b1d1630e61158ca297bf4e7c28193951d15288e028854d302a) (ReplayFast.packedGroup 6 0x145c6b280d729e62a34245845b0e2210dc141800c81af0b5c0c087b5077220143d08411001a1bc421b40d180f6013c05c81810396124c06b939f031a106c259964701a21cbc95f93952cea037ca6f86bd0bbe237c9a18ef081bf1cbc0c08493282e1e8c38594d3090a009a068c07b01ae4e7c0c684b32c8e02e40c0945f0836147c06f804f00f6035c9cf818d0966591c05c818128be106c25681cb09260344a6f86bf0d7a147446f96811c324a0c1748a012fd2244c5aa89ff03a34eac51d40d180f6035c9cf818d096602e40c081cb01a212140e840d1809e01ec06b939f031a12ccb2380b90302072c249930704ae03449ea800284af124c75284b3273e153c0ac8027232a4e5413a84250e15063606b939f0a9e01ec05c81810396063434f8340831b01ec16b80d7273e013c05c81810396063439782570d7e1af401383d10f3e1bbc2198437095e00340c2961484af1cbc0c094170f460f440138ca5090a0b5c9cf8003085605fc21b84af2c2a00320c6c0b90302517c0c6807b05ae035c28f80df9c2a109c06f418d80f60b5c06b939f009e02e40c081cb28be5ec48d894cf04ae009c35e818c84af5c1c1a0418da99e009c242818d03a30adc9ca82270e15063670a851f006e12bc21e800d2ada09fc174870b0cb20634b7b8a0713d227d450989b91282263c5fd94210809063647e8905165e20643af96fa81af01ec02780b90302072c24985150a2e5ed40c6841b1bfe008c01281d12b5e12e421480d70e72354c1e98003257e058c15b40d7ab5e105c0c080b90e5e0b546ff80250046035c065800302f653f206bc01b01ae061413f800123dd074605c849300f65ed40278515031a3854a6f85171aca0a5c24d95792cb250440bf82b705624f0401b81d0831b124c03d97b5009e145c28a80b90302072ca2f80e5252212d486a84c7006e45740c686bf0d7a2af4a79910304ae1cbc146d2bf05ce059c2ef418d80f6435401b8493096a131c948804f0a2a5ed405c81810396517c0c694f30f461c543978a7904ad0636027941100f6435401b8493096a131c94885172f6a359428a8297017206040e5849b031a121421f843700360034ab681d1835e0ba44ff984d16810636249851701a62964013407b809e02e40c081cb28be124c03d841b082e063496587b5034b069428a851d273e0a045e780272d02534c20841a58f6a537c6ff8485179e1c1c14086a4831b01ec20d804f0302517c05c8493031a56bc0d294df0d7e1af428a851d11be5a0428f80270f1a28e4a69800303a20a3439781a105cd07460059194834b063403d841b01720604a2f804f034a147c0e8828d0e5e287c3d141d180f60694256854f0a3e0634ad7841b009e02e40c0945f092607443d194d302b20d24ad1800b0f190d26249945b1d4a14120e8c07b095a153c28f818d2b5e106c02780b90302072ca2f872f0f1a002c0e8824d890a10ea0e8c493260e3a9428281172329069603d818d0302517c20d80b9009e124c28b80bb034a38540e8872f0e720e3c1268349183a5f1a1a4c91113d109367848a1283a302e4027849300f6385428b80bb031a106c0c0945f19dd069603d818d2b5e3f220c6c07b009e0604249818d29be1afc35e8abd0a39063603d8417083602e40c0945f009e072ca08818d0a3e153c9cf84b3236207442828e15292e06941c7824d102625da0d2d411017246c49cf851f08360604a2f96ab06c6142c0d28027090a11da0d2c33f0006289c0d241d1a8220604249947d00fe3f5c900418d809e504403d841b01720604a2f81cb0926145428b8dff01a60334242889528fa063470a81d1071e09344f48977142626e44a0898f145e2292126d6f711fa23ec5978a63295e58fa0e8c493277106362738505087600dc0058a01031a25dc9f2898f051e07420c6ca21275628ec47e8b6316ca4fec126407b809e02e40c081cb28be0d2403d818d0f6a2f341a686bd1526147c9cf8281004e0f0c0e58b431c2a27fc5008b471e562d025a3c8fd120a2cbc45d875f2f0619643888db508212d0e0a384109527060424985172f5e0484683434d83021ed4a008d07273e0a045e78026831b0d2402780b90302072c249818d0a9e4e7c1a6869f2f2a181c113800314721af4242870a94735c44013434d869a063428f807b0302517c05c8e15112a28e44bb89a514263eacb1b4a39af8e23f4597959d1401287e1c78e15143e5f1c511c9e912ee269450989b9128258dc8908f18943f23f44838b2f0fca5ee4ace971e851b0604a2f80b90e3e3854a4b8427051a284a1a6c18d273e153c05c81810396124c1a6869f2f2a28e4001434d831a147c03d80b90302072ca2f834d0f1924464dc8d171eda250203dc349009e060403d87b507721e8439fc6bd0be346c4013407b8692013c05c8181039617c40c6854f2f621cfc48886bd00f6009a488c0b90302013c0c685f1069246c4488473f8302124c5ab873e92234e7c0e58027090a24448e441a593fe5bdc47e8b2f275606949a48a009223121413f870b044a58cc23b48a582760a3c8fc4813942626e44a090ed131d17c68d885f08e7f10ac5f845f1830202e40e5834909ce009c215c48508650d2605c818128be013c0e58493004a008435f92cb031a147c2a7939f0692505c2158a8f260e02ecaa085051c2a17c434f860702da))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c487e899e867b26cc025807121fa34dc4cf89e31cba241445d856f235e23ec5d0823b11fa241c3f28b65045e262417b8391052601b419e82d3a21e3e0a03dc3cf0e5e01ec7fe82d28107487c4cb407b96424afa038c04b005e27fc0258a1900e20f042b7807b0d7e1ed413d81cb0e1e11e420682e91682278c48288bb1e5216c203dc04b143215bc11f807b13fa27ec19f861113c62804a55895723e6244c48b889317462d5445d84a3047644b42d7803701060194174812d1b0e24ea19fc1b711fa2cbc4f191f3140107c6b2b89a280f701c42b7804b143208fc39d8a1d1cba23ec5d0823b11fa01c403281f100f62254a1d41f18f560f042c8858f068229a412482df1ede575c208407b8f560f0403d877080e3012c017804b03e234dc03881cb067e27141a6912d085f26cc64182f7061a24ec4c48bef12ad10a608280831b150d3647e8b2f2c4d0d06397967e867f577403841f193fe012c038833f0796072c50c86bf069a07c421489c5085e44b40db82e9275609e41a096f703fe486a217c9c511fa2cbc215ca0129565eda214c1f10b22163c55f92d1291e5d84348442796aa39721a6d813009601c44e28a190d7e0d3425b912d068228821a6c07100960cfc4e2834991fa278c584902d14010d060d193c2867f0f2c03d93c480e3012c0178070838324a4ad68948831b13244cd407193fe0634038804b143215bc0e089fd0c1218444d98957067e1cbca14433f8312262417b8b4111f62e849b8832d001652620e0c9fd112a01c40258a190ade08fc19f81b711f62e842628065120e1f9448288bb12061f84117872f079e0b8c1738f6505d20c5c0cb89e3136624ec4ab91af18de04ec0348267038214cc1ad821b14dd0cfe44a823f009628642b78071045e26240db890511760a5c4f189b3235e0cf60db88fb17421314036889b1496202416bc04118b106364fd89fd13de28740258a1901ad0346149932280e327fc44a807113c625c44d980d1133d01c6025856f031a28641e58071138a25c44f189b3178a23f447d8b09165e2e84b5c823b14022f643c480651566000c25280d5149108fe02589c483eb0964c03418d943228744fe818193f6037e4f780d7a2b63972068ce9b178902e64f289e112da41ec4a94089a45e23f203dcabb14f501c62878ac4809f128c4e0404b8302012c2c387b32e85012e0c0804f0d6e02e40e580df0a9e4e7c6de804b0f6a035a025c0df273e060402786b70a9e36f47ae80d100f61b84249804b00e207d40018cd300a200d409287a30e2a608432840718302013c35b80b90396037c9cf854f1b7a0634068956e8097037c9cf8181009e1adc2a78dbd1eba147c068807b01721b84a2f808903ea000c669823f00e21e8c1c7811b07a24c040258a2280e326e44d2872f00e2263c1c88a22847f08fc3d1838f02360f44980804b1c2a23ccb7b88fd165e588a025c4e700960cf211fc72f1442520c12b407180e24b020fac04f017206040e580d101be1adc9cf854f1b7a009c0c6c485088a6042044c1810d6e3904563808881bf034403d8181009e1adc2498a53303e009a068c07b0172060402786e10d6e517c249802121fa4b2ca0b80d10a3e153c9cf8dbd02b2037ca1a81f504ea5e1c38a85d90a16000c3d1838f031a014401a807d208a280417489ff2f92095a0c6c22d02da064444a818d09ce012c9608dd300ca0ba411f825712ee26945bd8a1284af3a045a0423f8e3e23f447d8b2f14c60b1c4c88963197e25f20c6ca2300fa3854b7b803511fa241401b8b65103210ba068c0d10302517c249807b0a2e013c35b9417259643f4010954101761b8424984b904ae032c00181d32f0d034602790fd0042124c5a9807b809e163c2c880d100f5035e140870881a3060405c81cb004e06043da86e10d6e124c13d83c1031a1c3c2a7918121aa108425c407b8b22163c013804f03020344027807b017206040e586e10d6e124cbda80d7104e063402c92910972108469282d481af1644249807b2f6a056c02781810dc21adc3c48597047e000c02884b901ae095e6de801b04ea39da11fc4930b2e1c0a03dc04f03022a1403d80d1a73e140ca1a407b830202e40e5804f0dc21adc068818d288e01ea0d2ca95047d01ee0c0804f0d6e1b8405c81cb01a20634413807b0b22163c70a815b01ae000c2ee93d70cae144440b80fe831b36f400d82750e11037e6de969081a302e44ff85910302013c06881a502b6517c03d818d0f121e4420d80b903961adc249825701ae000c2ee912701bd095e05c8181009e164406881a51c2a01ec35b84931b7a5e1c73b8003097200dc014873515d906969bf94472f5a000a0c6c6e10df609d4bc3801b0006511c0ad80d681a3060402780d1273e140ca1a8a8481bf0cfc70a97c711fa24145978b65103210bc01b80ff0a22195ca58824b0cb212c437a8a0081af032c7ec40d180f602e424986f713fd01ee7f4804f8302517c05c84930396013c06892cb0f6a01ec20d8417034901ee027818101a21ed4965807b0172072ca2f82d71c2a035c28f939f05022f3c06f834d004e1aa41e1879f0822103438a812d05d20c9cbb5800d086e11e40c68a0713d227d450985b32b7a22da0c6cb41120a22ec2d989e281bf0ee48d8917f0821035e027818101a21ed403d82d7252202e40e584930a2a) (ReplayFast.packedGroup 6 0x1b54281821510e621143d1838f215a1fd44068069186a23ca034ce5d11f62e842bc823b00d20b5a439c51f1a3921162398b930a29140e35486ad0f460e3c28146d585d20c343484503920e1f9447e8b090daa140a32fc53308f6197c8598d11006e5b8c4ab46d5920e1f9409986d51089202639786c90cc34dec013438d8096092406f872f07921b3c01a941128c621cc50c86cf049200d4a0886c908e61aa41e4804b138a278c4d9902712e244b41c6880911fa2c24330487386c20d8c06680d50dde54440b288718446081a330c04b138a1b3c3088a1d0cc2255a404d12d11fa2c24660890311ca23cc96c8d1c8cc3187c452438da25a241445d88fb17420f24397857918be08ec28f80652aee0b6e6c182e681bf27fc06f8273abba27f206fc9fb0096037c4e2899f136609cc4c4421584ca198436c40df8d9e012c50c88df01be287430889c513c628a44d9898912ae44b40c48905056e0ac440c8037065a101449d40df91be22540258a1901be26cc514804b0e7a23f448188fb174227144f189070fca23945848297068e1d6c4c48505042a0b6c85688f30cbe198443991a707d90b6e1c7891106c6037409c90ab01aa0d6c0c494a4842b1cf447d8ba10a0a241c3f289030fc223f45848297068e1d6c3568a4b0ffe202443887ed15f6231c1c790ad143e066c79082db071a001c10a4a1f8e7a23f458489070fca42b447d8a63059601ac16b48c786c6033459b8aa30ee9037e0258a1901bd229646387a308e62a8c54d8519157e22924d2d1a71756127a488c5050732292c479865f1ddd23ce36c86d7215e469a46fca21047e25c442e8988918f1c5c38a861f146e2a6c28b88a5b01e033459b485d851e4c8a429cebd118e2172422c905117623ec5d08579047604142d848178c16035a325c0753009098e33082630db109ce14982728c830a4c1c88dad0a050fc647e8e5c86af06ec506864b13e506ee71c81bb12b90926025802f0491042e39089cd132e271c4d5898106de2d3414982f711fa23ec9218dd510d2298c334866b06ae042c16343938c824062124c9ff00960e4c50c803507e2205c124478980165ef2124c04b006a0e4c1f889c50f12051444a8a1913c6267c4fe8a0104921b0ca0b898920025f444b888fd29c62d0430882e90d23359c4ab424993fa225450c8021004a1a444898b5529c62d0430882e912ae2114534824903c2079c0c4800b12e2301449d484593fa505c4c48d672e951e2601a83f100960e4c50c8789102f1afc96594170961204e17b89b08f13012c1c9873994321c0e50e8e5d11fa2cbc9b443f180960e4c50c8025006a43f41e5823f0e061afc0e587a30e2a1c5c39c87890f1a17fc6ff846307e11e36b82869e8f130094bfb8515019a37fc53c4739806a1afca0b92cb21fa1cd6215833f867e26ca381c39321fa012c37bca192a891bc647e8b2f0d23278c4fe8a0123e627ea287cad9030e006a282c57921790ec617b8a2a872700d41d883930a0a1cec4d945058096286444a850f006a0ec450e8393009634dc72e88fd006a26cc4cf8cd11f850ec635f81cb0f4e1a442824393806a143c0a286f107620e4c4fe43b18042009436185d90d0a370c715961d2d0629f4b9f43938096286444a823f0a1e34dc37889e3006a05144cf86f70c22255c1c9818927da262417b8bb722590e4e1ef8021004a409c4b8912d07262edc49d89890642002c1d894168def00840128e5d11f646fc5db89890e5e505c1e78a690deb1bbc1738497151d1bc64fe822f0096286444a823f0a1e00d469b8a1d0de21b0ca0b89e31cba23ec48387e514c623f4584899f13123af417b839105260b1c03685038a06292a378c9fd009628642878d37143a0602377c2e11f160b9a370cb6313f630b44f7450f806a143a348c24717aa1c222c7c7a10f461c5438b901a8a1f2964a678a7a8a0b1afc3d387a08a0742b41b6d1a714da0db41f644b784ce492a01ac5910b1e00d4013442986060a44991427385ee4c8a01ac03500e3012c0174035806a01c4361827318061cbc11f90fd009634dc1e083df143208bc2b789e3085201ec72e8b41143a0ba47cc914a885f3ebc4cf442980e200d40ee8a0084e708fc03890fd009634dc01a81dd07822864361856f13c609cc3da827b03961c3c206847905d2095c48288bb0b5a14d4500427387be08bc500853500f639745a089890c12287417482fd2fa2370c44e88b7047616bc036812d1b16102c06e8273003501ee29a88fd11f624145aa8b09174222ec6a284a3047610a42d74035809600d42c7859100e243f469b807b039608fc50c962712262d542178b40896326ccb13833fa1de2622169c355108a0d5a03dca19301900d60388be3136601c40258a19047e01ec2ec8a1d0bba000c87e8d371cba23ec5d08719006a0f3c2b78715047601941718f650c52267c258831709e6003496b40359366012c03890fd1a6e397447d8ba1120e1f9447e8b65009615bc117807121fa34dc4cf823b13c601941698f3d255a15bc9b88049006a032c5a442d384761c7c510898912e20e4403682d280f701c403d8a1d0d0a5874b91433d90a60a9203dc23f0096225450c833f136601c419e807b009615bc87e8d370963278c72e88fb174208ec15d89070fca08bc4fe902712e20e4c7af8810869b1a14b898c76867f)) (q (ReplayFast.packedGroup 6 0x25c44ab8183294a31fc7dc419b8e423f1c36f8d110d5a469c0cd806d0595197e32e865e8cc33de4688465f96c630aa2f8c0890be1191e354878f2421022601a85870112197c32389fe8cbf1cbc1e7879e8c8f012c01a85870112164432381450cbe27144cf89fd1312132c35f92cb0f4226cc12382f706de1c2432c8dd48cbf27ec2c8804b0c8e1d6c4e2899f1312132c1498cbd01a20b5c17482fb0d2227ba323c089006a161c1e5856d0f411646500854197a200d2044c04b006a1ea43db87b30a8202242c8864725f625da323c04b140227f44fd86418cba271426584288b2300d42c3941704a60f3c3978021004a1bd2044c0350b0e1504a0b8253079e1cbc3d487b70f660084b5592b10dde0ba44ff8a0100962714044912c8a8327fc02580350f521edc3d985410b1f271426593788af31c540434541879600d42c394cf07ba4bba283c0350f522802258cfb7243d10ae39785911a450e4e35f8340806b012c017803484934c2c4cb41ddac2e429206ac7292195032ebc28a00818f51bc49984d5126d01a685b950a806b012c06a8d3701aa01a41248035018e07743608395226e1e6c1c983bf0fae032c38c8de30df2239a214d0272119032e22286c1009643dc529851d25fa032c6de935e872700d403480d5018e07741c986c104920e543cd913707fe0fec0a284450096286421485d91c3e378c32b8659231a0a8c9ae81e1256a3a4c84644298096286403480d5018e077401a839304921b041ca879b0f6a1c0a1cac4450e2a1c5c70f865721ee000410243938d82516c89b87a10e2a1c5c37587d683bb012c06380d500d2092401a81dd072a0e4c1df8349143227144f18a012d6e267c01389fd2fa223f45a08e5d05d218444ab8d672e0225c43b18b35122624ec4498075028e128c01b8d86872700d4124806907260e560258a1901aa031c0ee839513890fc68189285239d0e564f18a01133e262480089712fa223f45a082e905f61a420eec0c700d2012c01a81dd072a0efc1a48738872b00d4124806903ba0e4e39780c72cd21e8c885879e83bb012c06380d50492077482d804b00d2035406381dd143200d438183498f6a5a320eeca190961031e03480c703ba17643428de283bb01a406a80c717c6012c50c8a1d138a07744cf89b31cba23f458489070fca00d412483930d8211142c7838f03ba2f8c4f189fd204e25c475e90ad1ebe0d221c9c6c103ba11142c7945b0e5e1e6c01183950e320e4c28e86532a8231121cac4450d82008c70f865714f6463412fd4fd18c9031e12f82492cd2031a1a4d1a72f31031e034825f069200d4397879f0492009c06387190bba191c1c9873725aa29ea063c72f018e18f428392be818f031c28e93570a31031e06393a314aa19521a4c03504921cbc330425f80d2012c50c825f0e7617648958a21168223f458489c5093e147c797425f80d207740348be3143a012c50c80d5047e262472e88fd13c61c8447d8ba10a0a241c3f28a631206239439089e31366267c4fe8989216e0bdc58490ad1d7a19044d240df8e5e0f2412f40d580d200d41a480d50e2a1c5c3ca8395088a56a432b40d581be01a401a83950d82111468d8ad714fa147406a97e6872b0d241e68394869301a41a487150e2e0fc43608a530a821bb21f8c0692e520e56124802686931fa403440df80d2037c360824929d600d4124802701a635c453e800318265d9206fc03500d2037c38b8f3d2eca1e2c6dd40df806a01a4124879b2362009c2228ad714fa55dcbb2876b03f6194a034c9ff01be012c034803506922f343da86f6869300d41a4814500d2037c0258a1904920e5411f8a01085210ac1f88b408a0736dc0d6c15f03590fc64f18989133e400417d897107e2255a215c8fd16124b1a214c7211312267c98d842a87e30a0c1938b05256a06b21cac9c513fa286450089e307e210a44fd8a1923e6244c5aa8b4113120ba417d82fd12ae1e2449d4349809600d450c806901be27141dc96ab049228042bc865f0692072c3da879f0f421c5438b86bd0daa0e543c685fe872b0ee4025850306c60d84066839529c91b560258dff0a3a145406692e88a0731f45a08e9305065ac479543498a6a0ee4025834906c60d8406685032a7e287473d4349940a26344ba82f10691197e1dc8249006a279c3da879f0f421c5c35e8e7e8af3012c50c806901be271450083b92d5609244f183f108520d8c1b080cd0a0753940c1818b040d10a6ae386cf0de10fc629a86cf0e42287460d438d98fa2d021a4c535168223f459791f32c4221744c642d78e423e3206fc9ff01be08fc02580691432012cb5b8bed2c4d09ce39789b3004e320c1e8864b127507c695f8603030629f20c0d74d129d037e06f872f00d2092401a941107921e7c39f87d68217265c831810a81bf012c50c8069047e1cd406f899112fe2614b768c0f12c65f4447e8b412dee5d341d840df80d208fc4d982f7069244b2034c04b143200d4034873b19a2037c69b81811c16225450e81f107e106060258a1900d21cec3678a1d01be060469b40df8f560ee43b7940d17a501a64ff8273071a037c0258a19006a1b3c12489e3133e26cc40480690c2228744ab82d72b1625c216bc9b3009610a44e24069809627144fd899f0e5e397447e890311f6241c58488e50fca1bfc4b886e10cbe) (q (ReplayFast.packedGroup 6 0x9ca283d1d51b8a476a1cac03513f20e548ea4427806a1f542a6803509be5c0c7be8dff2b5e03d401180252efe32421cac8fd16c6550a056c9ff13fa0e54056842711b22802213c427072a02b428386110a82161e70089568a83286401a934503e215bc4fd8dd12b8d141e01a934503e228642b78e5d11f62c04836442b807e03a424e4107820e0414163442794020e540f8856f006a4d144fd898918c23d2c49084c709ce2d5449d82fd16810e564fe89ef03e2287401a856f268a03444fd42d38f860f5a155c2c111d901c626780711cb909ce50d8b40847f261c17e94412f6a24e2085c035268a042c4c2898b18c2133c155410b8a9a124c01a934502160bf4178823f04e60aae213892084e7318449e94f912e508fe2638e1523ce384a085c54d006a4d1451d88fd11f62d8c5808c610eea325c4f840ad93fe02b4500856f006a4d144c48a031366525417b892116aa042c8208193a25a2712085c0350faa2f62056c9ff143a15bc01a810b015a064a085ca11136e2634aad810a83e300d450140ad806a07c42a38a1d0ade02b20f8c1f1143a15bc01a93451432397447d8b01292a280a0f8c0350faa0f5a0e9c4cb1355072e8978920833704cc5ca8c268327285c5098a09132226ecb7382f70d564eba056d53703264d14056819b18c2034449089f513622d54a86419b940e26d4085d50d160653c2068c65b22f63182056d5370326358c7ba86ab140e5434038c8fd16c6484a01ac0710069022614980d4806b00d44ff404b85ea250201ac089006a161c056804b004a1b0406883950f35012e04480ad009600d42c3810b30523fac4fe410b811202b4025810b006a161cbf881450a8227f435b879b217e1e8438a812b19fe0f741e985172a5e02ec0e9412b8d06386c38440a584521042025c089015a012c2a080350b0e042cbf8814509ea1644052819b0e2a1c5cc1481cb03e21e5411f802702561b3c4c484cb12e20bc4896827311f904ae01a858719fe052cc14804b0822103c13e822704420adc194916f28265d8c095427396ca2cbc84689710556609212fc18b0c0107c601a858709ea012cbf8854102160294c148d8c83975fc44cf419b89ea012c01a97f10a82042c05292dd0395042e413810a815b022401a804b0f661edc3d480ad01a2066c4d18a0f139226dc26581f112262d548968e5d19060c0c1868a1d0be225d20f8d21f107a196428f8de30e32294a0cdc089015a034401a85870f661edc3d4804b0a0e051401280230d820e5489b83d32a7611144cf89c5099607c4148897103365f144f787191b3633720f8c04b138a132c04480ad01a200d42c381450f6e009401186c1072a44dc1e987b30e424c8c813819b143a3c6a0cdc0d1006a1b0422280230bb2378c70f81f10bfa0f7412f40d1888a1b0401a858715ae314a056c0350f6627f401a87b7136600d404480ad01a21edc4cf8507006a161c06f81450e5e012c4e2827311fa15e45978291243e25c432c866d13de17640cd4273a25a09cc813419b973a125c030860081bf1b0ca0b40d1a1fa037a056c0350f6602244fe80350f6e1ea4bf8804b09ea02963158a01131226cc0528293133d02964e282f7225a241c3f288fd10d2267c1b783912682490c169408993fe27ec05280350b0e066c0448145015a034435e98090f4103460568591014a00d42c3835d0eb6012c4e2899f131227f426582932ffa034416b82e905f60bf44f7895712764ad42189476815b029401a8587033602240a28591009602b4397879b267a11bc4e289b3133e27f4265836f0cba5fec6d38dd512260c345aa895726ea375a056c75b290e163a044c089014a066c056842a8af31c8460b442b821626cc11f8035004e052c65883c3131210ac17482fb08260a0c4ab442b933e03444c441cb85ba009a056c591014a066c04480ad021710ac01340ad809600d42c3875b07be02b427a810b1312132c3908b4d11fa461c4cf410b804e042cacb8149179502b6364858f0e5e1e6a052c9fb011216440cd80a52362009c4fe80350b0e072c243933d0d7a1c1c387871704520f742e985150a2e03ccb3040a5806a161c8d88027014a26cc1dc879f0f421c5c35484730a2a147c1ee8ccf281a24541b088d503d6088c56a857913dd029602580350b0e46c40138641014a02b2320c72f07921e7a056c9c5146644b2052c3df236200d42c388fd165e333ca48851f2b82000c05290bf0f42145c28a80cd06be25c4235843f2696174c2e6817f2b920552052c0350b0e11cc23797510ba6173405680a5056625c20cdc9fb006a1edc0cd89b287372534188893084bb09743fd419b83360e6a2f8c95b2e9a24fa1cdc0350f6627f20cdc19b006a1edc3d9804b0b221d6c32e839b05d20c3411f86410be2244c5aa81b70d2228722f8d21f133d0e6e2c8819b0cba08fc26597711ba90e667bc86da8337066c4fd41c78ce643220cdc19b0096558a0cdc0350f6e26cc01a87b313fa066c17482f713120f2495896ab038d066e2c8865d168223f44688647006a161ca088989009616444e28b4111fa2cbc667853d0cba37541c1922903360e641cd8a6e833702242f880230b22012c5a088fd165e333c28f95c1000619746ea837f006a16743d989c50a7a23ec531890311ca0e0c914875b0cbe1fcc57d89ef157e3de40cd86090c22) (ReplayFast.packedGroup 6 0xf6c01296c10875334e25a84b908ca1b12654c1dd0eea32f43dc87a50f7a1eec6588019002a08948a2850706c20d9c652800d06321d2c3a680d307b60094a0541dd99de45f40ee963d1a75077665481dc997b1dc46698cbd19df15340174cd38ede1dc42338c9700023304627801b1f8200ac9cb4cc1802a03f48ba4cbd8ede1dc42338c9722fa089469d801b03ba03f40b0917499630cc41598049056241140178053194a32a60b08002923b0ac4159891d2ebe0164652d3cd06c1327e19794d92ada0acc283805100b21a2c7e080d9004204846bf4c978ede1dc45778b370d3603dcb0b818326a932463d2832b1c0a2e0493d8c9709d6324264bc7a50e564fda648cc91081e3b7c07d8e6a99230f0c1e0917f082a08a41434c818cda35e263ec57320253196307974098a719ac1c28760988b14f461cc6690ebd30ae15482a501da087c8664c298f521dba60ec57d0219306e39083030431304e11081e297f7123c312843a97e30a0c3128d5c97bf1c948a6857d1e1d2f662958c8c97ab01ac9238d5a847f0a3c11f4a938aee2a4a5e9c4e50f192ef62758bbc97a30e74175828f0e7d2f262c88908977b18847ff40b180aa053c0584b95891238f25c9c55709712e2678187c91f0a0cac3ac4b8789be155c5124b85802a07ec9bb4b7b8f823792382c7050ea9294e52989ea947327ac3708a388e0b1d5c31187d2839f13a4005966d1b260ce438b81cf004210ec382921b035b06b40f44a538b3a250c2688a528def1bdc896487b9b1221ec0ef4b7185ee0e925b7c9cf0a6a285a5b3c72714ff29fc5d24b5da4f638146a386ea96af4e0c7424b53801a10f25a3c71700b2470a5a1c68f166b1f043b74b3388c60adcb0b84b30ac92c864908784960b264c4e78945137a26a426695ac95f717342ea815581f60552576c72d170d2b6601b8057158f128c4e74ac58e5a0c8c6fe4abf8f9213ac7bf4abd966628ea55dc3272ad92a8e2bb8571132600d44c145f78bee5c52550c4e120f92a4e2689248951f00542b44a8d914a24e2542c02f1d1d294e529894294f326bc4c2893724f2266a529c9bb14a6264252cce6d142d00a615980292621295eb76899094a7285ca6d9248949324844308f009473250c4dd8991139a285c4ee813b09ae15cc5b8924c946f26bc4c295ad133528be1b38361024243fa515c38f06c251d2513c57d13060e744d64a23937614ac4d54a21935604ec499476586de1d92061c0c32b61287e0d1927494374a9cb4790e0934b161424185cc9223149427c48e7aaca0f6a46fc96d135e26141ce8c28918f55b400d48a580d61ca4268913e912f19bc92b48738232056a42ec18b00352116ad58a149013106c2729007097e1c6401b860302da0ab23f4c52b1c411e363e38b5c8213149c0844789a74e272a39fc37f16cd1cee20b84be8e73358c52b4737824e165237fc4a5139d117600d8b371aa90fd637f83f509ce1cdc024845c8e6b0ef416f409386664adc04947038b5e278a37cc9cd13ba14845de46f18ae22752049c0930666002c378812d015e01245c4809300160ccc378812d015e01241fa84e709da10b419982830c4a1c0c90d46f1ae9a0fd439b804909ce13b427884c70666002c37886f90e691cde19982b28dff024c1998053029a361a37cc2830859140e199800b0a06079a378c6250026278c50e86ff1cba23f437c8b090de23aba39ac1e70e0756846db46ff9432272c4ed93a70de215c484046f991fa241458488bb0de216bc6d289cc87eb024c0058333016a012402b83f508bb117400145958b2a00d42cc46eb88ce15921fac33300a602660a68dd281270fd431386090132544c8f180930133015cb26409381320ccc00586eb1a2a024c15946f7912208ea009c03500251bae1fa80990666002c0a38dd300a600dc09286f7024e189c30f86eb0df11bc637884a28df318244e28a1918b227fa375c489086a2f6c2e7445d82f652921fac0990666002c22e8075028e0fd494192d688bb026422e83330016012437546f7af12006a04cc33301320aca37ac44108ed01ce039928700051bc66d2852113b909de012802104ee079c5b7840a88bb0ccc0058dd3087610e40a6845d0ddf518400d46eb800601fc0bd81a103c91b866d28a00853b2d8c8ff8b2f18660a7445446d588de11d42ea465f80b2139420d8bc91c4a191e0c185f1892a000a2c8c61b09ca4e222c7c2850486091c1b045418f761dba283c2b3056201649ac44278b3a277c74785250fcd0e561bf8267220a0fb2169c37f073a2fcc10c891910aa21843f282a521f24262139c30106fe14ac44b423f8e4a0c041ce90fb0217218410c40ad8a9a155c4cc8573133501c60568035268a01c450b8a091322283ca9f89f72dce1aac085823f13760344263803529b6150c269894302a64df42e78b8512f108fe1ce920f2a19042e01a8a17141e2824355850713ed01c6056810b13e60f5c2a68be70926145421382d313ce2874038410b815a042c249854d0a2a0f5c5f3842705a600d49a284c725763df4ad796590eea08ac32c940d071e0fec15895551542133c4f2410b815a0f5c2a68be70926145421382d3072a08fc4f2857707ae15345f384930a2a109c4f8860b05a6042a11fc395015a0f5c2a68be70926145421382d3006a4d143558507047e4bc4630892116aa)))) (q (q (ReplayFast.packedGroup 6 0x14ac99343d58cfe280435b8a030d6e19fc6de867d0c7a1aec35c80270dca18fc1ea46e38ac603fa1eac11b02421b9c37186a9071e27bc1ea83b7082a267c1748c3f1f022c7c195895713fe183c5698f8b960628ea7c0c99f0cb24a744b84c3f85d2244c486885516022b4c4ff832b066a25c461f895687ab0d9c1ea46e59a9228043728f8114051b961e383bd0d5219641c7899513521b943be8965123e2cbc5264f8992262d5451d4f81877a1aa432c931f13651b9608d812902421aa432c838f2e62147c07f95270dca01646d24f7f8e323de632884730ca93dd6328865708b6111a7b7c31b16ed3db623184ba9e8b0f148834f29866e2c4a717c023004a0f62548c52113bd14066ac876e811700bc2b1808b0f4a3ca402e851f1d1e2a44a4985011e8a3db44d589c1137e3b6c499813b1c5d3db67478f6593c63d864d98f4ba10624ea7a2d493125625b44b5896702761c94717c5af116e22d44538b0121a52a46548802f0ac6022c3d287b91e5238ba79ec36706c204841ed4e2f8672189c00584f11be2008c01283db1a2a53341b14df19ec210ea548c72d2fd9044e4b3897f20ee24c2045ca9101164cd44c2408b9522044c0458f29005e158c02e851f1b264cd4496897f2106258a548cd930226022c017856300ba147c1be8971150b41dc49d48999a8e1dba40dcbdb086d0df64b68937180e2a4488b411381163ca44d589c10a3e364c99a893329261f9c4c0408b805e3ac42b78f29005e158c02e851f150a1cac3cd879f04aa0e3c1e680271562278c7598e2f09ae189c3a982e9007a3cb44d98899161204ec40d87e5116e27f404581131be216cc1f9837d228d3ca6017856300ba271470287bd08ce50241c783b30772352c4f189d512e2280c2b9877f1242224ca298e2e9e4315cc9944f1b8a9e00ba78cc363281a03dc00d4f0f89c24c0c73f4f09805e27144ea8c6d0a3e2ed4a3d4ef7851e59aa778c4cd21221312777d68714053b6618c92b503123abc396807923b12de69a78b7922253abe396831923b2008409281a72de13a96bdd81569d3f080c1b34e9b8a4a32dc6bc4e958f964ed224ac49500061c64741c41b1d05304e0bc8c132ca53a2e269893e9cff3c94a134b3d8c0217fc0c58b3c9cf701642ac84b89cef2514355893c8b6b24fc26c89c8818f031cb38443597b616d421a4e718456063a71ece3d13a539b63af8a169cd715cc4e04e51824e3452725c3b706c139261db8026809301249ce4e419272445c4c34e3f9742353a71ec60b13b138ee8ea95cb16812ca63de8b289c731aac5064e37856638c61588051273938ae1938e75118d388e1c78eec88ab11543274e2191fa386e2958a869c33016425e4e13876e1042380c15309da1c026f6ce2115225cca6f2c9cf0a56277a6f1c48f0ba537463bb8e8f1a4255ca6e2c99f1366262493c893a9b6f1ec457b4db593b225d449f89e7141e13442b8813b0a4a3f4c5f94da38eae4fcc7434d9b9386182c4e44d8d84420a1a6c4cddb1c89361e26f8a2497f713b40058bfa82ab05542e64d7f80ae35d62718b92906320c447d4d739bd22bac8a64d6b89aa2fe26aac9bd006a26b26a9c32d0016187cbde4d378ef609043bf4d23899e16ba68fc61f16fd347639582dd0f5e4b7468dc0270b164b7a687c76f20d22cda683c9931a96467267fc32b0f921d622e1c61b1792106c2c88a67239a10f42e19007097e1c646874cbd89a62d02658c9590646262a654c6550ca211cc2234ca390022484b6c4c9f93625f0c4ce4bd5a8b61e7423a879e953734ec25493d482b7056c07f469986562c4a0eec4650969018601283da80bb32f43de81dd00ba01844d9405d80ba32f424a805119460acc0c5874d1a7612e2030ccb1197a1eec3d2805d01ca3a3c0ee8a0300021a6415882b303165d8c016836326aa0e3c5ce872d00c11a666588cbd0f761e9418c874083bb32f43dd87a501ca3a3c02e87b90f7a32c48058699071e07744f689df128a04ec2688a9b139e14843f385af132622e418c97d69537134424a805105660c643a689930972147c3f340e580ba0004017849319de2a6c8f880e51aea3ce234cc05d00020d8c0158d6d22e90776747869903b90186a49806113a224dc4c28d731bd101860308935137e2f544c146998e4a000424a805119460acc8ba832f06321d3400c822b0446384425c8a2f0176033c28f83db004a111c3298f810d32327c49f84991319327e3928c43123e249c45387e5193e13ec4a84c9f9bce4f7449c4699927a262c24cc4d10fcd07764f189d500c337a448f88a71d3e271202eccbd0f7232c40ee87750d32018424c82b3193e01723a0c93b0e82280a24cccbd00c21a6401781dd0eea1ee43d287bd19620cbc18c8499056e429464fd7632ad6351a3a0c9c513122f544f1449984565d7c0c7836106ce28bc65281630242005c6a383db0cae0094223406180c207743ba869b0d0a1a640178cbd19625d8c9aa92b50e861264559406180c20ada34cc1dd0eea32f43a08b370d32016428382b70e9a24762fe84be8e8332a40ee8775197a1ee43a084e5123a006c3508059040645d248eccbd1962119423092bb193e003448e874b08791d0665e81dd0eea1ee43d287bd0f760d841b3812119fe0acc28391b708ca124c95d87411c6e000a67fc36702420c648e6874b0e9a) (ReplayFast.packedGroup 6 0x25c47c28a011af614542b78a031d4f5b2cafd98029af737fc2358dd6954724345808a030aee5b1a477c09514011d3e477892d12c60c044bf474995462612280caa12e2a150caa444c18aee230c997899a82b31d3c3a4850081cb1054206811b22fd025604a802e81a343cc2604095812a0344ad78f3681a3139495d40958a9a2ed44d989fb02c627f427281f107ae1eec2a68bb501ca124c0b184b51efa51a406680d31f0a05649e880951af6532a04ac0e503e2153424984b528d203349e889710d56025404bcf1513dd02567be80e50a9a124c25a94691f0a025404b83d70f7607c40698bb5019a05649e88d150e5a1d5c8fa86090c4e25544a9857701a10f5e1eb802e9cd71dc4727cea71a7538a61e486410f3a11d4364824f1e65094612881aa9ba3185469a4d319daa293a674c3a71e212c564b389750bf225ba0aac6d508de0552582c87f20290c1618289311f4624aa182cb05060a0c044a64b0592ce0c2c4a34af5935626bc796893091ab23544f24ab1935624c44b38af51359235646a89c695232a444e74a3788e2193a477d2d311de259a46ac93d13ae514c4b9487d927627544f1945312e117062e0887c909f34c4013481b9cd626fa3fcce4f139d1ee60cc895682c718840b146fd946e24da317c89d1149112e1d3908682c71ee40b187708727425c22583932cd1164e3898b1b2cc9112e8af8fb92281058e79d86970cfe441c3dc8bdd1a7618bc37381630e561e743cd91470ea60fdc1238595050a022c8ef8bd482c718bc79d8b6101fa1a5c69d8a7b220e19fc5ee87b90896022c14191df0b261d440b196d1098e1fe22c9c7b923be352c0459121226d112e8838f3b0cfe1a5c5ee8a7b1a7618bc37e86e716c203f407b86951036112c15991cd02c61d1c21d444b9a923a3c897859306c6163cab283b7004e112c23b481b8e5a3d92317cf3b0d2e34ec53d91070cfe2f743dc91270ea61d44263816310365b4404583232c7218bc3fcce8f1a96442c6e88b048c5f3cec33f869714f634ec8838bdd1036022c89381630f721d4c191871f2c725b44174851f0cb22ac456691470d522d4445487f91002213c42f889d11aa22ac58a8dd91c5215bc76f838f0c5e33a2714d00d24e230f427c8e28a28f1e74094879a9037449c0b187b90ea6441c79d867f0d2e2f7440d8ab12d8a451c566c0270b2a1afc56651478d2e2d8407d80f714f6147c6ef833b16ea0f448a0856f13aa599462688509bbf0f0c2084ab19bbe2ac240dcf3b224e058c7b28d4b0cfe441c3dc87510ea61a5c69d8b6101f629ec5ee84f11d1e003419d912f2f46384c013848510353d9679d867f220e058c3dc86971a7629ec5ee851f15ee3afc4b88e8f1eca2712660c9a9052225ea03bc0770005058e79d86971a7629ec8838b612c2e33040b192a8a24f3cec5b080fd0d2e34ec8838695228e449c7ec82b3224200343a3841f207d449e3dc91470e1e3cec34b8d3b14f6441c33f8bdd0e561cb438e8b6101fa03ec07b91270e5a1cac38e916f0d9a0954ab28411226d449e74787b9224d451e79d86971a76441c5ed9146a2df1cb4395871d22de10540308363226f1c7c89b8a02a2df25c4395872d0e3a4b248b7833700c20d8c38f91379d4244da8b7d2c90e5a0cec78e915b9e1224ea8a3cf3b0d2e34ec53d91070cfe2f743958e8f0e5a1c745b080fd01ee1ee42429127228e3f64159800d0e8e10e28a3c72b1d1e1cb438e912f06c6559401383b714061c7489b8921100245164b8828f1e3944de4d98f1d13c649344ea512f8e3e213c47688a110a244acbcf9664a257524c9b851278116364ca4991210e3e213c4509370a2430cbc159511f8afa2752885c97b1256259c4b5896512c615f4ad651078d1e3cea882c72b0f6249fa881c2b706ce00ac07a8ca48bf3183432d85f8a1f3054c3e584149d4b185c96846a588ce08ac6de869f0d49046608c8ea4a1530e4c16e502984f60f042094f198496069a785c4671e31317e805879c9667102c599822106c12cce2e5828690fb4ccc69c483789da054c8dd47eb84f651b216ec72f179a0b7487c47e782a613b42eb434d8d0a17647f6834d16650db61cb8c7d1e1640a20dfc5710fcd001e179839104ce22d441b887d2152317c23d836d0fd6292c0038199037d04c62d781310b5943f606480028dd71dc4375876e9f931ef43b88fc9189d43e62c58026a1ef226c877ccd511393ace7598577006a25ea876c06b05f2226c4318f00a1af1cac3d28f70a19701ac5ef4fb180a63ec2864c61b2f9e1c5483d8fd91f8542fe49090bd90c23712856c1290b2942963dd8d0ea13f427c2b889d8a13f00d4a6a4c578c3a315a84cc2850e1542463d48d0ea11f014c18b82b296672ccc3ba50818ae6318283dc69b04bd030e06180029f73162c7dc506999c22aca829c7a520373b7c3ce9019a8c6402e23a85949fff1cac3d787509ffb21741584feb90c622927f4c56300063f6402680c905660d8c07f832b2f953f6619893fc9fa7103c20a8247050d3f2607e82ce9f87186c22e4fb98b1a009a7d7c29122653b062728ec09f57464c23986509f33080c2ec85ff1efe464c8eb4f8d8eae1d5431087d2884f13442134f818f763b3a6f6cded12f530fe27587d28dcb24fc4c686bb80d613346b940618046018231ec96b12ce25ec4b189690afa)) (q (ReplayFast.packedGroup 6 0xacc2fe832b0e8e280c712842882671c5c037868920921a1c342867d0cb204cc15885fd1c325eecb06872d0b0e5c3434887c91d1e1b84a498a570ebe1b944898ba32e65295e50b89a71322257c87689428dcb1b8474785992d0e32343fc4691882a45042074599a96e1b845d84587940610a6500911f0e5a5a1c490891f17462cbc7ec9271243e4032099c71d0d0a01bc32c832b140628044cf911f262e26ca063c9c90dca2762037d0490852031c099806f1e36124c9488059161e17f425c8747056904ce3428a010852031c56586850cfa04cc34490490d0e19644ff858711fa2cbc3af851f0b325d545a38b0e8b3319f48248429018e16644ff8659006a1a1434386891596161c47e8b2f0ebe23ec58087cd06262aa4bdd94b7071e103a2ccc0c708522b2c2cc45879682397417485870c221a422ccc599018e00d434284290266196439889ff161e452c95a82e9168223f447d8b09165e2c04a53875f296e58141d38a569597286420d8cfa955310a401a89ed018e4124342851f16de124c94880590bfa2b7425c45998d0a2802063c0350d0a19f421481330d12412432c8599155227f439986591596031c49d897106124232565c7210cb202044cf89c51402280c4f1897124d64004489890d17462c0482f90b51022356a554d39f1402267c4b8929d12262d545e18a1b93c63f3449d45998d0a19f421481330cb217644ff80351a92267c5008a0312e25c04a6b862d30060e3cae283a7066a262478e92872b0110a6820867d085227f22c3c2e90b0e359c4ad4587861a0c444db970d127d10a602f89ff0b0e0ba402f8035112a1a14099904901ba19644cf89c51402280c265859929c618444ab8d6712e210a494e830902a2244c49d889309da41846e9459991fa23ec5978b0120be071c81885988b0f19f44fe805f13fe27148988685140204cc4cf805f13fe225482480dd0cb21d840e3921f20625c044d98a1b11f637d42c34a1b806a280c580905f0b3329bc7798d40892f4ad48a782b287bb24ac316892e80bf1a241ee805f0002125c787802e80bf412402f802f00b22a8202fc05f092600ba02fd049005e5214550868907ba401c02f419bad0e3484a3a874f1242286c430963e82671a2482480cd026600bc249939f03363a7c7874133971a41240668acb006a2e3434386590266066c2cc89e9142a272c935890d16024db42b7977a8b33066c099868515522e3482489c5215a1c8401a856f019a196474f85991782566c3bf891f165e1d7c935978114ad2f06390856f019a00d432c88bd1782584c421877f0a3e2ec22ccc0cd1d3e00d432c836302523cc442185989e63147c79850ada0920334b8b4f319432291c5a04dcfa18a278a0cdcb8d20920334344819a82672aa4342867d171a41240668689141e27ac5098133139a066e249939f0a3641c432290ad06d104ce3908035142e25e42b780dd09aa04cc6e7899105e22d0447e88fb120a241c5b28b0114c622ec3f291e92272147c299912f06f653c4798819b149544be1a380dd137644bc10d90cca25f25e44c882f1051e5aa41548037225d44e614785af0b5a041c73c837b04363bdc6c54dcf819a3a7c6e741338ade033474f81331322373e45e8bc11376210c1818d098a3e46ca099c4d50e4200d450b80dd051e0bc409984f7168226ec4a188fd11f624145b28b0114c622ec15391e9006e44bc28f85af020e362a5e0c0cd1e8a5272099c303074a241c3f288fb160223f45b2839d051e47a41f7910f02663e0a5c6d049019a3a7c82480cd2af22e3400180fd092e2f02554d049019a1a246848e9f0c8a2aa43449049019a1a1c74f9565006a36fc0138a7d1b9e210c5ce91e504b60cac3984d098bb23424a0c4dcf8bb200d453e9139173a1a1c82486ed1b9e03f415982d100c12e3653e8b8ca367132c63d51b182a613b42e74ca58ae65b1a028c0fd1a7615340288223194946b63b891a50edd091639782e1048a0b728d2c467081e103407d82290035427e2ce909ea32b1c843078c18a30349ec233876ea2ff362cb9c517d875a36b43c0517b8e2a0b940b391d8a2df1c542ed8c8aa283091ca0f407b899e1c8447d807b160234da89bc05724f60ca43b793851a7544be0a691caa24f03a40788d22a21714945f9510780aa153c25c4f218a4a3c8284bc3372089421615895d1283e1052659c2f31965042e08591b29b9b0bcc1478dcc94d34ac41e487af1dbe23fc2c6858b14d13df627480950a9a3df480ac055169137360b88dcc9f4715dc4478b0911262c0445b8d451a8634dc7f84f8f851e3e3a7b2c3b9081d3cee274875499670dfc1478cb29e6f27244ec8a0f13ce14945434dcd84320dfc6e64b0d961a301a6dacdb5136d1b16249939f096a12e4a3484170d893b5602b90849af713947c645019546188c01784e10f8a1d640178339065e1402680c4e522c12a8e313802f15460ce41978501012a00d4551832313120cbc4b8833912760cd4a9f8a5300d634044d94aa3805e35ec04a8ed511de00d46a489e32a7e13943ac87d31e6e147c551875e9e6f124c25a84b9082e51a4362802b1f0a000c13e800b1e2305e40f44d019a0207c276ac02f29b257ca6bdc02f09c22a84b8a85430eb21d5c3969469005635eca6c80029af700bcb8a854328d2025401a87c91a922a84270953f0926) (q (ReplayFast.packedGroup 6 0x29045988a4e9e635e944904f239902268a78dc57b226a16ba787c03d0fb93b6685593a49daf1ea41e888271f721e7a760c9870c162632730d049167938ce0c195909bdf138c6f6d5890971371e667890d16022b7247fc7a511fd184e7ac861285a70bb4169410b85d6042a0e7d79f039d01a6034899e9b6b1d6cae74da38e4e45f2690c16320a52f463938bd099d354cca4a4be9aa665b620f9c72703e5143601a850c884f2a4c2134bc382c632421cac2ff07292eee0918dee97631c9c76b4b578be22d5a5ccc72719d1112e149844a95bb1c948ac440589a21012282c7290a092b1e0018362826f135c09b4ab18926441a06cc7252339033e9ad80948007033c0014047808e000a016c02d000500ae01580028003000406c4079800201e203fc00100fd290e4998935222a250a48ec9510a56253a43eca23135905563d4815521611e3e26c863d807a31622ccc52117d1037e01280210b2a037a16ec7b7104e0b722acc0550ab22eea139c00b148506b603790490d121a1433e8659009a00c401985990dca280430e827309de0ce47818f7b029e002c0d642898afa4ca20d6cd1500420a240d6942c84e713ac55f8ac50c7a1e3c48e89df132625144de828f04e51e3e4e789812ff226aa372c6590d0a01bc01880330b321874bed46e3a57a197e489889310f916663708a010ebe27144f1891311261b8469940338062187424a8ec0806300c46908032880f03cc74f40338d0a28040268971006201bc3428659257a27144ea858712761ff49a740318062197c3c78a030cb201bc342865f006628042cc861b0f9213ac3a8859113aa37a448f83dd965e4d3c4e2418d90fa2712019cab1071e197c0188d4b009a01bc342867d0cb2186c20387f900663c0c7dd954b2b6a0634372403380662ac41c780311a96013403786850cfa2e7420387f92592598cb2583dd12ca25f44cc852b18d9101e8248d6914ad00ce558838f0cbe00c4026806f20921a1432c87170f0646ac67080030066101c26384eb0dc23a3c6f683630dca2802203c61b12021d4420387c90dc52ac632f878f8c361644272841b0f062f0a32fc0310f1e197a3c8cf4d142d1e3eb658a028cbf19f4342804d0062412432f89fd00de1964500891d0c7a277c4b08993137a273c2958dc70729197e20d85911792299c272833b17321f4a210c98912ae26cc845899e8193046c07f40318c3600c45638bb10e56013403786850cb21d443d88421135a26ac06489ae88431b8450089e3084245b46bc896a8843244c4498d33138903264dd97a71af100c65638bb10e5601bc344867d0bb200c43d892dd050e032421084778f621cac96e879b0f3e1b0482d4421a5ba3d4c01392a91cc103263d8872b20fe44147a9900a80632b1c278861b098e00c4342806f17621cac02690490cfa19642ec833b1b6a1d4c32f90691e46108400180c906c61e3c3c88ab9297611da32fc3050dc22b74558865f1bb100c6342806f17622b1c2b1872b009a41242ec8da3257a186c6db8ed900061c6c8d58033006247643a68827034e4e3c0ad4da38e56368c19289009b4700340378ac71db2368c7194ed999c25dba719c61b17621a2433e85d92816009436082052046195a6d1c61b17621cac33e83c92816368ca154e1988e2464a563cd21158d22b63d888ac9a434af468dc61b09ca106c5e1c00d08712b1e5d8872b009a4124343867d0bb22f0c3d8861b1792139420d833b1e46015425f80f71d3e2b1c2194cfb8a4a06fe26881be97871cac5334bb18e561ebc5658bb107a3209c1e88d1a97631ebc3958f7117612f0622386569763013468e87af0e5613ac8754b578ab23c3a32fc1ab0cbe28041338b57133d197e4a5895f12a625441c88fa5125106ae7198931129a0be44bf413384ce2d5a026c04d0e5601bc82486850bb25834099865f171a2ec42ec8183119235a4aa381aa9763587c7f44b8d8e561ebc56583cd0796346a32fc61b0cbd2b2e3d7872b1dbe1e743618fb88cbf0134bed8acb0656583432f800d02660134395806f20921a1c33e8ac7261e1394834921d0bfa10da587c9cd137e265c49989ab1f4a270256ec8931226589a565d60d0cbe0034099804d0e561a1c33e82b118ce1d4c2fe87af086e2b1e248846d28b650aa32fc04d0e565f3a099c5d9009a1cac38d960d06324ad48ec80c38062000a026d0490d0e53dc061831918760acc0268ed88187197c03790490d0a196406181331553280c48eca01131226cc4e2947b223e4c9a3a3c0c7142104ce02c855909c2247415b40c38bb204cc343865f0e8e53dc03790490d0a1964061871714ae0e3cb0f8a530b3227b44c989bd084e2512061c65f02661d1c82480c314af43f41b140c382662e7432f87472092295c10083db024a030a52bc65f071e1a1c09994f70d0a294c03790490cb20d9c07b8b470b32280a3a3c5d90406060c6b495471e79197e824832b092d04ce099865f20910db64fe899f13aa255c49d89b313c6099c1b6442989c2170a099c1330d0a01bc34490490d0e19f432c960d08525d143ab82b10ea6131c3a3970d0f920acc3708037009a3b64500875f1226224c3728ac68e8f583421487531f661f4a214c32b063228042148587a8f62712214c75f123226cc3f289fd133e2624952895682671a1403790490cb21c5c09980fd2c2e) (ReplayFast.packedGroup 6 0x1cac8a385e110ae0c645b5815915ce0ac242bc971060a0a4442b8a0512b226d40b8826706d64fd242bc9fd12ae215c4d9508d89c2425282cd05913f941c639583bf2185416630d8a012ab6182450189ef006a04cc4ea89e30a4a47b26e6c9b32a662624b658dcc99fb124c396957b0b2e55e455a8f450a3641c4013952919f93ffe3dd90649e0b26144f688c314a12a768a79608952f2a74ab28517152e146a54ec0d315393bae35591da9d9f0efc82c4d958b021fea6abcdb906c935567c283629a6315c42bb8d549a3b106c30d9156971b176cac848d39a76062c15b8d3b09660824ac847af8a4a5be23ccc7331c2a5bda3b4cfb90ed2009a3a2c6030c0e176c34f869321fa4d5235fcd3112ad162e6a58a030b0e10d6b65955b2e8e5cc21e9c0f522f905566a596d912422184b6582c6826713ac099861b1ffd04ce2c589710f321ebc39584eb0eaa0ba490e83d3026605547dc86bf13de1d145b591cd1a3a280459384350ee11e6609981551f72093c3cc83608b1700d44ea8d9511560a5c3d7872b09d61d54174921d026605547dc86c30d7e15bc4f7858b133e49cc77587708b172e346ca88d30f5e13ac7ff8609026605547dc86c30d7e1aa44f7858b16a227f46ab8f8f23b6262a6cac9ef0f5e13ac7ff8609243a04cc0aa8fb90d861afcae688c50bce355e32c876f2a7d2e3690e89568d9323144008d95051e262a2c9c37506c2267a1e9c7af09d61cac84a813302aa3ee4129879913de3ffc456860916a20f4c40793131e0a156e32c876e87a704cc0aa8fb909d61cac84a86c3049e1e641b0927e82ab04cc27587af0e56055423b875522ce1e7cb01848325b50556099924b04aa1ebc3959167243a0f4c364855b02aa42345a8871f0b25055627587af0e564b6ca31945b1d9e05522add24b026609541e986c909d648743d7872b22ce1d545c683c924ae4b6c19d84830daa1734055855b2d150f4e2758fff0c121ebc3959167249627bc1e98ab90906173428f89fd23da28021e9c7af0e5613ac3aa82e91ffe182490e91670266492c12a86a913de496c84683d30236175423c8a011a3a2ecc4fe960b0cda355a92dc99f25b649cc5b5945aa4971ebc76f4dc584aa4d8a099c7af09d604cc5b589890f5e1cac93684eb026642545b5874516a2267c149903d1b8934764cf90b713662b2c4fe8c498cda487a565c36f1226246443087e513fa0fb41338949249624a2099c7af0e5649d492d926d133e487409988ff2896451c01383c116a223b46244133a43a13ac7ff86210f5e1cac3aa82e924da267c4f7928315961e6c7dc89fd0266255c68e8a011a6226ca099c979128e19b409952838f5e1cac936927fa43a13ac7ff86210f5e1cac3aa82e9133e49cc4f752758e561ebc1a0527392e227f44fd8a0127c6255a92dc72b0f5e49b492d871ea4db1e743cd83cb1f71496e2c5973d133d0d063cd83411f71491ea2591470682009a534c2e90ea9162e3d7872b079229a4320879d064a16347dc858b049e491a92bc7af20ad1b2602e87af09d61cac84a8b6b17aa15040b18fb90f36593c34686c8a4970a4c8435249a0a224ea923d7ff272148e64b889d52173271485c893aa45f4b8449582f912c50f3e49a803d137d04ce4ba83c1079e259c0998962a43b13ac3138ffe98d700bc4b4934f12d5246e635891b01b1484648989211b561fc2907c7c509c21d62900c9890e5a47fe19297dc9dab0cb476a4da9874236a28fec3a12f55449e00e9714816b562405a41058ae2149447e88fb120a2cbc5d088bb0ec6087c4538721099e13148938d23115213ec08287ef069e51528f8c7cb050647c28fccf2510ed47c6247933a9b6314c46d851ef8f66349c7dc879aa3d314ac5fc51e7899e376c62051e5960603628efc7b52ab9473e6478bb8a397160c91c51c9a9a22802573c18f24b601e457351c58f96103c206815123870a0400d51bf9f721e828d5c29305f646528cec5731b1145f6a5c811f000145662658b4c9e1300bc3958f1d140628042c3955b223e4ca22dbca011e3a1c5438b957b12e2196438e81ad0b6e447c75387c922b21a9cb95846508c245b478487e7127545b638b970ea2b3447c78e87150e2e55ec38e8015044a50341b38e4b071e51f4000877f00562484bf088610d8e24ea2dbc1ad14023c7438b802f2e2a2a842a18465006e5a743538bd1044a26cc3768e4b0b6d2fd63db8bf4a297052c6ef5141a8f2596c7dc513991fa229c60e5131a26a050286ec2f1051e437284ec721213916062c083a10efd44be1bf9114a20f1c7c16b50ed89de4c62875c4951c1d2cb62708b2c91d7180459e818b03062d5a474c12500f109c6133813b11d223ac45d87e50b6223dc9ee837b04e12ece2778bb2a16318347c750ad8c362dfa846c72d07a22b2a572c61515c9299e2c88a66a11713a494c507f8b924ad4ac8505b86461c127a7c5710a563d3c6404f2989e23ca2829c4e90ead408e2478fe8a003054c18e84129fd318946924ed78e5e3b5a7eccba10a093ece11b87fa9f4b0a0c7bdc7b51ea70efc18d840c84c30a0c247862517e21c4433f868f0d2e2d845ee8e9502a211d47a982610821191e32393d287271cbc1c94f7180761f727acc53d236519c691a8c450fde339ca028ad282e719c40b98a609a830e846a04f4d8d5e0e7c3be4a4f8606))))) (q (q (q (ReplayFast.packedGroup 6 0x9c2a189a481570484000404d809a150427587510e5a1c5c38a804d0156120c24487590d9a04cc0aa802f2e2a2a844c48037140626cc50082af17a225c2157ce7b055e564400d855d1eba56bc85d82511b05157673386ca82ab04cc50186cd13fa1b3427587510e5a1c5402680ab09061d640aa86a92ab628044d9864f13aa2624b658957232637a421c8d13239a25c20aac9d5140213ac3a8872d0e2e1c5402680ab090612243ac82e90aba25c419891cd02aa1cb42be80d912422e8c4c483311276445c4e241558d9a04cc27585c31cf6262449d801b0afa01ac0aa8293133e10e48c993f92995157627587510e5a1c742ae8a67131226cc06c8d130d7e25522aec0d91366247c597837f0aba44546898980886b26dc4e489d906fe14ac21a455d923a10d62be8cae809b1b3402684eb0eb20c9491880ab091204cc3a892c9086a157436a85b72b7115760998d4b1ffe1a844b882251456485c4f786c9124110d609986cd006242942c5404d8cb202ac24484eb0eb20ba43668133009a1d4480f87150e5a1dc420f8a67005e2aa220fc6590d4e08ac11282b71456107c1b08f3d06ce551c015441f933e28044d98acb243d0e56af48360809b003405584eb0d9a1d4480f8439091204cc1ca8567009a419420f8b9b2e550e561ca8b27214a2f6a1cac48309120e545338031005e31fc2b543958e2a1a74b959655088e23e2055c4eb261e1b344fe84eb0eb20c9491884350aba147c09980ab14021b540d6898912e2280c4d986bf073a0e544aa46d58b161a722aec4eb0aba1d62055c4eb0eb202ac2aec5d71d6e3432055c13309d61d6491890ed25921b3419284351a72151c2ae8c4f1a1e089406586d51e7a00940108d0d0b3602ac2ea46d59a96447c590443589d61d6421a85d51d6e10ea21ac4eb0eb2343400691cd0156175c9f9876f0d9a04cc28f89fd09d628044c184710daa1d446a587152592193c21a49839a96280428f856f0ea21c5496496d9123e2cbcb1195d308691b3631087c5091e4964366801908ca5202366c79109d618843e287590d9a3c7c0558bbc8d9b49644c184eb0c421f143c8848f02c604cc017856b002a053ca4085d5083e19f459594390daa1b32590d475284a2c824c1c79109d618843e28759091e459c38b89830976029c81f49838f8a459c38b87150c421e442758759091e04cc20b8bbd014e02ac550941d0baa260c595c0250042166a4c1d4390daa111c97986cd0dce088432a4791801a2ef22c5c98309361e4463589830f22280c2c5849b0c363c0c01789d10aee2caa2c5c9fd1306126c95e802f0b1531ae01789dc9307280430d8d6f1b8e3c0c50180cb257a13c463585c317920ce44c1898b136a57644b989590e4e34624c1d04109e2170c4fe861b1e06032c95e8e9d130625fc4b19491121a2c046834e9d9406032c74e89b31d7f1c9c1ce9491175e1df274ec5c312e131ae4fe80cb257a26044e389ab0e4e19741ce877d123e2cbc5268c6b1e125f3a6e3cd0b138135be50189fd01964af42ce8d0b005e26044e689bf138e1974790479194061e442b98a0116574af4a998f312d8d1e4650189fd1d3a1e442958dc68f2335bc50180cb257a186c59589eb12f21c9c781828f0f223afa6b7ca031d3a27f4be78a01093635ba74ec9fd257a186c4f28a0913163c0c29587270869364604a89d5257a3a743de8d911406032c4d792bd130a1c9c147839d1d7f3a843be4e9d93c6186c04a89d51d7e364650180cb0ae61484a998ceb0ef535be32e8f089a1716445338cc90f061f4a664ca6717921f4c19a8d1a808b01146624aeb930a25b486189368ea719746bc41bf864a414a0acc33720a5032eaad8a030196280439581590f4a1d44278955b1406032c395815914021e943548a5f0ea6451c09989e3037e332402e831915d5332649d955b140600d44ea86a90196280447f838f0f4a04cc4f1872b12e233247148d0b131133264b8955b140604cc354815913c6032c500872b0f4a1d4c0df89b312761d4447f838f133e3a745e1c4e5138906fe49d803513aa0ba447f838f0e562ca48828af913121c7c7f591a88197556c501813313c600d40ac86a90eb62f0c4ea81bf220a2d74838899f1312032c4898ba31992229449d4cc9aab6280c0ac81bf17ab1ec43b2c3371b2106fe4d989fd2ab6280c09989e3006a2f0c4fd89d50cba2f5449d813b09a215c40df85af131222dc59788a70eca13ec4cf80bb16e92f56aad8a030e563324bf68bd49993556c501872b02b225c41988d6e97ab255c4fe89b32ab6280c099803517861cac3548bf3072a24341c78887006a27543d1856f09f12f0e4f1852513a92d761958c6695d72f542ca48a38e4a350457592248da715dc39291710b5e1b4c7ce891324d5215e4ec86ab13ad0566aad90590d52280c09987a50e56297c47f914702b216545a889fd13f62624451945b00ba25c4147862710ae33244ab48a3a0b205644c48a030266278c354872b11fe0e3c5ae897122ae228c43286c71785455e04a89d5114a2f0e794893a96bb1cac3d28133012a2f0c1978c5716ba49ec702909315cd342e68588a4a1870bbc14780d4a12b25ac495896310c72294431908695cf34ec11480e482b3280c82c87a51be641643d2933502b2215e30d89ee82b3416435488ff0792267c3d283bf071e) (ReplayFast.packedGroup 6 0x1d6c4ef858b09c213bc3f489ce90731e7476886c10e6d059652c8b2f140600d409988390c2a05940f7c9e7147e27620b2caa9165e0dd452c8a03115a1d8c28f81330eb600d4370929d08a61964396886916ca0a446d3902f1cae1764abd85f101be2b2c1748325054e22cc55280370fee10744238ca903de07ac0b281f901760d5400d838f01fe21cc1734acb8be2176401a8acb1efe32a4b34841d05c2057c3024acb83d60594676835490732aa452c8a03026600d43968b65165e0dd43ab8d3505d227f494e876315c2369c32c816d1072395a554c29116a222a254cc3351bf92a0614b922f12920bbc4944a4985de29247224a5985221c9445445678836137c25d84bf0e32147c2b3860494871f0c75a4a3984f643e2513c9cf1c36285a510c019002a15aa504cf890ebd2696313800b0a0600946f8491d86424572485c36f1579235626c8f0e9147126c017487d81a62a6243acd33139d1fb67f985950a291d1e72e8aff0dbd1a8e2ff976b0d451d0e02c8b368d93191c20d88d3097a016459b87728b3315d42cc44b78cda4a221c5c7f70fe621d43f684b70715162e52c8763142d10b62a180d30b122f9a1e7c5dd19510e6677c8e4082ab001c017815513fa2714500947b13aa27bc144c66d19e90556501802f223d02f60038a03051213ac3e480bd005e05544cf911f13122ec4501436d8cda51ec3af4289800e00bc14487bd1f9222643754289800e10b4026c037059d001e501861b000e031c026858b05120cac95a802f23ea0db4a498e8f2c3624845d183990e5a32ec8ec43999d1e1b8450094932c36248448f8ba3165e353c667907486db13ac67f4289805e001c026858b14060f3c00380c705121f24370804d0b16280c747961b1242247c4498b2f11aa333c4fe4289800e01342c58a032ab6031c30d8af7079e0db44b4896b26a2258c295828886db456c4c4404d805e031c02685d90c360cac95a80310c0217fc0c5841903831b2400d40c7818e07040038a030732556c0178725079e0db44ba896912d64d444b98add086b2ebc9a743cf93ba283c4e6894314122b742668921112659ba1b6c43506da21f44d689ab126226d46038a8115b90db61bf83cf138e26fc32e836d15b90f3e1e78913121a2c047c880d912690f3e1bf9491222a275a1ccc02f0382013630d804c86db248448f8b2f0ec2290c7c889cc809b06b42ec804c838300bc0e042d9927e26dc93c898c8383280c1b6955b0c36001c1e780c7038227744c889cd1286133486541c1800e031c30d83cf0e86352c501836d03821674aad82d9144e1df448f8923165e23942be895113ae19744d6826707311d0e9c5874685b30db45018007018e186c1e78d4b292a24845d1891f165e403416c86fd123a248c472800d038213acaad82670cba361436d46fd93ae14ac4e342d98ebe0b641ce8747199e271c88b893c8383556c3708a391a963a3ca4a8921123e224c5d18b2f0382353c66789e486db186c00383cf06d91a6e24485c7883210f21e7d7b3187e2bb21b6c5d90062186c30085ff0316060c1e784190036018452b8d4b018e001c2ec80310c3618042ff818b03060f3c017800d1406267c1b68a011366171c329846b087613ac6d28e8f1cdd171e354846f0b8e10ec2758da4879f00bc8c98e4686db267c0f582a326ba5bc450089b313fa0dbc4ab826712162622063c0070c36162c2ec80c7006217fc20c94f684e346340129192818f001c2c585d90c3600c4017804d8e861802003ca030c36001c017889f2ab601340638e8f0d36524c1b6827113a227045558c5d01b109c6138852113b2275c4b583cf18ba310a138c305139226ac4e3894f12d224cc4df8edb18c2099c09d88a30a4e2494493827111761f942d88ebb17560dec913469b805e01347478a030c36001c44f955b018e4af44fe8d4b292a248c49388e50fca1a6c37e89a5135626044a78969073a0bb41338baa934b14846c8896a8dfb26944e0469b809a031c30d8007005e227c95e8e8f1406352ca4a891f114e1bf434d89a59b2225b244fc5d918ee1a143a1c8f50bfe3eac32a46fda57a352c017804d1d1e031c50194951242247c44988a71a661a6e27c89be86db3a3c1b689d1138224dc4b680d91502301a1b6c7250ef62a040e0d4930ef6249445d85af093e2882063c0c7009a00bc003861b14061ef47028457176a2bbc57b869b166e0e3c28f80fb2ab63a3c6a587851fa6248419b889310c2524c6ec849f12d21b1c49940d186fa2702063c007133e0134b778a02809b186c3dd906b0099001e30d8007177e0252003ca0300ba432430d80070e2a176c59490a5018e2bb418c91d9098e01947478d49113e1022063ca031a960db2003c61b20f63f0c00382b1056e453cb0b87710e8641a2003c05d0c3641ec4c181831f860374864914f059e0acca9082e902da280caad805d133e4294a3a80c729263a3c6a580d10dfa24844918925124e2c044308ba311ca22ec3f292eb201a001c2908bab04ce2542003ce8f0b5e04ec0e0892d000e24d24c1c5d918ee1a14bea85ff23261064012918d195123e65e4841b09ca186c97b47678662411401746d582be30ea364d14f059d16de01b95208acf19643b34541aaf617c41018f7f07290abe0a58e1282ab13ac1958e032ba24214baf82cf06ce392c0a99763236e)) (q (ReplayFast.packedGroup 6 0x2c0447e8b0906524adc3998a190fba013c62189c881c700144c48e570e66038ca7c8a190df2277c43a8a2718191be63998a191d1e02041ef86f90f821bfa43ac7c127021baa37fc3290e422d0447d8b010efe0e3c8d646f98e66286474787210dc22d0447e88fb120a2d544538b0111761dfc69b83af0dfe27744e689eb09f63b6c37c80e11b151bfe2e589c11c3627422e5cd371a8a3fc2080c999132e307c4cd40e3800a262472b83f50b9653e408080e30442089c88145cb800a262472b83f529f204040718287076a172a071ce8f06521c843998f21143223f447d8b09114e2c04071810115e60acc01b80530dfe223428f8875009d22363ba8b370efe5d7c5d448758e421f7486989be8dff27b45488ad882033c8447e8b091d1e04044f68a9110e9040647d8b010e6628643908d890efe34dc89c899881c71c8439987cd14061dfc03fc38f081900164c48e5707ea054c27680050fb61bfc00c844d091201fc3e5888d236215bc595828729f20ca414b83df0e423c8447d810116020d1c4a8840b01c60e3c3bf8de492a33c8447d8b010e42277450b93a11a6e44e2071cf2111fa229c5978b0901c5223603f87cb0fb61bfc244844d000a13b40a989891cae0fd419482970a3e15542318f210202285421940e38ec61d7c071888d1e3d038e0718950942b0d1c79088fd114e2cbc58483df0c12254450080e3957a1d7c50a8dcb137e4e9407184fa942b2af42658f1092a3285c4e78e6d157a22362658ed880ff1f6c37f848909da054ca38843306521f6c37f84890fce15540a984ed0baa147c72b8609111a00dc059812700fe5a9a3edc7c31d9d1bfe27694f9000a054c2ce89891cae0fd419486ff091e46ec74e856b24de014c3ed46ff865249bc37f89df142e273c50889f90a5632d237fcf2111f62c0448188e511fa2cbc5848d43138a132c37f895113ba27644e98e3d1eb25d5c915866d0ff622243f7847d20651bfe2be823a820323ec58088fd165e2c2437f810100ca02cc01b8a150ff237a44df4a1594c62c042658a151332444c4d34a159a860a4c722909d0afa3b843fd83f113b11bfe4ef8a17139e0b0e29591b282032e845318f011332265c265914c800b001484494f526fa16744c48e5707ea3c8447d8b0102021bfc6a18a028203054c00284ed05860fd472b89890b3a4df476894f52112040401384830b9e147c194926f0fb600dc9d5888d990a27123edc2b901665d7ca3e83668203040443e86ff9e4223ec580890311ca23f45978b090dfe269c4d4894b132e268c91584cb1eb218443ed8a4b111a11f4bab8f088dff1c84bad42c3800a262472b815329ea4df41fa8329142a3c8447d87212eb6267a0e1c3b51b2d001619485850b12009c51c84ed02a63454002856f26fa262472b83f50e421bfc79088fb160239143bf838f1e42240c3f08a150816252c4cb89a304b21bdc30882c303853c868968a3b1e3f253c30889c8942b0ed41b0824308151bfe39983290b0a16240138a390ade4df4276815307ea25844e78a15099623f437b8b0900ca02cc01b86fe9e232d0447e8b091eb23b62787d1cb10f13c2681a8a6c9d9f0fd419481531d9d3b6e29084d50fb9395eb578e569da312242a285ce98ab14ac14448738f6e054c4398c549d9f3b7475bc76f1d6710541148fd29d3b13b40a987cb28f228e42078fb92bd604a42cd42bfa29a0afc6f44e6788620aca72bc3f512ad39063db8ece8bf73f540c38d3a81f31f140178543154213842478f1f01f217ec7b34e138bb656fa6f8c71709be3c9456584b90bae006c02a93528557132c4c0423b974208ec580872905561dfa6ecc3190e2e00a48ec4003879a0d8c6b480029b8f3acc4b64da5914e13ea6c8c6090bfe28726c2c203000535be0108023072a3cf269ac16313fd34ce31291e0873332041cc4d1994a21d243bd4d0d8cda2782004cfe100112b463548ad097fb23ec5808bfd15a5341e312848f1a4a2fc414186bd2296009a3b4c7b323de349c35e876899db12545124cbf85060ccc90d4cbba1fa006a420c333108132be3e18c7f8ede3c2c3b8491d85c224741734c6b844a334a34dc153063613b430f87010016374cb2880750d36006c07e8277004e120c74391b098bb0c5483f4be7980e2f9a61fc1892a0d301e950817b0be12f9e02b92a1030a50725dfcb9500352ef639792b8975f14845fb4bab8f4a001a5cdc60f18292d6e6d7917c96af40744714b299206216a590d1d104d12bfe1848cbc95ef5d24b04425d84ba1b6212fc5d904bd17160a585c5276254c2576c32921f12b064f684d5139d01be037979d15812b2e26f871716b52ac600d8f2516b12aa60668a96954b3c9400d841722d905f62ff8601083a05f40c38b570035230646085e702da429a19cc62706722ac400595891e22006a50aca151bea284252cc4df237501de03b8026810f17640434a3f939222ce33689c290e740a47dc48478f6642a21a0c8470e5e0d02423d49711511fa6247965a8b171764b2044ef83de0a4444a88a883e315c427c41ef89de0594597929d29a207c409988690cb2162c0f7866d13c228fc4e9458b8e5604cc3d68bad0d6e1e741c781292d4207ac3298471159913be52c8a0283e329640f8416594b207c41ba8a5902ca13bc099875b0b161394370458b965e32fa277cb2f1612) (q (ReplayFast.packedGroup 6 0x37ac3958a030e3a1c544b8862d133e10b4013808708ca01bc37691d304aa37da043c5050e2e5a74017842d004e1c54b84405f82ae03e428287172d3a00bc3958a030e5a1c5402f85f702fa021c47588f50ca21b2cb84964b133d03e60e782cd0c4603e20e7c6570f21055e78e872b140607bc0ab876713c61b1c4d9415783de00bc272859302ae1cac501872d039e17b4a3a8f7d17d652da0e7c2d303de3c743958a03039e278c3e989b31b261b1a0e7c72d0e5600bc0f782d312e2189c0e78a5313663c743958a030df208fc49b46f99e3a1cac50186c7952624ea176ca9312550b4e0f7802f0b221cac501872d0e3a0bb428f854d05a61b1c50089b312e21afc4fe46c7805e0bb49cf81570e3a1cac7dd899f03f607bc3968715145e3722176c1ef005e13942c981570b223c743958a030e5a1c5c25c803705da17b4a3a94b7284a24822f6c02f0e064812176c97114022f444d941ef805e13940ab85910e561c7438b80cf05da07bc7dd899f0bda12e43dc8a971f0a188484545ed82ae00bc272859305da1c74067872b03de3eec4cf887d0dda0ed40138445071e280c38a851f273e387c9fc86a90cb25cc450041ef85da00bc272859302ae3c743958a030e5a1c54680897113c615dc0f7939f04fa269449d806b1492267c43e86ed071e0ed4363802710c2387c49086a90f0107be3958a03019e00bc2c881571a02278c2bb84e505da25c43138f1d0e5a1c5c25c87b92afe267cb438445074e248448f940b10c207bc005963e85db00bc27285931c560bb22c9c7170a962d62176c02f0b22278c3b3893b02ae164c4cf8f1d0e56280c176892110c2112c17cc2f912ad164e01784e50656438c06785911c061ee4baf9645273d0bb63958a030aee1cb4a5b9687071e20fc7014157805e139417681570b26055c017859111de1cac501872d0bda147c43a45ed805e13943628717096a12e4a3495af005607dc0bf86f882af00bc2c888ef05da188427286c50e56280c396871d0e2e055c0e7979f1f76267c2f688750a3e1fb425a4875a9a221d43af45ed8e561cb40308ab682af0bb4310802f09ca1b1400a872b0e3a17b43e39161001a3eec4cf887d02ae5fbc126c24d004d17b6017859111de5344272872b14061cb42f68875921a2c04439d4d717d11f6e69889ae8bdb1c5c3af87610a3e582c3ed84b88b270cac87142ed91de1cac5018095005e16444f185772c36247c597892110aa231434e953f1546032c27286c51e3a1cb438e871710e625c4a8f8ea726521d84147851f096a12e454b801d006e3e14015833703ee1d642c983ff045a05b415485ed05da2552439c72b140600bc27286c51e3a1d9c49d8a9313660cac15982b1100f05fcac847ed9bfe1fb23edcf85152d1ee6017872b0e2e1c543dc801908864c3453a850d1c86119456b802b21a91ee639587170e2a1bb41da83b7004e5f14222969e8e071c5c6778aa88dff185434f8b3c8df31cac396871514ee3cf232bc2cd2f3e1b322cdc4750b3514162a1802e85a725bc4c38b391362255416989f685c325c44ab8dcd14010b0617288e905c1097639786b7104e0f448df41bb8246402a080cff90dd503a632b84711ee9038e59883a4801f1ed4814400587ea0ca4002803529f2003c3ed87ab10ea1bac3b7814d1d65003e72b8989000a53e401a83f50652020414b83df0e66038c50c86e1168223f458481bb06f20974160838f02021b3c3998a191682241445d88fb1742298c3908e8d13c614143dc87fb11121be400780e922311be63fd88071682241445d8d8b008216bc3ee8eb0858300d43da8905117623f437087331432103c206812d028e09ec01386bd0f4215bc2d782c086f31ed401a8329164a0ee47b28daf028e000473341bb8e6628645a08905117623f458480350dc20f7c79b81bb06f204041dc83610d22102c09687028d23090c6c643798e66286401a86e10df23ac20ddc8fd0dc21ccc50c81bb150e3ac20ddc25d120a22ec47d8ba111fa2cbc3708733143206ec81883790e4213147fd82c1950e270212ec8fd165e1b843b181bb91fa2c24370962481c753e41fa832902a613b43db8873006a3f4c3488eb3081e2884aab8fb90ba1013e3998c150376256c5cd89f2800b53e407180051312395c19480810e421ccc50c8a03009e2d0447e88fb16121bfc12e88a92eb22e84580873314321c8416089c1111a27aa160c57716e60b04262488d9a861ccc50c8081052e14fc4a883ad0ff622324a8c7331432020414b87210efa5014446c807223509763998a191682241445d88fb16aa0f7c39086f904b91bfe3998a191682241445d88fb16022d541ef87210dfe270412e857717721dfcb02838f2fbe5b5a37fd2b70e6628648d046f9a56e1f7212ecb01138227347ec85770b95013e72b8989000a038c50183f51c163c8447e88fb16122c04027823b0a3e29ec12e86f913822ee44cb46f98e662a7a12ecaf303f6591211dd3811691013e1fa8e5701c6382c0028f2111f62624501804f138e27942bb823a809f0fd472b80e31c1600147908905117623ec580890311ca2624501808107be1c84027851f0eea196437c83ad075e1bfc3558c4312a6516412e86d71112113c23e46ff8e6628644f394d5139214cc29b917e8df343cca6a877e809f395c00280e314060fd47058f2111f6) (ReplayFast.packedGroup 6 0x124c5ce9468884f124c2c284e30a2a11ac2e7441f840633c219eccc706790db60bf83171ccd0ce633586690fdd0b364f495a70ae200d44ed42899d262574567898e83df124c54b406f83062bca02fc7ab077231fa026c1ef140201bc4f1804d13661cac78e8a03174e247c59782cd0672017c2928bf312e1017e19c828909d21cac02f8f1d14061c5c4b58bf31f4e2f4219cd04705110b3678e872b14062e9c48f8b2f1242224c144806f03de017c3708bf3059a25ac4df83310992545a166c06f0e5607bc02f891f0dc20b32170c06b05c25b2c6b942898e5a01bc395804d03de294c49d872b1e3a017c037804d05c23a3c38e82890a4a278a170c9d1084e26b2144c9e301f301ac26890ef227d01360f78a01009a03e4395805f00de3a3c78e8a030e3a278c2928b99133e0a2426890e911350a26395806f13c603e429282e100be3a3c49d85912f3e27bc14489fc865f22e42e542e180de07bc395805f0dc2013407c8f1d07be280c38e89e3138a07062648c6d01273e8c24f404d80be27540f7806f1e3a25c4500804d0126278c45282e0812701bc395805f1d1e280c396871d113a2e8c45389212d0e4f2c4f1404d92e207040f7872b00de017c7478f1d0dc2024c87b872b00de07bc4b881c10126017c3708a0107be3c74501871d13c627147d1804d0945024ea49809302a90b86195904512750b4e685800683830cac395805f00de3a3c78e8a030e3a5e7c87184c709ca0b4c0e0877b17be247c70d8d7685a701bc02f81ef0656438c27286e1098e5e7c78e872b14061cb438e89eb128601ac4528d73113a2e8c873966283830704354832b21c6139426387c70e2a0b3c158803705c20b4c5bc86591a665d7c32842d38656438c272979f00de3c744e0893305a618ba170d4d116f227120e0c32b0c421c5475292b5291e0702169c5250e56017c03782cd9d1e33520f7cf1d03de0a4c4cf805d228907be396871d03de1cac02f806f047f3a3c6518a0283df08fc3de816300de017c78e872b14061c540f786a901964f7c3b882cd0116017422b8b85076a1bac4b8828701f6105419b915a859b01bc395805f1d1e3c745018bb1133d08fe3de8f1d0e56280c1c783a718fe267a0f7c72b00be01bc7478a030e3a4c72037c05f0e56280c38e81ef047e058c8b580cb00de0b3411f81ef1e3a1cac501838f074e32bc4cf406f847e058c03781ef157e1cac05e9144859b447c98e423f847e1cac02f81ef00de3c744b889d5140627142c38c6d12763c0c19b8a01223e186c8b182cb93fa095662a89ee847f1cac03781ef06562afc8b1815483df01bc3958a030e5a27144d996cb03de24ec32b89fd047e1eec6c980c712ae27bc7d6906513f508fe3958a0300be27544e289fd1bd2247c5978a0106da3b344f789712c1a001a0f7c05f0e56280c4ea86bb1e39073e1ce806b245a35cc4b5419b92e2447c5b389b282af0b844f7406f80de055c0cd86cd00de055c270862119fd066e311832f241d055e037865700de058c39584e11e3a280c5008971127608fc0ab89b282d75e7c4d94157a2c21e4207cc05f13a901be270805f1e3a1cac501872d0e3a1c5c0378b27223e26ccb6c839d123e2cbc07c897102ae0a3c175851f097200dc39f8a0081f301bc3958a030e5a1c7402f911f2db224844308f1d13660e7427087170e2a39ec07c84b92de624ec035927905ea0b2c4cf8197154a56440bf90ba81f305ac07c806f0e562c9c501872d0e3a017c2c8911f2db2247c59789b30a3e3c942598a0100be3c743958a030e5a1c54acc93271ada5344030919327f105ae07c806f0e562c9c501872d0e3a017c2c8911f2db2247c597892110c226cc2708f1d0e2e1c548b684bb0a3e3c940ab8057127649e44cf8a01264e53440fd97091e79055e4b88bf3140103e6037872b164e280c02f911f1e3a196407c851f140626cc9938a0081f313842c88b272daa03e411586590e56280c02f911f00de1cb438e8717096a055cb7990a7039d055e50189711d4e280207cc7171e4a077400d4087ad9626cc4ab89d51a2637a2037c59100de0cd44ab806f164e0cac4b8871d1e3a27f450089ef0cda42c2037c72b1406017c5938591223e01bc27087c90eb2182438e96c71242247c4628abf1402255c4f789fb2a9e5d044b8406f89c21f243ac859115961cac501805f164e447c3e484e11e3a1c5c38a89fd140227bc4ea866d00de37dc35496012652166c28f9667096901be38b8cf50a3e12d470c966680bf00bc395872d0e2e1c540ab850515425c54270805f28d256bc069806f19a608ac1128361010e17dc5c4802b28fe05aa043c50104a242ec55a406f805e055cb8a850500be51a42708aa1224e2e2404385010d9a01ba043c0f50e2e39fcbca802a80df017c0ab872b14061404a65405f805e055c55080371e3a1cac501871d0e2a01bc0f78971051e017c043899f157e26cc175886b06d63d0202fc15701f237ac02f802f2e2a119435382290cb21cac03781ef12e22a8401b84e10a0a280c3968717157e0ce47c28b1d152e15bc0cd41ef805e2a84a6c959080df017c0ab80f90a0a1c5cb4e802f09c25c545508deb0e561c540378e7b26fa073c28695910886006c0bf855d1eb9073e395872d0e2a119400d822b05620ba4195841e80df017c0ab80f90a0a1c5cb4e802f2e2a)))) (q (q (ReplayFast.packedGroup 6 0x280c24d893112fe135c01782e082270a5c50189e30a6a12ac0894093809a5a543ad8a0313c614d404987d31b1e12ac176811382262fcc929914881270134b4a89e30eb60f7c16984c70956024c70086d28127352c501809313f91b4e49589632fa2227488b40938a6a024c4968f132fa21b4c62040938a6a024a3ddcbed22290dd61ba899f220a1ec4026831f0c824efc5bb847525c51a667ef93dc87af0f5c51c409794021eec02684eb2632186c313809717663e040998d4b02c63ffc54a40979402013427593190c4e255c500816313fa3ffc19d89fb009a13acaef8bd72632186c0998a0302c6025c3558b14812f04cc50186ab09d6577c02693190c36025c4d9433b809a13ac98c86270c3604cc0b18d4b06761a648b58a95931227bc4ab89fd12e25b344fd433b8266352c3dd804d09d61d5498c86271bd627545018163067601748329475019615f485f878493b33c4c3bd496b8b0234dc52541f38342107a0ccc6af033207ca475c7fb17fd1e368e78f008e4f0134272907883ff059c0ff81a685a7186c393804d0f1a2a641694727809a1f248b240a7809a3aa42788133006a106c808873f0e4e029c47584bb26d625aa39fc4e50e7d275e2e491d89073111c329447793ae20e423b49d7877e1ec409989ac82bf057c0d34935879235a242bca2d1e4120fe84f89e687a70dbca90899f07922dd41e98b3a8fdb00bc2499618884b013421247398aee15c4378ca030b7300d44ea44ab93c6109c2bb8a02884f278c01a86f0884b1e7c3cd83cd0d7a1fb2211c57113c507be4db82f71319014675a81ef08461dd469d81fb1b76440c1fd80510565108e75a868514aa1a2c73a80591c560fec41f82b683df15345a480cd03dd026602a809883c717643428c770bfe107477a8ca91e5e088c69d401380263a042ab877481b70e5c14891ea80e327e450591b91421004e54d8e8127e2155c26387210cb22a943e187bf00265c0c25a87190e2e17c40388d4701b6015c0f189f9142225ec520882b11fa2584454800b051e33044c98c7103420c8443d41e38e66078c77c8f77143a4eba0f1c0db00ae3a0426387210e66078c4db8b1112ea2764005857d14fe26340d0832110f6594c5df41e38e42290447e88fb11a22c04836857d10ae476c4eb40db89a6172c7458935128a39dc305857d275d01c62698e8127e21c8452a805501ea172c7458931126a251474f8a410afa486449740139d022a943df86591536004c52a80550b966124745401388ca12ac7408aa50f7e1f0c32c8a9b27e2131c3998d47153e1a846bf9589045208ac11281e3002656bc50e87210e6628ec47e88fb16c62c045549542802756242ab875b0e66332c06d8071072a109c05080130875078e3df87c327e2155c23c8423090610942dc8dff0a2a2a543998a1d0e421cccac28a3b11fa240c47d8b6311ca2c04aa1873903c62c442f295590dbd1ce62f2896f0e7206843164aa98bca3be42044aa5a0ae3a0254fc5cb1d1646e4269893c95373a042ab84c715361dd42698b3700aa33b44944a9b9d022a6c5c38e810aae3cbc9f88719092612ac302860311b219ec2698659166e182402a89351262251449e8e8b0d56246a54dce8127e2155c3908b870be2191c3ba867b09a6058459b805501ea24ac4a28367007224ba254c20909521dd254bc55f1a76153454ac0db19952a4620d8f9b079f1c6470941f98abe34ec2a681f9079d216e18381711632216a547c1710c1e0c1c2f5c5eb152a2ca2545c719097102661998098890346e44f3422780160cb47d88ed483cf01d413940b580160c84240801b03ce0684ba480b483cf079411381e68903105c240843c950f0c846e94a7b8702499c6ea4a7796122a9a53acd97237d294e81d8760947b07ec8ba41bb8f6204cc0268b252c5e06ec88242afaa62121c15780269473013418f8b7707662d6c45e4a278cda099c8914093a0ee024a510cb571a21285602697ec8da722dc36949f7875a41723eccd990fb11c9e0268b9d0be200cc7cc410b8e4e042a063c7c51a3a031a018c5d9006215024efc3c92dd24ffc093812325c920e60268133077e20e24eec3b906c1008601280210b29276e7d987ee8d2f1a5c8c749d38ade146474749d189c21f145b549ad809a406a4d2d60107b1266632d89b08e7f106c5e490070c3610e425f84950e7d25ae38c8b7e8bf7187c2b08b370bf5254654d85f091df009435e909891d7006454748e98bb2398246fc3c927262dd2446c76b1516295243ed32b2c1121d64e98a8d130d0bb6176896690d7555cbd442ed85da258a42ec937130a01ac46f47ed809a16540138c891dbd082625f84bb1a7608242f847b980ae0cb451e97b48f232d843b98d3b05020392306c9fd0c1a255a24cca93093225ec292803512d51e0602684e115c91d9e49d89d519f6262239fc0a700191cb642e95068e571c6491e85f08e3b062430f8fd48e07185c7ea46f9af2625ea376c05501fd1b2e27384be8d8f177432a46bb897a2e3471986048a0b032c28246a7804a0c6ca1e8b968caf12547a1462f82de0e1469e45f782f64a6a2f6c4d31275172e26989388b3703c44584593aab64eba2c8c665185515769d58a088a1b034c2ae972d006a0d8c1db850d03f635ba2aec129185d143624980231b7e539a282ce39140d14065598ac6885b) (ReplayFast.packedGroup 6 0xc40d78ea3158a37f46a580332ab6021c4fe8ebf131100ce30e80330bb205f2043ccb12bb224f456d92168063021c15d81cf0f0204cc50184e113fa255c1338165133e094428f803117e6556c4fd89150cba239489286db0c12169c23c841b27e610f2128c1331406073c3c089fd12ae05944cf8087006209420b2c165160909464ab82ff13fa0dfcaad89fb0cba524489289130c1221544044087839e1e040998a031a9618b44cf8251010e2622128c04d0a865c5424985bf0859073e00389c4837710d46f441a98afa2fa20adc651264a1c320aac14900ea02da049d22f1502251a003c49b05961d6c04984eb0266056c169804d15ca126c0aa80071fc6280cbf684f50352259c4958963099a073a0d4c1a9126224b41ce8ecc835314ac0d487fd225d06a6636897e82d705c477b415b8126126c099815b005e275450189fd223e09520aac04d169e05520adc04d02331f148b340b3835209446b440938936024ca4981bb13c60464255815b07a5024e0dd89e3012600d44ea811902d60b84255815b16a214d4026833109e23aa4acc8913122e13244498ba3117602ca0ddc16b01262e04278816b01262e042638b5d13c600d44ea811905c227f45a8861b12763d3c4f7415b82d6024c0dd89e30a6a126c026815b084a5f3ca4983e488ef00348e69372884b04645a884ab02d6024c01a89d513c614d4bdb8913122e224c5d188bb084a13c419884c9016744fc25185af00ca00dc09680b2884b14d4bdb89131746126c895415b93c614d424d815b08ee524c24f82e10232024c01a89d513c6223c4498ba1122621d464089fc82b7013424d8093006a05ac9b284250eb606ec2b197cf0c361b942ec8b9d1b86097c327801b088e00b487e802302b5109604980350936013421293650d861b0401383cd158d11de026849b012600d40b593650662399a212c16b012612ac01a89d513c6013421297cf01f11096049849b2926278c29a81bb07cb127c24d949305c212ac08c89e30a6a223c5848893174222dc489900d13fa16bc8f988ae85c305ac04987ad1a5618845ae83e5084a36fc17043e582d6024c255862116ba126cb6294930232278c1e9c99f0a6a42f4489883d12fe30c449842e1809a1eb469384250c422b348058485287105ae049803513aa278c1f2816b2f4e32044f7416b85c20f4c0b589fc85c325c44f18093006a0b844ea43e587a6024c01a89d513c601344b882e10f0626ca170c4c905c10f4e4b8893b0936524c08c84ab012600d44ea89e3252a514a170c37f07c9046617084f10232024c17084c70956278c29a8375136652246554375863e1ec4633862108ed046604985b7023225c41bf83751365046601a831907a626cc1df87b1081e04645be45b789e20b821f2c5350f750b861708093115a0f94255803513aa278c29a85b70da6582caaf8b75017613ec44389fd121a3202369c03507a626ca2dbc093115a12ac01a89d513c614d402686d3116e16dc447888709f602ec5ba960b06322402369c03519aa27522dbc4ab012600d44ea89e30a6a16dca29837f257a24c22dbc6d309ae31e425185b712cd1b4e26484a3006e548495e892a85c3024c01a89d50956278c29a82e087cb024c089899f0f5a2dac01a849b0c421d641748325292648e2089c7ad13be1902049ca030e4a0f94089969301250f96049875b1406278c02686e31146275436983190e820a5c2b9853517b21dfc69b8581147222dc2d783e50f8d28e629a97c08f8f44547ed8913122e224c45d84a318f246bc02046d392e2278c50186e311461b4c4ea46e389360b2c4f18a030ae6024c3ad8535009a313444786e312ce0c64159803709461d062638f8c8dc7278c29a849b111e044c049804d23fe2bd2369c5730a6a197e65b8bf285c332dc88a411393c614d478989e3012612ac170865f0226280c29a804d2c3625c4369910d17e6267c4d98b9d1ad20c7c0618b768da7126c01786e28227126c01789d5140647d415d853512e2044c2648f311a6e1b4c48988931746514c8e590248da714d4026910d17e6267c4d983611ad20c7c5bb93bf04020d8c0d397ed22b9197e4f1853514060e3c78994b687335d24a0142e18eb6126c0aa8a0323ea12ac4f18535009a1324bf6893b2056278c2648093140614d4a5b838f167601946398d5a859700bc4ea40e181c202fa089c0cb195a5eda049c2cb093600bc4f180930226188450189d50ae6352c29a804d15d21f1cbcf8fbb2926267c5ec877b0efe1aa41c79269050209ec32f82e0831b224c0c642e18ebe1964383848b090a006c01380c506c50b2e4f18a03093600bc4ea85730a6a3c4c5f441c19602221c86941139406126c01789d50ae6001c16540f9a9a23a6a049cd4b13c6280c24d802f13aa03e429a809307be07044c4409381f2024c313811309e2002c24d92d681f3126c017804d2fda024c4f18a030eb6126c4ea857301f258e4a498d4b05c21dfc1c786d30732522c4958f4f12dd1b4e6a58a030ae6267c72c8e45131a3d3c4c3439986c65d8c16742e18936248448f8ba3165e0e646a740f993c6280c4ea8573009a5fb429a8d4b05c224c407c897e85c3126c3a0409393c6280c24d804d2d2a024cb1c811305c200bc4ea86d32c1a258a369c04d2d2a14d42b9924d124a22ec63c960d12550b86026963913c6)) (q (ReplayFast.packedGroup 6 0x34b47428355032e07d2085c10b051e06c23acc28f21391d1e24786170e0d1d0610081fb1b0a009c2208cba88ab118422a470f8e5e491a382c3b51c910f063e58487004e4b2c1e0827b22751bee141832708191bd633b8a6c8dcf5d8c45e46e38f8645ac3b790a304562f72075c0eb11611b4e24487e683bb38ac2aa83d30f9617347158283081a0ac4a1e817b299217c40ee43f1a0be1fec1f8422787ea079e27382270f7102d6273809903ce133400580b52815133627386250999079e0a381e68d9b0a0c87c46c3a91e52022cdcfb90fad113e227859a84d703b41c442318c3e176487541b98f521cbc76b8e288207225c2f240e786d60a441818921123e249c42a8b5510d21f9461182a714760d54ad283ef221e0fb40dc80e70462040c13546bfa37e452c53844a5894a517402046a59eb229ba057c333008e02ba337d0511259197e4e689cb181e26aa31ac913121a2184580877f1dd907362b78e8f273e0732311c6550ca25804535461d8bb63a0a2f5c5f1096a12e420b95948b8317c4ac945bf87ca21e2197cb5507ca0cba228c8b9122624846a285ad0ebe1d8c7e584508b67139c54845ab8e5e317c5e645a98306399a2d1c81f01c104063b88035192e311c3758ca10202585c196975e8b3f0ba46b3839b8c6a0e6a2adcdbd27622ab437a801a896f1fec1c087ee8843054c18b83b3081e1f2c59943fd8a3e1f721f9c5a30b3e43d21bdc921124e2d543f28b410b520fba060c37b018227fa1bdc1af275627bc0b882ff0bd503061bd82ff13de147c1ef803102c6278c50094ab0a4a14e429d89c513aa00d45018dcd07e621445b2885510ce21fc4898a4d199a53443fa8cfd1046267cae295a51ebe03021f9c9ef06f6058c50083df0062278c29289d529562714249837f02e20bfc28f900905590dee4f789fd08420dec4ff882b0cb212dc8e08a0086f727f40d7860d0a3e0f7c01889e30ab6280c1fe85ab04ce05c417f81af07be16cc078837b203a220447183f31aa209041d08e788b670d6c80b88808ab70f7c01889e30a3e00d44ea85251402135e3d28770884327f44f781af0c1a288428f83fd8cda30d450040318062025a1c5c081014e27bc4d989fd0266278c02689c5000e28043d28d931be6255c30693f713122d44133897105d60a3c0b8838b1102238c61383fd0ab635421fec777019618ac46e8dad16be3e1a1c5c971051e255c4f781711366231441d88551ea2527c6538f171eae0e2a053c9b3014e27140038a0107fa435c49d43fd8266278c26b813b006a001c50087a515de275429089fd009a12ac4d685af21060e3c45f89710fca315c9ee8956814f26cc053893b07fa1e9453343fd8266278c01a89d5140214941fe40a7a1ae26cc09989e3006a27545008525208e25c45f989190fca0dfc0268ea313fa186c95e80a708410ff609989e31402134409989e302760ff4291c4ab0b5d0ff64fe8007138a22dc46883fd13f6032c7da43fd8bb21b9485643f993de001c4e2804d1e76424c900833112ae32cc4b843f78ae2348a1e1c23705961ecc20842cb8f6609ec37391be846f1ecc09989ff0e420ee41e083c3077e08dc4cf8fb9004e26240a983fd0d7a121c149893b0e1e0bf430482cb0b9a131c60c42cb846e05441e083c3004e121c1fe91df16c22804099869f13de1af46de83bf131227fc0a9893b05fa0fe43528bdd056225c42df8bf112ad08de1dc899f077e262414983c10786009c2438fb9071e1ecc09989ff0baa08dc271893b05fa035211bc3c10786009c35e84870f663ee42e982cb1402175426383b9133e0efc09989ff006a08dc4ab8b1f05065da44b88cc7247108de01a83c10786009c24387b31f72174c35e82cb0baa0efc4c483b9026627fc291846705f6131c4cf8293071e28042b5823701fa25c4159832907ee46a438788650c12241c60a4523826627fc1df898905f627141e083c3004e121c3d98fb90baa131c2e986bd0772267c01a89d50e0e53ec30485c1182a280447e8237161225c495b9112846f131c14b84ed247100460088f3f0cde11ec29187470b5a16cc11b8575027609a4401884c8b7f05c4341822513f631944ee88cb133e2c6c57045b78c2e106c26f848f0b4e10f40c3800c84132cdc02a82088b4f185c20d84df091e3c946768b528ac728044f18d7912262d547e644eb93c6134449d44cd816a2fbc013442d8a5213e2212c3331bc10f9648288bb11f62c0478d43d386261234243943d23890b8626c904a85a7278c6b589c485974eb469c425585065da2128c40b0df6103a0beca03010e1d6c14b817d1f76267c128877f071e055e6aa84b902ae12ea128c0871366124c4ea89e30a4a197a0beca03010e1d6c4d9837f052e001c026905b04a2352c0be849310da27545f48921123e2184597910b10b90946043875b009a1c1482d82e90956001c04389b306fe280c6a5817d04a2248448f8855165e2fcc28f84b9006e49044c4425197d2280a0bec02f1266260440d92a282cb061c7ea415788c637042b440c78a7230e2043c031136500ce2708ac5026601344848a6727e6031a018c1cf09c204cc50182970eb600c44f7808702ae352c4c4803317a227f401b866d20fa447c7534087806227bc0e784e11fc61afc36689fc806701343e286230ea100c61bf81331406073c270804d0f02) (q (ReplayFast.packedGroup 6 0x149417681ff97e626ca0ecc5f100625624b04812511cd06460198a0080fb00c44c4806327be0edc2f8813f06ce07ec0c8960903b2006c03e804d066e13a426e9053029a38d471341d98be201f42748f6d02cd06461c7958912e2430c49d413f827e3a7c2f8415789c2173a09fc04d0b2e2e7498a8a3d06cd044e53990fe80c70134249859700c61c14421979d273d018e28680350062239a019c08712e100c602680630062124c0198cfd0b2e04fc9cf403380664fcc03184e50226186c8084113822600c40198063064a09340268493288a1c6a089c031012a280401a803300c60c6419284e50d8a005412692af15420134249871b1516147cbdb890d1602280c1c78d4929dd00ce2828031012a018c02684930e3600d45e484e50eae188434e91271af60ecc0ff93be806314140898033006201341e48f3316ea03dc8be8f1905cd044e019803102260f240268d6916ea2eec07b8000806700c4019893500c600c4026803309ae0f2409985f102ce4b0c2728156806700c41e48191006600c4031804d0be2135c1e4813316760b8c19281570e9a19043ce8ac72015064601883c9009a0b6c01881130792360c958832500f2518c093941082cf17c42748dec806300c4500816703b20642126c063009a2a0a0c8c063009a587c1eb805d02c6491427281910bd6177c34681fb045a21ac14541d991f2018a0b3c0311402018c2b0873f00c649140b34195a0de27ba0b3c16700c600c4500856107ae01740ca89b313de09344ab4195883e07640ca424d9402058c4fe80cb0bf227ea0bed7df2d8d059e0188a0107ae025c4ea8a0300c601340b381a10e3621b46a4817d037e5f7c48f88a71d3e02ec27f41bf9402058c50180cb2c3626cc70e89ee82fb00c40318a010ac21cfa018c031009a0c7c5bb93bf0766360c019d4b906c500c6018875b13aa280c03180331d2226cc4f187d30a4a3b9c49d813b09a216bc45c88b7116a2e8c5978b01229a2fcca5b8065171625c2019c3230062018c15d81bf240200ca061c8a7122100cea68875b13aa0134061891f165e093401940c389563524a68875b14062754026877f13c60e3c292875f0186244c0328ba302fa093618c8d7a82fb27546a48971227e131c0be40c38956534459d8033121a030c4f141bf80c6141c3ad856d0a821c6402680310c4235ec27281bf27e6055c1e383c5049915b6283803113aa19646de8033121a2c04031804d1406352425597df0efe587c87e838f0c860da2283c063063218342b686810a0d1836031804d0e324c5489092c28adb150403143238eb600c40318d0b00c618545e484e52969030e2928c4c806735e43b0896d06fe26ba018c03100c63b94019403193de030c0318ee5006225c4191806313a227f2282d24500c50c8e03192450cda280c36780c300c63b942ce89d5009a1ccc4ab80310c1a447c6a4891b12e2141496185f11f265f7a061c0631dca26ca031c919138a018c01789d511c624545014063805e1d6c04b83d700ba275403180c319c60c8c47f8e8f13c6271429089b31e9625c2191c05d0eb6025c01789d681870c8c026802f26ca15b40d38063113e338c006863b0e961c6c1e3802708de10ec21b80c317b647643a687708adb0f142b6463b8c760c8c0318ce3001a01340179365113e069c3a583c7004e11bc21b8bdb0ee91d2e02682e7009a018c671915d06c235c432480c30e351bae6e086ea80c700bc3ad80970646275451085dd00c61e943a58a0322f6277c0329749071e524c6b940639442177438c805d1be61dc40318a3929720d8c032875b012e524c01789d5071e0f244a34a398ee2582407b8c4e94430c8c017875b012e0174026871b19c228848ec83250e961dc451c89d7871e0f244eb8a0294730b9c88081a714aa08048cf4a21805e338406149df86460d8462d8201034d27764f18d5b1389227e02e8323005e01348348aef113e2e742ec86850e96440406182e493b3190c87e83668647246402697ed06464574032875b012e022c01784d71fc6131c4ea9717128d0c8e48c804d2fda1d6c04b808b09ae00bc501805d06460b8c1c789d7a96e06360c68920928f35cc5014919839e280248ac0071402058c065809713c615cc29091f513b12426003809713c61484841893b1402058c4fe804d13de3c54480d7ed12ad0f5e3de83d691c7058c02687a51c51237614791ea918f14844e245eb9a7617aa356c6ad2fe90a960b8882b10b60a9407688968bfb12f415b85fd0ee914ee53691f684330dfc1818721181e2d046ea853b0a7223ec5aa866b160208645368da9073e292a45fc67d0bb23e6a457c5dd2519228e6a28fef0fdd0fae932914286b3423c463420f872e46f41f5881f14da083c1ac488f862e423c7fe43f396aa095a1bdc3970e420dec1f990128beb2e342fa82b690eb176c38a972f2e920c5c4eb48678e5e0c5c1e4908f16ea45f417144a58fe6202c252486580ae560a42ec77510770d840fd8d3a903723f447d8b2f16021fc43bd48099a6e3c3a401c7ab07721dc43b7940d1a751ff63d58e4f24f51f1e27385ea831f0adc1598327031d19a629c866914111eee33583771ba91ee614982d68ac3158454b43d19a123cba02dcec300b50d56a68921e83eb1cbc1e8879e82cb187c0b241b1920e1f9447d8a6311fa21a41c8829306de) (ReplayFast.packedGroup 6 0xc400e899f20c62c3a045c01d133e2ec44c440878062278a02ec0572a4100ce133801d133e4f7447b838f072e0dbcb788a03187628040af825311fd00c6045801d133e04cc501804d09c200c43e287510eaa0ba401989d1066251d46a5806310c2248402e8d4c80c700744cf96bf131100c602680311fce00ca018c033006226cc4ab82f3061626249cc893a80bb15bc0a2911e8063025c0998a03006226cc00e899f13fa0dbc1cb8957144e27ba019c033012d00c627080970b8600ca00ec05d003a02545008007009a2f4c4e2402d92424844620401d805a021c02e8063140612acb0d801d124200c44c4828f16a2200204ac05d010e00c45a8802d02c602545da880f08ae032c4ea851f14063a3c1c78ceb0f09055e19a8726810f00740268097010e001c3e48157138a0cd48334157809a025c00e808701162cb4304803116a200b44c4895702ae53447c789ee82af025c00e808701161f24533408b839e025a00ec01d00ba25c404b8007009a42344e2401d803a01744b8804d0c422ba202ec05d1365007602e89b30116018c01689711c0600740c481571546275200eca01005a12ac0318a032c36247c5978167065601340c6801d0ead059e003802d005e271c0b389be803b2804255802d00c618244fe80cb1406586c0c6832b12462394a7c800d179253440ab869d0dae275400e8d5e831b28040038bc2821705844384063805a1ec41dc89ac80bb00b40c680071402058c065805d012e042c01789d500c617844fd84ab121225c20c6c10b1389032629080c882333d1c0f6410b80c600b44fd810b019627f408c84ab13c606b4378819b12ae37ec78a88e112e2030c0c6419b835a280c01a811913c600c402684e5218259b43d2819a835b04644f18063005a27ec08589fd00622d444c4804d073a2a4c6f3890112750466031802d13f6042c4fe865b07be00c45a88989009a04cc2708097010e280c2f98971073a2c046f3895711821824583410b809a046401689fb00c6058c500866300622d444c4804d0956278c0858a03073a4944c018a9313aa0dfc49d83e312e1042e0b18a0100c61784018803513aa1eb43b3852507f1018e1ef80310216280c01a813300c627bc4f180a71ba2058c274819b8ece2802031c10b14060f7c4e289ef000e018c053410b87be00c45a8802d0eee042c5008097012a08fc0858a0100ba00c40c8d74f1311042e0188989073a0f7c0cd8921124e21543f2819112e20bac08541918322073c01694d1009a411c7f38d1a8323001c4e289ef07be00c44c4839d0336247c5978a4d032210a44b8419187be00c44c4839d0336247c5978a4d0eb61ddc4b89047199200c4823819108ee485468d419b800e00c45a8802d242e27145f489ef0f0212aa0c8c059171a1bfa0abc02d019628040188a031a96055c4f1418d80ba28020b3c9c90ea627020abc57301863bf209fc8a5126103a6452892880fb2294495406382c62802016c02d012e001c03189c4805b018c48c802d1c0a0174031802f006201f4074851f0ee21e944c48729027e25b4147823e827f27544c487291406044c2908a7f12d1044e4d58521135d03a603e802d1c0a01740b1806300622624064808b00fa00c44c48a031a9629fc0168e051365022e02e897080fb018c017804d0ade3a3c52f87a519b61e7a016c063005a1dc4045816300ba1a3452a851f01f600c407b802f0dd60d9c31f807d220a297c2b78989019327144b889e307162a1203ec02f00622624501807d0e0a066a03eca031d1e352c1c780611fa60cdc0c6877e805b1ef43d28031005a18fc517402d80fa29544ec87bd0f4a00c4016806114ad00b63b58a5500fa01340748201004e031438d8363005a0322074c063005e3dd203ec063005e01349b2406380c601f46b485f080fb01f4031804d0e3619241b040ab88ea11bc2e7407d80c60d8c03e80631ad217c40fd90fd0056006c055846309ca12ea055c04d00c635a4b0f802b027d01f60318d6900fa00ac1b4407d815601f423384590ca501f603180ab233e01f2055c0631ad217c479a407daeda018e018804d00c60d7c090807d156a00acb0f90fd0156044c09f80e9049a29542af8061107103a6031835f00fa0134015961f006204840558113027e43f455a80e900c204cc2b48441271a194a09fc4e5151503a6055803100c60d7c026807d0be22ad401590fd0242044c500961f1572280c6a580e90ca619649c6801b04560adc0c889711d223a9a074c4472326116425e40ab80c601f455a89d500560e3c018898907720b3c50188dd12e101f6026806306be165c2ee84930156005c654807d27be03a41ea81ad2da903a60268597006201f41dc8d4b0926280c03180ab0e0a03dc20389d50bba0d7c05d8ad701d211ac0ab8e8f09fe229c48f97de80fb018c1af804d0b2e124c2ee80ab002e32a4090803102263dd40748061175a093403e40639d3e018a03ec6e52da9018e03e813f00c627541c7803103b204cc1268a010516147c292816715d50a2e500813313120c8c01b958905162bac4b38dc7093224aa191ca010be22624b04806516a225c468289b2851732744d9424d8f4a3ad20ecc04d0be21c6c03e803100c20764bce8d3b2aca009c092957125662d220ecc07d006204fc031838f140206440ec89d51406352c2558aeb0c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x360c95882e900ca02545a088fd11f623445d086a900ca00d44ea913f0c72279204ac007006a275416689e9098a030c44e4093800e131c70a8a19063a027480886e90fad021e1e48d8325621cbc0938027201601e418e809d013e021c30b8e86811702ac6e0800116e9022632887410c9d021e003879d0b361e8a034c72f1971018e3d98a74809b002c3128321006a123c2768fb902aa17542e6843d01f6118c266856a8067120c6f8403189ce4042017c293207a30f200ec0e50ee5001e017800713120dd40184007806200bc3d881330066013403486270c4200746488b8127ee280426380070956018a00ec033005e021c03486210c4e00c43d88133003a267c0268093012e3ca4a49808b012a04cca49808b00c600c43d880a7011224da053d6db13c5024e15d8093009a13c45344097803a029c500406980621ec404b8068814f001c1244069811601a204bc765006101a6018813316ba01a45009493012e1ec43b880630a3e0df4044c0890061025e0188b5d026600744cf8dc712d225b45ea84c90129021e018802f026600cc00e899f009a1e0c30d8db716ba524c4c4808b010e0256618892a811704cc2554087826600c45ae8db7131201a4500927b0a3e034404380898f625b6c49d4087806204cc5ae8db7131201a4500927b0a3e524c01a89d512663ac487b4069a92600744cf8007095624cc4b480a7113500be019802f00d23524043801d133e24643ad80971f75021e01880692d2602f2034c031009a189c57c8918805f00cc018804d12323ca419d802f1d1e022c5014063803a267c6188932806700cc031813313c5018e018804d17a61394031831f003a0cac19a95b880c700c402687550f92278a019c59d006600c4272831f009a00744cf8727115a35247dd90970289017633689ee806726243948033006201340ac92970b3a007431394f92a3d00ce4c4859d006200744cf804d00ba139403180cf27be2c4c1748069071e0e9c019406993aa262400e899f0526218c49d406389ca01340188bd3001a2624394801d133e0a4c5008d1d00c600d44ea8b810a4a3edc70b4063803a267c501893b00d60be43c6405d82ae00c2019cd21140500c600e899f009a00c404380330112262402e81af00c6259c3ed872900d21d3c498806b09a202544d590c11492280c01a89d50f4a44fc50080a789de227204ac06b0e52318c83b803d0a660dc41b980091de101a650a805c80c70074044898900c61ca4019871f1001018e00e8033011200c44408069014e280c00e808700c6267c1b5803513aa244c57e8a010f4a013402e90930129029e0448989010e018c175801d133e01740d780330e3e1ce46498bb9124e1f94175836b04661e34036883280c7017404489890066013403197ed25a5018e0198089131200744cf839100ba1c7c043804d00c6280c01a97ed2129018e044803300ba021c02697ed05d90176031805d006600744cf808913fa25c44d990b712ae3c1c0538b68812b00d44ea8089131201740198087006212ac06489c48113017404a808901960e2c6a440cb8112017404a8033006200744cf804d07165fb47dd40958112025401789d5010e271429087391ec1025601989708113491402e8033003a267c0448ee713fa26cc03187a5140225c44ab80a705fe4082044c9b3006625c44ab800d00ba347449d89fd010e00744cf836b00663aeca12888080c700744cf8a03006200ccb77405d82c601746a48031140600cc50084ab12e200744cf89b309de477202ed3e702c62462019c033208e013401997ed06623aa49fb805d010e00bc4ea89c5000e28043d28a030ae606fa019c0330c36022403183192f662f24017816702c62eaa044d60d0065018e4c48033010e00744cf89b31276255c0318d0313f9018e0b18a01000e346c4e24033803a267c4d9893b0066262485b82f5003a02244cf4033927626cc0438031009a00cc7f3802f138a12ac4ea852118f2313445a4033863227bc4d9805d010e00c400e899f009a255c0198a01000e53441b78a53138a099c6bd93e713f900ce4ab805d13f626cc0438163019627f46fd88830065017603189c500c600bc4ea805d02420254026819b1b1e00bc04a89d502c6021c2b880870a4200744cf89b312ae27f449d90b70d3231e20cdc087003a267c4c487a5140606362b98bb0812b280404a800725cd048618c801d00c600bc4ea805d010e00c4026816702c6524c0c6819b266a1e945018d491d1e102449088930356019458b8b3b034638bc4d283d9024206b438d9571006e128446389d4835b1c6415881850546188c3458bc0835724845d194932299066e026802f26ca3764961418d803a186c4c14167806228043708031000e00744cf89ab107a245c45d8087126604eca49852280c70174026806306320516af986d50581018e02e804d1fce051402e804d1fce06ac018801d1d6a1e94501947500c652da0a2c087006228042558145006a27542928ec7003a42f20a2c0310956280c00e947503560512031cc8f00c505160318c8f1ca90176823805d1232058c1c5405d809a5fb45018331006200740268d49028a1fb4747805d208e4ff4961936514aa1c648808eaf2cba5bc202ec031003a267c500805d0dc2001c73789aa828b00744c4899f140600c4823802f1d1e2ec204aca01000e) (ReplayFast.packedGroup 6 0xeec9904359862e0d620dccedd03710266273809887271ed45e643918f6a341a1c5c7b722950df6189885886eb139c2ac42618f8609821b9c7ab226d0d7e30f965086bb0c9c377435789be2e52058c4e301610d3e1da955285f3334417c43498b96033a0f7c1ef02b10d162f6809a85570aac0ad425f8d12097a1a1c7a90e1d0d06760815a86771e9c1c943378b6a056208dcd9b02350cd6c2280f483a7074c0b44331a04e026a195d68902890c9699b8160864751640cd431fa752051218cce2d019d00ce019808a861714644ea42ff8a3a275217cc7a70c820e8a026c62517de1ecc02642f58b66106c27384951c4a1a7a176cb4105d7262417e893a85ab006c8a7818e800f001c32f42cf800e466a144c00705110b3600383568517001c1664271800e0b5212ec0071b21093600388448493001cc1b420b800e082a11fc0072da508ce00394b28427001cacf41fd800e550a0f6c007219d076600393c083ab001cadd41cf800e22520dfc007068506c60038344835b001c3e741ab800e25720cdc00713d105a600389b882cf001c3ea4163800e13ca0b0c007140d056e003898e82b3001c5064157800e1f320aac0070fa105160038a128267001c3eb4121800e286208fc0071c19046e00389ca81eb001c4bb40d5800e2502068c0070e61033e00389f48197001c31440a7800e2872017c007005e2f8c01980a713fe00d437089d51402001c50c89c513c615c470d88b711fa16bc5a083e91815029e5f1802f0066029c01a89d50193001c4f189ff140227bc2928e810ae2303c63789711276089c4ab93ab061a46145048677020902fe4b1910b130902ae4f18a010a4a5d7204fcfbd017d018e18784db1681016e90f8d791335011647e8b2f1af2278a019c00717c627fc4d98033005e1adc601804512e23a04390898905e20a3c75c40458d6e4a0438a8dc9077235a40538b25031e022407a8dbc806700bc4f189b3133e00d44ea8a010ae200bc74086b70f6a029c390803513aa14940198045116e18249d585ad050650da022c721006a275472e88fd140200ce45384fb165e2bf41a788a8805f029c35b809f015600cc0178063000e1ecc8df949713fe28044c489b3133e0bdc0d8902303a100ce3d99064805f001c1c780ab0d6e1ecc04f803513aa00bc3b483cd15721c5438b879713fe28044c489b3090e372417b805b006623f4482933f01922cbc40c828f0ec21d7c4b883810a3e161c295852f146a1fd42e9893b0bda203409680448067001c4d9898913fe456401989c48193001c4ff82f7140223f447d8b2f14c629343af908712e2147c6be858680b7001c35b87b3005e1da438a8ab9090e02ac4ff89b3013e26241e594970cb21c340ad870703b6075430482b12a1a437c4b8402f815626cc00387b30156027ca2d899f13120a4c4ff9497005e3ee4013811b00b6305c5a6405b800e27fc5e585ec805f001c35b87b3013e267c4c482931402525c017856f0f361c54a978659096100be00386b70f66027c4ff898905ee267c500803513aa0a4c1c794970b3a0d0438988ed1d9200bc06a887f10de2434298852f00b502f63128dd680b70dbc1f7821300b5012e00393eb131e012c4dc40ab846e1ecc35b91bf069216f41e187e8814f1adc33e80a70f6602ac05e8349237e16341e0965a817b029c11b80ab814e1ecc35b867d0156519c24385d90c9e00d42468446814f02f40658be30156080435b867d115e029c74085d90c9e00d44ea80cf07920f34514802708d6519c3c5871b0be21b840648b40819f02f405586b70cfa22bc2ec864f0e820d8a065c0ab0d6e19f445785d90c9e1d0459240c991fa2c2445384f9093e3ac205ec5d90d6e19f432780350156185c33e85d90c0209c480140a7800e029c70a85d90cfa00d469a8a13017a3a244558f9b1126570a053c007006a029c3c489cb143234d43ef80bd800e00d44ea82cd14263a2427c40ab8cfa162a053c67d0b65027e3d9825c813b3ee41ae4097800e2d5451d89fe81171cbc0458025072a092c9588097062e237a04bc08b0e5e0f2404b958706c5025e003872f011600941e48395049e504401080970f6e092c0fe9308812f0094034824f0729022e1e48363000e00d41e480970116360c95882e90e5e0d840b4871b013a07ac0b081f700ca021c08f917d2a6a410c07a82b7013e5044034856f1f7246d42368895063a1f5c4778609014e07447408c74814f001c5098a0713ea345c522409f800e021c35486bd2a7e27fc0e888fd11a218c44ac89f1105625ca04ecb7507921cbc6c1891c8117022c1b04097810e0f2439782e7012e0684a9583628137001c4ff40978e5e0f24a874093891210da043c3c90e5e021c1738d831e66092c0d38007010e0f2439782e71b063ccc1258db9040e006400a8221012e042c17182e914020c5490183211ede181c4ff841b000e433c049409787921cbc17381a72406143c38c8501004e1af4a08846d0e15021e1e48363010e52e2045c363040e00548be408787920d840fe81eb010e3ee4a0880350792360c958809700ea026c04f808b004d025e39781eb010e1da47dc941128c601e2049c035168223f404986fd136a303c4b94093965e00d44ea8093012b14ac4e24093ac421d8c667837f136d021e00383c91b064ac450080872822190404988950792)) (q (ReplayFast.packedGroup 6 0x13b43db8dd3016e345407e84f50b1a12247b1423184620392377c4431c8d14de28783668a0b07ec9fc87050a0a0d92299c5370a664332375c5d902a6198c38297890dd3054c31b86e90886011c00d46e9a962475c01384cd09d2144a331c4450a36475c33146e593ee36ac52546e18ade144a36bc7c32ed21dcc13e8d388dab193c6e4844300351b1624985e10c7d140e2818d328c0f1f0c30346c39602350c525469d8ef631a42d6442585062d843e084248d17002c312924f045607a2134c6af04d112560a9869d0f861a2c350846109291ade49088c518591a8e64c84d5175d011e0668e9f008e03fa128c69f029a094234cc56f23611a2e13e976885e326244b882f10135199e06685108ccb19cc53646638c6e133432fc44509ca144a197c8fb160215cc292832e8cbb15bc20f40b7816e39442e845638a3e144a281ccbf0c4a0a0c1298502892b1f0c69c85d688b7033428a42ef91263ab20a2c0e5013608740a284eb05dd113ea6b961a839313cc3ba4145828a039404d821d001a137c46c90110c1228ec47d8b010392282caad80d9076313442498d86839327f432e8a00828b039404d821d001a126c0a2859d09be236480886091476240c47d88e5160227ec501834513fa255c500955b1baa098c7e380d9089e28220a2c4eb043a0bba072c0e50bf6195c30e92b327a10396018861d092a198c32f80e51b0e195c2758a031f0a072438a9413028a026c177ca03039e0b8e5a088fb1602535cb634145839e0ba40a286931e5623ec1718b01071e485a0a2c2e9028a03d406a819b0cce0c04177852502d2056c28a851105c611c4a1e41c98062198c07286571f0a197c24a8d87140613ac30f841b1a3e3dcc351845b13a6586c5008921123e2d54597875f0d26066c292851481cb187c24a86651c1e073c331865f076207240728563140103960e786630cbe0ec4018841b1d0203945a081650d15158e0e786630cbe0ec4268856312e10ec628f816102b2051450186671b3e15f426841c985d2187424a86651fa2504c01587150c3e404428f866300623cac17281a303923f5432c8db906ce0ec447e83450d250ec659783b10ebe25e2349c971182224ea332c6630cbe00c420d84c709be03940b286650d17280c0e788fb16020734b634665879625c2072c1cf0a3e280c33381570cb25b3c11486651682409c17480e48ccf05840ac81450516367a332ca03039e23f447d8b2f16021d7ca6d96c68cc7187c24a841b0e3a28c45c684bd272a5b3a32fc5b912e2280432f809b0ac700c424a89fb068a27f449d8b410cba23f42b18b2f1ac2361a32fc031013619264b88643861224ea018c61f001600c213cc61904f21c2231fc50f0a2118ee5cf848f0c2e1b0a31cc019002a13d231bc4d709c2006a127c27b049e1c3231ac4d709c2470c3e58ddd0e221c14b7f46318f9613a40a58de28c53121c27285d28c4f13942e7427589ba1dd2110c22104ea3cf2310d6e5004d186e1d687fa8c2b123c66f460d8ade1442303c4dd0ed9172e30c85ca8bfb0dac4cf45f99d4a523ca3245f385660adc0c481be8bdf3a8487940af88ba053405745ed892e1cb22f0c5db1a5108e60f58360823308e408c45df821a1dfa2e5c189173e17d430345898a0e16222e3c2b305625d8c2c245c3859e354c0d5447f88fe16b22dbc31d0b52541a2dac57308a116c6bd09222886f317400683130bde10da2d5c48b0b8d169e2498f851e85166e0fb850e8b1703dc000817f0b1313c400d4587800210c22c2c3672aca042a2b6c36106c65d8c15982b7062a5d7a2b5c513155e14522b4cf391bfe5b0c288456581ea056c167923e8ab3139c5ac40db81b6267a27ed3430c9506560ca89fc819f24fc06783df2736241445d84fc8a7726dc4cc89b4819f05840ac865b019d13f67408a0513ce27cc4db883f127e199c332813b021214ec2d8435391a2229c31b835309f9154e39092928aa315441ba869f0b6515462db85a70d261c0a0fac1f5104e3ee22a7c52b19a9152e265854b1cb915362ff86050c3e23d22a5c52b148d152606188fc87630c244cf84ef12850bce7db911483570ec40ad82f30355151e39094a88a8b053c27085ce8a8708041ca426f964209ba122c313048908ce025823280f715dc03d45418e5e38a2246c3b30919115e2ab84568a471cbc46f4089915e02221f1c64707c514763d591808a370054bf544f589ea15aa28cc4f50ac9000627a80008a2f13d4670444789ea111a28ac51b13a9144e28a89d48a23145c4ea450f956a2752286c54b13a9142e2a789d48a0f154c4ea45058a162752280c51113a9033606689d481a7034c4ea44f98a262752279c54d13a913c62a889d489d316244ea44e58b0a2752270c54913a913762a389d489af15144ea44d18a862752222c44513a910fe21f89d48887110c4ea44cd94fa2752249c49313a9132636780a6846708ccb9344bb9a965b62258c2f10eb106661d6819889572d4468c44a1a0061d1224cc7252395123618e8b3288ef0d2464f446facf60562236c3bf0b55077619381dc88af1dac5734441863a213a21ec34526e110a639180ce883f54cca744407aa6639321fcc4df15610fa630c850e87c7234c2fe4035806a219a1ebce4b1add0f563928d408797286c04d43c386064bd21ddd5010289085e3908216876b) (q (ReplayFast.packedGroup 6 0x352c03882f102ba05a40ad823f1406056407a828f01aa137c2ab90fb10be21845b2892121e637a40b08493172600dc21985fd054d0b663948fd70ee9057626f82d902ba2e1c20d8685095105765018071088e23ec0ae8b0105b2137c6a5855707c610cc25c85f10afa5f7a219cf8516923a7c00a85ea82bb298c58082d909be155c038849317263e1428a8511088a15bc27480272aca39540ae42d989be01c42ab84330892106c07284bf001a3e148088609153654f447d8b0114c60b643b38e2306c5112622388fb16021d9c4bd89f9128a28444c9860b051e134c8cb4447adee54e41a4860b1d1510ce2ab8493096a2e4c7c2843287df3de422343d791f62c0447e88a707ad0f8ea3a8de887af37a41a380d90482307216cd4751a962c04531815d05b243cc1eb411982322b521ebc973127a262c505806b2bb24fba138c9ed072e266a124d3b1280d084661689b4826b04ecb9c412f87da0fbc097813483f337a4508413f89d625fc4d78b41112204fa0aec9bd128a05744c941a5892615a425c415da4f226a2038c09b02ba01c402b83e3056e21940fc945f27e2069428f8d3b12a205fc16685b91d021cf447e88fb114e2e844f1855300ca582405d8b8e83f301c4432805707c60adcbaf93990136057451581a50aae13cc9d58e810e7a23ec5808de9140501c60388eb5034a155c69d855f12a2234c3b581f904220034138945f0e5e032c3aa822307ae0924256843a87af124497686c10ca509c60ae809b034a155c46981f91a7608440e888fd114e13cc28f8c510d2d07e60d28d3b03f209c2119c8a5125d07e603881f9034b01c45a480590eea19fc32c8f2f0136057415b816d014e033e4f781a50bd101c604d815d00e216e4a2f875327e2033c11382330a3e12041668e810e7a07c647e88a703e108ce02b87510f25033e038875328be08cc06782b3062a0b3415b816d032a4fc404d84eb30a108ce06780710ea6517c3c083d70eea08cc25e43d78eb217c2119c41704e21a82067c0710ea6191c69d84b3095e033ca2f8211001a189a067c07127e213ac01b875328be16e404d815d07ae2e844c480a70e7a23f44828b63103208cc4f1813f0892179432d80ce8c8f01c43ba865927e21d4ca2f809b02ba13ac05394c10e791126202893c87af13ac47d96f680e3026c0ae807100ae4e641eb886525161d3cbaf844909e628ac7408a0308cb376c6f4444980e24a2c02b83d70e9e2194baf939901360574bda8e810926280c5158de912424eac679407188ca34ec279851f00e20f5c3a7809b02ba13ac3c082110d2e2d0447d8b010e421a3422444779bb60362232c07107ae13ac3a7809b0eea07f432c8477056e0acc0b6831508c911de23b82b7056606fc0bd80d1110911de2f88757279111969d598508867145479c851087af155c26f86470b8212fc9ea84171dba312a187c1f719960f5c00040718136057403884eb061e1d3c23b851f09e634ec108869708662d0447d8b0108c91a3647e88fb114e2c04346469793da26f44fc894512c215c472f468d9bd215f48684627819610e223bc05900e207f2232c721089310246f496a30fb50c3e03884eb01365bdc03884eb11f624145808a6311760c3c28f84f3086629e4a3a85711bd21e0a219c0710ee60c3e02c81fd861e1dd2038c09b02ba155c26f85c1089215a4323801300e23b74a8e8721059a1cf447e88fb16c62c043b681fc80e311242ab84df0ad2016404d815d002601c400d87751dba1194230843280e31a5c2ab84df02ba026c00984490ad21c84038876d124221845aa82d90afa475423b4569892615ac2b484b48893155c26f85c100b21dd476e874308921d94006862706ae1a82313c1f719960f5c1ca97530002120c313444982ba026c2ab87750e86004c76e84df0b82016422486a107f21194230849308671a3439e860908651a3647d8b010ece280a224c01903ee332c1eb8f3d0002009424984490a26029c2b78a9f00e21cf45818ce883f334ec34681f92b211e0ea9185ae8f0334ec138c2b7030a09c23b9c5612b211db63b689b515ba26da3b6c57d1bd2404ca508add13450b6616c89a28ecf15f467447438e860f8a3a7c6c90e9e059a3b2c3151c6d191e3238b868497148c79983c91b06092c6dc4759856e1d5e159817b037d1d5698a82b68ea7234c1f1805927a11d3e34788d30ee91cee2b98546861f1dc45b0816682bb026c3a9873b0e9e005c0ae829709360e6c0d793bd061e26ca3a9c74f0abe1d4602b86ca8e8b26f418689608d97105c365473b8e9e155c3a2805709c61cea3a2c74f0032005c04d874505d20e6c3a683f88e9f026c3a282e927320acc1588059003606141cd474d8e2e17c460383d983420b020efc1a1250e0b940ef8125048e0f623a5c28b0fb60bdc3a44745809621940d5c1ab145a05a23a0c71703422f8239fc8371e92400239cc115246d04d609a91a68e6715cc9d74731851e0aa2240c9e50902278229dc9b10a761792394c6a11a761dd21a8c35109f51c9e39085770efd0d9628a8ac906c91c9627984931692033422d84710e471c141b1471d819a0d8a389c4450a2517162ec85dd24c5105631b82810d06171420a41e18c4a0782388c5dd2be51c3e9ed85f08cab110c32a46ff8a564c1237ec08906c516360668e650a1d02de2dc800b02a6) (ReplayFast.packedGroup 6 0x37a406a41f983f2280a109c5d9170a34e479741f99366077c0b980d5068e352400189c503f20826896857d11fa23ec4538b010efe3d3408641f9a716072c0fc41df94063524001955b138a5b2c0e5877c8197136406541739406026c4d9817313dd065e229849e82e706c40cb89fd1a92077c47e890311f62394580917309962c243058f4d0ff651740b9419793fa06c44f781df11f62c040cb41df8c1606da0cbc60b0d5e132c1ea81970ff6517444b41c9906244b20e2d5c5242d06c600189c4821f23f447d8b6311a22c04087809e834b0adc158832d0025066e47e911d056d065e26598308323033400d41799e8a009a0b9c89711e505a6274802680db160c03686f68233033474f411584062b1a06ac68504e9032e779852d1ee1028638e8b36813f318487986ab022a0462038c9c715ba2722009d7a12ec63f02008c4cd0c7d000e04d89b300e2004c813897100061c847408b4111fa3a644cf40038142004404f80ad000629ca04fc09f032e0044050945f01ca0d1c03889710b72409c3ba851f13fa255c6fa8905117623ec5d089030fc223f445382670c221c842678571227e032c1fb8b8f0b5a31bc769847b103a071204fc1970022028473580710b72004c81387210ed63a045a088fb120a2e8440c80d50e2e17c42b8913f00ca027c21e81398836139c10440d58836289425e84e7006e092c4c48405127502b62ec8b851a763cba050c9b30e420044009807101421a3c06a85b30eea147c2fd824d1f7602b44cd8c6f125d035600880a10d1e01c4009902701aa3e6c2d987030e2a176c7408b4111f62c0453187751a7617ec11181b12e320d9c1c79129297237a41728eec81eb3a0423b40d58022028434781c88143004c00881671cd5004604d89b300e2004c00889e301aa23f4050899e81ab2f144b840a19f5e25c2008c09b13de01c400885f100260284813945f014e3a042b08c3521e1027e1e482da8023026c4f780a128be029c0098e8100e2409c5a088fd16c603d44b880d513c616e447d8ba10aa6019439089051176240c47288a7068e04e40b4872f07920b9c06f859703be36ec0d387c7035e1c844d9893b019605cc27f857f0022027a0b4c191115104e605085b90e4201c44b89027168223f447d8ba10aa60194454828f13121cbc1e4828c81eb0284a2f89fc81ab004c21380a0819704e429383f68143280c0bc80710026028424980cb1a9221b42f88717204e3a0411f8b411f7623ec5808ba10efe3954262838f03424552050c071014203d40b48179133e0dac1cb8013033635241458fbb20263c34490891f01aa215443482130176032c273807101ea05a44cf836b09e6069428a8511097211142ca8737006e04741398564814301c400990270e4205e47408b4111fa23ec5808271014237a406c82a71d322652153c2410ef2229c3909013021909c60388013204e3a045a088fd02f21c8447d8b0110d213cc204856f1b8e1f6cb4d8511072e5e6a0bcca0300e2004c1a3817910da352404d823f8926409c7408b4111fa23ec4538b011a6e177a0bcc179140508a63bf838f10b9077e28f8d3b09f607ec05d836682f3026c0ef817883fb09043bc88a70219077e0098071204e3a040eac3d7168105e60098071204e1c847408179168223ec58081d5071e1dfa0eac4f30e3a07f20cbc01313c505e6279856f0a2203340fe416184e226ba0adc9af174a26120acc4430a2a036e2c680d32761004e9f888cd0025032e0b48a0301b603d2050cd490afa1be2009c5570142004c1ba93d08027137c2ab80a10462004c0388305001a40443048f2f0136124c501857d0b25028604d80710026124c0508a031a9215f4053840912422d5406540a18026352450180710be2124c2be80a12fbe24845aa80a70197409c51d40a18afa029caad815a8027155c00984df1a9201c45c38b930142032c4cf81d502d2280c07a829106d60e5c0ac80552b12002c19083f9034221ec0bc96530e2a077a0acc0f5006e03547c28301054e21445808de90c1a1dfa065c071002602842ab84df1726352450180cb00aa2d242ab84df1a92004c5c380710142280c0d2876d124223145aa815d014e28ec181853a819701c40ac857d019505764b78d9d066a17920accb9300e23e142ab85110ade032e204892116aa0d14be340a18aae137c25a841717262e1c3ba815d058a0154ac482d90e520564187822b0452120c27285cf0146028421d8f690195057625a841708663e1416c415ba04e4eba0acc77518d60e52058c57d0811004e9f8855702ba138c00987bf091e175c0a78b61231d004e0588071002603d40ad828f140608fc0ac91eb092505660cb815c816301c400980f502b60a3c0ac8a03047e352c2f781608027280c0ae84e300e20bc42ab80b100260b1ca3a81970926111c6f441978aae065a163c0711a960bc416284930be215f422397de858b3ad44468774832f40546ba40b189c62e1c20d8375166e12a2009c15d09c6352c03882f10aae0f8c38f9475034a1db4490886116aa2d0451d860906820b3416282c70016065c03280b100261b2c25c8a8b0036304c2f843e380e20bc41f184930ece111e4908b55014e28ea1f1c07102ba138c17885571aea156425a80550e521dd400982252b122d0479e830f11f600945808dff0dc233a20aec5570cf6)))) (q (q (ReplayFast.packedGroup 6 0x4c5a082e9256a562c645839a8153018c2dc81b101c2040201ac9b3020202a401a8a8904cd040603180132122278a054c03500c6004c84885b9000627044d5898105ee07c45a040358026018c84880a88027004c0318101006a00bc08940138202004c0318035005e16e400189c1023607c472e41018026018c054c5b90006271429089e2806b004c08080350006018c05481b11366018c3d387710a3e000c1d1872f0b722a246418b411cba0ba4304825b16c2146422f87070d7a402c27e893a815316e405489e113861484089ca8901ad02a60ca85b90152035c47e8b63022628144f2860b0d4600dc15b816d14c1044e2dc80a901ae23f40ca8721115206940898353132906962dc88fd0e4222a448288bb120623945b18297032a0aec0d282110a420d4a108cc2d13cd06964d1899b0c160a54108403580c6000c1e480350ad904060d2801300c61e9c3b8851f020226cc5448a33168106ae3b8876f16c2585c07b858482031c8400189ab13020bdc5a088fd11f62e840809187132d040600189c100c61e9c2dc8101114a24ca0d2c01300c616e400181a5136227844e180e10495069600180630b72004c0d2860b0356089475589e4844b000c03185b90026205c0d242118d5a16643ff41ab8006004c03185b9034a182c72e88fd16c6515a0d2c9e7136e2724146898c8027018c3d4906500c630a432c8edd0006004c1a189ef0d5202a406b88fd120623ec5b18b0911ca0694108860b0db216e48268297241a0994616895914c205b40ba96150a5a2a9a0d2c8cf1409035e0538e5c8153271c4e4811b01ad004e0318edd0f522264051899f0e42004c4d8898705ee0a4c75c401380263b740548c7b03de0c940d5804b0c16482c72e816d11fa29dc94f40a980c61ea47b540a398521ea42dc87711a7208949ca836106ce0f34000802a8027018c76e87a91132000c4e389c9023626044e1920b1cba05b448188e500261ee44cf401380c61ea400987711f72533c69c4013800626ac0318edd139230a432c81a5056e0ac44a780130152028c6888479161508562908c8d0ae61c842c08d370d661dea0c0c5210ae6335a0b0c09f05ee08fa09acb4111f62c0412682a702b502c65b889e2813f260426a898480c7026c05880030242027c09a80b10006018c4de89cf13da03845a08c83204e1d14ba6894481c31484544406381c2027c09a80b10006018c0b0852115122d044d987210a4215cc16c4161800602c409a809f01c2018c4d781611682320c813830d126e5d344a94161816203840b08831013d018e39089c11356265c63e892116aa2d040319027061a060449940e194060d1c04f81b101c20852162cb09058903862908c8d0a4215cc3908d37136616041638a4b16823b6c40f88fd01c23692146c52115122dc2126c9c1135649344c0409f8162000c090809e8337271c26a89e4813f280c12682bb036202c4001809f204e26cc5a088fd161223ec5d08b010e42535c4f18d371b5227744b88c011021027e12681b1013e04d4347958b0eea147c28384f1111e006c1cd818b03362d02126ca03036204d405889b313c6535c5f4892116aa0e942e196f6826b026c50189b3051a000c1268135138a1c8410a852109aa0e9416ccceb058f14843bf858120260f9c4b585af103e22e445b8893058b229c25180e109f50a3609a824d0e42027c36780b1000623f447d8905114e2c0445d8d37051a26ac4d78113085a13542d683e511d50a3609a824d05190a9e2908c4c851b1c8405888fb160234dc47e88a7013e1b3c6ca8889036210b44f1828b920a22ec29084d508fd04d64d9824d0162000c4e2828b026a320c4f184d519325f1c9d5809f12760d6434a84f10ee904d600180b1049a27144f1809f0d9e0a2c48288bb11f623f415d8b010e4236a469b84d517422c2409a89dc85172714145826713c50a2e47d8b0117d104d675e8135102109d6b6e936e84e70bdc5d2827192422d540908b4084cf2dc44c4424d8aee08520b3c7712306162204fc09b0162059c04f8aef1366029c04f80b102ce280c0018215138a326447d8b01193223f445387210ee2088c28f8da918fa15cc35184fb0b4625aa125cc9916e20d02111c7710a0e313a04fc09b1366000c058824b13c6027c4fe8223138a18445b883a51312255cac590268447000c0588223049723ec580809f0162280c3908167042a329410442158162278a04fc0b10006027c10a423f935613544d74215814e088a04fc9b30162280c4fe80a711f62c04aad809f188627ea04fc72111f62c04672890311ca23f446889e513c2085404f422382423972109c973210225b2104c7710ede141c59b41f9866a3e5c6e393ae83bf1aa43a341cb91f62c040d441c581a613a428840b19dba02c20b9d55b15a624845aa9597168102c604d80b1039605cc19882e92b160ac42d4839a8163026c0588a0281ab42bc82a40b19a92000c0ef80d5138a44b447d8b01016103560b980d50389077e0b981c50006035410986a9138a479489641c583be000c6a489c5225a23ec58081c483bf35240b9800303f226ac4da89b7225a23ec5808add03bd07e61a38d49036227f410481731a9206c489688fb1602077e90b838f014209d20e5c17303960bc4025974d0355072e04d8a030006077c0e589c483bf07e4a3a817303be) (ReplayFast.packedGroup 6 0x1c8452088fd11f624145b18b01117602e44be8985125a417c85a87fb03f226043a48137020507e600980b9130a019c7398a4111f62c0403e897d0e4242d482f87fb125a136c48288bb11fa2d8c1668749021213cc90941098212040a087c5211b561b9440f82c48173019c7398013148223ec5d08b0100fa02e439383a7125e136cb4d889a8173298c49b844b133501f6033801300fa263449f81d512b627cc009913d13ce23ec5d0909f113501f603e80671ce61c8405c89871316290447e86b711a2043a05cc07d00ce39cc16680130e4202e44f88319034b1cf40b5c8fb1602084a05cc07d00ce39cc0098721148223f447d88d116022e8405c810f138e279477f893c82bb14840e0410fa1e61aac1c7823915a902e60338e730026290447d8b01017201f44f18727071e0d84baf82b700b2043c2b7857310da13ccbbf8512821f23ec5d08b010e42318449e84db20e502e64fe8067059a53fc47e8b6300fa02e44c3898b1586258a05cc06700260b34a7f88fd16c601f405c8905117623ec5318b01120623945b283471ce61c840d29493138a0b6c2bd810f1ac627c44aa877d04c60eb47c1410f91fa2d8c166872102ba23f45b2810f12b205ac49e41a580ce004c16694ff11fa2d8c03e80b911f62c044688b651ce61c8439381f9034a27c4109d2f118c1069610984f30eea3bac0d24213875e0eb439085730426318414787fb054a256203ec07d04ea0a542be8222852b01f4009806704ea0b34a498e5d11fa2d942bb82d684eb01f42be80e880fb01f414a82750447000c11181190a0e13c400d81fb1b760d9c1fd976684eb004c03e949300ce0b3472e88fb174223f45b1830104ea445c49c892b29ba24a2180c98712c6326c4a4427584ea270a16bc9e1130a270449b896d02d6254a14ac067059a004c03e94931cba23ec58087212fbe1dfc1c782e705ae0a544e442e780060d8c6dd9763031d0a561668e730e42524c72e88fb160234dc3bf88fd16ca0b5c4e1898112d2253c1d7828f0ff60a9203ec07d01d313cc08c407d8026000c0288067059a53fc47d8ba1160223f45b183470e420f7c3bf8d370452196474081b100fa24b42bf887880fb03a403e8b91151906c64c28df9126d019e033801329ad019e03380130362524c14a898d127e268c17e8d88852b004c0d88067292638ec47d8ba11602394c15340678006019c19380130362524c2e382b32ec60d8c1c782670afa029c2a34067802606c4a4982f1168223ec580829500ce130420f4067852a06c4009949305e22d0448288bb11f6298c58088fd16ca2c241a389c513c615dc17882db131a25d449f828f1b4600f427b8067192a086c7ad42db85e21c8400183df0eb631844c5893d12e60a3c6d184f7192a04dc10d853302610a560d8801329260b6c4f1857705e22d0447d88fd16120a544c0866f12c50b9610d853285b706c400989c505ae099a16cc7130a22034c01342d7a9260bc45a08181130a25b4555828f29850b1e2bb841e854f5a6c938429f8956394c3bc94b6852b2e845808e4524e1099e14a811984ce2d2408c84cc852b000c28384f114aa006c0fd827d2efa14da133c0030eea2d2422d84450c8a1c141b041b180263a040d841d5927e136c4f341b183aa099c0d8892116aa0bb20d8c013083e018c3a481b12d35099e0ea801304ce0bc438f8b4111f62c04132829505ae4bc214ac26705e22d0447d8b012d0d0a3672d960884cf000c19387110e1e0344b0841d58006075419385f72be5075600982f104ce075427984930eea2d0447d8b010e420a3441f96c6851b2d0447d8ba116021c8408d89e5131624f42bb889a83ab0bc40ea42678006099c27984930e4a199c5a4426785e22d0447d8b011bd20e3c6b4883b14ae2d22132c98d13ce268c0d8c3a70e4d01c64c6883f1b12268a031cf051335004e03181b1002654b2031c06300e10896112800280e30654038801304ca06c400187c303da054c18e8eb684cb06e40d8424bad2e255a112c3291d6d01c60d8800300e2290cab14071836201c400981b8814b0ca40a98eb680e30b340d884c700061f0c00981ed02a60014a7f88fb160201c426e80a50cba1742038c4cb00e1029600181530f86137430386d30fce1a842418705014906e62638003037207b2108c69b0d2507c670080028363000c46c81950362280a0dcc4950dad06c6aad80a70202000c26e90a2834b256432c882a832b45ac001411b98c243cc2b7838f0a2650347934101a3ca3972031c8d90005004e00187c320ad000e04d81010136004c031902700062d0447e8b090b72307c0d8400393c6018c3d48d0f0005044e2ba81070b5d000e001809a81c30a7c62c40038026038403180030242409c2dc89c5168223f45848c1f13c5038604d80630026000c81380e10676029c08995631829044e031801312e203840dc899f052215e2070c0e10203000cab140e1802625c476e90270e42029c054cc1511f6454447640a38f523b7444c80a2806b06fc2e34013813600d400984c700c6000c09081d303da3b7484880a90686065435480e10996270c4a791c713910386614800b06b2118428440358026018c0018035024202a63d49064806b004c031800302420aac0e987a91dba424417b88990146267c14984cb0e42270c8c489c8802702a401a80630e5e)) (q (ReplayFast.packedGroup 6 0xa024c02900ce00a434285d900a21d4c04b88f50ca21aa40f1860904961ccc024409788363fb2024c0290ea6014412580130e4225b431680f513361aa40564039802600e44c6893f03aa0bf40248b411c7e23ea024c0290ea600e4009802913ce24fc4ba8fcd11f62c041328727071e012427980a10ee9012649f89751f9a23ec5d088a5131900e601480130e420124739809729262d0447d8b01174200e405c80e9026e0b1c0018c970b8e0fec08d413793ca018c879838f02370d8c05097630eea35b42c440b98072004c0148f2f017216240c5834c817300a42ec86850026025ca4980491ce62d0447d8b01017215cc59192cf071e1aa437e9686817300a4797851f0026025ca49804913820c8c5fc40398026025ca4980491ce62d0448288bb11f6298c58088fd16ca1c847dd811b017215dc01c40b98026025c05c411b812e012400987211f76524c7398b4111f62e8401480030d0a046c7978589054e049e2ec8505088a146a08dc0290d0a025c02480130e423eeca498e7316820444087c989021e2712088c013292624dc4b689c1007a0ff43ba409780521d4c0148003012e04260a2897081d3036446186ab1cee22944c54097809200a400986850bb2078c3048e812a7a23ec580841b0a9a194435480d900cf13cc7974049805207c40098e8100ce025c05c8577009102e674082f1168223f45848af0812f019c072802880cf004c74082f1005201f40288b4111f62c045d0806704ce0a7c15340678ae610f2028c5d90d0a347a024c2f11682241445d88fb14c62c0447e8b65080e00e616d89c4805327f403380130e4200e40148051273201244f089f11386025c166816b1931025e1fa800280a300a4009872100a20b340248319127227c44aa83110349012601480670072000ca83816d00260122028c0b913dd0126740920b13f500a601c8049005227ba024c0670006541c8f1908f14aa2d24024975f086205fc36384592e19012600180672a0e01248f140298c16019c00180390626541c8f1801300a202e403e8e811cba23f447d890516c62c0445d94b7071e025c0749763005249dcbd082c105be141c38b8079024e1442014d75f1ce200a48bd862305bd03a602c80e88173182c00180670072478c01b831300263a0472e88fd161238c4a70405180ce000c01c950700a25d7c4cf8099800601c61d9836080a3000ca83817b133e000c1d9805105cd00e64f780392ab6182c03e80130e423a0472e88fb1602308201cc9ef0072019c009807d013201c4090860b01020aec3908e5d11f62c045d0905f216a15dc39090248133004c03380390c1601f404082bb0e42000c7408e5d11f62c040388fbb20be42d404c80b901d313cc5a440b99cba23ec5d088110aa501c6009807d0c16000c7408e5d11f62c04393806700e22e8415d872107be5a6c40440718576000c1ef834702063a0467c85731cba1abc2a388fb10f22e84088403980ce0aec009872100060f7c03880b913c224e44b789c3180a00f418488fd120623ec76d8b0911ca2c0401c899d0206358c4f88c6121e615ec43c91d101d20b3436e85a11e5903a605380e88073301447d8b0111fa2d9418487210072417c85a8291149613dc64a882d06e205da081c003076622f46b4850e81d3000c18d83b3117a3594066840b2f12006c12c84f1201d02e600980712926182c4b889c50c7a24ea038c9ef0c9201f4038899f12761c8452088fb1602417c85a87fb0c1623f45b28971184a225c52d40978e422c0482f90b50ff6182c2b98109127501c6033801300060ecc45e8f851aca0d84038809705d2092c35397891a76081c3ba87410d42105c25e409780ce01c452088fd11a2019c00183b306c207acaad8ad513f501c600188bd076635a46dd8d3b21fa2d22033c00300ce001405c809700260bc474080708173019c00180050172261c04b899d00260bc474092f11b1102e60018067000a025c0098e81220d025e4fe800300ce001405c80e9002627846b1806705e2025c1668577275d025e4f8801313c2358c39080f5012e271426a816b1681025e001833313e21c8427984930eea002c2ac86a104fa08ac0f4811b0c12025c49040e980ce000c00280b900ce0bc40098347148223f45b188fb1602278c30580e9020627146b5851f2425040e27984930e4e1dd41c78d4706ca139ca068cd281d3290447e88fb1602278c305873303fa2c8a05cc9ef00ce000c09b810300ce004c52088fb1602278c07480b9131103a6001823b15e65d7c1b08e4b06ce0e3c2c58b230a6d02e600980670206278c05c80e9138a25c426a860b2b9a4dba05cca4111f62c041a3810f0172253c0fc896881732c8c1c787210ae65f7c0018229107602e452a4213800a000a0fcc721148223ec58089f714c623f45b1860b051e43740b8885b0ff634f407688971721040e0018067020604de00282f08207004c1338003068e1c841ef8a4111f62c045d08103130a15cc5918d3710f2044608885528207290447d8267068e019c03e810f02062712087c72109aa23ec58088fd0ae6043a081cb0100061c8475a80e90ae608a4bef8a550ed602e60a690fd0dd901f600989e280cf01f40338e73002602e40ea8070817301f40338e73059a004c05c89870632267439e88fb16024bc472240b98026019c166807d1ce6) (q (ReplayFast.packedGroup 6 0x1c840f68e73009e23f458488a905262604a39892c8053018c00180130072147493d87ab0b72012428c801501fa03ec7e991e3044a0ba44c489e3127600a4790406797f22712024c0630006004c01c927b0a3e1eac1ef86c91a76012410682e90626200c4fe8e81059a16e460a88fd11f624144538ba11176278c4cf85710aa63fd44c4806b1ff5018e001801300721474571832700c6356400d40638006004c01c927b064e096a024c00315c649ec1b984568073004c4b8800300722364024821d1d022d0447e8b090ffa49ec28f89e322ee2712024c0130072000c93d88d900c61ff474082f10a3e2d0447e8b092d7500e6009800312e21eac3908049043a00e4033854100f239044cf829100fa07b445488fd009d01f600980030f56415c03cc0670006004c3d580390e5e0efc3ce946320163342033c0490006004c01c8cd10e5e1eac1df879d08ea25c416685b905ba605441380518882278c4e2893b0a42321a01cc0392ac60142024c003002601240318a1f0139018e0018cd10e5e1eac1df879d2032000c3d5831b077e3344397879d14e604742074049807201240ca81b900a3029c17889710e4202a2024c9e3012e004c4f180a70b723aac4e240398026000c401871f014e0bc47fb402991f62e8445240139406000c0148039002616dc01c821300271c8401480490026014449080e9133e3d544b8405180260124014872101d255d4014804900fa00e4001835f0b123cbcaad8577259d004e028804900720204014801300060f7c178806313ce25d44e4898d09aa2d0447e88fb120a2d945808a63117636ac258807900ce147c41f813c80cf279c4c68dab0102000c1ef877500ce2cdc06e8d8b107e16ba03cc98d1772268a033c975131a0a3c4f382f100060f7c3ad83470eea2cdc0a680cd01fe00dc23782e50551018e178805100c601f4033892116aa37d45a084d5129d019e009872100c63eec03380792d36107a03cc07d00a2004c0318067009201e428f85890242083462182f11682241445d88fb14c6262c4b98959138e18442bb828f0e4216b42d78da3020e10ac73c4079800601f402880130e42018c7dd806705e2012401c802907be1d6c3ba8b3700f20534066898b12e625644e3819b01fe0a3c3088df5006e23f424e8b65055205bc29987dc80c7019c17880510026018c04c8271058d02660248039000600a41af85890016187c031833300ce0bc40288721041227143ba84d5166e2d040a680cd11fa23ec13b80ff16ca2c0401b8079131625cc398816d03d207941ff8d831aad018e03382f100a2012401c802900261c8400189e506be162404c88fb1602018c03c877481331c8408f4079a1e60e3c05040678052012403c803900261c84033951e80f31a140018119024e1622033c00306be02e2028c049007200a424984f31f8901264fe8049007200a4009872100a23eec033899f00060c748b7848d0132053447a8b370eea181420c851880cf0124009872100a23eec178806700f2025e26a89c480f3043c5a0406785e2004c028898512da254c6fa88fd051e44ca028c04900260144aad89e30ae64b3c49088930242019a028c03900521a142ec805100060d7c30f800b0bc25d24057405180521764342800300720ccc009872105e201441af861f0016178422e80af1e5e0534995851f04ee3a040138b411ef223ec0e0820480a30bc4014804900260f444e0404993fa004c024805100f202b410e895712e63a0477d4079918625b419180d9043a3e2a028c029000600e4028831d009245bc009868503c6025c740860911ea1944354810080a30bc40288079015b00e401481390836139caad83cf04ba1cca03cc2f10026230c07a4051809200a400986850bb2078c74086092a7a23ec58080d90d52194447a8096809300a402880e4807327f401c80290026000c0248079187e478ca8383132ec6060c0c580ad099a162428a851108e21cdc010943d186d02b601c8003009201e48f19763117a00a4a83818b030600dc1898c3f0026524c39080ad018a15cc0658cf90ef6184449082ef129d032e3558adf12b2184435140c5a9261c844f28937118627044a9832313360c4417087dd120623ec29488e51602098c06590f2815b1a142ec8f2f26ce096c22c851880f3004c0249493007200a439080ad00f2092c7dd8b4111f62c0406280e92a2a5a6c63040e9800622f404c80cd166e1dd42cd8588818b004c024949300f2092c5a088fb0e423eec05680e9018a0c8c308815d129d03a6390951513363bec4a540c580260124a49807904962d0447d80ad00721c8404c81eb018a33e40ae8ade818b004c024949300f2092c5a088fd11a202b44f288c3022219643194079815a004c0248039005201e44f18971133e0a444e2893b061213dc0b9837107560ea47c140798c3e000c18d83b3117a02646b286a72f123604103845d0342031403c9168815b004c024803900521c84056810301d23eecaf08965125e252c308878e81d3187c63b81870173162479740ad80521a140098049292600e415d872100060f7c056824b1f762d0408888fb0ae62c0469b877f118e16fa056c0290bb21a1401c80030c3e31dc2ff81870832117479780f701f622f435397d5231a0fba033cc1f1389012601c8029000601248f18e332a0d012602480290212) (ReplayFast.packedGroup 6 0xc500802f0f66534401989b306fe29340838dd51226131c5aa8a3b0c12123c7f48fb923f2175413f8bcf004e05241a240338722000c1ef802f13f62804a6887212756255c63288cb16361bcc4cf80331f1e2622021c05f00a2010c4b8849b0b3a029c51d88fd16c62cbc4fe866d196a1d8405089fd01fa280a021c04f00a2280c02188fd168202b405cc48f098e02f41a2404392e226cc1bf859d00be126c59784ef186633345268bf3133e27ec33b851f0086124c45881c501b603bc2888bd109ca0d8caf38988808725c44d986cf00be126c5978ccd149a19dc6d887f5101a29b45b2837f18661c842be80b90bc60ab402184d3197a02a447d40b98e4228ec47d8b0112d5027633c92550ec1013e50180b9015a013c04e40b9815a0a0c028897113f6027405c88fc813b2d0404e834481731c84468829d0c122b446ae40ad940601444b881d111fa2cbc9d58b6316ca04242ce805f093602e466689fd12ae32d40b890db015a03a445840b983a223f4597805f017226cc4ab80c117e5043e3e593b10e0e1c2424394ec81734eac0e888fd11f62c0448187e107be1b3c2778957133e05c411e810f017220aa087c7cb092613440e2887714b213942de8026821301444b88107a9a24eac39081d1105623f414e8958820753d441b873f1e4a50f434182812991031606297b6820304043ec86d882031fdc46d8dad0d6903fe339852f141103f62ce80e881f715f447e88fb165e2c046d8902f0ec219944b540e98c1603a207ac57d1bf103a651d88fd165e40bc6d8890311ca2d8c527866d196a14bc3fb8a6d109a222c23e85e710421b7c0b8826881c31944095870904860a1206ec5491681035648288bb11f62c0447e8b2f1af2149432c869c81532e84580857d01b2126405440af815e2c8a065c7210b023654a02839f15a503161f98912817319e451d88fd165e36c433b87f7109a20d453688fb14c62c0448187e10172437452540b982e208f4136819c815f15cc08640ad81de03c4156402982a200a2054cd370d65028607885e72ee6086c458405f80be026a03cce210749017e4e2807912e227bc05384cb00bd02665a0890311ca23f458480d50696012203cc09b138a01e4050902705e225c410e828302423dec0288a03014201e44b89027043a0c244f180a50e4214d414186251276535c04c88a9116e247c34e40a58a6a0a6c14c87e32315028605089c4814744244d940a180f204840018b4111fa2c24a55849e80f301e404d409da3e2026614183330d1500fe1c3853f007e075a03cc079138901f61c38abd01de127203cc9ef12e201e454784ed091e02f44ab407992e207b449d83092345017e8cb80e126dd01460018a00809f1f2c8f8828317e236f435493b102862ff2024cb4111f62e8458084990d4900e606983628007073c001401d961a3252001c00300f1004e38280270296103a001cedd00fa026c001803900a20074009809900be012493d8ae319b2147c5b08e81270239cc027809d12a6252c49485711861027600e80510072004c04c800300be012466c927b0a3e2b8c5b093811ce6013c740809d01460a4c05040a3933a08cc4488b9a813b02944f0404f9d0225244c3898115122e6a024c00300262d0c00180510072028c009805f16f60264367801d0092254c4b08949031a252a024c04913f2264c8d589a88093013c17d80490c1e029439d809d0ff102968d5899a81470014a49405f80062dec3e081aa809f26144c5809f130e26042b9860f0a42326467c885307ca5014444828a8073026c00180390f823b8c001803917ca013a024c04913f1013e01c809900a20bc400e80031d02013c02f871f01434eac60c404f9406278c740803900a2000c027834716f60bc45a080a10302271a050c2f1168223f45b2801d00060f7c3ad809d12d2270c4a78981051e5b742c8882a813b15cc7748b4080a3000c03c80510626027400187c102ce481c59a825b08ce146204ec0030f8253e473a879080a301e40288b430005014600180790f8201441d98c7e80a3028c04e809b000601e415d801d01420efc397915f17ca300c4b886bd27560142050c01d014a028450140a59d0227844a9896d2f2e0c1c8ca40a19d02007400183df0ae23eec4ce89651296268410e8b9b0c1e03d447d85470d622e8439c8878813b000c5bd8078809f3a0400e800307be3eec4b28997043a02a200ec1cf00f2000c1308079003a028403c801d000625c45f2809b1d02027402789c4813b000c3e084250a05007600e807900060a0c18d8a0300061f0417c83bf1b4211b200ec0790006098404e809b00f2000c1ef8e8101420bc405180a5068e2f944e280a9000601e45f2801d138902a62be8521225a07241f28ddb11fa23ec69b82c50b7e207c36140a580f2027405082f101363a0438f8eb88147026403c401d813a261403c80a112da0a3c04d8e810006530c555842506660072050c0030f820c9c58f86fb08022d8400ec00305061f04281801c813b000c03c826100f201f4001831b013602644f189c50a422f1c1c78f131645026600187c102cd01f603c8be5000501e6009809a809f2624027893a80c7052c1de8412809f00f41478e96809327844c3919d133900a638284108027000c00987ab007249ec28f80630052236437190650146155ca83899f014a))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec58094d70ef5046e74087210086278a081c5d907660d840fd80b50d0e143420e844308aa11a205ac191117902268628659011222f200ec3df0c3e02d4090811b1681003e0078331001e00744b88103043a026a081c00f1f4a0bc200ec09b003a25c2016c7cb0205007600e800f06120874813893b0f96095200ec09b12e2003c184893b14060144007821d05e2409c65f81a1005a0bd430c82831d02073c174801d0766271412881b91c3622dc48f813d13c500760078309204e0f7c74081cf0d9e278c4e294d7133e050c0528ea11a6e007209ec5710a4a1a7208dc8fd09de02fe063899a805b003c10e8309204e0bc402f893b0c4a02d200ec4ef123e22dc7f291350279003e0e7809b00a200b42dc811b02e2003c0168971005e05cc0288e81168223f459785b903ca021c86c801c80ab14944e0401d817e25fa007c09b00a20154007802d12e216e40eb81e903d607b44e289891276255c295828f007a01ac643801d036606f487241eb846e054c3da848f09da4504165841083d301541c8802c83af05c402ac051005a16e402a8e810271015602a8050834b07945a04055805a16e44b8805513c6078c1e5405582e6106c30b8e81005a25c42dc84e7006216cc1e786590d3e180c02a88f5097e03dc1b381d681bb15c406e400f813600b40f4897100a216e4017808b034a003c0f690b9133d003e1c9831d02a6003c7dc41e9813601440b98551005a25c40d2c02f011606920f2c8fd09de266c0f1c5710a91075e5a090a111fa508c4cd402d9a9200b20eac52b11a907066048762805b00b404d4195886a1dea0c3c9c5099614ac6074139968223f470d89c4805b00b402840e799ee44b2016c02d02e6039c2a8811b85862712074c7cb09c218a431040e78136280c4b8818701d2039c02889fb136627141bf8f59099644b46ea88fd16aa19ac5978ce71835039e07480e7030e00b40b985d90cfa036c331909b004e01444d989c5099644b46078b550a3e306c0e2838f1ae21332074c0e7030e00b44e2912d11fa2c2492487cb29ea054c41b84e509d218dcbf7802681cf280c04d8187005a05cc367848f0c2e06540e0811b023a04240748139225a0dac07388fd202633945b288690c2507064b8960b02e6267c277887f11fa247c5a084c703da074c1cb901319ca0fb42b786a904b21514a184195832a0142087c7cb0c2e123c33e810f0c2a052c2748281038106560b981cd032a25c20e6c7cb091e23f448f8b4103da53d441b856f09c218dc3bd869f0d522ab20e0c6370ba506b6ba985ce835713bc606419d841e0fb20c3c02d02e315440b9410f8cfa043a016cd490059001e607807b000d028e19c87ef0a5e1d7a04bc52511f62c045aa85730ef634dc1f286b310361142016c09b13c600b404b8a0313c6014401689c509aa2d041ef807a812f025c4e28051168225c447e8b2f0145059603d80508253036c17f84450e45031e4cb807b01d100b604d8a03005a05cc4f18e81117e26cc0288971043227ea016ca0300a2278c4b881730836185c801802d1f763a045a0899f11f62c0447e8b2f018e185c20d83b32e321282063cdb313f6262462980c702e21fba021c8fb160215cc2928b231a6e16fa016c9711d022d0447e8b2f005a05cc30c804301fa27b44de84ef17e629344d4851f0a4a196436284930bc2143c28a84710b2a04a41b140439d022d0447d8b0111fa00b40b9805113662cbc2778a4d133e196420d81271f3605940e6877b0efe1aa41c782791b0100b64b88051140605cc0ce802d1d022d0447d8b010c32106c30e8283008612842878187039a5c5c3bf40439d022d0402189e2805b186420d90031d022d0447e8b5509de266c4d4897d005a26820cec28307be05cc30c819d034a0ecc0d68e81083618745a084a1030e07340d589ed0a9206e62878362835b0ecc18d861904a217842f897492b1247ecb0485ff21fa10741f441ab91f62c0415d877f1a6e278c2df80430a3e169c1b141a5933e067627788fd04ad066e47e819589de267a0bcc1c501b6197c0bc418194b205446de8180831b009435c82ae83031f2c26f848f14b2531441b8151276200341ab8f9482ef14945c741738066026a0b7d40502dd05c66d587f102df186c3be4003800618e205bc003016d0136001804c82d7000c27a40c980060322055c0030155022e001808a810f000c04340078006001a0b3c003239105760018a2282b3000c5b7415780060caa0aac00326d10536001820a8293000ca6d414580060eea0a1c003295504e6001958e826f000c18f4133800606b2095c00302ad049e0018154823f000c4c8411d800626ea08dc00312f1046600181328223000c4a1410980062732083c003141d040600189ea81fb000c50b40ef8006257a074c003134d035633c86f4806700cc4f740c589a2365c16c40438ae60352019c0030066010c2dc8a0113c6149465a89fd005e0312060c677017b14e450440ad8a1a0562027c44505fd010e028803312e2280c4f1872129ae3a045a088fd11f62d545978b011a8a5e446668d3717422c0424c8a6e8067017c0218971000616e43bb8721140200cc05389fd1476293c3368cb501fe23f448188fb136614c459784ef053a239453187b7199a267c4fd83b903ea26241478361020208040fd81af237e0a1c1c58a728067) (ReplayFast.packedGroup 6 0x16e4a868abd1a7a0f0c47e852502da00dc597856713c5022604d80510112011c0038971030e16e2044c051000e00244b8902700660224045807d126a17c2003c09b140601440048331000e064c0e78971027a002447e8b55165e40bc4d989c5038e39f2003c05112e2126c003859d039e00248138091008e0dfc09e817111fa241c59787e5205e2fcc526845306b603ec07540918012409c0198007001e046a023c0091365001e04d8a0300a2001c0e78a031d0201440049027168223ec5808971296e0e3c02388fd165e00cc04889e3001e002462085772ab626cc204817d0bb2303c52685f12e32355428f86590c02546c25e40919406014402381cf13c6002481380331d022d0447d8b01296e0e3c2bb89b30812303c6aa851f0cad011e5018051000e25c47408009204e2d0447e8b2f0066278c004804703fd001e4b88009204e3a045a089e32f16001a043c5f11bdd017e1c797308013002404d40478a3e14942498fc4807f15ac25e403d927e03d44c6401d9af21d7c29589c08017292cbdf8a6c8013014400e800905e225c410e83091276002c50187b7077e2102005c01d00120bc44b8821d061224ec34d801d00120bc44b8821d061224ec174813d0e42003c02f80a713de002c01e83b309c6054c4b8800f0e022a1c089829d13f635a4ac4403d8766138c0a982bb07be124c268803d0262197c7658f45069e1c5466986e8807b124c26881c5068e19b44fd955b053a238448f86d90206485c8e8858310f1002e09e89ef0cda25c400780a7133e45e4af1400992e20644019813d003a1c840058a03010e26241478009182e05c2004c01d006606440058a03010e0024007811b138a075449d8333016d002e004813d003a15f400580e7285e4eba005c0090afa06441a3813d0d5e002c0b888fd11f6229c580810d1bd1002e004857d001e00cc00589c502360072005d12d0a9e23f2004c033027a0074378800913120a3c01f800b02e2255c47d86110c5e06645808d43016a29ba005c01d027a00cc0048989051e00fc3788191001e00f40738583008e02d45378675070a375487084c7068a00dc00590c6807f00fc04840b580663d64048c3b11389011e91583ad124221845aa93ef09862d0201ec28f0de2556c023893b15fe23ec5319087071e0682004c6f103220d1c019813d003a0f7c00782bb07660684004817112ae240c47d861111ca2c049d78ad30b0621e411a822f0db257f432c89fb0cc6009c06988bc8013003c00e803303221bc41d981a1027a039c2b78583007a05cc10888fd165e40bc0049233070e27146d38493018a27ea01ec44d1eb202d44e2807109a207dc0084009835e1bc41d981a10b3a1c841ef87f514da20a4425888b02821a6c004847d12760d1457f890311f624144728b01103209bc048808f0db600f40328659138a47ec68f40e780661c8400780e7023627120d0d55b1ad2365c26683610262066e0fd8636832325c4044c13d0112066c0b840898066003c4cf84ef11fa2d0489684c7011105ce34d834482e337d44ab4131838a197c013411b89be08c2043c2dd010d011e19981530dd61a248248637008d044e2be891f02fa504a081c4d10926586c32f8d97004d02962c183ab0efd007600e805080fb1cbc5ce808a803b278c05289710b72007403e8f2b020502964b88a03003a01f44f18f2b09d62d0448288bb11f62c0447e8b2f1b6604f481789891276535c9158dab1f9e04c203ec01d00fa25c405289e3049616e4081c00f0a4a13ac5a088fd11f6241459788a709de2e8445d87af1b6635e44fe86730fde207405ec721171e44fc76983f6814b25c400e864300fa25c400e84eb168223f4277899f0e5e3dbc8ae8b7480fb25c400e86431406278c00e84eb001e2d0447d8b0107be06ac15d811b0066535c4cf91e700f6586c35481031389007602889e307be020400e80a5017a25c42dc82890e42149409e898912ae0a3c6fa861100fa23ec48280ff0c5e298c45d8e8102263b141fb40bd9406278c4b88289027a26244ab828f1bea18440cc807d11f618bc5808dab14de19cc05e40a5803a02940b883bf063a022c95880df1ad2069a0b8c01d014a25c410e85b91d020692052c01d2e3a278c50180a51d022d041ef817100f627120b8c00f1d022d0447d8b010e4202041ef832f0066535c8f396c70d52040a052d5f1003b01444f180a512e216e400e82f101020f7c292813d1d022d0447e88fb120a2cbc5d088bb1b621ebc2b88ffb0aa504f600789fc814b01444b889e3003a003c50183df01020bc405289fd168223f45978db3120a22ec47d8b01205e26249158dab1b160fac53740a58066003c26384d5011308c44e2401d866600742dc89710e5e0efc943839900a23a04007808913c61c84018842f138902260538e5d11fa2cbc2778043933a3c8c4cd401d92e2278c02880890086007450182bb1d020d1c007872107be00c44e28535014a27f4a6b8ea10da252dc69b90b310f20a8489a8caa8113010c50182bb010200c44f18721133e13bc44e891f216a52dc1d4881113b9010e0078a0305761c841ef89e3014e3a0472e88fd11f62c0402884ef0086267c2bb817d0a1e22f200ec00f14061c8400e8e8105c500760b98a0305761c841ef85d900a200741a38e811682046c09e86a913c6040c04489c4827b)) (q (ReplayFast.packedGroup 6 0x23a00fc01f00a100ee08780ea803f00ec06e801f014a00b42dc855103da267c4d989c516820dbca1940dd805a029400f803b011a16e42a889b3131227148ac84cb1c4100ee00f802d0b723a0401d8b40815700b42dc89e3138a038c05540d3a3d22712047c9ab1382149441e408d800e185c43a83170bf100ee47e8b2f0155007e00380a5005a16e439083df1c02034c4cf817301ba1674423855103da24ec4ab8989138a0a4c03588a9102a217c44e88d705924b3400f81b510520234047803b028103760528173005a16e449d89e309b603720b9c00701ce0012069c0a5005a034c2dc8551138a14ac25340d3805a16e44f181e3147502e68f48932814b00b401794d1014a034c0b993ab133e26cc1b780b91ba905ce052802d005e53444cf89b3289228ea069c00729a200b42dc80d32756267c4d989e306de375426a84db138a079c49d40d3a9a228ec50488fd0a4a2cbc4d7835513350296016802f29a216e439080a501a64eac7d2899f138a262414986fe81a7001c016802f29a216e4390899f0226211c4c48293115223f40b98c14814b00b401785b913de27ec06993ab014a0e444f18c0924b9034e003802d005e27bc4cf94d10b72034c4ab811329f2211c4c48293068a4652089c9e30a4a2822069c02d133e1c847d280a513122edc60a40a587223a0204bc09d071100b60288a03000e044c0528097005a267c4fe80d31f7e2d040b8974d0236565a089ca03014a025c01695c501a615440e489c4814b029450140c1800e19f42ec871b099a060c7ee40a58226025c390899f136657144e2836f225a3d6426590f511fa23ec48380c110d22c043f280a5033904f600f93c714f5044e08983b10059044e501809701a71c844cf89b32b8a278c1b7837b0b4a39ba04bc0511406001c4cf8097027a044c0698b4102e700141a240d391f6034c58083a71bd1044e09e8113012e267c016819103262d040b98f2083273efc4fe4191800e0c4c9cc8e750e5a10740be955b0236137c00684390afa18249d7417d800e107400c86870e560fe2011c4d7002e008a09ec007133e025c089802d076238043908f2111fa23ec5978b01138a00ce05283f113f9008e2ec80330886008c8248e468047008c272923b0615044e4cf83df0e423a045a088fb16aa2c04a5b83a702fa044c09e417d8e925a1a09ec0071d022d0447d8b01012e04ac016831300c61cb422785d9209200cc221864f2222506cb008e4308c655041854097800e00b404b813d02fa06443e5800503da2d0447e88fb165e2c0406c89c50d524d3c32c87468323024c09e4187a2262712049c0070626125c049417d8aa200b20a5c007062639d434f872d083a155439586ba827b1c847408b4116aa0f7c089c00f13c5043e00383131cea1cb420e869f01ce3e6c2458436812f001c016899f0e42025c3e58551021e123c0e68b2f027a00140f68b4111f62c044e28f590122044c0ef869f09c23a542b78eee827b040c0494097800e00b47008e81168223ec580813d01d6025a09ec0d5012d044e5698a511de61eec4c54103800e1f2c189801702a213848e286292879024e0038e0101ce003430b872d0832024a07dd14f23c503ae30b80e702c600342d58007062617b2073c0070626185c43a85f881ab001c18984931cea1a7c396841d0a1a12f45c68f9a81a73efc4c640c5aec61442031c00706260054bdd958b1fa500ce00c85d92092110c9b3400f8012003a016c051140627bc0168721133e26ccae2836f00c64eac01989c5099644b487a8dd511f6241c06080d516021f948de83ec8067001c1b7849b10ca00cc49d83450b3a32f49c381c11baa030433c80c480c70dbc704890b00c623f447d80c106f62cbc580978f243e37a4062c677116103061cb9242805b00b402840b585263fda016ca03016a00b493e40b5800e00b405a899f13120e9c9c38005127502d6003802d092602d42688a35133e262449d8cbd14ca112a05bc00709be170205ac02d1d022d0447d8b01012f535c777402d93de001c18983df0e42267c501802d138a44b47ac807b099623f447d89e3165e2c04bc78091014a3bcc02483f103921dfc569822f0d6227f42b789fb0f960f4c20a85d31d2a052c2ad8026805b001c18983df0e4239d405a802d27561324715874d10ca006449d834507f232f404b89e2805b001c1898721147623f447d8fbf2a9e27f405489fb068a00b474040b5800e0c4c73a8721092602d49d58e2b10ca0064226893b068a0fe465e89e329ae23f447d8b551a8a2cbc580978f014a02da05ac007062628ec47e8b632a9e27ec06080b513fa19b46619506818328ec47e872111f62c040528b2f2f1e278ca6b9039018202de69b8a6e816b001c24984d10cbe50f418991c5000e124c28684430ad657b415a40918a7e40da044c009222a09ac889406386de1c8451d890b11fa23ec48392430a7a2cbc58087e52f1e33948fe89db07d9011e00383d30f960c4c031865929a24ec4386403386de278c49d837b109100c6bba87fb1145003e29285b480130a5c003c09b00a200240238089039e001c4b885b906fe27144c4828f05e50026028800901120b3c019804712e2003c1bf813d13120a3c04886090c22106c4ab80e5046200c42ec84c725560cf2048c00712e202244c4828f008e0dfc00482cf0066) (q (ReplayFast.packedGroup 6 0xce3908032807f007c0d982eb000e562c00480070366000c50183df003e0ba439080a713c624ec26d8e5d11f62d5458081b50aee586c028845100f6147c4e2874d1c56105c221803e836b003c028419597ce001a0b9ca9d000d047e07782fb023d05ae21880068223386c00789c080bf03bc18881108007000c02f801f146626ca0b4c2ab05ee074a08ec11d05ee047a02fc00300be007c0acd6a512ad054e26581d301270c344a7405f8006007c0238bfb0006007c02f80930173047418680ee8127007c001805f0e8a024cb52894d12a60f844a740a18c2e0382049c007003e4e641cd405f80a2000c02f8a0300ef278c4e2807587c226ca02fc003003e005c023d7d91365005e0f3800680070144003801f00be01dc00f805f00060034023801701264eac05081ed00ea02e2050c00701423c94a83880723c5028600380b706ae54948f14003808e005c02f88370a3e05cc0a987cb179615bc00f8cf5000e53e400187cb05d2054c3f5865902ce028422c840f077a0922050c00729f2000c8e2816b0b8a50f40298f792ebe0ae2023c00700be007c03b801f00be0ba400b8159012605a40f680a1008e040e4aa8311127102860038159020609ec14080eb0c6e006c3188027087e5d9c185404780124eac72e88fd16c62cbc584859d003e011c3af876101e2028429e8957013a0c442524169800e134424984df016e12d425c84172a49056600383d30f96054c3f580eb0ba618dc1408aec81d713940b4405f803e017c175800700be0012062c16d298d017e00b805f0366280c0038e010506011c39080c503da03ac3048d5d0d5227142be8194818b001c26f81dc80bf005c5018007003e0ba47008283008e1c840ac87cb17e247c435480c50a3e017c8d240c5800e1b3405587cb0df650f427280c482b3007c17481b4825b25841888944818b040c062843f0a25031600380c506b903ae72e83dd11f901de0028e72802f005c03b8005000d01de175801e802f005c03b803b1d024eac72e80c391fa278c042c571018501de5018009002e06cc74083df003e1c844f185710a4a01dc228893b11262e8c8a68085030d01de0038e2b003e0ba473a80171c023a041ef87210ae2149403b8e5d0c12122c07594d12f6e4c14061890d133e247c44383511bd103ae0038525050636f40d0943d0e161aa406c8925117620140968d2280ef2d540074017940601dc00b80d501d5005e03b801f002e031e49d80758622255a00bc9e300ee3a049d58e5d02360f7c00f82e90e42031c0ac81bd002e0064340844303721c54731865527620a8c03a873483731a0400c8e072762501c01281b8837b001c158836d2e1906e6003943d0882602c1be411ba732001a03bc9e3000e38040d9801f05d206d408d81b9088601da0dcc1b91226224c81689c480ef006431282830d02068403b87150caa5f5415181e08373534493589c48237001c700811a80ef001c1da83d900ee0df20acc8fb160223f45978158836b001c3a68e2b0a1a105c71884bc83670fd400341ab92a60c4449b41a1890a1ae43854159a9a240e4bdb876102b25ab429c8377216a06820d3c00702ae134c9cc8110834b1ac456941a18fde3bcca02877c810f021c003408381061d7a043c0572446021a01ec03d14210676ac8800683333a0423240558a5601520c2d76306b905762d880068237001c19382b102f6061416a40ab800e4f6c266408382ba14ac041408f9682016e598801c805b016c6bc89ae803f0144055802d0b72007c0f68b4111fa2c2491080ab1389007e003801f011e046c055802d0b725d3479088fd165e2714295975c832327248278e1a8273001c4cb852b256e42ca047c08f015600b42dc81ed027105c600387b706260efc5de8063048a0ac43968bf50312057c20c825327b21e82047c02d016a023a08dc0ab003e00b42dc80a7032228ec47e8b2f2b3214ac0ae8997138631244e440b5800e390400240ab816a007c055808f0236106c0cc817111fa2cbc0ce899f000e106c6c3872b0cb223f4597978c833b001c28f8f25303a34ba05ac01f0156029c51d88fd165e27f44cf89ef189226ca055c007005a007c04781910156001408d84df001a02d43049010816b00b40478191003e02d4055c0070f6e2df49cc80630e5a00640554191803e029c016808f032202d64cf80b51311064600387b706260efc082c245081902ae2aa848909be0fe48da85cc811f01444f181050156001c01685b90a4a0674082801f0836095c47e8b2f011e35e4697872f0cb206420cec105003e00b42dc80a71f12010a0ccc01f13f9041608289e283231cac5ce410584ae23f40168191011f00b42dc808f003e2cbc6bc8e81168223ec5d081930ce604120c9c83f131a37e449f4191800e16e45be80651d022d0447d8ba10aa505565978154829b001c5be806513c6038e2a985b8811f0144071808f01560506003805709ce3f4491185f0821f47a44e440e3800e00b42dc800516fa01947408b4111f62e848a989e2811f023c00f802d0b72074447e8b2f0086037e00385b9000a1cbc5de8e0701ba007432c94d101be29cc22081a7029a177451b40dd800e015c8f14043ab32010c29289e7135e31244f040a59a1a279a039c3bf00e62df2047c007003e00b42dc83f5044e5d34053899f147623f459795990a56) (ReplayFast.packedGroup 6 0x2bc0ad4083823601549d582d280ff001400f8003004601fc006ca2d275604844e2800d0006016c016407fa756001c74083170006008c72e88fd16c62cbc03a97b72d5a4984a564075800601be00b805b0999008e003805709265ed4285850d00360adc0bf850f1c21007e0288bfb003e01bc5018007000a079c0118e8100fe15cc07c86cf00e901fe4d789851c3615f448f8ba480eb18ac7408573026a153c10a889d123e0afc4bf406f800e007c00281e701020aec09089c51c36227448f8a030e4237a406c857d09320904812401f803e0142032c007279e036c02d863700c71334ab28130803f2fec00f405f9f3e2d0202dc0db1d3d00b672e88fb1602000c06d84cd06ce55941b1838f16960f6c56982ff024a1aa4016404f800e05ec0f940178006036c7a28016809b050c19f97b6805b193432281730da9008e003800503ce26ac4e089810aee09ca00fc007000a079c4e286f100ea278a00bc00301b60d8c1c783c70a8e009c2b7804e800b001c194800500de399a002c007000606cc00280070006005c0d9801f000e0ca42dc8b2507720d84baf86910572102c02981470b0d00162108004803f04ac002800706520ecc206869100e1005e003800329f20f7c1a38721003e06cc1bc801701fa03bc09b811f05f610840d38149028a151c47d8b011742202200bc0070012000c0d9837929f20f7c1a3800508424eac7408e5d11fa2d545b18b2f004622f406d81672f6e005c0dc401f803e0142011c72123d204444e7401f800e000c0d9832929f20f7c00283b308424eac740801f1b7635a4931401f801228ec47e8b63165e000c1a394d12f6e375400bd4ad2ee603c404b401585062c941dc87b52d090036a688dce8007007c001800d008d000e00f800d02b2001cba6800d000616e400f8015017200b400b80230a5656644898b5502a6035a016c01f001a005400b8023000600bc0b380b90b724eac2a54017800e007c00a800d273228b200ac01f001a005408e80030b7200b400b81ef085219b402681950106244c5aa81691cb90136003801f001a047400185b9044e00fe0b08032805b001c00f800d002a047400185b90e4200bc5fd94d1044e00b4489890d11262e8c47680030b72007c006874b02c21c8426282bd130a307c4c0401580a2001c0068003002a01340538be70b7200fc72e810f11fa2cbcacc80830a5622ca01fc03f0029010e26589c2807f001c5f39562802b003400185b91d0200540538e5d11fa2cbc0218050802b014400380031d0216e41138055005e00346da891311265aea006c003003e003400a8e73007e016c423817080b7007c00a800d1ce600fc01d81cd1d02016c45089050271016e003801f001a00540d580031ce62df403280e2807f001c001800d003e005473983bf05d200fc3db8104807f007c00680150206000c739805f0b7206ac292803f039a3a0466e403f800e16e42928b7d00ca00bcbdb89131746154a00ac007001a000c2dc801f007e005408f8b7d1c82019408085531142241407780e70282041c3088144802b001c002803f002a1064031800d00b601cea1789fc80b7001c0018e41007e3a042dc805b003e0ba401986592222399a031c0e7007d016e0a0803f800e003400185b9003e00fc08f8b7d1c82037403281010212055c2908c730aa500fe00180b500060034740803f01ae23f459780de807f000c01f802f02ce3a0400185b9001a4eac019403f800e0374002403380b63972006c00d003e06cc1754019800e497c904400d800e007c1748d67000e003400c81ed00063e9405383bf1cba23f40aa87b7048a3d4a00cc00700061cbc00f82e9077e4a1c00c95910b9100660038003003e0ba473a874d000e3e94715801907f2029c7408e5d11f62e840a6400d800e000c397801f05d201ca001c01f001a000c0ac4023812626aa001c01f001a000c023401783de0d0430588128007001cba680170006267c05389c5099600cc0da80fc802f001c0068be7002d003600f8003007e01fc0e6942f000e01fc0de81ed003e00fc07d8063001a0ba40e292b500060734739805f025a1c8472e88fd11f62cbc58090310122071c7df80bf00463bcc90b40fb929e0c4449940bf800e03ec3964063803e24bc188894a801b001c00f8003007e01fc0e68e7300be003409681c5037a0f7c09581ab2926018c3968163017e39743048419087102fe39088fd11f602fc5978b01207240c485a905f001504e6a178e5c80ff001c00280511406071400a807f037a00fc001801f05d21c840ea942f03ae397447e88fb16122c040ee8fbf02710776244802309ae1a64b6341d7837a558a0eac00313f90056003872d002a5c3203fc007038a21d40de803f07be000c501812b00c61cb400c8e8113fa50bc72e88fb160201fc05f844f20923efc377407f807e000c01282871d02000c0958a03003e0ba472e88fb160201fca5b41cf81d614420e6c93f0622256a0e2c1bd007e000c4cf89c5059a280c019c1b711f623f4019805082cb280c4f18165138906f601f801f018e53e4003403f800e00fc00f83f505d500fe003958b007d06e64878e5c807f000c4cf81b3127600fc4e284d900a206d60538e5d11fa23ec501803396022cbc0194185800e197c22284e109ae061417f403f800e38ac01f801f05d239d43a6801907f1)))) (q (q (ReplayFast.packedGroup 6 0x65c071821f19ce01244fe86af15a5014e001804f099a024c28f85350022278c2b781310dee0f140d18b82805b0174002801903da397447e8b090c56000c367805300ca016c03b802d294d014e00281ed00a6397203bc093003200140f680ab002e280a02ec019000a0f7c4e281ed00ba008ea688003068e39740dc88fd16c62cbcbdb853f0a7a008a02ec0030386001400c81ed138a02841ef8e5d23d202ac0b2813101d618dc0c287051b75008e07e809d13dd004e06e8283002605446de818c803300d401181af000a0174049893b13de134c00c405d800a012ca9c8a0911fa2d8c597876101e227bcbb9809d0012179a02bc01913dd00d6050813902c600d2011c05d29a2008c01789fc806b041c0a2402393fa00140118035008d008e01194d10c5628ec029c8fb0083001439083450152280a01ad4d1000603ec050813902c60512011d4d113fa00762498003000a019407d80ad01b6042400d836300b2142cbe6400580a200740028056803b0104002c053003a008c01a800500ee046c5168a090a3e021a03bc053003a008c002811b145a05540b680ce80830104042405380a600d40ca8057803a008c2a589c480a7021401a8195008327143788005003a06dc47e8b2f038e008c26581b9161242ac47d8ba116021c844d984991e9a12da00ec01d00a6029a011c0050046023c02b8a2d00ee030c04a86730cea2af405295630081029604789c480ef023c00e80050046015c42b8a2d0b72021433a86f111fa2c2447d8b01165e001439084bb138a132cbab85830d4a3d344fb897e80af023c01180770cb2000c02b814d02b6113405280c30cea03b404592b100fa145c88040ed800a271429580ed0e8a2af4265804081db00140ac89c50a56001400e8f21157a23f447d8b2f160201046f48ce703a5030e00e904f021d029603b815b0cb200d400e80050b72135c09984ed083212240ba84690b9a1334280816b15ed023e0a08076810b00744fe4023804601da040c8fd1612538203bc01d00ba27f2029c02300e50136286850b018202e400d403f89261c6a01ac005003a3a0401a8053009a015401f8a2d10ae023c47e8b2f03221d8c3398675138a010604087dd01da1fcc4058040807f008c01a804d00a63a04002801d014e397401f88fd010a0292026c5b90099014e00e80050006046402683c90e5e19040348103201501360028a0300ee00d6002811b009a3a045168b4111f6030c58085b910e6280a00fc5dd0a6d00760288003003a007c0178005006a1ecc3b4871509da123c0b8869f00a6053c09a85d701ee3f0201ac01d000a000c00f802f0116008c5168e811682030c2dc4007806a001a0bad111000d05c631d800682d3172c00341678eaa001a0b1ce31000d05862f9800682b7223c0034157968a001a0aad28b000d054e2fa8006829b21d400341498df6001a0a3d315000d05160c78006827b167c00341398bee001a09bd1e3000d04d69118006825b125c003412baa0e001a092c25f000d04865c68006823f3174003411d91d2001a089d58b000d044659e8006821338ac00341079576001a082cb47000d002600481748207192c00341019192001a07ec009071103ee9e7800681f335b400340efa7da001a073c1d9000d038e00493a481bf380400340dd963e001a06bc313000d016602c800680a7014c00340d38562001a060c2b7000d02fe15980068083002402040b98316001a05ac183000d02c60c48006815f05ec00340a1864e001a049c315000d015e18b8006803b014400f8003003a015c017808b0b7200140498a2d013f534404bc0950ab9024e5fd801c80af001c3b487170f66015ca0e93951ada59d455c8795167d0076028801f005e53440028003011616e400e804d145a4eac089404d800e00140f3401da9a200744898b55138a013411f80b1013d00fe00e891316aa00fc51d401f803e0142046c0070bb202cc464961e810726cc24c807f960227144fd86710cd65dda03cc05b099a2e72011d74d000d007e5018007003e008c04681412e9a001451689c52d960722011ca03000e000c00f8079011a034424784ed0b3a5d340028a2d0c2e0504040872101262d0447e88fb120e01fc5978b010fca26cc91a808315a61dfc354856f01821514011869f0bb61c2c2878221050a091c12183688127007c0a0956281070e7c1d0813d009101fe47d8b010006001400f89ab13020e745d28ad30ade1aa42a2869f0e1608842c74079800e007cba6800500060234516814100fe020c4f689cf158201e2041c0070006001400f807f2e9a023451681411d022d0447e88fb1602386c126407f800e049cba6807f0cfa176402d80db01421334218887d276101fe00380230bb65cbc2878e1126a9008e00386171d4a523c00d80cd00a6488c9aa401f80a2007c002807f0046280c51681cb03a101fe011801f02364eac037d56301a5008e03f801f004601bc0028a2d168223f4597800301065edc048c0db00c702440314083a75628b45a088fd16c6024c001406f804601fc00f8a032756397447e8b2f0006020c03797b68107000c28f808313de4eaca6891988127147cb2f806381b6016c03140238006008cab1409183360d9a041c05b099a05e203fca03003e01fc0028083145a000c1a38e8103322d0447e88fb114e2c0406c87790482) (q (ReplayFast.packedGroup 6 0x1ed4017800307720d8459285b90012001400f80f3022e359434f80010782093c103819d01f1007e20896e50502360408580c100b239a2005c051003e002c004803d800a011c018c00501be0194739401f8016002400f8009000a0e6c08f804a803f000c174800501be034c73983b3117a01c4029915d2d66042a008c0112442271a008c0cb01460ce4bbb400b947623ec5808009000a000c390801f001600c450192172d8e0e3c2b780d10aee15f44f18363019a00440ae850e8023134400840319406002c51d88fb1602002400180d1173a00640d480030012002c0688b9d0032007c51d88fb1742001401e80ff11fa2cbc584834707be01244e281ed222a4d3c10f80888033133408082030166067c06f8f3c8017007c0058a031476126c47d8065000a132c5808721127626cc4fe82171eb20f547a6922914dd002e501801f0016271451d88fb1602002439096c72ab603641d894d68017280c4e280090082007c51d88fb160223f44538b2f16aa0014001872113660d144fe801907aa3d34914803129ae278c6a2800a8063124c26880308083037c029401f8082015c00f8a03099628ec47e849b11f62e845808b2f0105010602b80050996007c51d88fd161200240018a030082034403c806f222501063158057099628ec36788fb008201d2037c03702c1015e02b89c48023124c559801080af280c0048057003e154451d89070fca23ec5808b550e423a044d9802313f6278ca6b801d0cd236a409d8d4514f629ba036c0b901a501ae05881690d3e01640604057938a22fc004401f940628ec1ef800900ae007c48288190046136424d91e900ca01ac3e5859d11f62e8458088fd165e2c2439089fb13123114bab806d222e05bc2b788250fde44c41068cc50c6e00dc6f180bf02a2100c34f861480d7278c03d8a0280cb000c00286e7026d007e02b80030012007c8f480db00f222f40684057801228ec4e2803f00ae280c47d8ba1000a15f421e400f91f62e845aa8721001e15c46fc899280af002406f89c5029600ea01fc49301aa034401f81530242013602684bc8093000c06f804900a7000c0e180050256035c1d988bd02be457416f404981a20232011c0051275007e00281ed01be008a00ec39f0349004e3e581c30142004a004c00900a100360178003001a007400f4039876e00e2021d565039d00c632f85430261005e298838315790036001801d00a5002600685b900120014001803129a2022c73981d10aba23f42958b63138a005c06280e6802f00c41ef802d002d00c6018800d0b720024002804900ae0e6c04b8005147e47a419b866d0085015e0018005164a0ee4bb18dbb1ad20512024c003001a00240168e5d11fa2d8c0248057018a018e07383c90e5e35a42f8816680af27bc01895668093000c00683b91ad236ec0ce8144806300342dc8009000a000c017808b1ce6027c006802f29a200240028003011600c400b83df037e015a00bc009000a000c006808b1ce6005c4f74031801a00bca688009000a000c0458e7303a223f45978b630b721574298852f0062039c0b685e7069100c601794d10ec2000c002834707be03f404e8348801b002400694d113de00c452e81d080630014063402d800a0d1200bcc1511fa2d8c59794d10012000c1a3855d03720274bb980f101f9003600680050012005c1cd89b303a223f447d88a7140600665808003068e37a42be839f0219005e00680051276000c00480191ce626240e888fb174203d4501400d800a003449d800909a6397447e88fb120a241c5aa8b2f160222ec3f2802d138a00c41cd89b3002e167450180051276134c0048e5d11fa2c24597975713fa255c91480988063280c006802d0012001449d84d31cba0f7c0b28003038623ec58080c70092147c09884cd1ad23a7c1c784f915a61aa456b402d801a000c004801f000a24ec2698e5d11fa2d5459788fb1602241445d89070fca0e6c00b859d1366240c47289fd12ae27bc3368660803f124c00c80d1007e059cbaf801e802f26cc002893b0e42278c501813b1b5229ec00b8f4d13f9005e1f58030801b00b4037800301b6018c00b800300b613340068a02802f000c02d84cd01b6001401681ed02520d8c2b7838f0a8e280a006c005005a524c0048017001900b636780030c560014004802d0736074447d804100a7124c06d836706c65d7c07380d305a2059a016c0050012000c00c8e730386074447d8ba101a201749d88027005a157432c88af0be206740b380bf028a5d7c6dd865308d653ea016c00300320344016851f0a4a0604029405d9c960edc08a4053800a06c42be89ec805b000c002849301b6016c09481470519008e0018e810f96060479282810d0636ec0c68704803301c4baf812a8013006400485b9000a008c0f691e8804700644e24009805a534400c81af000a07b472e81b911fa2cbcbdb89c501e2008c29e838100a600140f6800913f1014e0168005003207b472e88fd138a008c59788fb16020f5403f400980124822016c05d003206bc002872103da397447e88fb120e2d8c5848b2f14c61f94016893b008e2714bab80490a5614f4029898900d626cc03281b907021fcc3f7882f1f4223c44f74065800a24ecb75875d073a04bc4fe4049938a397447e8b2f16125d5c47d8b0100060d1c3af962d2dd6) (ReplayFast.packedGroup 5 0x29c0288009138a002c00e800d002616e4017852b00bd004e0068051001600745a088fb1602280c0008009138a004c05388fd165e00545d08082802b2d0447e80031c360242009c00d001600740288b4111fa2c2400489c50286127a006c0510012558a005c0012756029c001800b07220052005c0012756029c14180a10006014400489c50c12002ca688065001a1f2c6ae81490d520e3c382847508e6280c39081bb2e6202ac2b1400d80a200244e280050286524cbdb8b3105d9002e0008051001227149d580a7000a000c00981432926019454482ec8013002400093ab014e18240028003001616e4017808b29a200343d9848f09be34947dc8afb0baa0f34ba98362801b0114006400b8012000405380050006002c0128017091e137c01696f711fa23ec5978b0117425edc28f893b140626245f480f50ade124c0d68042804b00049d58093017e03bc057819c803b00140234017801a23f447d8b2f160227bc50189fb13c626cc5f4801d2f225de4bba400d800a1e62005c00900024eac053800301f6003400580171e4a02dc2ee820302ae3cf200bc009000a012c064813e801700049d580030126013c0ce80be8013000401a93aa8003014400b8001001616e40048005004a54e447e8b0902c200dc0f68186804b005c00585b900120014001807d0a2e044c2918f191e65005e00b800100520024072802480530024035802580060024005808b000a058407380b50056161200bc0010016002400280030bb2005c012816100b205f408e9049003602e40fd806d045a076c031402587921cbc6b4961e802f0004005802f000600242ec85b9000a04647408e5d11fa23ec48288a7174222ec012804b032604fc91480ff002e1fd441180290846002c2dc800516da06c2014ce81000a000c1a389370a4a02f2012c3c90e5e1904034961f14e6048c6b840018006002c0048005164a0ee41b0800100620194bb1813501f2009469f80290f6e07b43d08c150ade3ea2014c00b000216e4002949300aa019a012c0090002000c06f800b07720d840128691038600a43db86be8053002c2dc80090bb2000c1dc8005292600cc32c86fd00ba29ca000c0090006037c00583b906c200943488b250b7200a43db838b082203cc00085f1033a03e47929191003500a600280090006037c00583b906c200943488029011639cc59280bb0b7228ec47e88a702ee278a014c3b9164a17646b4961f00521bf45398787022e377a014c5d91ad2587c8248f0b02090096001800b07720d845928009000a00bc3da80412ec604d406080f91a7e042c3d0802504f65b9401085bb00521a7cb2d40418016))) (q (ReplayFast.packedGroup 4 0x30408997632aca0d8c02180eb00c21c641858dff0c0500660048003022600640688b9c802b0024000801100e602c400589c5000a278ca498535007a004e5a088fd16120072008c017001600240028023073627144d980130a56005450195631682070447e88fb07062c245978b01002100560008609000a000c2ec81250cfa3a9484d8601050a006c05a81a121fa04b40138363078e06fa009c0170046002c4e28005073600240018013004a07b45a088fd16120052012c003000218242ec81250cfa036c02d80911d4a426c266812706c6006c14280e102e637746e2401380062714002839b001214d44f1809103da2d0447e8b09002600140f690608047002408980b1018200dc00b800b000a07b404096f6803b2a9c0604017800a002c000800901be01cc00b801d03da2714295803118f5007600180010c12001401c801d0d3e057431a84cd0a1e010a00ec15101d1005e004800b138a00c400289e329260e3200acaa7002704d4060850f01724d52005c0090002002c006801301ca01ca009c00b00120004304800500d60e6c20d855113c6095c00781e309260132007c05902421a7c088400d8012000430480050bb2047402c8161023e4014039400b8012000400283df01be01cc2a889e31d0200ec01f8e7304ae003c01140098002) (q (ReplayFast.packedGroup 3 0x34039802f01160044003800d000200440028003001601cc017808b0012182400781608023002c0008073005e000c0048609000a2c941dc87b506c20044bb180c1026a03e40858d3f04f64b2c6ae80208023001400185511aca007a006c00b0b72002406f80b1002200344e295630025003600480df001a0392008c00b0b72004429580090006037c002802f0116012c03581ed00de1f72008c00900d62712005c051001200040058017002201cc4e280b12ac60054009c52b000a04f4009401580160044ab18009000201cc05889c5002e001400a80190036147c0608113006e2fdcb7b401b800602c40008609000a) (ReplayFast.packedGroup 0 0x9b00a2000c0058001000a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h61 h64 h89 h94 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u100 := (R (R (R Z4107 u36 36) u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1045,(R (R Z4156 u51 51) u115 115),Z1045,Z1045⟩,Z1623,(R Z2589 u122 122)⟩,⟨⟨Z527,Z3616,Z527,Z527⟩,Z1204,(R u100 Z2038 100),Z2782⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1387,Z2303,Z2903⟩,⟨⟨Z878,Z4066,Z878,Z878⟩,Z1496,Z2398,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),(R u100 Z1836 100),(R u100 Z2690 100)⟩,⟨⟨Z564,Z3722,Z564,Z564⟩,Z1281,(R (R Z2139 u34 34) u41 41),Z2802⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,Z2330,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z926,Z4085,Z926,Z926⟩,Z1544,Z2437,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z3517,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R u7 Z1130 7),Z1881,Z2732⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3775,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1334,(R u43 (R u35 Z2175 35) 43),Z2846⟩,⟨⟨(R Z763 u8 8),Z4029,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1425,Z2351,Z3084⟩,⟨⟨Z973,Z4115,Z973,Z973⟩,Z1569,Z2474,Z3305⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3575,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1174,(R u70 Z1947 70),Z2757⟩,⟨⟨(R u6 Z638 6),Z3827,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1370 u89 89),Z2261,Z2886⟩,⟨⟨(R u65 Z824 65),Z4047,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2374,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z999,Z4140,Z999,Z999⟩,Z1588,Z2541,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3413,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R Z1054 u69 69),Z4160,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1633,Z2647⟩,⟨⟨Z538,Z3689,Z538,Z538⟩,(R Z1213 u72 72),(R u100 Z2048 100),Z2786⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1391,Z2309,Z2907⟩,⟨⟨Z886,(R (R Z4071 u51 51) u115 115),Z886,Z886⟩,Z1502,Z2412,Z3243⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3472,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R u100 Z1840 100),(R Z2695 u115 115)⟩,⟨⟨Z569,Z3735,Z569,Z569⟩,(R Z1293 u58 58),Z2150,Z2806⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1413,Z2334,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4089,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1549,Z2448,Z3293⟩⟩,⟨⟨⟨Z450,Z3545,Z450,Z450⟩,(R u71 Z1146 71),(R (R Z1901 u69 69) u97 97),Z2739⟩,⟨⟨Z612,Z3782,Z612,Z612⟩,Z1346,(R u43 Z2224 43),(R Z2855 u115 115)⟩,⟨⟨Z772,Z4033,Z772,Z772⟩,Z1430,Z2359,Z3095⟩,⟨⟨Z980,Z4119,Z980,Z980⟩,Z1573,Z2480,Z3309⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3591,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1184 u8 8),Z1952,Z2761⟩,⟨⟨(R u6 Z647 6),Z3831,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,Z2265,Z2890⟩,⟨⟨(R u65 Z837 65),Z4052,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1480 u89 89) u125 125),Z2379,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1003,Z4144,Z1003,Z1003⟩,Z1599,(R (R Z2564 u34 34) u49 49),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z4164,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1637 u94 94),Z2665⟩,⟨⟨Z553,Z3708,Z553,Z553⟩,(R u57 Z1223 57),(R Z2061 u72 72),Z2791⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,Z2317,Z2911⟩,⟨⟨(R Z895 u66 66),Z4075,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1535,Z2424,Z3247⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3498,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1113 7),(R u100 Z1845 100),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z575,Z3746,Z575,Z575⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),Z2158,Z2821⟩,⟨⟨Z746,Z4019,Z746,Z746⟩,Z1417,Z2339,(R (R Z3050 u107 107) u115 115)⟩,⟨⟨Z952,Z4095,Z952,Z952⟩,Z1555,(R Z2460 u64 64),Z3297⟩⟩,⟨⟨⟨Z457,Z3563,Z457,Z457⟩,(R u71 Z1153 71),(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨Z619,Z3803,Z619,Z619⟩,Z1355,(R u43 Z2230 43),Z2860⟩,⟨⟨Z781,Z4039,Z781,Z781⟩,Z1440,Z2363,(R Z3099 u122 122)⟩,⟨⟨Z985,Z4132,Z985,Z985⟩,Z1579,Z2484,Z3313⟩⟩,⟨⟨⟨Z501,Z3599,Z501,Z501⟩,Z1190,(R u71 Z1999 71),Z2766⟩,⟨⟨(R u6 Z653 6),Z3837,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,(R u100 Z2269 100),Z2895⟩,⟨⟨Z860,(R (R Z4057 u51 51) u115 115),Z860,Z860⟩,Z1486,(R u43 Z2383 43),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z1031,Z4148,Z1031,Z1031⟩,(R Z1611 u64 64),Z2570,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3437,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),(R u100 Z1731 100),Z2686⟩,⟨⟨Z557,Z3715,Z557,Z557⟩,Z1270,(R (R Z2112 u97 97) u107 107),Z2796⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,(R Z2326 u125 125),(R u121 Z2942 121)⟩,⟨⟨Z903,Z4081,Z903,Z903⟩,Z1539,(R Z2433 u107 107),Z3257⟩⟩,⟨⟨⟨Z433,Z3509,Z433,Z433⟩,(R u7 Z1124 7),(R u100 (R Z1849 u99 99) 100),(R (R (R Z2726 u37 37) u49 49) u61 61)⟩,⟨⟨Z579,Z3760,Z579,Z579⟩,(R (R Z1321 u94 94) u122 122),(R Z2166 u122 122),Z2835⟩,⟨⟨Z755,Z4025,Z755,Z755⟩,Z1421,Z2343,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z964,Z4099,Z964,Z964⟩,Z1564,Z2469,Z3301⟩⟩,⟨⟨⟨Z466,Z3569,Z466,Z466⟩,Z1163,(R u70 Z1940 70),Z2753⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,Z2239,(R Z2881 u64 64)⟩,⟨⟨(R Z789 u72 72),Z4043,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1452 u61 61),Z2368,(R Z3104 u122 122)⟩,⟨⟨Z994,Z4136,Z994,Z994⟩,Z1584,(R u121 Z2519 121),Z3320⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z3610,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1196,Z2011,Z2771⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,(R (R (R Z2297 u37 37) u41 41) u61 61),Z2899⟩,⟨⟨Z872,Z4061,Z872,Z872⟩,Z1491,(R u43 Z2389 43),Z3231⟩,⟨⟨Z1037,Z4152,Z1037,Z1037⟩,Z1619,Z2580,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3388,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z1048,(R (R Z4157 u51 51) u115 115),Z1048,Z1048⟩,Z1630,(R Z2591 u122 122)⟩,⟨⟨Z528,Z3617,Z528,Z528⟩,Z1207,(R u100 Z2042 100),Z2783⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1388,Z2304,Z2904⟩,⟨⟨Z880,Z4068,Z880,Z880⟩,Z1497,(R u43 Z2401 43),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),(R u100 Z1837 100),Z2691⟩,⟨⟨Z565,Z3724,Z565,Z565⟩,Z1283,(R (R Z2140 u41 41) u58 58),Z2803⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1410,Z2331,(R u57 Z3003 57)⟩,⟨⟨Z929,Z4086,Z929,Z929⟩,Z1545,Z2439,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z3519,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R u71 Z1139 71),Z1886,Z2733⟩,⟨⟨Z607,Z3776,Z607,Z607⟩,Z1339,(R u43 Z2177 43),Z2847⟩,⟨⟨Z768,Z4030,Z768,Z768⟩,Z1426,Z2356,Z3085⟩,⟨⟨Z976,Z4116,Z976,Z976⟩,Z1570,Z2475,Z3306⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3578,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1176,(R u70 Z1949 70),Z2758⟩,⟨⟨(R u6 Z641 6),Z3828,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1371 u89 89),Z2262,Z2887⟩,⟨⟨(R u65 Z828 65),Z4048,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2376,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z1000,(R (R Z4141 u51 51) u115 115),Z1000,Z1000⟩,Z1589,Z2554,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3415,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1056 u69 69),Z4161,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1634 u94 94),Z2658⟩,⟨⟨Z550,Z3690,Z550,Z550⟩,(R Z1214 u72 72),(R u100 Z2049 100),Z2787⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1392,Z2311,Z2908⟩,⟨⟨Z889,Z4072,Z889,Z889⟩,Z1505,Z2416,Z3244⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1102 70),(R u100 Z1841 100),Z2700⟩,⟨⟨Z570,Z3737,Z570,Z570⟩,(R Z1294 u58 58),Z2152,Z2808⟩,⟨⟨Z735,Z4016,Z735,Z735⟩,Z1414,Z2335,(R u121 Z3026 121)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4091,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1550,Z2450,Z3294⟩⟩,⟨⟨⟨Z451,Z3546,Z451,Z451⟩,(R u71 Z1148 71),(R (R Z1903 u69 69) u97 97),Z2742⟩,⟨⟨Z613,Z3783,Z613,Z613⟩,Z1347,(R u43 Z2226 43),(R Z2857 u115 115)⟩,⟨⟨Z775,Z4034,Z775,Z775⟩,Z1431,Z2360,Z3096⟩,⟨⟨Z981,Z4120,Z981,Z981⟩,Z1575,Z2481,Z3310⟩⟩,⟨⟨⟨(R u43 Z484 43),Z3593,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1186 u8 8),(R u71 Z1988 71),Z2762⟩,⟨⟨(R u6 Z648 6),Z3832,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1376,(R u100 Z2266 100),Z2891⟩,⟨⟨(R Z840 u89 89),Z4054,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1482,Z2380,Z3198⟩,⟨⟨Z1004,Z4145,Z1004,Z1004⟩,Z1601,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3432,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1067 6),Z4165,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1638,(R (R Z2668 u36 36) u51 51)⟩,⟨⟨Z554,Z3710,Z554,Z554⟩,(R u57 Z1229 57),(R u121 Z2096 121),Z2792⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1402,Z2320,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u61 61)⟩,⟨⟨(R Z896 u66 66),Z4076,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1536,(R Z2429 u107 107),Z3254⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3501,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1116 7),(R u100 (R Z1846 u99 99) 100),(R (R Z2723 u37 37) u49 49)⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2161,(R (R Z2829 u39 39) u51 51)⟩,⟨⟨Z749,Z4021,Z749,Z749⟩,Z1418,Z2340,Z3052⟩,⟨⟨Z955,(R (R Z4096 u51 51) u115 115),Z955,Z955⟩,Z1561,(R Z2461 u64 64),Z3298⟩⟩,⟨⟨⟨Z459,Z3564,Z459,Z459⟩,(R u71 Z1155 71),(R u6 Z1925 6),(R Z2750 u125 125)⟩,⟨⟨Z622,Z3805,Z622,Z622⟩,Z1356,(R u43 Z2233 43),Z2862⟩,⟨⟨Z784,Z4040,Z784,Z784⟩,Z1445,Z2365,(R Z3100 u122 122)⟩,⟨⟨Z986,Z4133,Z986,Z986⟩,Z1581,Z2485,Z3314⟩⟩,⟨⟨⟨Z503,Z3602,Z503,Z503⟩,Z1191,(R u71 Z2000 71),Z2767⟩,⟨⟨(R u70 Z661 70),Z3839,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1380,(R Z2272 u107 107),Z2896⟩,⟨⟨Z863,Z4058,Z863,Z863⟩,Z1487,Z2385,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z1032,Z4149,Z1032,Z1032⟩,(R Z1612 u64 64),Z2571,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3439,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1074 6),(R u100 Z1733 100),(R u100 Z2687 100)⟩,⟨⟨Z559,Z3716,Z559,Z559⟩,Z1272,Z2117,Z2797⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1406,(R Z2327 u125 125),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z4082,(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,Z1540,(R Z2434 u107 107),(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z434,Z3510,Z434,Z434⟩,(R u7 Z1126 7),(R u100 (R Z1850 u99 99) 100),Z2727⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,Z1322,(R Z2167 u122 122),Z2836⟩,⟨⟨Z758,(R (R Z4026 u51 51) u115 115),Z758,Z758⟩,Z1422,Z2345,(R Z3076 u58 58)⟩,⟨⟨Z966,Z4100,Z966,Z966⟩,Z1565,Z2470,Z3302⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3570,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1168,(R u70 Z1941 70),Z2754⟩,⟨⟨(R Z631 u69 69),Z3824,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1366,Z2242,(R Z2883 u64 64)⟩,⟨⟨(R Z790 u72 72),Z4044,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1453 u61 61),Z2369,Z3158⟩,⟨⟨Z995,Z4137,Z995,Z995⟩,Z1585,(R u121 Z2523 121),Z3328⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z3613,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1198,Z2025,Z2776⟩,⟨⟨(R u70 Z674 70),Z3858,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1384,(R (R Z2299 u41 41) u61 61),Z2900⟩,⟨⟨Z873,Z4062,Z873,Z873⟩,Z1492,Z2392,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z1039,(R (R Z4153 u51 51) u115 115),Z1039,Z1039⟩,Z1620,Z2583,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨(R Z1051 u69 69),Z4158,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1631,(R Z2592 u122 122)⟩,⟨⟨Z530,Z3619,Z530,Z530⟩,(R Z1210 u72 72),(R u100 Z2043 100),Z2784⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,Z2306,Z2905⟩,⟨⟨Z882,Z4069,Z882,Z882⟩,Z1499,Z2410,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),(R u100 Z1838 100),(R u100 Z2692 100)⟩,⟨⟨Z566,Z3727,Z566,Z566⟩,(R Z1291 u58 58),(R (R (R Z2141 u34 34) u41 41) u58 58),Z2804⟩,⟨⟨(R u71 Z729 71),Z3885,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1411,Z2332,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z935,Z4087,Z935,Z935⟩,Z1546,Z2442,Z3291⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3522,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,(R u71 Z1142 71),Z1892,Z2736⟩,⟨⟨Z609,Z3778,Z609,Z609⟩,Z1344,(R u43 (R Z2193 u41 41) 43),(R Z2853 u115 115)⟩,⟨⟨Z769,Z4031,Z769,Z769⟩,Z1427,Z2357,Z3087⟩,⟨⟨Z977,(R (R Z4117 u51 51) u115 115),Z977,Z977⟩,Z1571,Z2476,Z3307⟩⟩,⟨⟨⟨Z474,Z3579,Z474,Z474⟩,Z1178,(R u70 Z1950 70),Z2759⟩,⟨⟨(R u6 Z642 6),Z3829,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1372 u89 89),(R u100 Z2263 100),Z2888⟩,⟨⟨(R u65 Z830 65),Z4049,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1478 u94 94) u125 125),Z2377,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z1001,Z4142,Z1001,Z1001⟩,Z1590,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3417,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1057,Z4162,Z1057,Z1057⟩,(R Z1635 u94 94),Z2660⟩,⟨⟨Z551,Z3696,Z551,Z551⟩,(R Z1215 u72 72),Z2051,Z2788⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1393,Z2313,Z2909⟩,⟨⟨(R Z892 u66 66),Z4073,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1506,Z2418,Z3245⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3489,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1105 u94 94),(R u100 Z1842 100),Z2704⟩,⟨⟨Z572,Z3739,Z572,Z572⟩,(R Z1295 u58 58),Z2154,Z2810⟩,⟨⟨Z739,Z4017,Z739,Z739⟩,Z1415,Z2336,(R u121 Z3029 121)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4093,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1552,(R Z2456 u64 64),Z3295⟩⟩,⟨⟨⟨Z453,Z3550,Z453,Z453⟩,(R u71 Z1150 71),Z1905,Z2745⟩,⟨⟨Z616,Z3799,Z616,Z616⟩,Z1353,(R u43 Z2227 43),(R Z2858 u115 115)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1433,Z2361,Z3097⟩,⟨⟨Z982,Z4121,Z982,Z982⟩,Z1576,Z2482,Z3311⟩⟩,⟨⟨⟨(R u43 Z493 43),Z3595,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1187 u8 8),(R u71 Z1993 71),Z2764⟩,⟨⟨(R u6 Z650 6),Z3833,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,(R u100 Z2267 100),Z2892⟩,⟨⟨Z845,Z4055,Z845,Z845⟩,Z1483,Z2381,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4146,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R Z1609 u64 64),(R (R (R Z2566 u34 34) u49 49) u58 58),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3433,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z4166,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1639 u94 94),Z2684⟩,⟨⟨Z555,Z3712,Z555,Z555⟩,(R (R Z1237 u9 9) u17 17),(R u121 Z2100 121),Z2793⟩,⟨⟨(R u7 Z706 7),Z3877,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1403,(R Z2323 u125 125),(R u121 Z2936 121)⟩,⟨⟨(R Z897 u66 66),Z4077,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1537,(R Z2430 u107 107),Z3255⟩⟩,⟨⟨⟨(R Z417 u89 89),Z3505,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u7 Z1118 7),(R u100 (R Z1847 u99 99) 100),(R (R Z2724 u37 37) u61 61)⟩,⟨⟨Z577,Z3758,Z577,Z577⟩,(R (R Z1319 u89 89) u122 122),(R Z2164 u122 122),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨Z751,Z4023,Z751,Z751⟩,Z1419,Z2341,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z961,Z4097,Z961,Z961⟩,Z1562,Z2463,Z3299⟩⟩,⟨⟨⟨Z460,Z3566,Z460,Z460⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R Z2751 u125 125)⟩,⟨⟨Z625,Z3806,Z625,Z625⟩,Z1357,Z2235,Z2869⟩,⟨⟨(R Z786 u72 72),Z4041,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1450 u61 61),Z2366,(R Z3101 u122 122)⟩,⟨⟨Z990,(R (R Z4134 u51 51) u115 115),Z990,Z990⟩,Z1582,Z2486,Z3315⟩⟩,⟨⟨⟨Z506,Z3603,Z506,Z506⟩,Z1193,(R u71 Z2004 71),Z2768⟩,⟨⟨(R u70 Z664 70),Z3840,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1381,Z2276,Z2897⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4059,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,Z1488,Z2386,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z1034,Z4150,Z1034,Z1034⟩,(R Z1613 u64 64),Z2577,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1076 6),Z1736,Z2688⟩,⟨⟨Z561,Z3718,Z561,Z561⟩,Z1274,Z2130,Z2800⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1407,(R Z2328 u125 125),Z2999⟩,⟨⟨(R (R (R Z924 u3 3) u17 17) u51 51),Z4083,(R (R (R Z924 u3 3) u17 17) u51 51),(R (R (R Z924 u3 3) u17 17) u51 51)⟩,Z1541,Z2435,(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z437,Z3512,Z437,Z437⟩,(R u7 Z1127 7),(R u100 Z1851 100),Z2729⟩,⟨⟨Z590,Z3763,Z590,Z590⟩,Z1325,(R Z2168 u122 122),Z2840⟩,⟨⟨(R Z760 u8 8),Z4027,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1423,Z2346,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z967,Z4101,Z967,Z967⟩,Z1566,Z2471,Z3303⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3572,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1170,(R u70 Z1944 70),Z2755⟩,⟨⟨Z633,Z3825,Z633,Z633⟩,Z1367,(R Z2249 u36 36),(R Z2884 u64 64)⟩,⟨⟨(R Z791 u72 72),Z4045,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1454 u61 61),Z2371,Z3178⟩,⟨⟨Z997,Z4138,Z997,Z997⟩,Z1586,(R u121 Z2532 121),Z3331⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z3614,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1200,(R (R (R Z2033 u8 8) u36 36) u39 39),Z2780⟩,⟨⟨(R u70 Z677 70),Z3859,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1385,(R (R (R Z2301 u37 37) u41 41) u61 61),Z2901⟩,⟨⟨Z875,Z4063,Z875,Z875⟩,Z1493,(R u43 Z2394 43),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z1041,(R (R Z4154 u51 51) u115 115),Z1041,Z1041⟩,Z1621,Z2586,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3412,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R Z1053 u69 69),Z4159,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1632,(R Z2593 u122 122)⟩,⟨⟨Z532,Z3620,Z532,Z532⟩,(R Z1212 u72 72),Z2045,Z2785⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,Z2307,Z2906⟩,⟨⟨Z884,Z4070,Z884,Z884⟩,Z1500,Z2411,Z3242⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3470,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1095 70),(R u100 Z1839 100),(R u100 Z2693 100)⟩,⟨⟨Z567,Z3733,Z567,Z567⟩,(R Z1292 u58 58),(R (R (R Z2142 u34 34) u41 41) u58 58),Z2805⟩,⟨⟨(R u71 Z730 71),Z3886,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1412,Z2333,(R u57 Z3012 57)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4088,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1547,Z2446,Z3292⟩⟩,⟨⟨⟨Z448,Z3524,Z448,Z448⟩,(R u71 Z1144 71),(R (R Z1900 u69 69) u97 97),Z2738⟩,⟨⟨Z610,Z3780,Z610,Z610⟩,Z1345,Z2223,(R Z2854 u115 115)⟩,⟨⟨Z771,Z4032,Z771,Z771⟩,Z1428,Z2358,Z3088⟩,⟨⟨Z978,Z4118,Z978,Z978⟩,Z1572,Z2477,Z3308⟩⟩,⟨⟨⟨Z480,Z3589,Z480,Z480⟩,Z1181,(R u70 Z1951 70),Z2760⟩,⟨⟨(R u6 Z644 6),Z3830,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1374 u89 89),(R u100 Z2264 100),Z2889⟩,⟨⟨(R u65 Z834 65),Z4050,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2378,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z1002,Z4143,Z1002,Z1002⟩,Z1593,(R (R Z2563 u49 49) u58 58),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z4163,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1636 u94 94),Z2662⟩,⟨⟨Z552,Z3707,Z552,Z552⟩,(R u57 Z1220 57),(R u100 Z2054 100),Z2790⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1394,Z2315,Z2910⟩,⟨⟨(R Z894 u66 66),Z4074,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1534,Z2422,Z3246⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R u100 Z1844 100),(R (R (R Z2721 u37 37) u49 49) u61 61)⟩,⟨⟨Z574,Z3742,Z574,Z574⟩,Z1309,Z2156,Z2815⟩,⟨⟨Z745,Z4018,Z745,Z745⟩,Z1416,Z2337,(R u121 Z3038 121)⟩,⟨⟨Z951,Z4094,Z951,Z951⟩,Z1553,(R Z2458 u64 64),Z3296⟩⟩,⟨⟨⟨Z454,Z3557,Z454,Z454⟩,(R u71 Z1152 71),(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨Z618,Z3801,Z618,Z618⟩,Z1354,(R u43 Z2229 43),Z2859⟩,⟨⟨Z778,Z4037,Z778,Z778⟩,Z1434,Z2362,Z3098⟩,⟨⟨Z984,Z4122,Z984,Z984⟩,Z1578,Z2483,Z3312⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z3596,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R Z1189 u8 8),(R u71 Z1994 71),Z2765⟩,⟨⟨(R u6 Z651 6),Z3835,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,Z2268,Z2893⟩,⟨⟨Z856,Z4056,Z856,Z856⟩,Z1485,Z2382,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),(R (R Z4147 u51 51) u115 115),(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R Z1610 u64 64),Z2568,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3434,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z4167,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1730 100),(R u100 Z2685 100)⟩,⟨⟨Z556,Z3713,Z556,Z556⟩,Z1269,(R u121 Z2109 121),Z2794⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1404,(R Z2325 u125 125),(R u121 Z2937 121)⟩,⟨⟨Z898,Z4079,Z898,Z898⟩,Z1538,(R Z2431 u107 107),Z3256⟩⟩,⟨⟨⟨Z421,Z3508,Z421,Z421⟩,(R u7 Z1120 7),(R u100 (R Z1848 u99 99) 100),(R (R (R Z2725 u37 37) u49 49) u61 61)⟩,⟨⟨Z578,Z3759,Z578,Z578⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),Z2165,Z2834⟩,⟨⟨Z752,Z4024,Z752,Z752⟩,Z1420,Z2342,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z962,Z4098,Z962,Z962⟩,Z1563,Z2468,Z3300⟩⟩,⟨⟨⟨Z463,Z3568,Z463,Z463⟩,Z1158,(R u70 Z1938 70),(R Z2752 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3816,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1358,Z2236,(R Z2880 u64 64)⟩,⟨⟨(R Z787 u72 72),(R (R Z4042 u51 51) u115 115),(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1451 u61 61),Z2367,(R Z3102 u122 122)⟩,⟨⟨Z992,Z4135,Z992,Z992⟩,Z1583,Z2487,Z3316⟩⟩,⟨⟨⟨Z512,Z3606,Z512,Z512⟩,Z1194,(R Z2005 u99 99),Z2770⟩,⟨⟨(R u70 Z668 70),Z3841,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1382,Z2280,Z2898⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4060,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1490,(R u43 Z2388 43),Z3211⟩,⟨⟨Z1035,Z4151,Z1035,Z1035⟩,Z1618,Z2579,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),Z3443,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39)⟩,(R u6 Z1077 6),(R (R Z1744 u66 66) u97 97),(R u100 Z2689 100)⟩,⟨⟨Z563,Z3719,Z563,Z563⟩,Z1277,(R (R (R Z2138 u34 34) u41 41) u58 58),Z2801⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1408,Z2329,(R u57 Z3000 57)⟩,⟨⟨Z925,(R (R Z4084 u51 51) u115 115),Z925,Z925⟩,Z1543,Z2436,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z440,Z3515,Z440,Z440⟩,(R u7 Z1129 7),Z1880,Z2730⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3764,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1328,(R Z2169 u122 122),Z2841⟩,⟨⟨(R Z761 u8 8),Z4028,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1424,Z2348,Z3083⟩,⟨⟨Z972,Z4114,Z972,Z972⟩,Z1567,Z2473,Z3304⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3574,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1172,(R u70 Z1946 70),Z2756⟩,⟨⟨(R u6 Z635 6),Z3826,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1369 u89 89),(R u100 Z2260 100),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4046,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,Z2372,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z998,Z4139,Z998,Z998⟩,Z1587,(R (R Z2537 u97 97) u115 115),Z3333⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z3615,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1202,(R (R (R Z2034 u8 8) u36 36) u39 39),Z2781⟩,⟨⟨(R Z682 u94 94),Z3860,(R Z682 u94 94),(R Z682 u94 94)⟩,Z1386,(R (R (R Z2302 u37 37) u41 41) u61 61),Z2902⟩,⟨⟨Z876,Z4064,Z876,Z876⟩,Z1494,(R u43 Z2395 43),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z1043,(R (R Z4155 u51 51) u115 115),Z1043,Z1043⟩,Z1622,(R Z2588 u122 122),Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
