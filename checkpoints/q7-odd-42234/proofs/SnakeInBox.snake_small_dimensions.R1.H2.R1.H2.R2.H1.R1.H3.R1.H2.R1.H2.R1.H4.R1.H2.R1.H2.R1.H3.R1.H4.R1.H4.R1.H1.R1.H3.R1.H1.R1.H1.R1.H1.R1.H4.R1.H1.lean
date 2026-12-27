import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2438960 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 855787295844155546) (lf 121510733455565) (lf 3440955)) (node (lf 963870386419851410) (lf 869299194305118384) (lf 7181459523) (lf 1245208)) (node (lf 93469629776035) (lf 8560226109437932765320) (lf 139104127590605) (lf 128655343566906)) (node (lf 3959840803) (lf 120960776315076) (lf 8389501021) (lf 138554169589866))) (node (node (lf 1695919) (lf 106115557138589) (lf 69825364451415) (lf 3424599)) (node (lf 1269787) (lf 55530505183301) (lf 129757741613220) (lf 1490998)) (node (lf 56628540203047) (lf 14832738507) (lf 16040911023) (lf 117661166649416)) (node (lf 101167217803412) (lf 122060287959190) (lf 8523817057) (lf 101167217803412))) (node (node (lf 46731190542357) (lf 34638576148527) (lf 140202699579599) (lf 3359079)) (node (lf 14832378013) (lf 1026937276964839618) (lf 66527500755017) (lf 105565196386356)) (node (lf 3020251173) (lf 13893198023) (lf 130857723298000) (lf 139652204838996)) (node (lf 104465886920854) (lf 136903762026697) (lf 3482023) (lf 104465886920854))) (node (node (lf 30238650343447) (lf 7084410014100092207262) (lf 123709890961569) (lf 3408249)) (node (lf 123705863954589) (lf 1035941177416278210) (lf 1071986469458493610) (lf 117659958689846)) (node (lf 11745452199) (lf 6107603027) (lf 16711876792) (lf 125359358771296)) (node (lf 136902151184567) (lf 999920078253801626) (lf 3408153) (lf 136902151184567)))) (node (node (node (lf 13020446866) (lf 33539064504365) (lf 139103322218709) (lf 3457347)) (node (lf 101715094462613) (lf 869298094524989600) (lf 59930162520101) (lf 105563317338136)) (node (lf 1315079681447600162) (lf 58829979623499) (lf 69826438324327) (lf 109964048269376)) (node (lf 33538661834773) (lf 990910679573102740) (lf 16980353213) (lf 139654889193596))) (node (node (lf 1812127763) (lf 139100905971885) (lf 69825364418591) (lf 3359067)) (node (lf 50031738707987) (lf 112713432342723) (lf 13208364209916567371814) (lf 1736788)) (node (lf 127005875364007) (lf 14832738501) (lf 140203773452463) (lf 126457259802696)) (node (lf 11437260579666835947558) (lf 119311441764553) (lf 8389599297) (lf 11437260579666835947558))) (node (node (lf 117108257235091) (lf 69823216705567) (lf 9371954918371161194654) (lf 3506535)) (node (lf 2080595991) (lf 47834058006599) (lf 128108608659657) (lf 119858847760436)) (node (lf 12685025453) (lf 16040845519) (lf 130857454665904) (lf 126458199326806)) (node (lf 66524279136309) (lf 123709622395033) (lf 3178761) (lf 66524279136309))) (node (node (lf 100615582834835) (lf 9371806279240076607646) (lf 8302034753247350751392) (lf 3187075)) (node (lf 106113677893785) (lf 57729259987013) (lf 68726792478797) (lf 126456051843126)) (node (lf 16040452263) (lf 5839151171) (lf 2089213) (lf 138553498501216)) (node (lf 136901614280857) (lf 53332555816989) (lf 3162411) (lf 136901614280857)))) (node (node (node (lf 147339658756124) (lf 68723839311925) (lf 139103053717709) (lf 3375445)) (node (lf 101715631349909) (lf 13624713411) (lf 13134550210374361710628) (lf 119856968712216)) (node (lf 125906229436579) (lf 120410416455883) (lf 69826438291503) (lf 123158187999296)) (node (lf 11363446580124630417428) (lf 1540282755446358038) (lf 1720444884026638398) (lf 11363446580124630417428))) (node (node (lf 10403111059) (lf 9298023808194401697948) (lf 123710025195679) (lf 3514795)) (node (lf 1286173) (lf 125908377182403) (lf 130857454854342) (lf 1867876)) (node (lf 58827831877675) (lf 1695823) (lf 16040960177) (lf 117661971955796)) (node (lf 11437260579116744491030) (lf 136904298930391) (lf 3162371) (lf 11437260579116744491030))) (node (node (lf 117108525703317) (lf 106115691372719) (lf 1843297) (lf 3359091)) (node (lf 14966595743) (lf 127007083520195) (lf 16712016101) (lf 128654940913716)) (node (lf 15906349229) (lf 14027448521) (lf 679987) (lf 139652339056726)) (node (lf 35737953542169) (lf 1794139) (lf 3326221) (lf 35737953542169))) (node (node (lf 100615985488019) (lf 106115691421857) (lf 1013430876934635680) (lf 3416479)) (node (lf 1008894837821505688) (lf 119310502125765) (lf 15906726117) (lf 139650191573046)) (node (lf 105564995961004) (lf 1744981) (lf 2089195) (lf 136354743648356)) (node (lf 1116998273120780440) (lf 68725718605901) (lf 3522869) (lf 1116998273120780440)))) (node (node (node (lf 13691617436) (lf 139101174472891) (lf 53332690034775) (lf 3490133)) (node (lf 7969822190145161576596) (lf 46734143692867) (lf 128108474179749) (lf 128653061865496)) (node (lf 125356406513826) (lf 1679437) (lf 16040943823) (lf 136352327729216)) (node (lf 101716973625493) (lf 122610110881943) (lf 140203706269886) (lf 101716973625493))) (node (node (lf 46730922074131) (lf 35738356244535) (lf 140202833862863) (lf 3424613)) (node (lf 12684861595) (lf 125908377247941) (lf 130857387475110) (lf 2064508)) (node (lf 96218878664867) (lf 14027448523) (lf 15906709713) (lf 126458065109076)) (node (lf 105015642742935) (lf 136903762043033) (lf 3227907) (lf 105015642742935))) (node (node (lf 954848893111279762) (lf 140200686117023) (lf 123710025179345) (lf 3506547)) (node (lf 14966579351) (lf 127007486173379) (lf 1925227) (lf 102266795671606)) (node (lf 7449468967) (lf 15101206733) (lf 206716307046456) (lf 128657491050586)) (node (lf 106115288719541) (lf 12765570287955625001034) (lf 3326223) (lf 106115288719541))) (node (node (lf 819742003801809042) (lf 106115557171377) (lf 6778806307) (lf 3383707)) (node (lf 6644129827) (lf 128107132035269) (lf 15906676941) (lf 117660227125306)) (node (lf 3557187603) (lf 121510599237829) (lf 1925307) (lf 136354877866086)) (node (lf 34638576115755) (lf 105181121531399715726917660) (lf 3506487) (lf 34638576115755))))) (node (node (node (node (lf 1335443) (lf 1548349) (lf 139103053766869) (lf 3522875)) (node (lf 1253401) (lf 869299194305118368) (lf 7181459491) (lf 98966247473176)) (node (lf 1351717) (lf 8560262142083443769480) (lf 139104127590573) (lf 136351925076026)) (node (lf 3959840787) (lf 120960776315028) (lf 8389369917) (lf 139653681234026))) (node (node (lf 13825851550) (lf 139101174472885) (lf 52232909938719) (lf 3473751)) (node (lf 32437539397651) (lf 55531042054213) (lf 1892455) (lf 1523770)) (node (lf 100617059360931) (lf 15906480331) (lf 17114718415) (lf 119860189937736)) (node (lf 103366241058964) (lf 118761685827734) (lf 8523817025) (lf 103366241058964))) (node (node (lf 46732801155093) (lf 34638576148511) (lf 140202699579551) (lf 3408231)) (node (lf 12684861589) (lf 1026937276964864197) (lf 66527500738633) (lf 109963242962996)) (node (lf 7315234853) (lf 16040714443) (lf 130857723297968) (lf 119861129461846)) (node (lf 1515577) (lf 119311307448473) (lf 3514795) (lf 1515577))) (node (node (lf 47832447000599) (lf 9371810785588751548590) (lf 123709890896033) (lf 3449251)) (node (lf 106113677910169) (lf 1035945575462789314) (lf 1941613) (lf 119858981978166)) (node (lf 12819226795) (lf 5704933443) (lf 136904768684216) (lf 126458870415456)) (node (lf 136901614297241) (lf 1810525) (lf 3490073) (lf 136901614297241)))) (node (node (node (lf 17717329929) (lf 33539064504349) (lf 123709890928797) (lf 3490115)) (node (lf 119307280507029) (lf 1597507) (lf 57731139018789) (lf 109961363914776)) (node (lf 1315106069726666786) (lf 58829979639883) (lf 61030076833871) (lf 116561118134336)) (node (lf 31339638464533) (lf 1761367) (lf 139104060407996) (lf 31339638464533))) (node (node (lf 82814444134824463330082835) (lf 139100905971869) (lf 123710025195735) (lf 3391835)) (node (lf 87421711769747) (lf 125907571876035) (lf 13208337187768711561254) (lf 1753174)) (node (lf 100067236438178) (lf 15906480325) (lf 9372022478413690945710) (lf 128656283091016)) (node (lf 11437260579666835947542) (lf 136903762043093) (lf 8389402689) (lf 11437260579666835947542))) (node (node (lf 99516339626131) (lf 69823216672799) (lf 9371954918371161129118) (lf 3391851)) (node (lf 10805829787) (lf 56630687899719) (lf 16712016103) (lf 123157382692916)) (node (lf 15906250925) (lf 8781650092566125297862) (lf 129757943038128) (lf 128657222615126)) (node (lf 35737953558553) (lf 136904298930329) (lf 3178765) (lf 35737953558553))) (node (node (lf 100615985504407) (lf 1581121) (lf 1013431976714764448) (lf 3219847)) (node (lf 123708011454621) (lf 40136939708425) (lf 68726792478765) (lf 128655075131446)) (node (lf 16040583343) (lf 5839151123) (lf 2072811) (lf 139653010145376)) (node (lf 136902151184537) (lf 51133398294605) (lf 3375413) (lf 136902151184537)))) (node (node (node (lf 1417373) (lf 106115557187765) (lf 8265136760400524181660) (lf 3391829)) (node (lf 119307817394325) (lf 13624729795) (lf 13134568226422339960868) (lf 123155503644696)) (node (lf 125906229502117) (lf 129207314784459) (lf 13503584176538449985582) (lf 125357211287616)) (node (lf 11363464594523139899412) (lf 1540278906820018198) (lf 17114718431) (lf 11363464594523139899412))) (node (node (lf 84672462880915) (lf 9298023808194401632412) (lf 123710025162959) (lf 3342691)) (node (lf 6241361947) (lf 117111747322053) (lf 130857454854310) (lf 1884262)) (node (lf 58827831894059) (lf 7449731147) (lf 16040927441) (lf 119860995244116)) (node (lf 105015777091751) (lf 123709622509721) (lf 3187075) (lf 105015777091751))) (node (node (lf 117110136316053) (lf 106115691372703) (lf 6510338141) (lf 3391859)) (node (lf 10671579287) (lf 118211393167559) (lf 15638241481) (lf 136351522422836)) (node (lf 8707709976289488486564) (lf 15101206735) (lf 203416228479026) (lf 123159932829786)) (node (lf 66524816023605) (lf 52233044189211) (lf 3162383) (lf 66524816023605))) (node (node (lf 118208171532435) (lf 106115691389105) (lf 6913040483) (lf 3441021)) (node (lf 2617548835) (lf 128106595147973) (lf 15906726093) (lf 105565599039546)) (node (lf 3691421747) (lf 1531274456545771588) (lf 2089179) (lf 138553766936676)) (node (lf 1116998273120764056) (lf 68725987057749) (lf 3359031) (lf 1116998273120764056)))) (node (node (node (lf 148439304618014) (lf 103916399665325) (lf 69825498701915) (lf 3539285)) (node (lf 7969822186296669536392) (lf 55530236715075) (lf 129757943210180) (lf 138548666662936)) (node (lf 125356406571173) (lf 6241755205) (lf 16040943791) (lf 138551351017536)) (node (lf 103915996881045) (lf 119311441649815) (lf 8523849849) (lf 103915996881045))) (node (node (lf 46731190509587) (lf 69823350956091) (lf 140202833862815) (lf 3457381)) (node (lf 14832345243) (lf 954875284611965122) (lf 1908841) (lf 2080894)) (node (lf 1053937981860438178) (lf 14027448519) (lf 15906709681) (lf 128657088397396)) (node (lf 104465954168998) (lf 123709622493385) (lf 3326211) (lf 104465954168998))) (node (node (lf 954862087519248530) (lf 105015911309471) (lf 123710025179297) (lf 3539315)) (node (lf 14966841503) (lf 127008023044291) (lf 61030076801099) (lf 105565330604086)) (node (lf 11879702695) (lf 15101206729) (lf 136904835801273) (lf 136354072559706)) (node (lf 101717107974297) (lf 12765570287955625000986) (lf 3490067) (lf 101717107974297))) (node (node (lf 963857191877664914) (lf 106115557171361) (lf 7181492323) (lf 3408255)) (node (lf 11208532131) (lf 128107668906181) (lf 15906676909) (lf 123157785346106)) (node (lf 3959873587) (lf 121510599237781) (lf 1794235) (lf 138553901154406)) (node (lf 11584834534455804051498) (lf 123709890978005) (lf 3522871) (lf 11584834534455804051498))))) (node (node (node (node (lf 1597587) (lf 35738222026805) (lf 121510733455517) (lf 3350935)) (node (lf 10330428896601853558792) (lf 869299194305052832) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 55528894275619) (lf 8560262142083443753096) (lf 9298226494919463764140) (lf 138550948364346)) (node (lf 1482805) (lf 118761551593620) (lf 1711436585126035516) (lf 138555109113976))) (node (node (lf 1543675923) (lf 139101174472877) (lf 69825364451407) (lf 3490135)) (node (lf 50031738724379) (lf 55531042086981) (lf 61029808365607) (lf 1572928)) (node (lf 127005338427555) (lf 14027432133) (lf 17114718383) (lf 123158724870216)) (node (lf 1499191) (lf 122060220711062) (lf 8523620417) (lf 1499191))) (node (node (lf 46732801187861) (lf 69823216705591) (lf 9371954918371161194702) (lf 3424615)) (node (lf 14832345237) (lf 1630279) (lf 15638257893) (lf 116560312827956)) (node (lf 11611234469) (lf 14966972615) (lf 1071986469257216176) (lf 123159664394326)) (node (lf 35737953558581) (lf 136903762026649) (lf 3547567) (lf 35737953558581))) (node (node (lf 47832446984211) (lf 9371810785588751548574) (lf 123709622460577) (lf 3473785)) (node (lf 123705863954585) (lf 1035945575865442498) (lf 68726792478821) (lf 123157516910646)) (node (lf 16040452267) (lf 5704933395) (lf 136904768684216) (lf 128657893703776)) (node (lf 106115288703129) (lf 53332555817045) (lf 3178789) (lf 106115288703129)))) (node (node (node (lf 1245321) (lf 68723570860085) (lf 139103322218701) (lf 3342661)) (node (lf 119307817394327) (lf 97322144410151951708749891) (lf 13134568226422340206660) (lf 116558433779736)) (node (lf 99517413499043) (lf 58829979607107) (lf 61030076833839) (lf 117660629778496)) (node (lf 11363464596172608782372) (lf 47834326425623) (lf 2089087) (lf 11363464596172608782372))) (node (node (lf 10134659219) (lf 7084401006900703232156) (lf 123710025195727) (lf 3440987)) (node (lf 102815008792731) (lf 117111747289283) (lf 131407277777063) (lf 1785946)) (node (lf 126455515504802) (lf 15906611405) (lf 16040960233) (lf 138551887888456)) (node (lf 11437233557518980268054) (lf 119311441764505) (lf 8120967233) (lf 11437233557518980268054))) (node (node (lf 117110136283283) (lf 106115691405471) (lf 9371954918370892693662) (lf 3342703)) (node (lf 10805829783) (lf 56630687883331) (lf 15638257865) (lf 125356405981236)) (node (lf 12684992677) (lf 1712209) (lf 811091) (lf 136353804124246)) (node (lf 66524816023607) (lf 136903761928345) (lf 3195149) (lf 66524816023607))) (node (node (lf 118208171548823) (lf 106115691421881) (lf 1013431976714698912) (lf 3375485)) (node (lf 123708011454617) (lf 12101532530700077023300) (lf 68726792429645) (lf 136351656640566)) (node (lf 12953460911) (lf 6107586627) (lf 2072795) (lf 126459138850916)) (node (lf 864792845495992472) (lf 68725718605909) (lf 3391797) (lf 864792845495992472)))) (node (node (node (lf 1679517) (lf 106115557187757) (lf 9298154428528259072156) (lf 3424597)) (node (lf 101715631349897) (lf 111063963566275) (lf 130307766132933) (lf 125354526933016)) (node (lf 98967590576290) (lf 1053955576194228418) (lf 16040943847) (lf 126456722931776)) (node (lf 103916265447589) (lf 1540282755446259734) (lf 17114718399) (lf 103916265447589))) (node (node (lf 1220629) (lf 9298010295745849426076) (lf 140202833862871) (lf 3375461)) (node (lf 10805813403) (lf 125907840344261) (lf 1071984270166769830) (lf 1917034)) (node (lf 58827831861283) (lf 6375989319) (lf 16040927409) (lf 123159530176596)) (node (lf 105015777091735) (lf 136903762043081) (lf 3195139) (lf 105015777091735))) (node (node (lf 117110136348821) (lf 140200686117047) (lf 123710025212113) (lf 3424627)) (node (lf 12819095707) (lf 127007486189767) (lf 16712016073) (lf 138550545711156)) (node (lf 4228243499) (lf 123709085556937) (lf 2039929) (lf 125358956118106)) (node (lf 66524279119897) (lf 51133398278219) (lf 3211535) (lf 66524279119897))) (node (node (lf 118209782145171) (lf 106115691389089) (lf 7181475939) (lf 3473789)) (node (lf 2885984291) (lf 119311039013063) (lf 15906726061) (lf 109963645616186)) (node (lf 3959857203) (lf 1531274456545771540) (lf 2089147) (lf 139653278580836)) (node (lf 1531963) (lf 68725718556749) (lf 3408183) (lf 1531963)))) (node (node (node (lf 1433759) (lf 103916399665309) (lf 69825498701911) (lf 3359063)) (node (lf 7969822190145161576584) (lf 55531042021443) (lf 129757943210148) (lf 139648178307096)) (node (lf 1368103) (lf 14027432139) (lf 17114718439) (lf 139650862661696)) (node (lf 103366442524836) (lf 122609976533143) (lf 8523849825) (lf 103366442524836))) (node (node (lf 46732801122323) (lf 35738356211743) (lf 122610245099727) (lf 3506533)) (node (lf 10805813397) (lf 1026932878649893058) (lf 66527500755045) (lf 100067638165556)) (node (lf 1053944579064430763) (lf 14966989007) (lf 15906513073) (lf 136353669906516)) (node (lf 104465954168982) (lf 136904298930389) (lf 3350935) (lf 104465954168982))) (node (node (lf 1237015) (lf 140200551833775) (lf 123710025113761) (lf 3252619)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 13355938164705535475786) (lf 109963377180726)) (node (lf 12819243183) (lf 1008921229322191048) (lf 16712007896) (lf 138553095848026)) (node (lf 136901614297269) (lf 14967087323) (lf 3522835) (lf 136901614297269))) (node (node (lf 963870386017198226) (lf 106115557105825) (lf 6913024067) (lf 3441023)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 16980484301) (lf 125356808634426)) (node (lf 3691405347) (lf 119311307415701) (lf 1144052859522465978) (lf 139653412798566)) (node (lf 11584834534455804051482) (lf 123709890977997) (lf 3359035) (lf 11584834534455804051482))))) (node (node (node (node (lf 1597603) (lf 68723839311931) (lf 123709890928845) (lf 3547567)) (node (lf 88520954929301) (lf 869299194036617376) (lf 1876069) (lf 102264782405656)) (node (lf 55528894341157) (lf 1663051) (lf 1957999) (lf 139650460008506)) (node (lf 33538661834789) (lf 120960574849172) (lf 16980484285) (lf 139654620758136))) (node (node (lf 1812111379) (lf 139101174472861) (lf 69825364418639) (lf 3539287)) (node (lf 50031738740763) (lf 11953940561512800755778) (lf 13208364209916567371846) (lf 1638472)) (node (lf 127005875298467) (lf 15906513101) (lf 140203773452495) (lf 125357748158536)) (node (lf 30239992635415) (lf 123709622509781) (lf 8389599329) (lf 30239992635415))) (node (node (lf 10182836931263069331474) (lf 69823216705583) (lf 8265145767599913156766) (lf 3457383)) (node (lf 14832607389) (lf 56629748359235) (lf 136904835916005) (lf 117659824472116)) (node (lf 11879686309) (lf 16040714439) (lf 130857723101360) (lf 125358687682646)) (node (lf 31339772813337) (lf 136904298930377) (lf 3383707) (lf 31339772813337))) (node (node (lf 47832447049751) (lf 9371810785588751483038) (lf 1013431976714764496) (lf 3506553)) (node (lf 123708011454623) (lf 1646665) (lf 59930565189677) (lf 125356540198966)) (node (lf 12819226791) (lf 6107619411) (lf 136904768684216) (lf 136354475212896)) (node (lf 136902151184565) (lf 68725987057755) (lf 3227941) (lf 136902151184565)))) (node (node (node (lf 1638537) (lf 68723570860077) (lf 139103322218653) (lf 3490121)) (node (lf 88520954912905) (lf 13356277955) (lf 13134568226422340206628) (lf 117657945423896)) (node (lf 125905692565667) (lf 113813212455107) (lf 69826438291535) (lf 119859653066816)) (node (lf 11363464596172608782356) (lf 1540282755446358086) (lf 8523735135) (lf 11363464596172608782356))) (node (node (lf 10403094675) (lf 9298023808194401697964) (lf 140202833862875) (lf 3342685)) (node (lf 837756402579759250) (lf 125907840311491) (lf 131407143297191) (lf 1835104)) (node (lf 1035927981531652258) (lf 8707854109071898132676) (lf 16040960209) (lf 139651399532616)) (node (lf 11437260579666835849238) (lf 123709622509769) (lf 1729450434685042752) (lf 11437260579666835849238))) (node (node (lf 99516339658901) (lf 140200686117051) (lf 9371950412022486253726) (lf 3482023)) (node (lf 12819112095) (lf 56630687948871) (lf 136904835915977) (lf 126455917625396)) (node (lf 15906218149) (lf 14027448525) (lf 811059) (lf 138552827412566)) (node (lf 66524279136281) (lf 8265118743802991411352) (lf 3244301) (lf 66524279136281))) (node (node (lf 118209782161559) (lf 106115691421873) (lf 1013431976446263456) (lf 3391869)) (node (lf 864779649745649816) (lf 114912455614661) (lf 68726792429613) (lf 138550679928886)) (node (lf 12953460909) (lf 6107586579) (lf 2072763) (lf 128658162139236)) (node (lf 1116994424628740248) (lf 51133398294557) (lf 3506485) (lf 1116994424628740248)))) (node (node (node (lf 1679533) (lf 106115557187741) (lf 1826911) (lf 3473749)) (node (lf 6789122479188201341064) (lf 1613893) (lf 130307766132901) (lf 126454038577176)) (node (lf 125355869642914) (lf 1053962173263995074) (lf 17114718443) (lf 128655746220096)) (node (lf 103916265447573) (lf 122610110881991) (lf 17114587327) (lf 103916265447573))) (node (node (lf 29138736029715) (lf 1564735) (lf 123710025162911) (lf 3391845)) (node (lf 10537361557) (lf 125908377215173) (lf 127558852591782) (lf 2031736)) (node (lf 10994736874783114616866) (lf 7449862223) (lf 16040730801) (lf 125358553464916)) (node (lf 101717107859607) (lf 119311441666201) (lf 3219847) (lf 101717107859607))) (node (node (lf 810733705035423890) (lf 140200686117039) (lf 123710025212065) (lf 3473779)) (node (lf 12819095703) (lf 127008023060679) (lf 1117020816129425608) (lf 139650057355316)) (node (lf 4228243495) (lf 14027432137) (lf 8121032761) (lf 126458467762266)) (node (lf 66524816023577) (lf 51133398278171) (lf 3244303) (lf 66524816023577))) (node (node (lf 118209782210711) (lf 106115691323553) (lf 6778806339) (lf 3359103)) (node (lf 2886000675) (lf 119311039013061) (lf 16980484325) (lf 116560715481146)) (node (lf 3557187619) (lf 1531270608053633044) (lf 1925339) (lf 128658296356966)) (node (lf 33539064487963) (lf 68725718556701) (lf 3424567) (lf 33539064487963)))) (node (node (node (lf 1695903) (lf 106115557138605) (lf 52232909938767) (lf 3408215)) (node (lf 7969822190145161560200) (lf 46734412161093) (lf 127558718357668) (lf 1474612)) (node (lf 56628540137507) (lf 13758980293) (lf 16040911055) (lf 116561655005256)) (node (lf 103366442524820) (lf 122060287959238) (lf 8523849793) (lf 103366442524820))) (node (node (lf 29139004497941) (lf 69823350956087) (lf 122610245099679) (lf 3539301)) (node (lf 12684894365) (lf 1026937276696404162) (lf 57731273498697) (lf 102266661453876)) (node (lf 1053944579064422562) (lf 16040730831) (lf 15638077617) (lf 138552693194836)) (node (lf 101167352037526) (lf 123709622493337) (lf 3416479) (lf 101167352037526))) (node (node (lf 47830433718291) (lf 140200551833759) (lf 123709890961617) (lf 3375481)) (node (lf 106113677910173) (lf 963883583378350274) (lf 13355938164155175485482) (lf 116560447045686)) (node (lf 16040468655) (lf 5839167571) (lf 16712007864) (lf 139652607492186)) (node (lf 106115288719513) (lf 14967070875) (lf 3178773) (lf 106115288719513))) (node (node (lf 963870386419859607) (lf 106115288670369) (lf 6913024035) (lf 3211649)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 16980484269) (lf 126456320278586)) (node (lf 3691405331) (lf 121510330671253) (lf 2072701) (lf 136355146301546)) (node (lf 11584825526706189451290) (lf 123709890977949) (lf 3391803) (lf 11584825526706189451290))))))
set_option maxRecDepth 524288 in
private def p2438960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22340d646558d22018c3714651870a03141c0464f80ea06f2318c0030c6118ce00a80ae871b0e340d64631809a18160d0819f029a045a008c6050021000630280008b7319742dc45e78cba179a2f4c6690bd1182633186088c5719c445f46298ce218aa2ffc6710bfd177633c85dc8c0f19e4314402b8c0e00aa301c6070c05174631885d08b9f18c42e746258c621892146c64f0519154e32d85528c1719642a946098caa154a2eec6510aa5176e32b8552890b18cc242428d8c120a322e8c60b051900ae2ee802a8b9f176c01540118ba200422ddc5cf002100062dd80008b7316e400048ef88ea1ec245ac4731169217625f885c8ccf075433348b783be01aa3e6c31f116d194e33886530f9923b6075828891d7150c19f854a91d3071c3ce48e78b3a1cd2325c6710c95239605a828291c70d9c39845d386b211b227ac4f309ea006200dc5d30035238621c8598912b0b2c44a48df88420d9c1c748dd8a9a123246dc3e70e6523662a183270a9116d62da800091af00d40c748d589661ce2469c0630d1923461e68562919f0d9c39948cd86b6152215ac2b50935208627d8820919705ec12281fc84cb049c0e0426384ca007413148c9840215e40b2813a918f10342078018845b005400b822c918b06840ce80c300b101ae129806b0379230e193835c90bb11cc42e48c18ce20d8445fc6530aa51e6e1b0879a917b0ed440548bb82ea05cc36c48b987560e0a3d8c2a30f6212342e08656911711cc23a87768cd719ac445861c8ba719a42e948b785220c5245ac4a710521232459c55311160e3a458c175031918ee1b9863b0921185633186148c73198c31c45fb8c0e17ea457c00505b601e41d248ad859622ae1c784a70c47191c31148a9898e12ca3f2c4d31039186630c87e5031d1e9614b83728c271e9430948a780c6072c30e823f111a06aa452c4d30a95228e23a848e8f4706ac3d181a88baf175c00d48a180c60b2c1c9489f898a126a44ec2550b31226e1b384190c391f2e28385468be71f2c2f9489986ce187244bc053013d225623d84a6910b0b1444248938cfa17de33185f6912319f4322c6630c89223e03781df0139199e02186670ab1223631286310bf1222e30f86710ca522261af82cb05460e3c3cb83728c3b018c1c845c78c22018c2e3861d0721220e441818e910f0d7c1b948858a0e129a441c82d0bd522061af837490ff19842ac478d8aa61e342ac487d824e12e243dc509094d21e60ee819c90ef0b2c25548758a1212a2439c1d905110a86150848c90e3018c437c239035521b6265855e8cd705ec2a942eb87260bac04245b58cd616d22e6c5cd003521ae031839290d3018c0d6486782e606aa01fc03f031d201602188048b97172c008486586be218e02183748fd7130c151848c8b671fac24645b18b6616c2430c2cb071d199e33385c306e9217e021818e90bb0a8c246863b06e508c6148831f058108be1188013045d06de07d81b703411fbe11387ee90b70c9c192849a90b3148409284b290af03ac207846a90670b744194855865a0064207850490a70ca415d4851800e0b6c427c4b1109b12dc290812a90971d841d887469093212439283b10e4121261da83c70e89211e19482c0908b14842a4484382e605d436c85750de1210635984bf0d4d20fe1e4846e907b088c0cf483b85aa12c241cc51d09611e963d28558906f10cc2334835899a12ca419c51f096120c6271849a87130adc1c4482f83d2157a310c6630c4120b633c861c905707a41dc85609053190431a48278596129a2ecc35b0f8d16f600d85bd0bb1209610681fc90470a3c170482189f2006240fc7eb0f79207615b849a901b13f4406481b84aa1fd240cc3470a91205e16b84b0902b059c011481383ce15822f6c6710bd920462608558901f10ac1d046378ce218da406c4ff0031178e31885e2901713542ae480987620e82403c2b9003120161af8376900707740de48018aa617ac33c86508a07140c00c466f8ce219ba3ffc5910cee17aa3fec3ab0ac11fee0ee85608ff3078412a81bc8fef0eac2ae47f187621fc23fac1d903791fce1d387f1886a0e822f8c43f074917162e285f08fdf089400c47ed86ee170e2e186188fd70ddc31dc63b0c9e185a3f4c1910fcf18643f2c6310bdd1f8e33886128fc30ec42ae46778cf219da3efc3bd0ab91f760f0855e8bfb171c2fe47db83c215823ecc4c70ab9183e2e1860e8faf0ed42ae47d5871e1f4e2c887d18c42198c33e47cf83ce157a3e6c47b0aa51f2e2e387c98cbe15623e3c3af086a11ba3e2c7a50bd91f0e0ee81be8f83132c2ae47bf82ea08340c646418cf219023dec2a309211eee239848e8f730f2c2b047b7809a0e0a3dac1a30f67088410f80188f630d842a947af87560e823d6c49f093a0cac27d80188f57127c24e832b05751e9e1a387a68f5311d427284dc8f4f05ac01144df88ea137a3d2c6710cc11e8e03380650f41191e32786468f43047c09087918f2200023cfc103094117062e0863a8f3b018c0d5479b85460dca3cbc7970c3916fe2df85ed031d1e5e2e386108bab000408387968b9b17542dbc0110b6e17322d8c5b100011e660008797802216c433485ca8f2b19e42f9479385461c923c8c01b0b6a19ac2ea478f8baa006a3c6c6510cf2197a3c5c1d30db507360e481cd0d81) (ReplayFast.packedGroup 6 0xc0c147884694c70a8c16584bf116929861af885c94bf1afc0bd86bc90df071443748db91b61cd41f6875294bb01b41d047a386be22cc2a982cf059a17ec3d145bf8b7e1e7252dc0d70f4d29660b4802294af01dc1d047e786c21f9a50fc1cb143d220e0b988828cb7136432d48a389ce228a3f3c1750fcd295626088ac937305d44dc4883838e220a4c9c4f9132521ee23d887a94a70e9c4bc483b9076008a528c115094106b60bd81ac949f076412a81ba949b05ec3294a4b848a23d2524c1dd0abd291e3f18886948b03ec25b4a4381f62822520c00300ad28fe4628a1d0006282251ec005015d28ee26887ce9473010c0e3818e871b0e3430e4a3789a2157207ec0fd022d23763f1863711ba0dca51ac173035920d628e883491d305cc4744a33920e204c02b4a31800a015a517c7db11fe01e2516c07b14110b964d582e5060528ae23984a8945303ec08b4a278cfa188449f4a2586ce108443043f587ea0a7c1b94a23898e157a510c1110345287e11f879c943b068401688c4943713942474a1986be22b250bc6370c3d285631585f50f39284e04f809d005a0202508c0530705283e18182e5060928360ec819e9417081c36c438d8aa20e32504c1bf139206f2503c0c510a6281600280589407086c10e8018940307a400649ff87560e021b7c32d018e00621b6c36d06dd02d61f0857b019602d405749fd8a3e10cc1a549fb86c21e324fcc35b0776119a150c4ed054127de0b7828093eb27cc38d85a30f1127ce2cd85a90e3927c61ad847093df035c03c49c182e627024f6c0d700f527ae061805693d30bec42949e786560af22eac22304ea17524f2c0bd0509278e2b4856f04d1278606080f093bf045c0ce45d5817a067a152c11703450a76152829d0ba90cd61c983350721276e26a89da920b0f1c48249dd8a5e11b24edc3c70ab92766165836708320e3a4ebc077038127560ad828693a30d9c4e849d3819a0a1a4e8c4210721273e1a98540939b0d7c31549cb80de0ecc40749c982ce04b24e3c3990cb10d96446839282ff05fc1b2862a8f330a643cc49c587c6119a4e1c36107da0dd230cc3ad070908f60b981c5047a019c0d545e3819a0202175c04306be26940c785eb0bde20b42f182ea8b8f010c30c8864891707b42b0424b86c2219421085c680c3092c03081aa8323182c2a9862b0b86171433083770322122c2ac49c188e622ca4dfc2a3134926f60d0826d034526e61b089b8937707ac3dc49b980861f9a4dbc3b1102526d6305862510d5220e1af8043110618723cbc35f0c3a1e5c43149b3874e0e0a451c107114526c6029819e8a0b00540098504935f0e4c4d6c623095526ae26a830493530b341678790845708a41158018934f17ec2a9491f86c2247a4d2c35f0086268e30c837693430d6c18142e5851e0b922dfc5bf0be9034606880ee92f725ec24645d5820a17520bbc47902ee18aa4cfc1dd03751f9e10683ed031e1f9c1ba41578356055c0d64973806e05e40c7480787060e140638806892f125c24c832e85670acc4b9483786a620da4cec5770f9a0f824cdc3a3068a208a4ccc3bd0fb5265e29c8470932b0a5c44f49938572227a4c8c4210e8d263e1ac8470931b05bc142498b86c20f6a4c4c16f0a8d1f163e2818e930f170c305498583a2217a4c1c35f0d512606179828f057925fe1fd83829293010c4a449778c8a18844bb497d877a15824bdc5c10bb5140e2808502911f03b41d9888e92f310241c1495d82ea082c4ae49778596129c2a6838e92eb0a4418f82bc92e70ea41c0497186be0e3a4b7c4f109350fa61f480a507b525b609484b88247048c0dd496b816e00bc02b48178992205a01fc175041600fa4b4c249048e1e3a48dc17b1235236e1f988da92cf15dc3c14025804a0dac1c8496589a21f724b1c16f0a95258615b838092bf0ac41c0495d808a064a01ec365007a0dd24adc6470bb5159626a856492b311d43684957899a205a4aac5090ec90d8e1b183650b69254e1af875092a31c7411c86f0929f1864440494d8772243a4a5c2dd00452526151837689270a8c2494947876a24124a2c4750e9523460f588d092870f34482494189a2157a49fc35f072124f606882849253127c24d80fb125124ee262849c9273145425844db89b60f623f4c0430fd2218a49bc36306ca16c247fc3b911fd24d60218680926706ac350436f86de16e2498c481125f0db4315492d82061272495c49f093624a60a78114924f216c1ae492580de06f2491c2030b152486095800701f61eaa48fc04307ca0dd248ec1eb0acd246e12281aa92330d1c16f4917898e12c248ac4d10939244e27b849a92230f14487c1e30ac1243602e81bc921702a43cc49098ad61ad2483c3c511fd2416267855c9207078c306c3cd0ac10a9e15380010c1924060ba862a91ff07ac2b0433386661e3a47ec56b0ec923ee36484190d8d18b630a862c83a71a940e9869e91f31a7c0e486a091ef23dc47c875308421d1247cc41b083a1d0a47bc76b0ea210643af48f582f606a2479c4410886008a478c0630729073e35081cf0d0122fe37584e50dcd21d606880f08cf3049425c4671899a12c2334c47b10e9198e11d82450db5197632e878309ca1dd232ec78308921dd232dc88b09ca1232224c47509191116224801f0889196606c807a8caf)) (q (ReplayFast.packedGroup 6 0xc658b857301aa058c11b84bb0062105c1be82fb13922ba42658b190f021e243a7877b0e5a25de284859112ee19f258ccb030d7527261d58ae886fb1f6c5744031933a2ba426a84cb12ea27243ed83e106fa00c2057c0af07052c5e4ce857304ce21dc20b8237052e12ec58584cb0d722c5c389859f0ee92c5e50b86350cee1aec2cf85910e2e142438a4b1588b2151a588c4cd1621267600f899c90ef00843e6887707c12c4625c8b0f851e0b7a018c8b9078a156c0df803100f521de06a801d015e0e0c17d815d02ce05ac010878b077a151c19282bd051e12e426b478b8a8e0be4192835c81ab15ec06a41198232054a1efc50914310e562ce8b110e6907360e686ed038a1c620e6c1cd0f1503562b68b05072a035431982fb09aa0f7c2338876872b15cc584823107c2036c1348267161e0e5417d87da872b2c242b9823107c2036c133826902c62c3c20b8b05052e0b0c0118017087a10b41a481e10976132c2a3811715c62824137805d033a0e54473cb1511ce1cfa58acb110e0a1cb43a7877b0daa05d4589c2cb15452c462ce87250ec61d842c08744961f15cc06d8aed004521de2b98876815f00bc0574b0d8c06154a585c57312c12c260b5815d160a151a319c2bf058600143194b0585f20c9416142f3802a005c119427385e60a3c15f416384e626740118163102a2c1424c8100960f0e5c16f499d81b603544ce4b05960a0be45804b05800e0af41928b0182d605742a3431184be097401142738af60c442b9827305f6007c010826904ce2c0421687db10ed2c063ed89f910ef15b457440af816e02ba139c57b0ae609cc2b68877085a2a362688ae890ef000c010801f04ce1344574835308da02d413b83430a8d09ce00f857b004215cc13482670622001c00182bd002a0c7c19280af07c215dc2b6843d085a0d245468ae9052e12ec139890700f606fc08e86b915c62c0431a864110ee2c0e2ce86ae90ef1d443be88770e5d2c0632e8a1715e716743b04af18d96167436b482582ea2092188c00715e62bc418884d305752bfe23d84a895fb1cec23d873895e32bcc2688af095f71ecc57cc1d903392bde37c835f0ded2bd617d82f3073d2bc62bd857315e6001c26982bb003e000c00a80af15e12bce2bd8021003e001c15f82fb0ae609a413387db0af6007c1188003000e0b0400a80af0ae62bc62b683e115db10b4574cae915d918e631c8645142e1dbc3a3876d0e4e2bbe165887a942f196c35a43958e5e1e243a8877d0596197450b839484e709cc2a34ae995de2ba43c24aef8b3616843b449f383ca26c24b0c9f312c12bb63c387890b4e1daa575c76f0a121db2574c59d0ecd2b9e3c48ae58e9e10743b44ae391161dbc23d876c95c30bdc56fc325057520e63bd83ed0ead183e265883885db0b2c1af82ed0c1e182a3c7c015002e08d2120c24104861e3a56ec1d510212b6e21b843300452b66192832908e12b5e1288286871b187c2fa838c93e727cc38c859f0f0d0c76443837306c21d0a154c2a906020c7414a404f80321ecc0274ad586521eca41fc35b107d2a9e1dd8aa695a7060c2ee4ad180e60e9230cc0530c31242e052890a959f059c0954ab58ad21bba553c4c90c452a062cc8aa703822af455a4679888611042cb8593004604a40e08a81073a19e2328c06f07660e8202bc3850ca2015a566c38701160e022cacac9150209742ca894b09712b2e02186f30fce1c6a562c2db00112a9e03b8aa695032b245408aa7158a0022564c25f13ad2b1e03b825303812b1616d84b89587094c12880229583147c2908022957f15242a0814b02e1179e2f385ba957b110c03b84af074915164108544957714742cc4ab9817e03ba55bc5a90ef5238609480230a4e238255ac1291563252c1d2430f861e0d2c19282948b932ac42cc400b8b92002a559c0c500b12ac6292852300452abe00c82b907012ab646280590026045a19dc33b05bd2aae1df8a8307052aa608881a0954f149c2948022892f06840cf8605092e1eca552c00f01392a8e1af88b294ab142423d8a54809f013c0cf4aa180a2006254fc3ab073d034623880d108cd2a761e0880a9537097409481ba92fb079c4be4919899e157a10bc4b3123212da10ac217042a006254cc4c910752a5e16588b2952b1ac425e86b2896b133428f82d509692a4e28e883509620b5440a440588e612f42464401880a100400c4a91817e26c250dc47514352a3e0a781a2951b0d141a4887c9517013c0f2819e94b706fc25b8a5b09652a261d08a87805a01e2542c383070e0eec15e4a83880e102c00c49f580061f0c0ee802d0c0925864fa87848c470adc4b0849b093e1944051c32d029e006201dc623072900ae2db85b50076028c0154a8180ea070253fc01d00420b7c53ec00500f527f616e835313f929ee05e80ee94f313142594a778a121b42460c17b118129d6076846e8bd317a42e54a7388ae0a12538c16f051129be0bd878c94db150c2a0816f06b2231c535c7ef0b150d36271834d0a810b9600682e4836309140bd81b089eb117407584f50a8d29a61d8839e94cf04a42594a658c5619ec2c848b58596142445a458185460d7c23988610b02187a2c7c2a306be11cc16584bf0b02187c32188610b1e129a2c0c6370fc612342c083728acb13541ad83c70aca119c0f5800d1356) (ReplayFast.packedGroup 6 0x134420b80af052215dc1478007000a00c414b84bb0ae62c543b38b05058600541ca87410f061e24397876b0eea1df432e84e507e616042e087510cea10f421f88ff0b0a008c078820307bf05b41424395802e045c58a8ae3082e12ec1ef81e7118a125c40983b901160e543fa886887bf005458a8ae30f1e21d43ed83de90eb105c25d855b050621d41dc88e687bf2c5420b856103d62cd421f83de8ecf15cc58a828f000e001415684d10f8a15cc45a87670d7522d63ed81e112220eac32c81bc8f8b1ecc0f389f713bd1d9e26584170ece0f141d58b348ecf132c20b83830ac207ac5a4816d166a10fc3e243df945e0e8a048c56d015e10c421680230aee00c44ce8573099610ac26a84d1082e001c00284bb0af6024458282c3002e045c45a855b0796116c462878f0d761d9c1ef48b5852e22d41ef86ba916b2b8c0b688130fb6151c35d8a5f0a0e2d0c4f740918ae6132c26884d5000a0a5c25d83bd07060244238853f16921aec4bb859f0e261c5c3868715116a1c224bbc7810e5a1dec3a789cb12ed28ce2cf86a4812300141c18561017a28cc04880ee9693030c51943df95c62d243c0872d0e7e1dec1ef874e9693167c389870b0e1a1c542c0870896872b8c5a28a170c6a177435a8b43168f0d7c3554b458e4e1cdc3a38b130ed921a63c0877b0a1227ba3c3c6df10d21a323b3c42d050a1c660b680228b5b16b43c387190b4a1d9a2d6c5ad0b46168438845ad8ed616b438e4b438e7e1cc438f88b50e712d061af8860867b0cf41a48546967f1bac3a588830d3126f629289bc967b2ca437040af8af602ba59dc21313e52ce62ad83cb118902be2b680af166f15cc31c4b3596322cd231cc6bb01a32c0c35c40af933a132c4ce8b37077a25fc59988470ae60a5c25d84d5128a25d400a832508ce11c405784170aee1584571809101a2266413f86bb0a8e141c4f786390cfa164435182450d412cde599899d09aa0afa59ac631112502be21580ae81ab03541f04b3389a22672598c1a3033a07a402c487b858a21ea597c06312352cb629f828696570d14170495192a21c1a069c0d901a60f824a9c9530e81032e21880cb07c12aae22e82848197032c23641ff80a22aaa0aac7490c3a1a5a09bc1ff03fa055409b48e58a2e166205cc0b911c92ca636e88610dd12c9e165847b13cb05ec45945e78e721cc4430871e8187030c4f241098bce042231fc63f0db12c960e481d50d092c8e3a7873f0daa201434d4b2186be25ea58fc6f3047e1b6258ec0e713e12c6e1d18b09805a002252fc8bb14bd26762b6899c951b091436f49ef8e5a1dec3a78631104e224644885908f0b14844de46318e0a091437745e3813e18c42f1809a88d311a42f9c59b0d6d11a638287850dde1d3c34d817b048a073c2f9879c815f0f8423480cb015d27a637e823b0e25272e382823b0e3526f60b68546908f0fec42349618006045a018c57b00611f163e28a9e928b134426a82bc8f8b10f40114703928a1d1a24cc4990ed21e142d6871a8933126438c85ab0ecd12662d385a90e2100c62bb803082330de44f4403180620f7408c42ab87fe00620daca3f027f0f2c4874119951a00c4002856d0ae6046415882ab051e126419483e3052e12ec26284d115d20ffc09f8263036a1c0c1cf83a5076627ba381c6d311f208c6133873f04621d3a0dac9bd0f6601640f2819c827f2ba41ff801907c62c2409f846108be06d436982670d711b4e39e87030efe1d343bc86d306be221c23d8175130d099e2cd86ba836b2c044e583a501ae06d4133816f0512080c35b86b90b361c1c3be869d0dae1cbc3a0804303aa1f1456e413f800e25840b7825104a604fc011815306a609c42374b0995f62582139c01f04e52a362b980311612100c08c83fb15192c5e37c80630d0d2c2608c803109a6214a136c27508dd08c6309888683b7076c0d041198aee0462019c0330011058e10682070d81046658484d51612058c018832904620de42b9840308020fec15e8007027e2c540b78561102609b408c4b158d762c443b485a50e352c462cf859d0e212c262b9803104622bb62018a2d87f62ba20b1c03104620fec0b14273804209a2118c56d00620ca41618b050ae608c406d8b0100461354576423180620ca41188273160a211c16182fb161213541cf8573000e00142668b110a56007c133826915d211bc53a827514592c461a58023019e11bc5744a0388de09d42b040318aee00c24e4ca0303451f160ba87c4806315b401884d1133b15cc35d86b710ef166c35c431f863e0a4415d47cd809600ca31fcaf70df21874343433982ea08140fe42f980420982018c57b006105762848590806315b401840d58f9a0ce423340af815e0f82018cb170ae603544ce8237052e12ec01889c904d200840b5816702ba21dc2a38b15082e10ac17c8b1116360e0c01a89071026158435d81c3112618e433e859115d6285c31f85c514ee22ec0c7820d0d4529de53b86ce963726742b989c904d200840b5816710ee00c40ae842b0a8e0be458884d6916b139445a48938f021bbc36a874f0ef61a6c28488e9112616424e4c031162e267412889c9085a008a4e4c0d5162e00c44cc8251133a27e426b878b08da09dc011851f0a8d1e2e1a9802286fb076430240318ae62674018826902c700840b5815d0f15))) (q (q (ReplayFast.packedGroup 6 0x1a543938063041a0baa423ca5f0d660a4614886aa82c72cdc05a87e10d461acc35880b50aba02dc4238b37078e07740f186a9038615cc0b186c10b3e1b5a423c6a30d662d545ac409586b620fc233809513560c0c147884685cb0d6c2378467018203bc00f82e496ab2cdc1e383cb0ae62d525acc0b50ab90a46239835f0c56190c14886a696af159c1d883cb078e1acc5aac6b108e62b5457286a695ab254c39787510d3a1bc41658ad492b7256c148416382ea058c5aa870d0d1226fc3844b5588e605d45aa8043031e17ac2ee859f12a52d562cf869c96a70d7c1a64a1f838a071c34447a98e6e1ea439d434d82f618ac2fa8a1e85db053400c429186be11cc2ed85c1054612fc14882ed091a141c1a647a3838e1e8a05bc0b50abd00be01780b700b12d462bb8700969f11cc5a6c2a3167125ae37886dd0dc225ac3734b4b8b3a1c1a5a4c6cf0d8a1b343638a610d8502d62b680b4968701d45044b39930e0dca59ac6fb0b4a1bca599c775165b1c4c2d2876096431d0439a85a50e15209e4ad8826805308e40144b0b878e1f6a584c12d133d2c16584860495eb0a8c3974149828e05240d140b58aee02d2576c77d15d716743b145e380a607a41e285e295cb1aac2c786a895ab05ec4da4ad38c4a182a519c4d5001e07ac07683cb013a11bc50980d71659207e151819f033a00d4081881e945b03ec004498393061aaa05ac6b90ae61aec05a8b02942f1d8c3be89ef8b3a1dea4d7c59d0ec92676397859d0e4925ae20e8888921b16743a248498e6a16743a048298efa1dec2cf8714816b02d4407c5730eef1aec32dca330d7109ce2cf870881ab22ac35540b58d6602d44ce80d508a215cc26884bb04e61ddc0f087db03760ec4424884b023a1d3c3a5873114860a8c32d8a2a8eef02d44ce84d101aa15cc26a84bb0d560ec4407856100ba070c35c86b10d521ddc35382a3142d1dde31a87950d461aec48d86a08cb720a432d4273816a267413987db0c930ec43554273933a03542b984d109aa12ec1398ad3076223fc534880f0b670b8406b8313800a01e205ac99d09a203542b98ae309aa12ec1c580b506262b4c37f876d0eee1ce4394877b126e0d4c15184e506be078432d897b0b6618f40ba80350b861b3c0cf888704e20f8c23640d587f60ef4483838310260e044b580d4862715cc1c5899d09a2135425d80b511562b4c35c899d09aa28b435387db03c2134457184bb05961aa41af88270c861924312839300ba28240df800301f62ce44f781b78dfa240436640b595c60c4c37f876d0eee1ce4394877b126e0a8c272835f03c225ec2d98175006a06f40dd86cf036e02d2189c8ab0d4e078457182cb0626209c32486250d520d7c486839286270b2c57189cd06be243418989ae951b2a3437b4ad38d560e2c561893711572b8c35d8ad30d4e209c56a86430e0a1cfc45586ee95ab209c32186a906be163c31586e702f61bf2569c5090d69290e3a885090e9528be52187c2945b2674139899909a213544e689df13de27da508ca770dad27de39585090e5d27be2c786ba93bf2bac3ba49cd8e7614243a0493795c61bfc3bb89370ef5272e0a3814d0509184e3098880931b1d3c2d3874492ef1bbc2d386e4927b1d8c2d3877a926f1db439c87490e521ba427282a302f62c82473c25704b2008a45ac113094122be3a5879d0d310be600f82f8852b0d1c1a18295001122ae0bd89cc912b149412b859890eb21d439341a78956069c2ee48758eda1cdc5a0874690df007c010852304c21662434c17b03f91e7e075846c8583004c160462f88e61eec14e848c825f058407f812e87f318643cf8ad513e50046008862f07f11fd60e488668f8b02f405f819e8f3f0f0c5084767926e2b4c2d846d38c6e1faa33ac0db1279198e0ba85dc8cbb184443244f582da146c27a410d805a0434504463389fe08942c545f1800601622adc6f902ea1b1a279c6fb02ea1b2a24bc2cb11e105161ac814488d303b4144443f83b206ea189c11d03750516279803109e60c4c1fe832e81fb051407e443d81da20fa10cc2190b15075e0eb868081931bfc2848700805305ec19c886f019200a43d042c180aa0b02200c79f0f7d0df6106817503f50bee29185468587148c2cc42c188020e1a155c1e5009d08c61fe82aa81a70ecc53a40918a1222aa018c0310996024205ac1e70c0902462b9856d0062024419484c5145a133416140af873e0ecc45740318ada034c0488329016a15cc048832901a62ccc16080af05862bd42bd8577000e001417d8b0507c600c414b84bb16162ba423783ff14ea039c02c807b04620df423486ba846308c436981c3037a23e2118c2310d6d100e331895087bb22dc01142ad87fe11844c6801881a715cc069809107f6100c1bc80af065213444c08a9f0aee15ec58a87db120e204c35d8b0315ca2cd2148c473104d034e2b98aed012102d626884d5058500ee44a82cb007502be1ee8091806202bc4ce85770ada02441488573000e15ec1f0828f09a213542658ae3016a18cc582801d01a604b42f881c10d76032c58180b98e0a1cb43bd874f0ed21bbc39f82cb083a05ec55140b5852215cc00383e1000a02d4156843d162a134448387c512d60e0c2ad80b905060a1c0a48018887b0ef4235439588921ad2048c56d0af602444ce84cb09aa) (ReplayFast.packedGroup 6 0x2862118c353085a15240b78277046211b2402c8410d611b56003892a80d307ac07680688c7302f4144458182e628e2288c49f029e126a252c573094901be0f0806f01e2008a252c56d0c7103c60b6825101e101be03781e3094a2492287c54b0a82057c0b841c5838a1a7a27cc1c510cd129640a81be81e30a1c14080bf01e111fe4c38862885f15741fec1eb079d0ad627c82b48363004c08987ac81ab13444b740658ada002c218842d01aa10bc0f3865700ca008c3bd8145126e12ec5ab4065801610c421680d500ca1aa206ac1e70fb62b0c0dd845b13aa008a032c00b085a195c2b6842f03ce10c4032874700461c8425f80d5028b05b428d84f505121ecc0a288d880cb002c21686570ada10bc20b835f0b021b545a0861f0c4e18842fd867d07fa05ec122862b0b2211f423f84a50a1e14440d8806700ca1e421fec6ef07fa1b9a36ac56d03ce002c217842d08621cb40118b5702da12ec45584f5028a1ecc14445818eea1cbc378829188e61602034c3cb1425016e36a8789090e1b1436386cf001610b4218841712ca016c034857714be1b4423d82908dab002c3c4842d0862105c36686c50d8e1b3c2b680690daa0ff4361465789aa195a3c4c56d001610bc3bb4657878e0d6c2b38a01141d177e03186568b0305ec54b41938c3a22340b140478bbe011a04ec581032602743c486ff08f62d423c4c42d0862105c402856d0f121dec10680230e921ce420b818500b605b434b88830dd207844b2825115c613d414347898ada11cc23d86a9030a016c3c486b0900b15b42178829085e11ec4b385770f02167c38b409d8d66027435147ff8de6167c382409d8ada05d42c08193085e10b42188417030a1ddc354809d0e9e0d7c305862516821cb4034c05b09aa01a204ec431085a10bc20b81850eee1aa40ba805b013a134426a87ff05221d1a3ffc7ff0ea22b9439047ff87fa1a9a04ec20d02ea01a404e82910ea21a3c3a389650aee1b8452182450ffe28e2148c35f0c1622cc31282cb10ea24fc345896500c61b7204ec175052101a61e3835b001a283a02dc0ed03d60f2c306800f1426027c04e80690046016c0b6825101851e8e386859f0e9d064e0c9856d0f4615cc50b47a38ae611ec2b685770f0226bc3c1478992ca15dc3c0820d167d18c62a483f79186150a0c9c1930ec615cc3be856d13dd064e2c088310ada064c38286fb0ae62d2a0c9c56d082e064c1fb85730c1a1e240ba863116261cb2318c35f02ea22cc165899c8c1b07ac30643f78ada1cfc2b98848832715b420b8573108e18c43c4896502ea105c1af87a30d261da43b08043120208342a985dd0c3e1714308893f03262014432805f07ee0a723d1c175082e1e8c55182cb0e5a13543ee47a386be05d41f985dd0b3a1844432869c8c6318c43c4c7510e8a16743a746318c621a4c3b486e5041a220a318c17511261e2434d86310f461bba449c35f02ea18ac2ce861f0d3a1874378484790921cfa418c5730ada2c5204ac0950ea1203e1028175130a1a02328c4d50c5f0f342ae403d807a18ba2f0c6930b561a222c0c00b0d6d0116022837487fb12fc2c0436380062d0a110c221151500ae1b1802a85b728cc17540af85b602ba156c3fd055916fe2668a928a1b13fc4c44429897a1562213c4350ca1100e0fa8402839709ac0e541cd830a07321b7c1d910790cd61a28b0684170dfc503420982a20dba090c50d02422bfa0d5c7250b4a1c220aac1550dd102e6398870b0d1a058c36f40b58a9623ac1ae40958e1a16943a240858d961b042d286d6801715b40054061831e006e33185ea8023234c398400b816a002c3f08b36801702d440787cf101e02d43ee880f016a0f4452f809508a20bac00587050e7e1d3c36a86ef0d36071c03185730f1218c448d84290bea082410587e310ca2c8c18d8010801715dc35580b50ae60bac52f80b903561bfc37b8af70d7e1b6438086870ca6010c0e380630bc217d430f808500c2055c1c9833500360b2c00541ab816a0bac2b980b914be109c0d586cf0dd21a5c1068245085106ae05a82eb0ae602e4213835f14be16fc35e86d10d06091432980630bea187c0d5839303860b2c2b383c70d8516fe350820d016a0bac12286810853010c0e385be884f297c39c86c50dbe2a3439d89cd0d1a083447481c70bea17dc2f685ff0ca619f44b987bf06fa0da42c880f50266109c21487908173297c38387410dae1bc4423869d041a0f1c1ad81c7138a171a04ac095101e02d42b9878915ce15dc318877b0f02224c23d88d1017102562b9857715da15cc04a8b4b0df502562b980950e8a16743a84095816a02544078a5f0ae621241af883112b626ae0f5855e92b7167457886e50eca1a4c12286530bea23a2418c76b0dae1e0c1f9820d08f62ce42ee82970cda20c42c2491d8d4a21c62cf86ba908f1df43c1847b15a915961e5887085cb142441341cb943e072c34140b782221eaa04acb37108e02dc3b9873f0ef61c1459b80b50e9e02542b2872d05ca05ec3ee86ee812b02dc39f8705166e02d43a787730ef6025439682e502f605d43778a490da90b961af847312b502561e38567012a0b92438c1e90ac5211e1d88b5885d70f2c48e416382f6072c43840b7966e02d405b81c30d52058c0f0856503ce07ac3f08a5f108e1bf437387470d9a)) (q (ReplayFast.packedGroup 6 0x59c2a281650b3101f64a985730435004601784cb1492001c42782d9058a15943f0800500fa157c0e1855d077a0f1c22880730f9e06540cc81170292053c2a1854b0a0e1474290851502ca117c23280230b1602842bd86bb0d72086c35080110172212c38986950eaa108411f87d310d50046385823f002102e635683ed04e60a8c18e8611105a1a0443586aa8143098c20180dd014202e42a6886706ca1aec351859f043902e6201823301720c5417986ba862b1b6c50586ee85e71a8c10e82f30d362d4c3a742f3840e087205cc7cd01721aea119c70b0e7e1b7c3a086f7040e02e2017c4cb0aba0f1c3f087cf046600bc52284cb14921f3c3f0855d078e213c119c2df067600841ff402f89962924017884e80231b7c398874100221ccc4e887d10eb90876386835f12cd086e10e89d50e6102e610d85f50f461ffc05c88cb02f60d7c586421b8bfe232c3ea402f899624e42af81c30aba0ef452487e10aca1f3c001807d096212dc283851d0a3e296408e80ff046612bc10d84310af6098c01781a304060bcc18a86570142205c201c95108062c7a40bc8170f9b1b6c3e686f0902f02f42fa85ff10d21f563ff87068caf10c41f0846101b906be45f86ee817b23d458b81ae805f00bc02c80bd01b9086e03984cb0aba0ef43e785650abe000c25787e11492070c1e3857d043600d40178059040208dc32b475d8eba164232bc6bb0d5a1d742c8867d0c2a17dc32b87d51013270c1bb872d05461dca3eac6df002206ba32bc55113aa195a3aec4210f45086e0d189c904361d72257c4af034608a4115875d86b2143a257c19705eb0164062858a8467147428384cb0abe070c2ae83bd14921f842b280730f9e14bc119856f101a103c070846d082e0bd438e86f10ea2254c34e838d83261c1a17ac6a30806164433e85f705ea1a82119c4e300061414598820302a208cc2bd86bb0f461ae42cf86890db61c3c38583ed08420e342c24073899601cc00381110aba12bc1e383bd0f5512be25789370a3a132c0398111127613dc3e78b14895f132c0398111093e216400387cf0aba0bc43d587f706760b7c1ffc51f157d08764ea88ce81970b4410e40ad870e08240cf407380e6132c3e78a490aba087414782d105b2126c27b80ad077a249c2a28abf0a3a2c52056c0730996292410e855f051e127c24d882109ee065406a82d905260b44162855d10a220bc0d887cf079e12bc259851d0a4214bc01180cb0d7602b43ae40cb87fe032a3aec75d0b3e1c3a056c50707a215f405688c9046e1e8c21083670fa912be03984cb14920874168882f0aba21441e7828f093613dc3e7812b095e059c2a281650b321dda38dc71b07da1c2a3e6c59f0ddd0bd620188f480e7132c0398a490aba08743e683c1078e0bc448982f48f9b0cec16f854502560d1a17ac4cb149208742ae882f00e61f3c1e782f50a8a04ac41a8b148a8b1e24422421d909a24da039c4cb001220cc54780730686008c52c82d70f121f843184201843a0802039c4cb106606c43e7801d00e605c454588090f9a205c4938544951f132c00484b3096e14844a5807310121f344108a8e8f9b02ac3e64809886e2022547c4cb05ae20cc0d887cf124e143a545c073095e04ac56880db1005290e21a8466946728cc5434a398b4a1b6a50bc3ab142d266e1d5899a942f284c50b899b93361eba50bc3ab142e28ce00f80d910462a7a50bca8700f20e0c00284110579284e1c28057005a00143d78b2b0745211e1e28846941f044c00c40b582be02d42c5855f028e09e40b84a0781f6085a46dc7370eaa0f943b0476991b61d743b483e50e7d28060e48173098627ea1a0c4830c550c561a0831493ef1d044a98376889b09c40cf4447888e15cc22649ef84460a0a4e2c9d5138a0dd24eac36106be1d0a4e2c8db07ca1d72154c2d1055126be264849a867f0cfc1a4846e813f01540f483c51522027a0afc9c1093600840af89af0a81270624d88eb0a9626be17b89268423074410883ed0b8d26763a08af50ee9259e36d87130d1205ec4b349858296054414249678e1a1c5c4b3879c92df1d1437287650e221a4c3b0817b02c6259e23a89a686cb1cc437b86df00220d9405c495b8c4a0e4a49bc4c509611e4e39a87930ec1246e23a88b2846b131c1a1421585020a1c10a87b302a202fc11a48d98d02064c35048d3961e24aa468c7630e6a1c945a0874491871d842d38772915704a441a4893902a12944c084b891070824547451189921442433c78108ea1dca180c00d0601193655b87148a271934289410f821e1272431c4c30d4d211e0248384871b19cc3378621071a23c2420c5ab0d5d20c616f834285771eac4958115002e0aea414caad0c090ff61fe855e8f73216401147a7868a0d24258478982be056c259416588b215720b0c16102ca12ca3c3c7510dae1bc4474869c8e570a8c35346578f0e1cc225fc45f0ab9124e50d8492894b0d0c40a87a70965124e249872a88571b340b986e6868712dc52c84b086830d0c1a084b0868f12cc1a384b6828b15cc005409d83d21ee2032c2cb1381016e4fb87288017129402d842b0af6002a02dc4a50aaa01942bd809d0016016c216865680cb12942aa857b013a002c3c4805b082e10b421881e71476019437c86ff0dee1c1c37a80230dfa12fc23981450192) (q (ReplayFast.packedGroup 6 0x1b7c57e866a83271a3434c869708f62ce205ac00509a213dc24e814709360ef4463858b0456157c13c81150a1e001c570400589ee13442b5854b0a86141c05a801d0a4214940b581690ada126c24e885b052e040c2b7822b0abe15740e189c10fc20ef41e5845f04362b842c5800504061fbc03d81c10806297c0c9818d0bd617bc33b87950bfa17742e1878715fa0dcc1bb859100861a24348868707a60ce20c9c6d70d061b0436486bf0d8e1af42108192816b13dc26888eb0a86152c2b5849b0ad208ac2ae852b05ee27041de845f0169056e0b4815b0a85057e4e0815f093903c600e80f0821b134c15a404b917e08940eb86a50316073c0e1824f0d76166c35c8223107a0674086816f118e0bd440684f70a7a1f143cf804b145211c44e381be821b088c0ce883d10e60a042ea80e7158620341a982f5083a151c4638ab315820432127c22503ae1a940e7818b038602fe12a81bb017e1cbc2cc8abb0a46296409680e701f60a1c57d8a3f0a6e101c23640bf84aa206c0b68895119e048c140843508ba116c05f8457137a119441088291439089611286a50b4616a43c142258316214435782250d76166c11086b8844b062c42886af0aae070c2e486a101da244c397883f04b2008c1a9852308da08942a382090511089607689130e5e0964011835314ea0ecc1df89830d5211b41f1824f0d4605ec291816f04de15c40cf82ab0d6a00d419683750a8218442ee847b044920fe07689130e5e20fc35385730d5a0a0c14388e50b322aec10986b50a0e14dc35986a308f629d40bd871107661aaa489c16d04ae0a1a0c5c18b117d241635a84e50d6123ee15884a091b303b44f88aa4844b1acc23a81d3898a1ac20c5c69f03aa1a040e980ed11f2070c2e486bb0b361ae446788b700460d4c11288c7031611c2112c22514e10cf62c5826f0679062e1d9818b0d55233e0b68ad68317070c0e9869f03aa1a04076859b0d7223242b786a302ea15b4356842106ce15ac35a855706a6189c238846d0d4e0efc1a4834514aa1aa435989370d6211d415185dd0c6a18443de818b06ed23262c48a71118d17260768255050e05b445b80230872172245fc6af10a3169c2d087838d7218e62b486ba844303b40f28223051208840b7880d118e0bd2313c0ed079211c225bc6270d1912b64cf89ed0f851076204858a85eb088c2c542bb8d8e23ec20e85730dad02de00380b68337066c17a422d8d461a94356841911b105c6111880d0a7618e40cf414d89a224ec4d787c1120a0bdc17889c10a8212dc0a384ad022902d60b884d10aba13dc24e856f0b1608b40a680b482e313442af855d09ee126c3ee82bb07fa2704428827910a6162a0afc15f028e05c2115c4f7147613442ae81b1045627040af81708457231c287858b06b208aa25fc2ef15bd0aee26584f7093a1f743e78a6d0fc224142908783042d053626584f7093a126c18d89050fc2004443681ed042e049c15d8115051e05340a389370b1612fc2a5472f88721cba442c53b051120662688a488ebf13c448a472f8876008a36ac2df0676206228dc34501b2008a1a3c95b0c15085e1a384b7042e2c3c36a44ad800e000c51684ad0939146628c851b0045002e3b5837100161d7c1f2877d0ea223dc43587751112240c397486b83c625021fec4c707fa1f62434c0cf019a0702427c17b134e23d2426c7530b3a1d7a04dc3c503d2014c04d403d8c6e1f8c01e47998c42185410d88d1138a179a1fac1dd1412007406b8b0880730d844e1837307ea010401c879888fb11f4497484b84e22ae21c6c39f08660e8c1c6839e908b2a0c557482f80aa102c1c14829829e045a40bc7a706851ffe3ba876108361d52242c4cb13550c6e1e587c081f31cf41f6875a81670b543384001863607f40fd80b301f20a9c00085b910c216ec098848485e711d417947d594721b922d6c6f902f61b8224cc4990ad216b23e9c05500311f4628e89568f9b10d42cc47c9874e10d41cf88850b31015e1708823000a015a3dbc3a108de0334011478381f604aa3bbc4cd0a3a151455f475d83ca27ba388c367104d1a760cb8198812310840484657901e1aa225fc533097d18c619583808c4f0a8c34545cf8b4a1d8a2b2c3bb134113fe33184c30f91017e0ba83670152017c01b89730b9e17ba26ec88d146912be2ba870488cb03643db807a818f031c20a43ff864a0ca423643158c620c5455f43f78a8a1e2429083f6871b0e7406c834286cb15440ea818e81df1bc43a8869d071a1c72060c46708de0304077435f8812294c4f5858a86bb0c2c28584dc862b0d7400b817085e715c434c42d9826607ea152ca470c3d09ce52d81ba84c703ec016c605005a20a2119c3e70d590876003828f109d06662c584ff101a13f402a8387054a001c15e41958ebe059e2d2870e829325bc37d40dd899600443e780b98d4a1abc2d286ba81431cd43c98372805f1c4437281930df5004603984cb0f9e15943f08a490aba157c1e383bd038600bc0028007109e0b1400880a1017215bc2b6856b0806086c257836509fe161c15280350d5a1a8c35580dd133a1bc43c1877513ee05ec23a898681bb213c16284210292188433e85910a0e12cc08e80dc829310844b840dd8c4e17ec05e86a08173132c524802f000e02843e787768143132c28e84b30256) (ReplayFast.packedGroup 6 0x6e2b686ac80170dc400d8065054603bc00084cb097600140058029012a07743fd8a3f0762040c2b58ae30c760f9435740958052006c032856f030a03bc00084cb0976001404a80a107621a842b5856103861acc20186a30d6a05ec4278b4f0bba1ec408f83ef07d618d427381090f79028600d856f0ada0dc400084d5000a15ac05040298016006c032856f0002132c00286bb005206a404a80010ade132c07784d509761a842b5814880530dc40778001099612ec00281dd147e15ac571881f045228a44fa84ac8017006c032856f01de15b400084cb097620ac00581a9013a23dc01487510de21df414887068053169401441a98db61c5438e870d0de605ec23984211625002e00084cb003620ac03280ef0ada12ec09f88f7001600a41f285a503521c32014c7630e8a11cc165809111f9006e00286b10002132c35980ef0052006c4a682a308e61a7c340804306ee18442ee81c58ade115a00dc56d0d5a1aec2b7801a835322242d2871480370004265802901de00143558421035204fc599801b0b9e1c520d4c6b306e2218430f85ed00361b3437e86570e25006e22b801a8053000426586b30d4a00142b686ad00be1ac4350869f038a11cc15180ef02e61aec212823f0aa6182c2fd86030ade06a435180290ad61ad4163830d0ba103be2b680ef02cd11fe3ab83610e71106e34683610d210b9600b8013082618ca0cdc36f02e2066c46240ef8ada03bc17287db075608ea15ac981069503be17289110002135426582b507561fec509899b00ea01dc077835f8812294c1af8a7b132d0b962b682e5083608ec232c3c500020014415856100be105c3d7839f01120e0c1c284111301106e00084d509960014172856d010a1aac50b856907560f4e2b080b90002135400284090d3a294a172c56d0002135400282e5010a0d34363819983ce204c111819f06f606621a6c9070002135426580050756204c50b42e5920e000426a84cb000a061450b82b58ada08ee04286aa845b0004265856902e600142b7856b0d7606ac33d86a30d6a053435941ab95c618aa0cac6a70d5621843594065800a1ac202fc00109961acc35281950d3e1a8403285690d76000425d823f09f2017402f83b10ade1a8c2b586b5029a19f4322887b0745065635286a10bee19f42b486bb047e1644284890880cb000426a86a7000a1ac435580010996019435940958ad62b8a032c6a10ada1ab434f836700c900be3128860803711cc54b40018ada15a42ae800107560ef447b83c50abe15bc00d81dd03ce065404a8367035600bc34941ab86ce08b20cac1950ea5006e00286b10ad6006c0aec4750d69006e2ae800107560f142b68569077a157c00d81e10ade1a840ae86a282bf187c44d415d8d5623dc340866b010b0d9c356401b8aba00041de83c1075600142b5856f0ada15a435d88f700360214596401b812a0d9c00d408582ba2cd4042809502ea2404459861f058a06ac43086b30962141c532823b0d4900062ae855f00020f2c0f580ef82be18e202fc5a50d5d00062ae855f0ad615bc2b68569000a03bc00083b100be07740f38b210143037435686bb0faa2cd41b0817b0d5e0f94050405f8aba00041d880ef0abe15ac2b7856d0ad2001431c805f02cf1ab405ac3610d51017e0e1815f03c2297c35086ad00be2a3439a87370e761bdc20d847514ca213c28389cd023a235202fc6ad0d021a8c122805f0ec21b343b788db0ffe247c23f86110cee181c26d859080bf1ad435786a708ea0f945a6401b82ce1d4a000c5690d761a04002856d04360ad4355855f038615ac35a856f0d4600040f08a5f0d42006c03185f50bf218ac312847513a21d5200dc2450f390006002856f01de15b410d82b50d4615ac35a80010e4e1b0c38f870908ea006a000c0050ade157c0e1856d04360ad435182e50d9a1cdc3a389e90e261d5405a81750086081432b894f134a017c2f582990bfa20b400085dc85cb15bc2af81c3056a1a8c352869f08ae08141e942b58ada086c077855d079e157c0e1856b0ade15a400281dd00221a840f3840315c6201435d82b502930524351834d0d550526343868f0d321a2c34b817b05c903be2ae855f038615ac2b7856d0ad200141da89db043623dc23281dd03ce100c07782b50b4a0522232c9db0aba0ed42af856b0ade15b42b480050d7623dc10d846503c2297c287860b0b86189431f85210d8e1cc43a18745123e1a3a290ca5f0c1618942e183910caa1a0433586bd0dca247c36f450f8e06093c35a84750e6e1b9c34a88db0f2d1196599815d0d4a16342328085043605d4400865688cb169437d415d88ea057200dc01b101d115e35181750d3d0f4e34086a90d5626fc34f415f82be1aba17bc6b50d4e2bbc35542b592ce1bca127c9590d9908ae12c8284844b1ba44b586e483af2b8c5328b4516720a8c02d41938eca1d4c39288ef0e6901c6038800882bf169435240a195c6182c2e180a10d761a9c0af841b0d59057e57186bb0c1219f4201859116422d344ef415d8e2e16943b2414d848a05720a3c74908421d5a05ac9910ea90016268855d016a001426884f7093a051c081849b052e15b42b585690ade08ac2af81c3022a057c00381e103d609e452f858b07c60de442983b5029a23dc10d819303ae2ce43f486d108f61b3a0ebc6f70e62))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c46e41698752188a0a6c0a9028705ec2dc85b50bae090416c410f85ae0ebc1c6407994fe0702024c979081201444af8503108a043c024407180e201e401940cb86ce19aa034c47300d1022e04586ce818b0e2c06240ab800e032a026c47b06b90026026800880f302ac004404980920022001c00300f101ee001807a827b097c40a411b8d5a0fb435441098e361c3a080c47b13f503ce028840b071103be2118067127d03a61f6824a81931c3c1b0870a818b0554594839110c2018c34540b98222040204fc8390e71026e1b3809188f60242040c91100a607a4007809f010220ac2f182b913620bb40d04081813607a41e28897019a211c30c80808143014c0ed409783d60f142b14095814e1732049c64f158a0e7413240758ec625543b54005800a1a1435e81d10db50196340869f03a21a9202fc6910d161ec434a40298e161a243608acb0e1d002e18882dd10f900160e58a1f0d81000600084cb0d6615b4014800b0fb601941d583bd0ad223dc000856f0ad6001402f80ef09aa1a9c2658ae30976022c03a80950df1022e3638a11115901d626584d500d618940ca405f8052002c0f087db0ada0004002836f0126088c0b8858b10f206a41728a290f8627d4045819a801700a4005805f0ad201d43fd83ab07622c8203ac02900be25342b4800b0002135426586a90756284c4cd807500ee0d7c05c40958e0e0324456405f8ada1ab400084cb0d6615a402f406b82ea182a02fc0050002132c077805f0d560b2c25d86bb0ad62b8c04886b480d30b2c4d6886080bf000426a86a6805301ac0328001000a1354007802900d2178c02f856d0d5615a4015c02b0d5901ae014800b120e1aa2034c4650053002c077856d0002132c014856f00d61ba439c86970dfe024c0bd85690e2a1df40348749028e229a035c6a10002135435385690ade000426580050ad603bc2b6806900d5024e00084d5000a0662035cae30d5a1aac35186bb059610844f24069805201942b483ab069a0f4a032c00b0d5100a62b7800b01de15b400084d50996001401486cf0dd21ce450b822d028e15a43be402980161aa4032847314be03bc2b6800109aa132c0028a1700521b7437186e1059622cc2b4802b88421aea014c001099613540028a1700ca11cc52f80ef0d4e1aac34082cb1369002e077800109aa132c0028029005615bc2b58a5f15c6182c2e1800b0d621a9c34f805992921a02005c0590052002c00084d5001e23fc07681eb00d20f2c16d88c901b2236202dcb4f0d8501660158001099600a400580ef0ada1354002856f0ad6297c571860b0b86016447f86ad0d5e0f9403280a11671016600080290ad215bc2b584cb000a2b8c077802b14be18ac351867b0c3e15b426a88f70d762cf411686b5029a1b3a015c5690002132c014800b06e203bc2b684d5000a15bc0f3856b044605c4571858b033e0f8c0ce8813006a06a41ba82e50c22045c2ee80030d462acc0bd88ff044900a600583710ada00143ed81e102d20b94014802b04460dbc0ce87c50126258402c402b82d215ac2b7856901de15b400084d509960014035863900b600aa035c02902d2000426580050ad62b8c2b7800b03c215a41b880ef0ada135425d894d012e04740dd8869046e09c44f081090b16236c22b84e30c1625ec0c985c3014100ae01481690002132c002856b15c615bc00587db03c215a41b880ef0ada135425d88f7079e18e4074808d101a06f40df823704e2047453285910b16046c2ad867d07c61ab450c86150f361db2014c1690002132c002856b15c615bc00587db03c215a41b880ef0ada135425d88cf045201ac3f782230b1200ac47f802911ee18e41a78095023a04b400382bf065e0c1c02d80c5023603cc36686fd02ea2d1208dc7290dea1b0c25489010c8503ce35683e50f3618b41ec40c58e4a1d4c27987630e221d1202dc8f715c60dc453b80c900b61ab448083e50c3e234204ac1bb037e09bc3e58094805715b41b8800b02d20b94000800500d6088c08d87ef063215bc2b581e1119e04f42658ae30fb615a413580ef09aa12ec2bf8555079e1aec1b18097023a06ec0df8101158e08dc02e839907360024011810905160c3c46d8507052a115c53282970bba154c4bd86350922114c2d786a301e6050c015867e812f1acc35d8ae308ae18ac32186690d6901ae000800b03c208a446781690fb60dc42b684d50996162c141828904a614fc29a802300d603142098321012e0f3c1b18058812f05a400581e10fb615a42b6800109aa132c47f808b088a28241a5800705c501ae00581e1050608dc00082290b160f8c0b4856b0ade15a41b880ef0ada135400784cb000a0dbc08488ff012e23dc31c805d03ae016c035410995c60dc435d810900b72b8c02d8a770192277c1518175167108a62c3888482d3002c0f0800102d220342c3853b11d905a600587db03c206a41d8813f0ad215b400084cb0b161fbc1ac8169119e11b40db8253067a113a0dbc1bd037606dc32c416984fa09c40738547037a06ec03d8169036f000c09641a988c223220a4c40d0fdd042608487ff08ae182c59c85c301421e4a084ca650b2213cc33e867b0c2a0dcc0db80a186e20a8c25b8723123e1b0a04ac05d011a0a1c11b8a6500d71644513855a805301ac011400b8ad2000426a86a70016) (ReplayFast.packedGroup 6 0x834337858509c613442af81c3125a1efa064c6af0b561a9201bc59f0d4a2c0c06481a9077a17b410681751332241c09b818f006a25fc2f6820d02ea04dc0c787bf0bfe19bc35086810d661ab44658245006e11f41be814101ea242c2d883f10bca1614276810a826f1a840e38680819304dc06481450bda21b40e181eb054904de064859f0b1a15fc58a870b028a17b4106817510da0c6c0e1885f0d1103262cf866f041a15fc0b380c902121c3c38581370b09059e2c6866f041a15fc0b38769109a16144248361026f04dc0bb416782ce17b414d82a103860a961068175031e24d435442a190da059a14dc4cb05d5059e35681670b3e17b40ba81770e161cdc39c84d112ca1b7c2ce873505d61f84346821b038e194c3df873b02061d7a0bbc36107da1ac4337820d0b0a138c3f184d10f4a126a0b3c66f041a15fc0b387390eae027c23f8585026f139427684ef0bfe17b41068175120205dc23b8489121604dc4ae85e882cf05d423981670c550a360e188d6847b05b40768469050e08245804013802e004c20a42398ae61aea117c479042306042ee41ed8eb20fb439d413f8af21a8a029c053027d0226044899a83a30eac3e082d681830eac54f83a301b203020d7c0011629058e152897082b310bc2af413f8342044c403819e8237005c2808a50820f0fdc18a40ff9462290458d40c1950e0c4c15e8384805f046c51b802f00220302072c0191506119c1928380818300bc08d856103861fec04e8813027e1ac42b985750d420304083402f93b604fc01785070d62046c2b985750ae215a42c9855d0d4612ec1ae85250a4614b429985350046119c23780e501ce0f8c245822f0d5621a409680ff01f6054c54186b90d660bbc4828a6303a104fe08d802f0fc210d429285230a661eda017c11b0aea00bc409809d0ff6276c09f84350b3229a443783a1002216ca09fc02f02361fec350802f023615840e1809d102615d4358857301820044083c6a302f615cc3ab87490e2a1a5c1b38163069a17d2060c6a302f611cc35282390d5a1a043558367142900be1ae86b30182046c2ae84bb005e0d7c2ba86a30d6215cc08389bb000208442b887cd0d3e04fc36e86e30dde1bac0d780f111de1aa209fc6ab08e60214035862505d9041e34f86b10182046c2b081c30aba00bc1af835d0aea15cc0f6813f020e1f343f88571046e01740d585f5126504fe2b985750d5a046c2b0836106ce1aac21a87f1073e21bc0448823070a1aa2083c47300021ae425d86a30d5618242ed862b0bba1a9c30085c10c8e17d42f582cb104e0a8435687bf0d42056408281070d4a08e411e8339014a242c2db829b06660a32060c11b101500be1af835d023615cc2b8855d0fb604fc060825d0b32105c21a84d50d561ab41b38ae30d66182c01786a681831cbc114825f0182008a1afc57508ad0d7608d87c085e7039c011421184ae0964011872f02360d4c50140c186a6030208dc11b002215d4351821107960ef417982550ad201942b9830f0d710bce1ae811b0aea1a8c10882370b1a0ec41de807d07961474265886d0966070c08e835f0d0a1a54179884e86bf1a84108835d0aea297c2b882370b1a0ec41de807d06be071c34f435f8d561ad450a84750d610d7608d821107620ef41e383cb144607b42638257060d081623982a30fda01aa08dc3b10d5615a408d41d18d161c243618175040a07442e342ef8e721c7c3998afd0d8a05d4388411b84220bbc12e825f004615c412a83b1077a0f1c2b983530a462afc25d84d10d721aa4353890515c61ac4151848d0c7a170c08d831c85df0ec41de83c707960bbc30f86a10b1a01f4353868111421aca177c3b10aea1a8c2c683bd00fa0f1c1e5835d0dbe1b7434286e905de15c437542ef8ae61b8c1778ab486bb1acc2ba86a30b1a0ec41de807d0ae205ec315847b0d690d3e30f834d8ae206aa1a0c57115c50cf60218696842315d4108432f8d9e1d5c39c89b90d2d0c3e34f86ad046b1aa44dc8680824b085c1838021003a04944188235051e24aa183c921042d0bee5338228841f083c2c242ef87da1f8c3378653030200e601c820f09d61612108c57104221ad2171c76f120a2982108c2110d6614741148599099611642a242118c920ec41de83c70796128c23d821105c5098e34880430e65084600086a30c920f2c2c683b1077a01f42b9821100021ae435486810236098c331865c84c71a7c2af8a3f133e200c26882628423070c0ee81e100521a7c35c84570d5a1aa4108868085c711ec2c6807d05c6182c31286a105db1a0445086a685c71a8c16dc17b0d4106de1d887da81e31a8416d89990fba1f6c1d58b1900f7132c0f080f104aa1fe40dd81b7025a166403d853513a50b6e48886a085b310dc52b41598956056425342d79026284a164c3ab10250b1e1d38057073d0afe1a982fa852b0d9c3c6428b8aea1a8a144c3c50f8109f60f6886c848310ec12040678592019c0a1426f8a3e02ca132c1dd10d908fe56089cf047d090612c8aba847f2b04011816d0a8505f60be8340845b0f244f8422b8f660a0c14080eb02de0062114c72f0b31089622a838105de2c3a0f4c0e70455076e53a89bd0e5d075e0f085668397035c03d41a9877a1f0208ac0fb0229066e1d88a3683330ef451b419381da077c14341718cc2)) (q (ReplayFast.packedGroup 6 0x1aea042c40b0f5901e607a85f280db06140c5406792261cba026c1eb0ae603d4337820d009a138c2c283e300ce01e4042809506ce01b4146813480db01b41d3852f1485021603c80670cde083402684e30b0a0f8c0f5857301ea15fc0ba818503ea021421a872f0a4a095c0b680a50a9202bc0e1809f0eb60d9c3a640af85021e3c10a409f8976153427185ed0c6e063c01a8387052e12542468747052a1d52042c07900ce19bc106804d09c616141f181eb0ae603d42ff85ed02ea07d444a80850b3208dc12c8255104a0f5c070875a810b2254042407980ce19bc106804d09c616141f181eb0ae6163407a857f00fa03e421a85a90212225403c80858a460bcc4ee40798ae615fc337820d009a138c2c280f501f216a408481eb0b1a019c03e843507c617fc2f687cd0ae208dc04288e7104a0d4c1eb846d0dc61ccc07685810835019e337820d009a138c2c283e303d615cc2bf817500ce031c2d4862b00f210d43e6806d0ae20214084813d112a096404f802313fa02bc191831680f305d402680c70c5616a40f5866f041a138c2c2806707c615cc2bf818500f2042409e809f019a15c40f68475026629e42628937104206ac21c872f0f7205b4094892b119a087436a41ab8b321e7c1a984a4827b11ec23981ed09e204ce39b83ed0ea901e60ba804d018e18ac2d481f501ea07ac337820d09c6161403383e30bda01e4099813d112a166412c825501c104f62bf81850e5e095c052816d0a9204f414289850f1e00640618387092a0d320c9c4730e8d04f627a80eb10422b8a052c72f04ae0c9c29e845908ba0292099c71508f611cc11f84f10e2502964c2801901860e0a03cc175009a031c2d481eb0cde0834271858500ce0f8c2f6857f019a04cc21c872f027a06ac03c854508b2029203cc72f02da15c40c284c5099a141403c88f9031e00d41c383830656116c4c2801880f323844b6819300f106ae06381778b521a9209ec2570d4904ce0f581f502ea0134337820d09c6161403380c70b5203341f185ed0b3215c404286a5112a0382042c57301ea095404a823f07e20212070c02306a6119c1df846d13f20984592879f04ee063c4108549006a0e1c4ba832b0569033612086a4818f03d435b40a580da14e4112834280db10d43e683a70fe627e4521839f0702035c1a98539094a208a033c3e30a2e147429185250a5e1cbc011846d01c220840d5404d83d615cc07a8175030a08e4026851d00ce1de409986530ae61d6c291852500461cbc28e83610e7a1fcc1d380cd00da11bc1ad82c680cf16a4026823909b2029403380c70d4904c61d382d8818f07ac292872f0a46008c08c80e70bb2031a08cc3b314b9031e0f585250e5e148c28e85070ae6192c2f6866f041a15fc0c282c7083607541b287bf04c6010c08180c7120a1ea41ea8584814b013428e823909b207ac2f6820d0afe05d40c286530356193405280c78a4a1cbc06340678ae608ea026c23903d615cc2c680f50bda08340ba804d00ce04643e681310d66194c03e81c9026b02541b3870c826705dc3ad413184d616a40bb8094823315cc07a85ff02ea08dc12a825d04be0df44128023026604d41988095014e02a44988790812b1d6c2d4870e80cf013411c81eb00ce02542a084b305f60d4c09e409589b207ac2b9866f041a131426689050d5a16141f183ed07e202142cc8229087225b40948b0f038229fc56686a8810b17fc11b825d04be0df4011813106620252033c4350f9a002e12e825f00162ac40dc8594809b08e426c81eb0ae619bc10681f500ce10d43e6804d010a131448286ad0b0a0f8c1f68119039a151c580846d04ee09820e6c1eb0f9a046421a80f50bda08340ba835306b2008c4498895039a063c01a83870d5104660f580d70fe61aa2042c1eb086a1f342b980f50bda15fc0c281f50a8620cc3c480230482035c0e687f307420ecc32b8028809b08e42ff81eb00ce1f3411b837d026204d441284350ae603d41068175009a16a404286a50a82225412c878a809b192c2ff875b0dda1de449880a70152242c0a184e9009902160f580670f9a10d407a85ed030a16a4352889504b2008c15f835304ee11bc3e384d711f211b41d381190801019e11c84d90ae603d42ff85ed041a05d404286530c56120424181d303561de4033874883a708e40ba80850c5611d40f581d305410a962d48712854315042a184b309620d4c1ad878905be001c095429b86ce1aaa042c58d00fa07ac2f6820d02ea07242b980f50d4a0214146c5a90e9907260a6872f137a115422c845d07060a34489414d8b32239c15f835302de09dc541846c80cf1ba40e487bf031e040c24e84bb09a61ca42ac865f105a019c20b8599046e20943ab8423083e0532033c38f004a019c1c8423f8efe16a438b42398ae21ad2119c241047d046608c831f051e0d2a063c5230046128424e80e707fe15cc29a853303d211b42378379018d07ae0f586ae814b040c0c588b0812b17fc1be88250266029404a41778e9a05dc3bc41eb81ea169c35b41c784aa22542cc852307b9042e106816681eb042c07a866f041a059c0a0810b005e08cc357417786ce194a01bc0370d76050407a866f041a15fc017876902cf16142b88904828315cc085c0370d7503d601b82390d5a00dc35d802f01ea0f9c35740f58bda) (q (ReplayFast.packedGroup 6 0x15fc51b857507720014181405b80b600940058b19068201cc2ba88ba80e72c642b986ad06c21abc1f986090ce615d408586a280b7011c012800b163215cc35683610d5e0fcc36786cd0aea22f452f805a808f01cc023800b004a2c642b986ad06c21abc1f9884100ee1b843a386c703261c340b985dd0c1a18443cd872080ef210402380730016009415f8b190ae61ab41b086af07e601dc041808713b2222430f842b0ca615c4171408786c20fcc374876d02e60a8c59c85711115020e353860d0d4901de36786cd0ca2222436140738d5e011c2d584d113561a92023c69f0d02002c58c85730d5a04dc1454025808e00941b88b190ae621b42ba81c300df0c3c3514065849e19aa023c047004a0dc403287cf1026133c1e7406580ca009402382bf00162c642b986ad06c21abc2d580e30bc215c438687170e2615d423a866b0d45019603984c7008e2c641b880650fb20ff428e867105e229e2032c025001609f2023cb19008e0b9412c82571296183a023cb19128e0bb2012c943004a2c641b8851d09960b940ac85990f4e0ad418a402d8f361ac2012c00b1632250c2ba851d0996121417c81068017002c0f1886d0049002e0128b19005a19e4023800b0b31011e293852900462af4564402d804a2c643578371008e15cc2bf85ab04ca21b40e1802c808f07843ed8919079d00960128046805b15d4014402583ba01940e18b19005a00941b883cf058e15cc357857f0625011e016802506e201941e784d50abd00960328b1903c60f34037802504060b643848255050602343fc402580ca0f34037802d0e421ca404182bf163215cc35683610d5e0fcc1b8857f10d615d439386a308e6021c30f8971059a059c339866d0f321824303822f004a05d41f48767008d01be03283cd005a0afc58c86af07e60dc4037807710d621d430f80878cde059a03bc06f1632080c0f185750d460834103886b0e261b3412a881b010e0a0a037c02d057e2c642b986ad06c21abc1f984870f36184430a86070ce60f6c2ba86a302ce07dc1a085dc80cb1f6c58c857516321fec2b986af06e215fc4878064805b2c642b986af129a00b43ed85750ff60b82016cb190aea25342b986af005a110422183990b2e01bc40182e0805b2c642ba894d062e15cc3578077112a097401682e080ef0ed458c80770a4622740e042e186e215fc032c065060501de188802313ae01dc09683a5000e0b8218bcb190ae61abc1b8857f103213444b2855f129a070c189c575060716ac01442f185e224a2145c9b90515017e346869508e6017a02cc0590d4d0c062b786b8824b131c3ef812485ff16d44b4859085f7000435c41d187560744060855c85df20843f242c7805e0b1a091c0fb025900b64a681dd10061ff4091802c85db00bc265851d1066041a172c51d0f8216641cb860e85b3081c14542d78d760b562b986ac85a715d447b42bf96320afc35542c792060b0e03d87dc857f15cc35684190d5d048609089a884c70b541a88302836b0774008826303690a1e4ff828711710af626387cf0fb2164c48b88a9066a0a3c49442bb8b7a144a15ac021003a111a0d3c5510c8220b40d342ab940e127200ac0150572046c520838681230b2c048428d89a605a2143ca33133509de1a28a8884c70ef43fd426180120fd453e40c186522604060425f80420074418423f941e2bea0f6c209070d06fe02a88b50031053e4198ac114ce008a08bc14f000e045a0dec1bf037a04740f6423d89d613a42e5423b91f21ada116c65f105a199432381a7834e0e4a112c6c706ce1b220c9c1930e9107b611b81ec81d31c8439180e90d15084e000872c80571aac015869f0d021a9c474888d092d07fe36386c9144a1b0a0fac1730d3d07b64488a2a8077018c01d41eb90c61ac20e0c1b90382074e2b481cd83721a940e686b683970f2418041bb837e072c0dd41cd8b461aea0e4ca830fa62a120e0c6a50d6e16a435c41b9834200bc35d80010cb5068624c81af0ad2032435c40e38dca1b6c2d580010ddd023e56784b880270794009808f01da0edc0dc89f0811f023c0d04087810e067a047c56d0446004c1db83f903ca15a4172819f055613f41ab858b0652023c3ae8b0113c6036c52e408f876e038c047808705fe0e84169844a8027004c2b481e5002607040d0c6b901fb169c35740138026031e35d80998b421aba009c0c700260d543138321065a101c1f183c901da2b6423781cd009607940f5857d021a026425d81ed09c203f40e981a0813307940e483e3018e0f24076854105fa145428d8a9503a602620f6c5190a6a036c14341eb83ca0724063801306aa03b41e4846f0c4e0cb420383e30096084c141824d00460d242a084bb033e074e01a81d30c261cfc2cd874083a71d442cd874e80270f243d989f3039a03b44f880130555073621e81e5085a10c401181c9879203b41ad823d13e1031e1e480c6838303b4033843c83730d6c53a823d15b5031e07681e5018d06ae076822c831f19d4237418582de231a09ec1df04aa249209ac441058504ce266854482530aec3654109893e0a3c3d540f9880e263a024c3bf009103d602e87f481c3198421440cd89861562063c8c913e102fe1118af8815f07642e480be814b102427b8a6a813f151441d409583ca11a203cc82109f607fa026c04d00f2) (ReplayFast.packedGroup 6 0xee00586a501c6000435c82bf000a034c2bc80730d421a7c2ba87cf0d76212425d84d50b3a2cec3a2876300ea1d94349803b0e49002e135800b0aea06ba074c5690d71038e00086b9000a1aa400086b90aea1aec2cf86a5117a038c069807300d723fc03540e381c6066c00085750175038e26887f681ab0aac10b825f0255034e2bd80d501a601cc07486ad00021ae407880d50aea131c01980e301a601cc350809710da1fdc0e18217023a1aec578859d0d261d1403184dd01b903c607180d301aa15e403986a10002132c35c85750d7606bc578859d012e15ec3fb82d302e61d943b086930e8a1ab423a8063012103a6144827c81c706a406a40df8d02226c35540dd857e036e44c874481ab1aa4002830081a715d406e40c3865a18c2048c36715a60e42039c575060201cc04881a501e101ce35d8b110122266403940918af215d42b786b901221aec002859f109206dc38540918d7615bc35c80050e7615ec356821b0e6202ec2cf870b0fba2c2c25d84cb0e3e024439c40bb8d72001442440b38aea1aea056c35b0eed02ae297853109fa20343f7840f01d60a14236816b01b60d24011409d8ba629aa046c27108d901fe012858b0f3e203203bc22d0ab101c61a9835900461ecc44a825702da2aaa02fc0ed077e03e43d989f28067132431183c1154e0adc24f881d09ee00cc07d883515d100ce03884c902d22a9c31183c107860adc495881d104201541c38209033e07c402f80bb058213c427b8511013a02ac019857d00fe093410040718992207441082b700ee02b4046851d115624ac49b80b3004601541688070815b132440e84f1104213dc15b851100ee0234495805505820e1c2be80bb013a08040d9825b158229e204ec16102750236264881d1042188c1e183c1056e127c088812710b207cc53c84b500462b0c06f8531018607b4142408784a20a1203bc4c904e60adc28884c9093e207409381150c460f0c00680ad00aa0024154801880d70744143405f8a3a29e4567812b056a2aea005c00b05f5016e0b685310451016626982b707760d6c006830480a3140c0288384808f0c241f583d8806f07641ac8353158608aa014c35b13e2009628688c6802303b420483bf01f218cc5508382801700bc4384005800a00bc35d859f0d4a002c34f81e7002221b403b400b800a021c1e580470052004401786bb004a0dc45a386ab00160fb435681450af6132c43686a30fba070c01b80590bea1a5459786e680170dc40238005010e0f2c0088025168e1aac01786bb005224142bf805b0ce6161410686a30af61ab4210800b02e6061c0c486a1101207843ee86110c2e21b425d882d0b821acc3dd8874801715fc002802f005200444828025008e021c1e58b4700b619cc2c2820d0d4615ec35686bb001607843ee886d09762b8c02f86b280171aac482800b08420574350808d16722a8c17480e880b3057403585c300b1016e30a86ab00b6219434a4087808e00a40088905000a00942bf83711026021c35683ed0f822b8c4028b4913761f6c04e408786e2021a023c00506e20ec402380878f820512023c005136e0ec40148011120a0094356836107da011c36186cd0f82217435940478d5a0d840028025136e0ec40148011120a15fc04384cb05d6075c06980470d4205cc2ee861100b1011e1b0804681a70044014815d0d6102761b0808d008f1a542158046811b1a840b987b10d4d021e57186ad100a26ec359805f02e606dc350405f86c20dc402f80478bba010c3088808802300140cd8005005e1aec2cf86a50052001401786bb004a0dc400881450d5a28dc51d896507961aac4ea8421018a187c3f189c30106011c19e86ce81071b440218698808f194c0fa86a0802300940028011005900a60238083147600940028087008e00bc35d859f005215dc35683ed0afe1c243d1871501aa1084165829702c5021e023819b0009020e02384d1008e00a42788371004a15dc35683ed000a00bc35d855f0aba126c24e81c307960ec414b8103063a184430d882d0b8a15e4351832f0f7e07fa014c371004a011c2bb8005005e1aec2cf857f14461f640e183cb002200b42bc8028802300440024047800a011c00880778d6201dc01286a706e2051435683ed000a26dc4ea802f03ce027401286bb05460c74308882d0106163c35540838d5a00bc35d8749028e2744062805d145e06d2023c005005e1aec2cf804713761a92023c69f004a011c35986b10d4e1a041b881450d5a0d840218205027d011e4368077004a001401786bb06e215fc28a84cb09620b1402386ad0af21f8435186ab11be187c01b869e808f14540f0857b008d01de0028073805e2472037c02306a610cc069405b8c2a0162023c4cb0f820ec42bb886d096212cc1508505008e001c149812b003a151451e816508be0f82023c3b1066a0b7c19d86d5046209e413f82ad08d900b626387e10fba0492012c9db0009002e373824b0d29001658c8575000a2c6401688bd057e13543e78651004a002c2b986ad06c21abc35185710b561c3436d86890e2e19ac23d8714805b2c642b88b190aea1a8c012800b0ae61ab41b086af07e6011c57186a102f61774308802d0d4d011e0028a3b0191001634f8b19000a002c02388ff026e0dc42b9857500dd001602d804700162c642b986af06e2)))) (q (q (ReplayFast.packedGroup 6 0x11d40ef88c90356003c0f586a7111e03344fd80fb0cc205e410c86370161046603486b10d6a1a7c354868108ea0d8402181c50321045e4ca86b282232a54571878c817f074c0ec80bf044610fc140816f1451026635d809900c9031e0328569018d04160e98223103d01660e982030fde063418c810500b1036e37280db0d25014623a806100a225ea040c36111c5014627189228093074c04083bf00a20122045c2c50115042e3b286e50ec6293437d40c588f60312079c33705750316330862b0cca191c32f80c502fe05f4090409b853e0a6407485ca812312f4284842101360b3c16680f30852070c0de805d13a202443108181030619f417f40f38cc2197c325862b0cee08bc2c88247049203ca022c36107de0112058c4e3101a123c24680b10539041e39d84750e6d03ee35584570529014624a805081e7060c0fc84df061a0c2c3c840f1901a13f402a81c9022e068a00fc01f04ed02e6250820b0345020620483bf07020ae45354009801220bc05c81391089001e00382f5010229aa074c2110ecd038e262814e81bf152c475846315860a1206ec35b09a604342a5818514d5034e1a983490a8103461ad88a4819f1314119404f821a06c402740c9898a087424d4081855e046a02cc36d0b75011e02c808105dd009e24184810fc618a44408887008e262c01382a680c305d403040c58a9e069a060c361101102f61e8857c81770f4420a402180420fda059c8f31561025e33c8a80808f0d84023408b83960bf2044c4cd04c502061e180f280f7147453c407788220aca03ac437023100ae461802a806325dc018402d927a00b2017c98d005d01ce14784be8097012c032406b819e212a034c18b00c90006000823a80cb000435b403b800207ba018c0010dd900be000874c805b00043bc402b80021dc2005c2cb00ed00163e681350a4a008a000c1b9005600ec4be8001166e06e4015803b12fa000435c82c90d5a00b435d800506ce2432002c1b9007600ac0f3886d005a1aec4be80010d722bac0dc803b00560b2401686bb12fa000435c890d005a1aec0dc802b0f9e12ec01d897d00021ae416482bf03ce21b400282e7010228ec00586a1011206ec08e806915e5002e00282cb037200ec01582c90d7625f400086b9057e28ec00586a302f622cc2ce84730ec100b635681b9005628ec0178367005a1ac2017c1b900760014173802b01020b244be87cf00f61a840f3886d00d500b600086b900161a8c0dc803b000a0b9c0158081059225f43e7807b0d4205ec0f3886d057e28ec016834f02a900b600086b9037200ec00282e700560204164897d0f9e01ec35082bf03ce21b400586a3052201aa015c03b005606e400586a3005e241c01685730ada1aec35c859d0352132c43687dd15e21d1434981c30d4205042fa8b2e805b1ab401581b9120e00bc016800b0d4600040d484cb0fba1ae435082bf00ca15c401886a10d5a002c351804d0c3e01cc06e869280e7002c351804d0c3e1a8406f86ac80cb06e401584cb0fba1a8400086b90352241c017800b0d461aec578859d009a1a4c30f80dc80631b1c11280650d0500be01583ab0f8100b600282e7005606e401684c7012e1fdc51181c30fba1a840058a5f042e0474017803100e60014173802b0372131c04b87f71446070c3ee86a10016085c08e86a3149602f435d8237057a2aea039c00b0d4617d402682fa80631b1c09482250d06177c30e402f837200ac26387dd000a0b9c3fb8217023a1a8451181c3005a002c35185730ada1aec35c8a4b0bea0134578402b805615cc2b681450d761ae40178199160500be01780310ab900be015856d0ae6051435d8031005e0fec0684031805605142b685730d760ef4068402f805605140dc89070ada00141738383070200c44f385770a0a28c2015c0750d5201cc35d8569037201cc35d8907005e00ac22886ad00161a8c35c808b0d4202cc36787490d2e01340af40b3805e00ac22880730d7606e448386b901161a84356800505ce002c351806b13b2187c026869e81170b0c0dc407380020324015402f8756001417381b9120e1f6c3fb8a13050e28dc060402b80561abc01d83b10372001417387fd120e1fdc4cc80731426101c06082b1128900ae03a86ad000a00ac357802f0d7602ec36386c50d9e1b4411284210fbe11ec25d808a805701d400282e70372002c35180b3005e1aec05d86c50d9e26ec4cc86a1048a00aa05dc02f0d760bec03a86ad000a0b9c0dc800b0d46013430f86ab06ce108405d8739120e266406240bb8d5a00bc35d86ab00161a8c17d804d0c3e289400240b38d5a001400586a30d961d8c3a2856b06ce1ae415f804d0c3e2182002c0d301661c7c0028212816702ec05986a103721f6c1da82c68167034c05d84d50c5e1f5c2c6807d03721f3c01780e900161a8c00282bf0e621a3436280b30c3902ee069800113b602ea069ca9d0d4d03262ce86b88167013430f40898c0a09845044075800a0bea035c06b0d5501ce1d5838313fe0224143406b875600bc0d28001146e1ae403580c8801715bc35c800b0b3a02ca005c6af0af6034c35986ad01c60a6c069800b00761f7c25d802f0d7601cc350817301c615e403a8ae30bb6191c54e82f680eb066401dc2fb000a1aa2005c03b00161a7c17d800512fa1aa2005c00b0d49) (ReplayFast.packedGroup 6 0x1acc02c85590cc21aac1b380258ca605cc350401580ca0114008869f0ae20b5400688bf00a2015c0268037007e009400a836108f600a4408405780220034120806c809b004416a85710d3e15d402288bf086a22540338057001a014400d858d10860174026866100fd017637f847b00c1014616a835b00ba04343e380eb00a1018637b806113f5015e380873b01061f9a022c065117e0034008828d086a01141d38895073e019c02b8523106e102c410814c80cf01d4037401b80ca004400d869f001e0b542ba80fd00ce08d43514067838e077c07680668037019400680110d3e01cc042801b001d0216006801104aa1474262807b157600cc49b87a7024e234a00dc00d00221a7c2ba80fd008e006c03fc55900ef0164359401b80361982039c06504aa01dc039800e80ef04c4002407384aa04f404b828d0aea169c01686a30d261c94026866115b901b602284c51066008c1a187b90a8a01cc4954045898a20cc4c9806d1582008c07184a5096605b40ad807900760112036c3a7098a039c21b846b07422a0c04280d7139501ae073835b086e0ebc23740618dfe130437a405d875e0d6c4f8846701d62b6c410816d01a1016626086a6801b00340324001800202f2028c0010175012600080c0808b000410a4031800200c2016c001005900be000802e807f00043c0403780021cfa012c0010ef50056000872c801b000401b8773054a00dc00a8571001a2b8c01f8025152a0b5414a8746804b000400680150ae22b8c01b876d0d9a1dcc01285750dfa01342fa8643005610d41d387f3073e017416280450a0e2a5425340458b32227411b87f50dcd00ae000802a802b000400a8037800e003434f800f0d6600dc070400d917e003c2d480070d3e009435280370cc200340f58558806f15d400d400d877613341ad800d006e2a0c0a8814b0a922b04073818e80530004014403d826609042df8228806f1334006835b12c62a0a006c4cd077606ac58e800d1582022438c88cc804b019445f80650d520004012800705aa1a7c2b8836115c600dc3b983ed120a00fc30486730b0a083401e403f8d3e05d401ec5750df900de0128a95000e15c401b8905004a1a7c16a83ed0d6601b42ac86610fc6011401e4037800200943bd84bd0002001c0c58571004a2b8c16a83610d3e1564014c65f0cc612ba012c0650002009400382d50d3e15c42ba851d00da00dc014871f0e6e1cfc08386f7098605d402682950bea1cc4213843507661f3436f83a1046e03d2014c025000e00dc34f806d0aea15c416a8361005200043b988670e0a13fc39640298d3e01b42ba85a900521bf4389804d0482198404f855880531a7c01b806d0ae200a201bc51d0ae213341e4835b026615242a0872f029621542334029920a07ac2ac86610c6e1cac1ca402580ca004435482d50aea15c434f8361004a01a434089b90d450096000877310ce1a6c38281d5008605d40c8401b809a1a8a00ac7730b361dd2008c00700c9003e00086b8800f1aec43b800183a6000411180c7002213dc06e82f5118e05bc0898095017100060e980c70022000405280c700220004024840900290006032856f0d46074c06380110ade003c52f800109ee037400d856b000e009435a86a90d4e1acc2608100804b0324429889e800f031c0e9802501da004400784f701ba006c2b5800714d602744c784170766020401486a10d6a1a9c3558b270d6500a626280d4804b15bc351801109ee003c01d80290b16080c2b78a5f0002006c2b586b50d3e1aa4340836100860092014c01109ee074c063856f0ad2052446388c902de039c2318281160209a2007c011018e074c27b80dd001e006c01480ed03be223c45b88cf11920204011809d01a6105c25d84c50d3e01b42ac865f105a0652014c56f0d46004406381d309ee01a400d856f0ad61ad434f86a908ae1a041b08043004a080c2c583e3118e199c0b784bb01bd009603089a308f6045a008c065018e004401480250d6100a60e982230812107431980f0804b074c06380110ad615bc110801b0052021c01281cf0d6a1aa435186a108ea0d84537402583a6009401b80ab05e900de0e98223017e00dc1288adb00fd00a60638011003602040e982210ad615bc2b486bb0d6a1aa435186810d5611d4210866b0d4202fc0ec809104a62b0c359809f04de04143534025881e074c11080bf06de076401b8ac30be2281458280250a3e2822008c0650d6200a40e980c7002201a400d856b081215bc34f807713660e9c03580350702297c14b86b50d461a04043805110fe11d431b85ed091a228c01f84e300b2162a043c4bb152a043c0f540778052074c063801100d2003400d85690ad615bc35586bb0d6a115c1b3842108ea18ac330891b0ab20b1425d856503d501ae0e98409074e01ac406858701d6215c2388adb0a7a021a035c40903a60e9c1c089b30c6600442c58a6b044e01dc07c80e501fe09ec03584330126208a014c56b00ca00a400d409f89762a540f58ac106b6027a014c63903a6031c2c680b1034a000435886b50d3e1aa423a817306c22804353835b019a1a0407681ab079200a40a4840f118e0094406816f067e14ac5808284819b010c0c840298792074c07681ab06b6133401488c70156258a058c0c703a6046407686b10d6a1a84034869f0d52)) (q (ReplayFast.packedGroup 5 0x12ec35a86a10d521aac23d817b07da2ce4031829701160d1a008c00d002e004a004c0090d65002e33787e307da0d840be803880130034003857105aa163400a80fd015e006c00486b508f6002c34086a100221aaa004c00d0036001c07e80af002a00142b882d500121564330865f0fc619bc3518681004a05ec35a80b50ca5009636f86eb0dba0fb41b0837306ea11ec14c804101d2009404d401b801a001c07e80af000a15c416a804700a202042ac866100361ad416d8652804b08f4107401b8102009437c4015801a001c2b8801500be1ad42ac847b006e197a00ac00d000a001c2b882d50036004c01680150d421ad42ac847b0cc2002c0bd862b06ce00ba016c0070ae20b542ac86610b4e1cd41b0810a803700340f282d5149e04f40e38017082e0ad42ac812d0246198432f8aa901421f8c41680350102270c2f34005800a05da005c6d90df21bd41b3800a800b2a54006801b000e15c457182d5000a1bfc39c802d06c202bc53786e8800b156400680070ae2241400d80fd015e2b8c16a865f000a02042ee85ad05b6009632f882d0db21c0437b80ef0189001600680070ae22b8c32f86610c6e00dc16a80af004a0014351803b02f602d4088403b8dbe1fac36e4005801a10d4057835b075e01ac3e38a89000a09d42264037801a001c05782d5006e00a404085dd0b5a0b6c36c800b0de900a600681e501da244c03340258dfa1b9c46087368037006c359401f874e007a00dca950036156200fc00d105e02bc02f84350fe6039410f816f03d201c40028a89000609b4302401b801a2a542d380070ae22b8c48282d50cc2199432f86370c8e1abc05786a30d62101414b801b0d560d9c16d85dc80370034057805f086a0e9c3e4839f070a007c4734017801a0764269804e801300341d3882f108a005c11f821f022620840b788fb02a604bc3da8009037e2b6c1bf883705e611aa00ac00d03ca0eb4029401182f6018c2ac86610cca197c31586470f2a20b41b583690f3a06b40ab8243023e1e844d484a711e2142c079400d80d20034032400b8982002a006c00f02ee019400788bf002a006c008800d004a1474262807b019e090441084fb01d60454014803b12261cbc0118a9906a60c1c205879e8053147449b8241098a01e408485bf007d009645f80150036004434f857105aa00a401286b301021ad423d86ab0d4205cc340860b0d52010c2e183ed1101009601286b2807f03b41ad83c90356076c104805b0509009616a8081047200dc02c8559004a198201bc0ed06b60f240d5843d03b6082421c872f11ce0f7a014c8bf002a006c008869f0ae20b5400680470d6a) (q (ReplayFast.packedGroup 4 0x5600680010022241400480050a3a07ac00d85590cc219bc07e824100e21a8c012858504060054541840b02de26240518883033a0dec00f859704d9007e5398aba802f1bac0bd801e802b00341208071015e017c0f585590cbe20b43ca86610c6e2414350817b003e005400b859708da09d40ce810314361ac2012c00d048202bc02f81eb120a156433086370cbe20b43ca85ff05aa0f8c2c186a102f6007c4988025002a005c11b825711ea07f40fd80230152029c07b833102850096006824100e200942cb808c804b00343d9824100e2147455d82290f0a030c195845b070e065c489401f85aa1a643a588af113208dc20b8aba8037169c000801f0d5d005e28e8abb0452116c1ef401583d60e0414b84490d61000600880010b360b5a008c57104cd00260028009002202b400881cc802706c4006401180120d6c00282670a3a00f2004c1a1001a002404c857105aa1634173800500261f44008807d0b4e1a8c018802f057e1d9439a869301b619ac1f6861f08ea009a008c00d000a02643e88009002615c416a80330b4e00ac35180310eca1a4c23a802f057e032a004c005013213340d08007801a14740ec881b113a2a6c06c851b102d00160078177001a0014003857105aa00243518077002203f4057804706b6014434086b30102) (ReplayFast.packedGroup 3 0x19400780010aea099a000c04b001e05dc006800500020024262800b016e099c00684c500f6001c001400b801a001400084c5002600244c987b3003201545068a210b361aec03d80038256007401080710a8900060bb800d002a000416a8011120a002400281eb003602bc00f85590cc2197c31b87e30cde1e5441680030d520fb40248585006a080c0d1819f0206079424980170e4e1a5400586e68007003412080af0a3a10d43e68029112a02cc011800305ba023a00fc00105aa004448280090dea1bdc37e855907da05c200dc9050ab2169c01586610e6a1d9439284750da5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438960 : (runProg 6 (evenMask 217) (s2438960,get4 s2438960 0) p2438960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h56 h58 h59 h64 h84 h122 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u120 := (R (R (R Z4044 u20 20) u56 56) u84 84)
  have good : Claims4 f s2438960 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1475 u89 89),Z2360,Z3593⟩,⟨(R Z526 u67 67),(R Z1635 u128 128),(R u57 Z2505 57),(R (R Z4015 u20 20) u84 84)⟩,⟨(R (R Z840 u89 89) u113 113),Z1848,Z2796,Z4085⟩,⟨(R u57 Z1234 57),(R (R Z2164 u105 105) u122 122),(R u64 Z3172 64),Z4160⟩⟩,⟨⟨(R u71 Z313 71),Z1519,Z2394,Z3719⟩,⟨Z580,Z1705,(R (R Z2592 u113 113) u122 122),(R (R Z4033 u20 20) u84 84)⟩,⟨Z916,(R u70 Z1940 70),(R u120 Z2839 120),Z4103⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2219 u105 105) u123 123),(R u64 Z3270 64),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z434,Z1545,Z2425,Z3784⟩,⟨(R u70 Z674 70),(R Z1744 u66 66),Z2655,Z4050⟩,⟨(R u6 Z1063 6),(R u71 Z1997 71),(R (R u120 Z2906 120) u128 128),Z4122⟩,⟨(R (R Z1374 u89 89) u123 123),Z2263,Z3335,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z480,Z1581,Z2474,Z3859⟩,⟨Z769,(R Z1795 u67 67),(R Z2749 u113 113),Z4067⟩,⟨(R u71 Z1148 71),(R u57 Z2070 57),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4140⟩,⟨Z1408,(R Z2324 u105 105),Z3433,Z1408⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1486,Z2367,Z3627⟩,⟨Z556,(R Z1639 u128 128),Z2548,Z4019⟩,⟨(R (R Z866 u2 2) u20 20),Z1860,Z2817,Z4090⟩,⟨Z1275,(R Z2169 u122 122),(R u125 Z3194 125),Z4167⟩⟩,⟨⟨(R u1 Z379 1),Z1525,Z2401,Z3733⟩,⟨Z599,Z1720,(R Z2616 u59 59),(R (R Z4037 u20 20) u84 84)⟩,⟨Z942,(R u70 Z1949 70),Z2850,Z4107⟩,⟨(R Z1344 u59 59),Z2251,(R u64 Z3277 64),(R Z1344 u59 59)⟩⟩,⟨⟨Z451,Z1550,Z2431,Z3791⟩,⟨(R u7 Z697 7),Z1751,Z2676,Z4054⟩,⟨(R u70 Z1097 70),(R u71 Z2004 71),(R (R u120 Z2910 120) u128 128),Z4126⟩,⟨Z1379,Z2267,Z3351,Z1379⟩⟩,⟨⟨Z503,Z1586,Z2483,Z3866⟩,⟨Z777,Z1802,Z2761,Z4071⟩,⟨(R u71 Z1155 71),(R u57 Z2078 57),(R u125 (R u121 Z3132 121) 125),Z4145⟩,⟨Z1417,Z2333,Z3517,Z1417⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1494,Z2372,Z3707⟩,⟨Z565,(R u65 Z1673 65),(R Z2565 u58 58),Z4023⟩,⟨Z880,Z1880,Z2824,Z4094⟩,⟨(R Z1293 u58 58),(R (R Z2193 u44 44) u59 59),(R (R Z3237 u59 59) u61 61),(R Z1293 u58 58)⟩⟩,⟨⟨(R u65 Z405 65),Z1530,Z2412,Z3763⟩,⟨Z633,Z1727,(R (R Z2641 u113 113) u123 123),(R (R Z4041 u20 20) u84 84)⟩,⟨Z1013,Z1958,(R u120 Z2889 120),Z4113⟩,⟨(R Z1348 u59 59),Z2255,Z3317,(R Z1348 u59 59)⟩⟩,⟨⟨Z460,Z1565,Z2435,Z3833⟩,⟨(R u71 Z721 71),Z1775,(R u120 Z2684 120),Z4058⟩,⟨(R u70 Z1103 70),(R u120 Z2043 120),(R u57 Z2928 57),Z4131⟩,⟨Z1387,Z2276,Z3380,Z1387⟩⟩,⟨⟨Z512,Z1616,(R Z2487 u128 128),Z3875⟩,⟨(R Z787 u72 72),Z1827,(R u120 Z2780 120),Z4076⟩,⟨(R (R Z1210 u72 72) u84 84),Z2117,(R u125 (R u121 Z3142 121) 125),Z4150⟩,⟨(R Z1426 u84 84),Z2337,Z3570,(R Z1426 u84 84)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1511,Z2383,Z3713⟩,⟨Z576,Z1695,Z2583,Z4027⟩,⟨(R (R Z895 u66 66) u84 84),Z1905,(R u120 Z2835 120),Z4099⟩,⟨Z1309,Z2203,(R (R Z3262 u123 123) u128 128),Z1309⟩⟩,⟨⟨Z425,Z1535,Z2416,Z3778⟩,⟨(R u70 Z667 70),Z1736,(R (R Z2646 u113 113) u123 123),(R (R Z4046 u20 20) u84 84)⟩,⟨Z1031,(R u71 Z1988 71),(R u120 Z2897 120),Z4117⟩,⟨Z1365,Z2259,Z3321,Z1365⟩⟩,⟨⟨(R Z469 u66 66),Z1570,Z2466,Z3840⟩,⟨(R u71 Z730 71),Z1784,Z2700,Z4063⟩,⟨(R u7 Z1129 7),(R u120 Z2051 120),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4135⟩,⟨Z1402,(R Z2297 u61 61),Z3390,Z1402⟩⟩,⟨⟨(R Z521 u67 67),Z1624,(R u57 Z2497 57),Z3881⟩,⟨(R u1 Z811 1),Z1837,(R u120 Z2791 120),Z4080⟩,⟨(R u57 Z1226 57),Z2154,(R u125 (R u121 Z3149 121) 125),Z4155⟩,⟨Z1439,Z2353,Z3578,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1481,Z2361,Z3596⟩,⟨Z527,(R Z1636 u128 128),(R u57 Z2506 57),Z4016⟩,⟨Z845,Z1850,Z2797,Z4087⟩,⟨(R u57 Z1235 57),(R (R Z2166 u105 105) u122 122),(R u64 Z3174 64),Z4161⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1520,Z2395,Z3721⟩,⟨Z586,Z1707,Z2594,(R (R Z4034 u20 20) u84 84)⟩,⟨Z935,(R u70 Z1941 70),(R u120 Z2840 120),Z4104⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2220 u105 105) u123 123),(R u64 Z3271 64),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z437,Z1546,Z2427,Z3786⟩,⟨(R u70 Z676 70),(R Z1745 u66 66),Z2661,Z4051⟩,⟨(R u6 Z1076 6),(R u71 Z2000 71),(R (R u120 Z2907 120) u128 128),Z4123⟩,⟨Z1375,Z2264,Z3337,Z1375⟩⟩,⟨⟨Z484,Z1582,Z2476,Z3861⟩,⟨Z771,(R Z1796 u67 67),Z2753,Z4068⟩,⟨(R u71 Z1150 71),(R u57 Z2072 57),(R (R Z3102 u122 122) u123 123),Z4141⟩,⟨Z1411,Z2329,Z3437,Z1411⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z1487,Z2368,Z3629⟩,⟨Z557,Z1640,Z2557,Z4020⟩,⟨(R (R Z868 u2 2) u20 20),Z1866,Z2818,Z4091⟩,⟨Z1283,Z2170,(R (R Z3210 u122 122) u128 128),Z1283⟩⟩,⟨⟨Z391,Z1526,Z2409,Z3735⟩,⟨Z607,Z1722,(R Z2618 u59 59),(R (R Z4038 u20 20) u84 84)⟩,⟨(R (R Z945 u67 67) u84 84),(R u70 Z1950 70),Z2858,Z4108⟩,⟨(R Z1345 u59 59),Z2252,(R u64 Z3280 64),(R Z1345 u59 59)⟩⟩,⟨⟨Z453,Z1553,Z2432,Z3803⟩,⟨(R u71 Z714 71),Z1754,(R u120 Z2678 120),Z4055⟩,⟨(R u70 Z1099 70),Z2005,(R (R u120 Z2911 120) u128 128),Z4127⟩,⟨Z1381,Z2268,Z3372,Z1381⟩⟩,⟨⟨Z506,Z1587,(R Z2484 u128 128),Z3868⟩,⟨Z781,Z1803,Z2762,Z4072⟩,⟨(R u71 Z1156 71),(R u57 Z2080 57),(R u125 (R u121 Z3136 121) 125),Z4146⟩,⟨Z1420,Z2334,Z3563,Z1420⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1508,Z2377,Z3708⟩,⟨Z566,(R u65 Z1679 65),(R Z2567 u58 58),Z4024⟩,⟨Z889,Z1886,(R Z2830 u56 56),Z4095⟩,⟨(R Z1294 u58 58),(R (R Z2194 u44 44) u59 59),(R u125 Z3251 125),(R Z1294 u58 58)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1531,Z2413,Z3774⟩,⟨(R u6 Z642 6),Z1730,(R (R Z2642 u113 113) u123 123),(R (R Z4042 u20 20) u84 84)⟩,⟨Z1019,(R u7 Z1974 7),(R u120 Z2891 120),Z4114⟩,⟨Z1353,Z2256,Z3318,Z1353⟩⟩,⟨⟨Z463,Z1566,(R u64 Z2438 64),Z3835⟩,⟨(R u71 Z723 71),Z1777,(R u120 Z2685 120),Z4060⟩,⟨Z1105,(R u120 Z2045 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4132⟩,⟨Z1388,Z2280,Z3382,Z1388⟩⟩,⟨⟨Z513,Z1618,(R u57 Z2490 57),Z3876⟩,⟨(R u1 Z795 1),Z1828,(R u120 Z2782 120),Z4077⟩,⟨(R u57 Z1220 57),(R (R Z2138 u44 44) u58 58),(R u125 (R u121 Z3143 121) 125),Z4151⟩,⟨(R Z1427 u84 84),Z2341,Z3572,(R Z1427 u84 84)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1512,Z2385,Z3715⟩,⟨Z577,Z1696,(R (R Z2588 u113 113) u122 122),Z4030⟩,⟨(R (R Z897 u66 66) u84 84),(R u6 Z1923 6),(R u120 Z2836 120),Z4100⟩,⟨Z1312,Z2205,(R u64 Z3265 64),Z1312⟩⟩,⟨⟨Z428,Z1538,Z2418,Z3780⟩,⟨(R u70 Z668 70),(R Z1741 u66 66),Z2647,(R (R Z4047 u20 20) u84 84)⟩,⟨(R Z1053 u69 69),(R u71 Z1991 71),(R u120 Z2898 120),Z4118⟩,⟨(R (R Z1370 u89 89) u123 123),Z2260,Z3327,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R Z472 u66 66),Z1572,Z2468,Z3841⟩,⟨(R u71 Z732 71),Z1786,Z2712,Z4064⟩,⟨(R u71 Z1142 71),(R u120 Z2054 120),Z3098,Z4137⟩,⟨Z1404,(R Z2299 u61 61),Z3408,Z1404⟩⟩,⟨⟨(R Z522 u67 67),Z1625,(R u57 Z2499 57),Z3882⟩,⟨(R u65 Z821 65),Z1839,(R u120 Z2792 120),Z4082⟩,⟨(R u57 Z1229 57),Z2156,(R u125 (R u121 Z3150 121) 125),Z4156⟩,⟨(R Z1450 u61 61),Z2356,Z3579,(R Z1450 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1482,Z2362,Z3613⟩,⟨(R Z551 u44 44),(R Z1637 u128 128),Z2511,Z4017⟩,⟨Z854,Z1851,Z2804,Z4088⟩,⟨Z1269,(R (R Z2167 u105 105) u122 122),(R (R Z3183 u58 58) u61 61),Z4165⟩⟩,⟨⟨(R u1 Z370 1),Z1522,Z2396,Z3722⟩,⟨Z590,Z1710,Z2607,(R (R Z4035 u20 20) u84 84)⟩,⟨Z937,(R u70 Z1944 70),(R u120 Z2841 120),Z4105⟩,⟨Z1322,(R (R Z2222 u105 105) u123 123),(R u64 Z3274 64),Z1322⟩⟩,⟨⟨Z440,Z1547,Z2429,Z3787⟩,⟨(R u70 Z677 70),Z1746,(R u120 Z2674 120),Z4052⟩,⟨(R u70 Z1089 70),(R u71 Z2002 71),(R u120 Z2908 120),Z4124⟩,⟨Z1376,Z2265,Z3339,Z1376⟩⟩,⟨⟨Z490,Z1583,Z2479,Z3862⟩,⟨Z772,(R Z1798 u67 67),Z2758,Z4069⟩,⟨(R u71 Z1152 71),(R u57 Z2074 57),(R (R Z3103 u123 123) u128 128),Z4142⟩,⟨Z1413,Z2330,Z3488,Z1413⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1488,Z2369,Z3641⟩,⟨Z560,Z1661,(R Z2562 u58 58),Z4021⟩,⟨Z876,Z1869,Z2819,Z4092⟩,⟨(R Z1291 u58 58),Z2185,Z3211,(R Z1291 u58 58)⟩⟩,⟨⟨(R u65 Z396 65),Z1528,Z2410,Z3737⟩,⟨Z609,Z1724,Z2627,(R (R Z4039 u20 20) u84 84)⟩,⟨(R (R Z947 u67 67) u84 84),(R u70 Z1951 70),(R u120 Z2886 120),Z4111⟩,⟨(R Z1346 u59 59),Z2253,(R u64 Z3283 64),(R Z1346 u59 59)⟩⟩,⟨⟨Z457,Z1563,Z2433,Z3825⟩,⟨(R u71 Z717 71),Z1760,(R u120 Z2679 120),Z4056⟩,⟨(R u70 Z1100 70),Z2011,(R u57 Z2926 57),Z4129⟩,⟨Z1382,Z2269,Z3373,Z1382⟩⟩,⟨⟨Z507,Z1614,(R Z2485 u128 128),Z3873⟩,⟨Z784,(R Z1820 u44 44),Z2770,Z4074⟩,⟨(R u120 Z1198 120),(R u57 Z2081 57),(R u125 (R u121 Z3137 121) 125),Z4147⟩,⟨(R Z1422 u84 84),Z2335,Z3564,(R Z1422 u84 84)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1509,Z2380,Z3710⟩,⟨Z570,(R (R Z1687 u105 105) u113 113),Z2579,Z4025⟩,⟨(R (R Z892 u66 66) u84 84),(R Z1901 u69 69),(R u120 Z2833 120),Z4096⟩,⟨Z1306,(R (R Z2195 u44 44) u59 59),(R u125 Z3252 125),Z1306⟩⟩,⟨⟨Z421,Z1532,Z2414,Z3775⟩,⟨(R u70 Z661 70),Z1731,(R Z2643 u113 113),(R (R Z4043 u20 20) u84 84)⟩,⟨Z1022,(R u7 Z1976 7),(R u120 Z2892 120),Z4115⟩,⟨Z1354,Z2257,Z3319,Z1354⟩⟩,⟨⟨Z466,Z1567,Z2463,Z3837⟩,⟨(R u71 Z726 71),Z1778,(R u120 Z2690 120),Z4061⟩,⟨(R u7 Z1124 7),Z2048,Z3052,Z4133⟩,⟨Z1391,Z2281,Z3384,Z1391⟩⟩,⟨⟨Z516,Z1619,(R u57 Z2493 57),Z3877⟩,⟨(R u1 Z798 1),Z1830,(R u120 Z2783 120),Z4078⟩,⟨(R u57 Z1223 57),(R (R Z2140 u44 44) u58 58),(R u125 (R u121 Z3144 121) 125),Z4152⟩,⟨Z1428,Z2346,Z3574,Z1428⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1513,Z2388,Z3716⟩,⟨Z578,Z1701,(R (R Z2589 u113 113) u122 122),Z4031⟩,⟨Z898,(R u70 Z1935 70),(R u120 Z2837 120),Z4101⟩,⟨(R (R Z1317 u89 89) u122 122),Z2214,(R u64 Z3267 64),(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z431,Z1540,Z2419,Z3782⟩,⟨(R u70 Z670 70),(R Z1742 u66 66),Z2649,Z4048⟩,⟨(R Z1054 u69 69),(R u71 Z1993 71),(R u120 Z2901 120),Z4120⟩,⟨(R (R Z1371 u89 89) u123 123),Z2261,Z3328,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z474,Z1578,Z2470,Z3854⟩,⟨Z735,Z1789,(R Z2721 u61 61),Z4065⟩,⟨(R u71 Z1144 71),(R Z2059 u72 72),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4138⟩,⟨Z1405,(R u125 Z2305 125),Z3410,Z1405⟩⟩,⟨⟨(R Z524 u67 67),Z1627,(R u57 Z2502 57),Z3883⟩,⟨(R u65 Z824 65),Z1846,(R u120 Z2793 120),Z4083⟩,⟨(R u57 Z1231 57),Z2158,(R u125 Z3155 125),Z4157⟩,⟨(R Z1451 u61 61),Z2357,Z3589,(R Z1451 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1485,Z2366,Z3620⟩,⟨Z554,(R Z1638 u128 128),Z2541,Z4018⟩,⟨Z863,Z1852,Z2806,Z4089⟩,⟨Z1274,(R (R Z2168 u105 105) u122 122),(R u125 Z3193 125),Z4166⟩⟩,⟨⟨(R u1 Z373 1),Z1523,Z2399,Z3724⟩,⟨Z596,(R Z1716 u2 2),(R Z2615 u59 59),(R (R Z4036 u20 20) u84 84)⟩,⟨Z939,(R u70 Z1947 70),Z2849,Z4106⟩,⟨Z1336,Z2250,(R u64 Z3276 64),Z1336⟩⟩,⟨⟨(R Z442 u2 2),Z1549,Z2430,Z3789⟩,⟨(R u70 Z679 70),Z1749,Z2675,Z4053⟩,⟨(R u70 Z1095 70),(R u71 Z2003 71),(R (R u120 Z2909 120) u128 128),Z4125⟩,⟨Z1378,Z2266,Z3341,Z1378⟩⟩,⟨⟨Z493,Z1584,(R Z2482 u128 128),Z3863⟩,⟨Z775,Z1799,Z2760,Z4070⟩,⟨(R u71 Z1153 71),(R u57 Z2076 57),(R (R Z3104 u122 122) u128 128),Z4144⟩,⟨Z1414,Z2332,Z3491,Z1414⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z1490,Z2371,Z3658⟩,⟨Z564,(R u65 Z1670 65),(R Z2563 u58 58),Z4022⟩,⟨Z878,Z1879,Z2823,Z4093⟩,⟨(R Z1292 u58 58),(R (R Z2191 u44 44) u59 59),(R u64 Z3219 64),(R Z1292 u58 58)⟩⟩,⟨⟨(R u65 Z399 65),Z1529,Z2411,Z3749⟩,⟨(R Z627 u69 69),Z1725,Z2639,(R (R Z4040 u20 20) u84 84)⟩,⟨(R Z950 u67 67),Z1952,(R u120 Z2888 120),Z4112⟩,⟨(R Z1347 u59 59),Z2254,(R u64 (R Z3290 u56 56) 64),(R Z1347 u59 59)⟩⟩,⟨⟨Z459,Z1564,Z2434,Z3830⟩,⟨(R u71 Z720 71),Z1763,Z2681,Z4057⟩,⟨(R u70 Z1102 70),(R u120 Z2040 120),(R u57 Z2927 57),Z4130⟩,⟨Z1385,Z2271,Z3375,Z1385⟩⟩,⟨⟨Z510,Z1615,(R Z2486 u128 128),Z3874⟩,⟨(R Z786 u72 72),Z1826,Z2771,Z4075⟩,⟨(R u120 Z1204 120),(R u57 Z2083 57),(R u125 (R u121 Z3138 121) 125),Z4148⟩,⟨(R Z1425 u84 84),Z2336,Z3569,(R Z1425 u84 84)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1510,Z2382,Z3712⟩,⟨Z574,Z1693,Z2580,Z4026⟩,⟨(R (R Z894 u66 66) u84 84),(R Z1903 u69 69),(R u120 Z2834 120),Z4097⟩,⟨Z1307,Z2201,(R u125 Z3253 125),Z1307⟩⟩,⟨⟨Z424,Z1534,Z2415,Z3776⟩,⟨(R u70 Z664 70),Z1733,(R (R Z2644 u113 113) u123 123),(R (R Z4045 u20 20) u84 84)⟩,⟨(R Z1027 u5 5),(R u7 Z1978 7),(R u120 Z2895 120),Z4116⟩,⟨Z1356,Z2258,Z3320,Z1356⟩⟩,⟨⟨(R Z468 u66 66),Z1569,Z2465,Z3839⟩,⟨(R u71 Z729 71),Z1780,(R Z2697 u84 84),Z4062⟩,⟨(R u7 Z1127 7),(R u120 Z2049 120),(R u64 Z3070 64),Z4134⟩,⟨Z1394,Z2283,Z3385,Z1394⟩⟩,⟨⟨Z519,Z1621,(R u57 Z2496 57),Z3880⟩,⟨(R u1 Z804 1),Z1836,(R u120 Z2790 120),Z4079⟩,⟨(R u57 Z1225 57),(R (R Z2141 u44 44) u58 58),(R u125 (R u121 Z3148 121) 125),Z4153⟩,⟨Z1434,Z2348,Z3575,Z1434⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1518,Z2393,Z3718⟩,⟨Z579,Z1704,(R (R Z2591 u113 113) u122 122),(R (R Z4032 u20 20) u84 84)⟩,⟨Z913,(R u70 Z1938 70),(R u120 Z2838 120),Z4102⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2217 u105 105) u123 123),(R u64 Z3268 64),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z433,Z1541,Z2421,Z3783⟩,⟨(R u70 Z673 70),(R Z1743 u66 66),Z2650,Z4049⟩,⟨(R Z1056 u69 69),(R u71 Z1994 71),(R u120 Z2904 120),Z4121⟩,⟨(R (R Z1372 u89 89) u123 123),Z2262,Z3331,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z478,Z1579,Z2472,Z3858⟩,⟨Z768,(R Z1794 u67 67),(R Z2726 u61 61),Z4066⟩,⟨(R u71 Z1146 71),(R u57 Z2067 57),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4139⟩,⟨Z1407,(R u125 Z2318 125),Z3412,Z1407⟩⟩,⟨⟨(R Z525 u67 67),Z1630,(R u57 Z2503 57),Z3888⟩,⟨(R u65 Z830 65),Z1847,(R u120 Z2794 120),Z4084⟩,⟨(R u57 Z1232 57),Z2161,Z3158,Z4159⟩,⟨(R Z1453 u61 61),Z2359,Z3591,(R Z1453 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438960 ok2438960)
