import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2439461 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 103916399665309) (lf 1062977070777794724) (lf 119858981978166)) (node (lf 102814874558611) (lf 55530505183301) (lf 132507057873101) (lf 131956697071716)) (node (lf 100067236438178) (lf 8707854109071898132676) (lf 958547) (lf 100067236438178)) (node (lf 4353710855362368126998) (lf 68725718605853) (lf 70927023841345) (lf 4353710855362368126998))) (node (node (lf 1695919) (lf 35738356244511) (lf 7047274597) (lf 136351925076026)) (node (lf 14832345237) (lf 118211393167559) (lf 69826572574823) (lf 138555109113976)) (node (lf 11879686309) (lf 1712209) (lf 8523800663) (lf 11879686309)) (node (lf 31339772813337) (lf 12913148743045081579550) (lf 3244303) (lf 31339772813337))) (node (node (lf 1237015) (lf 140200686117023) (lf 8121032777) (lf 119860189937736)) (node (lf 1318945) (lf 114912455614661) (lf 140203907735783) (lf 1318945)) (node (lf 16040452267) (lf 4353854988144777773078) (lf 136904768684216) (lf 16040452267)) (node (lf 106115288719541) (lf 14967087265) (lf 100065759117336) (lf 106115288719541))) (node (node (lf 1253401) (lf 106115691389089) (lf 1925227) (lf 2080894)) (node (lf 3557138469) (lf 981897982156300482) (lf 70926084186161) (lf 3557138469)) (node (lf 3959873587) (lf 14564384921) (lf 576529479565541436) (lf 3959873587)) (node (lf 12819341499) (lf 7181492323) (lf 109963242962996) (lf 12819341499)))) (node (node (node (lf 13020446866) (lf 139101174472885) (lf 4353900032388126785574) (lf 131953610063926)) (node (lf 981886983952629915) (lf 125907840344261) (lf 139104396091621) (lf 128658296356966)) (node (lf 468405150793646116) (lf 7449862223) (lf 531488534281470002) (lf 468405150793646116)) (node (lf 105015777091751) (lf 14832853149) (lf 70926889590897) (lf 105015777091751))) (node (node (lf 10403111059) (lf 69823350956063) (lf 66527500755017) (lf 1572928)) (node (lf 6375858207) (lf 127007486173379) (lf 69826572574767) (lf 6375858207)) (node (lf 15906218149) (lf 14027448525) (lf 7986667575) (lf 15906218149)) (node (lf 66524816023607) (lf 14967070879) (lf 3211569) (lf 66524816023607))) (node (node (lf 118207768879251) (lf 140200551833759) (lf 136905372803303) (lf 131954818023496)) (node (lf 12953329823) (lf 128107132035269) (lf 140203907735727) (lf 12953329823)) (node (lf 8781505959783715651750) (lf 122060287959238) (lf 2072795) (lf 8781505959783715651750)) (node (lf 136902151184567) (lf 14832836817) (lf 1245208) (lf 136902151184567))) (node (node (lf 119309428007061) (lf 106115557105825) (lf 1941613) (lf 131955757547606)) (node (lf 125906229436579) (lf 5436448837) (lf 132507192107185) (lf 125906229436579)) (node (lf 4279896855820162596884) (lf 16711885001) (lf 2089087) (lf 4279896855820162596884)) (node (lf 68723839311931) (lf 4280131071041755430948) (lf 125356405981236) (lf 68723839311931)))) (node (node (node (lf 147339658756124) (lf 139100905971869) (lf 130857454854310) (lf 105565599039546)) (node (lf 10805813403) (lf 125358017413317) (lf 139104396091565) (lf 139653412798566)) (node (lf 10994520702001000833058) (lf 16040730831) (lf 8389566565) (lf 10994520702001000833058)) (node (lf 104465954168998) (lf 1826911) (lf 3219847) (lf 104465954168998))) (node (node (lf 29139004497941) (lf 106115691405495) (lf 62129454227529) (lf 126456722931776)) (node (lf 12819112095) (lf 1035941177416278210) (lf 69826438324271) (lf 12819112095)) (node (lf 7449485359) (lf 16174948557) (lf 4722911483303528431672) (lf 7449485359)) (node (lf 66524816023605) (lf 17114587343) (lf 3318163) (lf 66524816023605))) (node (node (lf 100615985488019) (lf 9371810785588751483038) (lf 132506789388489) (lf 1753174)) (node (lf 12953329817) (lf 7969930299079227113608) (lf 140203773452495) (lf 12953329817)) (node (lf 11216124835161333678124) (lf 122060220711062) (lf 2089147) (lf 11216124835161333678124)) (node (lf 136901614280857) (lf 122060556402896) (lf 128653061865496) (lf 136901614280857))) (node (node (lf 7969822190145161576596) (lf 869299194305052832) (lf 68726792478797) (lf 125358956118106)) (node (lf 1368103) (lf 14832738507) (lf 1085498367919587536) (lf 1368103)) (node (lf 103915996881045) (lf 1794139) (lf 4722938504900890050622) (lf 103915996881045)) (node (lf 68723570860077) (lf 130307766132933) (lf 136351522422836) (lf 68723570860077)))) (node (node (node (lf 13691617436) (lf 9298010295745849426076) (lf 1908841) (lf 125356808634426)) (node (lf 10805813397) (lf 56630687948871) (lf 9298226494919463764140) (lf 139653681234026)) (node (lf 1053944578930204834) (lf 14966972615) (lf 8121147495) (lf 1053944578930204834)) (node (lf 104465886920854) (lf 69825364451407) (lf 3195149) (lf 104465886920854))) (node (node (lf 99516339658901) (lf 106115691372719) (lf 7047258185) (lf 138551351017536)) (node (lf 12819095703) (lf 44535120453701) (lf 132507192090855) (lf 12819095703)) (node (lf 12819243183) (lf 5839151171) (lf 136904835801273) (lf 12819243183)) (node (lf 4362543129) (lf 140202699579599) (lf 3252619) (lf 4362543129))) (node (node (lf 963857191877664914) (lf 4722659250934311747632) (lf 1080992019110461640) (lf 1917034)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 8855513644349823500462) (lf 11476983971)) (node (lf 131953275027628) (lf 66526426882073) (lf 1144052859522465978) (lf 131953275027628)) (node (lf 1116998273120780440) (lf 122060287901856) (lf 139648178307096) (lf 1116998273120780440))) (node (node (lf 50031738740763) (lf 13624713411) (lf 68727060930605) (lf 136354072559706)) (node (lf 100617059360931) (lf 15906513101) (lf 1085498367650955440) (lf 100617059360931)) (node (lf 103366241058964) (lf 14967070875) (lf 17114587327) (lf 103366241058964)) (node (lf 106115557187765) (lf 129757943210180) (lf 105565330604086) (lf 106115557187765))))) (node (node (node (node (lf 1335443) (lf 139100906021045) (lf 1892455) (lf 125356540198966)) (node (lf 120407060603027) (lf 112713432342723) (lf 132507057873069) (lf 136354743648356)) (node (lf 126455515504802) (lf 1695823) (lf 974947) (lf 126455515504802)) (node (lf 4353683833214512447510) (lf 1567303803656044572) (lf 70927023808625) (lf 4353683833214512447510))) (node (node (lf 13825851550) (lf 69823350956091) (lf 66528037642343) (lf 138550948364346)) (node (lf 14832607389) (lf 127007486189767) (lf 62129856897103) (lf 139654620758136)) (node (lf 12685025453) (lf 1513254010252525640) (lf 8523800631) (lf 12685025453)) (node (lf 66524279136309) (lf 14967070935) (lf 3293455) (lf 66524279136309))) (node (node (lf 47830836387863) (lf 105015911309471) (lf 132506789404901) (lf 125357748158536)) (node (lf 35736342749209) (lf 128106595147973) (lf 132507192058063) (lf 35736342749209)) (node (lf 12819226791) (lf 4353827965996922093590) (lf 136904768684216) (lf 12819226791)) (node (lf 101717107974297) (lf 14967054545) (lf 102264782405656) (lf 101717107974297))) (node (node (lf 18143619768341) (lf 106115691323553) (lf 495455339820105802) (lf 125358687682646)) (node (lf 6778363941) (lf 1053955576194228418) (lf 4722875450107926216784) (lf 6778363941)) (node (lf 1482805) (lf 136903762043081) (lf 563013732344234044) (lf 1482805)) (node (lf 855787295844155546) (lf 6913024035) (lf 1474612) (lf 855787295844155546)))) (node (node (node (lf 4899151881) (lf 139101174472877) (lf 131407277777063) (lf 136351656640566)) (node (lf 6241361947) (lf 112163609419970) (lf 132507057823949) (lf 131956831289446)) (node (lf 468405150122541064) (lf 14027448523) (lf 8389599349) (lf 468405150122541064)) (node (lf 105015777091735) (lf 16980353229) (lf 70926889590849) (lf 105015777091735))) (node (node (lf 84672462880915) (lf 69823216705591) (lf 8121032807) (lf 117660629778496)) (node (lf 3468267126628559306774) (lf 127008023044291) (lf 69826438324327) (lf 3468267126628559306774)) (node (lf 15906349229) (lf 14027448521) (lf 2039929) (lf 15906349229)) (node (lf 3825655833) (lf 14967038159) (lf 3178833) (lf 3825655833))) (node (node (lf 100615985504407) (lf 7084410014100092207262) (lf 132506789404873) (lf 136352864600136)) (node (lf 106113677893785) (lf 128107668906181) (lf 140203773485287) (lf 106113677893785)) (node (lf 1450033) (lf 122060287959190) (lf 2072763) (lf 1450033)) (node (lf 136901614297241) (lf 14832836769) (lf 117657945423896) (lf 136901614297241))) (node (node (lf 119309428072601) (lf 7121298999747529801888) (lf 62129722712165) (lf 136353804124246)) (node (lf 125906229502117) (lf 6241755205) (lf 132507192074449) (lf 125906229502117)) (node (lf 103916265447589) (lf 14564270233) (lf 576530579211534430) (lf 103916265447589)) (node (lf 33539064504365) (lf 3984965149814424109092) (lf 126455917625396) (lf 33539064504365)))) (node (node (node (lf 1417373) (lf 9298023808194401697964) (lf 127558852591782) (lf 109963645616186)) (node (lf 10537361557) (lf 1630279) (lf 139104127590605) (lf 131957099724906)) (node (lf 837765199746654370) (lf 13893198023) (lf 8389566517) (lf 837765199746654370)) (node (lf 104465954168982) (lf 52232909938767) (lf 3227907) (lf 104465954168982))) (node (node (lf 86321931657363) (lf 106115691405487) (lf 7584161893) (lf 128655746220096)) (node (lf 14966595743) (lf 1035945575462789314) (lf 69826438291535) (lf 14966595743)) (node (lf 4228243495) (lf 16174948553) (lf 4464643554372395663416) (lf 4228243495)) (node (lf 3825639449) (lf 17114587295) (lf 3342687) (lf 3825639449))) (node (node (lf 118209782145171) (lf 9371806279240076607646) (lf 136904835899593) (lf 1785946)) (node (lf 864779649745649816) (lf 8560226109437932765320) (lf 140203773452463) (lf 864779649745649816)) (node (lf 132504104607919) (lf 1777753) (lf 1925339) (lf 132504104607919)) (node (lf 136902151184537) (lf 999920078052524192) (lf 131951596797976) (lf 136902151184537))) (node (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 68726792478765) (lf 126458467762266)) (node (lf 6912532515) (lf 15906480331) (lf 1085498367919587504) (lf 6912532515)) (node (lf 103366442524836) (lf 52233044189211) (lf 572022031244836926) (lf 103366442524836)) (node (lf 68723570860061) (lf 130307766132901) (lf 138550545711156) (lf 68723570860061)))) (node (node (node (lf 148439304618014) (lf 9298023808193998979228) (lf 62129454243941) (lf 126456320278586)) (node (lf 12684894365) (lf 113812943986883) (lf 1957999) (lf 136355548954736)) (node (lf 1053944579064422562) (lf 16040714439) (lf 8121147479) (lf 1053944579064422562)) (node (lf 1515577) (lf 69825364451359) (lf 3260685) (lf 1515577))) (node (node (lf 85772108734610) (lf 106115691372703) (lf 66528037642313) (lf 139650862661696)) (node (lf 14966579351) (lf 3837319128084159971396) (lf 140203907735787) (lf 14966579351)) (node (lf 16040468655) (lf 1761367) (lf 16712007896) (lf 16040468655)) (node (lf 8120705081) (lf 140202699579551) (lf 3187075) (lf 8120705081))) (node (node (lf 963870386017198226) (lf 4722659250934311747616) (lf 1117020816129425608) (lf 1966192)) (node (lf 93469629776035) (lf 120410416455883) (lf 9372026984762365821102) (lf 93469629776035)) (node (lf 131954281685164) (lf 66526426767385) (lf 2072701) (lf 131954281685164)) (node (lf 1116998273120764056) (lf 120960776274080) (lf 100067638165556) (lf 1116998273120764056))) (node (node (lf 87421711769747) (lf 13624729795) (lf 68726792429645) (lf 138553095848026)) (node (lf 127005338427555) (lf 14832738501) (lf 1085497268139327664) (lf 127005338427555)) (node (lf 846777897163456660) (lf 999920078253801626) (lf 140203706269886) (lf 846777897163456660)) (node (lf 106115557187757) (lf 129757943210148) (lf 109963377180726) (lf 106115557187757))))) (node (node (node (node (lf 1597587) (lf 106115557138605) (lf 4353927054535982596166) (lf 126456051843126)) (node (lf 102815008776339) (lf 125907571876035) (lf 139104127639781) (lf 138553766936676)) (node (lf 126456052375714) (lf 6376005711) (lf 811091) (lf 126456052375714)) (node (lf 4353710855362368028694) (lf 14832853197) (lf 70927023808577) (lf 4353710855362368028694))) (node (node (lf 10134659219) (lf 69823350956087) (lf 62129454243913) (lf 139650460008506)) (node (lf 4228128799) (lf 127008023060679) (lf 62129856897071) (lf 139654889193596)) (node (lf 15906250925) (lf 1513271052884099148) (lf 7986798679) (lf 15906250925)) (node (lf 4362543159) (lf 14967070927) (lf 3326223) (lf 4362543159))) (node (node (lf 47832447000599) (lf 140200551866551) (lf 136904835916005) (lf 126457259802696)) (node (lf 10805829789) (lf 128107132035271) (lf 132507192058031) (lf 10805829789)) (node (lf 16040452263) (lf 122610110881943) (lf 2089213) (lf 16040452263)) (node (lf 136901614297269) (lf 14967054497) (lf 105563317338136) (lf 136901614297269))) (node (node (lf 3246879176145877778440) (lf 106115557171377) (lf 495455339820105770) (lf 126458199326806)) (node (lf 6778429477) (lf 1053962173398212802) (lf 4722875450107926216752) (lf 6778429477)) (node (lf 4279914871868140961828) (lf 119311441666201) (lf 16980353213) (lf 4279914871868140961828)) (node (lf 1548349) (lf 1876069) (lf 117659824472116) (lf 1548349)))) (node (node (node (lf 1245321) (lf 139101174472861) (lf 131407143297191) (lf 138550679928886)) (node (lf 6241361941) (lf 125357748953282) (lf 132507057823917) (lf 136354877866086)) (node (lf 468405150793646088) (lf 14027448519) (lf 8121131109) (lf 468405150793646088)) (node (lf 101717107859607) (lf 16980353181) (lf 70926889525313) (lf 101717107859607))) (node (node (lf 1220629) (lf 69823216705583) (lf 7047274569) (lf 119859653066816)) (node (lf 10805829787) (lf 127008023109831) (lf 61030076833839) (lf 10805829787)) (node (lf 8707709976289488486564) (lf 16174948559) (lf 4722911483303528562776) (lf 8707709976289488486564)) (node (lf 8120639543) (lf 17114587351) (lf 3342673) (lf 8120639543))) (node (node (lf 118208171548823) (lf 9371810785588751548590) (lf 136904835915977) (lf 138551887888456)) (node (lf 10805813401) (lf 128106595131529) (lf 131407411994799) (lf 10805813401)) (node (lf 4362477615) (lf 118761685827734) (lf 2089195) (lf 4362477615)) (node (lf 106115288703129) (lf 14832771233) (lf 125354526933016) (lf 106115288703129))) (node (node (lf 6789122479188201341064) (lf 869299194305118384) (lf 68727060930667) (lf 138552827412566)) (node (lf 98967590576290) (lf 7315628109) (lf 132507057856689) (lf 98967590576290)) (node (lf 103916265447573) (lf 16711884953) (lf 576530579211534398) (lf 103916265447573)) (node (lf 33539064504349) (lf 4280113054993776934948) (lf 128654940913716) (lf 33539064504349)))) (node (node (node (lf 1679517) (lf 9298023808194401697948) (lf 1071984270166769830) (lf 1523770)) (node (lf 12684861595) (lf 47833655337027) (lf 139104127590573) (lf 136355146301546)) (node (lf 1053937981860438178) (lf 14966972619) (lf 7852564533) (lf 1053937981860438178)) (node (lf 101167352037526) (lf 69825364451415) (lf 3350935) (lf 101167352037526))) (node (node (lf 99516071190675) (lf 106115691405471) (lf 66527500738633) (lf 131954281152576)) (node (lf 10671579287) (lf 1035945575865442498) (lf 69826438291503) (lf 10671579287)) (node (lf 11879702699) (lf 1080978823360118984) (lf 4722911483302723125304) (lf 11879702699)) (node (lf 8120639541) (lf 122610245099727) (lf 3285391) (lf 8120639541))) (node (node (lf 118209782210711) (lf 1581121) (lf 136905372803273) (lf 1867876)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 9372026984762366017742) (lf 11208532131)) (node (lf 132504104607917) (lf 66526426882121) (lf 1925307) (lf 132504104607917)) (node (lf 864792845495992472) (lf 122060556402848) (lf 136349643374616) (lf 864792845495992472))) (node (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 68727060930661) (lf 128657491050586)) (node (lf 6912598055) (lf 14027432133) (lf 8892402629997261095088) (lf 6912598055)) (node (lf 103366442524820) (lf 14967087323) (lf 17114718431) (lf 103366442524820)) (node (lf 68723839311925) (lf 128108474179749) (lf 139650057355316) (lf 68723839311925)))) (node (node (node (lf 1433759) (lf 1564735) (lf 66527500755045) (lf 128655343566906)) (node (lf 14832378013) (lf 118210990497987) (lf 62129856929895) (lf 138554572243056)) (node (lf 4094009387) (lf 16040845519) (lf 8121147447) (lf 4094009387)) (node (lf 35737953558581) (lf 69825364418639) (lf 3162383) (lf 35737953558581))) (node (node (lf 98966516703378) (lf 140200686117047) (lf 8121098345) (lf 1638472)) (node (lf 14966841503) (lf 3837319124235667931144) (lf 132507192090831) (lf 14966841503)) (node (lf 11745452199) (lf 52232775721031) (lf 16712007864) (lf 11745452199)) (node (lf 66524816023577) (lf 9371950412022486253726) (lf 3219847) (lf 66524816023577))) (node (node (lf 963870386419859607) (lf 106115691421881) (lf 1117024664621465800) (lf 2031736)) (node (lf 1351717) (lf 120410282221763) (lf 9372022478413690945710) (lf 1351717)) (node (lf 3691421747) (lf 14564384969) (lf 576529479565672540) (lf 3691421747)) (node (lf 1531963) (lf 6913040483) (lf 102266661453876) (lf 1531963))) (node (node (lf 102815008792731) (lf 111063963566275) (lf 68726792429613) (lf 126459138850916)) (node (lf 127005875298467) (lf 15906480325) (lf 974965) (lf 127005875298467)) (node (lf 1499191) (lf 1810525) (lf 70927023841401) (lf 1499191)) (node (lf 106115557187741) (lf 127558718357668) (lf 1490998) (lf 106115557187741))))) (node (node (node (node (lf 1597603) (lf 106115557138589) (lf 4353927054535982596134) (lf 128655075131446)) (node (lf 837756402579759250) (lf 125907840311491) (lf 130307900350669) (lf 139653278580836)) (node (lf 3825524773) (lf 6375989319) (lf 679987) (lf 3825524773)) (node (lf 4353710854812276670486) (lf 16980353243) (lf 70927023743041) (lf 4353710854812276670486))) (node (node (lf 10403094675) (lf 69823350956079) (lf 7584161895) (lf 109964048269376)) (node (lf 6375612447) (lf 118211393151171) (lf 69826572574799) (lf 6375612447)) (node (lf 12684992677) (lf 114912858317001) (lf 7986798647) (lf 12684992677)) (node (lf 35737953558553) (lf 17114587355) (lf 3195179) (lf 35737953558553))) (node (node (lf 100615582834835) (lf 140200551833775) (lf 128108608659657) (lf 128656283091016)) (node (lf 10805829785) (lf 119311039013061) (lf 140203907735759) (lf 10805829785)) (node (lf 16040583343) (lf 122609976533143) (lf 2072811) (lf 16040583343)) (node (lf 106115288719513) (lf 14966988961) (lf 109961363914776) (lf 106115288719513))) (node (node (lf 101715631349911) (lf 106115557171361) (lf 1071986469458493610) (lf 128657222615126)) (node (lf 125905692565667) (lf 6241755211) (lf 132507192107217) (lf 125905692565667)) (node (lf 4279914871868140961812) (lf 136903762043033) (lf 139104060407996) (lf 4279914871868140961812)) (node (lf 35738222026805) (lf 4280131071041755430980) (lf 119858847760436) (lf 35738222026805)))) (node (node (node (lf 1638537) (lf 139100905971885) (lf 130857454854342) (lf 139650191573046)) (node (lf 6241624093) (lf 125358017388738) (lf 139104396091597) (lf 138553901154406)) (node (lf 468405150793629704) (lf 14966989007) (lf 8121131061) (lf 468405150793629704)) (node (lf 105015642742935) (lf 1135028616763637916) (lf 70926621089857) (lf 105015642742935))) (node (node (lf 29138736029715) (lf 69823216705567) (lf 66528037642341) (lf 125357211287616)) (node (lf 10805829783) (lf 963883583378350274) (lf 69826438324303) (lf 10805829783)) (node (lf 3288719399) (lf 14027432137) (lf 4722911483303528562744) (lf 3288719399)) (node (lf 4362543157) (lf 14967038111) (lf 3277149) (lf 4362543157))) (node (node (lf 118209782161559) (lf 9371810785588751548574) (lf 136905372803301) (lf 139651399532616)) (node (lf 12953329821) (lf 8560262142083443769540) (lf 140203773485231) (lf 12953329821)) (node (lf 7583834161) (lf 999917878962077846) (lf 2089179) (lf 7583834161)) (node (lf 136902151184565) (lf 14564335777) (lf 126454038577176) (lf 136902151184565))) (node (node (lf 7969714099905612644488) (lf 869299194305118368) (lf 68726792478821) (lf 139652339056726)) (node (lf 125355869642914) (lf 13758980293) (lf 132506789224625) (lf 125355869642914)) (node (lf 101716973625493) (lf 1117012018962432152) (lf 576530579211403326) (lf 101716973625493)) (node (lf 68723570860085) (lf 4280131071041755185188) (lf 131953475846196) (lf 68723570860085)))) (node (node (node (lf 1679533) (lf 9298023808194401632412) (lf 130857387475110) (lf 117660227125306)) (node (lf 14832345243) (lf 56630687899719) (lf 9298240007368015970476) (lf 138554169589866)) (node (lf 1053944579064430763) (lf 16040714443) (lf 8523817079) (lf 1053944579064430763)) (node (lf 855785096552431766) (lf 52232909938719) (lf 3178765) (lf 855785096552431766))) (node (node (lf 99516339626131) (lf 140200686117051) (lf 8121032805) (lf 136352327729216)) (node (lf 12819095707) (lf 1646665) (lf 110620845065368920025317422) (lf 12819095707)) (node (lf 11879702695) (lf 6107619411) (lf 4722911482203211497528) (lf 11879702695)) (node (lf 66524279119897) (lf 122610245099679) (lf 3309935) (lf 66524279119897))) (node (node (lf 819742003801809042) (lf 2398355985748246003744) (lf 1117024664621465828) (lf 1884262)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 9372026984762366017710) (lf 11476967587)) (node (lf 105564995961004) (lf 48934106505241) (lf 1794235) (lf 105564995961004)) (node (lf 1116994424628740248) (lf 122060556337312) (lf 138548666662936) (lf 1116994424628740248))) (node (node (lf 1269787) (lf 13356277955) (lf 68727060930637) (lf 131956025983066)) (node (lf 6912663591) (lf 14832771277) (lf 1085498367919390896) (lf 6912663591)) (node (lf 101167217803412) (lf 14832853195) (lf 17114718399) (lf 101167217803412)) (node (lf 68723570810909) (lf 130307497435301) (lf 102266795671606) (lf 68723570810909)))) (node (node (node (lf 1695903) (lf 35738356244535) (lf 57731273498697) (lf 131953878499386)) (node (lf 12684861589) (lf 127007083520195) (lf 69826572574827) (lf 139654083887216)) (node (lf 11611234469) (lf 8781650092566125297862) (lf 8523800679) (lf 11611234469)) (node (lf 3825655861) (lf 69825364418591) (lf 3211535) (lf 3825655861))) (node (node (lf 98966516727957) (lf 140200686117039) (lf 7584161865) (lf 117661166649416)) (node (lf 8191210140627843104918) (lf 3837319128084159971336) (lf 132507192090799) (lf 8191210140627843104918)) (node (lf 12819226795) (lf 4353854988144777773126) (lf 16711876792) (lf 12819226795)) (node (lf 8120639513) (lf 14967087313) (lf 98966247473176) (lf 8120639513))) (node (node (lf 963870386419851410) (lf 106115691421873) (lf 1117024664621449416) (lf 2064508)) (node (lf 3557072931) (lf 129206509461699) (lf 1974385) (lf 3557072931)) (node (lf 3959857203) (lf 16711885015) (lf 576529479565672508) (lf 3959857203)) (node (lf 279256166205636634) (lf 7181475939) (lf 105565196386356) (lf 279256166205636634))) (node (node (lf 120407194837147) (lf 1613893) (lf 132507057873125) (lf 128658162139236)) (node (lf 127005875364007) (lf 15906611405) (lf 958563) (lf 127005875364007)) (node (lf 4353710855362368127014) (lf 68725718605901) (lf 70927023841393) (lf 4353710855362368127014)) (node (lf 103916399665325) (lf 129757741613220) (lf 117659958689846) (lf 103916399665325))))))
set_option maxRecDepth 524288 in
private def p2439461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64a42ec015010d1b2e06b86ca90b716fc0e585da90b30394372485782ee05d409380ee90ab057c0d787ba90a7087c0d282588ecb114c2a046f98a4e16f2365c11f01d916f60b0821f034a1b2a071c0e30dc116e628c87648b6b108c37c45a78b1a1af22cdc50b0dc500462da8010800316e400045938b7a169a008c59b002100062c980008d63162435846bd8a221af2018c5130061206628b8818902f14a440b479d8a221e72371c5170dc5209e20d88269017071c40545b78a2616da3e1c4210f851e2621e878890a3073c2d947ed85de1fb2427c337100d2136156841690970f5c1e880d106dd21263288847852e0e5419b87e8908b13cc18884fa90870e542b5484188d2157a41fc3950ca520f6048826e88030a24200459d866e1942241c33107ad120624084830031006e2ce801a8f8b0ec42bd41f7852e1f12018c03103ee059a046c08d02cd0cfe1ca8337067d20de236855e8b5305742948045106d164600885910b5120ee1ac85329073034413948378342060a41ac0450b9120ce250865690630be4168482f88da19623b2c3550ec90b7e23a855e84fb0b7c13e482d866e194a415c33309f120a614483f88e77123439d482787ba147c2508406904b10cc3d9482382c208ac0ef48218d7e15b440fc2230bf1207640e85230a5219ba40ec5ff0a42183a40dc6910a421992127c0fd03310936127801d049920662c1852e902f01141ab8342902b090c36c481383c615540a0811490230e2c1c68018901f02f4128480d82ee05cc04f803a901708ec02581929013153c2ab8624900f149c1f08508900b18740f4863290070f84203480182c21ffe10f817e8ffb058429386ca8ff7149c20247f9889e0e4a3fbc15f02ba17da3fac5150ca91fce19b85088fe30f741ef86888b7714a429b43e981ca0fa22cec5bb0b391fbe0af85088fdb09e417147eb82be05923f4c525067d1f9e22786ee8fcb05743664463893a118a3f1c49b0ad91f8610e81908fbf111420847dd86b614d23edc02906951f66111856c8faf114427d45a18b42006a3eac44307f11f4e11e857a8fa312ac2b547cf845615ba3e6c1ef0ac5042e005810a8f9711a42ae47c983ea144c2b047c7893a1f161f084048f87145407286e08f83039428a81648f7f0d9c3a647bd82ba14223ddc0e502c91ee60a7825887d703941f547b7809e1ed60e380728b6314942d846c98a521b22086c14f02191ece0a784e48f63126c27a47af88de0fa23d6c49f0ad51eae1ef846b07d11ea607e84168f4f03f420947a5895610123d1c16103011e8625584068f3f06fc29a479d88de157a3cdc4490a79019602280648f3314341ef846b085e0f9a2cfc59f00351e5e0ae81808f2b00c40b347938a3214ca361c1b102be079c36145978b2e00423c8c39107ad16de0f785608b630a5c19f45a3847a09ca25bc01b096e168c2d885b68f1f0f7c398c46f07cd085613c82ef051d084e10a801304251bee1988730841b083437d478d85f20bd41fc478b898a03ec2084789887e109c32582a50d191d8615687608f0f0bfc00c838d09311e1617d828a8f070aac3c0840f06a21314261805500451e0600382ab0eff103c3bec413098a04023bdc35f0cc51de617d828e8eeb1dd421f84330c851dde26284f88eeb1a0421c86488ee7108421c86448ee308fc264857a8edf0dac1ec476d841205d23b5c2a3081d1da61d583d08ecf112c2084765885214b23b1c3ab05420d3a3b0c4c3081d1d7e20c852e8ebb126c2b5475b886e14ba3acc2250ad91d5e21e852e8eab074429e4753844a05fa3a5c5230e951d4614b84088e9f07442a0474d83a214fa3a5c2250add1d261ca8747844615ba3a2c29708091d0e15282d68b6707e40b945a58b66165600d85950b491b9628986e48e83066c29f473f84ee0ac2259c51f09651cf60e285408e77122c00c4739885614ba39bc5170add12ce259856a8e6b12842b5473383ea096a398c48b09f51c7e247871e8e5f08f438143ef87ba10121f5c3eb09fe0fba396c23103251cae0a7810e8e530a9420747278286008a392c1c50a7d1c8e0e7853e8e430e8c1a5471f8922006238ec4a10ad91c6e0b0817e8e3315bc184856c8e2f142c29847158a1e14c2253c4a70ad51c4e10481c104dd1c461ca856e8e1f07140c9470d83d21582385c49500311c2606b81148e0f0aac1a8470587220d2a381c1c103251c061d6834a8dff0edc1a846fd872215ca37dc20b00311be62c185348def143429946f5839214f2379c1c90a7d1bc6222853a8ddf073c29e439386be14ea14cc525066e0e4c14c833e8ddb07140ca46eb86be1ba6224853a8dcf143c29946e582be07bc0b246e38afa14ba370c3dd07d11b7e1b6853e8dbb0ff41fd82fd091a006236dc3fd07f60bf414546d986361b5236bc5170ad91b560a380228da703dc20346d188d60f9a367c1a90a5d1b3602281808d9703dc0bf46c9808a0d02363c0ed07fd167e2cf8599802216462c885988d8b127420346c38a1e0592360c4230a591afe291822b0ad91af623a86bb83ea157a35cc2a506911ade29284048d6b167c00d453782c2142229ac53709fa14d2359c04f06991ac6286842f0a5d1abe0d681bb0bf11ab632b84230cb51aae35586830d1a106c34d46ab8d5619f421186808d571074217868a8d5314b4353c50d0ca9) (ReplayFast.packedGroup 6 0x18f2030c061001a07bc00885b70abe0df4234875e9157004419981ef0b6e157c1be846907b60344006875e83db129c0f648758baa1734394c1b5119107b61118629006207bc111822b043a1ca442081ed10ea2322420c0110062018400688410366216434185a50c85210619981b310b21a0c2cd8717083210ac1ac82d70cfa0a94331472984560874394884090eb066c0da826f01a21752420c8f50bf91da619687688f6f0d6c1ab866a8ebf0ccc22882d707b613ec278831b01921d0e0a980228e5300440d9803103de1b9406e87290366197431e835b0e2d1ca6228884107f500c600880310cbe088c115887506be17f431486510a921bd42a38653089219641ca87d10cad00c601884a78f6e197223cc3950cc50b7e06881c704e6048c10c80a3013e0f6c03a8333001d082e19883da83db18bc30188b90b9900c632e81b5044608ac10e80110062232432f85fd0c521954244854703da082c106881106620f6c1e8826704d2064437d84f70816051418e84dc83db159c408815504e20f343af84fa811b055427b4031836a088c115821d03ca21542978419088210ac018863d0cae01841ac8333001a1d0c32840318b9217f445c8628802307b4394808d0cb600c400881af033e07bc2b682df094211e2018c08d11560db41af84a70b9219441ca8030915708ac11188758c521bcc2fe447781a2239c1ea408d88ee0db432d856f011a129e0d985c888f3195431485fd11f6195a23bc56f1156023445181b310e902360f7855f08ee16dc23c808d094d22ae2b7822b04461824379863483bf09bc09b812302b1004600881ef03bd1ede1a988548e531ca432d4741836a1696220859a83db07b445585a511fa196c3a0835f0a921edc451862a8e83196c3a088f70c511ede1ca88a30c59169632f865b0b4a0d7c1b489010eea194448083950f6e1eac32a49018b4a0d7c2a3890102fa24144618666920316941af86510b4a0da41ca87b71202127c37a8419088a152432081f70ce516963798903120e1afc24f85470cb10e862d283a0920f180c2a384330f56181a482c39512020e5435f849f0f6d240e2a386f312060e54482849f0d7e17f2482c6070cce1afc1c984a1088a1a22481c7b7093e1afc480c5490c0123fe1f084ab0ff523f634e88a30c7122ae32f854711551eae07287aa91f7111437a48f986d222923c4c3af0756008a0f6c1ed0f121ca6394865c895308b4254470b89261c2a47ac5c9117303440e3826e8f6f151c2a486748f131a6c32481b5117119e606883610f6d07b60f688f911e907b60f683910cb61ca435086790cd60d742a3869506920a4c3c482a50d1a1e961f087a48cf30e542a4867883db07b447a87290ad6127c47d41ed8d361a742b7821d045618240f685d301a20dac0e3826f04160834408832f07b507b60da852f10aa15ac215843706b2126c345868103da19a247bc22311ed23e647c81b5035e18da47cc65b11f215b424f875711f7151c34a48f984461ca431b48f783ce1ee235cc35d0d7123d635087290d3912a6254856c88f307c423c855e91e71d1c2ef43e381ee1c6a079c3e301e6101a1b9c8890a5d0aee14b82ba83bf16dc0af837303bd167e1fd83ff08a60a2a253c4a70b3d1506222854091e301440c948ef83660e0c07085989147088c0f388a291db11fc1fc489f888612241fd479581fe105a394c1b50ead03e607c8190811b057c04641ed888e1ca2046c1ed011916be0f381de8707057c0f6879481c711f407142ed82c2227a045c42b0b3500460af81ef0b6e157c17680e10022022c0ef403182be07bc2db855f05da03840188011870600442d746e188ea1b82475c44f0de923a60aa84fa91cf0df42db48e586ce22ea471c5ef094217aa470c44b0e51237e06c81128e0b06042b780410e09237614583fe91b718ec10f860e91b30d9c44b48d7809e234a46ac8d106a20ed401148d386ca0a941a648d1855a008a467c363112907ae07887a081c307ac07087ea919b11fc465c44307f5232607287ea918f1d1c31448c58972103a461c49f0d7d226625086be91170d9c44548758a7e226446181d310e9230e3e785f8918318bc2228630917f221c29748bd8882190a45dc04f069522e6220852e916f0ff41fc812901d922d60e388b3809e064a458c0f70f4122be30786f90c7522b631381c90bf522ae32c87ad0cb522a6080800701aa1b6a453c44f07f52296229853a9147053c0d782589143074c2a1489f8456060244ec31b055d226e222840e8b3f08bc116859e913314fc0e481cb0b89225e0e5853e912b113429d489387be1422448c6610a421942447c6870a42198a446c1cb0a79222e0e9853e8997199c2658664911306ec0da85de910f06b40da85da90ab06d4298481f83ce21523a5c81f0e9522161dc83bb0045220e10f81e904b122060d681bf0b8121fe303846f0c0521f629685170a3a183a43dc141028a036a43cc0fb082d21de225840e90eb1f3c2e0487386ae1b223d0c3e10a3e1e82438c74b103e1f3c28f860490df088c11585f8903f15bc3e7881e90d721ac34c846f0d0d21b63e786090f5a181a435c69910d21a1a398c7f10e611d2e308874b0bed21a61ef83e690c32184349846f0d011f3e29187ce90cf02ec02c4865886610f43414863837206942e0486188da11d433f485f80a6)) (q (ReplayFast.packedGroup 6 0xaac4fa49f78386146428b851b0aa219bc34888b31302090c07f88d1009e27d61b0834c93e704dc0ac44af896212ba4f8c03902e927be1038205003102ce1ed80b307a12276208889d082527b600682d093d703f422e41fb83fa07ec00c49e9888e1daa4f3c395127525661ca8958896f145c36b8719096d27960cd852e93c7144428985e893c3066c0bb888693bf10dc215867c8e73146439c44158896130c151841493bb13043b3840f05461c9a3d7c3df0f5d276e18c831d0f51276634f82250c691c7627e871c93af144c00849d587aa0f6417b833493a7149c3e349d1824e028c10b49cf807207340ba4991832a104c4c88410939b11b418446c18a321b024e5c5890b1618d2428c225045618e4428862293930514080470186be1c02498c9310d41102607b840885c30c4c13d82e0938f014c0cc49c5803a008415789c3800a01624ccc0b5133124d6156832d1269270604c80d2937f110c20849bd888e10424ddc0bd13491b3e28e86ce937303441ec49b7848208fc01149b582aa09d24d9c3950ae526c627984f102aa0cc440889af841a159a0c3c22b02c2061a4d6c33507a112061e380cf090213da4d5c35f069126a607f8410934f08ac2b943ef89560fba4d2c3a5004525a62558968934703fc0e4819093430a5c1f7499f900e17b24cec5dd02c2176a4cdc0e50c3126660148086932f0f744cb492f8bde24bc2f54997884210124cac04d0695264e078897085ab0b5416b82f5051d264605c86d88fcb051401147a580aa0d2a398c4750f8500c60b180308d9b147c3e841a7834e1b32370c4610e6106860d087e48837106c37044d78a3e1e9226ac4d50042135a49ec47512791d262c287488d9b14843664875836a21d23f0c58d0fc11d4e29187528fcb14a43f246e18a221b82071c42101c5263e255894a8e231484388490b8a42242a3e4c5810f91237e09e88de8227035c089429580520a524c6c47513171634184476b8ed6008a4c4c1c1047a06424c3c00301d220320bfc22501ee05fa4c2c0f707c216aa4c1c0d50825260602781c3032925fe406895b000624123f0c1e90fc11b9606e86e49213144c484497d81ae03ba4bdc00300791e8e10f87a292f3000c06a880c92ef001c147418382ba060a4bac1b9001604323b3c4c10ecd25ce02c890492e30f74203496f832225b606a80ee92d706ec3ad49698a460f7421086d28eb714343ad4825893e20924b3c50b0a59259621f896388da1eca2d8c3950b612586016804100dd257e222853c92bb03a40bc472b887e138e00581b90e550c260f4855e860b0c1418484e28d9b0894366495b82ee0094406495986aa16c24abc47507cd1cc6288873092ab053c49e49538a3210a4299405f80ea01cc012805e92a311a427a44b385ae12cc16c470984620704009894f012602640f1826b0aaa04d43848172929f07040ba494d83d217da482c195120a064a4a5c51f0ad9252605087851283001401d409f82ee05cc04f8940928f05cc4a2c1ff040200624a1c17702e60fec1fe809f05fa25060958018927f0744006493d8b1a139249dc3570b6124e617f80a3003124de1bd8557015a0244043493589860eac18f493388960a941ae840f069213143c440e38a22038a498c7ff0c72161435247ff8afa162c31d419d8c72188c3ff860c82ff05740ce817e925f12742f6492d8ffa14a40bf818101ee01142e747fd8cca1ff430b492b85961e12212c4250d7524a617782e0924f02540434925823604b2089c11f0225248e408856692430ccc22582d2923f0da4379491d88aa23d248dc36d112d246602a81928e93146c3a44917872a1eb248ac44d11e9244e28a881e922301540cc48e786d2239a487c13704e5242e19b890a921b02bc139490b872a0d02053c32d09e1029605280a70add24260f7855e920f013c1b08720920b050c0814903829e109c2724901828a040a47ec045030923ee02080c100dd23de2b78719074116a607b85a891eb0da429d48e788aa150a257c4af003509760bb825d02f11b7e13083d48867074c36f432388660c8a464c5891173142c29748ab8a4e06b43ab48758a1e1d6a42ac35f0e451c16291870490a703dc293840690830d7c379482783ea059a3f0c14f10a51aee14b83e10d751eae1ca86c88e83107c1ee86b7852e1ada394c1a70d8b14a436646bb893a1ada24cc015002612622eac5130d7516ae29285aa8b670a5c40b4211841e084400c45ab852e10262168408896709dc15a44a786660f6a19cc1f502c90c8e28a87aa816702cc069430781e21f82099c3dd0836147c250813308090ae60e28190826715fc250851f0ad60c1c15c856d026602a420d83dd08ea1444271801b0b560f9c18382e906450ae6250841b07ba15fc23a851109c60ae41f341338266209a16fc1cd0b650a5605a805683db0ce414a834280c30f843624031894e00440ee80310ab607b410981ef0456087403084b30e520b7c30544b380c200440ee80310ab607b410981ef0456087430182df89660b7c43a44b39082018600881dd0062156c0f682130456087403084b30c160b7c2ea44b380c20774018855b03da084c115821d0966003c3a085fb0b8e071c068827300ea048c04f8218896707742ad88ab04250186030865c87330e64259406183ba00c42ad81ed0426018442a875f86b6) (q (ReplayFast.packedGroup 6 0x3f406d89db022e004c043837b06260c5c3d44751903619bc34887510c9d0c5634986810d3a11bc1f5430b800e298c16d830b062a28ec1454a79893a288253bc68d0c6e1a543508a75829e1274535c46d09c9299632c83e10cad298e2ab8a65003e00842a7825314c60e945354a7393de29c60e0817294d729ac00f80070006154c1bd84d5010e005414582c305920c7a537c00700060dec0438015051629b616582c3069129ae1fa8021000e154c22380fd0516036c00b811694c7155c532800708a20a2c00f800314c529a61458a6785960b241e94a658aae007c10a8003000e0a3c531c015010e0e941bd4a618d321a94370868694bf1fc44f18a5d87da1b8407285ec949b278c435481b949a206c3374a5b903615ba498c52d0a1b142c28686848f5f14443d747ff8ffe24c252cc695131e1a3252bc50b10f9295634a86e10d05294e3268a530d390fbe34f868b0d261a043348a5110360fba398c7310be9294e3368697084a1a3a528c68b052e192240dc51f10351fc63f8867f07c219f2527c69f0b0218d2526c525103521d6044887494970a3414782cb14930bd41e84a478d3a1a8434b87990d09291632a86590cb61e6432e4a438a221952520ca410a52149c3324a418bfe14943024a3f852e1f1a51ec2c914770b2c1e84a37893a24f2163c2c7144f0bd414544ad8afa15ba0c3c523030d086600a801704311016044849d07c2108c202440781ea12b42034a1385ea0bec1ed4a01847209ca28ec50d0f250226044851d0bf9271e0f289ef0ac21ffe3ff86370b021a8a41bc01913de27c23b7c2f506691d9e199876e8af30eb42bd451b8b1e06ec3dc4517828604021adc04703b502264e38a130a2e146c2a2866d06b615e42ba80890b12162c334862b07620ecc0118a1713ea105c0cc8767038e2712044c51b0112271c2f285170aa2185c2a2866d03de15343338a13106e145c1ad85751426104420780ff063227ee1d9802286b7271c28d85170a9a199c2a886170a8a19b404485e514260d6c260866908da1624484435b86b615ec28b435b8a3602244e385e50a2e154430b85450cda07bc2a68667142613f4123823d049215dc3158023140227ec207830d037a0d6a4fdc1ef106f13f43ce88370cc6110c33449c79426145c426c3bb0196091c12489fb109a063c51b40cb8af6032c0cc8a2714190eee1dd83b90af215d401180ff0332271c1a388789473013c0e38196946f24444e382470aee234420b49f780460a9c4fb4a3586ba0d32519c46d121128b615580088197015406549c79222271c0658a2d0011244612489109463076c0ca4a2f847608e44684a2d8556105a515c00f0cf128a62c4869e944b04e427b4a078f12283236ac31d017a1b523eec05306a1145e28b86608f3f08ec11c80228a33130c2628022899718ec2c7869e8113145c0448660837b13e4278812502ad022628c81bd0492132c02a83bb0e5e06640448631144e15ea044c1bd0492132c02a8193033602245038a1300aa0eec1a5835306a2289415285c90f3e1f743244a27877601542068350944b163c2c585450d39288e39d84f4940f06f412484cb077615ec2608a128fbb11043ee44cb8a3627fc0de82490a36146433284cb0c561c0c0e080bb015e06441378205140e2876260857a940f27cc139496393e604840b944cb837a132c1d98a068997162c28d85190cca126c26084cb0cd210f44b14a07837a09242bd435b906e19a20dec0890a32146c1ad872f143a087412282471446172c332862b0c2e008c0de8a010a8a19b40f4825909a206f40a5814f0cd20cb427c84190896281a511ca1d048e0d6c1d689fb142528862368954909b03f401184d11099287e2c5868e943b0d6c0cc8a13142f03fc01187c589a21f12509c5190cad283607f89fb91a20d423cfc43d0a690d6e4fd805301120eb41ad879f0aa215ec123823d0316008c196895b0a8a28340ba8127042e026c05183d6941b270450983d68f3f1324263802286b7022428c8a0d0b9e27ec345835b06a60d74322843b0f3d0d6e4fd83ad06b6285c50dc2a10691286600682d6942f1464506868b13f60eb401182470a8a1a3c50b86310b12146427e85510c3615340f488370d11285e0e08191142b1f942bd435b8a32283432285190d16022428c85cf08760d6c28c879f8a8a1a3c2c4879e941b27ec0658a0d082e0ab41a38023048e15ea507ca0f1427028401d4a0f8076005404c8a0e9423085c00a809b0146283e19a83d2941b032c4fd818f01fe008c1dc857a9417215c406803b002603ba3b5c41101fe1daa504c12102b1281e3ee863e940b26a40114a03861a0aba044c51b0112013c3284a018b1627fe2a2866c93fb03a40bb49f581fe091c0c840cb89a2134c0114089819627d40e1819501fe064c124808901fa002439382a913ee27ee28d865093f303ac04f83fe93ef22141a849f58a32146c33280cb038622cc124824700460ee446bc361117502260e18003008e241406589f70386011c0ca819304921c9c01a802b0112235c151800e91af00d4023802b038606540c982490e4e13440018089001e103c2238856811301b4048854f0111032e4fb81c30a32145c28d866f0d2222cc4c0804f01fe03f44fa8009006a235c015800f016e01b446a8251019602224fac5170a321a4428d866f009e) (ReplayFast.packedGroup 6 0x28a44dd8419117e28ca544ca970722110c54889078cc222e632e83218afa197a15dc30b016e00a42a781b704c6062c12980210286051c1fa82bb0642117416582c9051227bc55881728643153c0c581b704a600a405b83f5043a10642288aa302e6066c1d1832111721f6c32f48b98d2a192c346860b130a19aa3edc57d0cc10c8645c865e8577111c20b82771525098e4dd818b04a600843f68143028e0fd410e837b14b609741318a8d0fda0dec13f841908a21cfc3ed884b06420bd41458005126e0f541a9890715122a3c2be866d0d1e0aec3264a8f8c961a3415d866a9513193c34882bb0cdd241e54b89bb117e2a0a3edc35106920d8414a42638832110c13184171452241c51683530fb526ee0448a8f0d4506de0148239031602dc18581b708a616d44dd8445020607241bd8a890de60db455a81949513008c1af8a9c9467188454486a2836f00a40db818b047226924b3c08912cd06de01482390a9e062c05b83f5159206dc1318a3315192b5e31e83550ca12a3651e845c94671144425832d0045098e51d8a970832110c2238a29120e198451982630c4528ce5198ad706aa18f2514ca290d4a1a842c1869c920f2a5c54687dd8c461a94131c0110be506de05b83f5031600a41858ac90472153c3ee82630832008c54e8353036d16d61778279051506de54b8907036e28a456d41b78d4a1a3c350869d0be6175c0db85b495b72aac2968a32953b0d2c54e83489467188434a869b146617c2131c18b00520c2c11c8023065a0f5c13180cf04c213dc482831715b326641bd4ac994e60704177817714b60dea3eec18b11a21f741a88ac90046063c49b841706220f5a559ca8d0c461a9435085f301120042546ca8d0a5a188435189d70be12a360448ab30d2a11b434d47fd8ffa17fa4e6c9ef02f100a62a4854f016e0874014844f088a197c4e68a4f949e2a342c6863a95af185c4eb85e4939b196430a86290cc2196c32b871d13992b56044852e8053153c3ff802907462b4e51d88c6959b142c32f48c7872219844638614917328ec45c8a8294fb256c0ca4029831615240144a698d3211b434f4a598cb2194431e8657084a196a524c62b0c4e18c421286348317007c3f68a7c8053153c12680b707ea0c2c10e82510042051c0a187ed06f6296c0c580050052020c0ca8acd1576105c52c859f0a72292252cc19b07ea106452c81790386085c0698a6894b31ffc40d8a970cc214bc52c45af82be16ba566c3f506a20d2c16185390516085c0bc890703b5062e12880210fda0dec52d8143028e0fd40048937010e09dc1428287012a105c0bc8ad30316113c518418b843a1ffc54b866103162962518c33507ad062e52d82510286093420c800f14622b341a9806f031601d2518cab514612b4e20b821d06920d4c1af8ace95a31a9428f868e959f10643ff8a970cc22964566caab0a592b2e010824a8b5703dc2d54ac984f20022563c4fd0a06148c1f38602957b278c55e499b93361772562c60d0be619b40d085d693431a1c337864f13421a42561c1c110ad2b062378908957f06cc42c4abd8d0a14542f9471781121c5a54ec053054e0022526ca4d153a1a142f985150da12aee1618ab69013278c404863b103e17d255cc9e30ade2ab255bc277055d2ad601480589567022431089090be129562be8a5487df1a5c255868e86f3084c096406181ee018205bc557154a0fbc05b885d05960de41e843ef87de08544dd837a9477022451d86a295570224346851f0d452a2e34286970d3a298e19185f2945328a4351857f0d35296e0138a629477148433543ef8286051c00e8aa5154208742a78549082e2aac5548a5b04722a2c51d83a307de0b2c29f8ab184c20f6a1f7c41914a60fbc557c57f0cc12a2e54c8a4304fe106451d8391151528ee552821506f628ec42e4a5b9542050c0a384170a92153c13f8419049a296c22c82cb0e4a293252dc54f1542050c0a384170a92290c552821d04fe10645568aaf0596296c1e8486190c2157a557c41904fe15245218aad0a9e2a840a18147082e007410a821d10ba0dec52dc39114b52ab62a4854f10d52aae5508143028e105c22b8aa9828e04e455284f6954f02241b9485d851a0a44002885c954b0b2417a8290954704e40a389ef05ea13da10bc015002e085a550c2c304ee0a32526ca4d153f1a9434e85870c7129365468a4c953b15bc5264a9b8c5e07d42f44a99950a183c293869094eb17e453a86068b531a2c30485d30b5219a2514c57d14512a5e54b850b0a2617c2548ca9115012a5e350850f0be5296e1d18a5a952b1a1c352851110d50fb628a83ec95270e8c1574a7f90c229fc3424a918ade2a3e04485230c152a362bf8a4e951715bc4354a7f8d2e11ac34e4a7b8cfa263c33f486b90d61a924b5c96b0c550c2e1858a7f07ea29ec2a987ec951300442f84a818d4617d40da8a80950f142c32e4a818d221ce43514a7f861629fc161827f042a29f453d8553150128de35286870d221a6431d869f029e28da540c023028e15245404a858a3e148c3024a81804621e406e84190fe2290c5404a8394b21a8a540c3ed0ca9290e521865e8da31a1434e86d10d2d29fe003828d05160fd41778a7b94f629f605e80b706f529ee0118727027e036a531c093010d276e044852c822f008400f80030aa6)))) (q (q (ReplayFast.packedGroup 6 0x36c4ce817906b501ae57f8023074a0f441eb819300d60dba57fc0ff03312bf62a7855302320b2c1648447147628a41e88391148a198257dca87147628a412e48db91b6189257cca9f15ef1e8457ac61b044618c24b7c55312dd02d605d80b506f525be00f87ed12de0a2c17a80ad875202b41bd4af38f5a187a578c3c704e12bbe351850b0d4902b605683d695db1afc3054aeb87460d22574c65d15cf19441ac85c8907b07d43084095812a20f23fec6170bfe18ac10f87fc94ef14bc53b869a950f2a1c56686a095cb18d410f860895c72b8c2fe4879804621e40044ae3843e18a23ccc6030c0e182c3cc86088233154c08c4a558c361f3c302495787ba255a2d7c68715b616ba434c68310d21a52522ca470ad5046608c827f148926961d489a482ef05dc0bc821704ce0f6a08cc5530231270630882250bed2676012800886b706640c8835b001125be1d48a3c90e3296c0bc47f78fee267241dc1cd00e51b8611585fc823315242a7802904fe106408c83910ef20ea41d1828d05960b34164844b12de1b8443f8a3b0a1a21c43ff83db01a220ea438c87f14760edc4e0819b00be0344438496f874628ec3bc850d04fe21fc4b787ff07b6034441d8a550d4120ee2be866d0bae06fc41d496f84fe1b8413f877907520e941d1887f14760e44147801712de2b8c06884a695c7005c10b83b7033622240c8896d02e525be4b787430eb925be1db819b111225bc4bf4ae18b960d542e34adf898a2a021dbc50d0a5d0ed61da83b715bb217c01180f900111d763ae84f6951b21fc4e0caab0a1a2704546431f8c4608ac3064149829208ac18f4a4b8c9a1a3c3a2866c8f1f14343c786230d42183433685d702c208ac44086c48f1f15f4341878f0d290c7e18f861882930524301487f8a1a21aa18fc78f0c390526303887f10d104663bc8a4a820b0a3c10a801706f624dc18f80ad0006008c08281190291207e31b881f0be12b6e30c82230c5d2b2631182230c712b063ff8ab58c4218dc1118a82953f18741118632951b1884305822b15052a060a984f68b5f186431785af0bd1294656085f08053155c0144a47948e128424f8688948f1a2c25586929383220429747b58172008a368caab0d2a1a3434d80610c150de624e89548053154c01440a38b0a160c31a403f87120062014c03f06ea00a201fc6d107ea00a417d8419007e001413c8277050a153c2a483790f6a111426a80a3135627045278a4714a1293e5278a9e948f08e411d86f300460f2418f49c19512206c12ec61513821982051c0a304ba09340e2891b12fd249649289c78cb6198438e8656924b206c2b086970c9a19b43478a3f0d39143e32c850f0cc11ed62a4854f07ea0bec3da841903162a24514892483172a245148a3b14660c2c0c549c18022178a492c34906a6276c32e47b586fa028c3da825d04991ed63da865f150e271a3dac17902e6070c01d4379807e00a400285490a9e1b441fa82fb043a1064221844f07120de4126825d120e2a245558a83110e2a3212ec25d13de00ec2e1c1cd02e50de61c48019000e00141be8379120e2a2430a865f0ac207945488155047224921bcc21d14e61ffc5418acd06f200ec0e18173138e197a287c98f0cad0de653987ff02ee066c555852e81470284051817886ef007c52342518c2e01142e1403f8da20fd401482fb0f0a24ac2cf82cd05860b2422384510a9e0e1c01f413f8a1e178a01fcaab05f628a401f824d0cbe2a1c128813f13de05ca128c26107b104fe1858a80807f0bec1bb80a1003204fc539803d007e009406887b4827f0f6405889c104a2050c09f8139025a084c01a80db00110dde26a82fb071200641bc823904760ddc18f802286f30f6405880d304a22a4c09f813906f12a8e55189cb93961a6c2c686369563197c5438560955327842974aa38c721a842c7869c952b05844034a93838605da368c5530da100ae0158008952307bc0f485de951b14bc310868d07c6182a512c1471449202634388090d49291e0108252930b188c4b9c60d0c721be4347450d8a1a1a0c28886a08dc31a0c34a86e10d411b46014838700520bec1488aa504fe153c4b980bd134a290c1be8419130a11542268a950fe21b443f88a7f148615742bf83e70d01261609c8147130a13dc52349858272051c521837d09ee26124b9c27f00520bec10a8aa1154a1de414882cb0a9e290c1be8419151a25cc22a844d0fe22a424b9c3490a9e0df432f8a43130a001c002844b1526137400f825104a60f644dc826112e52a4e18f802301620f62546c02905f60a441658aa104fe2a942a78a4306fa10640a38143082e1fc4546845515231b4453f855d149e2a3e1ec82610a7d2a3632f80290a9e290c1be8aa9130b29fc514855c8053154c0144715928a05e2014c5570051098e2558a20836f149c03040298a9200a20c5c64f0bea19bc0da83550e2902de34b860d0cda1a3c4c2864c8053153c01480b707ea10640db8263089e1114229818b0746296214ac6970c1a22c4347418b8316094c010873f0fda0dec52d825d052a2a34528c66114a215fc32f4a518d2619a4304868b14a223fa546ca8915320c2c15d4a898cbe144c2f1430b8bc6004430a429586a20d241b382948577189435285f514d22422131c54f036e00a405b830b043a098c15d8a971512) (q (ReplayFast.packedGroup 6 0x5dc2a7890682ef155c02e802902ee0b321dbca7f0a1a140c04483e70d050b3616685530a9e09e4002827f08320e941d183a90046115c57d88790a1a28ec4f28799035a0eda166c28707ea154c2a7839107460b34569487981fe066443c8190859b198451d8afb14e60b323aec1ad0bf905de02e85570a9e154c52c8391000a00a413f8419074a0e8c1d48a3b00461d7416582c90896231c0bb8214918f0ea41d183a502a6129c27b80d10fca01640cc8a8c8ebb153c1d18a3b0aae231c02e83a50752008c2a783a31476155c2a98a59072210640a98aa515be13dc24d875d134129660148419050e110c55588c715560e941d480230722054c52c83c70eba198252ccaab074a0ea40118153150e28f413989ef033619842978031955600c252bcaab150e14b2526c089076d28f61d2874304e105de0bb856a8d47054c13844cb81461a8c34d85870c6d028e05184ca946703942f149e58d2a1a0c34d846b10d1278609b812c93b303943d7430f861e0c7427b499b874e28a24b7c4c91501255e30382250c6524f6191860892571a2c2bf869091ff276430448d58c62089430248c39162183202ec55700b9226629c836d101901a60bc806902e521e60e183ea8e97293c35286910d3e18ec34c8a69093a1eca26ac64506aa199202ec54900b9106e56382cc87d702d402c43b58266186218ac3150bdd0c7e2248419149e085418f881d0e950c7e059828d81fe064210ac5530d0e1a942888aac822f08ac36241058d0e1a9434f83eb0be90176082805d0b3e0a34226845505962a943bc854f04fe106410a811710360f6c06886f312560ed443c831e876b226446a841a863f0c7c5624215820a01742cf828d089a1154165828f002a085455287791486153c014827f0aa6106452783b5146e230c14a43b5949e10640598553155a06440c987f101e226641bd8391076a206c06d8af714990d6e301822b14f5041602e859f051a113422a82cb15422a942a780290832056c527810482b70b2c391410584fe0a3c47f892b1532005c0ad855309aa0d6c3bc810507a524ae52186870d4a1a444ab869e91ff005c0e282b90e4625b410b81729133188c347869d1132183246ac9d70bde17ac44c85da91872a642da826313ae17ac457c5df0df2176a131c61b0c4a187c30882630c3921f631986070df21a222dac625115e1a422cfc05d08a60fd42cf87850b6a00542a9887d117f1114229844f14b122ae227887890fb0d7c1d1887c8167072c059487d95b20d2a43cc57f0cb521b61b6872288eb206c185863e87d711d41f5441b8c32266c30d841b0c3d20f63408635122617ba41dc5bd0c1920e631a85bd0c111c3631786f90c0516a62d485ee8b8718c410f86048587053c49e411982f205cc0e8803a80bb01741c3805d02320b0c22387848587017408c854f0586170c51442c380ba046416185c388a21e12161c54f00ba0bec1be811905861a34351869b09421a843108aab07ea2a1c519870d0c6e29cc57642c38a9e017408c878512560bec1fa841905862bac5438aab04ba1fb431489ef14e621f42e18ae68fdb06ec29747b7952220f42ee47938096008a02ec54900b91b4625087d880d71a8c348864f0c1e19bc57781ad06aa1e4a02ec06b02320174221845112de154c2a783f508321b4454385b50516005455583a306f6296c4cc872106a20d4c14987b70fda1a5434688ff0c151fee1f087fa8fdb278429947b78d461a444f087928da310642a9811900ba110c2a7806b08a218fc3a886d106422aac543863f117e1d4634a868d1162182a368c4190a9e154c08c805d08a2110c035863f064210642a7811900ba11442218aab00d62a1c14582f512de00a4368884b074a008c0a9852f033620e444046d185160fd420c82170da118fe34c86910c1e03dc1f0875080d7046402e844308a225bc014806b07460a2c00a85b514de0dec4cc835103320ac4010810286b32ad4351419795c21edc1ac863e80d7046402e845105160bd42da854f088625bc2a983f50052106403582190cc2065c42583a5117219845438aab0fda00c63108a83006217c23f6c02302a6279413641978cc22a1c55584190ffe0dcc55a41778ade05dc54f406b80d6296c1bd83a5032e1ffc3f641978382008c0a984f70fca21ec4ce81968fdb2aac463417789562bd2035ca9306de05da02ec96f0aa6153c08c806b00b91b464f2817280bb017451486210d2a1a8c34d88c30c1501764dd8a290cc201741adc391059b21b4579861c80bb10641fa8a29137601742da8a8706f6296c554405d80ba045e1d18a6c80bb10645148447150e0d6c368828913760fd408b830b13de0b342e1805c859b111c5148a870cbe26ec1ad830b059a0b2c3f680d110751fb620c8ae914ad0d6e34f86a30d2222ac3074117947a26ec3308a2907221d2a035c96f0aa6153c08c802900d60d6c22e83f5005223540298009022e1fb4011887b10f20d1c53748d595fe23521adca2907ea1064223828914da0ed45438aab033629dc539835a94ef2aac5438a2914ed01ae2a7811900520fd44b78afd00d5036e30e80110bd901ae06d828b05ea00542da8a8708ba28ec514841900d626641bd83a5004603fc0c8819b03820d6e2978a3281b70a2c10b828b05ea00542da845d00d626641bd83a51576008c07f84170282) (ReplayFast.packedGroup 6 0xa434687d10d2900a601486830d421a54237868d08b61064018863701e61f0c2f840f38d1a1a54458860b03821e84183898e80631a5434684ab15561f643108029072210640ee80f3006219aa079c68d0d061a5425586a101c60f74555839d073e2a0c11386b50b260c540798110862b11bc232403186ba0d241498030853b03240114233846608d401141078aa6041a14ac1c105420a743cf8adc81eb03d425a8970820f0a540838658823f047c4be4295805201a2083c6571556106414a852f0a921e8408387af0cbd0a560148654845b03443b3414986660d741e840298cc2152445c80290cb900fe3af85c88053152456685490052106432f8aab0aae154c1168614805315245668451062a15242a98029155610640a4829503820edc01f42138f3e064a01fc52d007e0e8c10943b7802e27e201fc353007e0f541e880cf070f0cc400c4149955610640a443159556152420c8acd06290a561c38294867b18543ec8628864b187c35f8608808f011c004422d8cae0b2c522865b045e08b429683710cb211b418283a1067a101215fc5950b5a0afa174c1b5037e16fa15fc2bd057e0ba419243878eba166a014c3f100510d662b7856b11fe128446a42cb948e1b5a148c1ad0b161ce2147c1cd106d00fe1c2803e84370d844dc421584661a8a109cad70a590526297811b836a178a082c52d0a6a142c0df85d681671a3c3508639010f06ec39c405d824e086a018c68d09ae1a52014c031070e153c02e803105f600a4148808714da02cc52182cb04fe10642ab881b0aa6046c0a4872302090526521881b023621ac391830a823729fc3f88a37149e291c2b683e715b5021e0148a4300620df42a78553010e28a453f855d0cbd021e2a7803105f600a4147805d052229b42ab8553000e00141658aa504fe106408d8149071226e401d808715861e3c43f4149883209fc0148a430aa600c42a7886b05f60a3c02e82911556197c08d8557000e00141658aa5071226e400c808d0076021c3f188570382052208dc54f1556155c2a987ff042a0d6456040878cbe297c32a402980620e1c2a7811b00620bec05985570b3e0a1413b8007000a0fd402e80291356154c1c4808704260edc4f78118876f1064544866108ea22ac529421383921bcc0c883cb121e040a043c41906fa293c00c80870232079449286610c52088c30a4087949e10641098a8908ea021c0cc81910a72072c02c801f06eb02bc4ea4087810e040a08dc031070e046a18fc86f11b5046e2ab859f050a046c22e412d9016008a08dc54f0aa6155c2cf83f5006200a420c890706fa0c7c00382fb0712006408d81e51561046e0aa8271025a0f3408d814101190dce33286670bfe03dc4014359950e0c5218fcaab150e1ffc1ac83158fda18a2166c0f70bf90b26263857a84332a6434880618d320184307418b8caa0c8c2f1415b8a4a07da05ac7f50bc502ce22784550521025630986450bf616f43134087827a2782034c6a70cb901761ba803180520174002800704f209dc01885530a9202cc05a854f0aae0dec49b841907ae26ac16482f5066a2a9400f802107ea11140438069020602545448a4f08ea06640c881cb07d5025604a853907a902d613c855706f6113c22a885d154a02b2059c54f0aae02cc02e8553006200a44d28391000e001413f841907460b340c5844d016a293c0ad8104816b0e8c1c88419016a29820c5caa504fe0a4400b841908b203bc10c8a4f06e60416082818b0629086600a8419076e085c08c831f043214e414643b78832268c10c837391321c8a166c3a3117d086653f841b020907465248632831715fc34b8a630d0902d640d8a448167152402e83a9074a008c2a980290062153c22483a308aa113c00380050832155c0598aa50522005c07780b50a720db41e28867101a064c10c863f147a062a05ac291002a09fc509853f016a034c0c581d1101102d63f8881b02a61c8c27b849b016a292a059c54f08920e8c40d83a908aa113c1c88007000a09fc20c8373078e0f145218291002a14fc166821501a602cc0e8829502922ae2166c7230de60b321b9c54f08920e8c22a844f04fe1064552829107b6005c29c836d01de219c4068193059b18fc05a82948317197c0bbc5810c5102d652187f114ba1952035c46f0f8500c602e81770062001413c893714ce09e41bd85490a9e154c2ab8005126e09fc035885d003e02d41a9876f07a502d620c8a29076e29fc286893110d101ae13c85530aae0dec002893704ee0a1c035801f146101ae2a48a8707ea153c514841900d201ac1a48353156501ae2a4854f031500c6018854f0a92241a034c92710e100c602e800504f205dc49b83d5059605dc02e800504f224dc1ea83530a9200c4286837b00ee153c00385530aae09dc0148419059a02d437f8a3b00d60a441b78017042e03bc03485af0a5a207c310406b87aa0d4c2868419015a01ac17a89ef0a5a1884350869514a21a0a166c37b0aae2172018c02900ba0014003827904ee05dc2a9855707ea0a14221854f0a920dec49b841900620d441a480b506a60d844938a5b00ae05e403581db032203c45678af90cc101ae13884ef07ad00c61bd8031003a02d40818199083201ac3a883d506a6295a018caab150e10644938a5b0cc205e40188373109613bc13841778a92))) (q (ReplayFast.packedGroup 6 0x1fae06881d306da09cc007823900bd01ae0a98455105612fc03547af90361eba3e8c9130c751ebe31486610cbe16043a34799893a19623cbc0290cb90dce00183728f1f081c4e7477b8b0e228a07ac51f01e906de21381b68e13080438447358a421cd2086c1a502191dbe04488c883e30f1c0f8410581120412210c08912d5041e288810681eb108407a440787c2101a204c52708111db622589dc8eaf02243ab46b181121ac20d1c08903451246248808c8a3b107428e475f875a235a176c52305d91d6e044875a8dcf03fc468453381121b9a298c0890a650c7e044853083bb077418f475183821db20cbc52b032d09e613c8928825704ac49c44a389461ad210cc691084e0862014c54900511bfe41a8650805300a41c986fe8e6310b421386488dff00a437f86ef0e61061e30a86570ca219842e485fd059a01140c3474d81d2250a3a5c2fb07f11cc637f80290dea1cc437f418381ee060a398c651005218742a781a18cc2178c2fe859f03421722394c6650cd2109c0f547218456068237fc6ff0cbd1b4e32686d30c19140e336868f0a4a140a37fc54f0aa6185431486611036160432b850d0fb11b961b6853a8dc3048427d46d38b66175a31fc0e90db5187e37286da8c3b0db44504593838a14f223ac1ab03010e7610f839c876b18a42e48ae30bfa19441cec1610e51069e1ce8654812705840d34027804e024c01d43a188ea187a1bbc3230ccd00a62a4802886e7014c48243638dc21a4a183c46b10490aee2c687b8805300a432b426383561b120fbc3090c6100a62a7802883d729041b940db833e06cc2e04061905e1c82014c1f7005207ac18384191512018434e8ad10fba293c4d5835f0de6154c149860d13a61a5a030c1eb03ee00a4183841904c62a644d585530526036c15d857f00c10aee34f86090d26291c3fd40db95322a2432d82bb0f8e036a131c1eb151207dc014830708320d7c2a986f304c6293c32d874b06c6147c06d89d708da25542ef41f7903600a40fb8453060e10641bb869d0c9a19b414b87c70aa61a5a1bbc30703d62a2440d865b155e09720fbc54f03ed0c2e3e185e483ef0c2c0f583070832154c0fb430b860e07ac1858459123e00a2185c30b0a3e0e84568430b949e2af432d87dd076a164c1bb41f795322af4330830b148e2a2c2bf81f68b2704cc4eb85e887431a7c1bbc7310d0d0d8e523849d0d310d6e08182b8864b1be430641eb8a9e07ac2a98029060e10641ad832504321a7a192ca99148e21544d58a4f05260c943e3887d0c390d6e01481eb06b6114c18381c511ca0ddc4c380eb120a014c47281c510aa0d7c54e8a11141e05d20f5c55300520d6c229830714a6154c014835b08a60c1c20c837103d618fc2c9881b148e07dc1b1837283ef1a4c1f086d283d707ac34f866f0c9e109434c41eb9036291c0fb857f0742191c2b6821d03d60ae21d0c81b03ee291c417857f06c6185c2b5856d09520c1411783a086c7109432c41f7948e19a434981f70c910d6e37f8685060e1a741ad854f0d4a1284568802908b20d8c1a48293132d0dde0e283768dff0d6c2a7802906760c1c1da86ff0d021a1c28f84a10afe1f64317877b0e451d164ce88568dff0d6c18380290832154c42a8745146e04cc349869f0dc322c430443b78242048c0bc435b86b619b42a78525060e1a9401484590dc2293c1db435b860e00a42a9854f076a1bfc34086870afe116439c835a8dff0c1c1da881b0aa600a420c84590e8a1b8437f8a368e8b00a418384590e730da4392472192aa18a21dac3b50c491bfe09988388dc30da439146d38da618221dac3b50c3d0c1e2a983068da3178c354cabf0b911a9e2f189130c5118861b6874c8bbb178c51985c903de06cc3f545bd86ae17221bbc8e512fd0c1e32b8029089e0c1c2a783770b7a0d7c39288090a3e14ba2dec81b0a5f197c31486150cc2143427743778a9e2a641bb44ef8b021f621bbc62909de1852183c657060e00a42a7844f08320ddc2de81c90de606441af877b01e2206c29789708b7b0c1c014844f0a9e10642de885500d61a94461869680d7196432a806b0bc516f654c852f06e50dde183802906ee1bcc2cac35f0ca10dde014854f089e115420c83770b2a0d7c44589ab0e4216be15880b90b5b001402b43078a9e0cec014844f08aa106432b881b0a5a0c1c2d686470c9e190c23781c90f5e1f0c3d080dd0bc203c44368a7c8b5b1fc428687448b3f1b8430a45958ca21e7c32b852d8676206c3f8863f0a5a1d142c9c647116217ea296c33b103614b425582970812181a297c66f0956199a183c6a50d2e0c1c326452d8c8e12ac327450d8cb212ac33045038c4620ec31c409594821d1404a44ef8b7a17f2014c54f00511366090812704e112d619889ee8903067c2f8447590721a2a231c665093a19a222dc01f1595106e04486a8880b007c00e84d887e30f8423143ef8c2a0b3438d85fc8497007c01084c7049615ea1f5c0cf07ad0f9e02480088347068c3cb43b78d3a18e43688622873f026404d8174873b196c099865e805300a4330432186fa158a18ac153097e1202014c0290cb90c1e1f781f683e30f1406889ec8053152419080288363000c01d417b83ce06c412c411191e61772083c47d03e2157a079c0d104e900c6050817a805315240838aab0aa6) (q (ReplayFast.packedGroup 6 0x126c262802303fe01dc03f80d903ca0462100c569082203c44aa417788921d541c985930a760d4c2b4817682df009c2248593000e1dfc15487550726001402d853d033614ec05686ef02d605bc07783b7025213cc27d849b0982131425c86d907920f3c01185670402155c1a981768403093405f807703ba0804128820f0cc109462fc894d0c19083e30a88fb041e175c049866c841f07a447d4201818a03643304027889214ec1b483930dde061401389830892164c37783930a760da43bf8185855e280c010833e804f11242c980270efd05de2fe86510cc21bfc485865282db20b432840d9903a20844118184818b17e4301860f0c0e18342c0879c804f1124462853d0336164c1c987550dde000c20784130936130426187e501e20364062816d004e155c0bb81dd91b607744e04177903a05dc2fc860f0c1a13bc2fb41ff87520dec1e580be830b18442c0862282ef1c6c1288184804f112437787550a7a000c0b683930b2615640bb80270076080410e881d0cc2194c2b9839512ad05de0bc871503fe05da0b6c16d02f2083c108817786621fb20b6c16d007602842b340c58982112429e819b0a760d4c2c983930eaa02b437784e702ee152438f838d018a0f5c1c885fd0ca2172441686c882ef11a440e8003093204640f2840d0cc225ac0bb85d70c1a214447e440d903a1984521855f0bae183442888fd0cd902b622480ad000e03a429d83690db50cfe26181bc815b251c22485930efa14f413b83fd07f21cec244816b09660aa413d82930a760d4c3c087530dde103420884c1098a139c01180ad0cc2207424d833f0cf502b61c480ac8cf7180433d862d0b021d6219fc49b06e2156403e8813043a0cfc4abc96b0ad910364a384490b261df429d87810a7a0a4c0cd83530dde03c4080840d02861ddc36c857b103a255c2ab86610ca20cfc329496b8cda160431549578bfa255640e861503ba1c6a4a3c4490dd6164c29d877d06d2280c1578777020201aa3bbc13b0eed1df63be8864840308040f1493f8a4615b249ec3ad07a1208641089c10ad924e630786911532060a49bc0eb00310c4e06a889c85c70c4c1714931853e0a14169432785460c9c169492b888e0fe2494c311063a0f6215dc34b009a008a0fac1f50575249e2a789270a9228a2493c3910a9e26ec2a486a50d2e1eb434e48938a52058444948fb8bf217140b088fa80c3018432d492581d60fea487c1bf0b891d5e0dd8756920f06b4481c42b0a6123fe20c853080c3018432f48fb8d8a18aa461c3b50c292196221840e90070364080449787f2200c24b464b8096230a21dc8650d3610dc34044318d0210d4324442f885e10c4325442f885e10ea479c445062923c618486148b73194432b85b90c791aee328865b0c7a1aec32b48e593be2b52468c69707be1a12464c00d05a5231e21789da826b04d408948c38386064a45fca1f0c61039e07383fa887710ec32148b991120c7a218c4310d0522ae34a868308de1a82450c29f059d22664788008805b00b447d487f893a240a43ec3dd0b55177631886350bba18ca313c6310c56189c2d585f8902f16ac14b8505102d21e634483230bd521c6157831490df1b6c45b80ed002e0a2a435c4d10552103a3c5c78b004521a62bf87ac90cf18e4112860c90bb0c6418e840e907709dc45b413b827604dc20846d9878614ea0a0c13d02821042297c52f0cb51b4618a87270db2104226dc14709b514be24f8658862f0c8c319431588261f942074313862e0c4c207406b88220c6c20940298a9e00a202fc30d07b100a602f83a30aae00a202fc52b00be155c035852f0bc6073c368831488cb0f842324835949e1a94342869d0c720c1c34b417f82fe1a92417c42712a920a62fc85870c111dce3b98643085a19f21d3c3a70bc520961e4853a8e8318c431586270e8218ba40fc007116d017e295855700d600a429783a50752178c1e2852f00520ea40c381d301a20db4007805e8133026413a480d86da116429d480994ca1adc31e41338b9e174c09985cc814b029412d480387fa04a41fc46d38cda1b4c34747fb948e15ca3fac50d0cad125e17f84968f5f013c0e587af11650c96192862282ff1a3c2f9863902fe18323f6c4fb09e204ec0ab435995320d62398c7310d1610fc32247eb916217f2366c93d0c0d11ae301860708d618222b8c57111aa15c436689568f5f1c9c0ca4379884e0de234fc69f0d2115c65238570834f069c32b4797891620a23a9c01301d61b7234fc69f0d3206dc307452d928a251c0ba80eb00720062259c44f11d90e9e0d785fd059a05743a9431580520ea41d283c50a920e9c1c8831509661a44347892b14a912ce2a481a7834e198218ac65700520ea41d283a706290f160e786f30f3e06441e2890f0045107e1ee8536862b12cc0e7802302a60c54379879f078a09ca18ac6550c7a107c328852d030e003c18a836d00bd1d960d28752896711541b483330a8624fc25946d186d21d92297c6570a9200a41d3881b0aa614ba2eec1b70bf1044608885f4864b0c9431c41a182a611fc25f84f280d7195c30a85490f2e0e9c1d283a90722058c3d786510cc2197c01185dd0afe196c0d086610afe196c0a983e500d61fac36845dd8cbe2a2440d825d0ca217740d0c65511d6113c30e81a08bbb054c1f2806b0bba) (ReplayFast.packedGroup 6 0x12241fd83f90f3a24541c980270f36075403580fd10de03b413b8127024221942b3840d09f50a2e1d889fa821b1024086828b0cc1102632e84b30c4214ec2c9835f0812230c08685510cc112ce0b7865d088a290c08684318a8a1982086c4090c52161c32e810d0cb2127c0b784fd0fb21eb42b68615044a155c2fe8653072a19441af854b1512290c222873c881319740b7810d0cb213f42048661093e10c432884b3088a1bbc37a8a890a92152c32984bd8b3e26ca259c4310ca2197408686590812198424f816f09fa290c05a854b0e4615241b68653072a15cc10e827b0b3d10c632e843110aa02d2218c65d02de109e22283928813109c0b784090cb9109e2a28a4288131114377828b8a8a2a220b7c65d02de0a2a1dfc041121505be32b816f0cb6109c0868659077e1bcc204428b8cba05bc32d8657021a19641458409836e17f2145c65d0c520a2c0b7865b081216341db44098cae05bc32d810d0cb221fc0b7865b021a196423683b78a8a197a145c16f0cb618a43308587029e195c213810d0cb20a2c1db83bf86d20d7c35d43b782de1c942f1865b0c521dec2a586148517195c0b7865b084e04341cb865914d6197a128c5fd059a1d920c3c44f0a7505be0b78657021a196429f853b0832113c52180b50a8a07143f5866082df0d7c1b4863d0cae13fc3288297081200a432983530ca2195c1b4863d0a020a5c36c86610a8a2a24521844f0b2504d60b78650821b094431e83b70a8e2a2408689ef148604d422280ad030e17f40e2894301ba196c314872b111a17220c3c54715120edc08689ef0cbe290c09a80ad0cb618a44a287e10c2904d632b854715120edc08689ef0c52251430a8a430cbe04d42a68661030e1fe432d41878446160438e413584a218f432b842d0a9a1944014865704a218f42a38a89076e04344f78629128a1854521865f0cc216041118431138e126c23f84b3089e04d425e410d830e0434128c3690a8e229452141878a8e1884544410d897e061c32d863d0a8e10fc2e483b7077e0374128810d05150efe5218a89077e111439586ef0c510efe21f8657094210c4328885509c618a2128c5470cbe15fc5448a4302e60ffc1fe81cf08d2111431488330f65043600381870cb618f42a38a89148610fc2e4800b04ee0efc0b981c5039e17f4314810d059a195c2228250877f154c32981870cb6151c32f857f14862a2427e83f5077e094444d873d09360d7c4218650877f151c1df8a88830f151c5218a89004e113c2c9854d072615540c3410b8356042a25ec47f114d121e137827502720562209c7d90c290ede2a38a43090e0edc144845307f10ede52183b70cae104c227865b097a128425fc54d0cc1102620485fc897b290c209844f0cb62a241db86570c7a10b432f854d0aaa198430a857f0862194442a862904461c72218c4ff0d6d104e54483b7077f195c31e80290ca6153433083bf072619421dfc501052e0e543f483530e9e16f21dbc5471512290c056865b0cbe15342a985550cc2194c30a857f076e18a40f4814f0446104c1df85408827066c12c43bf86be1c4432843b7888a1bba13cc3190176008a09ac4f109e60cb413c813508cd01ae0358413113a2adc40f435b897a12fc011433f844a1c4216ac1c5120a007405c835a85a303ec43d841083b30aac051c33f0691015e1a683b70691009601f8ae908620d4c1a683490176076403483ab075a0094011805710461e5420c844b099a136c146819b038219740518ad4804b197401f800d06a610c45748349069a02ec0028825004a076416a8a29014608242b38779077e0b4216ac03f05aa2ba41a98431069a014c4408419069202ec0ec806915a90b561a9843115d200fc1a4834d017600140ec82d4904b076422582d5801a0b52012cae906a610c41a6803f069202ec01281d9888e208a012c02515d20d4c218834d00a6000c0ec80d8804b000c574835308620d341a480bb007e003441184470252009417e8830804b00944e64129825203ba411c85d062910c657482a5007f00fc32e442f883610bc2184197832e276a3f2c1fb046a09c23cec36d0dd11e661518876873b0e742e747818c2e05842ff477f838622ca3bec50b15a91d56199875483ff07fc1e84755875a1d5449e83d9003a07fa3aac3330aa20d741d6824b015f0d2c1ec80af00451cd606a81008e2b1124008416b889e12243a983fb0a7a20440b585668db30e543f4467b8492008a2fbc62909df058c05a81e702ca28cc32a440d89d620921cbc7990cb5047e08f8172844315f44ed40ab8b061b0203cc079018608841cb804301550f3e19982d085eb0bd417d83d6833b067431181610c19012602680490f1600221dbc34701760c5219fc85d062a02ec1a6427b839e0ae438180fd01b1094644d824d9392104a107c8d311c2013428c420187a20f640ffc09d01a505de21b853082df0e5439a411981aa036642b80251415016e13b877e804f112437787550726164c013854b1185009e22483930b261d5437780270aaa230a013c4490b26009c00380d900b6198206cc4490982104408081430eee1b642bd40c58cc201de2a7816c80b702b422485930dde15a40bb855700b60944062405b889214ec3778593004e001c3bf81770aae1d541c98569049a05bc154827b000a016c29e819b0402))))) (q (q (q (ReplayFast.packedGroup 6 0x144c19c44e38a26209a217c51507d102ce54b80b2848b1cc412241658a2605921b3ca850ae10976034825c869f14ac21741778a1605da02dc00700b50c1e2c38306810b10ac45840818a42245a03dc52110850026040800880b301ec0044053810a002201ec053001100ce0198008806b00d40044005800a00f2001c00300b109162e786450d16138c3184217875a085c122819300aa2852122c2490e4d085e0108217130e09140c780cb0205091610b801f130e283448242178efe013c4c0823d0492091c12289f70e4e22141a5834f141a0d9c08180e913fa1d344f5854502e600e439d821711b90d3e1508365069d136e034831e897f0e441a041f59532196c25f817f09b617d4307863b033e07d226dca991066293c2b644bf897e219c35244bf8cc2235431484a1105d11e643185c5035617e21d3c1e90ac504e613a813904dd0e2e35287dd0a461832041c08300110e0e3a6803702e90d1e14288a086230d743b142cd859a081425f42cd8322258c13641cb811210dc37b4139827228220adc41902b502f60e5836711761acc05e885f059902f61b386b3055a22ec05e87ae859b28b41a3824e858702f436842818a4617f20ffc2ab081d06ce29384030bbe17d4471875882a3034c494831103fd048606980b113a9045e2f782c30bd1042e08585c5035e16fa085c1b30372177a069c9d509b6034a070c0690cc2195c28f825c8127152c1c582cd0216024c224812100d2195432b85e307ba18540af80e111b21944087c5250a1103862a586150716048432a80931466178c224865708aa18f4034811704aa106426f85c9086206cc00583dd021e03d41f680e107060544140859087170b3408b81c90de6024c10480990716159a08bc2cd022e14342a5812108f1045e1d382cd0216045c04984490ca6195c48d86510b9215144f386608a0f17ac29285e48a0b14543f743a78126115431e42cd8a0e1414166809308aa048432a863d0bfa18a41ee85ab0ca215143df83a70cc1141e28282cd01261154090888b0caa18f42fe887d0ca1141604984490cad0b3604984490cae152c2fe85c90c2a0b3429381ab0e36151427f43738b56179201dc37300750e2e1e5848484a30e2c106410b8a0a024c2248657024219542a282510c52042c06e8a33039e08240b942518cc2141c128410b8126112408b86570a0a0b342fe84550c7a05b420c888b02161722282c11702da14142f1850d86be1c92282c11702da23642e481b30a0a048428386290a9613bc30a4505822e21040b645018a0a0cdc32086010b5619ca27fc59f0cc113f6386867c88f313f432a41178126112401440938a760db429d835f0a8a19842e480930ca214f40cd854b0c2a11e40e487f7022e17f223cc1210a9614f40cd80930c2a13fc23c85e889ff024c2a584fd8d4e18521e4c9130bc5024e48e853d0336151c2a585450242071401385fd039e07743f887730cc20f2427e80930c2e1864309887d0c35024e04987fc89fb172c2e885c70b9e12ac35b44ed8bea1a1c3e8862488f318bc0af84ee879323ec30842c78bd218640af85f680a30144004416b88f219c20abc7c10c050486227853b02ae113c24483fb02420fe4408856702d614f413280ed0fda001c16341578912113c27d84f302ae00742648147028a15241fc83fb01ba152c0b5853d0a76066c1a9839306da0f24034816d058e159c00281e500b206643fb81650bea16fc2f385e50f56176a0abc489089e211427985470a8a055c26e4137828a04dc27944db93aa005404e89ac878f11443cb409b847a064404d828b143a040c06a897e813708f439781530ee2125407c826d078e026c4b7873b0252256a266c153047e09ca091c123097f27cc0c844b38fc613da24ac153140112162b289b51021104e06881cd041209d43c781550e3e2044204440d81a20dac1ed424d849a103a204c2090acd0fce0a781b904b10e5e250816e8407001c31f41d588c61ca20b7c5870fb10266104871f09da02640ba4157881a075209fc12102ad02b60ab84f480d302b4566854502de02b432b8acd027e198420480690406082430a86290446161436b4069890a02b409f8397159a14ac03483f30c5219842c2816f0cae102427e841287e707040b983f301d6248a242c0ad159a05bc32b8661072e10642fe854711621962204c5470a190e5e056852b00d22b341cb8629090a12242a284090cc112161cb80ad0a5601a4566813f092a1214108c8110fda159c1988210890b02b40b78657159a0e5c31484fd0cb6163c24286610942104e2a58412890b02b42a28acc872f02b42958069159a04fc1cb82090ace12544084397815a2b340b786570a5601a424284890cb60e5c2a486530a8a152c3308583097d05be056816f0cb62b342a285470a92152c330852f0ca618542c184b30c5212fe0568acd027e13f436b8843043a167c328871303821d443bf80cf10be00ea259c58309fa1f6201bc0370011125624a8924881302b4566852b00d21214234865b0b1e10f429787b282df02b42958069159a04fc22184890ea620442b3820904221e343f6410d8582289a056c65d02de043432d8409151202b452144098cba05bc086865b0892102437780b5081b112424483fb0dea1bbc4d88393122a131439a806a881319740b7810d0cb6009c05a81d58892) (ReplayFast.packedGroup 6 0x36c02287f114fe0fa42f14119957a02c429d8455008a153c08c8183067629043f88abd0fe504662f585e70bb60cdc4cf410f8232036c2a88615008a02c42a7854d0a8a14ec29f86f3123610640c482470af60eb40878455022f29fc0cf81170be5067e0cf87c3040b0c8c344419f922618d2087c6150de608dc20c817d08b2137c0cf810f040908de33286670cda11bc185410f866e043a102c9130c59043e3798abd0fe2185408789130c61067e2f585ed0bce141c42d85e5053217820c4c28b0ae209240118201065a0cac22c41198aa218540af85e2822f177c497811681b7153402280b10dd2036c3798545023217b434b81890d25046605880db0de61ba4022854d157a29fc08c85df064618d208cc5510c2a244c2a886150bde262c2f940db8162036c37480450a9a1b342ed40db82fa04640d280db033e10cc2ef41198bc615142a886150a9a0114058853b0dd2106408c41ef86ee19a20c4c5a70c65060e33b83230ce9046653f842f10b22342022c0b10a9e19c408c85e9031207bc102857b07220eb4331853f08661bcc19b819b0b9a180c02285290306245443986428307060c33e4205831202c437986030a76106424d82050a9a15d411b86e9122a134c14e89d4846f19f43f88852840b07bc2a6867f0312153c33881190bd202c401083b10ae2154418d84d10a8a18544d5867d0de62af40af8663109e180a0f7c189035608fc145854d046e185408c85e90162151455e868514fe07bc29f83210dbd06ae11f824100460a2c058832d151d06260c480b1112e154408c82c68313154430a81ab016206220d5c1ab0a8a1a120d5c1190c5e2a6c340858d0232278c2a688608233151434280b10e4a180c39185510c2a046434081898dd213f208cc7e10c5d02c62a88615023208741b68595016208f42e482630bf902c61028189004e0da4058835f06da06ac0e2834301b21bb407886290eea18f42e489750cb506ae1af836d0aa2230a058c2050312009c2a6855102320da41af895f088a15140e281cf085a116c36882c3076a2adc058849707ad062610285510c2a04640d5823d048e092401184d10c520f144af81890fbd0f161e486548357154408c821d06be0f142fe87f703550f161b685c8835706ac3628650876b1e3419a420586be19442a28204848b202432b42058232081412382490046153411e8551043a0d7c1b4836d0a9e0ed426f832d098e06f420c85c90cae196431e82450ca50ed630a854f14a607440f483b70b1a0ed41f985ce876f1cc434586770ba6192434982458a4a0a62102c551023208741af836906da08142fe861502c229042b480c5125a066c23c81ab01b614f42a687e70b9e196c2e38419048908161af8569018a0da41b682050c8619f430185b30b99098e0b08262840b0d7c52085510c2a046410e836d040a173c302804502c211d2102c5510c2a0d7c2b480c5148201a420f85fc823315442ca854d06d2046410283c4876b18f429283b5076d0f1631e83b50cae14941dbc2970f8e19621dac4df0e610d0631e8657048b28fc29b4205840a04642a6836906be09141a0895f0316196206dc0db0b7e06ac2ed43418a7219640c580fb80d60b54010801d01f621c441d88f285ab22a40354245876e04642a68369048a14e40e486290572126c31e843f1442196215cc9a90ae1091629e819113ea12fa102c595040a14a430a836d06be091415c83b50b2607143878343088a036215cc1cf12be09ec2fe4245840a109408c84df06d20db41af8a4105720714387895b01ba035416a8103004205142bd83c5048908161b685c906a60db42b4835f018a16541a084250c2a195c10286ef076908161a9836d0ad20d7c0628595068208142bd83910d9217f2102c539083204641db855b09be153424d84d309a2008c0308159819209bc139820502b10d0615c81c50e1e01044ad834101aa0e4406c857b12be240225fc40b0ae1109608c85950a9a15a41af80c506d20db425f8537084a06dc2fd45378c8e17442d98606897f165429284030ad20d7c062836d06a60ae40e2870f0082256c06a8103028a12fc2bd442d8406093208cc65b0a9a046432c43c3902e181a08cc1190cae13042b8857b08920f0c3bb41198c2a16542b4835f018a0da41b6854f0a6e04640e2842d02be01a41f0810e885b14942f385bf085a178208cc4030b2a0d7c1b683690a6e024c2a7853d0832113c30085e305721c3c08c897e8c03149432f89d90ce2173414c86428a6f0f8429286150ad20314034854f0a6e14942fd85c10c0210b621682988c8303dc400463f8f02201c2ff429980160a6230bc3af0f49184618d84dc814b08a405245f782ba1eea1d9c3b30c21105e1aa8530831f063c20b41ff88960a943d385f700aa07fa2fbc2a51469029e28c80a70bed184e0e4872c8c23090450e41ff8a3207fc01e45f78a32008c0a984f280930aac15680488b8b167c32f45ab86d6129a2cfc65908de19522c8c0d10929163e4f7826f04da033c0aa80188ae30a2c2bd41378982110c46589bf026e1cd22b1c9b912de0a2a2a1c991032115061cd82290add101e0e485428687071407e81910dda000e05c8002857f03540764299880e0d5c14b83370a4a0d0c14c8043057d149e06881c704e51436011879f05190166028805900550b1e08582c68673)) (q (ReplayFast.packedGroup 6 0x8f40e380d10a4e048c1374095841204e40b94067844e12c42b64045802e124c363402d8bbe15a42f78587005900163df888b0cb60d7c00580050726011448d853f101a066c032854b0fee077403385df0bb6161c38240678c2a019c31780798a8e0c5a033c0690b0e079c38a852302ad01960058660808b222c1c9800508b202f455e865b0016293c0328615071601e40338abd008a178a03cc6030bf21af42ed406580ca002c00280790cb6019e31d86870b4e17d2032c00b000a01e4527865b0aaa29fc03280950baa019a04ac3170bbd01e62aa883480cf0c1c2f640658bd218bc2ea8684808b148c0084005872611141af800f0016222c48d806506960d341c883ab0e7e0ac40038067000a03341e0809507fe1b1c0938567149e01e4022409588d21c2c0fa400580de0f6c0508004808b011430a40798aaa0d9c34f4067866a0be400b86c680cb0d7c29f806700ca0e444ea83d9061a26aa032c91b1116111432d800b00ca152c527802d0016222c32d835f088a246c020853f00ca152c0cd8939149e0d62032c00b153218540ee80450a8e1fec10c40459532293c2da817f13ae00b62f581b30bb5002e0588045030e14ec29f8453001600b4380806700bd00b6022800b123602c40c3865b0c4214fc0e9853b08a6003c0cd86f11482019403c85510c2a1fdc05780950c0a170c2f5814f00d2079c0b387a3005a095a04ac419093a0f8404a40af8aa218542a680450016246c058853f03a614ec1f2854f118201a40cf4079808a002c48d80b10de2153429f81d30d12154430386330df21852032c54d0cce0114005891b0bfe02c43788665030e01860db865a801702c4022853b08a61bc40c380610e461bcc2a6800b00be16a4069854f016201140c386f10a7e14ec20c845300c2095439185450de615342a8800b00be01941c88a530b521fdc280810f0c8a173c439860480cb02c402281870a76114c005805f00c21bcc39185510fee153412a853f08321bc42a789d5125215ec10e806500ee01e4349810f0d1101e63fb819b00f224b4302407980f2196a03bc1d50ccd01960588045030e14ec229800b00be018437985450de201dc369405f875a0d2402f89d480171544030854d0162011437985450e46095429d8453083214fc37881870a9e030413080c9015e15ec24d800b06920d2c18d8262801702dc0f5865b0fee066c08786450b9e1814005835700c902be058804500c21bcc39185510a9a14ec22984190de2061c2b483ad015d043e03c86470786174203cc3e1093a0904289807881a7199c33281b70bfd02be52085a900d203141a086670c7e199203cc3e10a021adc40388ac80c3153402280b10a76114c378818700c20eb42a88079024210140a84079875a0114058853b08a6061c30b89ab01a60c34100406180c2011405886f10cad018602280b10a76114c378818703a20114058853b08321bc40c380610cce19a4231814f021e27fa030c0af008a02c429d84530832061c03080790c9229e42a2864c821f16345354079815e01842a780b1008a061c378853b0832114c14b807881b711b41bc40798a4a1f1c1db4061808a02c429d8453083214fc0c3854f0cea1a4c32385d1052e002c1ab88170c0e07142a885ed0c2a01e42a286970b1a144c35b8061057a16dc17588ee815f011405886f114c9018625284a2808b02c4087849b01b61c8c29d8419008a1534013854500c1011606d80b10a761c943918117015e043c24d804508b2024c26484bb09d60a2c1e8837d0aa21854281859f0a220e9c3a040db822e02bc087849b008a02c42a685450a76106406d8245046d045e05780450162045c39185510a9a247444a86f30fee151408c81ef0bc9045e0578045016215342a885450a7614fc48e88950c2a10640cd81170e4a060c4b94147828e1ed2057c0b1075a06ac50d83ad01620d2c0d58393089a02c408780af0a7e0eb410f8023099e15142a88a7f1356185416283d107b20df4033820110aa2af42f187cd0cbd087e2a68404835702c40878393015e0eb40d584d309a21c041ba8022835702c4087839308b202be1d684c9098e13ac057410f8162154408787230c421c940d5821f075a15ec4d5812104960d2c01385ae84c716b4158421f821e02c439285fd021e02c439185510c2a01142a7854d043e18b43158633066e0f7c03485ba843f0a644ff810f0c420a6403b855101621c940d58723008a14fc0cd821f04c6009c09083910a8a193443985d6853302c42a8810f0e4a06ac3918621008a14fc0cd821f04c6009c30a87e10cb5098e30a8665073a18c210fc61508060f74313821f08060a620d5c5510162043c39187250a76106429f891d089a18840d580450336060c131429982c224b2131c545130906ae05883ad0af626ac1a582c5017208020c1c54f0a2218540c185c315ca15340cf821f0b1a29d20cfc62d0bf218ac31983371529060e52081830c620f8c2fc41839482060c30486410d15060e288898c821f036c32b8183016214ec08780db0aa21854022854f07ba067c22c8093035615342bc82411482098c0c4866c84c70f7428085048483176c1b985e0833f043c2a88615033e22ba090c57b08b604820cfc045030602c429d810f01b6154422c80930a9a0c940c4c59f0f85060e2a2854d157a02c429d84550832) (q (ReplayFast.packedGroup 6 0x1c941af800b0ca6024c05e86610b0e05bc03d82e7111d02de0058547012602f43308615016e181c183860302de002c40e8427153102de0058547012602f43308587058901e632f80930cb5001603b80610cbe024c002865b0016198430a809300f2151c05e889102dd01e600586610b0e058c0498393088a0382002c06100ee197c05b861502be058c12a8005021613ba03bc54b0cbd018632f854b0cbe02dc0058661012618543148547017a01e407b807706be210429f87f703360184301828104560422030c8410726151c049844500c104260c080410dfa0d2a030c6590bfa018432b40778cbe15240b6865f016e1854314807901ee002c0028661021201dc2f485cd0cc61c843014077801620742a486530126151c05e8661000a03ec03b8395134e17042fd893b0c0903ee22280fa8213197c05b862900f2002c2a4854701261bcc0e486f506a6195432884451036194c05e8661072a15cc10e83bf032503de00585490ca6001433080930e4621540e7835302da05ac321866301ee16c40f381090cf905ae0e78723012602541e580cf0e16102207bc353000a002c33086030b9a198c0b586c880f31524329854700f2215407b88550dde1c8c0e783e5000a024c0f38459021302541a183cb0252102207bc6510016207404980bd097a198203cc5e30a8e196404983230cb500b600586610a46224442085fc800b024c1b686210cb614fc0e9802d01ee152400280790bbd0016049865b005a03dc406836d0a7e074c48d80050dca18842a5800b0ca619842c3881d0c2a077408481b78e221792084c5150e2900b61b6853f03a6246c00580930cb61884330854b0de2151c30a802d0ef6177207bc36d0a7e074c48d800b0126001440e865b0c42198431785e90b0e0c4c00586610a8e155c33f816b0f5902de1b4865f01821bcc39c853f001619842a580b681830da429d8453001624543308093066a1c8c2a3833f0182152c30a822b08d6176c3e186028183024c48a8369001614ec22983350e46151c19f84190cc20d8c049891506d2002c29d84530a7e066c19a87230a8e0cfc05e84190cc20304303867f0bda03dc07287c3127e138408440c1866a024c48a83690a76114c3918547067e03040db860281830da439180c1012624541b4853b08a61c8c2a381b7067f19f443c868a866b002c48a83690a76114c33080930a96151c30a80bd0bba0cd433e868b060e1a2219ac5dd153220e454c816e85d70efc17543258aa60c1209ec13d1005035606a810286430aa40c2431b8d5e0a6218bc48b0e950a9e00c89ef014205d213ec2a704f902460378091005506f622584c1044e06f2189c8a30c290b86290858105c212bc2b5430d86260fea0d5c443035500f601e89048617008426380ac860b02f42b642ff8042007443842e7860e199a0c6c18d005504be49b8a72823b091c33d40a98ec21464502408f8846023c250851f060a15aa047c51f0f5a108c09782ff01521ad428584a107e211942af855d011e0474173859885ff12844a5412f8942139409787a085df277c08242eb8a3e264c0ca42e188e611c42cb42df910e120430542c981d20b7a08cc1cf11ce0462163c5c90ca216cc31e42c58d7e1852161c43711790af61b588c8800706540018190853b25044ce426381a20d9413184a681df25dc077429793e2006211bc03507ce01c20f5c3e70695053e0f5875d029e08dc0e68297053108de0e6814f052e197c0a8c5890cb5053e0f5875d0a560a740f5814f065e103417f82370eba05442ac83c7058601a40f584f10972277c15e4151839a05440f5814f065e03441b583d9081a0bfc3ae81f904de08d4011831d09e20b0e20c8069057b197c3718660829f0dac11b80d10eba0af4253814f051d0af6295829d94520a6211bc52b046e08b42a48a29046e08b43ae8298846f08dc0e6852b07220e941d4802302a20a7449385470d4a266c3e785570c450a760e683a50752008c0a8875d0a56156c4cd829980d22b5421e865a82a30dac068833302a2129a11bc75d039a07ac306850b05322b5420c8437046d0a6614c860c83d70dac0f54237887a180c11b8608852f034414b429981a215f42c4860f0c120a5e0bf822c84c70ccc4dc81510f1107ae06881cd03d60252130c0d10b55095e152835d05ad092e0aa8810848b202c120c5190ed508de1e38753051d02be04d80ae84530ee4164422788961dda10fc3fd04ee1b6a10cc0c707b5068e02081a2840b15f418f41f585fe12ca0f7c493081107ae24284a683cf0824538409b8382026c0968591051507563c6848b09e103b626c80ec83a3142c0d9c59f0ab906ae23f88ed0972154c23382ef05c223120cfc1cd01e5060e036807106d6003a0bfc4cd0515059e1b0899482af0ecc053412d847a1dc42bd84c7025905460a980d101e609cc0958a24829f005c009838e824f06b43074123851a1e4c0c94119922a0462090c33f0bf9046647c81a6822f0cbc14482d8821f20fc32840d38cb6196444887ac816f247447a8453089a1854005883d0336034c1b480b70a3e0e5c31440d380d22a641d084ed005a034c0f3862881a700b40088587105217dc31740c38452030c39940c18646176a05ec0bd001614bc34c40bd8016198424f865a816f14ec39c84530bd619f42a382050d1502c622089da815f) (ReplayFast.packedGroup 6 0x1d52047c46d011d0b961b883bc85c30dc42ac42df86e20e3a16ec37105c9020e041865280ff01fc32942db85ba194a167c3a90ca50b1e1d28652857b0e8c32942b78712194a159c3850ca50aae16d865285031524329427b8aae194a12dc5530ca5093600382ab049907d617b81f482b300740ac4185830a0aca122c44b04890956140882081970eec065408f8b12023a118c2bd059d037e21080de84531e7c11842138382084a112c447068d07b6261879883d3111c49841db898226fa0b3c3af02cd01e645f807883af135403c41cf8d5a0302086c277021906e61bd86528003000416f41af800210ea0c7c001099500fe000803e804b0004012418b800222aa059c0010165061e0008aa282db00044254161800228a20afc00115d1057600089ca82b700043ff414d8002076a09ec0010c6d04660008694821f00040eb410b8002182a07dc0010d3503de00086a081bf000433540c380020dba060c0010cb9024e00085f08103000422e407980021a32032c0010d05018e000845e8083000422b402f80021aaa016c58b0d9d00a656b8530804f0004526400b80022ba438b40058af208a426480228003000401680410c2a002c42a886d1122172400285fd09fe058437f8474800b0014016800110da002c42a88910cc2073c014802712be196c13d857f043a0c942bf80650ca100a601680010e4600bc014865701ee194a016c02d00820014005866100c60202016c02d0001018e031802f056e000403c80930cbe000403184490c3a178c02080c30c29018e01480c10cae002c330835f0002147c031843301bd018e002800b0cc2010426f806281bf010430a80050bc6196c0c380c38d521952060c6570ca6002c3308651005e000442384330b7900be31e800b11f200bc06080c308aa063c0d340c3889a03060008369080d00be48a802e8103196c031c57f04b900be48e80c1034d006e2a786528003000408786288003010430a800b0cc218a400d85e302161dec32d80010f3a1722000c00500821854314801b0bc6002c330877b0cb6247431e822303d206bc12c814d04b6057c08580c30dd6224432887190672138c1ab85a101be00bc03181ed0001006e00280410c2a18a40f4800b0cc2088c31085c903720204002862901f618842e481b906be010430a800b0cc2088c013801b0cae2a641f740fb8c5203ec0d281b90bfa246c2e440fb800a010430a862903d2002c330822301f6009c04040fb8c52194400580410c2a1984111802900c902063dc865a80cb1c44329404180ca00142898081008217f40ae80fb148215542ab816d14ca1422032c0650c5210cc2f180050ab6002c040804101f617f42ab816d0cae0464163406580ca043e00580050b021982032c065008217f411285690102155428740fb8102155402085fd00160e4c33084190cb222c432b40d3861a01ac17f81008103001400580410bfa02043148661044a1604291855701a611241c9810f0add034e02085fd010218a411285810a461554182408181021bac04085550cb2196c1af88550de2062a040c915008217f432885290aae155432c80810a96002c013865f0cc2196c0878868810318f402085550cb2178c07d865507be10e4191842f0cb6167c049865e80bb04f428b81e280871b2c02e81e280831554005818f0cbe19840208081008609541af801b01a623e446781a680371ba4392801b0bc5034e31e86590cb614bc4b2404380860102040c6610b02010e4208628808319840c7865f0aae194c0b68651008216042bf86290cb61bd4379891f08920d4c31e85b10cad01062ab818f0cbe22443288661021e196402085e302b621a432d40418aae194c0c7865f0cc2043c06986510cb20104040865a8083155c329818f123a246c31e85c90b7a242c2ab86530cbe0e04020804305c2184c31442e185c21752069c6510cc2034c183815b0f92178a0adc91d0c7a196401385930cae1fd40ad430780d218a447581b2860306544bc890485cf03f442b870700690a861508022858b01a44ed42b183820642100c33306ba08020dec333037908fe1aa85348463071c091420d89ce13a4247871f041a0e3406782710daa0f5a115c483135d0846199845109e107be06d856707d61c7a0e9c32d0662008c4f78771047e054c57841c98476163a0e2c47b0b3106de00c881103dd05061be8300822b078c0a08114831f156c00241818912227c22180eb042105be0dd890e82d703440e181f9046209ba085c01b000904260a984e90ae103d60e08331065a1e7c2c740e38666129c06dc4911021006e0148657003618a4071844f01b6196a071c6530016198431480db0cb6061c1c9891d06a61944423863c81b7002c330851f0b02058c26f80db04ba155432c401b80161954014865302120dfc1c086610cae18a42c080f501c6165c28f85410732006a084c00b0cc21f2431440f7801619841a9835f1091038605083da817b031c0258072816f008c19683ab043501e622283930dea03ea03bc18f06a1018602a810306a2001c15840058cbe018403b800500f202dc05e85e90016198418385470bd902f605b800b0cc2161c30a82230a92194c05e8547072617b4222898f0bd502f633085870c2a088c0db40b78016198430a80930a8e02f405b8725038a0d7c070895f103605ba070c5470a92)))) (q (q (ReplayFast.packedGroup 6 0x1fdc02c811901a200042f180e50c2a021432b81cb06a6038c00782ed12c205a2071c05901a20984199844b01c6204410688e8823319642a5817d0fee0034000856909fe172404286c50232195c32883330896095a0dbc655036e046c02c80d103960d4c2fe81c7092a121413083d50f122b5a0dbc6590caa0ba400684370232072c1a9815f1266178c519865707be135c1f6829304fe0f3a08cc2e9007e072a07dc11901f5063e02c81c103ce0824158826d02aa25b208cc32302310606064823b04e504e6119827080231514008413181fe14c2085c9030c0902ae07f8ad4812b1e7c11f403b828603544c0402f8f3e048a008c661005e152c00881390215004602c854b00220344085818f00b10046008802f0a96151c0af865b007e160c19084ff059500be034802f00b202ac01d80d1038e19e4027800f06221e7c29381df147100ee008802f015602541c6803b0a96042a01dc0590ea20704012803a812b196c2c1802f035e0c1c02c875103ce070404a84090252033c0d8410b8cb6160c044825c8157004402c808902be196c06881c70b0602542a5825c805f01a42a3810b005e02ac00088190d02182434989690d1502ae085802f00b206040558130831f073404a413191022062085c069035e004408580011032196a085c059004a02ae0e680d101290046330810b0262152c0348089031e04e40db8583015600420dbc0690d1617bc0da8902831f151c09880690302160c360831f035a18120c0c6090d26021434541318cc2196c2c1810b02620c8416041318502151c098413980b208240f381c101d604e406781b68263196c328852f0261042e33081af02161a042c182c4821701a4085865a8263160c03d410b8b06231a02cc54500b1037e25c89be80b303042a38058818b161457a861b0bd612dc36b813102f5016633086290b0a063c062805901be152c08540df8912227c221813f01be060431440df86a6185c06f4181830222242c284da80b301643144255883a12ac28e819b05d501662a580590b0a042e04487f506790166062818f0216016431481ff00d216141618aa6835300fc18f4059818a063c08581ff0a9601a4161805902de0094298410b8c520a042a586150e921942062c0c10a8e152c06285b50c5203142a581dd0b0a143a062c0c5031e198403481a90912042c22187d50ec224cc3148585063e0d4c01f80a304ee04343bb41a9926618a42fe858500d206a41618ad4818b151c062421980d22392062c54b043216d419a810b0cc2063c062854b09120cdc12a8210866f01a4124cad7063d08660c780c50a96227c06e86290216037c26d85850c4a060436185f481bf12241a9815f15ae0ccc10882490a32204410c40c581be01a42a583350d0e0314337860f0d32224c31243358b0a18a206fc6610a960774140871101be198a008c61b002217aa192c10b15a90c861ae8447054a028a18ec2bd06910c4e56a830d837618a2185cad7069d0b9e1678022831f030432d818f00d21d5c31442c181fe0b1215dcad705890abe19b8958822322442f283950221095624d8254827b06ec31d410b82161abc09e400381fa000a0bcc3ff129205e2070c019051e05d406180e0851b0e7c39d41eb86c21e2402281ea84ef1e2415d404586c20762003c007081201144d7423f851a08fa133c33308a21d4c3f64265821a1f5209fc5191352008c196813f09e9092e0e1852c8493110c37088ca802f005c00982de8153110c054419189f621141e68190848f0acc15b8018847f246401141a587ae05b413487d683231e7c13841578a8a1e2411c8153047e26bc2b3833102ae06941a2819104ce082a11fc3c10aca09c20f1c33308a20f1c27d824b135d064e196831d09e1055e19881930332099413381a502ae0f5a0d2c153028a13da0c5c443014d055e19886fb09ee0c3c22184dc81ef0cb416383d681d3014c05f40e786661f5a03fc07f0371035e221815681630f1c3a9883680c31dc40d2802300c2244202dc44300b60fe2022c287008902b6465844301ce035c3c5801900fa078a02cc1c30efe050c4c0804f101e0b9a01bc84d01621f142a685450b8a11a42f180f709a6008c02c844712560a1414483fb01d200da02cc5e3016203dc26980230c96009423480ad0a9a151402c80ff047e0ac40c5423f8c960094269846908160fec504823f03822434397423f81fe062e0b781870a6903fe21e84410c9103de2f180b101ee1e542b840f781ee008c4d480ff051a111c0cc81c3138903de00e8570806f03ac01b40ad8982076c4328443135203f41fc8753004609dc55b805105821cbc056405988d203dc0c5830d0982076c4328443135203f41fc875304ee08fc1578023078e00de00c803700b108fe18c8a1c816315142a6823d023a091c2bb8249016203dc0c5830d13d20c2a058c11d049215dc123823d043a15442a2854d0bc617144f4830b016208fc333846d0cd908fe11f846d100a146c319423f830e10f431c864d037608fa058c54501610c2e4328443064102c62348313064a0cd4058830b0cd10cd618586488163162c285835501610c96185863486271a74185c32d08861d4c185430d823211b407d430785d22b520d2c4c70fa5042e0dd81a502150c1607e8542828726040a1877e85ff033415b83d2859b070416642f786ba) (q (ReplayFast.packedGroup 6 0xce221833303da0dac11282410096090c12781990246014c0c6803300861b72032c06f008e056c330806703260194035808d018101ae0ce87110249019602386610666056c0378059014a110c033811102ee028c060404780de0164052807d013a011c04b823b0192007c221806b01fa03b446586dd043e0194274840e80fb0164052806f008e025c064809d03ce08ec00f8443078e1f940fd8155003201f408a80fd015a13a44de409d80b20294033811303bd025e22185190ed626a443280c300460aa418c8a0307a20f64278809d0e75011e06881c7092a011c00f8228808f110c28c80230822219419680fd055213c4023873b0066060a037c059014a025c0ad80e900de110c086803f03260c7c060410d86660d741528a1880df0ebc00e8443041e0d84063804d03d6003c037897b01420f52074c0bf00b1038e221826509e9025e0608067014a19842f18059017e0ebc064801d08861d840c9810d0466025c3c181e705ba03a408780e303ca07f40fd833105ea06a439d8140835305dc2be856081d3015412780e8821b016405f81290326110c0bb820506a618540ec861e817f110c3b08023062a1e2c3bb810d116d029606080a50cc1025e1d780c906c2013410d83d5017e0cc404b81c4814b029432b412981920ccc09441a18cae10a431e4129875e0d741ec40b382ae04941578128811b2b5c102408b8116195a042c35d0666129c1e880cf0f121cec0a980e680cf030413d86610bc605dc0428067011a056c02c8193016505ee0c980c481670924221833301471854314822302f61f640a5849b12a22422042c06700b2110c0518085011a056c0c981a881470d84051408d82ee02cc02c81930afa023412440b382ee016422180b3016b02141a9803f0147028c02480b48227110c0d5847f0342044c46540c582be0c7a033c27b00cd0296045817680cf19840608067014a0312104c15b063d031656b8193018a055c4a98128818b2b5c059c19304090296033805906661144052815b02ee1edc02c81930c2a0c7c1a9815f0c52088c3a387d904b20e4424d814b05fe288a052c17700b2064c2be808d86660c7c0af822d04c20e4415b82470ad61cec24d808c80cf0824033815b0165019e10487b702b60cec0c980a515aa10ac344863115ea019c10640a584121edc0ad84df0326118456a842b0c620294062420d814a23da104c5e302ee01640f782bd032615f418f8353007e11dc30a41ef857a05240f782b70e7507be15e814901ce055412341d795aa0c7c21581d681f711fc07d41e783561b2c46641e383260c7a00bc39b0add0006000801683bf000417041c580020b7a021c001008506de00082ee836300042e241a78002274203cc00100f1069600081a68167000405941878002061a082c0010209068e0008a4282c300040b0419d80022b220c9c0011511056e000815a832300040ce418f800212620c4c0010c1905f6000863882f300042eb41778002197a0b4c0010d39055e000868e82730004352412980021932092c0010cd9046e0008684823311f40e2410b8b361a1a013c001083a009a07dc35b09e213cc196874281cb089c1d9876d0ae1036e161877c80cb033c03240d38002009a049c333089613c202cc0c1000201642f186550cbe196c2c4887480b30304000865500b2195c32f85e30236024c330854d0311024e000841d0b36197a02cc0c10002016452180930bc613040da80d30c7a195421a84170ca21d7c1d683610af217f41a5821d0345034e260854d08960dac199822709f213c414581250f0e0f4205ac2bd06950166060809900b2195204cc15f126600fa049c0010bc6198432f857d10ea1952042c2bd0d7101960fe813880b705dc343405985d2072a008c3211455001e04480c08003001c02c80010412019424481e3081220440aa80eb033e05e2000c001000f0044060400181820264000806500b212240f180070a8e1514072400780b61e143ea400180b2024c06880650132000424481e3000e26bc105835306c202d403485470216151404289070d1102d622180d281270264087809300ca122402c854b0a8a0944408848502aa03241e6826d144a094a049c05900ca026424481e30502151c2a28567135e024c072805900ca12244d783310ace110c56f84fb0f1209a4115409980ca016424481e3001e026406881c70cf2202c24a848515ae008c11581930832178c0da85328133019402c848903c600fc174806901320944408815511fe064204cc06500b212240f1803f05d201a414085470a8a159c4d783310126055c115826911fe13ea049c3310186069410580c904d20c3c17240658182195402c80650022104c04c80931102036a049c059012602d4106840881b7019400880590a8e104c2a280db0126072c01280e58cb2021633085fd010a195a06dc0650022016420984090e3e033c0e58353094e00fa05ac0590412063c07a82390f1207ba04cc0650022016420982810a8e08240af80b5033622040df81730126174407285cb081209540948099060a173a05ac06500b20044209815f0395024e1c680590826063c3a881c101ea1e7c0d889410e8a036c261890480cb151c05a801100ca03ec04940b58a8e030405a843081cb15142ec40b5816a1952071c2330046032413740b58a9602d40db865902fa) (ReplayFast.packedGroup 6 0x142c055404b807e017c56b40438146001200ec005004e002c014844304060074016804b00ce15f40ef804280cf11043274043800a110c04f82470406019c02180988097001401380290016110c101804b003b001422181db011a0072021c443057a093403b80430372020c39d406780ce01fa038c0bb0425010e22183f9013e062c16780c900e20bd400c401d820200740e98776805b110c04f81ab11be037a014c02900160b0c0454029805a0544014402d805a002c28582c30a62010c56b40a3838208f44c48159142d028600281c1032a1c0c1a8823b0dcd02760ad877c80db00140e6819f01a2054c0aa80f704de008c05c82cf00da05b401c838680ff00140e080f502da0b3c163850c80ef0934171833105e60f5c06480a680cf001415e81c101ea0f5c064851900ce08fc2c782ab1269019e517807680971f6c3be402d8fb600a606d800b801600b40058151000a00a4013800b0096111c04e8005038208f44c489f5128628240c08a168053002c0d780288097019c005c027001606f4005804b08d2056c285807c8097009c005804b0666112c03f409f8ea6001203fc1dd02b6022431485fd0c2a220c330814b0f6215b203ec8f10c51012e002800b02b6009c025807c80e3091c167807e80970014013800b02b60ccc225836b03860904182801d018e192c025880f00e20f4c01a837d053e089446281d080170ccc013800b09820392005c7db000a009c005809d829e01f202dc44b0a32029c415818f02a6055400c802305fa0c9a005c02703fe09140af8097001615f402d4097800a09140e081ff012e0f1c0e4400b848a07fc005408d800a13040e0872f0fa627d405d8279104501f6012871680f3001422581c1060a23140f68241053e01441094027804e05da016c15d0531009e0168027039e1dba030c005038208f44c4872f00fa0b3410b895b025e168c0c080d50512270c0108145056a07c42bd402d804e196a014c1510ef9009e0bb80530052028c0138061005200b428580a4805b0eb405082f6805300a403086570a1618a414885fc8053009c016850b0ebe00a2016c06100f202342858629005a17f2046c00506d60ccc22881c304ce0f1c3a9828d013e0a5c0d383da80c3014c0304087800a02340a740798a16009c2a6859f010e0274056841d00f207dc30d40ad8a9a167c28586190c5e162c18440a5807e14c2051c50b02be14c2050c20106ba185a04ec0870117142c0328ad4810f277c030c50b004e14c4021815f00c22b5a013c0690116009c0be815702b6021a045c08b0cc1026656b8716804f05dc0138660810b001406881cd06c201ca013c0270afa0a62013c0850afa142c0eb8005004e0214285857d0132053c0624099812606842cd4015800a005400980cf040e0382049c00501ea0704228808d001a024c00a82070706163c142879f05360b4a049c005011a003422880f50e7604bc10880e70512054c16988ed0c21023600281c108a202c2042c59b0d5a001404c859b0832009c0d0809d029e00341ae80850666023408b82d9012607141fb80a11399027601380550133166c356859b004e07bc0d0409388a20d7419980e704220b5c0a98610811b114409480fa80ab00140e080f5000e261c180897f007a01540ef847f01f60d6c1fa84f704fa1d0a019c005057a070401980f5060225fc4c3803d01d6091c1f5812f13320b6c0dc407d800a07040098207073e121a013c02702ed01ee0ad88e4804f277c08589df004e1a442be80d2804f1f6c013406f800a0d7430b8295063901ae0b180058182178c0da8177000a0544002829880bf03441b0805e802f08bc00b406782c20a6202cc679009e003c188879f1169011e56b89da80670af446b40058182178c0da8004803707cc1c08560800f098c5154005800e030401980050036011c033855100b2076c078806b0321019e01981bd15ae019a035c4c110ca110c15c81bd030a21ac08e404782ee001403281930c52021c32b401b82ee00cc00280590036130422181db0ec215e439381670132019a00dc033000a006c023806705ee00fa023c033075a011c033c06503c5011e1a9803f0c2e080200dc0330aa200143db83ad0bc6006c02c81930ebe1fdc02380658b1618a2023c04703422b52023c45102921d9c00080cd02ca037439d84010031001602380050066016403384c10886076c06b83b30e76123406782bf00ca043c26689e905a9019626088650766110c10f876d00c9019e02380050066178c2a6801b0326195c2ce865907c21ef42fe406581a20ccc1b582610ac604ac084827080c30344199836b04c208b42b1812b07620a2c4db86a2808f0304023803300b20ecc05f40478066010c0c9804680a710ac32b4043875a1dc40218353007e0d2409482a08087059c05b4005818200cc11e8059000a130422182b8800b00cc00281930086057c023c9030cad010e09681c701a205fa002c033047a032c1d6800502520182019c0070cc2010c0ad803300de019c32881210c51010e330806f008603040bd857d02ed010e033806f014a03040bb81930afa0c7c2be80d106a62b5c253837d0326194403d849b0f96024a019c06f014a0164023815b00ca00cc0a6800d0086110c1828333048207a4121889880670194023815b014a01bc02c8033008703040c98ad71171))) (q (ReplayFast.packedGroup 6 0x140b4843d000a000c0038069030e00f456a40058006001c0c3831b004610640128007000200240d780050042006c00982f907ee03fc118876b003e20540914005804610640038001035e00141fc828901fd009601180070d59008e2858003000e061c18940138486004a003c0010aa2001a002c24b000900864a18004803b253c002401b8a5a001200cc0250009005e06c80048027192c0024011930e0012007c709000900360e08004801707e4002400983860012003c1770006056c2858009000e019c09e8ad4800f00140048001001a003c001815b002210640d0800b0d5e080c003809880230004006850b0006056c008800b0649001e00284430ec20d8412681eb000e015c01a84c50276024439d80e28017001422181c30496250c245800b027d0046285800302b60c9400280090002070c00e803b116607840b94009800200341b58333002600140088451013e08941e38945003200e44ae800900ba105400b89bd028e00aa00bc005128a204c4de401380a60034000800300221abc04e4011800a0f1c125400d8006056c006811b007a1d6a006c1a30006056c00682c3064a0034001815b0586003c008841b000a070c1a98ad7017a26040278143140d004600181a3061a2392006c00d0cc2000c357859b086e1952006c0010006056c1868219000a112c120800b8486192a001c0010aa200140008069001a04e40018169087a05ac01388188007001400681390002000c0e6852d03f205d41648035050e122c04387d5001603441378215046a02dc059400d800a00040b5814f0cc218f43ae85a4801709ec0004003800a00040348003035e15440b0800b02d6009c56a400b800a000c000816b0cb619543ae86b080070014000800302d61d72001c0690006003c1618531000a00040fc8ad701a2021410a804d016d000e002800102d6053a000c00b061a0014000800b033600440198881047a2624001809b0086005c2c4806101fe02043a68103028a15ec1d682ba80070014000800b00222204019800d0586026c0018016801b0014000800b0022220411e8033001a066c04d804302b20b340d78017008209b42c489ef12ce0cbc1a9815f052a0b5a008c00b0eba001405780008007162402582c48003002c186800b000206fc2e4400180161d740bb8003002601a400081610016066c00d802f0022007c07f8046803f0ca422382a3051208c200dc6610002006c02c81610cae023c32c813504b5006e000865a802700140978013051d000e002800102c2002c0d7800300520054012841a802f06fc2e94003800a00040b08003029e0c2c00280010006053c031800f0016066c00f80d106c201140428075046e013400b800500461b4409d82d102e209aa00bc3ab055a0d22001c66102ee00040d781610836007c005819b005e016456b832b0c2a000432d835306060084068806902c202240188069003612a400b86b50caa04640014031806e0f4c1be825b0365007e00081a4802b00cc0df81328007041c2ae801b06fe1662000c00b00061abc00280030002002c0cd80151102053c068801f0886027c3a6803109861464024833109160c5c3ea816d050e02ec01a818280930014068858f0032051c01c81828063110c0ea800508861d342c78517137d007e00280150006002c440814f15ae049c013857d05860b1200ac0050006002c0cd80891102049c0a7800f004e15f406883610061001e02680490a32103a001c00b061a0014000800b033603d400380030886027c04b801500321cec18b84f102da130c03885188007198400280010016066c00380650006009400680330afa0154002807900b6007c11d82130b1e0144141829f12410196000800b0336001c12282c3003a05da02fc57d0209001e0028007012a007c26182ad075602a43d480d901410156161810480030004186800a807b06ec0be4033837e05e2013c1ad031100060bb80050016009c0008881024e053c0194001804e142c0058001005215f4032800b00aa000601380010079007656b801c807b1984019c50b0afa16e2000c03d0cc209841be808701a21d9c1c8800b0a1602242be80330aba0014000819b01a211a40d8805f05e201ac137823b06b6047c233406b800a097c2b5849b08ce237c158405f800a000415340338a4e0874019403d800a009c005819b011200f44408127029e03442be800f00be03cc13989ef043a07d419887910e6d017e002815302aa00dc123806d096a05b201ec0270a16002c0cd803d005215f402f80658342065a02fc00b033600f402ac029004e024c0af89df003900f600280f501a2125401b83d70566091c4f78155033d00de16382e6806702242564027800a002c0cd8089004e2204093814f06c203442be800f006301cc02680b702a609d413989ef043a07d410540278016066c02c80290afa009c02a802d007e06da016c00500b200341ae8129052a0f3c016800105f627bc0e280ef006100b6002835d02520a5402c800d079e05243b487890f3e03e42c78283007900a60df85d8804f00cc02c806f007e15f40db401d8a160882005c177003a0194005850b0156009c016801d0052142c03e806b08d200dc09b402d8016142c0558029004e00b40ef80290016009c2218717016a2b5a00ec00b003a017c0b0804b0a1604c202fc01d0016) (q (ReplayFast.packedGroup 3 0x143ed80031102002400c8716800b001400480030032142c000800702de154410440058002154400480030cc215f400c800502de1c5a002c00300120064330857d000a220438b4005800200240028419000600343968305002d00260298005800215440bb87db000a000c3be888102de001e000800b00060034007801d00220a74396400582ee00042a880070afa00140d18003005200642984007800a000c00c841a800b00142a88000800b00140b0877d000600540144005800600140af805f0006057c3438029039500160d18003000a1f6c000827b0346000c47281b703362204016803e800b05bc03d4003800e) (ReplayFast.packedGroup 0 0x3040bb80010aa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439461 : (runProg 6 (evenMask 217) (s2439461,get4 s2439461 0) p2439461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  intro h42 h84 h106 h112 h122 h123 h125 h128 h173
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u20 := (R (R (R Z4037 u42 42) u84 84) u106 106)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2439461 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1513,(R Z2593 u122 122),Z4068⟩,⟨Z612,Z1705,Z2782,Z4149⟩,⟨(R (R Z945 u67 67) u84 84),Z1952,(R u57 Z2917 57),(R (R Z945 u67 67) u84 84)⟩,⟨(R Z1345 u155 155),Z2339,Z3268,(R Z1345 u155 155)⟩⟩,⟨⟨(R u71 Z313 71),Z1537,(R u20 Z2651 20),Z4087⟩,⟨(R u70 Z677 70),Z1777,Z2811,Z4165⟩,⟨(R u70 Z1095 70),Z2011,(R u57 Z3011 57),(R u70 Z1095 70)⟩,⟨Z1378,(R Z2404 u48 48),Z3385,Z1378⟩⟩,⟨⟨Z474,Z1570,(R u20 Z2667 20),Z4104⟩,⟨Z739,Z1826,Z2837,Z739⟩,⟨(R u71 Z1152 71),(R Z2193 u171 171),(R (R Z3102 u122 122) u123 123),(R u71 Z1152 71)⟩,⟨Z1402,(R u112 Z2465 112),Z4017,Z1402⟩⟩,⟨⟨Z527,Z1619,Z2700,(R (R Z4122 u42 42) u106 106)⟩,⟨(R u20 Z856 20),(R Z1900 u69 69),Z2874,(R u20 Z856 20)⟩,⟨(R u57 Z1229 57),(R u112 Z2256 112),(R (R Z3181 u61 61) u190 190),(R u57 Z1229 57)⟩,⟨(R u125 Z1458 125),(R u57 Z2499 57),Z4051,(R u125 Z1458 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1520,(R Z2618 u179 179),Z4073⟩,⟨(R Z630 u69 69),Z1731,Z2790,Z4153⟩,⟨(R (R u20 Z973 20) u148 148),(R u7 Z1978 7),(R (R (R u57 Z2929 57) u61 61) u185 185),(R (R u20 Z973 20) u148 148)⟩,⟨Z1353,(R u112 Z2359 112),Z3275,Z1353⟩⟩,⟨⟨(R u65 Z405 65),Z1544,Z2655,(R (R Z4091 u42 42) u106 106)⟩,⟨(R u7 Z706 7),Z1784,Z2815,(R u7 Z706 7)⟩,⟨(R u70 Z1102 70),(R u112 Z2039 112),(R u57 Z3015 57),(R u70 Z1102 70)⟩,⟨Z1382,(R u112 Z2412 112),Z3546,Z1382⟩⟩,⟨⟨Z504,Z1579,Z2678,Z4109⟩,⟨(R u112 Z775 112),Z1837,Z2841,(R u112 Z775 112)⟩,⟨Z1158,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125),Z1158⟩,⟨Z1408,(R u112 Z2472 112),(R (R Z4021 u42 42) u106 106),Z1408⟩⟩,⟨⟨Z569,Z1627,Z2753,Z4128⟩,⟨Z880,(R u6 Z1918 6),Z2889,Z880⟩,⟨(R Z1293 u154 154),(R u112 Z2266 112),Z3211,(R Z1293 u154 154)⟩,⟨Z1485,(R Z2563 u178 178),Z4056,Z1485⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1526,(R (R Z2642 u113 113) u123 123),Z4077⟩,⟨(R u70 Z661 70),(R (R Z1745 u66 66) u106 106),Z2794,Z4157⟩,⟨(R Z1025 u5 5),(R u71 Z1994 71),(R u57 Z2951 57),(R Z1025 u5 5)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2382,Z3320,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z433,Z1561,Z2659,Z4096⟩,⟨(R u71 Z720 71),(R Z1795 u67 67),Z2821,(R u71 Z720 71)⟩,⟨(R u7 Z1120 7),(R u112 Z2051 112),(R Z3075 u188 188),(R u7 Z1120 7)⟩,⟨Z1388,(R u112 Z2416 112),Z3756,Z1388⟩⟩,⟨⟨Z512,Z1584,Z2685,(R (R Z4113 u42 42) u106 106)⟩,⟨(R u112 Z784 112),Z1847,Z2849,(R u112 Z784 112)⟩,⟨(R Z1187 u8 8),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3144 121) 125),(R Z1187 u8 8)⟩,⟨Z1417,(R (R u112 Z2482 112) u128 128),Z4027,Z1417⟩⟩,⟨⟨Z576,(R Z1637 u128 128),Z2761,Z4133⟩,⟨Z898,(R u70 Z1940 70),(R Z2906 u128 128),Z898⟩,⟨Z1312,Z2276,(R Z3236 u191 191),Z1312⟩,⟨Z1490,Z2579,Z4060,Z1490⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1532,Z2647,Z4083⟩,⟨(R u70 Z670 70),Z1763,Z2804,Z4161⟩,⟨(R Z1055 u69 69),(R u71 Z2002 71),(R u57 Z3001 57),(R Z1055 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2396,Z3373,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z459,Z1565,(R u20 Z2663 20),Z4100⟩,⟨(R u71 Z729 71),Z1800,Z2833,(R u71 Z729 71)⟩,⟨(R u71 Z1144 71),(R u57 Z2078 57),Z3098,(R u71 Z1144 71)⟩,⟨(R u20 Z1392 20),Z2425,Z3854,(R u20 Z1392 20)⟩⟩,⟨⟨(R Z522 u67 67),(R Z1609 u160 160),(R Z2696 u84 84),(R (R Z4118 u42 42) u106 106)⟩,⟨(R u65 Z830 65),Z1851,Z2855,(R u65 Z830 65)⟩,⟨(R (R Z1212 u72 72) u84 84),Z2233,(R u125 Z3155 125),(R (R Z1212 u72 72) u84 84)⟩,⟨(R Z1426 u84 84),(R (R u112 Z2486 112) u128 128),Z4031,(R Z1426 u84 84)⟩⟩,⟨⟨Z596,(R u65 Z1673 65),Z2768,Z4137⟩,⟨Z935,(R u70 Z1947 70),(R Z2910 u128 128),Z935⟩,⟨(R (R Z1320 u89 89) u122 122),(R u125 Z2318 125),(R u125 Z3253 125),(R (R Z1320 u89 89) u122 122)⟩,⟨Z1508,(R (R Z2588 u113 113) u122 122),Z4064,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1514,Z2594,Z4070⟩,⟨Z613,Z1720,Z2783,Z4150⟩,⟨(R (R Z947 u67 67) u84 84),Z1958,(R u57 Z2920 57),(R (R Z947 u67 67) u84 84)⟩,⟨(R Z1346 u155 155),(R (R Z2351 u42 42) u48 48),Z3269,(R Z1346 u155 155)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1538,Z2652,Z4088⟩,⟨(R u70 Z679 70),Z1778,Z2812,Z4166⟩,⟨(R u70 Z1097 70),(R (R Z2033 u8 8) u48 48),(R u57 Z3012 57),(R u70 Z1097 70)⟩,⟨Z1379,(R u112 Z2409 112),Z3388,Z1379⟩⟩,⟨⟨Z481,Z1572,Z2674,Z4106⟩,⟨Z745,Z1828,Z2838,Z745⟩,⟨(R u71 Z1153 71),(R Z2194 u171 171),(R (R Z3104 u122 122) u128 128),(R u71 Z1153 71)⟩,⟨Z1404,(R u112 Z2466 112),Z4018,Z1404⟩⟩,⟨⟨Z528,Z1621,(R (R Z2721 u61 61) u181 181),Z4125⟩,⟨(R u20 Z858 20),(R Z1901 u69 69),(R Z2880 u184 184),(R u20 Z858 20)⟩,⟨Z1269,Z2257,(R (R Z3183 u61 61) u190 190),Z1269⟩,⟨(R Z1475 u89 89),(R u57 Z2503 57),(R (R Z4052 u42 42) u106 106),(R Z1475 u89 89)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z1522,Z2627,Z4074⟩,⟨(R u6 Z642 6),(R (R Z1741 u66 66) u106 106),Z2791,Z4154⟩,⟨(R (R u20 Z975 20) u148 148),(R u71 Z1988 71),(R u57 Z2947 57),(R (R u20 Z975 20) u148 148)⟩,⟨Z1354,(R u112 Z2369 112),Z3277,Z1354⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1547,(R u20 Z2656 20),Z4092⟩,⟨(R Z709 u143 143),Z1786,Z2817,(R Z709 u143 143)⟩,⟨(R u70 Z1103 70),(R u112 Z2042 112),Z3052,(R u70 Z1103 70)⟩,⟨(R u20 Z1383 20),(R u112 Z2413 112),Z3689,(R u20 Z1383 20)⟩⟩,⟨⟨Z506,Z1581,Z2679,Z4110⟩,⟨Z777,Z1839,Z2843,Z777⟩,⟨Z1163,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125),Z1163⟩,⟨Z1411,(R u112 Z2474 112),Z4022,Z1411⟩⟩,⟨⟨Z572,Z1634,Z2754,Z4129⟩,⟨Z889,(R u6 Z1923 6),Z2891,Z889⟩,⟨Z1306,(R u112 Z2267 112),(R (R Z3232 u61 61) u191 191),Z1306⟩,⟨Z1486,(R Z2564 u178 178),Z4057,Z1486⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1529,(R (R Z2644 u113 113) u123 123),Z4078⟩,⟨(R u70 Z664 70),Z1746,Z2796,Z4158⟩,⟨(R Z1051 u69 69),(R u71 Z1997 71),(R u57 Z2953 57),(R Z1051 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2393,Z3321,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z448,Z1562,(R u20 Z2660 20),Z4097⟩,⟨(R u71 Z721 71),(R Z1796 u67 67),Z2823,(R u71 Z721 71)⟩,⟨(R u7 Z1127 7),(R u112 Z2054 112),(R Z3076 u188 188),(R u7 Z1127 7)⟩,⟨(R u20 Z1389 20),(R u112 Z2418 112),Z3757,(R u20 Z1389 20)⟩⟩,⟨⟨Z516,Z1586,Z2687,(R (R Z4114 u42 42) u106 106)⟩,⟨(R Z786 u72 72),Z1848,Z2850,(R Z786 u72 72)⟩,⟨Z1198,Z2223,(R u125 (R u121 Z3148 121) 125),Z1198⟩,⟨Z1420,(R u112 Z2483 112),Z4028,Z1420⟩⟩,⟨⟨Z578,(R Z1638 u128 128),Z2762,Z4134⟩,⟨(R u20 Z902 20),(R u70 Z1941 70),(R Z2907 u128 128),(R u20 Z902 20)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2280,(R (R Z3237 u61 61) u191 191),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1491,Z2580,Z4061,Z1491⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1533,Z2648,Z4084⟩,⟨(R u70 Z673 70),Z1773,Z2806,Z4162⟩,⟨(R Z1056 u69 69),(R u71 Z2003 71),(R u57 Z3002 57),(R Z1056 u69 69)⟩,⟨Z1375,Z2398,Z3376,Z1375⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1566,Z2664,Z4101⟩,⟨(R u71 Z730 71),(R Z1820 u164 164),Z2834,(R u71 Z730 71)⟩,⟨(R u71 Z1146 71),Z2170,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z1146 71)⟩,⟨(R u20 Z1393 20),Z2427,Z3866,(R u20 Z1393 20)⟩⟩,⟨⟨(R Z524 u67 67),(R Z1610 u160 160),(R Z2697 u84 84),(R (R Z4119 u42 42) u106 106)⟩,⟨(R (R Z840 u89 89) u113 113),Z1880,Z2856,(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1215 u72 72) u84 84),Z2243,Z3158,(R (R Z1215 u72 72) u84 84)⟩,⟨(R Z1427 u84 84),(R (R u112 Z2487 112) u128 128),Z4048,(R Z1427 u84 84)⟩⟩,⟨⟨Z607,(R u65 Z1679 65),Z2770,Z4138⟩,⟨Z937,(R u70 Z1949 70),(R Z2911 u128 128),Z937⟩,⟨(R Z1321 u122 122),(R Z2324 u105 105),(R (R Z3262 u123 123) u128 128),(R Z1321 u122 122)⟩,⟨Z1509,(R (R Z2589 u113 113) u122 122),Z4065,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1518,(R Z2615 u179 179),Z4071⟩,⟨Z618,Z1722,Z2784,Z4151⟩,⟨(R (R Z948 u67 67) u84 84),(R u7 Z1967 7),(R u57 Z2926 57),(R (R Z948 u67 67) u84 84)⟩,⟨(R Z1347 u155 155),(R u112 Z2357 112),Z3271,(R Z1347 u155 155)⟩⟩,⟨⟨(R u65 Z396 65),Z1541,Z2653,Z4089⟩,⟨(R u7 Z694 7),Z1780,Z2813,Z4167⟩,⟨(R u70 Z1099 70),(R (R Z2035 u8 8) u48 48),(R u57 Z3013 57),(R u70 Z1099 70)⟩,⟨(R u20 Z1380 20),(R u112 Z2410 112),Z3390,(R u20 Z1380 20)⟩⟩,⟨⟨Z484,Z1573,Z2675,Z4107⟩,⟨(R u112 Z769 112),Z1831,Z2839,(R u112 Z769 112)⟩,⟨(R u71 Z1155 71),Z2203,(R u125 (R u121 Z3132 121) 125),(R u71 Z1155 71)⟩,⟨Z1405,(R u112 Z2468 112),Z4019,Z1405⟩⟩,⟨⟨(R Z552 u140 140),Z1624,(R (R Z2722 u61 61) u181 181),Z4126⟩,⟨(R u20 Z860 20),(R Z1904 u69 69),(R Z2881 u184 184),(R u20 Z860 20)⟩,⟨(R Z1291 u154 154),Z2258,(R u125 Z3194 125),(R Z1291 u154 154)⟩,⟨Z1481,Z2541,Z4053,Z1481⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1523,Z2639,Z4075⟩,⟨(R u6 Z651 6),(R (R Z1743 u66 66) u106 106),Z2792,Z4155⟩,⟨(R (R u20 Z976 20) u148 148),(R u71 Z1991 71),(R u57 Z2948 57),(R (R u20 Z976 20) u148 148)⟩,⟨Z1356,(R u112 Z2371 112),Z3279,Z1356⟩⟩,⟨⟨Z421,Z1549,(R u20 Z2657 20),Z4093⟩,⟨(R u71 Z714 71),Z1789,Z2819,(R u71 Z714 71)⟩,⟨Z1105,(R u112 Z2045 112),(R Z3073 u188 188),Z1105⟩,⟨(R u20 Z1384 20),(R u112 Z2414 112),Z3696,(R u20 Z1384 20)⟩⟩,⟨⟨Z507,Z1582,Z2681,Z4111⟩,⟨(R u112 Z778 112),Z1841,Z2845,(R u112 Z778 112)⟩,⟨(R u20 Z1168 20),(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3142 121) 125),(R u20 Z1168 20)⟩,⟨Z1413,(R u112 Z2476 112),Z4025,Z1413⟩⟩,⟨⟨Z574,(R Z1635 u128 128),Z2755,Z4130⟩,⟨(R (R Z892 u66 66) u84 84),(R u6 Z1925 6),Z2898,(R (R Z892 u66 66) u84 84)⟩,⟨Z1307,(R u112 Z2268 112),(R (R Z3233 u61 61) u191 191),Z1307⟩,⟨Z1487,(R Z2565 u178 178),Z4058,Z1487⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1530,(R Z2645 u123 123),(R (R Z4079 u42 42) u106 106)⟩,⟨(R u70 Z667 70),Z1748,Z2797,Z4159⟩,⟨(R Z1053 u69 69),(R u71 Z1999 71),(R u57 Z2955 57),(R Z1053 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2394,Z3328,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z450,Z1563,Z2661,Z4098⟩,⟨(R u71 Z723 71),(R Z1798 u67 67),Z2824,(R u71 Z723 71)⟩,⟨(R u71 Z1139 71),(R Z2060 u72 72),(R Z3077 u188 188),(R u71 Z1139 71)⟩,⟨(R u20 Z1390 20),Z2419,Z3823,(R u20 Z1390 20)⟩⟩,⟨⟨Z519,Z1587,Z2690,(R (R Z4116 u42 42) u106 106)⟩,⟨(R u65 Z821 65),Z1849,Z2853,(R u65 Z821 65)⟩,⟨Z1204,Z2231,(R u125 (R u121 Z3149 121) 125),Z1204⟩,⟨(R Z1422 u84 84),(R (R u112 Z2484 112) u128 128),Z4029,(R Z1422 u84 84)⟩⟩,⟨⟨Z579,(R Z1639 u128 128),Z2764,Z4135⟩,⟨(R u20 Z905 20),(R u70 Z1944 70),Z2908,(R u20 Z905 20)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u125 Z2305 125),(R u125 Z3251 125),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1494,Z2583,Z4062,Z1494⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1534,Z2649,Z4085⟩,⟨(R u70 Z674 70),Z1774,Z2807,Z4163⟩,⟨(R u6 Z1065 6),(R u71 Z2004 71),(R u57 Z3003 57),(R u6 Z1065 6)⟩,⟨Z1376,Z2399,Z3382,Z1376⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1567,(R u20 Z2665 20),(R (R Z4102 u42 42) u106 106)⟩,⟨(R u71 Z732 71),(R Z1823 u164 164),Z2835,(R u71 Z732 71)⟩,⟨(R u71 Z1148 71),Z2175,(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z1148 71)⟩,⟨Z1394,Z2434,Z3868,Z1394⟩⟩,⟨⟨(R Z525 u67 67),Z1614,(R Z2698 u84 84),(R (R Z4120 u42 42) u106 106)⟩,⟨Z845,Z1883,Z2858,Z845⟩,⟨(R u57 Z1220 57),(R u112 Z2254 112),(R (R Z3179 u61 61) u190 190),(R u57 Z1220 57)⟩,⟨Z1428,(R u57 Z2490 57),Z4049,Z1428⟩⟩,⟨⟨Z609,(R (R Z1687 u105 105) u113 113),Z2771,Z4147⟩,⟨Z939,(R u70 Z1950 70),(R u57 Z2914 57),Z939⟩,⟨Z1322,Z2329,Z3265,Z1322⟩,⟨Z1510,(R (R Z2591 u113 113) u122 122),(R (R Z4066 u42 42) u106 106),Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1519,(R Z2616 u179 179),Z4072⟩,⟨(R Z627 u69 69),Z1725,Z2785,Z4152⟩,⟨(R u20 Z953 20),(R u7 Z1976 7),(R u57 Z2928 57),(R u20 Z953 20)⟩,⟨(R Z1348 u155 155),(R u112 Z2358 112),Z3273,(R Z1348 u155 155)⟩⟩,⟨⟨(R u65 Z399 65),Z1543,(R u20 Z2654 20),Z4090⟩,⟨(R u7 Z695 7),Z1783,Z2814,(R u7 Z695 7)⟩,⟨(R u70 Z1100 70),Z2038,(R u57 Z3014 57),(R u70 Z1100 70)⟩,⟨Z1381,(R u112 Z2411 112),Z3519,Z1381⟩⟩,⟨⟨Z503,Z1578,Z2676,Z4108⟩,⟨(R u112 Z772 112),Z1836,Z2840,(R u112 Z772 112)⟩,⟨(R u71 Z1156 71),Z2214,(R u125 (R u121 Z3136 121) 125),(R u71 Z1156 71)⟩,⟨Z1407,(R u112 Z2470 112),Z4020,Z1407⟩⟩,⟨⟨Z559,Z1625,(R Z2749 u113 113),Z4127⟩,⟨Z878,(R u6 Z1914 6),Z2888,Z878⟩,⟨(R Z1292 u154 154),Z2259,(R (R Z3210 u122 122) u128 128),(R Z1292 u154 154)⟩,⟨Z1482,(R Z2562 u178 178),Z4054,Z1482⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z1525,(R (R Z2641 u113 113) u123 123),Z4076⟩,⟨(R u6 Z653 6),(R (R Z1744 u66 66) u106 106),Z2793,Z4156⟩,⟨(R (R u20 Z977 20) u148 148),(R u71 Z1993 71),(R u57 Z2950 57),(R (R u20 Z977 20) u148 148)⟩,⟨Z1365,(R Z2380 u106 106),Z3282,Z1365⟩⟩,⟨⟨Z424,Z1550,Z2658,Z4095⟩,⟨(R u71 Z717 71),(R Z1794 u67 67),Z2820,(R u71 Z717 71)⟩,⟨(R u7 Z1116 7),(R u112 Z2048 112),(R Z3074 u188 188),(R u7 Z1116 7)⟩,⟨(R u20 Z1386 20),(R u112 Z2415 112),Z3746,(R u20 Z1386 20)⟩⟩,⟨⟨Z510,Z1583,Z2684,Z4112⟩,⟨(R u112 Z781 112),Z1846,Z2847,(R u112 Z781 112)⟩,⟨(R u20 Z1181 20),(R Z2221 u123 123),(R u125 (R u121 Z3143 121) 125),(R u20 Z1181 20)⟩,⟨Z1414,(R u112 Z2479 112),Z4026,Z1414⟩⟩,⟨⟨Z575,(R Z1636 u128 128),Z2758,Z4131⟩,⟨(R (R Z894 u66 66) u84 84),(R u70 Z1938 70),Z2904,(R (R Z894 u66 66) u84 84)⟩,⟨Z1309,(R Z2273 u106 106),(R (R Z3234 u61 61) u191 191),Z1309⟩,⟨Z1488,(R Z2567 u178 178),Z4059,Z1488⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1531,(R (R Z2646 u113 113) u123 123),Z4080⟩,⟨(R u70 Z668 70),Z1754,Z2803,Z4160⟩,⟨(R Z1054 u69 69),(R u71 Z2000 71),(R u57 Z3000 57),(R Z1054 u69 69)⟩,⟨(R Z1373 u123 123),Z2395,Z3372,(R Z1373 u123 123)⟩⟩,⟨⟨Z453,Z1564,(R u20 Z2662 20),Z4099⟩,⟨(R u71 Z726 71),Z1799,Z2829,(R u71 Z726 71)⟩,⟨(R u71 Z1142 71),(R u57 Z2076 57),(R Z3078 u188 188),(R u71 Z1142 71)⟩,⟨Z1391,Z2421,Z3824,Z1391⟩⟩,⟨⟨(R Z521 u67 67),(R Z1608 u160 160),(R Z2695 u84 84),(R (R Z4117 u42 42) u106 106)⟩,⟨(R u65 Z824 65),Z1850,Z2854,(R u65 Z824 65)⟩,⟨(R (R Z1210 u72 72) u84 84),Z2232,(R u125 (R u121 Z3150 121) 125),(R (R Z1210 u72 72) u84 84)⟩,⟨(R Z1425 u84 84),(R (R u112 Z2485 112) u128 128),Z4030,(R Z1425 u84 84)⟩⟩,⟨⟨Z580,(R u65 Z1670 65),Z2767,Z4136⟩,⟨(R u20 Z907 20),(R u70 Z1946 70),(R Z2909 u128 128),(R u20 Z907 20)⟩,⟨(R (R Z1319 u89 89) u122 122),(R u125 Z2310 125),(R u125 Z3252 125),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1500,Z2586,Z4063,Z1500⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1535,Z2650,Z4086⟩,⟨(R u70 Z676 70),Z1775,Z2808,Z4164⟩,⟨(R u70 Z1089 70),Z2005,(R u57 Z3010 57),(R u70 Z1089 70)⟩,⟨(R u20 Z1377 20),Z2401,Z3384,(R u20 Z1377 20)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1569,(R u20 Z2666 20),Z4103⟩,⟨Z735,(R Z1824 u164 164),Z2836,Z735⟩,⟨(R u71 Z1150 71),(R Z2191 u171 171),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z1150 71)⟩,⟨(R u20 Z1395 20),(R u112 Z2463 112),Z4016,(R u20 Z1395 20)⟩⟩,⟨⟨(R Z526 u67 67),Z1615,(R Z2699 u84 84),(R (R Z4121 u42 42) u106 106)⟩,⟨(R u20 Z847 20),Z1890,Z2859,(R u20 Z847 20)⟩,⟨(R u57 Z1223 57),(R u112 Z2255 112),(R (R Z3180 u61 61) u190 190),(R u57 Z1223 57)⟩,⟨(R (R Z1451 u61 61) u157 157),(R u57 Z2493 57),Z4050,(R (R Z1451 u61 61) u157 157)⟩⟩,⟨⟨Z610,Z1693,Z2780,Z4148⟩,⟨Z942,(R u70 Z1951 70),(R u57 Z2916 57),Z942⟩,⟨(R Z1344 u155 155),Z2337,Z3266,(R Z1344 u155 155)⟩,⟨Z1512,(R (R Z2592 u113 113) u122 122),Z4067,Z1512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439461 ok2439461)
