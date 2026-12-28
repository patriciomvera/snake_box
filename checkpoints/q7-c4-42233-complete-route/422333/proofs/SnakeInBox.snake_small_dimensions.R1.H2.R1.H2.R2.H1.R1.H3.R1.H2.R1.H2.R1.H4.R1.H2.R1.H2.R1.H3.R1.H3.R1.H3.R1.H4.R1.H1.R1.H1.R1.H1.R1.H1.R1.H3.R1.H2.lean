import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1866955 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 125356405981236) (lf 548883) (lf 548883)) (lf 11745452199) (lf 5973401625) (lf 69826438225983)) (node (node (lf 46730922074131) (lf 138553901154406) (lf 46730922074131) (lf 46730922074131)) (lf 35738222026797) (lf 69825364418639) (lf 3522857)) (node (lf 10805813397) (lf 13624713411) (lf 1071984270166999206) (lf 3342701)) (node (lf 127005338427555) (lf 13758980293) (lf 1957999) (lf 12885426183))) (node (node (node (lf 1351813) (lf 17046683702) (lf 1351813) (lf 1351813)) (lf 864788446912544912) (lf 122610379350219) (lf 1153061709118423230)) (node (lf 7822230220957683957892) (lf 139100905971869) (lf 6376103969) (lf 3227973)) (node (lf 10671579287) (lf 97926681115943859833552900) (lf 128108608659625) (lf 3416479)) (node (lf 128104447402149) (lf 14966972615) (lf 140203773485263) (lf 11274616849))) (node (node (node (lf 756683911430455428) (lf 128655746220096) (lf 756683911430455428) (lf 756683911430455428)) (lf 103366442524836) (lf 6241820749) (lf 3482023)) (node (lf 13745439023113) (lf 69823216672815) (lf 1876069) (lf 3473749)) (node (lf 725166411895472272) (lf 98531217821735768159698950) (lf 9224444023324234498218) (lf 11274616837)) (node (lf 129204361715875) (lf 12544200349672429617172) (lf 2056403) (lf 98966247473176))) (node (node (node (lf 270353) (lf 16644751446) (lf 270353) (lf 270353)) (lf 106115288703145) (lf 1135028616763703452) (lf 3227925)) (node (lf 50031738740763) (lf 106115691421881) (lf 1062977070778040484) (lf 3514795)) (node (lf 125905692565667) (lf 58829979639883) (lf 8389501005) (lf 15436128358)) (node (lf 12685025453) (lf 12617996333166656798742) (lf 16846250203) (lf 105564391079976)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 729113) (lf 1720444884026638398)) (node (node (lf 83418980840616371454885892) (lf 139653681234026) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723570860061) (lf 140202699612375) (lf 3522871)) (node (lf 14832345237) (lf 14161600707) (lf 1908841) (lf 3408241)) (node (lf 1035923583015338118) (lf 15906480325) (lf 7449960495) (lf 14630469639))) (node (node (node (lf 188423) (lf 14630469690) (lf 188423) (lf 188423)) (lf 483381) (lf 9224371956933029675210) (lf 141304359002305)) (node (lf 47830836387863) (lf 1135012671898615964) (lf 193520355442720) (lf 3375433)) (node (lf 14966579351) (lf 125908377247941) (lf 136355080093864) (lf 3539325)) (node (lf 128105521160357) (lf 14430150867) (lf 1144045712696983758) (lf 475153))) (node (node (node (lf 1679533) (lf 117661971955796) (lf 1679533) (lf 1679533)) (lf 31339772698647) (lf 8389369885) (lf 3227913)) (node (lf 84628054252200188107194376) (lf 105565935485086) (lf 13134568226422339960868) (lf 3424599)) (node (lf 11476967587) (lf 963883583311200390) (lf 9224444022773874507946) (lf 1089590)) (node (lf 128654538793122) (lf 121510599237829) (lf 141303956185273) (lf 116558433779736))) (node (node (node (lf 1450129) (lf 126458467762266) (lf 1450129) (lf 1450129)) (lf 136901614280873) (lf 1826911) (lf 3424537)) (node (lf 120407194820755) (lf 141300197728433) (lf 1892455) (lf 3424613)) (node (lf 125906229469349) (lf 120410416455883) (lf 139104127639781) (lf 16912523388)) (node (lf 15906349229) (lf 119311441649815) (lf 208915598770236) (lf 125355600674856)))) (node (node (node (node (lf 873787397950718084) (lf 14227767350) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719401) (lf 136903762026649) (lf 141304358985919)) (node (lf 117108525670547) (lf 95507501207548606221221916) (lf 140202699579599) (lf 3375425)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 860263) (lf 3506545)) (node (lf 26940786647049) (lf 6375989323) (lf 8523735119) (lf 15436144742))) (node (node (node (lf 1237127) (lf 2031674) (lf 1237127) (lf 1237127)) (lf 483363) (lf 9224362949183415074970) (lf 3162371)) (node (lf 118207768879251) (lf 69823350956091) (lf 15369789635) (lf 3490121)) (node (lf 2214846489) (lf 8412670172895966150788) (lf 1630363545496281162) (lf 3441023)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 1144045712428351662) (lf 14362001425))) (node (node (node (lf 1302663) (lf 128657088397396) (lf 1302663) (lf 1302663)) (lf 35737953558581) (lf 139103053766869) (lf 3260685)) (node (lf 119307280490633) (lf 1581121) (lf 128108474425509) (lf 3359067)) (node (lf 1017906985415508131) (lf 7047012361) (lf 7315742765) (lf 12885991488)) (node (lf 4094009381) (lf 990910679573217476) (lf 140754200363192) (lf 126454038577176))) (node (node (node (lf 10134659219) (lf 139652607492186) (lf 10134659219) (lf 10134659219)) (lf 136902151184537) (lf 6376087583) (lf 3162395)) (node (lf 4093911069) (lf 9445602264933595545760) (lf 1612345848116068390) (lf 3408231)) (node (lf 8412526037914533249156) (lf 129207314800843) (lf 139104127639725) (lf 10201653272)) (node (lf 4228259887) (lf 972895731106496662) (lf 141304224653533) (lf 138549740404776)))) (node (node (node (node (lf 303109) (lf 15435874358) (lf 303109) (lf 303109)) (lf 4362477609) (lf 1558297154291458122) (lf 140204578824383)) (node (lf 117110136316053) (lf 139101174472885) (lf 1144036915530088606) (lf 3506497)) (node (lf 10805829787) (lf 5704884293) (lf 7047258153) (lf 3187075)) (node (lf 89464347826477860678565896) (lf 14966989007) (lf 110621361574202983892762670) (lf 16912539772))) (node (node (node (lf 2751668233) (lf 117660629778496) (lf 2751668233) (lf 2751668233)) (lf 103916265447589) (lf 6241869901) (lf 3227907)) (node (lf 963853893275631750) (lf 69823350956079) (lf 15504007331) (lf 3342667)) (node (lf 4362346525) (lf 5839118407) (lf 131407546245291) (lf 1105925)) (node (lf 58826892337187) (lf 14698569875) (lf 202317522370608) (lf 2031633))) (node (node (node (lf 1695903) (lf 119861129461846) (lf 1695903) (lf 1695903)) (lf 31339772715033) (lf 139103053717709) (lf 3244303)) (node (lf 7969822190145161576584) (lf 11806208975238779568160) (lf 130307766132901) (lf 3408225)) (node (lf 55528894308389) (lf 1477237858288320520) (lf 68726792478765) (lf 14630469637)) (node (lf 11611234469) (lf 1761367) (lf 16980599019) (lf 139648178307096))) (node (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (lf 34638710399003) (lf 8523604047) (lf 3408169)) (node (lf 10805813403) (lf 4765294659) (lf 131407277777095) (lf 3359083)) (node (lf 56628540137507) (lf 1679437) (lf 1135037413930598572) (lf 442375)) (node (lf 11879702699) (lf 5973401685) (lf 1153060609606910140) (lf 105565196386356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226795) (lf 729173) (lf 210015244632158)) (node (node (lf 46731190542357) (lf 139653412798566) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311931) (lf 69825364418591) (lf 3178801)) (node (lf 12684894365) (lf 14161584323) (lf 1044962122311188646) (lf 3285391)) (node (lf 783718705347707014) (lf 14832738507) (lf 7449960551) (lf 12886007872))) (node (node (node (lf 1613957) (lf 12885426234) (lf 1613957) (lf 1613957)) (lf 864788446912512144) (lf 138003676373211) (lf 1153061708313116862)) (node (lf 1237015) (lf 864795044384964764) (lf 6241853473) (lf 3342661)) (node (lf 12819095707) (lf 117111747289283) (lf 136904835915945) (lf 3441021)) (node (lf 128104984289447) (lf 16040714439) (lf 140203773485231) (lf 12080021521))) (node (node (node (lf 9887797121271134814212) (lf 16644571200) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103366442524820) (lf 8389369941) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 96114251527134608856825886) (lf 59930162274341) (lf 3490133)) (node (lf 864779649745649808) (lf 127007486173379) (lf 8781713157805590528170) (lf 11275378728)) (node (lf 95669055742114) (lf 1531274456747122708) (lf 1859795) (lf 10200989720))) (node (node (node (lf 401425) (lf 138552827412566) (lf 401425) (lf 401425)) (lf 106115288703129) (lf 1135028616763637916) (lf 3277077)) (node (lf 50031738707987) (lf 106115691421873) (lf 1044961022799544484) (lf 3539297)) (node (lf 125906229436579) (lf 58829979607107) (lf 8389500973) (lf 15704342533)) (node (lf 15906250925) (lf 119311441748167) (lf 2072701) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 99516071190675) (lf 16913465468) (lf 99516071190675) (lf 99516071190675)) (lf 68723839311925) (lf 122610245099679) (lf 3277117)) (node (lf 14832607389) (lf 15235342531) (lf 7047274597) (lf 3441009)) (node (lf 1384489) (lf 15906611405) (lf 8523735143) (lf 15301640199))) (node (node (node (lf 319495) (lf 15301640250) (lf 319495) (lf 319495)) (lf 483383) (lf 8191345281055680184474) (lf 141304358969537)) (node (lf 47832447000599) (lf 1135011022027194524) (lf 193520221224992) (lf 3408201)) (node (lf 14966841503) (lf 954875284410613892) (lf 136355080077480) (lf 3359103)) (node (lf 128104447385737) (lf 14698586323) (lf 1144045712696983726) (lf 1187898))) (node (node (node (lf 918828892453732484) (lf 119860995244116) (lf 918828892453732484) (lf 918828892453732484)) (lf 34638307581975) (lf 68725718556749) (lf 3178765)) (node (lf 88520954929301) (lf 139650863194286) (lf 1603338648727093284) (lf 3473751)) (node (lf 15235063971) (lf 1035941177349128326) (lf 1941613) (lf 475141)) (node (lf 1417261) (lf 121510599237781) (lf 141303956054201) (lf 117657945423896))) (node (node (node (lf 1712273) (lf 128657491050586) (lf 1712273) (lf 1712273)) (lf 136901614280857) (lf 6376087639) (lf 3473689)) (node (lf 86871888846994) (lf 141300197728417) (lf 61029808136231) (lf 3457381)) (node (lf 125906229502117) (lf 120410282221763) (lf 130307900350669) (lf 17046683653)) (node (lf 8707709976289488486564) (lf 122609976631495) (lf 208915598639164) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 14362001462) (lf 1089541) (lf 1089541)) (lf 4362477615) (lf 119311374647448) (lf 141304358887647)) (node (lf 117110136283283) (lf 95509714816837451367415836) (lf 140202699579551) (lf 3408193)) (node (lf 4228112407) (lf 1613893) (lf 7047274537) (lf 3539313)) (node (lf 89464347826477860678582308) (lf 6375989319) (lf 8523735087) (lf 15704342535))) (node (node (node (lf 1368199) (lf 16912449594) (lf 1368199) (lf 1368199)) (lf 483347) (lf 9224371956382669815962) (lf 3187075)) (node (lf 118208171548823) (lf 35738356211759) (lf 15369789603) (lf 3539273)) (node (lf 4362346527) (lf 1026937276964839556) (lf 1630363545496281130) (lf 3473791)) (node (lf 8560118005452542083208) (lf 14430134467) (lf 7449976881) (lf 14630469649))) (node (node (node (lf 1433735) (lf 16644735060) (lf 1433735) (lf 1433735)) (lf 31339772813337) (lf 121510733455517) (lf 3326221)) (node (lf 6789122479188201341064) (lf 35738356260897) (lf 130307497681093) (lf 3391835)) (node (lf 1351717) (lf 1477237858288320580) (lf 68726792478821) (lf 14228168788)) (node (lf 7315234853) (lf 990910679573217428) (lf 140754200232120) (lf 128653061865496))) (node (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (lf 136901614182553) (lf 6376054863) (lf 3244315)) (node (lf 6241394717) (lf 9445602264933595480224) (lf 13208364209916567142438) (lf 3424615)) (node (lf 8412526040113757855876) (lf 129207314768067) (lf 139104127590605) (lf 11275395112)) (node (lf 7449485359) (lf 999917328870719638) (lf 141304224653501) (lf 139649252048936)))) (node (node (node (node (lf 565253) (lf 15704342582) (lf 565253) (lf 565253)) (lf 91880723694654925561987088) (lf 1558297154291458074) (lf 140203773386943)) (node (lf 117110136348821) (lf 139101174472877) (lf 1144036915530023070) (lf 3522881)) (node (lf 10805829783) (lf 6778626117) (lf 7047258153) (lf 3219847)) (node (lf 97318121824421) (lf 13893198023) (lf 140203773485287) (lf 17046683655))) (node (node (node (lf 79790579942186610048679940) (lf 119859653066816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716973625493) (lf 8389369947) (lf 3326211)) (node (lf 963857191877664902) (lf 69823216705591) (lf 15772442819) (lf 3375445)) (node (lf 4362346521) (lf 6912925767) (lf 130307900334283) (lf 1089543)) (node (lf 58827831877675) (lf 8043744303020015894674) (lf 202317522337840) (lf 16912449553))) (node (node (node (lf 1695919) (lf 125358687682646) (lf 1695919) (lf 1695919)) (lf 35737953542185) (lf 139103053717661) (lf 3260687)) (node (lf 7969822190145161560200) (lf 11806208975238779502624) (lf 128108474179749) (lf 3440993)) (node (lf 99517145063587) (lf 1477237858288304136) (lf 8389501029) (lf 15301640197)) (node (lf 12684992683) (lf 1540282755513507910) (lf 16980599003) (lf 98967321215016))) (node (node (node (lf 14161240211) (lf 139653278580836) (lf 14161240211) (lf 14161240211)) (lf 4094124075) (lf 8523603999) (lf 3424553)) (node (lf 10537361557) (lf 5033730115) (lf 131407143526567) (lf 3391851)) (node (lf 56628540203047) (lf 7315497035) (lf 1067481769849749676) (lf 1105974)) (node (lf 11879702695) (lf 48934106603545) (lf 1153060609606779068) (lf 116560312827956))))) (node (node (node (node (node (lf 1204359) (lf 128654940913716) (lf 1204359) (lf 1204359)) (lf 16040452267) (lf 5973385241) (lf 210015244632126)) (node (node (lf 46732801155093) (lf 16644915306) (lf 46732801155093) (lf 46732801155093)) (lf 68723570860085) (lf 105785658223678075989245982) (lf 3211569)) (node (lf 14832378013) (lf 15235326147) (lf 1071984270166769830) (lf 3342703)) (node (lf 1035920284480454790) (lf 15906480331) (lf 8523735147) (lf 14228185172))) (node (node (node (lf 1105927) (lf 14227767354) (lf 1105927) (lf 1105927)) (lf 864788446778294416) (lf 122610245066955) (lf 1148555359906676926)) (node (lf 30238247673875) (lf 1135012671898681516) (lf 193520355475544) (lf 3227975)) (node (lf 14966579355) (lf 125907840311491) (lf 136904835899561) (lf 3473789)) (node (lf 128104447402121) (lf 16040845519) (lf 140203773452495) (lf 442385))) (node (node (node (lf 1417373) (lf 138551351017536) (lf 1417373) (lf 1417373)) (lf 101167217803412) (lf 6241820701) (lf 3547567)) (node (lf 84628054252196339615170568) (lf 140200686117039) (lf 1603340847951945796) (lf 3359063)) (node (lf 864779649611399312) (lf 127008023044291) (lf 9224444023324234301610) (lf 12080685108)) (node (lf 128654538801323) (lf 1531272257522401300) (lf 16779067602) (lf 10201022488))) (node (node (node (lf 1187977) (lf 139652339056726) (lf 1187977) (lf 1187977)) (lf 136902151184565) (lf 9298154428528259072156) (lf 3375385)) (node (lf 10404224882845128286226) (lf 141300197744829) (lf 1062975421309026468) (lf 3375461)) (node (lf 99517413531813) (lf 12175256455500821782594) (lf 68726792429613) (lf 15704563818)) (node (lf 12684992677) (lf 122610110881991) (lf 68726792364093) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 475190) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 119311441764505) (lf 141304358985967)) (node (node (lf 117108257235091) (lf 17047683198) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311917) (lf 140202699612367) (lf 3277119)) (node (lf 8117414157133615939732) (lf 14161633475) (lf 7047274597) (lf 3457393)) (node (lf 26940786663461) (lf 8707854109071898132676) (lf 7449927759) (lf 15301927012))) (node (node (node (lf 581639) (lf 15435874362) (lf 581639) (lf 581639)) (lf 450595) (lf 9224371956933029675162) (lf 141304224751809)) (node (lf 47832446984211) (lf 1564735) (lf 15504023779) (lf 3424585)) (node (lf 8191210140627843104918) (lf 1026932878448541828) (lf 1925227) (lf 3383707)) (node (lf 6789194545579406164104) (lf 14295916739) (lf 1076488969238724782) (lf 12885426193))) (node (node (node (lf 647199) (lf 125358553464916) (lf 647199) (lf 647199)) (lf 11437260579666835849238) (lf 68725718556701) (lf 3195149)) (node (lf 84122774184073) (lf 139650863194270) (lf 1603340847750348836) (lf 3490135)) (node (lf 11476983971) (lf 1035945575865442438) (lf 7315742821) (lf 1089594)) (node (lf 3288703013) (lf 119311307415701) (lf 136904835801273) (lf 119856968712216))) (node (node (node (lf 1543675923) (lf 16644784218) (lf 1543675923) (lf 1543675923)) (lf 106115288604825) (lf 6376087631) (lf 3490073)) (node (lf 4093878299) (lf 7121298999747529801888) (lf 1612349146718330950) (lf 3506533)) (node (lf 6641602578041397330052) (lf 129207314784459) (lf 130307900350637) (lf 17046741118)) (node (lf 1433647) (lf 999917878962176198) (lf 1711436585126035516) (lf 128654135607336)))) (node (node (node (node (lf 73733) (lf 14630469686) (lf 73733) (lf 73733)) (lf 3288703017) (lf 136354006220952) (lf 141304358887615)) (node (lf 99516339658901) (lf 106115557138605) (lf 1144036915530088654) (lf 3440961)) (node (lf 6375596055) (lf 5704818755) (lf 7047274537) (lf 3252619)) (node (lf 89464347826474012186542088) (lf 7449731143) (lf 69826438324327) (lf 15704580202))) (node (node (node (lf 1630343) (lf 17046683706) (lf 1630343) (lf 1630343)) (lf 1482805) (lf 1810525) (lf 3195139)) (node (lf 711652314142883974) (lf 35738356211743) (lf 15772475619) (lf 3162443)) (node (lf 35736342732825) (lf 1630279) (lf 1630363545428901930) (lf 3506559)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 202317522370664) (lf 15435874321))) (node (node (node (lf 1695879) (lf 138552693194836) (lf 1695879) (lf 1695879)) (lf 35737953558569) (lf 139103053766861) (lf 3162383)) (node (lf 7969714099905612644488) (lf 35738356162593) (lf 130307497681061) (lf 3277151)) (node (lf 55528088969251) (lf 1477237857080344584) (lf 59930565189709) (lf 14362001413)) (node (lf 7315365933) (lf 972894631594852500) (lf 136904768684216) (lf 16644243480))) (node (node (node (lf 14161191059) (lf 128658162139236) (lf 14161191059) (lf 14161191059)) (lf 864792845361676440) (lf 8523604055) (lf 3277089)) (node (lf 4093878293) (lf 9445602264933327044768) (lf 131407277777123) (lf 3457383)) (node (lf 1368103) (lf 981897982156300482) (lf 139104127590573) (lf 12080021511)) (node (lf 4228243495) (lf 1777753) (lf 141304224522429) (lf 12080037940)))) (node (node (node (node (lf 1122437) (lf 2031670) (lf 1122437) (lf 1122437)) (lf 106114751783081) (lf 1558296054712582170) (lf 1153061709118554334)) (node (lf 6641530511650192507012) (lf 139101174472861) (lf 1144036915261587614) (lf 3547567)) (node (lf 12819112095) (lf 6778691653) (lf 860201) (lf 3375485)) (node (lf 101716168335525) (lf 14966972619) (lf 131407411994831) (lf 17046757502))) (node (node (node (lf 6198790635083801870468) (lf 125357211287616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915996881045) (lf 6241869853) (lf 3350935)) (node (lf 963857191810515078) (lf 69823216705583) (lf 15772442787) (lf 3391829)) (node (lf 87045020344130017658339344) (lf 56630687883331) (lf 138004616011947) (lf 1089553)) (node (lf 58827831861283) (lf 1744981) (lf 202317388120112) (lf 17046683665))) (node (node (node (lf 927837191354318982) (lf 126458199326806) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953542169) (lf 1135028616763703500) (lf 3326223)) (node (lf 1269787) (lf 11806208975238511067168) (lf 130307497435301) (lf 3473761)) (node (lf 125905424130211) (lf 1663051) (lf 7315693645) (lf 15301910628)) (node (lf 15906218155) (lf 1540282755513507862) (lf 17114816747) (lf 11274731560))) (node (node (node (lf 945840594210685075) (lf 128658296356966) (lf 945840594210685075) (lf 945840594210685075)) (lf 1548349) (lf 69825364451415) (lf 3457321)) (node (lf 12684861595) (lf 5033746499) (lf 127008828350631) (lf 3441003)) (node (lf 127004935774371) (lf 6241755205) (lf 1135037413930401964) (lf 475143)) (node (lf 12819243183) (lf 729175) (lf 1139548160517701820) (lf 117659824472116))))) (node (node (node (node (node (lf 1335431) (lf 16644472884) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 5973385241) (lf 210015244501054)) (node (node (lf 83417800140907063963435012) (lf 138554169589866) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570860077) (lf 122610245099727) (lf 3424567)) (node (lf 12684861589) (lf 13624729795) (lf 1071983720075411622) (lf 3375473)) (node (lf 1035923583082487942) (lf 14832738501) (lf 7449960527) (lf 14362402902))) (node (node (node (lf 73735) (lf 14362001466) (lf 73735) (lf 73735)) (lf 450613) (lf 120410684874907) (lf 141304359002361)) (node (lf 47830433718291) (lf 1135012671898681500) (lf 1585318752055656480) (lf 3342663)) (node (lf 12819095703) (lf 125908377182403) (lf 128108541542568) (lf 3506557)) (node (lf 128104984289445) (lf 14027440272) (lf 140203773452463) (lf 1187894))) (node (node (node (lf 1679517) (lf 139650862661696) (lf 1679517) (lf 1679517)) (lf 103366241058964) (lf 8389369933) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 140200686117023) (lf 1603340847951945764) (lf 3408215)) (node (lf 11208532131) (lf 127008023109831) (lf 9224435015574619766954) (lf 442373)) (node (lf 128654404575394) (lf 12544200349672429617172) (lf 141303956185305) (lf 105563317338136))) (node (node (node (lf 1319057) (lf 125358956118106) (lf 1319057) (lf 1319057)) (lf 101716973658265) (lf 1135028616360984732) (lf 3408153)) (node (lf 120407194837147) (lf 106115691389089) (lf 1062977070777794724) (lf 3391845)) (node (lf 125905692598437) (lf 12175328513094859710530) (lf 110016824868412175078228012) (lf 16912449541)) (node (lf 15906218149) (lf 122610110881943) (lf 208915598770268) (lf 119858042454056)))) (node (node (node (node (lf 1597603) (lf 12885426230) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 136903762043033) (lf 141304358985951)) (node (node (lf 99516339626131) (lf 139654889193596) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311901) (lf 140202699612319) (lf 3350935)) (node (lf 4228128799) (lf 15235375299) (lf 57731273498665) (lf 3482023)) (node (lf 31339370061861) (lf 5302214727) (lf 7449927727) (lf 15435874311))) (node (node (node (lf 1122439) (lf 15704342586) (lf 1122439) (lf 1122439)) (lf 450579) (lf 9224371956933029609626) (lf 141304291885248)) (node (lf 47832447049751) (lf 35738356244535) (lf 15772459235) (lf 3457353)) (node (lf 1318945) (lf 1026937276495052932) (lf 61030211084363) (lf 3408255)) (node (lf 8560118009301034123428) (lf 14295916691) (lf 1144045712696787118) (lf 14227767313))) (node (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1515577) (lf 121510733455565) (lf 3244301)) (node (lf 119307817394325) (lf 139650795946142) (lf 128108474425541) (lf 3539287)) (node (lf 15235080355) (lf 8486466157489704943750) (lf 8389501035) (lf 12885426181)) (node (lf 7315267629) (lf 121510330671253) (lf 140754200363224) (lf 125354526933016))) (node (node (node (lf 1812111379) (lf 138553095848026) (lf 1812111379) (lf 1812111379)) (lf 136902151184553) (lf 8523604059) (lf 3522841)) (node (lf 2214830101) (lf 9445602264933595545776) (lf 1612349146718330918) (lf 3359079)) (node (lf 8412490009117514285188) (lf 120410416439491) (lf 139104127639757) (lf 1105937)) (node (lf 3288719399) (lf 999917878962176150) (lf 1711436585126035516) (lf 16644374568)))) (node (node (node (node (lf 172037) (lf 15301640246) (lf 172037) (lf 172037)) (lf 4362477613) (lf 1794139) (lf 141304358756543)) (node (lf 117108525703317) (lf 106115557138589) (lf 1004422578034032798) (lf 3473729)) (node (lf 6375858207) (lf 55531042021443) (lf 860261) (lf 3449251)) (node (lf 89464347826477860678582280) (lf 7449862223) (lf 69826438291535) (lf 2031623))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 6241869909) (lf 3219847)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 15504007363) (lf 3244363)) (node (lf 2214830105) (lf 6912794691) (lf 138004750246123) (lf 3539327)) (node (lf 8560118009301034107016) (lf 14698569923) (lf 1657385143260479536) (lf 15704342545))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 35737953558553) (lf 139103053766813) (lf 3211535)) (node (lf 7969822186296669536392) (lf 11806208975238779568176) (lf 130307766132933) (lf 3375457)) (node (lf 55528357437477) (lf 12101532535097922191368) (lf 68726792478797) (lf 14362386518)) (node (lf 11879686315) (lf 990909030104334484) (lf 17114833147) (lf 138548666662936))) (node (node (node (lf 10403111059) (lf 16644866148) (lf 10403111059) (lf 10403111059)) (lf 4228358203) (lf 6376054815) (lf 3375401)) (node (lf 6241624093) (lf 9445602263833815416992) (lf 128108608643271) (lf 3506535)) (node (lf 56628540153895) (lf 1053955576194228418) (lf 1135037413930598604) (lf 12080701492)) (node (lf 7449600047) (lf 5973401685) (lf 1153060609606910172) (lf 12080070708)))) (node (node (node (node (lf 1220741) (lf 16912449590) (lf 1220741) (lf 1220741)) (lf 797232803100295312) (lf 122610379350227) (lf 1153061709118554302)) (node (lf 7822122132367603810436) (lf 139100905971885) (lf 6376104025) (lf 3178821)) (node (lf 14966595743) (lf 55531042086981) (lf 136904835916005) (lf 3391869)) (node (lf 92919941079177) (lf 16040714443) (lf 131407411994799) (lf 10201735192))) (node (node (node (lf 684626317392527492) (lf 126456722931776) (lf 684626317392527492) (lf 684626317392527492)) (lf 846777897163456660) (lf 68725718605909) (lf 3449251)) (node (lf 1253401) (lf 69823216705567) (lf 8634112179769926238370) (lf 3424597)) (node (lf 106113677910169) (lf 56630687948871) (lf 9224444023324234498250) (lf 10201636888)) (node (lf 129204361732267) (lf 1531274456747122756) (lf 2056419) (lf 92369177608216))) (node (node (node (lf 139273) (lf 128657222615126) (lf 139273) (lf 139273)) (lf 35737953443865) (lf 995415378645057692) (lf 3178773)) (node (lf 50031738724379) (lf 11806208974138999439392) (lf 1062977070778040516) (lf 3490145)) (node (lf 99517413499043) (lf 58829979623499) (lf 7315693613) (lf 15435874309)) (node (lf 11879686309) (lf 1540279456911376406) (lf 17114816731) (lf 11274764328))) (node (node (node (lf 1220629) (lf 16644882534) (lf 1220629) (lf 1220629)) (lf 35738222026805) (lf 69825364451359) (lf 3506473)) (node (lf 14832345243) (lf 13356277955) (lf 1071984270166999238) (lf 3457387)) (node (lf 127005338443943) (lf 7315497029) (lf 1135037413527748780) (lf 1105978)) (node (lf 16040468655) (lf 5973401625) (lf 2089087) (lf 119858847760436))))))
set_option maxRecDepth 524288 in
private def p1866955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1812520c45b08b2012a51fc04700920a8a51ec5830a22153c2da4a3b87ee0efa51cc2450482041c04f4a378bbe20d251ac82f05062102468c8d10046138a519c29905910d8e20183629463205c115882a945f08ac3fa4a2d904a28ae115881094531d341158748944f08a4415491980662462512c033040e060a4c4c4031311288e20583f09443089c4064a1f8752102c1e94a1d885a10bc18683768e3303f421846558e32195250dc30106ed286600f802307ad285e1db85c4942b142c18e835311e20efa509c1530481284631389de941f154c2f34a0d8a96179a44dc2190b791ba6262889b0dd1282e28584c494130eac2e24a078ab60c74502c5e7140724a41df46bf8e2e1afa500c1c30a9127fe2cd861c8e3f16d438f870893fb145c2f38899098d27ee38b86e893f30ec42e246698e2e19a24fbc62b0ba527d631582c88d5b1c5c35649f38126090a344c69d0d1127c60b481ac93df156c4b7426d84da0bb238fc7210e3d27b646186ca93d7277434b472b8e5a1cac30149e98a16249c4cc860693cf0ff425249e59332180a4f1c51f0a011c7e38f85e693c30a2c2f549df8bae18724eec70f0e19276e25685c493b30cec1a949d787520fb24eac4ad02d2148427149d3856218124e8c58b0676273e4a186028777002c00783ba8cb3196402749cd8b9a0bd24e5c33b0deb0f6c365870f0dea13b236fc6e10dbd27262a785e6938f153426349c58276263c4df84a6938709f42f549c1850a17aa4dfc93f0dad26f62da89bb8e5626e63968706936f16c429f49b58132036a4d9c94b0bd526c64a58602935f241c36c49ad8b0613b2321c6430dbd26ae0498246935312fc2e249a782b2131a4d2c40f12a1268e2a584c491bb237402749a1880a267e09d84a6933b05dc277499b88061292343c7170d0d182630484ef13331cc44cbc7170de5265639a86c3077d190e2de86430e2112fe005800d097d264e19d831d07b622f41df49918432065a4c7c0ab07b9263618285c4931708642db4989863a0efa4c3c5850c052616214842f077203aa4c1c2690ba126061bb843291f70ac447d469b8e6e0b64322c6450d3525fe19d897d8b2a13b24bdc58512f311d4301489991321ba24bbc59509dd25d621a831307ad15562a985e8863f155418f84c48e37160427f46358e3618d2456c13b05bd195e32b804e8a6b0cec1bdc5b50e0e1cb445643658a6a14cc1bd8364856b04cc15a82dc8f571e9c11587aa8c97192c02149738a2e25ba4b8c085078525be18e84c48c6723cc26246318c6618c2487c33b07b51bae18e8363898a06f637583be81c717841d8890e81bf06ec0de841b0832037c071836306be22ba4b6c2b10c111ad638c86b4854f0c041c08330854b0a9c02282a492d70eac21646478bd61c74323872b114d23de14e88f692d30e1c1954967870e0cc24b2c51d0a2e1fa24b1c85b0a1621724afc29b0ae615d44af4961895a138a4afc8b70096257614e85fa853717dc2fc829b116d256e432840b10ad256611389578452203245bc457116d1abe38786ae92ab152c26f495383ca012a4a8c26b0ba5253e13585d0929b179c4a5c8e90e39252623a8947856e181a4a2c4751246250e46f83da92831c5c364493f8e5a1b1249ec21903311a3632d87030d1924ee19d84ec927312bc2e243c78036005c1e3465d84960b7231ec04f0c7a197249bc6ef0e5a1aa249ac91506b518fe31f83c08d7b1af439086d891db006c00a85110b1623b41ad493385fe0d2a2cbc5970c0524c62f085c4925f191c3958606925b0a642fd46818c8a1a0233dc7170cf524ae47486e48033006c00c84ca9253226435f49278b1613b2492c33b09e123b64768604924711d430349218922247e2d2861c923b180c48dc8e90dad2466103805c8c7f1afc255863f0db522e645c872a922f09942e949158d561b9e39086e68cdb1b8433646918e5a1a42338c7190ce1244e30383970c092446194804a8cfb0a0c2f546418c8219f2487c48706e210ca486c5750095242e291890984de17421e3c443078d241e390871e91ff23fc3a3490588161752481c01b002e0f12480c2650ba123fe115874a91fb176c21648fb88de181a47cc48b07e523de14d804a8d87190c36148f58c5a174a479c3c50dd71bac38786c091e31aac477c7210d7923b647486a891d709a42ea48e98e5a1caa473c48907e5239621d85ea8cff1ac433f48e38a3e173a358c6430d6123862b485d90bf1237e36487170e61237632c86a58e2a1a9246dc72d0ddd23661c3804a91af0c7426548d5852a012a462c3831189234e1d4840b07dd234627184e107120caa463c3a3118d233e2d383a300b923362a68532919705f429185029193154c29846f98e5a1be2463c20b00b923161c285f682f712cc2e240ad815e02b40bd48c38e1e1bd20bdc17902f6227e44f8002918301fc1e148bf8c821baa45ec8b90d8922ee25a85c49173191c35d48b788aa012a45ac6270c41195e32b864d808618de31b864c9167160c27746318c62000a458c4bb06e6151a457c003008618c438c864a915b1bbc27648ab8ae215bc02548a986e2123421448a785761812452c55b11470a2c2f448a186de0c4244fc04f0c6a1c6c32b489d8cae013a44dc5e7113318fc3914897860a0c0429f489582b60912449c09907a9224642983f710c1) (q (ReplayFast.packedGroup 6 0x28643628719020e012c462843115db01cc4b4471983d20eac2288a190bb60f5c1c4832d00960c0438c4aeb881e174a574c6bf06260f12573c44508821932572c6bf077d2b8e22084a495c320f428f883e95bf10242524701880a25c2352c0430e01196620480390cb20d641ad86a515bb0be41904adb8b0a16d256cc40b0b9d2b5e3da878f0cad2b5620480390276031a569c22b10392b4627184df03ce05b2567c2190e852b360bb8976959708ac4104ac98d7a0efa563c6df09492b162c5891d13352b0e189815312c12b06085845e957f060c55ec00f028e234255dc3db137e279a55cc22b103d2ade3228736956b0e8c1974ab3895a147c27f4ab1875a0c9c1884aaf895a137a108c2110b752a7e2088a9e8cc319843274aad80c212a2555c5d90d4e116c22c88ab11ee17e2552caa5155325643fb4aa78456204a552c229145d2a8e11487da954308a43fe4a9f84e2174a54ec22910012a6e419822910111a9e2ec85f70bf60a74455400380061a9a403c8310452201a54cca9908de11d442c4a9990ca11ac43841bf837e151254bc09b052e090a54ac0ab07c12a4e40d8553102d2a4621d8870951f047c0a04a8d840a08240a84a8b8302141a544c05b073a15240ee81c2950f00d401883f0950b28f43e840bb825202ea53bc7c50f2a1f0a1ccc39900d5292e21d886a8f33292c3cc4a5185620aec4074a4b8c0e1e545254927924e27f6444855310f527be3ca89a7930e206a4c9c5830a6125a609280ea924f131443d479d8aa613123ccc823128e20323cac2bb0c0d1e4601c8358892b12541d2849b00ae04a42d884f907e11e361d285b10f0f015c24e4499897a171224ac49900b212523c2c05500a212723c1c3ad097617123bfc4090fa91dee09480bc8eef12dc27f40658b8a052c120404180ca01023b9c7730fba095c3df477384be09543e147718a9e156c43a476f84521fd23b6c7cd015620523b4c3d502120f423b2c3af0b891d8618083230ea51d4600587508ebb011c0754757806a00cc28347538a7e07742bf473f82921cfa3a8c0930e9b091412181e502dd1d26157825505ad1d161b9831083bb14fc0ee85488e8704ec12f82de8e7f07640b6473d87f2264a39dc50b124d00463ab80108e731d4c3b9472d8ea21dc2390c7490edd1c563b487388e071db439646e18eca1c82369c7450e291b4639f87028d9b1d84370469d8eba1b4a347c7430da101763a686cc805f1cf434e401d803a00ba012c73b0049004e009868e80830074020403d803a00f201fc01d007d00ee02f802700750026004805c800f001c02e4005800a0172008c78700211dce3c280108ee31e0c008476f8ef6004239cc79900211cb63ce80108e431e5400847158eee0042381c77100211b863c880108da71e3400846d18ee60042366c77f00211a763b7801080a7014c008405180a2004201ac035002100ce0198010805f00bc0084025804a0042347c7390021015602a8010806300c400840438d1e010a001c68f0005013e381804e8c771c0c31d46398e2a18e2330c7150cc1192638a86488cdf1c84369465b8e5a1b42329c69d0cdd194637086cc809f196c02740438ca6010a327c64f008518ee3288042800718ec00146398c72000a161c58b0585259e2ad89fc8dd7143437540ad805202b2499c51113dd233e2578a769197142c52848c78a4a24221a0c50f134d04f601a88ce8113018409e4017802e022210dc06304350c8601683408037006c19048a98bc222a21d3c4b9119500ee00a803a810f005c043434f8bba22ea1a6c0351265008e01189688697008c4b3406b80d60e9a1a4c035069d0cbe01a8348844b00d41a6421f806a0d2a04ec023065d01060178040803f007c04e409f803e027a050c01f014101a6034821e844701a4111414580d2089201ec02f0079019e0338144807f00bc01f414180ce0502195c035118d02d601880b4816f00c405b40bb806202ea05cc0310171061e0198186830700cc0c140bd806202f2110c023065505ce0348220804300840b9414380ce050a0c2c03303090626019818891631784458433180460cc2196c02306590cce011833282df00840b74171804205c20b6c02102d9295e0338a5694d3007c5344a1b8702286a153c023054d2a0e29285d4950304ec12e82d894ff26ec3024a7d86e212d42ce853e8e1f246c25446ff8e1e1bfa53dc175066a140a37dc7210df529e607c82f094ef15ac29f838109bd195632a804e94eb0d641ad82f9064129ce23d860694e311f41ed4a6f8a9e17a2536c43b10951c5e4de89788e1b1c3438786dc8d0b241c36346358c6a000a31bc21b008618dc34246a18e2a1a82364c7170d920f72535c54d10a129a603980fb0141299e19a84fe94cb26ec2db4a638876179a530c175035d297e46f898e8d1b252c2f4417982f213ba161c58d0b1e013c34682c294bb16543014a5b88d2180a52cc20f02ea06b252bc11901f2050252ac5250ba126e62da86ef93721bba4d4c5b70bd215e648387088aef15dc024857880f701ec4d44a538bc21502528c58b09dd293e28c898a949b229c3028a4b8562203a524c047008a15ea362c3ab08a217ec4b582cd885207a407e88c500950b2e166805705951a4612b813b131e0b6434886c4948f26f44534a45815610041ef4a4389e61bce37987170e62) (ReplayFast.packedGroup 6 0x14025ffc5d70c5224845fc87a717fb124c5fdc2c70c412fe631485d717ef169c162861e97eb18ac48547a78f4e001c00280090e412e0e1d58b8312d51e7e3cf8007001200143684bf388822f3a5f8c139088a129a5f7c107003d2fb62c1880497d708ac4134a29842e195a46cca2911b1235651488d496e328a45b84b6594522d92486ca2912192dee5148b7a8e3328a438c4aab94522aaa0f8ca2903e1254e5148952922328a448842cd94520b32584ca2916112576514895c853728a414d4af394522bca50cca2914311a9e51486a680a728a4029478594521e12028ca2900a100c6514803080ab28a402a4033945200ca543ca29150d00d651480348eaf28a43ab4a419452290251cca291471257e514895e91ef28a447b48b7945222da025ca29009522ae51488aa97d30e241964be788fa180a5f2c38106e92f8e0f0817297c303f40754bdf839207aa5ecc55b098d07660ec81c285cf0a641738bd885e704041794bdd820a05025edc05d04561c825ecc101048527c613089f097af12d42834bd58486091c134816e97a71a5c4ee85bc97a304241214bcf88ea12922f7c28b0bdd030e05580c291e702144794bc78b36187a479c51b063a23cc5e34bcd88d60f6a5e5c48b07dd2f2610f83f2978f056446b4bc588861c025e1c46b07b92f0622183be977f18b42e84bbd88520e9429f4bbb8b4212343124bb98dde16ea5dbc9070d252c962578b24862b0c544574bb587f6263a5d9c43f0bd52ec621f83c28c9308642dd403b8c9200ea5d7c693120e27825d6c5d911752eae14582d68903120419c83da975316143024ba7823602f25d2c5230ba90c5e18b863888e711cc25443c1880e0f025d1c15912cd2e860c18506973f0eac1eb468b8c761a2a5cec44b0bcd0b8612282e1048d0a4631d868b05212e6e115805c94e707fc03442bf857e29ca078c2dd01e20b5a4e7c481139d2e6623589e6972f04dc2554b95814604bc0694b938166050a5c8c1b3036e07ec0b94b8f881e2e3613985d2832705dc0c9474984321d225c5c33b13592e260ac851904320dec34a82d6970f036c06b811b02852e1648789bf133522f61fb898f117a1c025c1c39d08612d0e0ff82f485b32d0c16c4b81823e050a5bfc4750f312df60f3824096f715b42b5804a96f309ac5bbc09904852dd64f684f096e705dc055833b0a2a00e452286cb0d9e19043298689032e031c16a824c913f0cf419f889e96e30a7c150804a91b317e42fb829f054223625b7c2271041254e2fc85f709c2042c4a94b6d82d213825b5c15906f525b628c8585098a1ee652787af8dce1c2209ac28f026a0b7a1bdc9fb098d07d64b689bb149d07c60b4856d0ad609041228107009503de2ad850b0b1603dc1bd4117805a045a07bc58b0a16156c07b89bd0c0507464ee85b481ef0cec19a858b0a1611a407b80630f621c2c23789fb0f6624cc1d887af0f72102c1f640f78b16142c2ad85b5005a162c285855b0e161c2438389fb120e23a426384c50032179c2f4860503a20c6c07b81f1022f193408b41f18b16142c2ad81f503e2232c37785b696d318ac5754393824202d208bc393022e2272488c3d307aa042c48848d5952e23525b3c4d909b60e325b2c007001200c25b1c3f107420d325b0c3a30699273e2c88339139d2d7e06386530d9d2d7638e865b08312d6e0f482a296b30bfc19649c78a32271a5abc9971275271e0ac89c696ab180c4c3858b10f9018e03185ba857b0af42c98604921b15cc4864b538e1216d238cc5d90e3100a6016802907bd2d462a684c49663097c58f4add88122b72589c2870512192c22385610bcd0a2622482890bd51a862048adf162612a42248b308037006c350864e969f08542de4287850e158c2f44b4d84be04ec16e4b4b86022d261c0832c968f2cac1eb4b1b85622c6a5a2c9af09551926324864e968719143714b3b96760d4a5a0c4a5022212aa59fc3ab08a20f4a594c5d916512cf611084e4965f234c50f8071165d2cee49f86a89673102c59bc51f0ba92cd60ba88ca96670ac43034b318262195a597c40b0756287c1e88b2b003e0bfc4b5842b008e17841cd83768ceb19d42144b2d89ca1cfc2a34a81856209fe13f8a8081e70ff44f380f3095119d60928430811302240278674965703ec039801e95bb00e41ac8add06b5009e016802706b12ca62b485fc964f0cd41ac4b258ad21392591c6690db52c8646184f28423164c1084b1f85622c761418b1b82760b62536c5e11271044e2218a6c821f044c08780c69633001c3474b178d5e0d4a58ac7270dbe129a589c44709492c4644c85e8961f102c20887ca8b2f12044a185969433176c22885f70bf60eac50c82cc961b16144024b0b886a09f42fd4b098bb617ec2fc8575116d2c1e23a83dc960b12bc2704b03895a2acc1a288d0960304bc10782f695ff05340e1495d92ba22ac14d4afd908e0abc410429b8bb60a6a57dc31d09912be62c5883e95ef161443a4af58b0a21021e0c31d078125762ed845712b92bae1388aea95e70024002803295e312bc2b684e495df00e41ad4aed8aba16d250cc29d11ee23141c4843115da0f5a166c5db0bf617dc166842c8e3322ac2fc46c58bb611442fd85f703d20eac50c86c50e3215a42b9804b01fa041c21883d7073a286a38cc5db08a217ec2fb81e90756))) (q (q (ReplayFast.packedGroup 6 0x258c2c580f710c618b4555885f0a9a17fc2da870711d2180c50c8a9893cb16544f289769a3315ac28f8ab30a02337c0a6854891cb241c4724d1784322d3268ac15b04812fae5f58812956b140455a850284f709ec29941c18382001a689c15f053e091a688c32f0a0d343e2d3861e9a1b026c123435f86be195a61ec1d51879301e18e83528f571eac60347058f561c1260ac7ab182923663d588d891ab1eac46a4b718f562dc2486c7ab12192dee3d58b7a95571eac55541f18f5607c24a9c7ab12a524463d58910859b1eac1664b098f562c22362c7ab0d890a6e3d5829a94331eac50c46a78f561a9a003c7ab000d00163d5800480131eac0044a418f5629024afc7ab12bd23de3d588f6916f1eac45b413d8f5604f201ec7ab007900fe3d5803e86571eac195404b8f56012a455c7ab11550a460ea82909a171eac57980050012001c01a85049a131eac229844f0095341e235890e9a0b0ea420683d49a07040c5bb4d0183ce091a67fc5e10a7d33f6234862099f71eac0b48b6d09c60e2438249ed91b627b267cc10b055133de0f481e7047d33d62218a0e96331eac0048b1899e70e7c653c3b10866329c4734cf180e202d2677c20903052cee59d83de99db0ff44874c5f8b16317c4654ceb889e10c2674c2b70c15339e2a3853f040a070a672c7ab000e0014004805c99c714fc2a284bd19c3080c0e147198f56115422b8b710e31300e3d58c030bed25763d5862d12b91bde1378ba5100627dc40585d3150618b466a46518dee19441fe8475121d27b60bb851509e10f8619d840118a627b41f04cdf87360c1c1ba4cdd8a46140266dc5a70c4933662a7880499af11ec44e4cd5900203dc404428d851a085c16b4a0387f2280a669c9290bcd1cf622184750e7933461fc8a06999f274c4a58c44999b05f40d94ccb8886283c39289dd0aa616d2664cc4512962cca663c5950de533161b9832e99870fe43754cc187060dda65fc3f708d6129265ec82b02b21f7a65dc127059132962198ca5085132e60228466996f156c4154cb58ff21fd43e087f71967095c1578b1c9963145c18e840306a52d963d5800516c9289e5138800995f200c1138818995b2014655c22710352fb65f68802995310cc653c429024201dc652c0ff01d5328e090807701d5328624885a10c39327e2d1861e993b0fdc285833b063a2cec4874c9b841616b264cc7ab000e00240028714992f07f40da4c4384122bce3d58af297b3044c2f34b7388022dca4b6c54d12d92dfe1688b7e96070ea462145ab8a3e2c0a2d4c50b17b111862d4805b0b55117622e804708c130be28b8c2e9713096c5c4469187fe1a42632c51718c92dce12a8b72913f00b444f49cb8b06272a044c06101111136182844c95af1d7c56b447387fa11ca571c40315c52a261d28a8898a714445c54c298b2a18125ddc5e117752a2e25c8a8a94fb178453e4bd78b362f5a558c4b115612bfe1008afe89a70e6c62941d989a630a20a4c14903b10e4e03b8392992b1eac003800500121b32649c7ab000e0014004872c8eaf1eac0028009000e1d5a48cc7ab12312bce0038af2992309f4647c07f048528ee2218a3a991b176c4fc4c8b8016058c51c430386060ea41104c8987560d3a643c62d0bed32161d485c4990711bc21d84a4861b0c341ba4c8187c231fe46f892295b7147456d4c7d8776171263dc2830e9131e604c8c7784ce091263ac2850bd131ce0a3818298d331a41974c7184ca2a92637c62b153d1a2e5db874885271a2c14948e78762239a635c00b18d531b62eb8629125931ae0a38a3898d3003c0c14c678bbe2822632c31d18c7110c374463d851a17a22ccc63d0b3131863c1832e98bf266430544c38886179a0ccc51b0072097c09d821909521b6c36e867b0d5a27740cc8aef098616f2342c47508860f6c34285e698bb073c0ea82de98b711e42544b0787ee2c1a62cc5530aaa131c509c27d1425315e2af864a8de70adc28781770de613ba364c6c90e6129fe2c28a7f149d3156237894698a70c1c10f4c51931e313e4a0873112911d8636b84a8889b0c9c3b0428f851e11342f5444b88960c641df4a29842628a2241c51f0ba102a6054848307b924f628e803904be24f2626c7310e5e1afc48383bf1897179c4aac31312a931264f089291761311e2038a06988b0a0c2f44c43876a027c1234397872e16d2620c373085130fe10c82de869304c4253430b86160d2261ec1cf05ad16ce2a585b30bfa09f416b4c3b8aa6131a374c55b0dd130e62218a058a9e281261bc8bf0e4a229261ac443139130ce182833092df145c4b74c31947a110c3848907139130be18e85b50f5e1312616c44308061baa615c3050659272e28889ca98530c145f44c278d8e263a160c2c10b26182a240c93f0901309606d80d900e202f2611c09907a53086141880c978f17745e34c1f8a9a14c25a4c897169130764068835159a20ba60dc7370c8a0b5a60cc1090046305e006809e8e0b091412081070e093056259824504821384271810707121c160f4804a8c7b18f43824c138a4623aa4b8c3fb12e1272e20089ca92df15344b74c0b8752302a608c4af096a303e40b80f7103130361dc848b01d210b2605c40b07a130261dc83b70e41301e1c5810b00953016215811901f203aa601c5d911560a842fd4c0182fe) (ReplayFast.packedGroup 6 0x20e44208da1107d374640b887510e6216c1f087ce9b9f1dc426286e5117e236c3928a37188a28d44138c531059352e0298d4b07a601ec1fa84110b9a148c3a689591b9d2e261458b889b9f20043ed87f903321f026a5c8070eca0f4c03d84f7082a352c1968da51b9b099c1214dcb837a177c6e3c3ab169610a20b8c17103d52e862918ba0916705dc4594da79112249c43288830dca368646d8c529b0f369c6c341bd854e368c0108da11b9606f416782a71b4637343ae8dc7085506f61538da30a120b3c1538dcd06261d740de4dcd891a10a46c6c3b7077201520decd8d086200240028c9907621ce400886e10d3a0fdc22181bd0f39372e6d08dcb0bbe048c167475d801200143ae83309b97177c6d082a7085604ac1674dc990f6215c632888e9b430a9c01080571b4236ec6dc84309b8f185c2fb4d9f80e6367a6e2cab91065370e3928c449b770edc1dc80529b43081c10580571b420ab42df85df0bb6141c18985091b8611a46c8cdbb0c0e1cc439789fb120e2d443b88d909b870a9c6dc842a9ac7358c07b8d7696a321e45a88886946f1dc42f449fd8bb6177c51b888f108e27f44938dc1913231126ddc87b10ae223c44189fd1859249e493888e9b730274199800d0eb9369602380490551368617f809c986f1dc461b86070e621cbc4fd8907098a17a46c9c83d0516200261bc87b1016211c61b89268043364c6d28a23000e080c48c80210966136c0a843e181560f826c5c3e5065d288e095812312d610ac2f08a1a8043008425e85e11b5524d610c883c90ff16fc0a84021926a364c50d8db900ae3694007800b06260cb410f8047009203ac6a6842b0b7e368443f815308d2015c15685091446008430381a99b161cc2010c15308d2176c1d5800b0a12102c50f83f10042056c0d485d30c5e1bdc30387310e5e27ec48384cb105621d46a188788043008404c80b49b132adc5984a2382a6176c02b83ab001628dc43d8889111e30ec2a988bf0e4a155463a827d10162de40ad80b51446362243fc5db10fd24d625c8d93143636e410580571b4a0eac007800b055a0c4c284832d008e01246d080eb02a6353421585db08d22a2c19783e507a636ec2918021013224d46de8db58ee236d443c4dbd9b7a1324415881710ea36fe2c28a469b7b24bc372493590f6222444787f30fb230ec01c8409126936ee2ed8153055a142444686070e6221dc442888b13f630ea6dcc5df1b7212f46d54db98bbe015c6d2800f001635346dbc0eb008e0cb26dac54d110d36ce3f4887310ea205c6d8cc2913322b326d7c851102220dc426884f198e1f8a6d2cd931b4936b630386050b1635da6d5c20b0406150243fc2ad0a1221fc4464da98bb61b9445f88e90e4a181c51b888f13fa31144234da78dca23a4303888c9b4b003c04e82210966136c1c08da19b42368e0958123085710ac2e0842e9b43001c48c820302a1367e07d80ea9b27016402d8d93059d367640187fd101619446ca4d9b87fa2182597cb2f13ad249643289251105364e6c983ab0bbe123421483690bbe0eac007817b065936666298d978dde28f26cac8030ffa314c4024d93801e364c1b482208143035c06c81010141364e02d80591b260b3a6b4cd6910c9364e02c800f0016363407580470441364626285e71b1f110c4264d8d8bbe12342174d8b93f6265c265897e9b131fcc444888f10f62194441882106761e744f686e492ff21d442d897f10e5361e44288770f3a222a43fc88510ee21fc4458c2912561e726c2c2691a29360e3b88d7f16aa1cc44fd8997098a21d442d8c5310e5360613482409aff222444189270f5e28f2304c1770c1135f6447847510c535ee6bb80f71af311d442d4d7788ea21726bacb6f101535ce25c85c49ae30cec42f4d6f910620fc42e87eb10fa1f444bd8d6d956e345a6b5c88f10c6221c440865118a535a642b888308862e126b3c863110e22044e587d69acb2a143e94d63911e218c44388790a9a1314495897a9ac3219451d88569abf11d44304d5d925613126adcd5b07ee0ffc3e44d5b909210143e54d59903628f440c4d5781ee1a726aac38b19fd1516440843f10d1150e2a285bf0a850aae02380490555354e06d8a83008131062f083b7188104c60b48261047d045609884a7022a031a698c0071a6135361d58b83143610c2666c15b199935262cd8d4c92ab2554392415d82ba23424aac9dd0d5e16d44aa8352981b0ec41a387a7181a35242e2440d881a341404c83d3070e29045b88d5182ca08fa6a7c3ed07de0d1c0598b64807704e409d803a811303bc0444d4d8bba1892682c0991a09352e2838505095a14aa6a4c4b9096e1c823dcc9c70a9a1ee26a3c7f10f221f5a6a2c4370e01350e1428a6e9a83050417a4d3f87aa1da400f4d3d886a0f4269dc5d70b8934e611488229a6f0d1401a4d358ab6179a699c6df095134c600280090e0534be1b98ce6935308644d44d2d868a0d1c002803491cb0024002800700211a4e1418b1d11ca1a4a0b9c1b50366077c0b94d2b97d20f5a694c1df00d1349e0b182449a4b05ac38284e481f3034c07c81429a47220c3f9880b13aa21ea20ec43f0839348614b82950095347e50f8c0b020e0e240254d1d8a4e253a4ebc40b13ad346e2fc85f708b22dc265fc437063a2b2465f41c583b607124b1c85d10b6)) (q (ReplayFast.packedGroup 6 0x2062698c005193232540038d571a61070e2a1805b038503a607480509c7b05941204e3b81ee205a495c92b152538e610e82ee9c6f0e7c50d4e278a12389c4464dc78bbe371c6a683d3091e367a71ac823056e2032719c84712f220e2092c429024a10c2718c247154938be6cf82469c5b218c48788809c57217c70d89229c530aec4084125824a367a713c83110ee2214445881d0aa635743ca4e2590660aec40f4a93838e0aec5494ba781b61d445d380d6924f21ec444888f124e2264507459590662204443881f0b2a229a549ca931055071e0e388169b0f22344188861103a11d415d8d8695271e7441741c7952613120c2c185038e0832711c82b197a132a710c82b056220f270fcb4b065a0e1c2144e1d90660ac44224e1b905e0ac44204e1988a20d2a70bc00501d538565a485eb141e28d2708ce111c27162c2c2887c9c231814707c73313ba16ea706c2650485381e1d589d71c0e0fc2705c853110a218444583f91409382621980ff08cd381e2438b648d1f04ac3474db1897a36c2702c54f1035380e11387f69bbb108467f83a50b6127064bc88268ebb0edc2f0800d06e61d724afc62d12bd06fe42f802198622172008c011037e0084211841f1bcd0b864e08ddd0bcd0a9e4548466804306fc26d8011070e0a9c00683b706020c9c01084330bbe0b8455249c1938238064e4880485c322a416582e11a42027c13182409bff1c744748605111937f655288a98212042c12342a79bfa004415383cf037e136c4544dfd854e06fc6fdc3ab1bf3133c6f04def904e02ac3e24de3910e218c6298880854f06fc26d84cf054e00424d5cd21048122a66f782ca83d707ac5b88aa4854f0e1c59e41bf80220a9c2f089ab025610840df88a9112e0e9400449ab854e17844d54285850a0a0c3fc4db180fa01425a4c82b0cfa20f2569cad310611bde1d8838706660f241f642a78dee00445a482a7079e0e1c6d84d439a4208fa37bc50906260ab45a48011054e114437b8b4900220a9c1e783871a8636c655282cb04ca352e69082429a872d24008838716b20a9c1d583c907da0c4c2288509055a361c619cd5f11192d2600882a707560e1c2ef8a89931a0cb24d5c2a707560044454800d06021d72454c011070e0cb23aec02108651a3e02c8123143610ca295c8770dd2222a294c62d15d50a9e00883870665008607f812301d500460108011054e133c198c3ab12610b9632a85610c95008600885e1054e133c6d5802105ca04ac5448009059d0b9600885e1054e133c0108c41059f37ac1728220854f0cc40108011054e14ac167802100220a9c2958331075622a400485e11b8e186c5a4852906590cc600885e104162d240df42a78bc20a9c6d181bf066236342148a89074a30cc294c04919c50cc615385e10eba002421883310b860b960248ce6837f082c0df8ce2819b1c8438186e10d1e36c43664011802203342ed85f705ca17f2066c0cd0a520ca41938de30022352c26d8021059e014c5528d21135514a66f18011019a136c28485290a3e14946a18aa508d20ab4132824104fa37de6f886070e621cbc4cb89071be637d6443881f11022b343f84df38bd6110c53788509be3222444788571862220a6a1cd4b059e016c50d8df093e30fcc1f6840f07251fbe41a8d43111d14a65528021019a00446f18df31a960b3c3f781fd040e136c294826113e2090401f8d21064a014c04582e08fdf11a4156852111162234303873313ba22143f7854f15b537ce6a582cf00b6286c26d8df18856367c6f7c2e1154930764168c1d0fbd37b656588349bbf377c42b4b0d961a202a6f5c381060208826f4cca30855350e4448d431015378e06680211bc5379e26785c49bc7133c6f18de09bcb34841234de3876e0ee45cd8c089bc3177c2e2401180220b2a550caa1104d377e1fc88649bbb153c4174b798a9e2222008c0cd099e177c50485df019a133c010831316f2185c24485f70022171261cc7df16e61f12008c3b707721c54370873900220fdc61c4dcb9072314c41f4d4b80b2286c6d14b798042177c5bc83b7077236ec02882c896f310b42148123143606f602d82c8835305946c040cd837a0eac06685db0bfa17dc1728b4b0852185c16540cd837a14ac0108d4b1b960b3c06681a88def11a46c340cd8a560eac6ee82cf00b612742058a1f08d207f41038db5055a0c4c2848ddf0a4e0d3413783f10ba633c406682e516f206b437b81531afe181c398872f13f6241c264882b18ea21e26bfcd7f111d377e2058ddb154937762348313055a14246c34ddb98460f4c67880931a6e0fc265eccbd0fed3766264887515b61fa26ebc8650fb21fcc49383fd122b24545774dd5875610ac6d4cd9f07a536260498aa4986f30dc6d48b50944720ac41e887b0fd21f3c6c48b328a57016451141a99a9606f4156805b00ae082c10381fd05960eac50d842b1b3e10a41e985bf062614242958a1f0822171c2e68a5705ee03f4075800d065a0cbc1558507048a35ac0a98d7f035236b2295c3130a1214ac445880704c2090c122827d02a61dc451b872313f6132443b4dd385fe0cba6e7c2431549372e6a582ca9b6f221c2ca88809a9706f41d580210bbe35340918dcb08d2123430d84891232352c00480051b6d352e0918d9f058a26346a54da18ee237442628dcf0dca) (ReplayFast.packedGroup 6 0x70e067834b15a6004443f81c3154a2d2c1968047070e012429183ab062614240e383cd0b8e10442e682450e9a1d4463181531ae617846da897706aa11a46de8e5d142638921aac42b180a03ac17a805700d1071e1d583d31846024c09285e11b6a071c566848b08d202d41f8833512da09944bb8e5d0e62284c35687f10fae00e41aa49779b6a21ec3f987d908122454262496d8bc236d44fe896d12ed071e1d583d3024a17846da80931846375c4b18265038e20cc40f8dbf110d071e0e38a239cba284e398872f0e6627ec48389dd146e284c6ec41c7875611a46ea8c0500ae01a4176827d0bd21c8c38e89fb11d2071c54986050456161441740b7824202da4b1cdb512c625de43c87f1108a389453f888692c7258c4b6cdb51cba3574511496388ea216c3f2883912da217a3c3c05b0f0d070e569887f0756033c1a58011062614245a5832d008e01241c38963055625dc675840b190e17840e14ceb8a4e09bc1d5850907a604942f08c8719d62b3424584871a62087c10e83f10197032c1764c879afe35ac6bd8d8292ef0eac284862f190e102c0e185e113fa25dc6bd8d6a838710a421886750f1a25a424e800b038601ea643c527075614241e985d3024a09cc6758b2b1cb225da4b1cb4b065a011c1c38527062609a46318963079a171c2088e45034e0bd45478a570855258e1d5850907a6308c09285e11bd235fc6da896308ea39746ae8dd098c736943178243079a174a61bc05300aa01446984a9d81ee20aa521ce5d0e6227ec71184c5153927f62f089fc92ef17846d38c371c42387407b8e3e90ff033c04e42cf90f6223c6318856819f133c06785db1412033c2ed8ad30a4a147c267834b062614240118c87059e17f413e8c8d1ce237b43a4882d183a194441347499c26293439887370c8a07e43f5883f0e9220620fcc6ad132e35c44be89770d5a393c0bb833b0fc9033e56985250a3e136c267834b019e0ca443f83cf154a14240fc82651a8507e621a83ab03f227042e2842313ae371419a8ded1c2639243ef882d104620340bb82b7148539267098a4d0e660bae4ee82ea938335ac6f68e1313821cbc6fdc907133133ae5958ceb085521fe43f8aa4963f16544474a85875604946a68a1b136f01646cf487f819e0ca456984db10fe26ae13289aa90ff033c1d58ad30a3e136c267834b163e26dc54283ab0a3e0f4c611809b10fe37a65668ceb8916121c678821f07e121fe28f85250a1221fa598c22b103526de2f08e43177a26da58fcad30696133c28f80cf0a4a142426981f914360e744eb887e950b0f342e6824490ff35ac6f68e1313821cc4399899713ba3074175c22b1ab107e61d585e10eca12645ed40cf95a6147c26d84cf0696004459e8023059e2a9467585c10092011c6f580230a4a147c26d84c10a122a141328241048a09f417585c7019e027c039842b08d237c46fb8e5d163e1652067c08b019e0bd403481f903f621fc02942eb84fa37c42ca82eb159a11a472e8df7163f1cc4399899713ba307415d8d58959b37a41f742eb9be2165413e804105d6027c039842b08d239746fb83e10e660aec4ee8d58950b011c2848da51cca091c120808b00e6093c2158df108d216543cc87310e661cdc4cb89dd0c8a30746ac8b31150a2c7c5708acd0fc133ae02480471bd6008c26d8dfb154a37ac292804109b6133c1328ceb048a04941d883b9013e0bac2e380cf05ea01a40fc81fb02a236ea175c26512a20bac612812101b137ee0238da5154a33ae7328247077204921a5cad30022177c1a58ceb0a3e2d2c196809d070e0eac09285c507a613d4735434b8bbe2b4c31386c50bee17e41c3834b116e07942678b3c99d700445698e491bf633aa737cc7113ed33ae1d585df16960cb470f8047070e33ac247848d024a25a470b83d300f6168c735c5c70c3d399e11588169c9b08ac3d34dfb9bf639221f0c82d104e1f1440683e1105d392604e8ad30bbe004426784db0b8a399c31586210c3e123c2468e4d1c9216b2733c5090626004456985df099e136c59e85c5076214941dc8e6711e239ac73748f19ce220cc416882511e2209a737ce6f1ce30ff420188489cdf39bc1df8a2a9cdf1b0435f86af0e4639844ec4e6b9cd6395a736ce69109d392e72588629cd737142218a2a9cd3110c4404e678092011c7328da50c56099448b861f048a28e40678a7305e93996123824104d6027a731c67d1296274a730c5eb050a1fdc4f0882293b322044ec8862933317ac2f3854f146916566fa89990b292cc6417888710821fb459887d29cbf0e8410f4e5d93de261c4174e5b8452201272cc46908552bf657e883491f30ec447c4e579066110c4124e3f905a0ac441f4121825204842154e339c7e180a4e0ce3313a627025dec5e106e22ef2217c475104d0b3e2f08deb04420b3c29f85471c86011c005842f00b216c26b8c87d1ae20d4a72ac5df085a10c42468a1a9ca721744c787d0839f16ec0e785b4959f1f243f18acf106d0fee430885307f61f52478c33b178223c41a94e4f9c9e204a53cc0fd14f1394648788189c9f276440c4e4d951a36ea179c10705e5392e22188489c9337ac1678e43000d24d649a87e89c8f01c40184e4584c20912217c5e101d607041d2842e9c8714fc10285469c8320ac45388169c7f162c6abc82d0f2a)))) (q (q (q (ReplayFast.packedGroup 6 0x110c39c49fd855a0bba4d4c005163118f65b885fc8acb159431e474589761d12015c02d005613c24d1c36d0719033e28483131346033a4b1c13909552536373890718b10c1637d8907141e0c14464492f8092349247cc093173d22e645c816b116e2ca245cc1e50ad212bc0b18b7106da339a45ac43301fe2dea458c2831351226626c856b0e09225e04a823e91270eac4494891883e34245a34807877217121aac3ab06a91bde60485c486ab026c1aa41bb8376192a295c4d7019d13e630386030b1638fa27ac9dd1479107e684896a87f7253430243559a120f5a192c1671a110c1621a835d08510a9e26983f284c700245b28bc883870f441eb8099082905be0f28d0882330dbc00440cb809232e2008c5090626032c1c3841f019e004428f852311322d6419683c9079e11444eb800f023205bc55282650e9905be2ef85e113fa2a94317895112c504660658387019e004428f889907562a22008c0cf083e032c00881190bbe189427a816f0386285c70c41c38232107c00885df019e18840b78629019617d422888b71a92336c26d85210046088c0078bde82df032c21a816f0a120c4c295416f8022033c20f81191a92177c3128e3709f2032c21a83130386329c1938e0a8233032c08c845103860bfc22b85db076e107c18084331946003407588f9112210d4189888d186605ba08cc41f01960c4c28481190bc2070c17f82630dee361a131c32709b60e1c15388068233107c06584350232070c13188970b02222c44688770ab6207441885e7057637fa131c38716b20edc180843301fe328c00680eb11f20c4c6198e2683af27ec36d4119864a107c0658387086a00441898deb044200341db82ff086603fc0258ca301d6046447c888b1c16225c458858103b6075c49782ed100e098c1fd888d10a6207441883bf1172229a0f5c1c710f5033e18280cb070e0ccc20f801115a6280c2ed88b50196280c067841f076e2b4c22b83010bb610cc1c3829b0a4a003407580570446003c02c88b709b6133c1aa81c903d5280e0678301076e0c1420f80cb070e280c2ef8e0894072b4c29280cb070e0c1406782ff076e003426d841f1406290c2f08dfd14462a946908e649447142421a8a229487032c1c3841f060a033c1db83011c11288e6f685951332384c391871d132e23a46bd89d31839280e1f684670b9a0424085823f154926365288afc925f214c418884310c2280c33e492b8fca21744ce881286971f8c0bb8810860b0eac18285df06950c1656980cb08a2107c1c383130a120c945ac89d7060a1784643474982ca0912182cad3083e032c1c3832516b2275c2288453075610d41898509038600341808305086603ac02c83551ad61ba43a448998a3e0cca211c825170a20b21a5c98d06950a6e316829a883f032c211841f131a070a3a4c97f10e50c9619381c284ef226461d41f996d61c8a0b7c853106220741df82bb125e1aea090c6df13cd032e0e1800f076e0c0417f830515a635740b780cb085210ac2ef827703f2177c18985091b72372402c8057024216bc47c8dbd0a4624ac6b18d7883f30bfc180800d0626142426d851f0a4a0c945528df108c233ac67f805701ce048473288f904fa35ac0fc8e710e9235dc41789ab9862209213bc301076e10a42ef800f001a0c1417f83130a120c9c4eb8dbf04ed24de0758d9f17c201145ea42778a4e09dc02c80570b5e2e8213bc42b1b3e2f846ea85cd1b9d05be2ed85c48197070c18083051aba2b4c1db800d0022032c246848f001205bc72a8969008e12242ef8469062614241998dc707ea10442e385cd1a1e29e46d0893682df0edc6fc40cb88d2070c18083051aba2b4c007800d0022032c13b83130a120ccc0b78523125737243ce8d9112562d520b7c049008e14240b789ab1b4a399452149ab9b921e746da8a4304ca288a3cecdb518c509de28484db0a3e14941928aa5135637c42ca8e5d0e621ccc4cb89dd183a29446fb8a35050628f441f40cb84ee015c02d846905fe0edc007800d06261424193849d0816287c1f88d830a4636cc31780cb04fa1e726d9cb8d0169032e02b826f043a032c05a4d838816015c28485271bb6290e6da8a431ae909de23483130a1235fc6c18dcb1b6607e4291879d11e209dc6c84dcb890e122c0044db38a4a07e26c1c30505fe003c18983271b66360a6dfc523190d36f65d085269b67122c6d3c40b1c0d360e6bf85091742321a6bfc3a50b5d35ee6e588409ae3110c4084c63910e2154631887883f30c1417f800f174237c45aa87310e6a1b7c28483131ce207e44278e69133535be3f6885f100a21443e983f911e529e653c89689abb17845de4d4394722a9267fcd2119d6091c12080e704c6027a675cbe11c5d1bd619d83f90de9331e2a68c638b0a30ba4c3c9871082251c40d4bbd876e19d45de8e43001125fe42d887b0ca225fa61fc87d1112217c7098b518ca224ea3cec79d1c26180c398872f13f6241c51b8b508f3b21ec444879d111d29964c3858514c927664ec88829363384c4d849d99c7e35ba49bc9d9126e378a549c51f0139284e1458a6e92ef210461f87ec92db110c428479d8f3a22642aa487f90ba1f9441c885f198e204a1aaccff1c8616c20e1caa515a6070c2ed80cf1c3217dc2e385fd16e20e0443f83ab024a2cfa0e3ce211b65) (ReplayFast.packedGroup 6 0x171471e830f181210cc0c4805701d52d26028805500a62602032c0650b8a053c60448d593ee34841e5823e86470eac191401d95a60eac2ef849904d22d241aa874919960144019801d1b7234246048e3c84f72b4c29382690182142413d8577002230fc2058c0b0ba6113c68488d50c5d30fe4bf8c3f1ad633ac7098e45163133ae43286471c8909ee56982690756178413d83239696387c0088429064615fc1e78cf684f72b4c2f08e7304d20eac1aa8ccb04f61d2647c80930e923422665c5e10e8a0dbc1124c9b8c4218740de8c9a998709944fb46f79c8221ea323ce130b06222213dc499186d03066e2864701821bdc13d85df15a6388c2e384d084f72b4c292827b0c561724661427b95a6142429285df0c3a16045dc8621193606fc13d86f10e1213bc6ac817718a61fb25dccccb10a11bde06084af0c8e177c4fc8647018235742c08ad30a5614942ef850919d628b437b88270fbe2034411833b02ee08645dc84f29abb177c569861d0b92357237bc4af08861c7c2a584e502c608ac37b4d5d8bbe14ac31288991b6533ae2ef8ccf8c56393473c4cc38082330c6188ccb9b322122661ce7110a2217c4208a351aba0cec6f987230e4e1afc4a086df07860f7c255807f014604bc0698dfe8c8f2b4c06085250a12191c58f86470a1226ae6f68e291356153c7098c31185b291c408464795a6030429285091602191c43187f1111e207c2c5833b02ee19442794b01895e294e2f089f88c8f03046f68ad30b1639c42958509059e152c3238717104d191e2a5858b199e2264132883914a23952167c4af0bc213940b5816319ce0dc416785b19b761712167c5b114a503066e280c1169213c4167884d10f6162c39e8ad30a4e09a45a4887b0a12178471188171c82363c1fa85c70c8e1ccc39a8e6304fa277436f85bb09562c0441e4b4987622b4c2ef8e230b8e1884268861d19d632841058262953b37c46168b46859f142407b82cf063a215a499c55b01ee215c499884694071bbc4ce44f1953a20d2060cdc50a120304278882f104a20ac2c18cca89e30304278884d0e7b30c443a44f195a6149c73882690e7a2b2c0608db50a12280c6618c2d09e1280e2ef862b0c3a160461688511c8a2122060c73d15a614242f0852701822094415831d11e1030673882691596280c4268d8f10b60cec6e08b490e461c9c35f86ad12821b7c1e1835907be12ac03f80370146030409780d30f9d370631586210c3a0b1416385a11b0700146c14a039ce209a45018cc309e239dc2ad89329987212452cc55b185924ce6e0893289e320dc2ad833b188a1c8c39289fb0d5a265c4ee85a906b213c42de8153006e2962501c62b0c42187416282c70b42001400388e5001237545018cc30e7139ee385889a9cf318ac310861d058a0b1c2d08ce49cef08ac4074e4d8c42187416282c70b42393239eca9d0e7a21346c78d7910b6205c1fb87951ceb2b1c39a473d96321cf45a34ba7813209ac2088ba69ce7102c7114689948a02ac12c86890d9d39ae11587dc9cd308ac3e14e59828e00ca72ac33b1289388e1d88e2307dd391649d894d0de138de5a888269c5f1c8c2f44e29966220ba713ce291049388e1f684d3195113462ef861d09a21882710c57308aa17da46ac8d51c7913462688c9a9c3b0a0c4c585790bd91be637c87069c3315d40b084e49c1722dc2f8816b09c93826416882f0b061f7c4c58822830b0e7c1bb4119801e061408c4e07921a17f427281e5054537fe09d87d2971720b44178b8b104d37f625885c48187208c406882701861f126fcc3c3104937de52485fc837b01640de436f80b200341b780eb086537a60f280fd0095064e41687df104608640c94de390221fd438087c29bc318f41b6853e9b1b016402b85ac99e707a412344d18bbe0e8c679427b8df6241c1cf80590b0214ac2ef84d11bc236346f18e571aba29bc2a7827a9bc7179c2a584e502c60b82268c5c309a210cc2148d9f086a17ac13e824705c1290e25789f883271f7c0c9880c916b0dcc62088b514853686268824094a712bc6d08a529bb739346724dd986e21d4a056c33d0159375e08e812701b134d669a8b489bab0014003855b0d39352e1308d4a9b9f21cc7368d349aab0db46aa4dcb858a0b1c64c4dc7905a36fe11588189b7b25ac5cf81231b3d36e64b58d9f173d36ce2578dab0a8236860a484e49b231c8c6c3c6bf1311017e02f87b4815f02bc44f4d83800e002434e4d7b801a0dda6b1cb9f0e9a09140af8d089abb25b44434d2f905a243c4134d25909e24ec42449819c2e00244c04cff907a31144154ceb8912177c65cc12702460a9c21945539c2a395c6c7896d0aa6311467a8836818704ec0614ca7850a17a25dec4bb06e62ef21aac04506a906ae13380db035608fa643c5df091218723a2c3b70e89318e4318e4b107219f44134c59816200c261dc8c313ba163c27781ef0b6d2d062c78b41113930ce22883ab0bb617ec2fb8b7107120e14614c125173d1a6e34d8c28981307940f081ac97bf098414c8e3d116d2f2622a88b716e238f238cc5db0e32300a5b2ccf71a112d66080810304852d1e07b8854963303dc43146898d120932544c3ab07a126564ca860494f3018425547b18d8e0f6a02fc05f0f620cec1ac4a438bc2003c25d8d2e944720b433e883e9407)) (q (ReplayFast.packedGroup 6 0x20ba4d5cded1c2626ac2018a4d0e6227ec54e8af1907a25bc4204a9d949a1cd436f8e69144704ec25549ab9c26213c428884d0a161e762a68c2c89df293439a86df179d02b63e887c30f9e142c05684ee8ddf0aa442042cd881e17520f5c05f03d62a7402f801d059a173c2e885db0bee17ec0f483b10af6119c51f826b0825119e138841283d7017c54e805f08aa098c2ed8aa515e22dc46c088d516e217e42a5846712ca07ac6f68e13185d1346415850b0f39119e6d7885685531534617426380be176c00e86270ba22a9438c82a880bf119c638846700be098c2e5862f0bbe388a131c467154a09a402f82631b3213444408511163d134602f82631b32119c4d58a2284c7177c30e84d10c4232842d1826288cf017c5e8801d0baa103c01f8aa508ce363c6cc86ef110214446ca8b1e8ddf36642338df11c2636844168e6d10fa1bbc4e44da188ce26ac6ccc05f16022f426cbc2e9036d26ae28889aa9b2b30540b481b7036608740c44d8f803a17443178467954a017c00e85d5081e17441d8862b08cd23c61c284de80bf0074552805f04ca2f04478888110aa218c4478d7d07ee2742478c01d17a2017c55282651782363c42e8e4b10ca204c2c58827114e1cc43978997120e27242f3885f0a9612bc5b688f10fc9363e6c78a2d1b2a395c1fb8475084536566df8a2d1b1e162c4bc87350dbe365260ac1631829365622183f7179d363e00e805f154a09945e08dec9a5f0e1c26f4bc18c561742478c5131339094e12982570f81017e6e2805f1b8d237e46f8d2e8327022c121405f945a2f4400e8aa500be208c4068c310a2220bc47884af0626138c26f815302d2152c3ef82551136064c340871280bf28b45e8805f095e35aa02fce71003a2a9c73b84430cfa1c8c39287270d7e1ab44ee86df078e2f0418984df0a960cec288844b06b2226c2de84ab00be085c01d4d6b98622cc26aec16311a134f66f581499c8605242a34d2596fe208267cc8e90f3133de0de862488cf177c5e28467085933ae49c8d8c999710b421983831bfa0dda65cc9011549094e12882530f8d2f466e28bd1146130fe394864519652f466328a2c88cf10cc065838319f22f442334c07904608a43fc4c0584521f125efce771045098e2ef83b11972098a5e4c881109e31944394b47968e2132511c24f1cda2c745114bc596ae090c1228da51bd12e560f2804a96cf08a472b4b5780e603ec04f48c19182090a58ec26b154924a64948bc4878302141e04a23905a2204441883f1c7e1f445118bb7163925fe1348aa492d731c42e8801d95a600742ed897f07561b1422885c707a625ac1e880fb002222ac5424a15867628524bfc97f15492cee2e980d3082525fe00e8ad312fe189c38c85db11aa326a578c5db08aa22dc5b881e70bf125fe00e85db15a625fc4e08e230b8e2a764c98aa493832a942ed895f0a4a14ac28489ad1bda10bc71f87eb107e0864708442f9c2603ac3988987149a10ba4d6c569059d268e4c98e0b0bea36824c9c5db161238845b8497f92fe2a9201bc6bf0d5a250436f83c5006e0d6a4bfc01d15a614242938269132639c4124882d109e220c439881910ba35dc15d831d12461cc439a86bf0d5a250436f83c506b6394c01bcb07095201fc01b8b948493176c49289a3049225fa4d1c5db0c5a2f7c49649258bb62574738824910f635e44e8885a849339c44d1886510ae211c4108afd063a0cec6038a1516761aac35486b3086a1b9c46d8645098a249427682490b65268e2c58e370b1639c45268731132e3494356831d0456393a4c9cad304d200742ed8bc906dd24be2ed89a30c7923562ed829b0c5a099414c892d16fa22da3cec827106a20ac3ef882f104611d410c854d14c907d62c5847503e91d264238839101e1f8457c8a5108ea182237ec3ab12711bbe38e88e9114e206200ec01d1b8d13d60ad8a38864736546cb880481ef0c8c6f8879d01ee363a1b7c3b1085a10a426989f0864736d46f8879d0bce2a7439284f510e909ee2c5888e819b162c43d40c1871615fa00ecaa515a603041d5801d0a5603342ef8749019a177c00e852b01822b4c684816b15e209ec2e482a984ca326a13dc0c11a1200742958ad302d62bc422780cd0bbe39cc1d5817b06aa1494284832301262d24258836f09ca08942a58ab106ba38a44c985830dfa03ae4cb8b571255033656980c1003a14ac1aa85250756142413d85bf0bc21bbc47c83d10b9a171c497804b019a10ac46a80eb05520164120806b16cd03361c284e502c60dac02e8721019a0aec38148d5980a10ac0758057024601a417a46ef8a122b4c00e8525018214ac13d85e1163e16fc21a8d0902d624bc27282650a9637b44e089d7066a38a472489ad0dde382213dcad3018200742958355075639cc13d88d50b9a099469e89c091ab0074060852b075605ec46a88f91b7237f402848d595a603041d5801d02f614ac1aa8e7304f614242928647163e113c684816b0646024c1e585d30c5e34845a48da106de1394112854b15620d7446a89930df61c2451e48d591121c5c42f432382d6091213dc52b16f60b3a00ec0c107562b4c293826904f6177c191801d0e930f446de85c70c410076060852704f62b4c13485df064600743a483550756113c684816511aa326c2e38893007e01945a483ab00ca) (ReplayFast.packedGroup 6 0x840538863111e38944d540a7954e008401684691ce22744550402191aa099401684690bbe330c246848f0c560fd40108c2d19ca14b41628b150c3e04bc5a1402184ca2f043158cc3014e02bc60c802110c502be28483f50c5602bc52a81551b96207c3f88e2d0c3e05dc365833b0b022c820aac4430b2d02be55c8a591ccd029e3158ae710aa0b1430f85a3177100a66e3895900521fdc413882507ee208c0168469101a029c41a858b056e237c30540a7901a208c413802d08d212342478ce503da029c3ef80af1056055472b86271325055641283f7084502be05786270e3220bc2c1854d140502be412882707ee1ea43a588331cae2a144fd86bf128216a46fc83dd07b6055403680ae814f209c41283f704d2029c52a862717e5029e4138825193a20aa014caa712b200b45158a2f154a293c234841707ee029c4e086351bda191c27c833f0e621cbc39a89410df61b7c598802907b62ab449288ff067a06ba0ddc7e11166203a0d7c233046208ac31c8631101e1adc5f881bb06c9029e0d78959005a28ac5178aa5149e26343c687871cce142c3a48e6b0492029c13581f50a96257c25e84bb0e9a022c3c241f583ea37b24afcddd12bd09266f6864703321bcc40d41af92b228ac5178aa5149e0924134802d0f0e27040b48c15031206bc5f18240849325645158a2f154a293c2888248814f029c6f64a2f805a11a45278627145e1ff438c899310be2d5c42d4a2f945e264c1158b1e949f00b42348a4e938723bc48389c31181293e55c8a4f1c96318c61dc9af1335293e1158d710b2d280e2858a03149d2c5e3658313162d30b64178be519c9306642f8be511c9300e1fb8bf39cae108a58ac82f1066395c2a78b150bcd2f961628c9e9297252c3ca4b858fb2263c4104ae7800a00245734b578b060aa258fcc9d102d097612e87c2960b09cc52a4ae7800e1ce2566c58310a12b2e25489af18892a162ad8a849543377c6b44a7f87ee32fa0ccc54d14fd01862048198802b018400a493b8a1a24ea459c5131165232e25d88ca881b099c206489f83d6227a544c5d918051d5e2cd8c87096a17745e389210c3a124c48c85070eae080c2a48dab070a337a542c5191cf503e66cf80f894c30ff455d4a238972346250ac40314290c8e274832293570ff472a499587622b322cbc40317090cfe19f859692bf17646f0403b801234c200ac015007524961fb8bf291e700246ea48ed879e2a12465c5c31b6122e620388f2881b0ea4206464789d2191a3aec75d1881227e0f48d1e8f570ff468347a38bba3282129c2d104a51dd62598e188d231144544464f8bb6388231fc5db12bd13be1d08d8a86df0f3c60c426386022f920f5c1e90f55017e2b48b04806f04cc253402d803a017c2ed802d12ba00dc55287190c6a388c1fa840f0b960dbc21a85f503d6209441187c509de20aa0f5c05f04c600b44ae801d154a18d401b85db0e32388c1b785f5086a07ac20783f5131a18fc1b784351c46172c20783f50c9e20fc43987d109df0c7409d84ee8c9f162c52687350dbe193c41e8a230f9d193e2c5831d132918fe42788370f92162c09d84ab1236274a277cc8f0c7d02a62c58c2f0abe142c30288ed04521ccc39a87750f461fe43e089dd0dbe04ec2dd84ab0952316c1098ae719ad00de02f802d12ba176c00e81eb1ce202b455284ef105a213c42e8e3f1aee21cc0548dad0a2e0c741358731006e1cd2277c05f005a098c00e85db015a144449240a980be00b44ae826303d600742ed80a9015b12bc2b484df1a7a1382054cd5b131a029c6d68d7710321cc44a08e52814f356c4c68a2b154e162c52687370c8a1cd436f87310e6613bc73b89410052265c2c58475160e2fcc2228aad07b623fc19f833d015a04ec11580a9014e205c2858231113e18e41098c3b0c9e075416d46358bb612bc2b488b909c107ae1318dec805b007401681eb0ae72c7416644d190e6213c217c2a910f907ae6e38635003a017c13181eb0c5a00b45528ded04d613442b981690a2210ba2b9c5db0d2210a46f584e70ae61c12348c5c3076e234231ac05f04c607ac3168b1f154900b6268805f0bb60dbc131802d135620d2016c263005a017c0f5862d131a2b2c6d687370c8a1a4441c87cb154218d468b827d0fca05a46c0469184c6017c0f5862d131a2b2c6d687311282356c11584751ca100b6268805f0bb60dbc02f81eb1ab6098c55284d10c5a176c00e8ded1c2626ac34880490c7a079c0f18e67149a1cc44cb8733005a217443f88cb04d22982016c941005926ae6ad88270f8a2034417847514be25ea348c26300be07ac3168ded1c26356c4c68a4d0e621ccc39b89410c8a26ac13e86350d2200b60168d771637394c40c4691907a205c3e78d790d2100b64ee850b00c600b231ac83910261f2c12b8b1a805b265c39d802d0a1627ec00c8941067e0cf4115823104661f0c40d86350152153461d889c935707ac131805f0c5a37b455284d10bb617f42f8842b16ae2f546c289ab13b117c61c2857a89a3017c0f5862d04c6007445b85f5154a17c413582cd09a22f460b5824089a309ac5e8882d1c7a13425e8cdbf163f37b44d5c511049210ba2f8caa503d6017c2f888b708aa00744d5816b09c2139c2588220935707ac02f84350c5a098c6f68e131356209454ec82b0552))) (q (q (ReplayFast.packedGroup 6 0x152c1218241011e0594547804b05da0db41058ce280c70084016848700c507be4018cd51015075e563872680c7103c2f083b1067e171410f84bd00c506ee2f08a43004106ae4d885e6831b13b46f88b550e621cd44cb86df085e213c4f2885082331d8c3c987b70cad033e1c5857c8063110c01840b190aa1f5c404887911721fc2031ca8701620fc2018c92913c100ae20184090f91006613982cc802b37b40158119006200b423487990e621ccc39a873713f61ab44ee86df0c8a0d2c2c580cf019a29447338c5f0a16018c00c8aed11be266c201831d11ae073c1ad84a903de11140c680150c6d04666f6802d08d21e64398802b09da00c439989dd154a1cdc32289970696162c08c81ab0a5606ec51685b50a960b3c2304119805600c401684690f321cdc322834b02321cc42768021154a265c1d885cb1326075a230c5951ad630720d5c58b09da173c317863503550d2e41f8e3f0fd6345c3e8411980620084015802d08d21e64398873313ba2a9427687350dbe265c1d8858b023206ec0ebca6d0b2a30745988c31145906ee295858b09da26b40d5cc1d1662237c0dd82191cd5046627685d50ba20fd43178635042e06ec254864902761efa067ce27109a0d2c62f40cd90461f7c41586f3101900c66f6802b004200c42938572815309ac1664031805600b423487990e66277427680410732008420782cb09160ec4552895104d618bc2ea85db0a5605ec4d689a308c2384c2da85bb0a96083c2fe863d05420a7c1c681430232036c72380d8805700b423480210056033c01f81ab006200ac010802d08d2033c01f81ab046218bc0c584f90e621cbc4fd8997120e100c06680a904d217440eb84c79b9e22020ebc50911ae054c12082451b4a041c0258b35181102a620180cd195e145c05441ab835e35d46e284f90e5e1cdc48386451cc22d9c65a40cf8c5e103c053c951154900c641a8883111e24cc43d402b805a11a401880cf07ea0e4c0538749142e1e6470987310e6a00ac26840a7805a11a42ed8031019e0fd41c9803f073200841d88aa509321c6413485c7014e02bc0a981ab1106215c42387d910f6143409d88d703ae12a20d5c0cd0356131c41f85671aad131e28684c719f21b92263c4c70996152c189892e819b21cc06686a50f9d0e4e01f8aa5035f149413481ae819f00c4010802d091611a41d880cf0726182c19a83f1016a12fc646439392fe2a0a10bca591081033e2ed80cf006200b41cc818b004211a455288eb1bda085c41b87c91022209409d879508121c3a10bc217107e355c3e8813b0e6a100c699421783562f7c2c584050d4a14242ed83b10276280c3cc82b113d21cd419a86df07e2129c1c984350862323429d82168d4b20f4720856782761c3a0d5ce690f8902a66038a03056202a2067c525015900c60168399031611a4010840f04e60b345c68a830a1200c43a48a171c261344067884d10a21e7441240cf9c2628bc1158a028063176c2f1818b07622a9424c803110ae21ec0d586db13f61ab40678cb1066a0fc43a280b10e0506ae201899b095210d40978217115617cc04a81aa842f0044497403197be1424018884f10e6355c39887330e6a100c18e86ad13ba1b7c254835b15c6085c00a40318a120ec40188e27109a2044412858b148e152c4f48011066a0fc43a280b10e7100c629685090762162c501879905621cc4399873513f6277436f856713d20cd41f880b10062033c3a2456780c61d6c40b840315c62fc452381cf0d4a159a501c58b10562034201831d19d20b5461787350d5a15742af86df06b6005425448af8c921f7a3dccaf302e51cf618784308ddf1f7c03087c489db144428e87ea885f37d4221899a866f30c4420431f8866330421641d3910e202442287b90fe103de1188dc90e7a03dc709842e805727ec4cb86df1c2628ec377850d09da00ac0bc8a5903a6280c3e441d3955a08bc286831f00322fc418e88d7066e13140e988ae94b337fc2544a3b907a21d43e78a038276280a377c6ef106d285e51d88108c17182c3a4ca1710ad182e30587310e6a265c36f8749109e1cec42647499c261d24217850d09d91d2641e87cf080a1d22527c7d300c21fb2128c25104aa1f6a51dc81b102e2d5c40c4a2f8dde20f2515c8170a9a206a50bc88310f62d5c4444a038952246c52e460b8c1638fc3058a5d1c35257e40d880f12be1f724f5c1ff03690cce1c4833293cb0d2c4f249c188ce173a18bc6bf077e08bc116831692ef21046ff89768e7b21cc39e887888af002c22b88b702be39924d5c837109a215c42881990fc5071e439887b0fd2144c0e3460b9c26182a118c231109d258e02380450af9257e10c8a64924b14941348cfa91ff139400884e091bf14442dd42b38566084c16e479188ea33a23c6ca290b751e1619d87908e9304ec25446b78892111c5144639968a17ba2dbc5b713d60b7a2d4c445026e129a16ac7310e161b6c16a84a8884704cc2544217842e157c2de42d58c160b542dd441792c619321fbc58318a614444dc43658196030219fc4bb142d0cf658c885a849308ac119ce3b103d08c65a3885683f71fac63d881883eb110c4778907189628ea0d7c169182a02be0db81b303f60622053c8b7005317d471e402195a600a46e3802d08d22a9446a8021104e300c412402191aa) (ReplayFast.packedGroup 6 0xc2c03283ab002600d401f8aa50bbe189400e82690d3a015c6c681730932062234ec5df0c4a00742db8bbb073e10cc03d8ca48b6f1ee462189ea80cb2a9400e83ab04d2150c02b812302e6107c03281888a8706f41648919192d00d6295803482970eac0a54535811a0f52295caa5061f10441d58c23013209ac5b2841104d6224c00885d4829704941e940358756177c009805d0c4e11a4244803512722f7c6e2814b061d12fe4838c26867b089c3e0430f867a209c416880d061e1f1219ece69067a04ec409840115950c2e6e384ed1462156c1188c450e4a277444d8e6a806b004c02e862708d21224552803506160d0601f81ae86170c2c1f040359b6a359c01a83e1188a1c9439489dd0c8a35646598d64867b30fc622430f87fe04ec19d8a95044b26fc254414b8ab628c202ecaa506821b14187805d0bbe09a44c185d314aa142400e848d091e08940a5861f0b02168c64c8c9511ca23cc29a430f954a0d0402e830f06790d062ef84891ce50cf62ef86210c3e2eec24783238b46376a187c013037a0eac2ef805d044a24e402e80130756177c29385cf029618743ae85a31c3e0b2465d8dbd0b8a048c1e588ca82970eac2ef84990026123c30d82c904060c3c1918b4b0296150a191c74511f2014a187cd0908420f2c2a181e719e508c64138c391019052e5a581d90a9103ae2088b8c806b00d4420405d80ba123400985df1935029e2ef82c90c36029a02ec05d0756177c6ed848f0c42029e0918433063e0c3c2e2405d80ae177c075861d0c3e321c48c805d0822029a02ec3ab0bbe171423481fd04621b1419e8db5002611a41f0814b1ba201745988583006a1f4403087ea84631b1400983ab0bbe171425f8d6707c208c4185c05d050f2cc42c18dbe846300fc0d7830a81d7177c118841101d602342e78b8d0756171419e852681d7173c1d58b3f07aa03ac4ce42318756177c2e285df00ae16041058c4303fe0a1c36280130c421224118814b867a00fc02b83ab0bbe2a9413481ad0296059402989371a121cf2143c5df0756171436285df0c42122423484bf007e0a1c0d783e11ace0c2e11482f38646200a143c0130d8a177c3108489046311a402e40eb8756173c29583d480bb0f846b38b310a9e00d41418773004900d641f83f7107100962768b310a9e00943e887eb107e086409d85b6804b2cc427680eb0e1628f2009c62b00260094017c5df091a247a012c5df0c56004c5fb89a31bb5004e3158013091a25aa009c013005e268c637862b0bbe00141628be50c3e07fc65c8d890f09004e4d1862b0756177c009848d1359004e0098c67005e268c637862b0bbe009416282310c42187c23484890b02017402984b30a4e00d202ecc670c56177c63789a300260094162862109120c2c30f81ff0b0211a4118802f09620bcc01ac901068100960038024805f18ac50c402580122e6c3d3401398ce268c637862b0bbe2aac25784bd09762f9438a869d006a004c012802f00aa1b44366855b0a16369c472872113621874234805d07fe0cec29a8a950b1e16343638941120e1b6c14386a0936312ec25e84af0d3a142c3158aab0e2a156c02a85df17ca16044d180351b4e14d447249ad8c3a0e7c652478587561e14295899d8aee00423c2c3d707aa2f744e646f187fe144c3c2423184de18ac1628231043a188417a8103151d0d066b384ed1ba236d41a087eb0fda0fdc3f24341935a0c8c37883410f5e3562378c99d06461bc43738340935b21f440189c70f5e16d2179c3ab0a4e2ac4295842107ae0f4417985cd1a81268e31585df091e2fea4afc59f18012576197846092872344568816d00920882499c51d0fbd24a6217830708c1242e4138825101a2ed43e242cf859e20da478c54b09be36d246bc8450fe201843eb48d5801e001c19785a7151522e645c8d9312de22fc3928cf4917329bc39189fb12de289a450c54d0f3b25bc3d7889a814339c46da8041014202c4513879d106e1f8c5c487fa8f3b110c50347918af2226a3adccc70fa5119e23385d08e93218c1e186bd13cd1ce64d986028e1f0f6c409470387420e9427f46f38a2e21ea352c49d1a6e1182102c96f10f5080610082050a01074e0e988788d1b2bdc43d44c7898e20f232bc3b70772182a195c46112320cac280463f840e141a05cc0b900ce04b2305c033006a140a304ccb110e916ee1a188a08b2b18b44854567902611d44af42098a0613fc10485ae8a77161442844c790b621ec40b8475098d13464088c2f102d131e4a1879088c3140c62184fe84bb148c19783a704b90e4e256832f07262342217c39f073613fa1d1c5010746140a1c9ce590a050d6e2158a1d070223c212ec32f0066140a129c25304b90d2e1b5838c867b12c42598052859f20e44078bb50f8d09ee6b7887484931a343034233801e2b42118c26f1c71087e07b84df070a012a0ddc33d10b903de27181e709bd018e4108233103100ee1398a82805b008400a84890059005601d801500c603dc0c6c8d51549018e01d8021005a11a400a863f031a09bc541840f072500ee00a895d03760084016848b090e11a41d88231007631c455280630056087c276827b0886075c26385e709e209242ad887a84f7220444787f1103e09ec7128608843f08742f0849908d20cfc61b8dc50886075c2f585e704fa)) (q (ReplayFast.packedGroup 6 0x1292010c0130bbe16c4010802d0c562fda010c4890026008424488610b622fe423486d3110a222c2a784430bce048609087268da7004c42945b1891212345698013005a16c4369814b12c91b4e56986d30b63004c01685a70bbe147c2568501030216c2369ce2915a6004c0168489091a13ec0a586f90da51bf63d785bc8df339dc733854d04561e743ee46d38da6208a377c33507b51b4e41588a10fbd13ee0098a2c8297148c0a54339867216f427d84a8883f17ec20f85f68da3015c02d8d49096a0caa34ec69d08651b363e787e9126a1d0c41e46b783d6340234ec39b060e0c7a1bec37d0949014e25b84b900a51a3e415893b104d199e3148aaa8c7f160c2da45f18082034a0b0c4b302c21382295c90d009617f40f284e089f704cc514444f84ce33ea20fca4916b501ee03d8be11bee25a2192c1e90be10c2e37c85b485e712b42178a1b09be258c10f426d8c4a11cc13684b7065509b631282c908e6081c197850484a7145c43b41ff896e12e402841f98fe2262c42241c989ae0042009c01315a505ce6da89070df605cc51b8a35119233fa0b9c887183e21e20a5c5a702fe14041858504828704fc13640c3875611441eb40258ede2032009c0250756177c009848911a6275c1a38345069e00d66548377063e011c6514013802632240124013804a0eac2ef89db018600941d585df00260a9470f4013806a030c0b98b4b004a004c2ef848d091e374c23081c9185635340a580470b96385c2d3814282e717240b941c9889e1144615857700221182061c035004a004c1d585df01861a441e883d51b6a10d40e4830f04e602344b28d730b8a12dc396871503f21b4a0e4c3ab01860f4422783d50ed2009400985df039211cc0ff8d3f1656003418f41ff8756024c2e28d73096e2d220e4c3ab01860f4421a8691006a00940098469091a123c0e4852304d2173c69f8613001a001419781d382fe14120e4cdb512ca07fa061c035004a004c2ef83f50822172c2e6802f0d8a36d40a185810b4e030c21a8ddb091e36f43104143805e177c30e861f091e0b2410381c90655030e2958dc4806b00941d585df13b6030c01280130756177c5a5814308220f241e686750852123401a85d102e71b144ce4035807e074c4b288d508d20fd43138db5064a1d34179803504561bbc41541438ba61754313899c818700941d585df018612b428f80f709be1744684862707ae15f41c281248187009400983ab0bbe050c01f825308e6030c2918ba5083e015c0b983cb09f61712295ce150e4a1c9c4ee86df0a5620f428b85b48a5716d4255851702761f3a1e5c5df0c4a048c18f843302e30c1c3bb40c384a6050c00983ab0186175434883d10ed236d421a844f17be37140098e150e4a1ca44ee8645004a25942ef801308e60eac0fc8cb50ea205c4111830580ae177c3128123063e10cc00784b7060e2e820b8c5df11aa26046528b490b4e336c25b83070c7d030e4b282530286004c1d585df07ea05c41eb84291b7a01fc1ae86210c4a189c2c08db51b8a030c41e8841060a2d4a061c773146238a41828c1f0cce1bfc6e180c282e30094129841f00ae25942ef801308e6050c1d5843508a20f2c6da8bdf02e2171c310861d02461604219835d0a561fc4443887913161be460f452b92ca3854118c1d10e4905c66e28e151ac605c2111c5810b6905c639289dd0aee36d411181710462003c25c8581097f0cbc27f441f8bbe004c0128473075636e4229844f083d11ce2d28cf6883f177c4c085a719b6187410385c70a0a0cac185c4b7065d094e0098025028600fc246848f03a611a41d5896504a61a441e88db5086a07fe1928e1503fe1c9c090883883ff3854392872713ba1b7c44d81fe84a7004c0128143007e123424781d311aa11a455283550ea225a412980530616189c619430b804a12dc2d383f500260eac2ef841f0b8e343c1038507060e0c2a20fc4b7075624a4185c431086a0c2c192c8d710f10c2e0eb8e1485e7208c41c8845101e1f1c25f8ca6854b12dc2e24253891e12342348d830f3e324c03089a883a7148c5d285d10c261ee40bf8cdd0393141425b84ee8287009400983ab0822050c5d28769091e01045c08c248287009427480130756177c208830f174a175434883d11b6a010421a81431bae18942c081d303922b843fc8ba30fc107261188709120e17bc7004143828630920b8c2a5036207240b8423192ca16d20ffc9e70fc907e611485ef105607e43ef41b1875622420c4c4ed11361faa0b3c4110075050e0a18101020a0f4a032c6d90e1211cc25484ab0b7a11dc35b405d937e2a5201ac7f5102e1f742ad8b6b1cf5009629580350bbe39cc02e86271b8a004c5ef803f006a007402e80130756177c03280250616189467580350bbe004c02e801d007e0194012830b0c4a08c41d58939007e00741d582f30516094c0ff805b073e10a465284351a12002c4f0816703121c9439481b113ba191410788ad1ac907fe00e83ab0b6e310c2d68ccb0b9607fc6cf81b1064a0f4a185c3ab037a0c2c091841f02ce1a3c257856d09c11a3e091868f063e12c407b430b837a0eac16489190a8607f42e581b102ce107c6848da8804b004c1d585df12720092118c03f0026177c0d786fd004b371c3b98e290b0608c4141802480cb00fc01a80130bbe) (ReplayFast.packedGroup 6 0xd14256851f0b56051c0ce89428e5b08a4554472187fe314238ac55d0f9d12fe1d886e083ff05c402a842f097d015625c81ff00a6015468546f79522223a305c86308762162116c5c3076e0ee4305817d156902963eb87f1108a207c43788630276157401c80ab16bd000e01c813b0cd21ab4063822d06b22bbc56e80a505f2000a370c4b512611b4e4078c21103d1b4657e898d1c6909361158def04991a8e3b68858878b2ec41e2869f863a21e2319c31d0c651a763e5899f10711a263e288270d121f7a2f6c6070e621cbc4a0890707b617b4431468b850617b20e7c69f0d4619540218395039d19f62378814816b0ea41f883ed025202d222cc34d19e100a6014840b11d62a92206ca4d1c6a1812075c7f50f86203c540880c805300a42068aa48053148c07585c90816116460585df0052290222cc5230a4a1164309464f9c7a012a309c40b0752184a075c40b07522b642e980eb0a4a148c13485df08b2184e5b188d288b3102c1d480b5069b0164094834d13ad02d667880b507a6003422c832c8bbf0ea41ea8d3f00e200344698e5f07e1157605583ff178514d620883af0a69150e2ae8c568a431aa449f87aa86f7056428c855b06f513ee089886f086e2152268c5230ba1125e4c589bb1499123642b8e271355122634686f688e710bc1bb445f81162f6a22bc497000a1272219c38b08bd08760bf821d036910b60cd8502837706ec43243cb84ca2a5a1c9c16700820c9604d826b0822340c06d4305853218b42fc42c9895a147c1d18488850b0a2c10c8baf05ad0976002882883f320a463a87fe82e7184c30a812c829712bc5bd84e502d6058c6738383009504f62ed88ec82472b4c0e48c0b0059006e1be801a81f3215c18e887a81b303e442940cb988a22c439187ed0fd2029e4fd896e80a305ac27040358a422db2010c5611739004e14287f6800b004c2ef8ad3005a001425a89f9004100be32b85c48043004c56985df004200b4002859b0c3a18ac6a4875d096a00d40178cbb05920cbc08e8bd709fe148c2e385c91742010406c800b028e350a002c5df15a6004c0168051095a27e400240a190aa209440887e300130a0c63d8bb70bd900160108ad3005e004c569802d00a212b428f8035001200141db83b9072500160098ad3005a0014028851f05e612b401085df085210cc06580cf01ce34bc025402f802600b42ef802f0c5611ca004c00912b90146002801315a6008402880a1076204f42c0830500262b4c010805101420ec409e80051b6a1604090814b153902860098ad3000a01444d180210bbe0284310802d0c3a36d42c0812300b2029c21a8da3085a0d742e183b7077205cc003825d0e1225940fc40a78026177c01080a10c3a0014053430b8a46260a0fcc44303f1029e2c08db5024239c4053822b09a10c1e4548e6484070c1c19740a181421604002801304060c160a58e568407004c0028db5014216047388121014e052e115814a82432154090884c81432b4c02889a300b20014009802d0042177c31282ad024e04f42e183b70772097419780410a0e13fc72c85c70b92375c51c80a0827b0164009802d060a0f2a028c05115a6004c01680350042177c48f861d0b02080a028c05115a600d44fa41218a2e1c7a053c82b140e20ca028cad3002600b401a80210bbe18942c085a5040500160098ad3005a00842ef86271422188448f859b000a048c028851f095a2c24327835b03d6254a028c00500262b4c01680211422166c2ef86270c42029c1db83b900a20c9455288b7053e115a053c0210bbe2b4c3138621000a268c009802d1422166c48f8035014d001e428884d0a2e0c2c60f4005827a004c569802d004228442cd85810bbe189c48f8035000a0484003413d80262b4c01680211422166c2ef8627123e188409e848d02461a741db832e864b17dc2fd83251b4512361d885df024e048c34e88e686cb12e43a6431f82c6195a13dc82f055e206a136c4fb105d080e0028006829728ac26840f9863a21da003cae70012001c6c182a90dc100d601080130bbe2b4c0168cdb0b4e080c508861d01f20ec401a84b50da236ac2a4851f0b8e0d941c2857f07de10b40228ca2806b2b4c01080f90762004c01685df00ae169c66d8207091a187450882c500b600d418f88e707de367c19a85c7081e172c195803f095a12e42a1874d0162154c39187290d5a19142d88229196903e62ef802100ae004c569802d0b4e336c103848d00b6052c07c832f17ad052e009802d00ae016c46a8dba81f3016c0098ad3005a169c01085df19b6081c02b848d006a0c7c02b8d9f00b6169c66d82070912187450882c511aa052c13680410b9203e43a68a2d016222e413d45b1904a32c441544fb92de20aa247c881186a21f2246c00d096e141c1db8307194912262568d108243147c256846080430084247848d1bb5008624480131ce213ec0108ad3002600b437c86d3178e189c31585a3091211a438a85b1024220e463188130fca0a0c34541218e2a004c23484890042168c569802d0da62f1c315862709f616c473b8443024219f22d8c8271cae1c8419a83db12821b6c2d84721956620ac18e8ac913cd1c560108ad3002600b43698bc70c4e371237cc4b50a46257a369c013005a12d42d1848d0912177c103820317ae33142a445b19cae))))) (q (q (q (ReplayFast.packedGroup 6 0x1d625a838a806700cc0458d8501b2098429185d507ea240431581c3035a04c42b58049008e13ec6c28523096a152c5ea807f013e01d42e2853709fe0cd407c884b10aa209442b88110bce11bc4a540f989f6050c1e186bb0d7e23a439180f90bce20cc40f846f0f29050e437886710e20a0434288588263022c0e18261048207c40f3857e81f3179c44740d98a4612d42f0802e8117148c01984b5038606b4130854b052e2dec04585e10b8a0ee427a86568117148c480827d04c217541fa862b09f6022c1ec803f12d2054c06c8131050203e4237895a826321ec237886681f30c741df86c1117e145c57d40d981b21f644388857119621ea06cc4fb01b229dc07c85e902431c9c36f8ade81f321e443788cb10a90366398872f0d7e241c2f4869f10a9022e27d8a9901161f5c42a888f10c6207c7128c7f1769022e2f487230e3a2504474890b01160cd427f858102861ce45c2408b87b61c3c3ca8864806712d40e181ad04c2152c0988b7b006609f404585231202175400c862b07ea036454c84fb01f2160427f83350faa17b471285e90e461c74356894111d216c43ca870e81f313ec54c8121028603e443c8a7f10dd03e654c85e90e721c8c35f80f88287219439c886281b3148c25a85e1045a1712045c03304fa06b40e1813116f6222c2a582530bd21c8c4fd887701b21312019c2610712022c0198d1517b500ce0198335035a070c0988b7b04c20d14184834302b606841a784b50b8a17840a185231b36069a0a1c4b512be14046ed819f0336050c1568dd707ea2a6427d87d51cea181a0d0c4b50a6e17120adc261048100ce25a8261006616740d0824080670e2404581ad038604c45bd8333096a09840ad84ff0a0e148c0bf817d034a00cc0d18ddb1bae1d141fa81a790a607e4445415b871206b40e1813116f6152c2c085370b36167c6ed8261048204fc045807f096a09840ad8bdb0b8a0cfc1d981a705da0c44281819f1bae0fd454c84fb02421d2466983c286230ab429183111115069e0d3842c8717016c2ce8a00834313fc0d0850683f321dc0fc8a06871309841214311911a07e41fd4131808e011414b8095026215fa0d1c17f0346050c6ed42e38a020e8c2d741c383862b4a0f5c4371029070e29182e0835b09843278389070a0e2c4b581ad053209040ad8bdb096e0eb418883d11a6e07ac0e182e18c5a24020f5c26105322ddc2918414835b193c1c4838b12d62754130886103d605f40ad84b918f205442bb85390a7a33742e283ab075200fc0d682e905c61dfc5e382e092d7024c1d783d683d72184327838913aa0e2c1c28bdb096e0eb418881eb07a234dc04c823d07ea00fc4b48577069e21b4170496984c2148c6cb890090db1784092486184c2090c120809302b62f6c130824102b6090c0498b770c9e0e244ea838b070a152c25b83ad06220f4419a8d3707ea15dc1a785c50bc22a643ea886110b6218c413881310b2252c45c486190c20f6c4a087230e62181c5318e2490c31db440a8829057632023eaca990dee2984432464f84c22a5c690864e85c322343ea886d103a20c4430847d14be1e520f5c2610486352c0f5838907ad03e607c8d6083f3214c21f886c81ff36d4170843b03f1038e07183710bc2121c1d8842901fe167425a8a7d03ba22ac060495d88de12924a9c847000a20ea4a4caff0a9124ee2ee80051276150429f8ce10092337a49dc5dd000a15ac2b68cdf19c2152249bc4930922376a352c4290cea1a9249acd09185107de30181f70c0d24c62928bc0923f10ec38f42c5858a240248ac82117ce204a1abc51d0c821abc4c88a7b06ad23ce25785690bb217dc26f838712a523b62ee861e91cf06f430f83a50c41239613288f491ab1f4c40d83ff1389232e21b8adf0d7a2622464cab50612140a44bc81b12de205a162c6270bae0994182829918da0b1414c85d7060a09943138d1d121a136444b42c5858a0bc43108105151d0b1616382c517ba0bdc0f180688f4718ac5f287a317fa376a45cc55b14c522b609d8409095522a6535884c9143008432648938ad212bc5964891915617f2442c5dd0c391ee60558c4f160d1c8623a87208f5f2ed40fa86c68f4f18bc2e946518676194439d479f91d225223cec8570886223a34fc69f077d1e162eb8c6d060a1dbe52484328e9b15445a7455f863a146c202891512dd036e205826b064a02643a680d701b618b45c942bd8a32018457786b30d5a19143858d170c021922140c7b30f121d641348523059a17543e683f50816212c2af88710ede2efc41d813b0f0a111422082bd050220a23b7c84b18ca21ba2afc52304d217442ea840b07ea189c3b742bd8a2e1ecc3c487590e621ccc39a89fb0d5a277436f896f1962316c254886b066a11ec25a871b0f190a06158851712260afc15e8a290caa192c140855f17a60b6a3c2c31d159212aa3b7c84b10de13ec5034687895a2acc232ccef0a050936413824d0d0e1cc4491441d8786215a180c1eb021612ec27284e1070e0c04008804b08ca076c2ec854687231ecc00287bc80030004037841d08360e441b346f188ea11ac41080051029148629086f089d708642888039027612ac36d86dd0cf61ab44ee899106b213ac46f475d8b1614445a847519c0a1c7a3a6c3a908220c941878d0518460e1c231473d9566) (q (ReplayFast.packedGroup 6 0x7c016851f0a4617f413e8005053618f4150836b06d2027c5ed8365048a32340a3832f0a0e16042468a2f0ee637b420687370c8a1b342a689768123176c02a85f70b92007c016851f0a4614242fe800505362a9431e82a106d60da404f8bdb06ca09146468147065e141c2c08ded137a103202ac01f005a176c002838500a6147c2bd81e90bf617245be8aa480a7014c0b8805508e501ee1a2877680a70e7c2d7818500ae014c494401f8bb600141de83ab08a21b14316807b0d22302c06183f50822171c092835d020e17f42a5801f121a15d404d8091036211a43c38d7f03fe04f4444895b03670fdc441413d9c262d5439787350df61b7c2988216803f11441d585db00f6030c09281070bfa0e14348841103662cac09e801e836701ec34886c508a2176c08385fd0756030c09283850af6079c2e58704820f01ec3488411007e11441d585db0186049436285cb0b8e302c31680050be6041c27381d911f218f41b585c517b6053c6b981b31bda27640e3865110fd076622883ab0bb60494595801f147e04f65c18d7a820f041c0f2823d054501ee2288005027a287c03d8329112607645b8872d1b39076622885db075617f40ec85c480f711442ed8d4d07562d2c33a842900f611442ed83ab027a2cfc5a584290d8a287c33a84570c5a11a42e585c706261c0c0ec8c2b0bfa28fc12281531c5200146f6898714621cc44fd854d0999224e1d5876f8bb6276a00fc01f17de37da3a7c27309a11c3e25489bf131d1bf628e82190a9a1bf44e3470d8a6e1fb2380c403140d188611387da8a67189c3ab437b914a0dec39143a786220e9c1f18ba489a714940ae449b8226312224ac02b0e020efc1f8c70d0f9d0fb60f781a5844e018a009c4fb0ffe1fec0d28809002626bc5d943b38fae1c0442a435f8db61c8c0d2820d13c234e2106c845115a1f5a0efc54f123d0516106815103be0512191c5a106450cfe20f876f10c10c0e387880085030d7c42841298502215a056c4910bb212bc2b480ad0a3e14cc01686210602189c31685c707da04a41d983031bd62c9439f833f06ea011c1c18e0686070ecc2ec88930606008c51f8b2887db15a425785d909a6224c5b0853e82530fb41f88129092a126c1ce853e8c4314cc056814b0b92322c1888620815b02b4299c3a90c410576259815c89271af4456449184162a941a0c52500320d021afc7d310d63514402420b898a149400c80e1807e00d455240df905220943e28d450fed020e4078083108e208c3978af5114d020e20787c707ea20dc3d687810e9e23bc33786fb11c200b441f883b1a8a10dc3fc83c31312020c41e882311f6189c2eb820b029611a424984911082106420d80df1bb6160c070853303da15441af48fb886e16c4423420b8c4e082a470c8ef0dce103c3e383f5106e13a432c88e10fc2147447d883b1a8a10dc3fc83bf13120c4c41e8ae11046137c2f680ad0a960c442e285d7108e203c57a8a4691f720dc37386591919238641b86e70cb223bc207803f0f8e237c646883a91bf148c41b8d45086e1fe44c480351079196625684b515e10d8628e872f0d56244c32c435f86c20d7a46cc7cb00c21f92462cbc713fe1d260958748917b10243e248a184521f02448c33b16ea243a43bc40b016921862fc8a3f0add1f56237884a816b0fb41f880b5025233c41ea477f8efe20523d1c22b10291dfe11387fe8edb104c2e7407d80fa2f6a075c0eb10411d2647384568e8b187c09589de8e7309a412145f18be2104a387c96f0ff51c3618e87c88def1764448446588ca13fa158c2b111f62adc5a646438c8622b216cc13b04ae0b62324c46b138910ce2fd84330bf107c615081f0882b39d45994301882a0c022d6c3350b59165e2358596806b12b41348169006a06dc0f186488d0b18bc2e8464f895a2492324c169172118862ec89388417052c1058a108bdb003c2598d5c8b6f208c3e287df0ee613aa2d8c46f158916b62c08ab284c7052421782628b3f04ac22b457f8a4a260a105c6210416239c2d684ad0a3e14f42e240ad8bb202b22b7c5f7158217e20a5c5d90ad22a2447088d90216052a047c08f17b50d0e2568ad10d0e250c1a18dd28a7b12b418883b31ab914de28e864889eb25ec4dd8ada874b0e9422b44c58c5a231a080c10100d30bc417b81fd00d10c062ec84af0ad223842fb810b009607941808b3c88cf19244dd89d288c3176428f80ac885b148c00c44158bb215bc2fb88c5070e224a16cc2d91159087e28f821e876b003c25c8ab48717223c43886f714c60e264d78b9880db098c1cf8540802f031c064806d002d08ce1d18503156a374c119428f8a3e119c471428d8d2a1c8c146828f11410cfe2e085c30a820e7c2a343338b860ecc1d883158a8215241c2837486230ed41d98bda852f0f6c1ef846b0ed9035e208826b0132035a0e9c48709160f942db81d31bb50a0621b887084c31afc21b898884a71b6c36c86bf120e0f146488bb28427084c2c788df13861c220fcc8390ff2203c45e87c683e329242fc41c39242188468784931bb5069e38684a4834b1f0445687f8834722b442341a181222f6a0cfc5dd0f45056e5ac81408103101c5d883bf0896020c0408314828710ec5ae8a62826312e40c08a8d0a0103e63ec85850fa503663818460811712d42cd894917ad) (ReplayFast.packedGroup 6 0x142407388c30e662d54234801c81cf384c01680071bea25f419a80e70a9e06aa073c46908ea275c49540bb805a0eac2ea81c907a2342400380050ba618bc14a8bd0816f007c29340a781322e1a029c2690756104404c8c231b9a05bc122401f80a6007c0038577016e14240088005000e36d405380bb0376302c21a85e70e4a277407388890c7e220a073cdb51c2616d202aca5d00aa25f205dcdb50176384c38b40b7800e014c00280b704d20fb205bc053000e02dc00280e703dd029e0038db5014d039e0028007034902ee0d98888816f02dc6c28007003e014c475830f007e15dc1d580af02ca342405d896b07ae0d545ed804b06d60d2c1cc806b136e10aa05dc3cd048502de13e800500a6001c6da801f016e17a438e88e90176039c70980fd14b6007207ec40b15b2175407dc26f0c5d039e2f4872513ba00144448a3d110502ee6da81bb0bd21c8c38e899711d202ec4448c53110502ee23a8b54816f001c0298db5003e029e43c8007000a223c05b80a71af902de440850b1b6e26f45aa40a7800e22042858005111e36dc23489d7066a26e439d405588d20cd44eb4053803e001c00285230062014c205803f154a260c1348ccd1b6a15dc317821d016e06dc0a981651a12015413e823d173e0c4c05d80a7110e21e440f88330b0a145c52340a7814e145c6bc881710560aec12440a781ce1a3405340e79622132205dc88910f6223c37982770aa901564f9805502ca2f6c1218d090756026c1e6804b0b7601ac1a540b7800a0ba402a82e30336090202ac9f300a9029e38b885a813f16041fd40738de2204a029cc13154900c62088273174900be1d8840f01662f2a00fc005000e014c6e4400b800e36d40028d75144e2a6c2a9872513ba145c2da853b161a03e40188af4800f001c45b8aa5053e06a400f802f000a002c039402f800e22dc00f802d0bb6147c256857502c200ba005c00b000e115445b829b0c5a23dc0f18c7100ef0bdc177811d17b9002e58e8007116e007c0168aa5053e002c0c980548017001c45b8aa5053e007c2ed85c5076e0ee4183815f17b5001e00f802d0bb6002c1d889db000a007c003800b0a5200b4216807380e6259404f8077115202dc412409f92ca1b4437286e711d21c24244854d1752020e423889b0fe501de136820515e225942c2896f00ed01ce00f800500a62222005c01f001600146f680539c52014c1158825198e20aa029c817198e2042005c01f005a002c291822d0edd002e2ed8053000a007c01685db00e2002c28f84ad154a17b432b89da801b20bc41187df0b0a2ea44dd853680171b44005882f1056208c0cc87de8017259405d848d0da2002c0068731014e1fb2006c9650016003439987371082206c4ee864504aa086423385b30b7901c60028dec807b20943e2880d0f72209a005cba91c55001e00f802d154a01c460982690a46002c04f80050bb600f407383b90b8a00fc209808303a610a447e83f306ba01cc19a84fd0e7206d413e820f0da237b407d88a90a76001a07dc0fb09121d6c07e869502760b6a07ec6ad1752182207dc73113f609b4115889680e3027c0738005003e024406c86d1091a00ac4b28071017720f4346807788ce1fa2038c75b00e2331c3f64071863a003415e8840801b16140cc8a2e8017176c00f802d007a027c0738aa5000a00341dc800b00ee01c421888fd08d202ec1ce83e706ee01245ea827d1826024406c89870e621cdc4fd86450456225c56740d990ae036444440e7807a0ee400f876f005903663ec887b0abe1fca05bc857102214ec523409f8bb6014a048c82f104a1f14415855f0fbd00f62ed803d00a718b44968aa4807b007c01680550bb600f428f8053121a14ac2fe84e10b8a0c7c51f4053803e00b401e851f00aa014c04f800f01221c0c1d1842b1cb203ec07e8e308123007c0168055191a007c029803d005a027c28f80550bb602441ad80e71bb604c40b18aa48123014c00f802d00aa00f404f800f0a3e024405b8d5b000a11a422b8787023e039c6bf810d05921b446f68a2d00fe3964303896115d21cc205bc00f003e00b428f800501fa17cc21584e10f0e051c6bf82c88123007c0168053007a0154048851f132609d42e8409f8a3e01542ed8bdb0cae19d421480d90e060d1422b4091803e00b428f85db0416024432b867508521c0c22b40918a3e003c0ae403d807a2a9202ac4b709722f6a01ec01f005a176c048809f007a030c02a4091808e292431e403d803e00b42ed803d00ab2f6c1db82a4807b007c04f802d0bb612e4646803d0bf6090c12385c9028e0ed201ec01f013e00b402984b9191a02dc00f802d001e176c0028d130096015454985090972323401e806701221b440e28ded01720e342a585f30ace2cec127823902a205d4115824c817301ac1cc8059130901562ed801f005a001425c8c8d1ab61b446f6805500b21c0c4c24091800a015c3c3898480ab082419a894517d5014e00f802d000a176c02a85fd05360244029804706d628fc04f8bdb0972030c1c0821f0171030e13488948173001400f802d0122014c1b4836b17b612e410483350bb601542fe829b191a356c6b98427084a011c13e835d059602e46ed8201030205146f68581081a131c39787370df6191460f88410ee625da048caa50122176c02a85f70b92))) (q (q (ReplayFast.packedGroup 6 0x20d441684f1106603d42c580e5032620d427888330b161f141ff88270052033207ac835105a13c4419858b1056142c072846f0c061ccc4ee80f50c5a2aac41781c78a9a16d207ac83508de20b42c586030e622504278883301ca20ac41181c70f8a03d4014882703b3263c40641c7905a13c441988350b16064e0e380cc81cb2034016882903ca20d40ec882b104a1f14237874b0efa38cc202846f086e1cc43978735062e19bc11786df0ce6106c0c981b501c9076601681e5106a2094414882d10560764411880d086e31546c3873083cf245c55441e5805a20a4412882b105a100c0f284370f8a209418e86eb077e1534477882f0db2079c4568827033e208a0f2c02d10522094415882d03ce079441341e7886e28520f2cb690392149c0548aa883b320a44158271106a0764413840f11ea13c441941d988fa14342c586f4824720b40918825005a20a421b81d9106a2da42cb882683b320a40e9c4370b61048e4168c6f03a601040b280bb81b62a9200ec0bb003a048c2f08079095e10840a4c14911fd074e4168c6f106a10441388053105211bc2c586030e62265c54188350b1613c441985290d1d074620885d48393014c41482730392071c3138b8f024a2954413882514fe20aa0e4c053105220cc21d81d10e4607220e8c053105220cc21d882d13f61afc4a081d1105632dc51087f714160c4c3d58989104e341441241d18a4a00640e841c99cc2179c4cc8d3502d2152c257852509c1071e41a8053105220b40e387311282072424881d18f56209a0e4c82d106a014c41481c70e62265c2c5882b039200a4130882483931a3c41640539552014c01641c788de13e20e2c2c51551070623c846d0333097441a40b98b6a16f41cb81f30ca902764148833013a0664418409d886a20a413688330bb20ef40e0854b177a027405c41c192e620aa0ccc26d0bb220ac28b831d09960ef401684b5197a148c0cc85c48173176431e892f008e0db405c40f58b1601363ef85190432383c30140018e9610dc1e185eb01ea0efc2f3837f0f52075432586b50ce2106417d89c90836106400080e5009a0d9a0ddc593057218120dbccb70bcd06d623d834881e3146410c82b501e219542a1889a8367102c22b41b18c4e175c30f406587fa01920d5c8bd0b6d02f61ec80bc83530ffc38741a584b60a12045c59b011502de05b8ad28337003c2694199876208b20c9c4050b51025e1d5809683130eb40c4409381262f6a046c08d17b506261d78bda830f097c2754037886e00da0c2c86f08d6218a0bdcbb7196905c623580bd12821b6c0b7c46b173212a421d811e82c308ac0afc829117a1f1421d864882bb200c41f85ef0af206220a8c89b0fb905162ee8cce824f15e42de411f908a04ec3eb410987fe192205ec90f163501e603c8aa4814b099431580688143028441b409b855e1a4a04ac7730f8e1f8412c880e80f301e425789250136029444c85c9049e09942b58015095e17742e288e7061a15a42a58109012a187c30e854902560702052c079095e026c2ee85c5124a00545bd85690a9602f41278265012a058c2f68d0d075209f46e28e2f12822fac6e383fd023d02562e28311012a13ec6ad80a50bce1c8c4a08beb1b8e047e19d8296821312bc2ee85c5002a15a42a585810b4614e40c38109012a0c4427d84ed1ab61c7c052410982c6054205ec4af00f2026c2ee85c50baa30541888413012b1d943c18bda80f312bc04d85dd0b8a249400a8b7b0ad2152c04a826b11322d642ea82cd072613b42f884fb00f2371405e877b0bce049c392862513ba088a069c5131135026e5bd809b0796026c00a8b7b0ad237b42a586d10c5e15fc1c984ed01a604246d687330b160742084c40b07522b6426b876881a720b443487eb0fa220fc10c82b0813715a400a856b0a9612bc492809b113217541fa80d31a42090c27d807f1b8a179c39186bf083a13ec2f3871d11d21c8c35f8e3307861f52069c9250d0a026e13286d11bda371404d80d3145a10fc3f385130fce20a441d858b092d034e2a2884e8137179c1fd872915f219142c581fb105900ce17b814505e100562b68005013600cc0ae80148067026c55285e1000a15b45bd84af1602147c0ae880702de057c0198265166e305432b8bdb06e605ec352841300821dec24e811f0212034a0afc56d0136057428f8b01000a15a431781310ed905762f084af0756057c3b28160813705c40028aa516f615ac2a58b01111a20c440e8d5f0f2a1cbc48384c310a60d5404d84dd1bca05720bdc5e1076e22d20b8c569111503ee5d280fb11c505be2f083710b3a25241d14165906a1d74413416182f62f6a0afc3ab0bc20dcc193893482bb3324421408b896a0774045414583fa34a204bc09708a60f4a08dc09904d6010419280d701b62e9c1948b77172a091206dc0db1349035e06b826b082226d408d85351a0a02f209ecb4b089a2fa429f413191c62c1428f84ad0822253c1a18abd0465049620885d281fb003c1a2868681c704ac195403b886e0c7428d8362805f103c01d802d005e007c07186f91bb5039e01480fc817700b42ea85090756001c00281c907a210d405d8889111e220c2a786470e3d02ee2ea8a83017600b41d581c907a2039c656410d844e2012073ce13086a001c07385091102041e2a7871e81cf) (ReplayFast.packedGroup 6 0x209c04e8835179e11d436d86d7128223a454a8e5d12f20cd425a871a813b003400e800517ea20a4084882280bb007445e87c5101a003428e805d000a189c31588331046057c10c88270c86102c59b8cb680bb203412c818b003a003441a80030c5a00bc28f84ad120a30542328827066a2f3c23a805c800720d440682590a3a0074274874b0efa208c36887211a2e02740018694805f20d401c851d001a007427487a90efa20cc65b81b70e3e1c8c39389070b2619a436f811515be006e5e7860106c100360178825003a006c41a816d001a111c4198439024505b60178825003a112421e8833024720a41d585db1176001a00dc02f104a10d400e8005105210ec41985d70c4e17dc2fd889f104e11ac1fe801b08221f14091882318da2fd4333829d0fee1f7c417890d1056271c372893f03b1048e09d81a91019025e28e889a803700740178825000a20a421d88330c4e10d42eb85f70bf6227c413846b11c6173c41585230fbe39bc41188c500c2107c4a887c4801b0034411802f104a048c419862d153e1f140c6882908de10d4353882f012e1f7c3a587a9126622f401c816d15de0d6418982f91816209c27a897b0a9a154439a86df003505b62c2882908de1cac3544123801a208c0178825086a00742f1843b10520eac0b6841104e20f4c09183d082db1f140178825087620a41d580970fbe00743a587a90efa24cc45e880d02da209c05d86e1105d05b612c8039086a287c605807f06262bbc35486b30d5e23a432986810dba032406284a10582180c303859104961a8410a819682472cdc2ea8b4b002221b42bb40bb8a9e13d204bc00d104600bc412801d04de148c5df8833087620a400e8523006217fc0738827117a20346f78aa5035a025c2c08585105e12d42f08a7d18c213fa04bc4750d9225e2006c02f104a007404e8097024600c42088041001a05b40b383fd0176209a0b6c01d126622bc2c2882f096a1f7c44d854b0b2616043a587a90efa043c44e882b0c9a147c59b89e309c2072c135814702d9003600e802f104a048c01887df04321b5c37188e90c8a0032091c097005e209404e85ff003a1f1445e81230a46039c41387211019048e3a587a90efa1f7c49988af113600e42c981230dc61acc0b38359021e073c53a412384be00e410c813b0ca61a0432280c9127a1d0c62e82370bca0a4a04bc02f104a027421a801d0e961ea43be870b0e0e1c4438986ad11d21b7c322812302ce28a400687c5027612a4234846f08ea20a4413840b18162cbc4eb831318260cd44998352801b0074017882500621f7c20882d10bfe10d440686d10236095462a87f7001a0b5c4148bab04fa025c37b883282470b442ff802f104a007445e84a307fa00c441387df0082036c10c880d0da2094416e409d88f2164404e8933024501362c884790099048e457870711d233a4406409d88f217fc00e85230062039c3e288bd104e04ec2408760805f00743a587a90efa0ef421b8441088a110c72b8829000a001c0c688351046100c230882b013a1b9437686e713f61b7c38485170246209c0b3810f18b6164409d88af005e1f120b3c47b0845043e28b8a290f1a16f42c9810e8247145c49f840308ea12041ed82d509520ce42c98133021f19542a140f5905e12fc414405384be00e4256864106ae2b0c49e401d954a03d4411801d104a100c0168829086e20b440680530e961ea43be810f106a048c0e4826b0fbe010412a8165104e103c4d286271066084c00081c108e2227408188ef0d7e1b64391828d09560b4c5d94103878601fc0814001880610dc4cd86db0db21afc483866f0001059621b8596820709ac6a98b8702062302091c0f5003a20940168829086e014c416803f035e06aa087c01d104a00b441481d3105903d6091880d105a03d4168801d00a600fc08781af1c05043e3e287df0072209c19d882507f214443d4877d02ee09644f68a450d121994365810f05862c8207ac82d003a2094016882900a6074c41a862b033e20bc6188833118e071200ec0f50fbe0074411880d04aa2aa4416851302ee014c08d87c500722dcc4c888270cee23a446d88b3105e12bc64285dd1bda162c206401d82461f1407a87df105a0074205882702ca148412e401d80a62aa41328123117a20b4661883502ca241447a801d106620a42378c83123638ca07ac97f00a61494482882701ea014c1ec83fd03ca001449886271052059c0b841e587b2059441640f594aa014a072c4b1012503360c988b880a703d441180cd00a60014414882b03921f140728627106622e40e3c43b03271c9c36f88ac81cb03340728193081628842e982690fed064e02980cd01ea20340e487c5105a20ac28588271bde0cec20083df0d96230c3478b8b0b02177430e87490c3d03d640680cd00a6001441480e5105631bc13787c513ee102c413846b0aba0f843638667120e22e441940cd819a1f7c029800510520394416852701ea189c4198aa90876046c0d540f58b9e2b6420888270a421f12066c82d01ca014c637862b10561f7c45e80cd104e102c0f340cd800a20a4287846b112205dc4064053906a20b4278858b106603d441480e5031a208c416880d019a014c01487c50e42209a07ac82d09e220cc41a858b1056142c072846f01ea180c3168aab0e6620bc4ee81c681eb)) (q (ReplayFast.packedGroup 6 0x1f3404b825f027600e4204870b0e1219a448385650cc2005a053c04109d2029c41e883b0f5a1e0401d88b9106e1c8c39380210d5a1b7c3e38b9915be2b7405bc47111b9029e10c80a70c861f3c3e688b90af2025a053c219008200840938bd8804309ac2088325014d00362848e1303b202dc292804101de001405c800d10fa1fac434883f0a9e161c2c4843b0432190c0ae80cd038e1f42006c0410b061e4c3b187b70fda21ac4208a4b03161f4c0998805038e2144201816510be103c08186c111de1afc4ee86d90e46034c0108df303aa0032099c7ed04322784145825b0e4a1ca44ee864505be04e409981ae838f10441358393014d062e204818681df191c44140b9816e14940ec8e130a1202e4441887d0fd621a42c385890876033463787d1007210244e487230e4e1ab436f83591732129419a80f110b90336434843b0a9e213c5ec84030e461c943938a050d7e277436f831917621d344cd84ab08e203bc56b40b98b06079205bc1d91c2614246da8527016e062c06682d104de071c2c186470f261d8c3db887510d6292c63288b90dd2259c566831b0172217c20589f6838f0b4444188730ebe1ed43c78869179210ec45c86e912ce27dc18d80b908162172066cdb503b203340e3858310ea21ac3e98a4b14c631943748723159a0c4c4a087ab10be34146558bec838f07646da80cd10e621a43e88bc914c610ec39287270dd2277436f8313173221746828bed044e3562066c0cd10d220fc0e38a62819b160c43a8a4b10d6033442041e781ca133c1ea41e5966200020ecc8810b06221a07ec51f01f9074e28f8aae839f0a64019824083931f4c40288ad135e27820e2c24502d6244412141078b6a16f40e681f30c6d03ce235847512a502e6392872713ba1b7c2da85bd039a07cc31b821b01e61a0c23b80b8817f210c422862f000a20ec21d80bf0b02166c0838840817f2114002883b087610243f08039017e2acc19a83590d561abc35689070dba05bc41c81c503920d3c4cc41c98a3e0ea429e41c5908a001441d843b06bd0706520829f0381039625980e4838329040b58247148205ac22d890d079e13943ba80e483771f7429b880e836f054c3fa41af8fda144c10c870d0b7a16342c785610ac604620d5c0911015066611389a682e309ac120416d8ff21f6c404851d1c39052e0a5830082bf2afc119415384560002040c43f010103d655c800081e311a44eb40df81221fd2056c38718550246114800080bb2c740e8404d87420e6c214402f9232141200ec48b090e376a006c58d082e2d02001c08509350006406801d0002148c3ef851f1056000c412800d106a00144148a7f0076209c65b854d106614cc417400d805e208c00e80010a3e20ac29187df0e961ea43be804d001a0adc12a86950e1614dc2c980f0801b00740008003104a147c415831d08060034572403d873a167a017c001005e000c412803d080e0fe43e28aeb104d00f60018825003a000428f882b063a00341df801d0002147c00188250d8222fc13686bf0e4623bc36c86af10560c7429187df0a1200344cd8aef08d21f140a28835036e11d44198529104d00be0018825003a147c415831d0a12003431686e910650006017882b0002380c001882505c23194419402f800200bc41982e11c0500be00e802f0c9e2a92017c001003a054c00188250f8a1014168800d0e961ea43ef89330072380c11a85ed0d0e0cd41ac86ab0d5e241c36e80210bd6179c25581370521000601e8153104620cc017809100021a1400e84ad106a1b443e2825700062094006874b0f521df42038c4d1752251c206882f0b02278c2d5873d02d2294c3ef8933105211fc02e40918f8a000c412800d188e20aa000c03d1066054c3e28003104a00342028001140e20aa000c003104a0014414802f007a20cc0a9801d095a02442ee859b1566278c2d58001028e11a449d862481231f14411800d03262662017c82302a61f14006802e807b208c0a987c5001a00f4017c02f104d00f6001882502a61f1400e8405007a208c00688ad0db61b7435f80ad000a189c06f830b0eae1f7c0298090815b208c3e2800d115a1b8c32286d711d21b6c35f8003104a20d43688ba91a2e20bc3ef80ad04d220ac1e087f6807b054c3e288230006003400e85d10c4e20d4368803d115a1b5c4748ba918aa03d20a9c00d12b21fdc054894f04d6209c2ea83f502a6208c0af8627106a2f3c3cf86d682bf000c41288330c5e0014414846b0001054e00e85d507ea000c412800d177e18ac419883519a22f3c41581358db212b40fa41238e7a278a062c8ad013f014c36e409d937e1572001caa5003a000c018811a80bb086402e86790cee190448388e90d2e179c0dd8913187a04d4172405d807212b428f893d1322054c0ba84e113c6152c04f4003800609944118269049e20343e2813b0fbe003410c8933117a00e445686db0dc619a433d8645018e19744c8402f8e4204240cc40038f8a2034006801d117a01742e984d108161f7c4138def005e208c001810904b900be00e84d10fbe00e440682590ba6102c4138483105600bc00288290aba1b1c36789070ca622e406380c5106604bc03f8299006608fa017c80d04b2003441a8bcf08ea00bc36b8aab11d2397202ec01d117a1f14406800d00ba1f7c2918c130816) (ReplayFast.packedGroup 6 0x1b0c39285e710de20243eb8d4510a9036e0348011002e2c7405a801b001a16040778269000a13ec2568ab30b56276c2808c73040e036c30783e50b9d036e000826901b6188a077c26900d2001400880b50b0e162400d80a792ca029a00bc01100d2001458e801b001a160403d8017095a12e4056809300022a6c114817b01fd02b61d4840b143e02b41ea4017801a2b64034801711a6183c642401780d2006c006858100f600042808ad90022001458e80b50b0e16240778e4702fa09d473480f5108a1f8405f854f0a3a005a07ac0f50fe21f9c3ee828308760abc16c40f5843208ac40f88151c0a10ec28e864281df102c03483a9003600342c0807b0002140456c8011000a2c7405a8a1f07aa10d41c38463065a258c270819d01b702143eb87c70f861efc004c54f0011021605f80850fe2102406240858a9e021205fc7e10a3a02fa042c1930d1501a60088b1d016a003401d87d9111e18bc56c879d139226bc0d14011963a02d4127801b007600342c0806904d200bc42387d901b62594346801101b100be05b85d70c4e28440d8874512420f940174069801a006c0038581010a02dc2eb8627142206c420588611242038c03484d50b5502162c0800d0076006c58e80b5049e202c42387d901b61a342a686f308121bf43f980e710ae021431940db892212b455987f30a020cd40ba84090a3a00e4066c3590cfe264205ac03b001a22244208005016a09cc135840f0fda201405b8887149609ec0d240b78c4e173a05ac03b111221042c087d3016e20140668887036202d4156827f0001033600288411496072205bc7d3108209a43f68219016a09ec5a640b58fa600ec444800510821a6436f80b5110e292c45640b58076222400685810c4e28442e7846907ea085a052c089154902464f08a13149502261328bc080ef147410a85630b7900ee2c28e28801b07942c2800d00370a1c000400d801a16046f68a11003624dc5fc86270bae000428f852308d2001c55289a500ee2a2c1888877012202241158a2b0fba205c01d8810812320f43f088410f8e157c41b40898fce219c03087cc80ef0fac27b85c480d3189c2eb8007067d006e6f68581001a189c2eb87451422115c28f8523000e01a400d811b0f0a239a00dc00d000e1dfc6f685230a3e01a400d881b14561f7440b87f500761bf44088c6f101d006e28f8a27001a37b42c081b10c4e175c3a28a1108d2148c28f845700b6006c034810d0b0206c41568a1108d218842a686270bae00ec11387fb18de04943fc824f0432025c38887130dbe19144f38b0b05ad01a60068ded0b0206c431385d70e8a2844291851f08ae2a9402d86270bae07c451988e7151e17ec2fc80a504ca01a200dc0410c4e175c003885f0fca216442d854d0076212400d88d91072000411487fd18da346c5198265148201a60f180768037216c3f28ba718de1ff437e8838802315343f983a90816004440589c70dfa1bb442386b10a521f6405a803908122c9a008c40b07521fcc02080db0fb202d401c8409066a0d64356870b11ca020a006c08900e216140448005111216442c9800d0a3e1a3444385230fda1edc3b187930aee00446da84e90a12006c21a896d18160eac42f83d108ea0ff42e685c7082203e45278af5012217a413e80690dba1b5c4ee88e90b7a248c10789fc80d312a4350812f039601a2048c7250e4e277436f85bd042a1a8200dc0051112164c3f687b70f26179c39389070dbe024407c840915be06d400d409198ca21443f6830f17462012044c00d0a3e36d429180cd0112221c43a80910fa602dc6378a4b0e02214205bc87510d601044448a4b0bce11bc391871d0e4e1afc47486df13122e64428885f01b60664402409190ea02dc0488804816f21ac05b888901af10ec2f3846f024102de4358cc31496179c39187270d7e1b7c4c48b9910a2102c42f408981ea0334168800d0a3e36d4291850901ae02243a087a10fce1fa445c8c6508761c9439387e312ce1ba44ee86df18de0c6c3df810708122e5a044c0cd01ae003428f8db5016e161c2c480ef05a210ec08a878b0f9e31bc5ec884d0e461c9c20186bf0dbe129425583c508e2022208ac43b0c5622e401d89670e4e056436f8b99022a31bc5878cc30f8104563fd87c9134a2122077c8670f9a3194637884a816f00042c385890f4610242748509004f00e421d89c90e461c9c35686df06b22bbc0138b9915be29e417c80b70641035e2c2800d0a3e1a346da8523008213a4284879b0f7a1fcc2c38589152237241c58a0f124e259c39187250e4e0c4c0ac86690d5a277436f8b0d0b7a035c0c8818f0fb2102456e811511b90336006851f1b6a148c28480cd110e21d43f6886b10821e4445c40cd801a147c6da85230a12033407787f10fce1f843ed8a630e4a2774113815081df045c09380ef0876219c37e87fe824f20ec21d8844822f045c41e884517461fe208bc21901a603be43c86fd1011034e09389c8819b003428f85230a12161c2c480a78082029c3f887e70fd21f8421d8c6511721f8c39380210dbe02e645687be814f36d402080170ece1eec4378879108a00ec04b88550e161c4438980210cf61ab436f864511ae1f5c49e820d1a2e127c0ab843d0872045c6a34017846a0104053811308761124223844300421ecc3ac883b10ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc2be403788e200da038c1f1086501b60a9807280d312bc02f85690e7e137c036854680cf0c442e2404f805a1184003403b81320712017c5410a8e0e7c1ba401b84d22a0a009c62d04ca0a6417782f7023a0b9c0a0401180421c42006c8631092281c42d400b80221604006801b0016004c02780050076217c42c881310c6182c41c854f044e1ff4017803f0f9622b436c86dd120e277445c809710b600d43f2402f8c16218c42f826b03a239c40178849140a281c18989d510b500ee0088581001a006c0058013009e001401d8067153621bc13581d110aa00bc53f8879095a113a033c581003600440098005001a002c027806900760ff4038886b00ce13ec017884b140a281c189886713aa1dfa038c3fd000a11ac21d8b990db61b644a089070cde0f741ed80911172106c051833501ba141455984ff0eee053c40085c308be01f2034c8411076211409380f307fa2e6436d86d91282241c1ed8a0f066a2acc41e403b802216040058013009e001401d883b101e1f1c04e807080770044009800500161604027803b103e06143eb811f035100ee00980050076058440a403b8b0200ec00580110026013c034846b0876272446a4069800a1c9c36f806900e30ff40b740698e462504334890707221d643c4886b102a1f3435183fd0a9e291412b813b018e0d44032406790d6153c018811b0fce1ffc04b85790121013e50885d70362189c3a4402f89f600bc4208839108a03cc4f389af139100be27d8e71005e2144435888710be281c5cc813510e900be27d802f0fc61f943f387f1071230d2017c2190a3a00bc431886f030a2e6436c86dd0cde277420c852f012d00be2a780d28043097c01c851d0276102433686b10dbe032457788ad00fe25d200fc51d09fe140419a81750199004e01d801f0fe61474020804f001621941fe8011108e222400d800d0b02208401787d9082200842e78b0d0c5e1bf4003887b153212b45598233066a004c58b83da805f095428e8219001600ec43283fd027600e40558067018e001c335888f13ba2de42de401f809e00ec0058011108e006c0068031007e1f6409d882100ce007c01780351015019e4328a990351013e01d800b10ca0ff400d858110ae013c0038871153204a45cc8a7f0db621ec4a086ef1565013e02780110016006c01d8dc901f618bc0988412809f00ec00888890016006c00687f300ce001c0278dc880cf1fcc28e886510e22a640948b990db21b7433789dd083214bc041404f90ca0ff4423879d0c5e031409887d8802300ec006800b002237b431589c117810046005801b007600340088bf504de21945df888f16f200bc40581ad009e007c1c5404f895a2db2017c03b16dd004663880108027138c0a38ad08023003400d8581002600445598335001600ec59b8bc107ea1f643f9851d00720d64354893f10ca2914410401384e20742008c03b001a004405287d8802300ec0068011014a1fca008c965003600ec00685810072256400880131112202c20482e104ca223c01384ff066a0d644a686aa804f12e425b809306c9004e04481b6802321ec0448800801700ec006800b002609940088ad90c5606aa008c01b0016004c138800d002209bc4b2826509d200ec2c08071005603643bf802f016200045518e5b0b12161c01388a080270034482800b177e004401d8bc11b910046005800d002209c416640118b02003400d800b00222acc19a803b00262b64482862b04ca09bc3ec87f30812147401c83590d56241c3f740138b02003400d800b002212b428084c107b213a401d802b00262f04444879b0ed61ef4447879d0fb2215c2c4858713921c8c39287270d7e277436f899b0956044409b8655009e1b542428d45140a112c189864b00ee348a009c2650e79004625685010c5a2efc1708ad90e79002e00d803b001a1604008890500162cdc16683f50026001c017849110e2211c42b87d90fe610dc0624013803600440058b3707ea0034166803f09062414317800509f6019c42287d7041a1b6c06286bf0fe20ecc01a801280cf006c00680110016120c3178001120a001427d82cd13321c8c39386bf0dbe005c034854f00cd01a63178005007e20ec3e388df017d019e39289dd095a2a9467d8085012e1efa00bc841115a1f4a005c00d0022241416685d10142001431384fb1b6a002c37688bf0dbe1c9407c400b801a006c008890500160b342e885d5014200143138db509f603fc00b806707ea01a4428887518ca221a034c4fb00d221543e48837109a145c4a686d9115901a607f86590d3e179c39386df18ca22b43e740679b6a03bc1818280802f36d427d80f48017003400885d5003600342c0840f0022005c4828067001602842e285d7000208a400940678036004400685d10b0213fc1f4807b09de103c1fa8501002e24142e28c6b0142175c5e2807d00fe023c0338068814300ec6f64069800a175c30884fb1b6a04b407f8d2d02fe0f0c05040178b8613fc1f185d48023006c0068581016a16242c3801100d2001400b80db0b860c44280817d028e2a942d580a681b7005c00d800d0b02036c08384ad0e7a1402083c0db00d20044002801709f62c7405a8db501de0c0c07ac0ff092a03d207fc8ef0d7e1b6439180f98bce083207ac02b10aa1f2441b813b0c7103be27d86ed117e) (ReplayFast.packedGroup 6 0x5403e86150c2218ac22183bd01b2002c0748501095a259402580ef0af2021a074c01500fa0ef43088615019e03640058005014a28941038c731ae60eec2d580e392ca1dc448f40d9800a12d427f8501144a35cc1dd814d068e0cca067c01500fa18ac221851f0a46012c05787230e521afc32280d1000231ec4c487e8815f110c69a40878b6a156c29b87e88103147c00580ef0af2020203ec01508860ef42f1800100fa2da41478e71017d01f600a8087015e0004221807d0e461c94393894113ba1b7c06789ff0102173c207806d1335033e00285e30b7e177430c80cf0103142428f8080819f1d3c05285cf09fe0fd42078335179a0022043c01508860ef42f1808716d20a3c73880cd800202fe11580a6810f1d3c0438014811f00540028443077a075c5ec4087825600040de8457081e1d5c4d288e30ee2002c4b2813281031dc42da407d800a26640388d3480d7005400280a500b3110c61d8bb28097319441e40238e461c7439386bf0cb61b7c1e1841b13422fc40378086802b0ef4035804b014a0054000802d095a147c6f684430bc60bcc005808108d201b4011896103a603dc478807d019e28344b183fb08561c944ca82ad05761b444ee840f1036295c56d85b90fba083c0b4826f05560bb2011caa51bda020423c806d08d20ef4035804b014a0054005802d0a3e178c179800100b204142f680fd0d0e0884011834706f210ac0748ddb03da023c4538747103638143ee80e315b5023e23d847901b2110c398872f0d7e241c1e385e70bd60a2406681d5023102061de806b0096029400a802d0a3e000402c84ad010237b200ac02d095a0052040c443189a27ba02cce710ae600aa025c4431bda01646f6846f009638cc6f6404b80d60204221804b0a96074c1898403077d012e2218a630e4e1b7c0258dec810337b423784430d761afc32d87230bd602fc000406b81020294035808f154903464c48816811f09946f684430bc6100c129895c810331941de802d088602043978735120e1b7c07784b51336294c03640819bda205c1de80010f2a01b401684bf091101ae0008e670886364469a40598e6a1b7c025c46f133501163e087fd0f5e1fd200ac015025a37ac0e94033877a0014089862b1986104c57582650ba2245c24183f5033e00cc35f8903008900ce575826509060ef401685e308ba02943918bb304fa00ca022c00100160ef401680a50a1201141758724808b178c2f389c9091e38143e980810fd900ce13284830ba2322c1888e0d0482011426d803302d6023c723815b151e012c02c82a700d613641c64045982e011408040c190361f0c4e58818815b2394552408d8db61b5c4a088e914e216b45f34049809202b425d84bd011901262ee8049027a045c19140498bba00140688c0b00920e0c060853f1c86168449b8ddb0166234a099c2290fb622c43fc405780ae1892096c0150bc20522082c64f005901c625785dd0a3e166c6a48ab3119e337c29f81dd0a92288c670403581e600d2009c5d7060a004c08280708117051431585dd0112330c2938bc7058e022c0d940e38e121c1c48388e901c60afc06c40f1881200e435586d90e120d642da807704220cd41ca80f101b904162ec862d04ca0a640e78a89020a10ca094c405063a0af2093c58111da002a08ecc0b023a287a068c3a90816302c3b48462815f1604442800a807f0c7456488ac806b066c0b4801b006a00fc0688c76806b05a42928269006a02ba048c4af0bba147c04889fe807b177430f803d0a7d02460488bc682170894676405b915615c4520878303120684695402f8bee17e40858a3f054615bc0ed8783005d015e02d805708ad022e1ce83a1011504961378930824321a443e843b08d6153c0864009902620e443187e510be182c004411f87fa02f208ec4590c2501563858707132e23a402a4117869a184a08accd902d900ee208826b0075004e3168a9f0025043e20583a90bbe379c0874111813229042fa81108027004c49681e3148104461338d508077026401d8d270311043e56c8029120a18b413a410d834e16d2030c817101e1f0c3ee807300c104264338715102d041e28e87e0818f20f406381091bda001443340fb81ea062207cc7c3101e2b543ee40f582fa0ed2079c169182609a44ea83cd048903be3b885e6819b179c14485590aae0332076cc5907dd031e390883c8163162c48e8ade808719bc48384fb1392179c2f5841b0832158c2b080ed05fa0e3c02180b0810305dc01c82590d7e19ec4cb8195032e05e40e6808080d3031c034810e8103031c034808081cb01a4063859880cb01a4063806481c701a458940dd818e01a435040db818e18c206cc069018e1952069c0690c75010e0348042819b01a432540c98a920e7418a4071800a0a642eb862900e102160b5808509c9031e3cb81530ef102fe20d82790c0d02d625a84ff1bb2080c3a940b18d720d9a053c0a7103d02ae27182ff11a1029e5038816814b054c40a40758a46166c25a850102fa12d42cd84ff0bba01d2050c9371a9d02762e188c88127039427140698f4a08ac3d4405f8bb212d402f80691412118202fc4b50ad2137c02f85d90c6a098a03ac5c506220c24197839b03ba01d2028c4af00a1024638180e2810b0f3c1e481c4810711b4252407f8cea115c214407d89be)) (q (ReplayFast.packedGroup 6 0x3c40b8007101a12fc410881108061d1c039881316fe273c20a87330e6a110422289dd0dbe059c034400f963a2044000881f001e189c41080170a3e0b34409804f080620540f5808d1731005e4108811103200b40f5867d1589003e58e88110002207c2e985d109062c140a5840f0a12206400580730dea204a006c4c1101e000440885e30ab6145c006881900c6001440a843b1172247c39187270016250436f87ab115a204c02487c2801b145c2ad880f000220442f18747001a029400283ab0c5e003c3e1813b002a1f7418585230fea039c4518813120e019200ac0210e22226a007c001102200c408d87dd06f61fd2006c5170ab6203c00088110bc610ec45c891f0e4a1c9c00589dd0dbe025c4568b990fba1f0c587827300ea1e9a004c42f0405000e4a080bc8003003455280030886178c000834108060332000c00d002a005c0cf8aa5000600140528443077a178c007804b0a4e02a404a802b0012029c04d8000801f067c2ee8079095e019c257800f02c6126459e80471b4a05c45814017801a2a9400184430016005c43e840318ca21d41a080410fda006419b853703161c2c3e986bf081e040a00cc003001a2a941a0801516d200ca00bc00b001a2a940018015000a02942a78c3118ca247c439834109d900360068015000a0294001806d00022fac0aa883f05060162006c5e3002a2a94000844319860fd405f800d154a0054661801907ea02242848005014a000c29280170016059409040178c56051403c84af007a0e9430d813f019d0036552801519860fd42f18443077a005c0064019954a005466183bd0825005e3aa800310ba204c0368015000a029422183bd0bc618ac09284ed037e1f944cd8079095e05140bb86db0db200f44cb80430b0213ca001c0031549002663287ce8007005c0048015077a000c2098cc2800700640018009077a005c6ad84430bc601840068c65018e1f3a00cc003002e005400283bd0a3e12b401185dd0b36024403886170031008e00a851f154a02240018009077a005c6ad806d0886008c18983bf0d7623bc35f893f0db21c8c167869d186a2352011c5e3095a0ef46ad844309c623c40b185e708ca1c9c19a86df02261a72001c009077a005c6ad806d002a001405284430a46008c2568125006a07e402280031809008e00a80750a4600241de80171ab601b400280a508861dc401b82350112002c07781430e461c9438e87270d7e250437f865b0dbe0f1c1e183bf059e106c34e8bf106fa0bec011806f11aa042432f8663119a036c0dc80d2806f005403a8009077a005c0368443006e07e407787230e4e1afc36f8de313420cf201bcbf50029005e00a801700ea00dc3b885230012015c035862b121101ae1de802b0886178c07f83bf063a289a02bc015002e148c03a80370ee2002422185e3011203fc0a980d0806f005c00a81250a4600240704017802e147c01b4017802a005c0cf8771002a0014052800b12ca247a01bc015002e18ac000819f077a002401580891cb612b407e88d10906250c0598147154616042818335186a14744aa4017806e002c035851f002d00de00a800909d2001405285ff00ae147c29685e3012a0ef4015844312ca012c05380af0e461c9439387290d7e277436f8645077e021c041803701ca0acc09d83f080af00542cd85dd00fa0ef402b807b09fe13bc06c8d48802f015c00a807d000a005c2cd807107ca13fa00bc0150012002c00280a501020ef40158443002e30d42a78727123e1b7c28e80b8802f005c3e9809f0fd9020608381df1081015e02b8345068e005403e8005010217742cd8315069e14040a683108103110c00589990e4a27740a981ba80d7110c035405780ae01f622184b5095a002c035c77112ca08c407740578012175413a8015077a13fc23285810b3617b43b889650096032c0004019800a015c2808c7d0305002600a8005014a110c1de80190b7e1774000808100da39c403e8009013a1d3c4cc80ab0c1a1c8c01a84ff128201ac19a8bcc810317742e085bf081e028404085a70b9e140403d860f030203b2004c015003200042ee85bf000a029422183bd0bc639c403e809d1332023c0048723026225043068a67179902761388bc080fb0ef473884430bc6147c05f401980fa005422180e90c56006428f80811a9202bc2348c3a8033005403e8005003201d42cd84b51a9213fc2808703013a01ec49b82010191027602b8c6880330054074862b0886027400c806d020202ac01a806b03ea035636c899a8157110c07b409d8016005403e8005014a0ef404e80ab01520b3407180b3895a048a055c015077a015c04784ad1566278c63980aa813b0054074862b08860ef404e812f016601b473884a71bf61b62059c4430152002c2f180010452045204ec0150b4e16946ed804101d20ef404e840f015202cc06a8a6902e5027600a85a7077a023c256815f04d630540c1809d0b89023e1de8e7100da1dc404740e980fa005422183bd178e1d3c0e18cfd024e39c4098877112ca0432067c27105ea0bc40f08a7280fb005403e86150c5600140528443077a033c074801900ea01b4738810109fe0cd4082803500d607d43638bcc80d701b400a862b10721ff4145806a822707d43d84105877a39c42f18abb0019040622184ad01ef30ec07740e9819e) (ReplayFast.packedGroup 5 0x10140f580c4801b147c0018009103e017c005851f101e003c3e1813b00061f740dd840900a61c4436e802109520ea403940098006003c04a880f0fba1f0c0008811006e147c25680390812031400f843b0b0202940dd83ab0021000e00787c30006002440f8595101e04ec00c881307fe01cc29184a90dc619140068413182602dc075400d803201cc00787c310260ffc0018009103e1654407813b09521b8c322800d01e6006c31380ea8037003c0018009103e165400684ad0a46006407d80730f86204c1ff880f027612a436b88e90d8a23cc40a800b1a762452006c0030a46006407a8009103e1654006830b0d8a006c2ec84b500b600ba00dc8170a2e0064039800f0f86204c1ff80030012207c2ca880f027612a436e89dd001628ac2da400d80060064039800f0f86204c1ff8009103e1654407813b09521b5c47486271a49002600c88130006148c00787c30bc60004408801d102e156c07d800d0a2e2fd441080d70e2e02942c0800b1822178427f80b50012355400d401d8002204400180f301bd006e026807e8033000c00787c300322084002807517ea205440784090276007440f80011c0a10ec00688110c72205c205801b0fe900760018019104201d4005881b0052124440882a9102d00662ff80030a46039c4088001103e00642ca880e803317fc001852301ce2044000881f0922205c00787c3080a255c3fa8269074e00fc21a81eb0bb6001c37c801d181a27c447e40039032000c011801900e6204c0128031103d00ae01980a48047003c3e1802310260ffc039880f0276042c40c402588760294002875d1041008e00184350046003c08e4003804a00ac01a8003103e0d0401bc00d102d000e00787c3000600d600787c3003201cc409811f137e2b7a019c00510410066137802308160064482402b804600a4039802b0063008c0148813001e18b455580c08057003c3e180230052000e40983ff00e6203c09d84a700061b6a011c811005a00040f58023101e00ac40f800f0f86005c45686270db6260c35f8de28057003c3e1852509260342011c811001e1f0c0008405005a07ac40f881904de131447a8bbf102e008c20986eb033e28aa011c525102e206441080170ca200a440940198a4a09bc4fb88f500c5003e06f800f0236003c01d88170132006401185090822030c0c48c2307aa10d408883130dd2207a011c05d001d0066007841112a2037a007cb1d001e205c00c85d3081e2044000881f102629fc052800712ae1c643fa40199022000440f8627002e2044000881f0c4e20840078403003207ac33e84a50d7a034200cc8110002207c316880f0c4e))) (q (q (ReplayFast.packedGroup 4 0x440c800f0f8610d422880118cfa02c2000c007002e001c00188110002207c008880f0c5a0b1455240119022003c3e18405000e00b40f588190006061c3ee400d901e208400187dd001e1f0c3688d6d0f31002640980030fba003c030862d1556206c51584f4800f003c3e1800700122044000881f0c5a063440a81eb080a00345ff88210cfa129446586db102e1afc28f89011bc5003600488110002207c003800f001a1fd420988e4801b204c0048811000201cc00787c3000e207c0c681eb12e223bc06a400981be001c00187dd0012204c006881f05c218b4555818d0a3e206c515801309ea2082006c0070012204c039800f0f86102413280030fba147401c8747001a147c2568c1501121194410833506b21aa435786ad11d2120436e870b03ee01dc06e400d800e002440982650006003c3e18817004e156c006808b1042035c19880a4801b205c2ad80030fba147440d800b0176247c015400984ca000c3ee851d001e1f0c3a3840b167227dc47a8817004e208440f855b01ae03c4052894d14a6206a003c00d1022000c3ee8007102e1464004881f101e003c3e18061075200545d68a2a801b001c40b8009103e203c00187dd001e1f0c030855f0252206c2998820800f002440f880f001e000c3ee87c30a3e017c003800d1022) (ReplayFast.packedGroup 3 0x10d441088190f8609940428d090021006600a8821000e2064009881f00061f740008515103601546ac4017954a0004003800f002a005c30980a3023a0dbc482824f104220643e18265101e00640b586b7048e014413e86d1103604ec34d4019901e10d400780030002005441087c31a1219f409d840901f22c8c2534017920a0ea420585df07aa08ec04940158026002e00187dd000e206428a881f000a205421d800f0f8614840c58813101e067c0058750802700040038819001e000c3ee87c3002600142eb88150a42204c08e81c1021d004e00787c30812208400080071032004c08e881300e62742009c821000e)) (q (ReplayFast.packedGroup 2 0x36009881f015a17fc00a867d00190056009881f00021144009881f00220004003800f023a0022009c011000e303a008c007002a004440988210eba2062008c007002a2084009881900061f74007858b0022203c04a840d0da61b4410c8c1a80230004003801900f20ea42058017154a079c0078015023a) (ReplayFast.packedGroup 1 0xad302a60024410800b001220843138005102a004400080071032000c3ee800f0f86149c2908ad91025002600880010026207c006840b0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866955 : (runProg 6 (evenMask 217) (s1866955,get4 s1866955 0) p1866955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h25 h36 h48 h56 h60 h64 h91 h93 h100 h122 h123
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u25 Z2918 25) 57)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866955 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4056,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1148 71),(R u36 Z2232 36),Z3231⟩,⟨⟨Z425,Z4156,Z425,Z425⟩,Z1483,Z2399,Z3515⟩,⟨(R u70 Z670 70),(R u65 Z1673 65),(R Z2642 u123 123),Z3817⟩,⟨Z937,(R u70 Z1938 70),Z2806,Z3953⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4076 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1213 u120 120),Z2304,(R Z3260 u123 123)⟩,⟨Z472,Z1526,(R u48 Z2439 48),Z3635⟩,⟨(R u71 Z723 71),Z1718,Z2677,Z3875⟩,⟨Z981,(R u71 Z2002 71),Z2846,Z3981⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4097,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1317 u89 89) u122 122),(R u48 Z2340 48),Z3335⟩,⟨Z529,Z1552,Z2541,Z3712⟩,⟨(R Z787 u112 112),Z1772,Z2748,Z3905⟩,⟨Z1043,(R Z2139 u41 41),(R u121 Z2940 121),Z4016⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4129 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1412,(R Z2378 u112 112),Z3415⟩,⟨Z596,Z1614,(R Z2589 u122 122),Z3763⟩,⟨Z878,Z1866,(R u56 Z2767 56),Z3928⟩,⟨(R u70 Z1097 70),(R Z2195 u59 59),(R u121 Z3148 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4061,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1155 71),(R u48 (R u36 Z2241 36) 48),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z446,Z4161,Z446,Z446⟩,Z1491,Z2420,Z3579⟩,⟨(R u70 Z677 70),(R u65 Z1681 65),Z2647,Z3827⟩,⟨(R Z950 u91 91),(R u70 Z1950 70),(R u56 Z2810 56),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4081 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 (R u25 Z1223 25) 57),Z2323,Z3294⟩,⟨Z481,(R Z1531 u93 93),(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3652⟩,⟨(R u71 Z730 71),Z1736,(R (R Z2698 u100 100) u120 120),Z3879⟩,⟨Z992,(R u121 Z2093 121),(R Z2853 u120 120),(R Z3987 u93 93)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4113,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1330,(R u48 Z2345 48),Z3353⟩,⟨Z553,(R (R Z1581 u91 91) u93 93),(R Z2564 u49 49),Z3719⟩,⟨(R u65 Z824 65),(R Z1794 u100 100),Z2752,(R Z3910 u91 91)⟩,⟨(R (R Z1056 u69 69) u93 93),Z2154,Z3096,Z4021⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4134,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1416,Z2382,Z3434⟩,⟨Z619,Z1628,Z2594,Z3778⟩,⟨Z886,Z1880,Z2784,Z3936⟩,⟨(R u70 Z1103 70),Z2205,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4066 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u56 Z1170 56),Z2265,Z3241⟩,⟨Z454,Z1502,Z2425,Z3614⟩,⟨(R u7 Z695 7),Z1687,(R u56 (R u36 Z2653 36) 56),Z3831⟩,⟨Z963,(R u7 Z1973 7),(R u56 Z2814 56),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4087 u60 60) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 (R u25 Z1234 25) 57),Z2327,Z3317⟩,⟨Z504,Z1538,(R u121 Z2522 121),Z3658⟩,⟨(R u48 Z746 48),Z1744,(R (R Z2721 u49 49) u61 61),Z3883⟩,⟨Z1000,(R u121 Z2102 121),(R Z2857 u120 120),Z3995⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4118,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1376,Z2361,Z3376⟩,⟨Z568,Z1587,Z2571,Z3733⟩,⟨(R Z840 u89 89),(R u36 Z1809 36),(R u56 Z2757 56),Z3914⟩,⟨(R u6 Z1074 6),(R Z2164 u122 122),(R (R Z3100 u122 122) u123 123),Z4026⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4139,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1420,(R u48 Z2386 48),Z3441⟩,⟨(R u6 Z647 6),Z1636,(R (R Z2618 u49 49) u59 59),Z3786⟩,⟨Z895,Z1892,Z2788,Z3944⟩,⟨(R u7 Z1118 7),(R Z2220 u123 123),Z3198,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4071 u91 91),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u56 Z1181 56),(R (R Z2297 u41 41) u61 61),Z3252⟩,⟨Z463,Z1520,(R Z2431 u112 112),Z3618⟩,⟨(R u71 Z714 71),(R u36 Z1704 36),(R u56 Z2660 56),Z3866⟩,⟨Z977,(R u71 Z1993 71),Z2832,Z3976⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4092,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1306,(R u48 Z2331 48),Z3321⟩,⟨(R Z524 u91 91),Z1543,(R u121 Z2529 121),Z3670⟩,⟨(R u48 Z755 48),(R u36 Z1751 36),Z2730,Z3896⟩,⟨Z1011,(R u121 Z2109 121),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4123,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1383,Z2372,Z3385⟩,⟨Z578,(R Z1610 u64 64),Z2580,Z3759⟩,⟨Z860,(R (R u36 Z1824 36) u40 40),Z2762,Z3921⟩,⟨(R u70 Z1089 70),Z2170,(R u121 Z3136 121),Z4031⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4151,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1431,(R u48 Z2390 48),Z3509⟩,⟨(R u70 Z661 70),(R u1 Z1644 1),Z2626,Z3801⟩,⟨Z913,Z1905,(R Z2801 u120 120),(R Z3949 u91 91)⟩,⟨(R u71 Z1139 71),(R u36 Z2225 36),(R Z3206 u122 122),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1150 71),(R u48 (R u36 Z2234 36) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z434,Z4157,Z434,Z434⟩,Z1485,Z2401,Z3545⟩,⟨(R u70 Z673 70),(R u65 Z1675 65),(R Z2644 u123 123),Z3823⟩,⟨(R Z945 u91 91),(R u70 Z1940 70),(R u56 Z2807 56),Z3954⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4077 u93 93),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1214 u120 120),Z2305,(R Z3262 u123 123)⟩,⟨Z474,(R Z1528 u93 93),(R u48 Z2448 48),Z3641⟩,⟨(R u71 Z726 71),Z1724,Z2682,Z3876⟩,⟨Z984,(R u71 Z2003 71),Z2847,Z3983⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4099 u60 60),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1318 u89 89) u122 122),(R u48 Z2341 48),Z3337⟩,⟨Z550,Z1558,Z2560,Z3713⟩,⟨(R Z789 u112 112),Z1784,Z2749,Z3906⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R Z2140 u41 41) u58 58),(R u121 Z2942 121),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4130,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1413,(R Z2379 u112 112),Z3417⟩,⟨Z599,Z1615,(R Z2591 u122 122),Z3764⟩,⟨Z880,Z1869,(R u56 Z2768 56),Z3929⟩,⟨(R u70 Z1099 70),Z2198,Z3158,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),Z2252,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z450,(R Z4165 u60 60),Z450,Z450⟩,Z1494,Z2421,Z3602⟩,⟨(R u70 Z679 70),(R u65 Z1682 65),(R u56 Z2648 56),Z3828⟩,⟨Z951,(R u70 Z1951 70),(R u56 Z2811 56),Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4083 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 (R u25 Z1229 25) 57),Z2324,Z3297⟩,⟨Z484,(R Z1532 u93 93),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3653⟩,⟨(R u71 Z732 71),(R Z1741 u100 100),(R (R Z2699 u100 100) u120 120),Z3880⟩,⟨Z993,(R u121 Z2096 121),(R Z2854 u120 120),(R Z3988 u93 93)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4114,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1339,Z2346,Z3372⟩,⟨Z554,(R (R Z1582 u91 91) u93 93),(R (R Z2565 u49 49) u58 58),Z3721⟩,⟨(R u65 Z828 65),(R Z1795 u100 100),Z2753,(R Z3911 u93 93)⟩,⟨Z1057,Z2156,Z3097,Z4022⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4135,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1417,(R u48 Z2383 48),Z3436⟩,⟨(R (R Z627 u69 69) u93 93),Z1629,Z2613,Z3780⟩,⟨Z889,Z1883,Z2785,Z3937⟩,⟨Z1105,Z2207,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4067 u91 91),Z35,Z35⟩,(R u56 Z1172 56),(R (R Z2271 u100 100) u112 112),Z3245⟩,⟨Z457,Z1506,Z2427,Z3615⟩,⟨(R u7 Z703 7),Z1693,(R u56 Z2654 56),Z3832⟩,⟨Z973,(R u7 Z1976 7),(R u56 Z2815 56),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4088 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 (R u25 Z1235 25) 57),Z2328,Z3318⟩,⟨Z507,Z1539,(R u121 Z2523 121),Z3660⟩,⟨(R u48 Z749 48),(R Z1745 u100 100),(R (R Z2722 u49 49) u61 61),Z3884⟩,⟨Z1001,(R u121 Z2104 121),(R u56 Z2863 56),Z3997⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4120 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1378,Z2362,Z3380⟩,⟨Z574,Z1590,Z2573,Z3735⟩,⟨Z845,(R (R u36 Z1820 36) u40 40),Z2758,Z3918⟩,⟨(R u6 Z1076 6),(R Z2166 u122 122),(R (R Z3101 u122 122) u123 123),Z4027⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4147,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1421,(R u48 Z2387 48),Z3445⟩,⟨(R u6 Z648 6),Z1637,(R Z2619 u59 59),Z3787⟩,⟨Z897,Z1895,Z2796,Z3946⟩,⟨(R u7 Z1120 7),(R Z2222 u123 123),Z3199,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4072 u91 91),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1184,(R (R Z2299 u41 41) u61 61),Z3257⟩,⟨Z466,Z1522,(R Z2432 u112 112),Z3619⟩,⟨(R u71 Z717 71),(R u36 Z1705 36),(R u36 Z2663 36),Z3868⟩,⟨Z978,(R u71 Z1997 71),Z2843,Z3977⟩⟩,⟨⟨⟨Z162,Z4093,Z162,Z162⟩,Z1309,(R u48 Z2332 48),Z3327⟩,⟨(R Z525 u91 91),Z1547,(R u121 Z2531 121),Z3707⟩,⟨(R u48 Z758 48),(R u36 Z1754 36),Z2732,Z3897⟩,⟨Z1013,Z2112,(R (R u56 (R Z2884 u40 40) 56) u64 64),Z4011⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4125,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1386,Z2374,Z3386⟩,⟨Z579,(R Z1611 u64 64),Z2583,Z3760⟩,⟨Z873,(R (R u36 Z1825 36) u40 40),(R u56 Z2764 56),Z3925⟩,⟨(R u70 Z1091 70),(R (R Z2191 u41 41) u59 59),(R u121 Z3137 121),Z4032⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4152,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u25 Z1433 25),(R u48 Z2392 48),Z3510⟩,⟨(R u70 Z664 70),(R u1 Z1647 1),Z2633,Z3803⟩,⟨Z916,(R u6 Z1915 6),(R Z2802 u120 120),(R Z3950 u91 91)⟩,⟨(R u71 Z1142 71),Z2227,(R Z3207 u122 122),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1152 71),(R u48 Z2236 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z437,(R Z4159 u60 60),Z437,Z437⟩,Z1488,Z2408,Z3546⟩,⟨(R u70 Z674 70),(R u65 Z1676 65),(R Z2645 u123 123),Z3825⟩,⟨(R Z948 u91 91),(R u70 Z1941 70),(R u56 Z2808 56),Z3958⟩⟩,⟨⟨⟨Z88,(R Z4079 u93 93),Z88,Z88⟩,(R Z1215 u120 120),Z2313,(R Z3263 u123 123)⟩,⟨Z477,(R Z1529 u93 93),(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3645⟩,⟨(R u71 Z727 71),Z1725,Z2688,Z3877⟩,⟨Z987,(R u71 Z2004 71),Z2849,(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4100,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1319 u89 89) u122 122),(R u48 Z2342 48),Z3339⟩,⟨Z551,Z1569,(R (R Z2562 u49 49) u58 58),Z3716⟩,⟨(R Z791 u112 112),Z1786,Z2750,Z3908⟩,⟨(R (R Z1054 u69 69) u93 93),(R (R Z2141 u41 41) u58 58),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4131,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1414,Z2380,Z3432⟩,⟨(R Z601 u5 5),Z1617,(R Z2592 u122 122),Z3775⟩,⟨Z882,(R Z1874 u5 5),Z2771,Z3930⟩,⟨(R u70 Z1100 70),Z2201,Z3178,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4063 u91 91) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2253,Z3239⟩,⟨⟨Z451,(R Z4166 u60 60),Z451,Z451⟩,Z1496,Z2422,Z3610⟩,⟨Z682,(R u65 Z1684 65),(R u36 Z2650 36),Z3829⟩,⟨Z952,Z1952,(R u56 Z2812 56),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4084 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 (R u25 Z1231 25) 57),Z2325,Z3303⟩,⟨Z490,Z1534,(R u121 Z2516 121),Z3654⟩,⟨Z735,(R Z1742 u100 100),Z2700,Z3881⟩,⟨Z998,(R u121 Z2098 121),(R Z2855 u120 120),Z3989⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4116,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1347 u59 59),Z2348,Z3373⟩,⟨Z555,(R (R Z1583 u91 91) u93 93),(R (R Z2566 u49 49) u58 58),Z3722⟩,⟨(R u65 Z830 65),(R Z1797 u100 100),(R u56 Z2754 56),(R Z3912 u93 93)⟩,⟨(R u6 Z1069 6),Z2158,Z3098,Z4023⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4137 u60 60),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1418,(R u48 Z2384 48),Z3437⟩,⟨(R u6 Z641 6),Z1634,(R (R Z2615 u49 49) u59 59),Z3782⟩,⟨Z892,Z1886,Z2786,Z3938⟩,⟨Z1110,(R Z2217 u123 123),(R (R Z3182 u61 61) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4068 u91 91),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u56 Z1176 56),(R (R Z2274 u100 100) u112 112),Z3246⟩,⟨Z459,Z1518,(R Z2429 u112 112),Z3616⟩,⟨(R u7 Z704 7),(R u36 Z1695 36),(R u36 Z2657 36),Z3854⟩,⟨Z975,(R u7 Z1977 7),Z2817,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4089 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1269,Z2329,Z3319⟩,⟨(R Z521 u91 91),Z1540,(R u121 Z2525 121),Z3661⟩,⟨Z751,Z1746,(R (R Z2726 u49 49) u61 61),Z3885⟩,⟨Z1002,(R u121 Z2106 121),(R (R u56 (R Z2880 u40 40) 56) u64 64),Z4003⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4121,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1380,Z2363,Z3382⟩,⟨Z575,Z1595,Z2574,Z3754⟩,⟨Z849,(R (R u36 Z1822 36) u40 40),Z2759,Z3919⟩,⟨(R u6 Z1077 6),(R Z2167 u122 122),(R (R Z3102 u122 122) u123 123),(R Z4029 u60 60)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4148,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1422 u91 91),(R u48 Z2388 48),Z3472⟩,⟨(R u6 Z650 6),Z1638,Z2621,Z3789⟩,⟨Z898,(R Z1900 u69 69),Z2797,Z3947⟩,⟨(R u7 Z1127 7),Z2223,Z3200,(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4074 u60 60) u91 91),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1194,(R (R Z2301 u41 41) u61 61),(R Z3258 u123 123)⟩,⟨Z468,Z1523,(R Z2433 u112 112),Z3620⟩,⟨(R u71 Z720 71),(R u36 Z1707 36),(R u56 (R u36 Z2666 36) 56),Z3873⟩,⟨Z979,(R u71 Z1999 71),Z2844,Z3978⟩⟩,⟨⟨⟨Z188,Z4095,Z188,Z188⟩,Z1312,(R u48 Z2333 48),Z3328⟩,⟨(R Z526 u91 91),Z1549,(R u121 Z2532 121),Z3708⟩,⟨Z760,Z1760,Z2735,Z3901⟩,⟨Z1022,Z2117,(R (R u56 (R Z2885 u40 40) 56) u64 64),Z4013⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4126,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1387,(R Z2376 u112 112),Z3390⟩,⟨Z580,(R Z1612 u64 64),Z2586,Z3761⟩,⟨Z875,Z1852,(R u56 Z2765 56),Z3926⟩,⟨(R u70 Z1093 70),(R (R Z2193 u41 41) u59 59),(R u121 Z3142 121),(R Z4033 u91 91)⟩⟩,⟨⟨⟨(R Z417 u89 89),Z4153,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1481,Z2394,Z3512⟩,⟨(R u70 Z667 70),(R u1 Z1653 1),Z2636,Z3805⟩,⟨Z928,(R u6 Z1923 6),(R Z2803 u120 120),(R Z3951 u93 93)⟩,⟨(R u71 Z1144 71),(R u48 (R u36 Z2228 36) 48),(R Z3209 u122 122),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4060 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1153 71),(R u36 Z2238 36),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z442,Z4160,Z442,Z442⟩,Z1490,Z2419,Z3575⟩,⟨(R u70 Z676 70),(R u65 Z1679 65),(R Z2646 u123 123),Z3826⟩,⟨(R Z949 u91 91),(R u70 Z1949 70),(R u56 Z2809 56),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4080 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 (R u25 Z1220 25) 57),Z2320,Z3291⟩,⟨Z478,(R Z1530 u93 93),(R (R u48 Z2458 48) u64 64),Z3651⟩,⟨(R u71 Z729 71),Z1727,(R (R Z2696 u100 100) u120 120),Z3878⟩,⟨Z990,(R (R (R Z2062 u100 100) u112 112) u120 120),Z2850,(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4101,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1320 u89 89) u122 122),(R u48 Z2343 48),Z3341⟩,⟨Z552,Z1570,(R (R Z2563 u49 49) u58 58),Z3718⟩,⟨(R u65 Z821 65),Z1789,Z2751,(R Z3909 u91 91)⟩,⟨(R (R Z1055 u69 69) u93 93),(R Z2143 u58 58),Z3095,Z4019⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4133,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1415,(R Z2381 u112 112),Z3433⟩,⟨Z610,Z1619,(R Z2593 u122 122),Z3776⟩,⟨Z884,(R Z1875 u5 5),Z2778,Z3935⟩,⟨(R u70 Z1102 70),Z2203,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4064 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,Z2259,Z3240⟩,⟨⟨Z453,Z4167,Z453,Z453⟩,Z1497,Z2424,Z3613⟩,⟨(R u7 Z694 7),(R u65 Z1685 65),Z2651,Z3830⟩,⟨Z962,(R u7 Z1971 7),(R u56 Z2813 56),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4085 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 (R u25 Z1232 25) 57),Z2326,(R (R Z3314 u112 112) u120 120)⟩,⟨Z493,Z1535,(R u121 Z2519 121),Z3656⟩,⟨Z739,(R Z1743 u100 100),Z2703,Z3882⟩,⟨Z999,(R u121 Z2100 121),(R Z2856 u120 120),Z3993⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4117,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1375,Z2360,Z3375⟩,⟨Z566,(R (R Z1586 u91 91) u93 93),Z2570,Z3724⟩,⟨(R u65 Z834 65),Z1798,(R u56 Z2755 56),Z3913⟩,⟨(R u6 Z1073 6),Z2161,(R (R Z3099 u122 122) u123 123),Z4025⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4138,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1419,(R u48 Z2385 48),Z3439⟩,⟨(R u6 Z644 6),Z1635,(R (R Z2616 u49 49) u59 59),Z3784⟩,⟨Z894,Z1889,Z2787,Z3941⟩,⟨(R u7 Z1116 7),(R Z2219 u123 123),(R (R Z3184 u58 58) u64 64),(R Z4045 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4070 u91 91),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u56 Z1178 56),Z2276,Z3247⟩,⟨Z460,Z1519,(R Z2430 u112 112),Z3617⟩,⟨(R u7 Z706 7),Z1701,(R u56 (R u36 Z2659 36) 56),Z3861⟩,⟨Z976,(R u7 Z1978 7),Z2823,(R Z3973 u60 60)⟩⟩,⟨⟨⟨Z141,Z4091,Z141,Z141⟩,Z1286,(R u48 Z2330 48),Z3320⟩,⟨Z522,Z1541,(R u121 Z2528 121),Z3665⟩,⟨(R u48 Z752 48),(R u36 Z1749 36),Z2728,Z3886⟩,⟨Z1003,(R u121 Z2107 121),(R (R u56 Z2881 56) u64 64),Z4005⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4122,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1381,Z2365,Z3384⟩,⟨Z577,(R Z1609 u64 64),Z2579,Z3758⟩,⟨Z858,(R u36 Z1823 36),Z2761,Z3920⟩,⟨(R u70 Z1086 70),(R Z2168 u122 122),(R u121 Z3132 121),Z4030⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4150 u60 60),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u25 Z1429 25),(R u48 Z2389 48),Z3508⟩,⟨(R u6 Z653 6),Z1639,Z2623,Z3791⟩,⟨Z907,(R Z1901 u69 69),(R Z2800 u120 120),Z3948⟩,⟨(R u7 Z1130 7),(R u48 Z2224 48),(R Z3205 u122 122),(R Z4049 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4075 u91 91),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1212 u120 120),Z2303,(R Z3259 u123 123)⟩,⟨Z469,Z1525,(R u48 Z2436 48),Z3632⟩,⟨(R u71 Z721 71),Z1710,Z2675,Z3874⟩,⟨Z980,(R u71 Z2000 71),Z2845,Z3980⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4096,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1316 u89 89),Z2335,Z3333⟩,⟨Z527,Z1550,Z2537,Z3710⟩,⟨Z771,Z1763,Z2747,Z3904⟩,⟨Z1034,(R (R Z2138 u41 41) u58 58),(R u121 Z2939 121),Z4015⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4127,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1392,(R Z2377 u112 112),Z3412⟩,⟨Z590,(R Z1613 u64 64),(R Z2588 u122 122),Z3762⟩,⟨Z876,Z1860,(R u56 Z2766 56),Z3927⟩,⟨(R u70 Z1095 70),(R (R Z2194 u41 41) u59 59),(R u121 Z3143 121),(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z421,(R Z4155 u60 60),Z421,Z421⟩,Z1482,Z2398,Z3514⟩,⟨(R u70 Z668 70),(R u65 Z1670 65),(R Z2641 u123 123),Z3806⟩,⟨Z931,(R u6 Z1924 6),(R Z2805 u120 120),(R Z3952 u93 93)⟩,⟨(R u71 Z1146 71),(R u48 Z2230 48),Z3211,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866955 ok1866955)
