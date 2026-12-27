import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2477972 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 123709622493385) (lf 8389501021)) (node (node (lf 1243039678521868309) (lf 15436775508) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 101717107974313) (lf 140202833862875) (lf 3408153)) (node (lf 12684861589) (lf 7084401006900703232156) (lf 136904835670185) (lf 3482023)) (node (lf 127005875298467) (lf 972891882211803272) (lf 140203773485263) (lf 10200743953))) (node (node (node (lf 110512261243017) (lf 105565330604086) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 1558312547454246938) (lf 17114710206)) (node (node (lf 100615582834835) (lf 128657893703776) (lf 100615582834835) (lf 100615582834835)) (lf 136901614182553) (lf 123709890961617) (lf 3375413)) (node (lf 14966579355) (lf 140200686117051) (lf 1071986469458493610) (lf 3375485)) (node (lf 128105521160357) (lf 14027432133) (lf 132507191877809) (lf 14630469649))) (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 1499191) (lf 51133398294557) (lf 8389599297)) (node (node (lf 7969822190145161576596) (lf 131957099724906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637226) (lf 15638241477) (lf 3408193)) (node (lf 123708011454617) (lf 9371806279240076607646) (lf 139104396091627) (lf 12080685108)) (node (lf 102816082649251) (lf 123709085573321) (lf 2040037) (lf 17046683665))) (node (node (node (lf 270353) (lf 136352327729216) (lf 270353) (lf 270353)) (lf 66524279136309) (lf 139103322218709) (lf 3178761)) (node (lf 120409073868947) (lf 68723570810925) (lf 128108608659657) (lf 3490139)) (node (lf 99517413531813) (lf 869299194305052832) (lf 9298240007367613317292) (lf 11275395112)) (node (lf 15906250925) (lf 14832836821) (lf 8121032793) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 13423247412) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 119311307448473) (lf 16980484285)) (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719513) (lf 140202699612367) (lf 3244315)) (node (lf 6375612447) (lf 35738356244535) (lf 9150634525732254580904) (lf 3473779)) (node (lf 8486322024707362447494) (lf 8560262142083443753096) (lf 9372026984762366017742) (lf 12080021521))) (node (node (node (lf 237585) (lf 123157516910646) (lf 237585) (lf 237585)) (lf 3691421747) (lf 121510733373595) (lf 8523849849)) (node (node (lf 819742003734659206) (lf 139653010145376) (lf 819742003734659206) (lf 819742003734659206)) (lf 9150449853405299277976) (lf 1013431976714764496) (lf 3506485)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 62129722712165) (lf 3506557)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 132506789224625) (lf 15301640209))) (node (node (node (lf 148437157003280) (lf 131953878499386) (lf 148437157003280) (lf 148437157003280)) (lf 93696104730989123407757334) (lf 68725718556749) (lf 8121098337)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 104466155389082) (lf 15973810407) (lf 3391829)) (node (lf 11208532131) (lf 106115691421873) (lf 139104127639725) (lf 1638533)) (node (lf 837765199746654370) (lf 132505178579145) (lf 2072789) (lf 100065759117336))) (node (node (node (lf 1450129) (lf 14631370842) (lf 1450129) (lf 1450129)) (lf 66524279136297) (lf 8265136760400524181660) (lf 3195149)) (node (lf 2214830107) (lf 106115557187741) (lf 132506789404841) (lf 3440993)) (node (lf 8412526040113556504708) (lf 125907840344261) (lf 132507192090855) (lf 12886007872)) (node (lf 8707709976289488486564) (lf 729111) (lf 136904768684216) (lf 102265856147496)))) (node (node (node (node (lf 1351813) (lf 125356405981236) (lf 1351813) (lf 1351813)) (lf 91882494649641645491191824) (lf 136903761928345) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 15436824666) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614297241) (lf 1144036915530023070) (lf 3178789)) (node (lf 6375858207) (lf 69823216705591) (lf 1630370142700273771) (lf 3375481)) (node (lf 57727112241189) (lf 129207314800843) (lf 9372026984762097385646) (lf 12482723857))) (node (node (node (lf 1286289) (lf 131953610063926) (lf 1286289) (lf 1286289)) (lf 29140480991253) (lf 999920078253801626) (lf 8523817073)) (node (node (lf 84628054252200188107210760) (lf 136354743648356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 94905178124558541550665770) (lf 1013431976446263456) (lf 3506487)) (node (lf 87046200935750735069642768) (lf 140200551866551) (lf 59930565189677) (lf 3441023)) (node (lf 1400875) (lf 14966989007) (lf 1085498367919390896) (lf 15704342545))) (node (node (node (lf 1302663) (lf 13423345728) (lf 1302663) (lf 1302663)) (lf 104465954168982) (lf 139103322218715) (lf 14167657960940944228416)) (node (node (lf 1270064574955225115) (lf 139654620758136) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 35738222026781) (lf 15973802150) (lf 3539285)) (node (lf 1351717) (lf 106115691323553) (lf 139104396091597) (lf 15301910628)) (node (lf 7315234853) (lf 8855378520966094717072) (lf 1745077) (lf 116558433779736))) (node (node (node (lf 10403111059) (lf 15705112682) (lf 10403111059) (lf 10403111059)) (lf 66524816023605) (lf 6510338139) (lf 3162383)) (node (lf 4093878293) (lf 139100906021037) (lf 136905372803301) (lf 3424613)) (node (lf 96218610196643) (lf 1026937276696404100) (lf 140203907735783) (lf 15033491552)) (node (lf 4228243495) (lf 8120901717) (lf 8389615675) (lf 119858042454056)))) (node (node (node (node (lf 1368199) (lf 136351522422836) (lf 1368199) (lf 1368199)) (lf 132504104607919) (lf 1794139) (lf 69826438225983)) (node (node (lf 2080579607) (lf 138553095848026) (lf 2080579607) (lf 2080579607)) (lf 136901614280873) (lf 123710025212113) (lf 3457321)) (node (lf 12819112095) (lf 69823216672799) (lf 130307900137643) (lf 3506553)) (node (lf 89464347826477860678565896) (lf 14027432139) (lf 7584161873) (lf 1638417))) (node (node (node (lf 1417349) (lf 105565599039546) (lf 1417349) (lf 1417349)) (lf 11363446580124630417428) (lf 53332555817045) (lf 8523751489)) (node (node (lf 119307817394325) (lf 16108011632) (lf 119307817394325) (lf 119307817394325)) (lf 94905178124557991190806554) (lf 1603340847951945764) (lf 3440955)) (node (lf 123708011454623) (lf 140200551833759) (lf 62129722662989) (lf 1089553)) (node (lf 102816082665643) (lf 16040845519) (lf 974899) (lf 16643981329))) (node (node (node (lf 1695903) (lf 125357211287616) (lf 1695903) (lf 1695903)) (lf 1515577) (lf 121510733455517) (lf 3482023)) (node (lf 120409073885339) (lf 68723570860085) (lf 66527500738601) (lf 3539287)) (node (lf 55528894341157) (lf 106115288670369) (lf 9298240007368016167116) (lf 16644087928)) (node (lf 12684992683) (lf 186923151458389) (lf 1040503) (lf 15436283928))) (node (node (node (lf 46731190542357) (lf 17047289982) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023593) (lf 6376087583) (lf 3227925)) (node (lf 14832345243) (lf 139101174472885) (lf 128108474212521) (lf 3391851)) (node (lf 127005338443943) (lf 128107668906181) (lf 140203907735727) (lf 16107233392)) (node (lf 11879702695) (lf 8120901657) (lf 8255266907) (lf 128654135607336))))) (node (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 136904298930389) (lf 8389500989)) (node (node (lf 86321931657363) (lf 128657088397396) (lf 86321931657363) (lf 86321931657363)) (lf 101717107974297) (lf 123710025195679) (lf 3490073)) (node (lf 14832345237) (lf 9298010295745849426076) (lf 9150666052579048063176) (lf 3359091)) (node (lf 127005875364007) (lf 1044949476249731208) (lf 140203773485231) (lf 10201735192))) (node (node (node (lf 6198790635083801870468) (lf 13423263798) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7084346957107568115856) (lf 1558312547588464666) (lf 17114579134)) (node (node (lf 100615985504407) (lf 131956428636256) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433594024) (lf 123709890961569) (lf 3391797)) (node (lf 12819095703) (lf 106115691372719) (lf 129758144315562) (lf 3391869)) (node (lf 101716705222793) (lf 14832771277) (lf 132507057856721) (lf 14630920282))) (node (node (node (lf 918828892453732484) (lf 125356808634426) (lf 918828892453732484) (lf 918828892453732484)) (lf 93696104730989123407855654) (lf 53332555767885) (lf 8389533793)) (node (node (lf 7969822186296669536392) (lf 136355146301546) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637210) (lf 128108474179749) (lf 3440961)) (node (lf 7084274890716363292816) (lf 1581121) (lf 132507057873101) (lf 12214902838)) (node (lf 129204361715875) (lf 132505178595529) (lf 2040021) (lf 17046839422))) (node (node (node (lf 401425) (lf 138551351017536) (lf 401425) (lf 401425)) (lf 35737953558553) (lf 123709890928797) (lf 3211529)) (node (lf 837756402579759250) (lf 95509714830349899919622172) (lf 128108608659625) (lf 3539291)) (node (lf 125905692598437) (lf 869299194036617376) (lf 1957999) (lf 12080701492)) (node (lf 12684992677) (lf 14832804037) (lf 13872496543862660726840) (lf 139648178307096)))) (node (node (node (node (lf 89070240841860) (lf 116560312827956) (lf 89070240841860) (lf 89070240841860)) (lf 8781505959783715651750) (lf 136904298930377) (lf 16980353213)) (node (node (lf 117108525703317) (lf 139652204838996) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184567) (lf 140202699612319) (lf 3522847)) (node (lf 2080595991) (lf 35738356244511) (lf 9150666052578913616040) (lf 3506547)) (node (lf 8486322024707295297670) (lf 120410416455883) (lf 9372026984762366017710) (lf 12080783412))) (node (node (node (lf 368657) (lf 125356540198966) (lf 368657) (lf 368657)) (lf 3959857203) (lf 122610245001371) (lf 8523849841)) (node (node (lf 1253401) (lf 15436906596) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 8302034753247350751392) (lf 3522869)) (node (lf 1318945) (lf 140200686117023) (lf 68727060930667) (lf 3359103)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 1085498367919587536) (lf 15302008932))) (node (node (node (lf 1302673) (lf 136351925076026) (lf 1302673) (lf 1302673)) (lf 93696104730988573316399126) (lf 105181121531399715726917660) (lf 8121098305)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 130857454854310) (lf 3424597)) (node (lf 11476967587) (lf 106115691421857) (lf 139104396091621) (lf 14228168788)) (node (lf 1053937981860438178) (lf 132506252353741) (lf 2072757) (lf 102264782405656))) (node (node (node (lf 1712273) (lf 15034024032) (lf 1712273) (lf 1712273)) (lf 66524279136281) (lf 9298154428528259072156) (lf 3244301)) (node (lf 1946378261) (lf 139101174472891) (lf 136904835915977) (lf 3514795)) (node (lf 8412526040113757855876) (lf 125908377215173) (lf 140203907735787) (lf 1638535)) (node (lf 3288719399) (lf 1540295950055702550) (lf 8523849851) (lf 105564391079976)))) (node (node (node (node (lf 1613957) (lf 15436513332) (lf 1613957) (lf 1613957)) (lf 132503030849709) (lf 1117015867454554312) (lf 8523735135)) (node (node (lf 7822230220957683957892) (lf 128657491050586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703145) (lf 1843297) (lf 3162407)) (node (lf 86441664369572614550798358) (lf 69823216705583) (lf 13355992209000642732074) (lf 3408249)) (node (lf 57727112224777) (lf 119860593524939) (lf 9372022478413690945710) (lf 12483436602))) (node (node (node (lf 1417361) (lf 136351656640566) (lf 1417361) (lf 1417361)) (lf 31339638464533) (lf 120960977551514) (lf 8523817057)) (node (node (lf 84628054252200188107194376) (lf 138553766936676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 94905178124558541550665754) (lf 1013430876934635680) (lf 3522871)) (node (lf 87046201075363972919820304) (lf 140200551866543) (lf 68726792478797) (lf 3178881)) (node (lf 58827831877675) (lf 16040730831) (lf 1085498367650955440) (lf 15704662122))) (node (node (node (lf 1433735) (lf 116561118134336) (lf 1433735) (lf 1433735)) (lf 101167352037526) (lf 123709890977949) (lf 3219847)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 1908841) (lf 3359063)) (node (lf 29140078370853) (lf 106115557171377) (lf 139104396091565) (lf 1884293)) (node (lf 7315365933) (lf 8855446076609906966672) (lf 8523817079) (lf 119856968712216))) (node (node (node (lf 84672462880915) (lf 16107765872) (lf 84672462880915) (lf 84672462880915)) (lf 31339638497305) (lf 69825498701915) (lf 3211535)) (node (lf 10805813403) (lf 139100906021021) (lf 132506789388489) (lf 3457381)) (node (lf 100616656707747) (lf 1026937276964839556) (lf 132507192058063) (lf 15301927012)) (node (lf 7449468967) (lf 5973385241) (lf 8523833451) (lf 123156577386536)))) (node (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 1558312547588472923) (lf 115457101795695841518534718)) (node (node (lf 3691192343) (lf 139652607492186) (lf 3691192343) (lf 3691192343)) (lf 106115288604825) (lf 123710025212065) (lf 3195179)) (node (lf 14966595743) (lf 106115691405495) (lf 131407411765419) (lf 3539321)) (node (lf 97318121824421) (lf 13758980293) (lf 132507192107241) (lf 1638545))) (node (node (node (lf 1679493) (lf 13423296570) (lf 1679493) (lf 1679493)) (lf 11363464596172608667668) (lf 68725987057755) (lf 8523620417)) (node (node (lf 101715631349897) (lf 16644882552) (lf 101715631349897) (lf 101715631349897)) (lf 105016045559963) (lf 1603340847951945764) (lf 3522875)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 62129722662957) (lf 1187973)) (node (lf 129204361732267) (lf 1071978771065200842) (lf 1007667) (lf 16644186232))) (node (node (node (lf 1695919) (lf 15436611648) (lf 1695919) (lf 1695919)) (lf 35737953558581) (lf 139103053766861) (lf 3514795)) (node (lf 102815008776339) (lf 35738221977645) (lf 66528037642281) (lf 3359067)) (node (lf 1315106069726691365) (lf 7121298999747529801888) (lf 9298240007368016167084) (lf 16912523388)) (node (lf 15906218155) (lf 1531274456747122708) (lf 8523800631) (lf 128653061865496))) (node (node (node (lf 46732801155093) (lf 119860995244116) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023577) (lf 69825364451359) (lf 3277077)) (node (lf 10805813397) (lf 139101174472877) (lf 136905372803273) (lf 3441003)) (node (lf 127005875314855) (lf 128106595131529) (lf 140203773485287) (lf 16644104312)) (node (lf 12819243183) (lf 66526963769429) (lf 8255266875) (lf 131952670539816))))) (node (node (node (node (node (lf 1204359) (lf 102266661453876) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 123709622493337) (lf 14020088513050138345532)) (node (node (lf 99516071190675) (lf 131955623329876) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297269) (lf 140202833862863) (lf 3522841)) (node (lf 14832607389) (lf 9298023808193998979228) (lf 9150666052579048063144) (lf 3391859)) (node (lf 6715398561535624495238) (lf 1044953874296242312) (lf 140203773452495) (lf 11274616849))) (node (node (node (lf 7379382255801213173892) (lf 116560447045686) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8855234388183685070992) (lf 122610379350219) (lf 140203706269886)) (node (node (lf 100615985488019) (lf 136354475212896) (lf 100615985488019) (lf 100615985488019)) (lf 9150449853405433594008) (lf 123709890896033) (lf 3424565)) (node (lf 14966579351) (lf 106115691372703) (lf 130857655943338) (lf 3416479)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 132507057856689) (lf 15033171985))) (node (node (node (lf 253969) (lf 15436562490) (lf 253969) (lf 253969)) (lf 93696104730989123407855638) (lf 68725987057749) (lf 8389533761)) (node (node (lf 7969822190145161576584) (lf 138554169589866) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844155546) (lf 1062977070777794724) (lf 3547567)) (node (lf 8264866511433774596240) (lf 4362592317) (lf 132507057873069) (lf 12483338298)) (node (lf 129205167055019) (lf 132506252353743) (lf 2039989) (lf 92369177608216))) (node (node (node (lf 1187977) (lf 139650862661696) (lf 1187977) (lf 1187977)) (lf 66524816023607) (lf 139103322218701) (lf 3260681)) (node (lf 981871590655615122) (lf 106115557187765) (lf 136905372803303) (lf 3342685)) (node (lf 6641602578041397330052) (lf 869298094524989600) (lf 69826572574827) (lf 12214919222)) (node (lf 15906218149) (lf 990910679573102740) (lf 16712016089) (lf 98967321215016)))) (node (node (node (node (lf 1122437) (lf 119858847760436) (lf 1122437) (lf 1122437)) (lf 62126769446953) (lf 123709622395033) (lf 139104127525053)) (node (node (lf 117110136316053) (lf 123159932829786) (lf 117110136316053) (lf 117110136316053)) (lf 101717107875993) (lf 1008928926708908190) (lf 3211553)) (node (lf 6375596059) (lf 69823350956091) (lf 1925227) (lf 3539315)) (node (lf 1384489) (lf 129206509478091) (lf 8855513644349823500462) (lf 12214255633))) (node (node (node (lf 630801) (lf 15436529718) (lf 630801) (lf 630801)) (lf 3959873587) (lf 122060556427466) (lf 8523849825)) (node (node (lf 84628054252200188107210772) (lf 128658162139236) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638576115755) (lf 1013431976714764448) (lf 3359031)) (node (lf 35736342749209) (lf 105015911309487) (lf 68726792478821) (lf 3383707)) (node (lf 8560118009301034123400) (lf 8707854109071898132676) (lf 1085498367919587504) (lf 1884177))) (node (node (node (lf 1433745) (lf 138550948364346) (lf 1433745) (lf 1433745)) (lf 105015777091751) (lf 123709890978005) (lf 8120967233)) (node (node (lf 50031738740763) (lf 139654083887216) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026805) (lf 130857454854310) (lf 3473749)) (node (lf 11476983971) (lf 106115691389105) (lf 132507057823949) (lf 14630821978)) (node (lf 3020251173) (lf 132506252353737) (lf 1876181) (lf 105563317338136))) (node (node (node (lf 10134659219) (lf 15302459492) (lf 10134659219) (lf 10134659219)) (lf 35737953542185) (lf 9298167940976408625308) (lf 3260685)) (node (lf 4093878299) (lf 103916399665325) (lf 136904835915945) (lf 3375461)) (node (lf 1368103) (lf 954875284611965060) (lf 132507192090831) (lf 14228185172)) (node (lf 3154468903) (lf 1777753) (lf 8389615723) (lf 13423149096)))) (node (node (node (node (lf 1122439) (lf 128654940913716) (lf 1122439) (lf 1122439)) (lf 106114751783081) (lf 1008925627771322520) (lf 8523735103)) (node (node (lf 7822230220957885309060) (lf 131956025983066) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115288703129) (lf 106389051217826615441096736) (lf 3227943)) (node (lf 10805829787) (lf 69823216705567) (lf 1630370142700265514) (lf 3449251)) (node (lf 89464347826477860678582308) (lf 128656686547147) (lf 1974385) (lf 12885426193))) (node (node (node (lf 1679505) (lf 138550679928886) (lf 1679505) (lf 1679505)) (lf 11363464596172608782372) (lf 122060489179290) (lf 8523817025)) (node (node (lf 88520954929301) (lf 139653278580836) (lf 88520954929301) (lf 88520954929301)) (lf 94905178124558541550600218) (lf 1876069) (lf 3359035)) (node (lf 106113677910169) (lf 140200551866527) (lf 68726792478765) (lf 3211649)) (node (lf 58827831894059) (lf 14966972619) (lf 1085497268139327664) (lf 16107044881))) (node (node (node (lf 1695879) (lf 119859653066816) (lf 1695879) (lf 1695879)) (lf 855785096552431766) (lf 121510733455565) (lf 3416479)) (node (lf 120407194837147) (lf 33539064504365) (lf 66528037642341) (lf 3408215)) (node (lf 55528357437477) (lf 106115557171361) (lf 139104127590605) (lf 15704563818)) (node (lf 11879686315) (lf 1744981) (lf 991351) (lf 123155503644696))) (node (node (node (lf 1220629) (lf 16644636792) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 8523620447) (lf 3244303)) (node (lf 10537361557) (lf 106115557138605) (lf 132506789388457) (lf 3539301)) (node (lf 127004935774371) (lf 8412670172896167501956) (lf 132507192058031) (lf 1884295)) (node (lf 7449600047) (lf 8120967257) (lf 8523833435) (lf 125355600674856)))) (node (node (node (node (lf 145137145610249) (lf 139650057355316) (lf 145137145610249) (lf 145137145610249)) (lf 132503030833321) (lf 12765696389844770185242) (lf 140203773386943)) (node (node (lf 1252030385236410391) (lf 125359358771296) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 136902151184553) (lf 123710025179297) (lf 3211569)) (node (lf 10671579287) (lf 106115691405487) (lf 130857723322570) (lf 3187075)) (node (lf 128105521160359) (lf 14832738507) (lf 132507192107217) (lf 14227767313))) (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 103915996881045) (lf 51133398294605) (lf 8389599345)) (node (node (lf 6789122479188201341064) (lf 16913318012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399583387) (lf 195720049893412) (lf 3277117)) (node (lf 123705863938201) (lf 9371810785588751483038) (lf 68726792429645) (lf 10201636888)) (node (lf 102815948431523) (lf 1712209) (lf 203417839386674) (lf 16912449553))) (node (node (node (lf 927837191354318982) (lf 128655746220096) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772813353) (lf 139103053766813) (lf 3547567)) (node (lf 120407194820755) (lf 35738221977629) (lf 132506789404901) (lf 3391835)) (node (lf 99517145063587) (lf 869299194305118384) (lf 8855504637150434525356) (lf 17046741118)) (node (lf 11879686309) (lf 186922882998292) (lf 974903) (lf 131951596797976))) (node (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 66524279021593) (lf 8523603999) (lf 3277079)) (node (lf 12684894365) (lf 139101174472861) (lf 136905372803241) (lf 3457387)) (node (lf 100617059360931) (lf 128107668971721) (lf 131407411994831) (lf 16912539772)) (node (lf 16040468655) (lf 53332287332377) (lf 8255135803) (lf 136350717116456))))) (node (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 136903762026697) (lf 16980484317)) (node (node (lf 117108257235091) (lf 136353669906516) (lf 117108257235091) (lf 117108257235091)) (lf 106115288719529) (lf 140202833862815) (lf 3162395)) (node (lf 2214846487) (lf 1564735) (lf 8855486620552901755048) (lf 3424627)) (node (lf 8486285992611741450374) (lf 1044953874766045320) (lf 140203773452463) (lf 11275477032))) (node (node (node (lf 7379454313395251101828) (lf 119858981978166) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8855301943827497320592) (lf 122610379350171) (lf 140203706269886)) (node (node (lf 711652314142883974) (lf 138553498501216) (lf 711652314142883974) (lf 711652314142883974)) (lf 9150418326558640242840) (lf 123709622460577) (lf 3473717)) (node (lf 14966841503) (lf 140200686117047) (lf 1941613) (lf 3441021)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 132507057660081) (lf 15033573472))) (node (node (node (lf 385041) (lf 128655343566906) (lf 385041) (lf 385041)) (lf 93696104703966975552176150) (lf 53332555767837) (lf 8389402689)) (node (node (lf 7969822190145161560200) (lf 139653681234026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366643761306) (lf 131407277777063) (lf 3375445)) (node (lf 8265006124671624773776) (lf 96716463925156082222497824) (lf 139104127639757) (lf 12885991488)) (node (lf 129205167022243) (lf 123709085556937) (lf 2072805) (lf 98966247473176))) (node (node (node (lf 1319057) (lf 14228717652) (lf 1319057) (lf 1319057)) (lf 31339772715033) (lf 139103322218653) (lf 3178765)) (node (lf 1286173) (lf 106115557187757) (lf 132506789404873) (lf 3408225)) (node (lf 8412490009117514285188) (lf 117111747322053) (lf 69826438324271) (lf 12483354682)) (node (lf 15906349229) (lf 6376071191) (lf 16712016057) (lf 100066832859176)))) (node (node (node (node (lf 1220741) (lf 123157382692916) (lf 1220741) (lf 1220741)) (lf 91882494582086001678942224) (lf 136904298930329) (lf 139104060407996)) (node (node (lf 6641530511650192507012) (lf 125358956118106) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297257) (lf 1144037465621381278) (lf 3277089)) (node (lf 4228112407) (lf 69823350956087) (lf 61030211084331) (lf 3252619)) (node (lf 22542605918217) (lf 129207314784459) (lf 9372026984762365821102) (lf 12215001142))) (node (node (node (lf 1207006484530167824) (lf 128655075131446) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 1482805) (lf 122060556427418) (lf 8523849793)) (node (node (lf 84628054252196339615170568) (lf 131956697071716) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638576050203) (lf 1013431976714698912) (lf 3408183)) (node (lf 53330676293657) (lf 105015911309471) (lf 59930565189709) (lf 3408255)) (node (lf 8560118009301034107016) (lf 14027448523) (lf 8892402629997261095088) (lf 1884305))) (node (node (node (lf 1695889) (lf 139650460008506) (lf 1695889) (lf 1695889)) (lf 104465954168998) (lf 123709890977997) (lf 7584096321)) (node (node (lf 1270046982769180699) (lf 138555109113976) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 35738222026797) (lf 15571148966) (lf 3490133)) (node (lf 93469629776035) (lf 106115691389089) (lf 132507057823917) (lf 15033475168)) (node (lf 4094009387) (lf 8265082710607389065360) (lf 1876149) (lf 13423018008))) (node (node (node (lf 10403094675) (lf 1884360) (lf 10403094675) (lf 10403094675)) (lf 35737953542169) (lf 1826911) (lf 3326221)) (node (lf 6241394717) (lf 103916399665309) (lf 128108608430249) (lf 3391845)) (node (lf 161631296618535) (lf 1026932878649892996) (lf 132507192090799) (lf 14630838362)) (node (lf 4228243499) (lf 6510288981) (lf 8389615707) (lf 116559507521576)))) (node (node (node (node (lf 1237127) (lf 131953475846196) (lf 1237127) (lf 1237127)) (lf 132503030849705) (lf 1117012018828214424) (lf 8523604031)) (node (node (lf 1237015) (lf 136354072559706) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 123710025212121) (lf 3408169)) (node (lf 10805829783) (lf 69823216672815) (lf 131407546245323) (lf 3473785)) (node (lf 89464347826474012186542088) (lf 1679437) (lf 7584211053) (lf 12886089792))) (node (node (node (lf 1286277) (lf 139650191573046) (lf 1286277) (lf 1286277)) (lf 11363464596172608782356) (lf 1810525) (lf 8523751521)) (node (node (lf 119307817394327) (lf 15705358442) (lf 119307817394327) (lf 119307817394327)) (lf 94905178115550791936065562) (lf 195720318353509) (lf 3391803)) (node (lf 123705863954585) (lf 140200551833775) (lf 68727060930661) (lf 1106053)) (node (lf 1342104577880981547) (lf 16040714443) (lf 1007735) (lf 16107315312))) (node (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 104465886920854) (lf 139103053766869) (lf 3449251)) (node (lf 102814874558611) (lf 33539064504349) (lf 62129454227497) (lf 3490135)) (node (lf 55528894308389) (lf 106115557105825) (lf 139104127590573) (lf 16107217008)) (node (lf 11611234469) (lf 51133264076821) (lf 8121147447) (lf 125354526933016))) (node (node (node (lf 29139004497941) (lf 16913072252) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 8523604059) (lf 3260687)) (node (lf 12684861595) (lf 106115557138589) (lf 136904835899593) (lf 3359083)) (node (lf 100617059377319) (lf 128107132035269) (lf 140203907735759) (lf 15704580202)) (node (lf 11879702699) (lf 6510288921) (lf 8523833403) (lf 15436415016)))) (node (node (node (node (lf 145138219352073) (lf 102266795671606) (lf 145138219352073) (lf 145138219352073)) (lf 132504104607917) (lf 12765696389844770185242) (lf 17114710238)) (node (node (lf 87421443301523) (lf 15436873824) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184537) (lf 123710025113761) (lf 3260721)) (node (lf 12819095707) (lf 106115691405471) (lf 130857723322538) (lf 3219847)) (node (lf 128104984289445) (lf 15906480331) (lf 132507192107185) (lf 14228267092))) (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 846777897163456660) (lf 68725718605909) (lf 8389599329)) (node (node (lf 7969714099905612644488) (lf 17047535742) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 195720318328868) (lf 3350935)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 132507057873125) (lf 11275378728)) (node (lf 129205167038635) (lf 114912858317001) (lf 2072825) (lf 16912621692))) (node (node (node (lf 139273) (lf 131954281152576) (lf 139273) (lf 139273)) (lf 31339772813337) (lf 123709890928845) (lf 3383707)) (node (lf 120409073901723) (lf 68723839311925) (lf 136904835916005) (lf 3440987)) (node (lf 125905424130211) (lf 869299194305118368) (lf 9298226494919463764140) (lf 10201653272)) (node (lf 12685025453) (lf 186923151433748) (lf 2039929) (lf 136349643374616))) (node (node (node (lf 1243022086335823893) (lf 125358553464916) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 106115288719541) (lf 123710025195727) (lf 3375385)) (node (lf 14832378013) (lf 139100905971885) (lf 132506789159081) (lf 3285391)) (node (lf 127005338427555) (lf 1044953874766045380) (lf 131407411994799) (lf 17046757502)) (node (lf 11745452199) (lf 66526426865689) (lf 2072701) (lf 138549740404776))))))
set_option maxRecDepth 524288 in
private def p2477972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc1f0879f08da26b43dd879b081a1e0c2ea872913761e2c2e787ab0a5a270c1ec49b980d2019c2f186410c52096413589b8936f26dc3c749c380d2019c36486cb0caa195c38987270bc61814320825905960d943cb49bb937601ec4dec9bd0e311ca63d987bf0bda01ac03484d31322173c3c587290a4e14ac4e0c5b50f6d264626980690f5626444dfc4d50f6d1ca64da807b0e5226f649e83da935b00d401889ac937701a403385e304b209c4130862913731e5c3c787c3136f0c9c1b149b580d2019c32087970c0a18a416582d90f860d844d9c3210f2526c603d8236935f1c9c32b86cb07b126b61f085bf08da26ae205879a93531b341ec49a782ae269449984b8934b16e403d815704e608e24d1c39b06e5259e1e5896693430a1c4cfc17b035924fe17e893e933b15d40bf84ca93370a1c12749998756010c233855e932f0e9c1b64995874e0dca4c9c5750b652646019803500d6157c2da498f876e0ebc2d9498d8aee0f0c2d9498b864e188a4c4c29b028203124c3c40d096126162b884c8930715d4491498189ce132a4bfc16d048525f649a871292f715ac30f49798e5a1b4a4bbc293129d2506149894092eb0b64159497388e210724b8c0e1086925be07082c892db1534021496b8dda12f24b4c5510b69259e2a685b492af15444ab4965864e250a471c8e30d49258e47186ca92c30c6c128495f82f6132a34bc9590d2d2576102805c92b71c9435149598e4a1bba4abc55300852556059871912a71bac34146878e3a1a1a4a8c2eb0585253e11083628d33196434c494d8b7a1a8439687028aaf155c021494b8ae218824a4c7250e45251e47a86a0928b0c84474494384fe09424a0c22106c91aae226842e8cbb1974355493f85f6010a49ec65b0d9d1b3637987010d9924ee11c89398d9e24de37586a8926b1c94364493392221a9a498c72d0e551ad632f86b4925f15c42d9491992321a8a496c22b05b208d2495c5f90b7924a60e38524924f14a4289492582ea13b426749238ae60172484c5690a4923c629685108def1cb437b46738ce622842f988a911e2187c33988a10bf222342f988a90ee21e9c484833311e218821cfc39f086523c633988a10be622a449187710f4e17e444688f11211248e4918673114217cc45485f9111a1e9c3b88927124a0edc21649278ce622842f986231151249619a833300b9248e33988a10bda229c2fc888d08b61e9c3a7845d00860bc43b8892305820b0c0de80e10015248e33988a10bf222343d385f311521dc419a833300ba24242f988a9113e24862c2861e923f15dc30f491d8dde2466392871292271f5403d880e91f30edc30f48f7886e0f62339c673122622a2339c919114e23dc33981c5038e06fc3d387710e9e17d447c888d07220e3c005805d0086038422e891a922719cc47b851b038a1e9c3b889130ce623dc28d8620923323dc33981c5038e06fc3d387710e9e17ac2f788a9111a0e441c7800b00ba010c48c80e1066a041416149138c3e0cd4489491b8586049c21749198ce607140e387a70ee21d3c2f585ef11522234484800b122f03842174915863e0b0a489c3b500b9244632c86f2921f026c122490389d6227a47fc3eb07b623ee48186d291ef19cc0e281bf0f4e1dc43a788f711f622a42f585f5114e223406f80d900ba23bc021851d08b60ee421648fb8ce623dc15f88fb0c4123de47f88f7086a22342fa861f11512436389890b8caa1b241ec48ff91ee10d444685f511f622a247bc8ff0ce607140df88f7111a17d42f788a9114e240428e85411146242c19088570b7e192c452490b91fe0b0a480c61d058523de3d387710e9e10cc48488a90bd6229c47b845d008523fe33981c50f4e1dc415e88ff1152240445385ef111a10d4484c48b09120172480c8ff11521e9c3a7890111f61472481c65f0d8d23fe33982bd037e1e9c3a785eb0bea229c44682f3008623de22d84328ce723dc16387710f4e23fc45489030ce6149428f88f70e9e240445385ef111a0e4402e890786660b22481c8ff115223dc19a82c892030bcc47748ff91ee1e9c3a785eb114e23fc16388f98bd6229c17988f891ff148c47782f3058d23de3d387710e9e23fc07b88f701be23f433988a90bd623e445388ef0a4523f628f852503ce0e7c02148f791fe03dc3d3874f111a23f42f788f691ff1e9c3a7890101c2035c44682c10bde23fc45388ef0a3d24063d387710e9e240c06f80d9058223fc28f852511de0e44453805d0bd62402481c903114a22342fa85ef1152229c16088ff0642147c42b85410c96228a481c74f0ee21e9c160811f11fe147c292839f0016240c06c8391008601740f28905840a053a481c88d0bde16fc4534901866622a247fc11f0f4e1dc43a7820900ba16041db88a90a4617ac2fa88a7111a036447748fd911a17d4454851f11f715ec44f48f98f4e1d3c2f585f5114e2234178838f008519ce2c1858100b919a63398653805e194c33448f791de229a47ac72d0d5923ce38986550dde12da478c587113d23be2a48547008523b61c888eb891210b2474c2e50585239e3158631114e16fc45248e58ce60122471c6570e4d23860bd84ce91bf09c441048dd87ea21aa46dc8d9104209c440148d984c2099440348d7917622ac26a88b891ab23541f883f510f9235644383ef1149) (ReplayFast.packedGroup 6 0x8a448746cb8e2a1b2a49bc57b0c3d1bc638a86f08d671b1435947b385360d6a3d1c5710c3d1b3e3678937046d1e5e27985b48ceb19d4024478780d601a426989c48e071c9436e841a8cbf03844f444978a5212e201ac09b015900ce23789fe8063282c3df8a01006a11bc21b806900ce00cc0188a090f761754320863f0c7a1e5c3d387b7089a125c3d185ef13d61e1c32f86d30db6107406487030f1e0a24193878306c20fe41f580970f6609fc18147b3809a00cc31082c90ad6095c3c9c14d03951c0e2f785d50e051e1e03580690e221c843c3878b136a149c2da85b10ad61ecc296879b09e61eaa3c3c2590baa0a5414987830f0e0fe42f189f90f351c0e36d8703083a16f40648229045a1e2c4a2879293d717bc237806b00d2019c1b183650c3a0b2c2d885270c0a27ac3904a0b806a013c025845708c21232504c5c30069280601a804f0096123c226849093fb164428e49f980d6019426984d907120dac3d549d5845208d24e3c157097926f62b487ae936f01ec11c490d927a0f6232ac3ff00f618364de85e2806b013c02580350f86123c248849708a2282c3df86290f7500d601a80310c1a11b4240846a8c1b19543d3860d046216fc4fc87bb11ff19243db46c98dae1bac358465b8daa1c9438246558f3e10dc24b8a09141619543dd879707e21b2448686350cb61f0a364c06700ca096413d80c50f05196e2ea806b00d2178c269864b138d1956306879f14161eec1f885d5141211bc21b806900ce00d401889fd0f0619543648481136e11ac2f18a010f1601ec47f83db01361b3c3c7865b064e1aa41b082cb05d6275411b4a0189a601ac034806705f20d941b082930c3a1e1c2d98a008d93013c02587c309221144506465587e201a403387110e26197c32a86d30d9227fc1ed878f00f61e2c13f896506ca1f0c17c8a0d8c521efa306c79f14161eec1f88a0908de10dc027804b006a00c43d3848f08da19343cb89fd0f0626dc30687110e26197c32a86d30d9227fc1ed878f00f625943c549b780d2019c12c826b136d18362ea806b00d2019c2f184d30c921edc2d985b50c3a18341b049fd87e21754035806700ca031405f825900ea0f6c36486550e26178c26989fc93ff17744ff4a09812e1e7c2378437141628243dd4a0b80d6019401a873b0f360e1c27b8373070128262ea83f114060faa47fc5d511fd281e1f58a0592f21c42501c6d30cbe1b1c1ec4a0189b61eda4ffc09b07d527f61c3879a93f71b1c2ee809b0cbe1b4c1f546f38de608da4fcc06b00d215ac2a085b093ef0fb41ec46f392f21a8232cc6590de612fa4fac6c707b9195e32b86cb07b527ce39386570de212fa4f8c91d097127be0c084d093db060426749eb8cbe1b6c20d49e9872a10d24f3c6ed097d24ae114892a93cb08b412249e384fe0d924f0c52f096d277e356872d0cfd27763d784e5125d276e2fd822d0b79276629484d5096d19a633480489257026c123472b845209121f0c06900ce09c413089b70f2d08c61f683e10e561e5c49582310f5d27561158792846316fc3dd85c70f5608c426984d50f6e24bc31a87c2925f01ac034892e8463171c3d585c90f3e172c3c585bf0f761754138806900ca178c38887130cbe195435686c90dde12f40a8815704621e1c4ea81a909de1e6a4eac04d006605b40ba817b03961e3c121830706120b043c9423184620f724e9c43907b124ae1f085bf0f761cac3cb860900d601a431a864b0f861edc3d785710b611cae1f085c90f3e171c3d585cb0f1616fc3dd83ed0f6601ac034804f009a1cac165860b0c120bac3c985fb045626e449587c30ba6273c13a87870c621edc2da85b109d2164a4e7c5e313971c444d9c65f0e0616f2333c667005d24ae2fd892b0c420c9c4e5878f0e06098432f8711139d24ae115806900ce274c38986550d4624ac18389b293a7274c19389cf04c21e3a4e9c06900ce0d8c12c89c18baa178a4dcc06b00d2134c26a89c0925708ac2fd806900ce1a8c35b87050566032449589b386c6096411b823500f6055c3c1829b0f0d24ae193861d0f1e10bc2eb892b0f451cae3d983e10b8e1eac2e4879f0b961e2c2df87bb00d2019c4dc830713660d944e9865f0e061cac4e585bf0f761f0c31886330f6e1e9c4ea89cd0f5d275e23784ae93ab16fc3dd85d300d601a403385b50b66181c2b184af08de186a4e9c25907da1b1c38889cf0f8618cc3d3879b13a310343948782939f01ac03483270f1e175c2f184d309aa271a4d9c5f30bf626cc3e149cd89ce1e6a4e5c321064e1e4c3c7822b0bae16f24dcc06900ce0d821f0c3e10f4e1efc4dc85c10c7e1eea4e4c395085926e61f087a70f7e01ac03480350066157c4dc87bb0bca16d432187b6937701ec1ed49b98f7e0f8431f87a6932314b425b472980f60f721f0c3e113561eea1f0c7bf07c226ea391c6550d920f721f0c723132217343cf83e100d6019c25787bf07da12043d1843f0e5226e24e3c7b7138b24bc3d747238e461e7c4e1c4010f351c8e1f0806b00ce12bc3d987bf0e4610fc3d18481137718a43e1472388de0fb439189b98f0626b6206879a8e4717542f689bb13721e2c38887130b9e197c32a87ab0da61b2437787230a5a0fac1ed84b90c0a026c03a81510c820b2c3c7879704fe08fa1f0c7b30f7e17b41f680350062)) (q (ReplayFast.packedGroup 6 0x2a396c77d00151c963b8800a8e3f1dec005471d8efe002a38ac77700151c3e3b5800a8e1b1d8c005470b8ebe002a384c77500151c163b9800a8dff1d8400546eb8ece002a35fc76f0015014e029800a80a3014400540198032002a00ac0150015015602a800a802f005c005402f8d7e00ba336c6ff0cd91a7e37f869e8ccb1bfc33246798e1e19e234dc71f0d351a4e38e86928d171c5434546dd8e4a1c1236dc7250db91ade39286b68d8b1cb436d41138d8a044a35dc6c50d751a1636286848dc31bac37046d78dd61b5a2dec70d0b791c1e38585bc8d171c1c2de466f8e1216f2089c68b022500be337802e8cd719ac017466d8cda00ba51cc5fb0835195613b8654946b0a2450843e184b20f82108c0630421083e031820e8263018409848f18bda23c2507c06b141d265e0098996932b004c4ca437180260dc2013c015004d0f3e03583ce87a701ac1e943d180d60f42047c00f011d024600780908127003c049422580d20892111c0690445239e31b88e68287019c0a14023802a008a012c015004905160338144814f005c0534189803206220c2c019030902a600b80a886db004c1b64095801e0252113c069044d05ae008816a828f019c0a3418b8032062a0c3c019030d0dce009837286df004c1b7437580260dd20b4c01102d1059e008816682cb00440b24a3380ce28e2518c39b0729268e00989a2945b0fe44ff498380820c12491c021018923f61c8842c8037006c3b6879f063a0c7c02e888111fa08844c184e90b660f0c43348fd80360c8444588850c6218ac44385bf11111c0625784a90282105a37ec13b06c91be61dc83b10b651a8e2d683b30b69007e1c8857d0a39006e00f801b0442221437c86a3110d1be626a863d10fe171c44446a380360884442801f09a60a742df85e91112190c43e840b10cd006e433801f09a6006c43f85c1110e22043b6879f0d46222c31886290c66248c44246a3803621fc2e0888711021db43cf86210b0a161c31186a300ba22142438a628037220400f84d30eda1e7c00d888709aa219c442894b145a222a00dc01b10cd1a8e2e088870eda1e7c31085790aee188c02e848710fa1a8c31f82eb11111b4e38086fc8d5b066c26746a58042031a351c35d053623f200dc29d00351a3e38a86a48d071c9437c467781e60d7a00dc5c114be006a338c1150585198609082c2803f007c43344a7879612ba18cc5430a8a010a18bc1bf058107d60ed81ca83e71214312413383ea07cc12140b1887621ea03bc4a70b6901262d683a50b6500ce08d8362803f28cc4128343031a1e743518259053a0a6c14988870fa2202c2eb82290066222c1fc809b0bc61c4438c872d0dd61ab43698683048a0c5c18c89ff08ea012433b86710dfe1c743478661003e02bc0588077026528b631486331247222443e82eb06c20f3451481391326248a515c13f06c100ce2eb83f90bc61c4439686d3006523f65208360806700cc31146a38d461f4447e85c1110e0fe451988250bba173c405825f0bc6026c11487110e5a1ab452a82468d471d2c0108a33104a23f42e7880b045213e42ee876d0f3e17044438a2d04c2178c38987250d4628c410a821b145628d409d8135008601741b48a37877e0e0a51ac35f14ae0b2c03a823694630d7451e81ae8d2b1c3c34a816e945b00843a588d5145a28d247eca31044208544428a37110e220447e876d0f3e188431185850c920174243887c946f088444285010bd216fc20588890c8621f2518ca33104a28dc3e8809b0bba0d741b182cb05ca04ac405822904be006c44383f90bc61c4c38887190e4a1cb437586a30d5a1a0c11a82471492054451d401b946620943e8835d05ca202c12f822906c604ac17382cb013617743cf874b0a0228c42f48a4f0816006c51c80b105921a0c52c86eb034e1ac45214a37948e088410a888514be221c5158a3714c7192443e4a618a52220a515ca5f110e1db43cf8a2b11fb23f44454a2d881a05040638a2d06bd297e2808a5d882217a2523c74b06ba0d8c1758141111221f4523863f110d291e2808a4694b71c74338804894b3052c0b44a57804202f252ac16d09f2133c4404a53829a0b02528c5630991293e11481af035a05440b68235128e091a526c09b0fa11bbe38987250dde12f2525c57d0991292600d80210fa2026c13580b0945b01b45164a47804206bc0d685c5029205a40f181d7058129162678a4382da091a520ca39058528fe0e382c0947b0b2c0a88234947705b40d24a39822a03cc0a24a378042050420680c4946b221c1f688d507f21f44010898894670a1c127817b110128c61f68867145f14042f44a2d85ca0ba40494a2b8c42188c1dc812500b928a61e685b292db11d41f548fd8c6218a4442888904420bac1ae455b85920b0407b88fc8a9f153c4b645598ab201042ad4a2782f6093a512c22d06220aca511c5dd0bb220da510c5dd103d287e2ec88be943b060412b4a1b8406072a50cc9190469285e23284670085285601f80410601284e1f783d894230c940518250941f0e941e74a0d845a282e18482428e0b1c142de495d80322572504c57906661882500c2170af216ca4fcc3390c45276e1158229103d19f63bd805c8cb717744ed865b13fd0276024809d0cee1bfc33e49eb845608d24f4c33104ad27163938604936b) (ReplayFast.packedGroup 6 0x1d7418885db1672000c000829d0dfe0a7c3858b05045a17043a887610d4223d44874b398bd22ce43ae800300022cfe315800a960b003c006825904be098439e8759081e2c1259ec76b0eba18b43a7476b8e86000c0008b3d167e2df43968b8106420ca4195805d0912121435f876b1705271634589c49707177400080030e5a1d142f8822d08de291c5bd875497032cf43104b6d96da1d225bfc64300152df63a18b3d167e177423780030002172c2e486210e1a1d2c1908329065608a43a2805d0912121452386bf0e9e1d542fe843916f71a2c5494b3f967a187a1a7c34f09592cf63a18b3f16792de639f822103512dde245842c968b121c3114b3f8006000459f871f0656188c0018001090e1d3c3248b450ead2cfe19580030002188c23784870916049408d874f167e1c2c2df85c50b861cb4386874b0ed62cca554c4d715512cfe007800d053e02f2585c07b16152cf659e800100062cfa59ec00300022cf25bac32116e70bac1604b7185ca0b025b7c1fd04492db6007800d0282103405f4b6b881a1d225b4c4810c452d9e2c3805c96cb24d447b4b63838a147a5b0c30f04852d7e2fc86dc96bb13645574b5b87e21d2a5acc6330e9d2d5e326874e96ab0c9c4a54aaf82ae2aba5a9c4ff0e912d26006801116912d461e68388969f121448f4b4d8c42188c2bc85771697121c02e4b49844206ba5a3c6290e592d162b88708832b1a6410681948de70fcc03d86f313fd2d0e2ee890e9683150428e4b3f8b0e1c2259ec05d0b0a1c2259dc3210c452ce60018001166f13943844b3589d61c22599c3ef13fe23ec54b4b31876a10ca597c5dd0136091435886d713fd2cb62058748965700fc01e855e965313ec1c44b278d6616f2592c3f300f61b3c1ee4b23879a0e1a590c3cd09652c7e04d87e2963b03e416341d9858607641644b1b85860b1c10081f495532aa424b4b198236050a58bc33105812c5633985fd10812c4e55484b6962317c4587c67310812c363d38007000a1c92585c2d9087e2ac20f8c24503e2091a584c43707b52c1e0038016960b05040634b038ad2132a580c3cb09652bfe23b889895fb087c2d84afb82820d7a57cc4d50fe92bde2e185c110fd2bd60ef822495e71a2c35c4af1828212b24d8c26f13612bbe26b849695db0b2c4f54557881621ca24bc157092d08462aa855680cf0504144835e80630844033806b006212ca575c07b15650846033806b0961065e0cc819703d60842574c07b07e60f72573c6a7122212f2572c3f111092b8e21e83d895c309d4136886095bf138426444bb82ae12ea56ec39b06dd05560aa84b895b71c9c3788a9c9593194c5644ad9845617ec4d94ad78bfa272a56ac27313612b4e569842c9583111c5604ad3824210ca047c0f500de023a568c713159f17dc53b4acd8d522b2e49e83dc951f08b4547478b8f160014003870c8163111405840d182160342564c11111c92b1e00386fe958b001c38f4ac3843e16d218ac157097d0c4e189831511c92b0603e83da957f1a2c3934abd886e284a55dc8150aca205a55cc87709d622f255bc14d03912ad64328309106d2ace4a6823895631b3c1ed4aaf93661bb425c4aad87d62aae36e86d480c7017c0318198955326cc3764aa7845626ca552c2370d5224f454b42d784560b5c551c07d046d2a8608d83608a73001400c44bb8a7212ea54fc959153b055c25d4a9b876a28c254cc56909912a5654a8a9682a709d41158152927701ec49d8a9787fa26ea16ac7ad0cd1054e16a815304692a564d986c695271b7c51c4407880e21e2548c4df09ee21ba547c31104892a3626f84c8951713742644a89862a0c4c3344a87887224364868706950b1a2c36f4a8384562a063458a7f8dbe106a53ec44307b129ee238880c94f321f4238887a94ef08ac36e4a7594ea09e413887e494eb1fac13a880694e729cc1348275100529ce3f282610fcd1d7e166875e94e317dc2fa883e94df29bc23a8477111929be4548471113529b6116824294d7229421d889694d30ec41c34a67838e156a532ca650fce09f43e44a6584d609a43e24a63905e14b44154a5f916a13644004a598406081c0a74a5582fe1342527c1c70632147a524c3190a39291e02d83b50a4a076c0e44a4389ce1322520c5f10bda211a51ec5ef0bda224a51dc30d062220823bec77d12a3231c29688b48eff0484071477d896e22d23bcc779118214b4457477b80aa014424747758be217ac4274769824a029a26dc7750ed1019626b84db1161009e03280268ef314ac29b88ac8eef20ac3b088028eeb0fd41fc87d48ee717bc2f8883e8ee308940f0876f83aa147a3b6c3f50e491dae35f843b0e491da645283f70fbd1d9e40783f510311d9601f80e28ec700642684165829605923b0c15712591d7e115826d02ae08d20edc51d03b614920b2c1d702c9002e3ab800a8eb71d2c3b1474d8e8e1d8239dc7430ebd1cb63ad872c8e4b1d3c392471f8eb21c7a38ec75d0e391c563aa87148e1f1d24387470d8e821c32385c73d0e151c263a987088e0b1d4438246ff8e7e1bfa375c7450dd51afe3a686be8e6f0c6c4a8405d8e76017200ac00d0029009e0068026804700340114025801a009200ec05f0039017639b805c800f001c02e4005800a0172005c77900151d8e3b6800a8ec31da4005475f8eca))) (q (q (ReplayFast.packedGroup 6 0x447746ff80621c4c49a83f113a11afe2b18510854b13bc267410980021dea056c1d70391017611686dc807303fc0a240378c621c72009c09907d60424056400f87d61ce4056400d850e0c6c51340038002006400b822904561cec4f486ea8003000c0008709006e1afc007875d0e92004c00687430c661d5c3a783cd09ce0e0a007c00f0006000402e80390e9e1bfc38f87430c9a1d5c5aa874c807300e401b405d806e017401cc6bf001e000c0008743054a1d5c01c874c80bb003c00180010e9e1bfc38f87430c9a01743ab874d05120a1c4c583270ed2188412b8579030d1bfe2df8036854b1d0c3ab86350c9a1d743a78b4f0e962d3202ec00300021934319874d00ba1d7201bc00300021cb401b87470c82191c3ac874f165a1d2400080030e5a00dc3a386470e9e19043ac86450eae004c0068b28806f0004001872d001e00dc3ae86290c5618b43ac87570e9e0a2c387806788161daa01bc00f00060004033800b0e861d6414585c5006d019e152874f001e00e61938b4c806f0a943a7800f064e00e401b800104a21bfc181835f00ce1d02152c00f064e0004001872d0c7e190c3ac875705162ce412782a504a12dae27e85e896c715fc5b14b678af618825adc11d014d2d66389895913b12d5e2ce84ae96a313a44af430b81322d42089c0cd0616044a5a8c47907d52ca61e68b28854b18843118125054900ee01d8186969704e41b1405d801e0c9c4c5805d024a094202ec00f064e262c1278621040e017201dc20700751d2e3a5800e969311dc1f54b45878a16aa551c12f01591bfe00783310c42093c31182070dfd275e2228a9692db0cc4310490788e20faa3a0c117014d0a9600182a50e8101761dc805c8eab17644b64753885a0ee428e47518c7a002a113c1fb044d1d2e19b833900b91d0e00780030002192c31886490e9a1d743a7898b064e1bfc2438621040e093c12b8289014d1d0610381868e7f04e4255473d864e188239cc12b13ad1bfe2428b4a88070fcc4ff400f801e1d042018747000600042e585c50e5a190438f4345887e0f6a007c4030e8e003c3a7800300020d14323872c868b0d1435fc5bf0eb10d162018747001e2d5a180c4e909950b760e282c8854b16145b3403b83fe147a007c03b0b7e003a008c1c5120d003e152875d00060004396800f0be217b42f786eb0e2a1afc240861f0c4616042c1833500b9003e201874705be00ec001800100221cf4207800f05421bfc3a185dd0452096c2e0875102ae0b6e4a68234854b000c00082a50e5a100c3178746854b16fc01dc0110e7a2dac01d42a385ba2a8a01dc22f0806004439e800f0546000c000871f0e8e192c3ab87490026003427f8b50801f003c00680010186031c08b80a88023100c3a182290006000416d871f0bae1ce43a78011086e08bc3a38039006e000c000864b0c6a19043ab875d0e5a00ec1808b4f1412017419a8b448077000c000803b0c1e1afc2e485410e961d5403d83ff0bf21c8a008c00300020b6c38f87430bae08bc20180ab054a08a43a3825b001a00443a9874b00f60ffc32a83db09a61b1c36888f50cba08dc11c8345048605b40c881ab0e7d00ee24084510076183c30f85410aee2722564c30505852a9610186208ea7000c00082db0e3e100c3a385c90c821cb239cc00300020b6c38f84030c9a1d1a16dc7430452100c3a3825b000600043a9874f05b61cb434085c30eb51a0616f807b088a2a9216dc7530e9e000c00082db16a519fe327800a85b71d0c04d83f70bba100c3a3812f0452096c39c807b015a1a0433f893512b623d44bc89bb046e09140f883eb0886111c16d8ac88d9f01ec1f986cf13751d4e3a1809b0452100c3a3825b000600042df85c30e5a1d2c16f807b07e62cb4379823708de1aa449e8953137602b421b812b0959100e001800108061d643a98b80968f0fcc4dd847713f5277e05789df048d1dae27d85e88ea7000c00084030eb21dac3ae87530e1e13ac009800d0c5a18ac3a7875708162d4259cc4fd16912b2e0c284ca8e8b061426844038ed61d74000800308061d042e58b4688071d0c3b5875d000600042018b470006000437f87450b8e1d423a2c62904c2176c00080030e5a055c26c87450dde178a3a2c5c916b51c3638982290db9100e59c87430452100c3b5875d0bb6000c000872d05d61c3438586310eae17243a58745159611445ac4acb80f60ffc30785410eaa17cc39147458e9601ec1ff800300021afc2fa872395961c1a35ec0c905850b8e171866d0d791c363b5875d05362d6420182eb001e0034000814106be02f418f80a888071d0c3b5874508062e0c391873d0eba000c000871f0e5a18cc3a785f7045a176c59380030002172c3868261062208b42ed8245012e2db25a9c5c90eb51c8e00180010e3e1cb43ae826b000600042e5870d062208b42ed85c70b921d443a583ff00f618c43ab8b5304861c8c3574b53801a00440b68b530472256c38985e309a613645bc4b5382da003400881570e7e08845a981a8970700040018403170316fc3964b7d8dba1abc4874b3d88ee2cba201c7450ed61d0c59e84030e822ce42e2875896731dac314875c88071d74001800108062c16314871e88072c1416c875d062208b42ed800300022ce4201840f0e961c2c04d807b048a251e4a382369673) (ReplayFast.packedGroup 6 0x38a5ccc8490a6e210a5cbc07101c52e560188005000102c6058887d087e22325c9c5bf11792e461d7839907a52e3e0bb824e954701ec1378aa2860b04041824b8d851e0b240a68186971704943404b89866e2d6a5b0c5810c3d2d6e2c18620969308242c6400f8452026c03d83f304be2d0c35786b1126a254c36b83db086e003a4a3c94716852c2e0188007000a1cb2566c385070e0e841b940e9849a03a24f2c021035d26d601081ac8d03081c331c03113c903a631085dd105a170c44085c51026198c07485b90c4626d445c85790a72121c092889f04a20a4414587d90d02216a4dac0e90cc6177441686230c86227c2438539040e093c14586a6809b098c02646f384521bca2c5c25f136916262c4805b0b1501362ec804c956f08ac58546f384be1bca523c5db16c126d62ee89b48d0309bc34044bb89ae12ea512c3b9148d285e2ba8a1693d317645a449278bee28923c7c1ff156d02b60a580ac8cc70934331874d8772188a331c621049b03a42ee824d105a0ce4193833710b614e4331861f090a191c44f46a78c8a216a331c339066e14e4193885b0aee16de32288b88a7300c400380050e11093607485dd049a14e42c285870ae21e3c41889e90c8a208229dc6d311e114e612685dd09920aa62758822849b03a419c8327066e14e4154824c8a7300c419b83390b0a0664002895d0bce000412944978c8a2212154c645099213942758872849b06542c284c909d621420cac031000e00143a640e98bba17545c180e9032a16fc45e824d006216fc2e2881b0b8622242e088b304a2093c513818303021ffc31085850af615c429c88c51196028c29484d7134e1f82126c33910ee13ac26481998b0a2574267419581d217542ee8b831176233c2e385cb1162206443a819910c209341838331109606543cd88c905520a943fe42a9859a22c42dc85b702ae1d7c03286a70d42244435a849709720ac44618527036215ec28f41958baa0cc4425833910c222ec0b6895d170216140ab8ae10ebe132452186a709a60654464424d8baa17745c180e91176233c0cc88610b9620642e3824f17022b84493420d80e22d6a0ccc031137e0c9c4c58251049e188409281810b0a14e2074c5d50bba2e0c56688cf10ea17542e588190b8e22c445d87b904b216e42db8b8902ae0aa4055828910c22e2c1838331049a212c3cd82cd0ebe232435386a112b6019410689110d321ad43608347097212ec0cc82b301d214ec3314b8b8baa171c2e58819124e22ea4d2c57b09a1249e45881570b7216dc3108b670ac615c446188c900ca125c37686f50dee197449382350ebe06c416582c110950aa60c685cb1032172444385c711620aa43ef8327134a2d9c5aa86a7118623244888065092d2e262ea88bb0ffa2e041524b8780620014003874a959b17542ee8b830b82170c2df8285051e0a44459888910361ffc3f083f3134a01ec5664b85824a095a5c1c8350b7e20ca5c0c7fd02f622ea4aec03112b92796003853893bb22241f088d293ab1a1436849c3888a24ea4dec71312b627aa4dcc27f064e093a4d6c31114d91f0e12d89d48f6f0cc412747ab80f6097c11b4763861e1dea018c0310ec61f0c4ee87ab0f6d24be12e8157153a24cc4f548ff87ea241a3ddc14b02cd1e9e0e3851e80631eec01887a7125e23fa4d5c173049d260618489e4811b0a5c204808d0d4924be3b1892f0f85243e2b587bf86421882123c229048d1ebe4ac84b88f5700c43d386490c861eec2df87be8f3f0c9c4cd479b8ae226023b1c0310f4e1d8c31987ba8ec700c43d385bf0c5a1efa331c6530cc600723aac16b029d0f861f78754821f06bc0d6804b829205a2018c04b0f3e270c0184069821e0faa025c04b135a00c2025c3d500961efc034803113561eec20b863d0c521edc3e187af09ce15c4514423184c601ec16f8229128e0132035c287144d013e21f83d8809b0c3c487404b80961f0c4d587bb00d600c411885410c621eda025c9ab0f7600c41f6804d0096013c2ea85c90b8e172c3cf87ab0f161d8c1f046ff89c62382035c06b0b7e1eea035c6ff0f8601a403586310f6e16c401889bd04611bfe01883ed009a012c02785c90b8e172c2ea879f0f561e2c4dc83e187c2178c37f879a833b1344264819d0a152de612b819d04a12db607082c6969b14b425c49cd81c210ca497c7af139a24ba59cc6d513fd26ae4d5803080db031c062806d01512cc611085ac965b0bf439c49058a521442177c1c70a450bb617682ef008511ce239841e8a2f145c0f289050ab526ee1f989ba965308241a080590b1d2c1e1d581050085299e07980e4949f1bc425e4a49879a10042544a1789d2282e0bc84ca93d30cac3108623090e20a441685710c8620c24e8c32b0c4526fe2c383290c411e3e3c78007000a1cea4ccc2210b69255e49f88630c6a234a49fc6290c822192477c863109a282c41a478789ce2a623c1cb31085d1c2e3c18007000a1c2a3bdc22904b6090a3b1c787137d1d762bd84c88003000458342118002084229cc0010a711d660008a4e8eaf000453340538002014a3a7c001149101460008050802f000400b40558002015200cc00100311d2e00087628a9f00042a747498002285a2adc0010ab50c6600083188e8f00044cc47438002255a3a0c001127d010e00080428e73)) (q (ReplayFast.packedGroup 6 0x1322630c021081a031a62fc57b0c4d31760b0823e98b710e454b4c598af2188262bc4ef18a13156242861e98a708540d24c518b0a1332627c0a304a90c062b88300989b1a042674c4b850e3082624c31b0585311e0bd84e9099d31163a0860e988718f44664c4183f616c261fc0050e3930f61dc81270412001a61dc32512ba09fc1918b9504a530e62bf857d172930de2b98575172930d6432864b119930ce2d985ab03c2088a618c5710c4930be1408a26985b03f40a14c2b8c9a0652614cb0d000a001c5f0c64900152e3e32088bc83e7060c331858503e50bde17b814495470a045c741ed8b0a161c5ca41cd89062f820adc1ed039a056a223c29b02820302221cb33013626dc3798445088e110c551815905c5309e2b38a5a933313a44cc4c2586561882611ca090c4215dc5ca4c2182f6094a60fc2f705ea010a348c42f085a03641c7804282b705bc348815a983b076c3c7431785e20c5a60dcc1b0f9a09943e44c1b84f609ac4104b1989662c642544c198bf617e441f4c1780460e020e1c1c3000d30561a5861d095d304e17482e70085304617982f10085303e2c284d0981b0c6c1274c0b8c42188c10183b9000930262b6856f0009301e45584d90fed301645984d90ffd2cb64528439112d00c60188b2c960f00c4583400180620002108c03104211d6601887588eaf00c43ab474f80621d3a003c031000d001601880048a9f00c42a7474980621d222adc0310ab50c6601883188e8f00c43a3474380621d0a3a0c0310e81008e0188022804b00c401240438062010a39cc0310e71300e60088b30b7e22c2600c5c70b82233a5ffcba51032173c4584bfd89ce15cc26644598cc6133222ac03108b211540214bfb83c605a2562c031158919f60188489091619f25fcc6210d02095a5fbc4ad09620e8c1e842ed80620bb25fac03109d60e0c1bf841100452fce01887390a3d2b1e0188ac697e32fc431e863f11452fc6452864311912fbe31e864110bd1986093866097db081c0c24beb80120dcc020816888c700c422f846300852fa622a843297cf2f9c46985ef11352f9e2f585f511312f96324884a8393148c28e820303911bae0188007000a1baa4abc957119d2f8e41c863510952dae14e8b6a97c300c41c7804308a603542174bdf8b0e189a5cbc11d172d2f6e314881a9787049c5d94bb789ba132a5d9c11f085d2eae07984ae9753257426849b589fe26d256bc26b1005284e21c8a128d231a4c348410d828212c2067c4210836043406745d7974a20645ea881d0bae206c320863d0c7e201c40b880f17560cac1948b4f0f15175e5ea881d0bae187c5e18bb317aa20742eb861f04122e9440c864b1751175e5d98bd5103a2e9440c81270c3a2f7c40185d717b62b5c40b864b0c92201c5db880e97b7134c264881295af2e9440c8bd5103a2ecc5ef88030b92202c09385c710222b5c1908329100a1e2c116848907e220345ed85fd0a4e2c4a56bcba510322f5440e8bb317be200c2e4880b024e201c46c864d101e2d3c240878b101a28241f888050bc608b456b4bdf824e0c9c19b88070f161934242880e97672f5440e8ba5103218845d9880f0c922f0e5e1881697bb13fc2da4bb397aa207431086231766204a503c24f04ae096404b8a070bc52eae5ea881d0c462eac3104bdb97aa20745d28819064e0cac1908329100620143c585d7045a15dc48f8489076220342d885ab0bfa08842698bd994e6273a5eacba5103218a431886330c6a206c40b880f0ba6201a5e8c21f06c9174e40980310b8e20445d288190ba62f442ba85690ae620543c585f302722f5410f82210b3e16843a487e50c1e12bc25984d905d60d4c5e383ed100a200c5398bd78bc608b44e54bd597a215d42b9878b0272202427383cd0b6a1824303836117a7049c2574bd18992139c404497d92fa178a5e7c0310b5a16ac10f83cb0e921d043074bcd824601ca5e5c387034700c40d1802297930a2c5e3c125024e09425e2c1d504452eee018849f027e0c642d84bb582ee266a5d2c5c5174a2eec40b8bb5178715c44094bc182ea06aa5d2c5c5103a17142df881b174a18b44074bbf86222ef636e872f0c352eee2e28ba5101e17142df864310352ed62e28bb510252ede19484850f152ed62e284c909d6202228bc031071e036407080430a2e014a5d9c3b9090e161c3c54bab8772121c2bc878a974b17142df881b174a20245d58bb707721e2c5da8812975b00c4205862f0c56201c40b84fb079a2eb25d5c0310816121c5d9881d0c5e18ac403881709f60f343b5829f17552ede2e28ba5176e204a5dcc031081618bc3158807102e13ec3b58a29053e0a7410c802314d21e2a5dbc5c50b7e206c26484d109ca205c315881d090a121c4ae8620976b15d42c388170c5620725d9c487024e046c40e862f0c56201c40b829d129d2e962e285bf10362e9440e862f0c56201c40b8baf10112ec64ac8935096e18041ec4baf806213ec1e6840b175b1dac14f829d1757008c1c34ba789f62e9a5d2c5c50b7e206c311861f049a08245d288170c8a2ea6403832b0f1616144094ba788160dfa5d2c2090ac617142df881b0b8220444bd8577102a1e2c2f68335067220144018ba3845a14ec3374ba1900a08b44014b9f873a0e525cec84302ae1fa23bbc7770fcd2e6e21a842d01f2) (ReplayFast.packedGroup 6 0x29a001ca410576062418384d318d2032408f833d0912187424083bb11f200143758b0b0e2a1c1429684b70dda1ad42e885d7000625d247cc1fb1925237e64884c390be191c45143bb86ee0e841e7433d885a23e451842bb93460cf41dd82bb0c1d0eee1dd833d134632fc0c488df1322130c6788b348e8b13b43a24cf186e213ac45f85ed117a11fc3158ce9800a002a59ac917166a0dc2261c189067a0eec261899191be268c65f89911976339661f800519732c2c582c6291589264648b872d160a1c7246fc9a3197e0c844758195000a2c2c1b88641158a2366275853887770cf44d1818908660384029437586ea20cc12d886086eb236446f433d934632fc0d0818906ea264465c833d07760dc43b2837919d210b41dc8ce519df16fc473cceb11ce2324676c633114533ae46688a90c922342672c5b10692183a65cc9a3197e23ac4d4c765086526464d18cbf09a626441dd83710eca10b423f8cbb09f617b24c8c9a311d61d9465c8431000a2c2c240875b161a1c5438283ef088a26a44c84765800a1d941b94cc79976001461f8b0516150dd60d089a300b6015c216837106f20dd46638ce5091e33a6307834b0965339664b837499bb33742fb85f3108d337642785fb118d336645a88c7119a27644684ccd8baa17644684cc78652325e30785cb142a0dca1bac057134610cc1b8842d0412134c1ba8a4119ba33641918c4309d6140466688bf0bda17145dc884d1166231446588350ffe206c1168aa8977318ac6638bb89887325c62188d10c562322667c06f199d33664d18433085a33741b8895709d6336266eca4106e20c1c19b8329090232142758cdd19bf232c431864f114d337664380c9174a21144ed8af312e92906520884d0bf62312655c62b10f117b66548caa898713ec1b84375841207ec2d881a186ee0e841ba418983122f0c00381a10bda130c66e45ed834206242f68bc3000e0ccc2e4831d03f6082466f8ce519af33a466b88d299d3327c673c8cd0c8a2192672c4fb0b62338e1d0836e99bf06842f685c903122f0c0038333063a255a0d0c1891786001c100895d0342130c0a74c438c52310a0d0ccd30bda170c2f68057040a08040a7800919be07ec63480e301ee03cc01e85c90ba205ac0d0836512ad33563bc8cd5116533862ed882299bf334c0c481fb0412015c2f68009146231a421680e3090200fc2e4836f06ee324e2d885c3190917b60c48c930bda130c58c8cdd000e037c093843114620e3c0e3836d0a3e1384279859099bb081466dc1c1029d2c661998335000d17b6649818906e6268c1b8803f00820e841bc837b085a049c003895d03820c7419985ed1632140427d8cd90b961d5266cc8bf193e335e465863910c5327e3158c9e99ab231429488ca9633049c003832d06660c740e0895d0012255c2e58093029e05ac0d0848f0152030c58c42bb857610ca2f6c1c109d613bc0a7816b0b96255a2f5c5ed0bd5324e2608c9299a70824100851e99a312046424c9386e6268c01f8c928bd717ac4694ccd917e176c4164cc187e2222a649cc93197f049c08f84309927002465f478386720cdc0034189831233046498ccd06f20ddc02c80090f06038c07985c90b8632ec2558cb2999f03d40714ccd898201640c4800906de00fc0718782997b32f445f4ccb901e18b440e4cc9845625d2663c8c1109222bc46587fb106214b4497c2d9125d33062608cc081f7030c06280fb0125331644288170e521f72661c5d5117533060c48059134600241b9803f197f038c2194cb9891210c21ddc9a3086506262608189077632e427d836f073623ac21684e508fe13ec2e488bd10f232f6316889e997306242e483bb196e32e465dc47f196517ae2f585f3118932e61dd81890f0632dc06c842d07160edc1d780430b922bf44abc93f12ad1df648e877c996f122448f41898776062427d84f106e1062626083bb06e6268c1b880410742139c27f805b086610b415f847f09120ee40c4814f02d632d62e58cb3996632c665888cf0c66229a659c8a911a218fc469418983120c6c64c4cb18c5218b44524c99844616c21ddcc990b860eea657c8d308ea229a656c8cd08ea228a1ddcc9915220eea653c8bf0c6e227a1ddcc9919260dcc4d1837100820e842758501194e0eea655c8cb11a618dc4534ca788fe10cc15f8ca702d6172c65488bc994f016c6534ca9994a233431688a2994f053c0c4831b0b7e22f464f8ca591ce190c4544c9f919a18bc42f45ed8bd617b44634c99898232621ddc2ef0b120eea64cc783193e0e2c21583af06de0de42548c99194717246424ca188ea229264fcc990b9210b423f8c84993b22a41fa88d09933268c216843308fe0aec64c4c9b8b96321264cc60f1909325e46588d30c62233a64ac88b110a18c44434c93891223e42164c918c8a190c42b4c8f991a1f441fb887c991b0fbc1f987d4991722e4644c643113d321e2ee882c990b2fc446588cf0c92229a641c5d50bba20ca640c5c918ff13041b94c7d934a14e263dc043071e1d3a63cc11d00e202a263bc8bd087e224263ac03f00820c0a639c3ff07b130fe0038c3e98e30e841d384b298df0854636c32306c531ae11084e9035931a63c18a310865319e2d885ab03ee075427a8222927f24fc430862f11a131960ae8bc0930f0f344c34c6389d2)))) (q (q (q (ReplayFast.packedGroup 6 0x352469487651a7e2b4a3b2c7651a9217246948373134600fc020843301c600240e447659a9234a42ff877f0006134c6a08beb090211fc66e8a31199a10cc2e48371034232543b283790a0a172c00089db0bae12cc64b81410dba1c4c6728d5307e2178a3b2c0c9199a17fc269837306e2068464a8765007e0de42778b970b9634f42eb860f0966325c1658141198a33964258b8319ca2342662cccd14e60fc42f1871312b234d466c4beb9a9234a46a0877f0006134c6a685030a0a0dec2e48373134600fc21988e701c6172423785ff091234ac66185cb00022fac2eb860f192e18841658215040e069412c829b03122e0c6a88886831323542f1871312b224d466286490311354637987de9a9b35343bf88e69a9b35246948d41091228c421985c90eca26fc64b4d498efe35246a88d4d1885355628e82030a45354e13082770f913536693848111da34cc216842f06f20ddc1c784ab022a03cc6958d4d008535463bf8c849a9f222440d87290fc135362c181bb8376147a6a5cc850902310a6a4c3e31a9100060008177049e095c146833c9a931dfc0018c4319a333446a3c627135210b269cc3f1110130262c3862093530edc518477f9a7234a44d485c906e6268c01f842d08662b4c28e8c090efd351641c830f103d350e2b5862097ab04e45904ba195ba14242b4851c93b7276c5d049a99352000c2698d391a5235042378d4306f20ddc27384ff198617241b989a3007e10cc5cb80c917aa12cc3078c9702820d5c2e582cb06aa16c41288563117e174c6a2884b106633961888ce49a8b33745398d350e261cbc42285e30c360fc418888249a6b25644ad86b71a6a27ac493882b02ae1f9a5eacd391a5235046a185c909ce26a466184ff0006134c6a288bf11aa172c45d8a730bc61c4c4ac863317aa22744e387f29a8b34a42e489a308660dcc01f877f001204845cb848f00b6061c12b4d439a7217241b84d41885a34fe2e489a29a7326a469c84e7117e264445d4d39935234e443c4d2f8aea34ba69ec18304ad000600280010cc6095a69dc84d062220d269cc8770c5221d269bc37906ee12a269ac843173a12f2699cadd06de0e9c2164b7782ae206a4d4c00316ee34a42e4862318b2268c2458489135134a622b899496ef2ddc1bc83771a52000c68c86231a5a34c62bc8d2f843216c2696c48909163242695c00501c534a624084a91a4f11344ca4d258e7a15e43408b9504ad2fa62408d1896ef000c4a58add06de0dc4284803f07420e9c5f488eb16ee038c0028579042e16c2691c8b90aca22da4b8c97100a9348627884fb06dd347e465864b10c5347641582611021346668c88a7119e19344314d1b903620d42c587e09a33346443086471149346631f8d178c82215a68ac4c11329344e3268b0c9a232b14687cb0d0c7e2c2a686cd0d1a1e228c31c88569a1f18dc31d885e9a1b22a4466864f10c9342e31a863110bd34262298042985700145868c2b15890afe02c82be9a0f026c3e540038982000a682c8a51192193c430497d92fa0f62681cd0319732fbc65c4d0390c6233c32588ca99cb221c4198819001e1f7a65fc3f907e21f4265cc8c90c8a218263ecb7f16150f8e1f189949883115c2268c8497670b641698806960b082462049d98b22229c31d88628b2318bc316885689ef115c1b6c44d19650afe02d834080070afc1f1800286d70fd445342bf932a000a0c4c8a113b22272001c4c1057e17240018bc306d60db46818cff031213dc02a88d9198d13de5e18cff0e1d000e5e1836d1a06000c2448d0686db0afc5e1836b0006062448b8691085a06fc56e85c909ee147c38e805300aa2c2c1b68b0489ef0624001836b122e014c02a8bc3003231f215fc36b0006268c29182bf08650db627d84eb0b210dae65f836d03120dac5e1800319a613dc51288fd800a1c3a27bccd311fa1c3a1b6c003197e334c0c48bb3024e2894002836d09ee13cc0058cb90b8e2c2a65cc127000a18f45624bb3800632fc669818906da13dc2798bb311fa171c65c48fd91fa001265cc72d0ea21c7a1b6ccb91a0a0db265fc003197e17246818003197e2f0c68485c31a1610b41c88ce49a17340c0c48003197e2f0c68485c3198d34266818003178623b4683c95d18f9340e6698002997f268c65f8d030ea6268c4d44d0580820722681c2090a39000e26080029a03273438448f9922e23e42164cff800a0ed44e64cfd89be33e267dc8bf0c5622e267cc8bf117218ac45e4cf784c2208a67ac875117a33ce314887899e3163c5c34ce387e2219a55dcabb103932e61cd836c9927212c40c822b056532465858b0d0c7e19f215dc22b059a0aca084c05b0675000e0c482bb1786000c63480e10b9223e42168c91063a0c842e1810908fe32e461f4c918576000c0c48c6901c223e421685c9178632446498053067d324e216833311d6120458581950c8e1c92648c32d0662042423f8c3f161618bc0ca48f980aa28c2001c2bb0b920aec00188f90b86310a5cecb9d10092cd6318884891f3000c5e188f9068208240fd85b106ee338a4c8c629117925d641b8261103923e64c888f900060aec5e183230b8625d423f8ce492eb0aec4c88a4912e9264600182bb0b8632ca4bacadd085923e60018cd7000623e427d84e5117a21e4317885a91f3000c4ab433d80e2) (ReplayFast.packedGroup 6 0x191c432420b83822344464863910c107066858c34833f05f446888610c7622920bec17d0c6a18cc42b417d91521934432414b9016055c3f7409390660c3c430403787620ee42d84001800600042df8037085a0e6c69086230bda34dc2608adc806f1cfc00085bf0296000c01b8a9b139a2b4c0be8b690912024c00381c11412067c1604189902e228c442843110622ccc3ee40938e5a1c94321809282fb1cfc00085bf006e2a6c56989cd0296000c26985eb05de35bc1b88cd70bda162423f8007143e07041608c1319fa33540c4850706f231c41ab820b02fa22f445f8bad0c5622bc41882291625062610a818886f721cc655887686e30dc40004377997a22f2177c72d0e3a18ac049cb37001500de001873f05de00dc5b480930c421c94396856b16fd00de001873f05de00041b8803706ee27343968b3f0e390dc627884fb1ad9067e2608d6f14b2170c0f183710a0205aa01bc73f0342130400085c31345000639f8003000200dc0cf837b0d2235a41738d0286f7352c2e383ba833f183c5dc8c42806f000439f800306f6067c3488d6905ce00dc4ab419f80061cfc000837b033e0eee0d0839b134617246098be912ad067e001873f00020dec2e3819f0342255c1cd8c1286f728fc307837b122e1c7c3968629006e1c721bdca3f06ee2734569871f0e5a014c31f8cc709021c921bbc42b05850bbe177842b0825068621982bd0a45067e3a9873f0ad6120428f83bb037e31ec1748c668127122c070801119fd00de2b5862680031cfc0a584c111f2024c0cf8a9b15a6000430782f105d617241b881a109fe05ac672805b07723262000c73f033e2a6c21980d915a6024c01b800111f213040a580031966255c23f80070382086416082e700860e842d886810eaa13fc67a419f80021304699842d1a6e0e6c6408cb2831305c4105414f9156051e29688b68127000439f88f9098200dc00185050a0616241bb8c430c1e0bc417585c9174234344d18d5108fe10cc00382bd02e2082c0cf814e800323e439f8d4101be000404984891412001a049c0031a8d000639f8d4101b2037c47c8009098200dc0a5800309a61414281837906f6330c6a384890902001c0e082c119a20bc45ba8043028e0d9c049800118f202fc2eb8375031234125d0c42d085e0e6c06c804291f300dc39f88f91536340201bc73f000631a400f8b6309822e8401b81c7000e037c1644ba189ce13a45d0403798d232ec260873f19b600dc69f89cc9ad310b41cd8c8099b731a46218cbb80062d9a634c4c118d2139c1b885c909821cfc63484e71a662b74569814b09d20dc44e680031296336c1b7804102d632ec0bf4d498a5a21b266dc0530b92331a634c73f0006336c63480df01c235246b44d6b877213426b4c5c9188535266a384891a92001c2c3877e9a9312046a44cdb89821cfc0a5800306e60dc44d1804109de2734569842d02d635a401b817f08fe0ee464284d114a60bac686417f99b605fc00340378e3e00dc0054d69890212246a48cdb098e1dfa6b3c1bd029d3596379873a9a931c945f0871e9a2b08a44188aef0fcd329e65388b894b3188c310848914b216325bbcb770ffd2ee65b48c84953f2a7c38948eb84522aa23b2c05300aa014467844319aca2212209c1c70591052e2e8814a86b32164296885c8297345400185cb02960de41b8835909be13742098b6918850d660a5837910dd052e2e284c106e20d6427385cb190a13041ac837300821cfc2e581a100061d944e688eb1772255c17282c10296014c0e5414b85ca0b042188a530296352466d48eb80060dc427385cb16ce310a1acc35911d632d2672c00719b629640fc85b091d7000c39f87650b9627341ac870911d6339400381c105820b9468c435989820dcc020873f0b9606841b880031ace13fc5dc835902ce052c16082e512ad0d6639f80030eca172c4e684c106e6359c1b881a1177235a401f8d6b16420b940a08d370582024423f823f06b216c410185929ad72ee44ab4d6985de1c226b3c4c10b9606845dc8c428863037c241843099b7336c0034bb9890212a23b2c4c113451cfe3b285bf0e7d2e5e316886a8e7f1d942e1873e93fb060c127473f9ad2359c3b2837109f617b46b587651ad20dc4275850109f60de41b9803f134606844ca8d670006134c6b8873f1a6e2e5c45f89fd0b122ee445e4b9785162e5a6b8c7651ad20dc427d8d6719ad2e5e1288b97086535ae2e2876493fb35543a989fc9acf35ac6b34d6f89be13ac6b6c5c306e135ae2df87649acf1d942e18d66925f14dc4974d6995221d926b3c0030eca2da4260837306e200fc02084fb0a02359c2e286230c4231d42458b6f06ba0d8414f81449acf2da466fc8df19bd3596465844511450fa61f483d89ac718fc45e4c979766325c4024d1f81462e525f7cbef1a3d358613c885a8ecb13043b24d5f87f21f3a47ec00711f935763318b9504a9356e0388016956b2ad44274d5989e621ba6abc84d1082111441e4ca1994223426a8c4831aa210c2633cc670a3d354608a84ae8ea70e443a94d4d8722352623f842c8e7f120c39f4d41885e10cc2448a309a6b27fc3ec472990fa203c39487d4997f32fc44383f30fbd33962458cc58006188a64bc2df107119de07b8676992b0d741b0829b14652fae11688328eff2e1c52a874a8ecb)) (q (ReplayFast.packedGroup 6 0x6846454d418a0221ba69fc8bd034233ea07dcb95000a03ea699c0050e0934ae3908604982f305c3f04d2987561582690c88b0d9e1f8a634c00719d12eb643e8643110914260028bac8a0709cc5924373829200620d0c00109f621ba000c001034214244bd875106e6140a3a8c97b0ea22324452864f10c2187c311858119b51d464bd8be90a0e187c31185830b0218361958c288a1322ec2848cf68b370ca41958c69000e00143a84509834225ec000450587e2183224ec56b093a14e20d0c5090b3606842e385049a23210432688388b371424000859b09fe22ec5a48cff9172308e324889e97d3192c32688a28a0f141c42b4bd990921924420459b8a120684281c5c70a05068645d80010a1206842cd899b913e1eee326885a8b37247c4cd41a18342166a284c8bb0f7614246118d088a131eec5f485cd0a112f5e41a863f10511eee00088bb19fe1eec5f485d51482134c42287f7110220b413483f117ad1eee3dd864117b134364268d0b8c7e2102684cd63113d2fa65f48cfe97b3262c5ec8623196e0ce40ca4d018796307a67fccf7117533f6424863d109933de45c8cf58c7a22f2676c25d1031339635c82b299b70ca4195837099a30edc1ca4b498c3e114421683b71692188a084c05902110dce22883730c3e16042c18bbb085d333e1848b42998f175436e4cc590be0b3440b4cbd80b2015c2c64cbb8722076a50cc2091431308e22686ab1a6e0dcc08a8c228dcb188c10486e496f335740518b789957046409180c499030a4c0ae823e98d30ca41958b0a98a7086c1ad4c23889a1aac2008ccf07c9305e44489bb103530562bc83290c492f6619b8622977704540798d2a97570e7421a4b9f885e2e7c21a48f98be223e25b6c54119a5068624081a108a21d0430f862307963052550c32918b1286619585389337188c30f832b1335285613a8760940f0fc444449c98662308c5fc459b88a2166a4cdc5790a71166e65b861f0b36183c2e58a1513911eee65b87ba93230cdc31047bb8c3e188c2bc86e586722c2a2f1c13f095d169614d83628b470ccc3ab805289e332dc29c449d8656122c3124131891614e2000c001117d041e08381308003000445d844b8c6222e2213c80504ee1f2a1c5c1bf16d90db6130883086ab216c138881282e305c4629402f805e1b942254001800222fa19ec2eb063a32541614001800222ea100c12715410686228860f0b4606843a141a584020b0a0d0c451175610ba0a5c2190ade2eea000c0010b922642000c6330002227a09ec54106da0cf4307843315a606846aa82fd1a5500064c8813d18d213c466184d30b9611fc2418c990bae109c2d282cb05d61d0430483cb0f76000428488fd04422c142d886811336276c0a5814106aa00946a981a502a228642f1414b84422c041b1829b082d00063dd83cb00020b2c241847f08de13c466184d309fe12741c5887f0fde20f40a5827513d624642f1438b960210343dd83cb1986134c60b85b107160d8c3408a0717b1305e165821906920d4c00280070e1635746b2449d893a050460b47bb87da32fc0a08b008b4b31a44c88c99027a172c278860f0b4a168c3a1813f09660d941b087bb17b2142462f841697b313fc20682a68f77120c23f83230a71109e3dd8541188904f6319813d113d0cf62a0838f188904f64c88c6919863264653833d027a183c3a083cb0e010cf66538c81085e172c26984ff079a0dcc21384a9028204e42a883ed0c1e0cf417583550696337412889db17b1329e2a982fb0c1d326631a885a827b168c09e874299031eec2a080430c1e03dc217438b879600041d685b1160a0e2c2c94c7f98260c741b04c7b80120242634c6331322114444f4c67908208ac4074ba198262e823ddc3cb0f7504f61b784a9095e04f420b4c5f853630d60a08364979b11545e6800497d313fc4374bb9865e0cb41b84bad800e1c12563c005158d2e8616182c101b22dfa587c5f7161d1eee2a180010f75109e021813f084d2dfe0df80428f77150c1c7844f0759075e0eb87ba96eb05044c34b3f85d6183a59bc40d15bb04540798142958b11345244a9b82ae2d3252ccc3b04a128ee1e58042943f09e413d87c489e3171c27849d98142005a4d4c22b1025268e67b8808932f202c130882491f30b6411582b08eab09d413e87c688fb11f430d473f904609a43f6471f8fd209a440f409381262342379c5770b6113de197832d000d13c66ac8c4289830964127445581c2245c0ec82c3086a11541b78105073a11b2213c36f06e50df61738a531acd0dce257837d09590dc60028ac486df113c684436d872215b428e4003863a0dc2000c001074e1bcc1b7800109e2000c379842706da317c31389a90b0a2f7c00084c10e7e0e9c32f8d27086a037c688436d80020db422b83a709ee0dca1b6c71f06da000238fc75509ef000427b86f309c21c7a3aac99500011bce00083a70de631fa3a9c86105be2062392ca3b15691c7e4cb80008e3b12941b046f3884e3314000844d194e1bcc38e8003084e188a38ec4f700010dbe26f84eb06dd1bce00083a71a4118ee43383fb10d516263188cec8a0f192442f44278002000c213873e89e313046944427874e31fc21381d908a910c644e8643115d0eee44288310de61f721bcc2c103ee0d721b8c21906c10bbe4ec88d31152) (ReplayFast.packedGroup 6 0x304c1be874503d20c1c43b834d0bd212843a58756922f36244424757911620dc00787e28e9718ac4428831001e1f723a2c3c117e911560988db1012a197c02d85bf1b6a1d2c3b280e108aa10d418d83b70e891d2e09884f112e11a466bc888a8cbf0e442be8cbb07170dbc2164095826202542728db90716267400380df173d0e2e09880951b72139432f834e82d706fc2a2851e812b0e2c2df8095026217142e08b9f01be001c0bf858f09da179c0b581e306f2335a1c5c0950262197c3b2409582620254004838b000e15fc3bf438b826202542df838b1b321d5a1c5c31f19ad02560988dbb09d636c43488d9b07a202541c58dab0e950e2e48b838b000a2c1c5b140959b3600f42e285bf00ae36940288b5d0232025420784b09b7736c42df81310b6e369418f8db58b7e335a32fc0e10cbe245a6d8c1311b5e13946da81311b5e13942df8db10b6e0c7c1774db79b6e22224c1c03f130536e62728a989b6f0fbc4534bab872215f4494465f9756197a6d8cdaf026213946d88db58ae613226d8c13109ca36c44ce800701be36ce164814d099d36c62df8455026213941a74daf8b7e17b2475c8b3119620d43ff88eb103536b640882291055163e26784c9040e163a3abc7570afe001a626cc4d0efd36ae2bf88fc9b1315944414cf98aca21ca2dbc4cf0d021322278c3b709910d3e00c84ce826304c467c848116d20d3c199833509e233e42df813109020d3c59d885b0b6e22f267ccd89026216fc4378baf19f136a627e8d269b1316fc6c446918082113c3484da79042100c3e64da5890636626d1c3c508fe16cc10f835106de12ba03bc4fd00ee349c0124da1841a0b226cfc1e502d1367635087c28f5708a43d54d9b86de1a426ccc0df08aa104c02847b18f6219a26cbc7a90cd1365612f89b69b27085c0bb81ac834b06941634d7f8b6a16ac0fe82228e5714b440a43d3870e0e141d083d284b7096c39546d983c605aa1bbc1e7073d04c60988d7f0bbe358c1bb8aa11b250dde2df8376888708a420186d50db2256c34284429b2732dc6c8cd8d0a71158636389791a690e7e2b08d29073d363e0ec81ca9b1b122c527c3350c4519fe114868a8b47055c5274131826219fa008c5a301c20042699c33316320cd4699430586660cd40ca40738cc207641828072971b09445c68256826316fc0988d889b1708a441641318bbe358c5048b93196e04c45048623066a06543238b0c9b13216c45f862f117935f62f885f711a5358e6b188ba9af735ec65b867d19b631626bdc623196e336a1dec3bd0929358e6be834f113e16fc45e8d630912122c29c8aa11af52aae1168aab13fd361e19b8c5896db2db462c4a2f853a28ba6c2c40b164101de14e807716d5162e364858a9b070a7411086f9091e049c0194d81908e2d6c3754a0f8b66283c2d64d7f913e35ec5c94d7d90b6227c3238b929af7190c45c4b5b86522d6a3b5c29f08221daa6bcc9bb0fc535de3f189ff106d357614583271ab935d61d283d29ae7191c43e41638436058c4f24c9f885e032464f4d718da619ba643c40d026e12b2551c369008525a61e4896888870fbc221404d8bee013214bcaa3052d251e11489468a33175428c4bef8a0210446434bcd8af6187c2428621024e2ea2221c25f08852de62ea8722809b17740264b5d81c22f32007c5dd001d0cf610a833c852f0a5c5bc4729991e1ca22e9c5cb0ba525f62ea8b5c8a0b17542824379863a0de228cc3f112f9145e28c851684631774118459b8b362fba32ac5d50ca9168e2c185a29adf121c4e84cc98aa62bf264fc5f1199131be1438c6e974f0f345d34a8f8bb62a3a392c2ab0e4928661a18a1897d3120430f450797d2141a1bac22f06e9299e3088c9e822b04545334b0783ce2c1a4f2c29b13c935b619c86ea9a6b34d44164d6990a61f445d988249a43348440e434f8b7e0d3a6b3c23715b21a826b2c87d0c5a222a1a7c5c1069d251e03d825f128d358e31688be9ab320dc66787e29aa31abc2c54d27881e321e15085e89433322c13187c6815b355405685228a0721f43238852869f22f450c8c870a060d3c4374cfb881e0a7c2f44ccf845a0b6412f8b24869f000467d840b0bd20a7c14e802316d20d3c6938384990f140c5e5c6a711712ece1168263199d140e50c8503175e21ba281ca191aa2000464382910a0620ec2058d591795140e6a88c8705220a3c14288811766204c3fb87d90456140a643c845190e28646a882590002216c4168309045a351c6b28b430fb2358c4374d658be22c9a6b1c3cd130e02ec1c34bcb879a12c425480ff06de050c02c8057179616d42d985450b2501de11081ad035e05245fd816906ca079403b4d5996d225ec30f8cb7066e0ce407a4d51943200042f48d47881621ba645c25b04be1f3250cc8bd1432322a6a0c8490c862102668c41110dd28661bb861f0c4632dc50c88bd073b227c323885a81eb00145cd8cd1007e0e74071842e81232bcc493404d845a1b74357804c80df01bc07a809088db34fc6a0846c9a7f0eac69f4d41820a03fc1b24d3f874616d2548c2d9199519fe45c889f0c9e216a0d0c67f0329000600085bf00022a440008d411a7e351c5b4861f041222f40d088b9115621146a88813045617c43fb864510b6262c4e88c870a722aa42c088b69aa317140004d47917a))) (q (q (ReplayFast.packedGroup 6 0x197c10282bd0916179c3d18cde857b00140038b0d057a31f2102c9bf1812161c1028cdf09ca13322d2c1350b49266e182850717bd25be6848d628a0f3464642896f0cbe1e8c6bd848b1a1d0c16047830513f2141c098865f0e960af40028007161a002c3278d5d0329141e18289f914fa262c19384891a4a0c1453e898b09120c9c31085070b1a2a944cd4a7d93f2189c65b8d87185527e624589f8860b16fc182460d909223042fd83958d161bec2884305860a0e54562860d182a29f2306c395158a1834182899b811e266a306c65f0f4626fc311860d19b52b161ca84890916141c5628aa10a712b16182808f072a141c4cdccff1ac5236e24584891851141e2458489137e0dc40028007161a19240058571170d0e5604783050c4e0e543d18506872b172c0478305072a141e4cd8d62872b189c244848b185615e4641808f11aa3024102850710c2217446d8c510729141e04786270912122c6158579181208145db89db19062354283864d118622c440c884b0bf616f432e875f099a13a43fe45079906229441488a1101e310413283958e222b144e04305872a0c1459d848909162a9429c4305811e025431385071b1a32dc18286228a0f023c04a86270912122c5048c2a872b023c04a865f1b1a0e544df832106e200140038b0d12962f821cac3950c420c1619983051a260dc21cac5870ae2141c1b840e3800a2e7c5cd800501c60e525bec5dd16f9363e0ba83009b1301d452b4d79829a06120c5c9e50292062a674c83104c2205a53ec61f0c460cac48f80f4855b0ab428a478386721e0c67446cd94fa1b344f04af9800a001c1a784e111f92b5e03288c915ae22ba032c06515f21ff26a9c87310ea135443642cf859e194a682c4eb107532ee27684de9923023c0988205134931fe1ae83631826307c0f380fd06052a9619482eb154a0b02628c83915b2201a620cad91081303e2ee883092ff25fc2664ba182da1332562c4d309990df6450889d101e2bbc3f9408f86fa023c5d0848115892e862e1808f1742187c2b888bb1742023c2e48bf58c3e15c46844bab913a18fc4594ba1811e17242e18d190912122c5d0857917552f7e68488ba9757343c6bd4ba18916122404785c90b8634646bd86210652343a5c7c3c3070d23b60bd8c508f371e6c29c46ab851a00846c9408f86fa170c0478b8f089a120420086ab0b9223b4216838f1a0612b45d08b5b17752e861908ba0971f170c6514ad789b21fea495c7e1103620d413b892a94630dd446d881887cb354c56b87c6811f0df42e185c91a963214681844d08021aac578842d09520f0451883e50ba2023a491c29b1245038e01f805101c52d76465881705b22122505c4ef14152c6619485830c492bc62028af0843b08740b081ae94ab09ec3ec4971971e216a1bec37d10dd189e2838d0488af25744d2437d86fa25c422b844d14aa188a22bc5c30c4e115c58c89710c3d189e2e1837d12e2172452a8627163315c46424a55885a13c452a4acb919613544594a55885e047c2db437d8b9a25c43d185c318820df24e8c8cb118a2414459437d92e210bc2e1899d0a16197c311811f000a0df24cec5870c3d25c62e48489091612042e18c910b8612042e4896f937e3462387c48909162e1a1bec70f06fa05d460747b3826a1eca3b8c8c3116214b4467476589b21fb23abc95d09991d2e19b8c088e8b083412b46d99a0e207a32fc48912410af627282bc8bcf122c4e844df8afe282a250c83d103e100c3e544599b4e214a1cfc57f0a49025600f8d8d003e04c404a84e5141232dc15ec57108b1025604a801f02620c842df8b3b18122da42448b0d000e001463e4095803e04c415e848906fa02540d0800486fb001c2c38a5483430ccc6044095803e0af4244809500a6068458642bd803e04c41be839f057a12844908006894304c4275839f0262007c1be805511f90e7e098801f06fa2484002437d86662f7a15ec2bd000e04c400f858509910af61a78130812b007c098848116d224841998b19000a002c00f8b69026212044908305066616fc3228b0a80e71f3c03d8808803f025415e84830262007c27280731b06049c06f805717920df42b4841315950df6098801f057a025406f812709ca36cc1bbc05708a90af60988095003e13942158073091e10ac15e800706f90af62ba82191326012424f8c7e803f025400f84831b5d05fe0ea81ca803f05fc2df80950262197c26f8377003e2eac003401f82620254039817f0b7e197c26f837709d623f42df84df06ee13b46b583b50772007c65d81850a4a1dc41cf831b05160af41ae417f8b7e04c43a284df09da01cc04a85c50942179c0bf847f0bd905fe678817f0db20de2250c5ed026201cc04a847f19e20c743b284a112dd1d16098865f012901ce04a81311b6a13942158073133a001c06f81271b650c3e431830f106901ce0988db509ca17142df809500e6139432fc5b708570ee4264437796c615fc0e2852508560ddc0d244a183fe080c268407381be0d3c092812700e511566c782c886fb120c002834e86f707f40fc84ca83d307fc10184ca812b36c4098809503d213942b983c509e216cc2d581e1071507a609881e909d616fc1bd41e99b6236d409880950b7e197c22a85c10ab22e9426784f119f605d40c08149029a10b4227836f07c6) (ReplayFast.packedGroup 6 0x416082846a8f43222c22288d28f3f23bc426822d10691e0e546872597da133a384c7310c35050e25484b101fe050a32fc40b145d183626c89c1123a2d322f3c001104e215444a88930ad61cf22c4c7a100021f02167c2d1059d12ae5fe8b94893b30840918c370999123e55a87251a89123641c862f10990f265318834849329b46838248874325444694385911e2264296889286e70f2c6bf429790c610fc429423d86f6264a059c9d5016505de0bb879e843b026c2ee83f7120d05c60a8823a82d32cb44434163816222644538439111102d627688e0813f049405b408382c62a8a00cc021070e1024206802105361dbc0468083013e198c09a8019043605c44f24019811a020c0b489e50692008414d876f013e198c1958bef0032010c1c183a9132a183c659409f835a06ac10d81688107020c19585b68107058c37f802101720a6c3b780830b8e0c7c5858c690c5630fa00cc663013e0062041c02105361dbc1a08135024602f40288083016a010a05cc02105361dbc1108c6b13ca198c09a80b902e3078c1b240b980420234110829b18d627940ba80b900860dcc04fc29b0106027a05cc041079205a405ac3690705023614d8021011a0e1405c84ef0ede319410e8043016a0884635823d0cc604d405e808502e108f61e48a370ae60ea42d740b5816a10442e5849c843b02e427782968173172c05c415d86560d7a05cc0b5074202e41c2821d02ba016c20684110cbe18340c589e5047a278a1d0c385043a057405a840d08220a6c010858f0cbe18342c44385811a0a6c044813b14ad08760468021053604d405e8057016a1034208865f0c1a27940c5823d064a1eca0c5c29b0042062c0d6415d816a1034208829b0042057404280050b1e085432f81ad0d0232141e485af07520e0a0aec0210536057438441718536088400c89b4816b023414d8021131202d42e581710bce0e1c1c283d307420874021429782c2086c4f2417197de172c04680211312197c6428021171d05760ae8171000d02de2468001091d02d614d8089015304ec352408d811a140427f80b7053602a405184ab011202d42e588db0f060a5c621478387820f1c5ca83230f050a5e0868327090a0a5a46dc08d0bcf140432f44ab811a140427f80b7053612ac35240a98ba2023428084ff016e0a6c01080a900da12ae0a08c9a8153023405b829b004204d4352808902461e0c092850109f213fc64d83c707022654255408d816e008405481350b9e023456640a9816e179c14d8021010a02a23c1cc1f18a6010a3b7c179042a06b2306c221190902de208840d016e18344a08c9a8c1b183414d80b7081a104417c865f190a08844c689b512ee0cac4ae465f89fe3212050c0a11356005a306c40d082232d22f3c29b00421a941c3838502760e842c7cc1f18ba010a054c017015205740b981aa8b130efc1c183a90b6a32122a2c32906c512762068c84813f027c09a8a56892f0ecc1dc84b0853317a4147829d092e007c55a88650532207441b888b05421f8c42782cd128d125e14c881d11160a3c41b822905420a744328259113616fc46982df087e3482244c26f05be10fc36744818b1233aa071c001117d023e1f88852802310ac2c74001811e0044240800102622da42df87a3133a197c30f80e30dca266c322878281c700042e0808f0022120400081310f46038c04a8bcd0b7e109430f856319aa12246078831045a1832244c011011e000404a848102622f342df87a301c61224212861f0ac62904322885d104221642ee8ba28917125c4294489800217040478001012a00442408131179a16fc3d180e3084a20d411685dd0c3e158c520868b0df62742212c84d1092098e322883881c700040088481011e04c432f899d179a02542f380e281eb08b45be400181ea00040088481126e22ea102c2630fbd03d6000801109022d840088481000224dc102842500020044240893701ea25c2212cb19093a0044240893711710c162a2876f0b5908160088481000224dc07a8cf4827b07840f3836081eb00442408be9040a15ec3118539060a0042000c00101ea197c45d40f5800222ec000813d06e2109446780110902187c6b785711971000624580110902122432f800101ea236c2bb8da30c4903d6244865f0e2a03d2244c13d002225bc24489f894fb17544e540e38022120400380e293f3216c6b7853893370044240898b13f20652244c0110902188c07a85ff0912187a4b7c64101e91c562ff8970891704f407a87150916004424085ff11b615dc312832112e1236e07a848b0ea317fc67b471589163642387c3310c45122e2ff848a8cfb001400387148b371fac13e87cc8a0f0fc444140f581ea22f4245c0110902197c30f8623091315c42cd40f5884a04f40088481091210940088be90902197c3d18005000e002c3258195167603d2244cb49169e14e2212c0110902188c182c451178504f60088481133a04f445d4205802212045f482090c4504f60088481133a04f410242bd8e222702102c011117215e45f4413d802212044ce8595169233da008c08f040a00440988b670af6187c648870e80230044102813d190a34b44bd413d840a1d44244848b0cfa30ac46d8541027a15ac212851c8023023c1028011057a141c4b742bd840a2d6c5b68626840b023c182899b0262)) (q (ReplayFast.packedGroup 6 0x400f822108da360c216842f142e263c5dd8005023e19f2008c13109da16fc00085c50022013414e8221142e037432f8d8308da10bc2168a33131e0d8c08f800481bb2dac03b8414809b171409884ed0002007c2df88e1009a214c444862f1115013606e8807103a20143e3804d1005037624780dd109e1f8c4698ccf106d037606e848d0c5e0b6442987cd128e208206ec7e1109a218c02688348023249400485c5026213b4000801f0b7e17b466b829d0cbe02d4012819b035e004410d836f09da0e2c21784f101ba16da0cdcbfb03350e2e10d838a924b04c4492805080730d941ae81190071021e0438050989f20542f9881c962f2c5c00085bf0bd52c5e2df8a3c933b188c490899d066a001251eca3d189e2312038c3310e1e18841dc8cbd0b1a2fe41018b1705920bcc03880e497ef04645fb4c51912a17e44604c4f8bf22262626c89d114214a44514a199432322c4034c4196ce15ec49b8127016e00544f78a24987f08ac383476984a2093c3b48009030d128e2518ba2986f11943a04a1194220012616c041007a11a46534c2b97d21b72614c31116852d3e5a78c191b0e0dc260ec7e904561f9260ccc59182b2d243114bf38c42049c30f4bed86560d82052c84f0456207200bc0a5002d2fa660c88470bfa224a5efc7070dae34d25c3c623065600120fec25917be299450f87eb170e2e6c5f48bdf143e1fac5328b9b04b20c9c5f087fb0c7a1ffc17c81fd06b92f866c38b6097bf2e6c5f087eb0c822f7a5f0cb9b17c22fa6400862917bd2f865cd8be10fe609645f487fb0c7a2f7a5f4c1410a8a2d244c387ec8a8b08642a24be18c7e2f7e2e587fe973709645398a7517362e1a3fac7f90a5a1fd25e8c98b146a2f0e5a9862097472f443a44b9b8fca09dc3e28a75028229cc12c8b9b100218a431887ff0ff62ecc5e18005078a2f443a48ba3095d2f4617d8bd097470f141dc8cc90e922e8a5e9c60f069200da5e1c141064a247423283cb178e12ba5d9c21918d92e8e5b487ec973705045cac32703fa0d8a5b0c98b1ade2d820fec327131635bc310848503fa00125c3c7f30c66192440087fb13160c9c39e857716db027c1284b698282103425947258e4a132206bc0d700a12d86242800494f729ec23a800110391b2604d826713fe1b245474085810a01425adc127016d2d665ac847111292d660008cac969312145a44b53877202da5a6c35f06ca07ec1124b49890e0012596c22b198d12760bd84e9093a289a569c28d189d15be2b6856f000907360e68ad29653046408b8256964708b45938a6c963f2234316889a9633147c1db8522961b187c3108a0915f3049c0024ac7850e258216ec32d05b92b1616382c1023e0cfa55ac4ed0eb923ee40787d5137623ec2014aa5845236524b1c96306892a8e0e382c686970d2c6164a8d9abe21d2382c57b0e0a2692531c12500d929862be857f0009290618f80048d5b010c234821b18bd066e0cd8a410d5a0d72520c119057e16da0cdc36506be066c59484ca93f318c445749e38fc609ac41b49d182722f4c1af490b8aca232202ac4e90442069a029cc3b185d0146028805500a6001238dc713087e242a2a1c543079616aa0bec17d1886255c65985690f0621e20e0cc13063e0d820bec8d1038215a427485410a3e14742d5830516620e640be87490c1e30443c78b02838323442ea88cd038233ac4d885c90b8e278c40e888b116a20dc4ba84d513f205b443c8a41048e1acc38d83f113a1290604b8b1f1247050449149f9899e13bc43c4923881a248a4f1c17b050e275662589d5144d2746468881d138209dc4ba87e302f6312c51a89d093ab0c944e8cc3909a126c62e58c4293371a4447d8d76929f221c21f88968aeb15d42b9800488fb12bc25683cd082d0c4e189847d11c924763a0835e921315cc49b890f076a35ac60e890891db211442d882d17661f6246cc89d09ae1fca3cdc88f09ae1fc23c5c3cd14011dfe0ea82248e9b1034010891c8e131a2c2b1846f0e111cee2fb85fd10ca000442a472d866e0ce447680048e0b1e3c292467d8536253a331cd6f16b614e60028509890a2d821e9c9b10f5620821b8c3390009065642a87f10ebe223a00ac1090e9a1882005ca6907a5001e530887e800b00142848af90a71001600380050a72198c3828c3f134a19f4396800b11b20d3c1b88195002a2d644e0472d8e0a1e6c61f4705854a2b1c1a78371002a001c00286110c521cb42e5878b04ea1dfc39d8705132b13644b7c1570ddf1bbc4e0477f869e0dc43188c690a7200142b4877e8e7714e40028c4d09ba33c2171c4d91535074e11c823501e2074c1714195854a2b1c1a78371172a001c331800504f2065412c826904aa1cea47ec4e3099d1e6e331879b11f9254621c893a923b0f3427f838691b3198c26984cf0a710a9647e8663054a14e23c1c22109fe28a23b6c6d707d50d3e29c8007000a23f4275834e8eb71b2c62d4255864e0952385c229121903ee205891c802b1db42e1876d07da001c00280150eb60fcc38587830b8a03ea3c1c76d11fa23643b68007000a1d6c1f9870b05220a8400a83ed11fa2b343c18538923b13ec591476d800e00143b6800b06e218f439683f116a51db61b883ed0a72001c002801511fa1db41e684e7070d23be01e81bf17e5236e453849305dd) (q (ReplayFast.packedGroup 6 0x4c4258641107107c640f84bd03e220f42e48247109907c640f801310960f541f88427109a12844278c9b03e228d41318b348943109425e4427897a091c40f42638aea1322123c013109618a4645884e83e320f440f88e10fd207c44268013109618f44248b550c52213a0f8c7cb0026212c2e585c7100a109c42184d900cf2704389893515d1004e0098066831f0a2c2f44013908a341400940af876a2d6a009c5c50b8620f413187cb07e6341c1208a21130e1e4440289db00f6097c4dd86c70da223d44bc86850cba091c0f880af00262a9433a818f0d29098e25084891092098c67d8d410913019c4228b9d09ca12225cecc65108a13942e1883d130e17145b588050bd217045ce829f05161f2c40f819b154931962e1883d130e1e4441d840b082221043e585c5100a2a5c36388f50b82210c03384430452097c5a1846f08ea0c1c311884e9733048c0534987930e170c41e498787aa261c24985bf1aad261e2e288451a0a210441d88050a1216fc426843f107e000442785d9130e20e467d865f0b821fa463e806710862e6442484d708d9261e2df884d087e20fc0008c64894316fc42644258a12172c2e385c90b7e2014421883d109632e441c8271084a20ec64d83f10452249432587e910920f3465b4425997216fc42585c9107a172c2508241084912865a48623100a20e419d81191076192c4248987094132e665c89bf1089331e0a0828906c532e642286eb969224846b786ea996f13fc5004c8b8e962d244908d6d0c451426538850917d3322c5f44a71909a1dd400087728a1332dc2468cb90a12213c53884511a9a183c3a082fb071e07346aa86ea8a1314342844cb98a1a150465c85bf10962cd442785099ade1422632cc65109d32e641c8541109218e465bc84f179a2112656cb4f0ad615046a18cd317e60cea4bbc17b04ad0bde110832712ca329c4bb811705ed329e193828706b93186420883b054b08841e684ff0f0616d42a0854b0aa61d0c3a385e3027e0ee4100836104120a922c5c29b18c112863e583d5169e207c60c8307194e11bc2c584a0994f1e8c4224c9b80ce10945f1884e884b207c212874b1089109625e881f1692188c19c86eb12422112033c4bd103e16fc0338c91084a361c5a486230c3e0ce42bb86ea99230a2c5b083271322081c1274c7d804603ec41d4067909e16fc42684bd103e18bc63e88390516019c41d4c7d909e18ac42444bd897a31f4425881f1922326c5e4c98b064e18845e48b52993721043238838992312f4420862d109d31f668584bc97cb025c48344bd9082207c42685c90b8e16fc2e5883d1086212c40283fb17ca31f43f48b9d04ea13644e0871312b212f2645c00119b912f626c84bc98fb2124623884497cb210442685bf17c931de29c8b89182931b642685cb100a16fc4258275031a171c03288430b2a192c3188bd91072213c6b78c6d15de211c284c5091b0131b642685bf1096172441e89110e2e0fc44e04489848220e4632884f000220fc2df884d0bde191c4208a210b8a17042e18ba513b6325c421883d09121f2c693867f0fd131ae2748571129600545f9875698cb0d0c246c48d0b7e2f8a059c0b307b50c4e2ec831280e300040384aab8bba2aaa495c5d51255076e2bd81da985308b4614437780020a62072c05106ed036e2b4874e80a3036c028400980120392053c009014d0a5e14b885498bb2e245b04c51912a2264315889a81fb226423888a681e703f40798aa2987b07b43ee4c0b906222145e888948edb226441a88891a361f84358809b07e611dc3b64bd1887e2d1a187c30f11a52eee5d68888825f229c431812f0fc114e65c483390a712d665ac8335066614e25acc6230c42160c5a44adb98ee22023d0c7a11151137e26f8a4a839b0dbc0e647759afa1dd44264aaf882630f449449cd939a0142070c0e100a1292e5258004822b2abc08a8816955f08ac11488491062286618d8b730e6e0bac1bc835d0efe25844d58d5a822b172c4648c851886000450c8aaf106208b41148cfd102e23a4172835f058204e46058114955f310c50c8c85049e18841038b6094330c9c1908831045a2122509c3ab06be0d7407f81e10085263e2498b58924b1754382c4d9139d076e0ed87048903124c0f688c909022494418832717a124964398925081222140f688c9092612040008895087211c41fa898f0d8e24d438989c109a622e43ae86c5112a314420d498f83da2324249848100022254439840914262212492c1ed119209a413087fb011a205a0f6c1ed11711ede3db83310717188c3108487090a1a020f6c1ed119a0e2c42f862f119507b60f688cb8b7e232a33fc22902ae26cc6ce446d84522aba0f6c001112a17fc2f781ed0716217c46f85c1179a171466a881705be11b43938605087e170c44241ed800222542f785ff0b861704442843f0cfe33544928327052228d412881ed0c41249614885c1115e217c46f840f0bd22e9405a84d305be1fec56d86048cff2d9c5e6832719bd11b6607867f10610e2e14f838a882b0c841af438b90e60a8620884eb0bd109be09385b6833724e44dd411f8aea133206eca190f92200c1378820803f170c008c01f002200042df80dd1b520bba06ec01f000236d200fc5bf0022007c09884ed19f6013600085ec803f04c42768cfb0542) (ReplayFast.packedGroup 6 0x51c08c8339066a12b44ed8c97086e2712126c381032a09345a485830b0e2c5c10185790c3a11bc00085c30b7e2e945c980e919aa0aa414b87270e421a2c362822b0452004c24282c9104e2094064843f08390a5e302848b052e10fc3228894870306541268b490b06161c58b82030af2187424486b3000228bc2e185bf174a32445c980e919aa0aa41c0872715410e06378868b1a2a08a441742a985960b641608012849b065412686b3145e00042e185bf0c4635bc10480050782125c254810d027e008c23583a7070109360ca86b30c46082412681a1066a2e4c00283c10aee050c35381ec849b06543118209060e1acc15483d30ae216140028119067212b421b824d0b7e33545d28013045617143c58c970a011e2e58b8ba50b7e17142ef8b83118a2f745f788ea8a032c5c11589c487a70aa458b8ba5002608ac2e185bf0b8a065431182090d6600045c980e9028e325c4d987210c0a10dc14b84ad0952191408c83c1079a31a2154c195179a15ac5e58b92832b171419982a913521d2c2e18ba5172603a4310861f08de2d24437832900021dcc009868b187e1b744d986df0dae1abc35083d31102065421f841a87a70b642808bef08b235a432283d30f1630f24d4c3331352276a199c6210c3e0ccc5a449a9855212144d480128e9731545f9899100090aa6586861f169213243a582a8961b2c3426484eb09da1fb2586cba50b7e177426484d309ca12245e68cd5162e11b2244cb0d091200044478be30b8a2044359830706420ca4193832b13b620ac0028b35092e05045ec87d6966b1224585c32916891ede194832b000a2d2448f448989122c3419b8b490c3e122458683370672001442c8577115e16fc32288b2890b0cc43db870f0c420a442438b49090a080c5854489966a30242448b9d0aee34ca604cb35002a22ac272894b04de1e8a5f1cb170bfa2d642844b35966a177c6014b35915e191442c4b0d874222aa3bcc32b16191ace2e28d470ef21acc19b833916922c3649080048d67351c5e68b17161a102c5d285e510462cd412f86b297bb1f845ecc25f16f92cd6205840f0f9d1ace4ed809b0d652c3620581a110dd2c2e6d08bf895e3204c4488adb91022adc3ec4aa195b61812522c43f10d1267609c835f06c60bd411247798742351a359c5dd0b7a1acc5224489941230521d0cc09182906864ce81a11691027e1dc809e8187197c03b4087810e030a1bdc22104d90d662318a4884db0f345ee414f88c62bc20a3c147029e22aa0a3c147029f1de42ff8aa10ee2053c2b883a10c5a18bc1368b0b06b1053e2ff814f07420dec316826c86f717fc55087710ef213942938b34829f1de42ff8aa10ee2139429385ab06f609b45868489029e2e92586c99d07622c321bdc7790bfe2a843b884e50a4e16b41bd8b44973b28245a2cb490c3d2a862ff8aa10ef215c431483a08b4304e42d083cb03812a8655087790a4e18fc1368b35966a16aa3fac4870fe92a863bc84e7173928862b9871e8eaf15d43ab4a0b85220a82395c17b17fa289c6108123000a15d450543858b5a1a8c2c9414f8bfe28840a7822f09262a84000872b07092a862ff8bd8944317fc5ec877909fa08ac2ff852705562fa400083850876191c1ac822116621a8c55085c30ae200145f180e906562a542d28a208e5709b421d872b05b208ac3bc8b45173a1dac2e18a210d9e2f8a5ecc62d07412d16136864706b102ce03d80b2966b1de41e68b9c8b5f15d45a285ae96171de45d78b9c8feb0cac61845af8aea001410c85ac879f0e8c1e743c98aea16ba136cc8b1139053e12c8b3504da2c2c3fa8c6518c21dc413483c9029e30ec5ec8942987733540a78b3516161fd4630877104d20f241368c65146a15d42938c3b0e3e2e72645c52d1141053e0a78b0a98fb10345904c61961609b459a8c6119a931b651a826298cb2c2c59a826d19aa1fd439582750ee231863b58b9c97c7220c296887e973b35244384b0b84da2cd466a87ff1616206c13a8b9c96171ffc1368b3519aa2c2c1e48269173b2e743b84bd9849e06044ec4b0b99aa096459a826d173a2f645f18a5901462c2c5d9814119652fb6191832500092f8e43b8cd517c601642ba88bc97c73354293871f11792f6666a8259166a09b4293832712ca28d41278bd90aee18825ecc681161618942a28d31093e027a5cec76b10ed09b65ce87ff10c609e41368b030ee12e763fa8bd9173a21625ecc7f50a5a21745cec27904da1dc42e2872a966b2cd451087f504e609f45d287708e571cac4084b358ffe1f8413e877104e62c0e2e2881a94431f6c29687d6930f307c1af835d027e23d610f8042907b2d24312481f845a09a4492471f89ce0f0c2d546eb8ae21efa342cd5b023a002233ac13917d912f60868d31169107c60f8883a894315a458183050f1d109e2748b3083e3211421385ff03e213bc27387e918da2122213c1f10026212c67e84e7108907c60f88844848f050433e41f18026212c0f88241048e109c42784a10926142425e86290c62213442485cb0b8e17241e689db108620f41f88675124a1fa233acc610c12266225ec2410026212c130826b0e3e201404687ca827b087c09e85b48943109c4278013109618cc4204427848e004c425898517b226fc37542478026212c123884d1a222f8c212884e848f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f8417c89c480c70114023802b005200b403182d48167017c030879d08720ff405947178c821ef234cc7b50c7a0ebe2e387bc80c700ac0168047005201141d787b111961e2448d87b90d321ef40318a4f0f51018e13a815709b20b8c34b80628d33232c3c4891b0f7209d4015802d008e00a402285c70b92365c3ce815709b2018c34c871707e228ba48dc91b14ef16fc3de491b831a24bc3da84e512361e9431689850f81246e07d87989197246c4654a4f8c5218f43e087b5148b15c45454a2f89b2270225bc4d9096d266e320899a9237246c4cdc5cb0f79246e314863d0c8218fc3e087b50f2a1e9448ac5710d6d232e2e287b8875f266c26488cb0f6a0ebc3de857b0c561f02465c99b1531193e33b86848c7314fc2b4851e875f0ebc3da88cb0f2a192c327863912361ee2465c3af0f6a16fc3dc86490c62232a1d7c99b031a0e662b485410a3e14742d685ab060a07dc1d78399044600143a080430c1e03e448a84a093fb18a43e0499b93361ee427587989337266c3da84e70f3127163e086290f79266e32586310c921e54465c7c1138a1e923d0c6310f6913462688c3904a5160e1268582880f04e4252856f0b610f8e14a8c34877706fc16342998436010a126c3bb10f2102c2e1824d0cbe16fc66b829904990eee45483e3119a16fc1dd43e3880e09345b583e2880f101c43c85bf0f4210441f685c5117e207412680b5106e266c4658a6e93ef0dec58389d788022c82482c0bd0182103401348f1828230d41bbc3c50d4616cc37c8b0716ad097612e8377199a23c21bbc5210bfe0974681825d120a0ddc45d84850d6e161466d49c58af61ada4e1cd6f000917c62a28b488a430aac115825d06ee17c429080010ad615c46618c2a9293225c32088548a431d2c29046b796161882290cc830db913f63fa85ae8987252c45d4377800209741bb8431912e18fc44643778db617c41bb843b08e2106a1bbc5f104ba2cb4452434f911a190c44a4339898614dc42c8647113909762e180e381c617044e189490be20b641bb825d116a093444d888b087e181429b88cd053313f414c425d86ee038c2e086b712b6252449a85f105b217fc117819502c61814293814704ba0ce44bd856b0c420c1c09388f9036214841da834f07260e645824339886214dc19c425d832a2eb4281887f0ad62dac39e87ef104a09743b0437781c617044e18949126a17c416c85ff06ee06540b186050a4e051c4e28bad0a0625ec2b58c25016e0ed428e49c5938624d407183770bfe06540b189f686ef0fb444d804f809e222a071c5c11386000412680e309da170c1bb89c511160934654840f016a35624e2c001049a007c215c4ed1531038e4e180e284df10ac13749c3845617c42ec86dc935318bc3e081950c8e1e924c8c7b5125f190c315891b8f8206543d2491784ea098413b87850f1a1e041108327198d24162ea88f18be229da475c219028230d41b18b071609237e020803d08d5059e11f85cf02cd232e000881d0b7e234c04a884f05b202943f1825f1a411e2e126880104ea2342378c83704d22002354c9fd1a3e0942080c1e30202010a197c32f08b11a465f380950ee90ce619c88a289af302c61e4369878e0da41c443f791f621f2126c5c104990eee32188d2849b0eec43c824d07ee1dac6d743f7900222d42e2881d02ae093445487e304e60fdc2df85c311a6222c4e189d70b72029411486c7012a20dc4bc889b05162f944b043bb849a2194454864707750f8e2df82ee849b093443c429782720702126c8bf0b8203ec20584eb0b7e09340c78296849b200445a8691045e03ec46684d70b7e0f8c12680128d23171440e43e3906e13ac2df88d3100217042e183e3116a222c04a8cfb02ae226c3f18aa5087e1aa449e8690865f11dc42a432d85820cbc196800487c716fc07d819519ad03ee37880bb881613ec2f483e31b0a02ec07d43e3974e17041f146f1804603ea353c6f711e115963968c2e877716fc46941138ac6044c2648b930d4e0eec46088cd0ac616fc0008895032a228c61e8cdf07ee11c43df80130e7a196c4184557802a02da1ddc5651196159430881130b86245c2e28abb14ce184c65483bb0516155c2f443bb8c2217fc0f686f118a202545ae83ba8de320c45e88c3c8acb15942df878b11891ace3f988a1113a20a440785290bba11b2089c5bf0d65026604c81128d671acc37888708f17190c31588a1032a231a378c6b310ee1bc40ca86b310e6190c43546f18d6633e443c86b389d622e427588bd0d4f348c45f81951911187625a85df14be160e0be88be8b0316040d2842f08660ed4002458181be246a280c5f30aca2412245c4ef133d122619382890282331c1af81df044a2dbc4c84485937e30521e9cd030bfe335c0ca88de8767170c04a43819692293c0024339912a30f462d8816852f339c469424d91a622d441b881d125e23320cac5c10b8a09340ca86b3052e15c42c3858507422d2419c8004852f09340ca80010b862e945c980e9052e2d2430e858304062c5c0a382a907021c9c3028a4510cd0e0658b824d0d1608ac1148013090a208a14bc0e917262e9412681950d66188c1048297067200142c083b3162e051c25484371172191442d8b3b1316004c4ed82d913890ce602c8bf6852f065410486b30aee25ec3db8005162e) (ReplayFast.packedGroup 6 0x87c004808502cd03060fb877e80bb03040008669052a17540fe837f028216241d581cd00ba33f21d5c2e508290dfe2ef8c851a1215c452141fd852a02340fe80c10ba21c4c2e7837f0b120194503863d15c901962ef89c100ca1fec51788ae86ff177c46a8bab138228bc602863f0fe5030606085df196903062e585df1886172c1fe83c7081a0504638837f07560a5438b85cb07fa0f1c5b4845f0282103421b8be70cd207f42ea84d309ce141403a80c1012e22fc0f8822d164e2a3a1d5c2950d32172c1fe83c7028210342588b690756117c21b81fd011a0b941af831f000a0ee438f85ab09a613cc3b680750a090ff62068c1f0ba21c5c0a0808d052a1dcc1e68b2107fa11ac2e780890ed91dce2ef8c428e2f177c38b8b751361141628288808edb08fc06081d718f20b1a38bc2950bbe11fc24180050d32172c6a54699881a05041e688eb164119a614a85cb106a19a45eb41fd83fa09a434c85cb17ad1a660fe82690b9620d414a86688b1305042c44669828218a431e8837106216262f88b7488570d940f08b4c87fb10340a08b21021a23ac1af8b49057e049c24841fd811a07f21d9c14118f90ebe1e687830aea04e44fb838b840212c2187cbe109110b56273899303f6252a0e6c50902f31dcc2fe889882bb29ec40740b3838e0142029c5bf1176014c2df887480a715a40294061936625aa02fc4ff1661014e273854116620e62025c5bf112d011e2df80470096197c55a842b0bd9012e2768a99156a02d4023829d0b862e942df824d09da012c67d85e907da014c1d9801b00c620d43f08aff00bd014e02384ed009633ec0128ab5016a288c14e85c30b8a2e942df85c1049a32ec029806100c718ac26b40619a761db202fc9fb15d1014e2678175099215f40028139039a086c1b28bfb035d012e55a8dae808f13b455a85bf1532335a022c021159900b6187876c805719a4014c02b005200b4022804705aa012c3dc80630f0a1714029805f0f7a26a449787950f6a1704061405f809616fc3dc405380a6012c3dc87a50c5a29da029c7c100961ee4031878509da16fc26487bd0ae22642025c0630f0a011c022802d005200ac05981791b2e012c26984d50f321eb43da80530f4a245c32687c10f2a15c43d1894b04422fcc37c895c80a700ac0168045008e00a40bc8d97009613543da879900c61e1402987bd00be1e5433a89fc80bf1c5c029c02b005a0114023802902f2365c025879909aa1ed403187850f5a134c1528795099200ac0168045008e00a40bc8d97009613543da87ad0ae218d43e0404b8166012c3da86310c9619243e087950f4a014c190838a80a71a641d7879900961ed432487a50c961e5431e87bd0c621f0405980630f0a1e441fe80530f020a6c0a0805f06be05741e0895c80a7012c3da863d0f7a014c2e5878880bf00045b484670d59014e1d7879d00a6017c03083ff00f625544e043fd80961ed431885890bfa0ff43c6822d075e1e743cc86490f4a192c3ca863d0f7a172c1e384650f122da43c087a187fe01ec5bc4699875e1e743cc804b0f6a19243d2864b0f2a18f43de83fd0f1a014c165874105f20f1c232878916d21e041ff87ab123227021d7c04b0f6a18f44da404b80961e5431a864d0f821e943cc80630f0a011c022802d005200ac27f83cd14022d243d182d4809705e405980630f0a08841d787c10b12000434c87a50c7e270c3de879d185a172c21c87890f32195427f87810096279234cc0630f0a28241d7c9170f3105e634c81790c520eba0bcc0630f0a293c11087a109ea02cc3e087ad02f215c43fa899f0b65293e3ca8641075d28263e086750f311e863d087a4816702cc3cc49c5878a1be425449c38c7e26d62e487bc933f0f14002499b88be2c02059c0630f0a1eb4277891701661f043d28c5713361ed41e6857114022d124cdc64b0f2a26fc4e1467589fe0f345008b490f060dec1108577000a04e433a8b07095d02ce48b858900a6018c3c2864d0c9218fc3ca87b50f7a172c2e488cb01661e221c0cb9d141215dc1c048cb8442232a48dc02105360504491806d024a048c0a7821b0b49245e03187850c6618d431486310f4a1e543de87b5054b0dec15285510e81232e14d89b481af035c02147a985362bea1fec7a907fa1e5431a864b0f822d3c3da47a98f4a0ff43268794816702cc3c047a18c7e0eba1fec02b005a0114023802900c61e1414383fd005600b4022804700520b5419387c100c61e143d086f3850e12721feca2705a9014e029879507fa19343d2405387fa1e9402986490f69014e029878904ee1e04130878d00c61e141108259008e0114016802900561e64010848b05a9014e0318785044209643d4878104d61e343d6817b00a613a44cf8bfd00490ff61fe878d04c209ac13287890f021ea43ca4545879615141958b49000a12bc1d586f28f53018c3c2808d0f310ff61fe878104ee09ec3c487950f521ed40318785119605ec4dc86310f81232e0238045005a00a401582d48f53018c3c28047008a00b4014802b0f520b542b980528f6313d44b347a980c61e143c1879887fb09641fe878904e21e540a080630f0a1ea43da8221048e30d448b8bed0f820f1431487bd0e8215445d18bd3095d0ff64cd879502820ff43da87a98c622e543e043fd93361e5403187851282)) (q (ReplayFast.packedGroup 6 0x2c2150c001009617bc3028527028e02be4bd856b015d03a607480b0853b334411dc23b0bfe02c45e483d28523188c5e38bc2847702c40b180130b8a00041ea886f09f617a412c8291191e2bc20cbc5ff07a5058e3c6870e81630a74026c5c110d6240c44f81631146227429b886b16220f5402680b1032e10443ea823b1052171440789bb0d961c9c322860510ae0b6465280fd002508ee05585c511f5065e0b185ff0bda058c45181970c8a063c42b419787aa0134058816311462c44414875d032e23642e286b2832f02ac43585c517de23ea026c1630bfe01320b1c89f10d613ec2ff8163191a1dac4c282ee82c721ac0b188a909f626120b1c59107aa065c058804b015621ac3b585c512260fdc1a288290d8e2d544bc824d02c627a20cbc3d5015621ac2ff8001012a09342e280130bb2203c07186d505de1dac64783eb02c7025c3b587d513fe20a41458a4304a20c942ba40fd8f7e0a2c3878c0d12c20ee45c5404788ee2ef2016c5bf003f03f446985c310ee0a8445e85c5003e011c05d80fb016a288c16f802c808f065c00fc0fd0542170c2e2881b10ee1a4444485c11166234c3b587e100f617645d788a7195e007c3ff8b7704e6011c41a828b156608ac426809512c208ec04b86d513b9011e1f986c90885007e43b88bd054203f45d78caf114e1dac3f085c30b8a206c44485c1008e02d400f883502c62cca11dc0fd11a6256c567823b109a0b2c32742df8b8604c42e082cf808e0042150c0fd10ee0dc4150865f0bd90a8645e85c310ee03f415085c1004613ac2f6840b15990a8643b8371053e0a8445e405180a20b0a11cc66d0a09065e07e88da825f07fc6bc40fd90ee06544538001009603f43ff8bef0b8a170c3f0881b02c6222454b86c712f22e4c05a819681fb22f411c88350b8a063443b81950002170c0b18a0b182e24d437380fd05161cf4193858516da1b9207ec195000221dc07e85c31b6e058c09788a684732ae443b88bd04720a84264829f0ae20dc211cc195000203f42e1888902c6229c3f08b33160504be1b8812f077a030a0eecaf506bd065e10e883482e71a6c33440f181ee1a12055c46f01560e742ff82ef0f460f4a055c0ab01e229bc126862d113e05cc2e08047003d05ce2ff80ab01e229bc2f6824d0c5a1714665861708de0b3c0b985c30ed602546b287d50026319c1398a910d9e2b5421b86a10d6a327a0b9c0ab01e22e5c12640f188de188c0558001009611c444f846f06521de2055c5ff08de1db45f88bf5196502a619585a4813f022c054408190a218d443c401d803a177c46a85df194500762ef81730ece0fd446a801d0452319c41485c90bbe027c26d401d8bbe23542e4801c80c313640ab8060803b07742ef81730ece0fd426d83f111aa0dac00e85cd113900762ca80ab09b2055c573815709b209d411c823501e20b8416f80810cf61a7c3328653003a14f40cb86970971027e68c8cb305120c9c4c58961013e18821a7c5c91a3102a614d80a883bb0fd43f9834f06d60fb446e85df09b6077444f8c8500422e3c05c8d1683bb07743f9434f8bbe172446a41dd89de227a0b9c5df0ba22352043c021051a0d3c02181ad02e6276404341ad835607740d6434f86ce0efc1c440c389ce15c416a8c328097012c2df88988097030c0258195069d030e0258195111a16fc44c871f0b8a20342df8899009616541a187890fa6030c44985e7121e15ac00986210a420c1c6a840c38b8a203406187f10f121f4c13985c1111e055c2df88990096140454d86f50cba24b400986eb112114062e080c30f36225402584d3130a2242025c791112a012c280888c8f2316542df8c508f131dac43446578c56093214bc5b1078a0f2c14b80048c9f0a2c4b0831b0c9e3122280c0c301f621a2276caef0dda1bdc280404b8bbe012c44c829d8c5a0932061c5bf0b86030c0b1819518a2224427685c30186058c0ca824d113221ec2e085c51b5220343e9829d0816238403b88270462215214ec5c30186058c0ca824d11322dac3ca40c38186170c43d40c381861f4c5f7886881872e941f9822f015617042df88990f22030c16582d900260a740ca865f00ee314214ec29d0f120c841af8a330585030e061825f104e02d444840c38b7e22643c8807b0cae1c9c5588343045e170444785bb045218142968537112a179c0618b1e8f232154317879104991e5631788548f230654323888c8f1b0cc431083b91b0e27240928121171902be31080af0a391e2658f88988f0b016c02b80b68ee717e4541881883b724dc5b3832119b60ed40ed437199ae065466f4337866e0dc2089c1130ee51e061fc87d885db0bb40d2477f91862054130882e8ee7242c4614625864e18923b6c8a5194211c400088968ecb29cc3fe8ced10651c7e32388548e2f26ec3e746998ff618ac3ff42cf8ffe18b43f9402980520b3a189c0290625074e01481d2888700a4221409d80520272017c029005d19b60148c268cd700a4544466980522392333c02914b5194e014866c8b1300a433545398052194a282c0290ccd137e3b2886c882b25c445d425384a62e6412743fd8ad62e2429c883c875711dc364437f913e1eec45d41fd97d6212a0fbc4ef09bd05e60bc8a7082cf010c044816680bb172c02e41cd80020a54172894506420eac33b835d026a) (ReplayFast.packedGroup 6 0x223c3a0813f0922104c3f843e986920fa444d44c38692226c1f4834f11290d4618e8a4086930fd444841fb83f60d241a8832b000a128e1e0886886a3226c1a4804b112e0d342d485a7179e10a21a4c349069a1adc44d434d87d222521a4c351069207ec025889704421fc41a68b491136124444784290162152c30744918096225c1f9880d02ae136431488990162183c259852707da27c451744298c5222621a6c2210fe20d441a6804b112e0fcc40684b1095e0fb4251889907ee012c44b86250642209c41f825d0d5e1c4c2148a2f02da22445db888e87e72244025889707e618a421ec3f5113510a602588970baa0c1c1908a6d107d104e274889088230884149835c881f16ac205c4e711210fde314889a87eb26fc6b786b70b0a00121f9c5cb11310fa60258631112d0f4e1e38b68877b0ef41ce82590096225c31e86291292225444d8be1104e09ac13487d30fe2050412382211282151460f43bf8f0621a21dec04b08610e761ce880c831f102427f818e873b012c218804b112e09dc3e98261104e09d43f8827110aa050402588970c5231bc5b0889a86e7088461a437189e621a2199cc77066601c4311858716910da65a48869079a0b54448434f879a21a2194c7a311210926311891f066d066645f80011121057e4478001116903760ba815f069e0d340d440bf8b9e17342708adf03320cd4195857106e20c1c05f8369032a03740b688fc81bb03743ee8831102e212466289471109037664180dd13b60924194883284932fa4593824886d303742e680010c4e323c16f804b0bba23f40b682490d5e1ac449a86d70e52087448387d108720fa205fc4e115be06641958119024615c413780010b82008431385cd09c2321c2068369017e040c2e3846a86e315ec56f436783d2072a1a7c15f09c62f0219cc1c500090cbe110835d12822cc408c85748653192c41042ef8c7a20d2170ca4b00b616da16fc5df0b862e0c008882485bb2f0c4c542cf8a9e2bf2154c1b500550a861a78168853b17f45bd4169833e00043138d1902d20a7446a82a906620a842e58001112e230c2fc8c831066221c38588188553189c261819e853b067c14e8001112e212c2fe8c8303fa1a2c3b6816911762a4c62088c285431504057429d833e189c45d87a312960a3c19b83b1018621d2147c57116a10a2e2b88bf30aae1e8a142c605127e00044a74283943e166a128c7f10002200211dc14105060b9418d835e809b013401641ff8432167c41e41ed8cea21ba0e0c37b048e105a0d1c21f0381063e04386ab000904c621e841a820b0a6c37e40e384fe0f2c1e28bed130d02ee1e68b21016333243a4407795a22702031c22118bd01360ca862f049900460268195049a018c3178851020a17040268195049a18ac03183d5016200442e28077102e135c05a88b881630134098840f00c617142e083d5032a093407180b119c217945d283ed020a051c2ff869101761c9c398860505b2004c04a804b034611dc0f640e3974a013408285c1028e018c2ff83d5032a1a44126843f0096025400985d910da08ac4d986ed062a1fb2058cba5009a04c420781050b82051c03185ff07aa065434880b10096025407140b1974a0134098840f020a17040a380630bfe0f540ca8691083202c4071c01305b2038c302413180c621bc098804b087e17fc0268195049a018c31585c110e604140a383d50d2213945d28cfb031e338423b80bb0e4e1cc430281ed8bfe0f5402681950d2209342648725099e158c0a6861b060e0aa2098c5ff009a065412680630c5617042e28873020a0f543488131012a13940098ba50bd2063c16c8259099215cc0a385b70272120c5cf84ad085210d421680c9086e181439387210d1e1ad44938776834711dc69a86d5126a01cc1a24105809a065412680630c560414439418980820dca0b1c51f178a16c20a1c13701460312082cdb910dd038e39380bb8d961c5a031c5c1009a102c0ca824d07aa018c0098105017613ec2f48ba501c61b545d780fb051e050c317832e82870b3c0984105809a06541268a670bfe01340ca80630026093432f8ba50c561a6461e83d501c61abc026840b032a09341398c2907e62adc418804b031e13ac0984063809a065412683d50bfe02540828143174a018c074c65f0816063c05884eb01d1050e2ff83d5009a06540828a670499041604a840b01760f342e28baf020a12a4258814311be2b7407f81191591041620580bb09f617a40b185c5012a065424886610236260c0828d8482c70f3402c81430df2068c53440e985160c6c3278251049e0ba4342841305ba061a058c28b0636193c128824f05ce0ba434282c903fe1e4a026c5c5009a190c07480b103da058c437876b10b503a6323804c8163058c409818907aa323c0748163015602c4000804b009a158462d41898fb2058e14285c502c60f5405580e9016217fc11d898503110a162e2816307aa02ac074804d0bfe1394321818882c70a14058804d1296058a142c0b1009a0a142728162850b09bc3d181628477190c02641638c8607b2074c0e901622f242ff837109ca2612074c0e9050a08ec12c80b1053a0f545e483ed0002065c0b18af1002503a60588bc901d2000402585ef009a111416f8331002617142e08ba5192e08ac34587270c0a0a8419c42df8522))) (q (q (ReplayFast.packedGroup 6 0x42405b83431a31093639086c5000102de00880af049a218405b88ba815f150408480ae849b093405b81091a1102de084856b0f46242461280b6849b004468c810981fe0934084894b053f004420a424d81fe0e0465641098702004407f83fd0212105449b812708ad08161fc87e083bb032c28241878022306c419820510c1060e008883310962aac3ef40ff8ad61ada07bc01110e90006008800100961db407d88cf14d6106a078c0f712da1c3c07881dc81ef0cc412b80f703060044198870f12962d2464240f78662095c00080f7002203c41988257030e2b1c07f8d0281e3015c02d8331000225b45fc820301e107760928b4916a5063e00888ba81ef053407b818f059106561e38382831f048438740ff80220e045638d1881ef0b0407b82c881f703ec51e80010bd503ee07d804b17ce17bc07f857b117905e60088d1881ff03ec02585ef01fe05e45f38b67117905e600880fb02f22f9c1908d0281ff03ec0bc8be700222e744878d1881f700043ba80fb01be03840e380ff0a4a156c3d3851707220d4427b833e81ff0044000877501f6037c2b78c4281f70044000877501f60b1c0df80ff0b0103ee00880010eea03ec4ab80110002304c1c78cb31252113c4e640fb802200043ba80fb0722146c164835112ad03ee21a801100021dd407d8aaf139a03fe1b78cb281f706fc16381e70a4503a62fa8422816b15e40024095804213fc1468001079a10345a48143096212a41c480ff074e063c235404d8ae21d2a01cc22d164e2602016c1dd06c5007e01c860e8023170c00880b510cd004602680fb032a00445e482de80270c9c14840118b8603ec00984fb032a16fc008801e802700b4009401180222eea016c04d053e2972009c5c5032a00b464780950026004405587d1101603a44ff40fb8b86093402685bf003e00441a6865f01f618ac442434d8b860d32074c25d0da901362df801f00220134074439d8002012a0dbc0cd056901360168011009a170c429417382e606da07ec817181e22bc23687fa812b170c04a80b5802200b204ac02d012a214c2ef862f01ae0654281409581fa025458b80b505be177443385c5101608a41ce8baf0ed629e46478a4d15590e7605a82df0036171440582290bba1fbc07e8883162e22145548af681fb170c07e802d002222046dc8885032a195a07ec5c30b7e007c00880fd110235942bd87be81fb16fc00f801101d3170c28140b58b8602542df801f002202d442980e90b7e007c00880b510a603f46b240b5816a16fc00f80110c8a22146b980fb10cd03a60748866869b00446b240b58b7e007c00880b511010cae11580cd0d163392194c0131095035e12688d08097012c44b80d7111a0e7406b804b069a224406b888d0096225c31986491136225400e832907ee0fcc4a58571104e20fc19580b70816242454587f117d20efa205c22109d21be21fbc9bf12422e1a1f9c2eb06422cec3108b53024224021dfc81f111d03de07b800886530efc42a832712960ca444a43bf8096225c06b864d11190e76326885484ab0c9c12a812505b90d3621888988653035c446804b0c92225a06bc04b112e035c42a864b0096225c06b8855112a0d3431a832911350da61e680c2869b035c42a804b112e0d341b4839c81e30cb407882c8873b012c44b80d710aa192c44a434d8c6a226a06bc891087a035c1a6437185121aa206bc0d706e20e74104c59d0b3e15443a1874108ce04fc1b084af0412049c1dc800486e30dc41cec89901ae012c44b88910ae20fda1b8c04b112e0fcc406886906f61fc413a83cd06e2183c5b482cb05d61f4c2e4883f10f608ac1ff8ad512b61c4c51785c7111d0dc643483cd0e92087c20585b4869f049c1a04349894e31120fdc2210f61035e0fd889101ae22541ce84dd069e16aa0fdc1fb01ae22541b8839d0692226402588970a9e04fc1b081ff07ed0e764478869077e035c44a83f3101a0f343c187f102ae0e74389840f077b149c3d7439d86e20d2444c83bd01ae22540fd804b112e28bc314889b107a08641fc839d06c10efe06b88950096225c26c83be86e3035c44a834f069222641de80d7112a07ec025889707e620341b88527160e104c447854f027e0ba4259883f07da097438986291382226c26981ff0b65104e06b889508260efe1df87f088270d2444c83bd0096225c1f9880d09b2055c3d7871313820fb41fc84b3073b05043e9437181ae22541a4889903f6012c44b85b1043220f41fb434981ae22541a4888f0a960dc45e7434983f6035c44a838d073a104c1a4849f0b4e0d82209c39d01ae22540fd804b112e0fcc40680b10c1e149c3a1813f06be0d84259825904420fb43f883e9945e136454f439d81ae2254025889707e6203416582eb0e8220fc23283cb0aa216ac2d884d304420d5c3f884b304ea055c1f689bd13810e361c6874108ca0f2c2a884af06ae16c21c6c2fb06921d0c2d38a2a86930f2c5e78c450b521c7217dc0b10c1e178c3a140d783f6012c44b86311136121444840b3838a06fc0598005071a035a14cc741123a0d7409f829883f7012c44b83f3101a07ec1ce826104ea09dc44c88270fe21f4c5f682fb09460d2217dc46108ce1d2423282fb0d590d265b4886883f7012c44b8349113610a41a4889b03f6130c1f488950b6216cc2a585510e86) (ReplayFast.packedGroup 6 0x32e35c80ca82b7056c0e8c52b0a4a30020adc2a906de0ca4211815b0a16103c21e84c304ba1abc20a83090ef605b42ec818e82b70ca421182a906de0b342ab841503fa2fa428a8389082e17fc0ad839d1446300c297853103a20dbc234832883a30ca41b782cd061201f4282868b0d0e1ae401c80d109c5056e0c782b3031a0ca421182a906de0b342ab8415061207f45f4810b082e04b45118ad90d162c8c35086b90f860ac40e8815b0a5e032a159c2a906de171c218832908460b345f48415067e130c33f42a98b9e172c28540cb85660ac406680cb055113f626e84fc8a2b17342e4850a8217063c28a80d702160cfc6018a450a491456085833f0c22145231bcab70699042601080f680ab088408480548a2b171c27041ef8aea2a2a0b9c1ef02e512d622e867a88e708a419480f108290d7631b841282d313740c7410b8852105c29384b50a16195c06b85f30d22042c194851502d2172c1758b3f06de10dc11484150e6e0c6c06480f9058205fc144834d14662a5c1b086c703aa1b14021847308b505fe18d82c1181a0de41ae8a5302fd05a634883d502d119ee22d80428cd70024042451582160ca425a869107aa105c32b80d70be6142c214852709ca26cc3638169157a2cfa1e7c2eb084e26643078573079d042e29e8417096a142c32b86910d321a5c1ea80d70be614c429784290cf614542b383fd09ca1a2c61f86b9127a1b5c56083eb0a7219ac334810b0571145633d80d70be6139434586fb0a2919ee1ea80d70be614c429784290cf613941fe8c3f127a2b04335467b8a1e19ec06b469f84e60d3234dc64f0e5d1a6611586978b960dba348c4b50a161a162e483888cf7139433d42b7856e0ac4065866a855f0abc074467b8be62ef21bac36f06ea10d45a884308cbf0ac415c80290cbd19962f98567083e0334065802a8cbf033433441b78be6143c0db866c8caf12d42958527031e1e8c4a58785024e0014329ca2101ed193e2fc87028a8f217432688a08a57105c2098529067d001e00388848a4b105c295841282bb1494407881302ba151c40b8381025a0da4404454782ba201c325836e8a4b0574403864d06dd04be097851f0a4a151c1da839288d7175447f415d86de11ac407865308d6203c1ce836f0c7e206c2e4880b0872057432785ef13b6201405788150baa0a72329c649102d193e23583270c9e205c4a588128c9f0dbc324880e88d70fd440944698456359a140c2810e550cce39d8aa6865f13a4197412d969e31aa04cc12d013104c62fc813086630cc41994419883211aa219c41908d1002620c8008872710641c9404b8866012a216c42d009510be217804a81c30384025445d88ba012a06ac0d50095036606c804a81bf037c025445b88b6012a241c483009511fe23f804a88a7114c025445188a2012a227c44f00951136226804a87230e44025438f871e012a323c73701e119162fc8510865f0a4c19744098812246a23cc05713390066277801885bb0c9c16e40878812021a04cc479013118b62738c6c8bf717ec40f462785122842189c5f706251896495840e85ef2f8417b408389f2020a05cc4ef017118761918bb4817f177405f45ef87020fca1b8cbed06e10cce1c08332813f102404f45ed89ce2e3a2b2c4ef0ac917ae27788e08bb7176c3b145e98bb626b22f3c27f14b117965838a128bbf15cc52145dd89de1cb22c7c2930b1d02ce0e380b28bb315c45db4081810203da2e2c781031d170e30e80d682fb02bc0be436b86d6103a047c08f084517065d5833e86ab0d540c745bf9596103a2dbcd11065116a6503840e8b4f2f5c20a45a59a1a0ca22cfcd09031d167667b818e8b37268c07b45919a3a0cfa2c3c997071116064ba80d68af33014207456b94be035a1a5c119069512ae5cd843084e30084206814304e1122e2ba8b5084e305ec01084aa844f29d42ab82590ad609c413b87cd10b6122c428802109de089a245c55714ea15ac138885b16a2122c2ba456b94ea155c12c880704f61f1c2bc856b101200841aa84ab89de30841138d93095515e653a855702f60d522b5c3550aae09c413d87c7014629d412c8c20891729d42ab825904e209dc3e680a31842216a113c17b091606b41138a26812b13fc35580948ac3206c207827110c50a16416826b0fb10046008828482d300440b442a180220a820e0c0110381156e008877e8aaf0044518455180221d922a2c01115ad14f6008876c83b700440ed453780221dca0fec01103f90dfe008837e8417004410541158022045223ec01108f905f6008817c8a4300446a9451b80222a3228bc0110c4d142e00887708a0700445dc45018022336a049c011012513ee008875289ef0044681419f8022067a279c0110e010dd6008837489d7004462144e580223332271c011192513860088cb289b7004447344d780223362267c011197d130e0088c82894f004466144a38022327224fc011196112460088c84890b00445c0445780222fc221ec01112ad0676008819c886b0044570443180221ff2214c0111149108e0088860882f004446142a780220a9a20ac0111065104e00888c8881f004446743fd802223521dfc011082d0e26008888686df004440c434d80221f7a19fc01111610b7e008850a8593004446b410983520a6c01240b7802232cc057c011015e)) (q (ReplayFast.packedGroup 6 0x1d240ad8329061a193c397861b0ac616ac04cc4e701ed015e1ce845100ae035a014c02901ae011c19b80ce807b010401e8418805300a42e3807f881e002407640578c5e103a014c057071210dc0048423008e042c20b850b067e2d3c22887490a5e14c406b84e50bf211dc065815b06520c34327822b0e5e186c28785670cca1b7c37186cb0d7600a415a81b703b900a616880290b1219a433c83df013201fa0adc0470a060bc416081bd0372039400240cb8bf22a0202bc169021500260048389021605a408580090712015c52480f68013015c085804707aa0024065815b095e0f145f6835f051211f20adc0090a4e042c065860f0a1604e40ad40cb8012015c08580cb02e2129417d81390aea063a0b8c10b01961d2410f804700120d840b88bec819710dc00483d50216011c29380fb0a16103c0c780cb09ba13f42d78bed01ae04e41b0835f043e0964144827f02520d341b784cf08ee26ec55b86c706521b1435e841c8253113c229804280130f5402b810b0a4e00241e281c1025213cc257850b16ea0d2c1ab874112d20e3469b83b7075907060048171831e032e08583c50a4e15cc05885ab09ba142a004c0cb0712002417c817080130e24085800902d311840b84009871200242938169188a05c62e6850a82d3172463a414f827215d2004c0570216304c173845f029e0022067cc31031d032e023810b17c2032c1b782f9019d04a625784f306ae1e5a065c4e50596011c085852701960ca460982eb0a1607ec2188129069a002403d8273086e0e9c4dd86d102d219740b884c482530dc40c740cb845e011c5f680570216105c29382ab04562b6436386a101962ba41a681410512331c5d9821f000a0c0c05186770251032e1ea82cb0e820f2c23284af095205040e0834d15aa10c202bc10b008e105c29380570a160cfc5a7852f0a62035c2f985c90b960e241b784e504260b2c1758329045630fc2de868b0dc21aec0f580cb000a28d45e3834d04b201ec23440cb8be611bc23f82b7055e032a109c60f0e92126c24c80b1043e0ee45f6836083d7172c1b785c907120c8c10c8cc7069a01ec16582eb0e820ca41e58d2f058a129c260846880af171c0b4840f0216011c293818f0b5e09bc02b8483024204944a18a1d06de17345e381eb08aa28d41c482590c6e0ca20f5c5cd146a133a083c3cd01ed002608580470a4e0c6c59f850b0012041c1548c49058203640f58043043e06e414b800507720edc21641eb8636041c1608c4900820f2c10981ea8013149c59f80470a16042c0048107967e03c408386ff09ea088430e8384858b086410385b0820f304c1e581071a5e063a083cc1307962cfc07882c5095e04e41ab8106858b304c18d82c506a625843b4812509ba16ba162c3cb12ce16c401b84dd0b25084e10c82030b61002608580470a4e2cfc285831b18920b04004821f043207ae0e58a530e89002618d8361027e04e4004831b06c204e408381eb02d216b20f5c05b0d02080c12b8d5b0589041e14b80050ae6063a075c3470009011e083810b01d6011c0f585c7081e14942938213089e114c6098043043e05a435185b506a21c72109c047020e042c0f585c7081e149428a85270426138c0adc16902b5138e241847b827211f21a3c3c508fe12ba154c0df05850a8e1a68213876603da0f5c107008e03ac08585270a16114459f4107882e011c1ce80d70be6288c28a8389082a042c293842301260aa41b78557045207ac285833f08a214a429785310c1e0b2c083894d0545041e11484930a721a3434e868b0dba26cc36186af0d42090c083824483d7011c1ce80d7180203b63178422819f173c285404781da103c02385c70a55011e023842301d603b420785150712105c2fc84150216124c2ca85c70702172c19f80d71446024c1b785570a5e14c411486dd13661abc36086a10bb6096c15185390d1a1a7406782cb020f1eac08381ea819f0e042e58a230b8e0aac293860f086e10541c48423067e0dbc2ab85f9045226cc35087070dc214bc29882290546141434385f9019d083e0ea8213158907ae33f834703d6083a023c0eb01da103c28a8389082e17e420a810b0a4e0bac2e385cb0c1e14ac1b784370e9217bc2618229043e035c4d986c7008e05044dd834c808f08a40018361052e0c1c2b1804688370bac3078749043e2f3c2da86a30b421294189c0030009056e2d7818e81db03dc189810b0a4a105c20a85150712051c21f80ed01ae288c29685f908360d342e78b7506de11bc0ad441b871210fc20a8b4717fd0c4e07685ff08790ae6183824682b708a420d85f9150903b629280eb0702042a075c10b0a4e056c0e880ed0a1603ac27e818e81d7288c06b80ed081e07440ad81fd06522fa428a84150216105c18885bd0d760ae428780eb17790ae61888603056103ae34587310b7a1aec4d986c70a6614d428781b50c061804493846f07120c4c29c80eb07b6133c5ba80f68567097c1a640ed82b6042c0e881fd06522fa420a84170a4e171c19f82b3098603b41ce845101ae183c16585bd0d760ac4493850f01922ef4237842e81db03b4159c3070622306406b40ed8b7a1aec298852f0bfe16541a1849305660ae415880ed0a721cd432842b38bfe16541a184930566035c184c3f5031d0ace2878bbd08f606d433387330ca1) (q (ReplayFast.packedGroup 6 0x39e26984e908da10c2070c5f301bb14340148510818b1d242a984651822063c07b84e7079a28842da81d50659029e18d8181049e095c14480a6816b0f143ac8929038e03cc17483b5163a12ba056c759125200fc1c9404181b21d64070401981ba15442ab80410032039c2cd815b031d02a611080a9016a13a40c74083863e1eca036c1a9048d010602082590aae1544073859b01ba020c06b80ad09220e740108141081a1a94062806d0206106424383c7021902b62cd80e70aa2155c20480dd00820702041c0dd0082103c3158412808300642ab80410e82183c2e480410aae154407380190b3606f40a480dd06de08a412c84db0e8206f41ce84330276040c1af86a514ae0c841f680970652130c29e85fd155901062a880e70b36008402083a3074e070a020c5c90aae006430782eb008200fc2a880e70b3603740d580830736063c2c8858701ba0ca42ab855101ce00640de802102920dbc114825909de130c1fe80ad00522fa461f89b3127a1bb40b783dc835706ac2a880e70b3600840e1c1c309de0e0a0d5c5c90355070e06e818e83570374020818f0aae154407380190b3606f45c8860f05d6008412c84ef038602b605685230f1e06aa0e1c58701ba039c2a8859b0aae00640de853d0986183c17583290852156c26d839d087214da0dec1af186e2da41e38740825706f41c781c9009610b4090812a80a32d8c3d3851d07220e3c1a88005182601420dec57d0379062e0c5851c82b702e402c815a835f317c307821b0e91062e1c7804282d305740b4881c80bf062c02f40dd829209840ae881d01ba07720c6c4510c1d03760a4826102ba207406e81698c66203a06ec1690b35006607385510aae096400c80dd0442043c2cd416f846612fa082c221020a1d0a087c02109fe043c0f281ae81cf05241f282b306dd037606e80e701ed04ae00281c3073d039e0b7839d031a156c2fc80dd0032156412c85570aa2039c214814906de08a420985910a4e130c29e868b0cde26cc36e86e912221b1c36a81d1025617242c383fd08720f6c24a82330b3212e20e8c39d0d0a10e41f783eb07b6025c6c4418d81ba155c0c6816e838310a42098643081d06360ed818e81cf0084073416f8aa2008400c855704b2136c073c40d01ce04260a08607018902460a080910ab1039e0108141081a248c0368cab024a12b45838c531a5102460ef855d074a069a00cc149003209840ae881d0122077206ec14904c205740ee881c8123057440e854b17b50066293814906de08a40e08581144600642a5853f01f6156c04886130729024629380190a96103c0e0858104b2155c2a8810906de0524114825f1446153c2a6853f01f608841a6813b03a2156c24f8063059605bc302867d06a20ca412e872f0d5e039c0c6861b0b9a161c0488af311f102462b381b3012210fc22485050d0e1a4c06880dc82df00642a5836f029208a40e08a2301f62afa00cc1c1003213aa06ec16f049500660a4836f04be0d3408485510aae0964108855505fa078c00c846718be085400289d10246248c1e840198212078c6ba80f702920dbc12f834d0aa2155c01084f9031e037400c41e38aae05241b7825f069a084409d82fd04b20d7a0e0c5c70aae0424280855104b20704110854d18fd07062ab81090a0205241b7825f069a154412c849102820d8c2f28215000a2d2464384af074a0f42084c1c10211077e10d81e718bd07060a4815d04c203dc0a4815d04c2063c2c28ade82130704084849309b504260848581038207763188ce8821310a42ab814906de097c1a6814100b2154412c810900da103407b410585fa04120e0c1490aa2155c12c822109ea152c0e081dd03be0dbc214825f11e20d320efc5510aae08840a4825907ca0984478880e83bb1604249849e83a30c1c188835b18260ca20e0c15d04c2263407b41498292166a05ac22116621a8c05a41bd872214720dcc39108fe10b20dbc38f085906a63a082fd05d61d0c61b83cb057e2c1457c834882e3105431883f5106d03160628a630959052620a83e502e220a40a486330b01062e46584ff0442081c0c585730171056e27f822100b60f0c1e4818a829310541f285510042155c12c815b044213fc46580a9131a06bc340804912ba05245988c7f0a96367a0adc41507ca10540b8815b105105c620a816919d215442ab825902e206a41e3829905dd06a61f28551081a008441684ef070d069e3a484b282e3103412c85510042155c0a08989024601b20b4c3e50e9a15420adc49309b60574324836c823b08bc13a84aa822f20d4078884c80af11dc02b410b8282133a014c02903a1033e228842c808f03842174029831e00a42858047151501fe08e8256808f00a40048571087900a601485270216183c0238b4f0012105c03f82f103c60bfc0ef83290b8e0dbc19f80cb0862121413684e9034e06a414680248197108c3af86a109ca2b6203fc10b020e149c014810b008e01fc2d885b50aea131c59484af024e2e1203fc52702160024014860f00fe011c0658217000a033c093812512ed033e2578117023225da065c527001202646bf407f80b60f142b985b10b56077c27482228053149c0148653031d015e2f9830d0d36186a014c04702162d3c20b810b0012108c014846f00ae17e40c78499086e149c06b84e500fe) (ReplayFast.packedGroup 6 0x49609985cb0032172401588cd110a22bc4188817045201d4460815902de15140fb8189025a248c0928c86831300ac175831f0c1e0b0c069873882df17d40b1c22902dd05660158047109205642a281f701d3120c074842f188a035439c41598baa01da03ac5f3124a1fec5bc807500f61f740a0858a829323cc4e0413390e618c443c412d919a20c442487dd06222cf206ec8b5124a2002015c5c70055030e1cd8392810329140c7407d9ae2144a022c5f904522a1a015c02b054200ac2e483fd00560dfc04080450b9600ac113815d0a2e02bc2b8828f12da030c26f89c10e2217542a38ad90b6d01160158081033e0114015837e808b00ac040839d008a17e42a34045805602042e582270baa057428b894b0ae20c1c02282290dba070c35784d312fd0116410864d105100ae04080450056058c0c7402b810201140a48045082e00ac0c785cb003217241c48423010205741ce81a106520b342fc84150452130c01c846907ce0f5c14e402b808a063c02285cb003202041ce85c90712108c0ae83a103420c1c19482cd0652105c2fc841504520cfc26186dd136619bc19584690d5e1b1c35086d300fa2b8c4f580dd02b204cc01540458102172c2e48227008a2d3c0b182c9025a34e44e0412d8102172c0ae804518ee0cc4212822b17d229f2022c045025a172469c412d808a172c0408227073a04b40578b5913b604ec164816f94fa2702096c0450b9602040ae82270baa0e74096838113b62fa436e871303562704603874d10dd04b611385d5059203d64e087111b1605bc4d94045808a0fc42e488530102068467181a5025a0da2022c081179a06845f484250b96276c1d08307044e17542e48045025a0da40e0404582ba089c2ea804510b2217c26a833305790116113818913b6192c5f480f5124a21cc3fd840d09de01120d2c64b1109067e05785168313216432588ae82c71d2c1d08585066d0206040819e82ab117422d8b7e826f14c40aa40e988b606da068c4d312be1512040c20b01a2035c040818f0b960dbc2e3842302c60ca4186822b01d10206068818f026e0202065ca4301ed0206068832901a2082c20b85c7067e172c1b78081188e032c218413781a2063c068820b0b960dbc2ff8c0301ae105c2f980570052020462381a50862183c608818909a604da0d2c6090aa6172c1b785ff1806105c2f98029188e10c409b84d313da132450d8573065904de0ab84b90dda1bdc07b86bf1485041e62388be81a3171c06888bf0416020406885c911160fc46238801020e15ac45a85cb12de2072068c5c701a104c64e085190e2610dc4ad8aed0c1d046e2fa87130e221a0c36e8931055a186a068cc990416020431a88590b96201c11385c9011e311c4ca87ea8127076c22887430c1203640d281c9085d0206105808101ae024c06885c7082a172c1b78229031e03a619f85cb06de1504211856902c6147c194818b0362128416682b109a613a435c85a3086103462e38081031e020419f80d7082e024c2e483890846288c08d81fd065217cc20a86dd136616f438386af0d421aec37080e90b960dbc00c82cd04b6176c16b875f05760ac406881b50d2a1a22074c1fd065217cc23b80990262159c32f81b3147203a422080cd0471046e04080d7082a024c2118a230416172c00c85cb06de08a419f84170be600a407386dd0d5e291c0b684cb0ac615d45de847703b502062e3811b0b9600642e481370102219444588b5109e20742e183f113821c4c4ad875f0b062002040c11b0b9604dc4ed80191446172431a818b011e326410585410ad2272c4e084d30b560f3404041378416046c09b81638ad215045b1816b0e92183c60883cb0a8613a40b1411b8b8e046a09bcc99117d046e08d88bf1932046e10580811446172409b848f17d2046c432888b116a20dc463884f07e2099411685fb16fa078a08dcbe909ce0f342e48635091a023c410822d0b961b7400c88070d5e29b461481df02da1f3422884cb081a0774259811b0ae904de040820b09ce0f3451185c90b96175c00c85df047a00140ed813703be222c45a8837118e08a42fc8b79124a01ec0f1c8010e9a1f8a0efc6350bea2164410847704521c1c49286d70fd61d3422c41dd895212bc59b842e826f0fb42678137096212cc305866083b711440eac0df090610ba0e4c47f0009033e389895909ad011e22880470392120c23f88ef019e001417980d9034907262bf857d039207462418004808f11440e488ef008d07262bf857d000a037c217418b8bee1422067c7390315011e22880cf071e3044021804701b22a8a0e3cc7b00de2c6a061c94b0516177419b83c30185070e2ea801d139d070626f89ce83571abc47641a996be1c4a0c0c84915b223020bac9a50af605d416f84c882df17e445b40418082037c2b74149979a063a09dc5fd0a1103d65f488490fba03d441841118b761082086c7cf04f62142083c86504f22002081c85104ca208a079c141080a266a034c11100d103860c0825281bb17e406e40c58bf21434014866f0da6191204cc4150c22288c19481fd177d015e0c78099020e031419487490aa6114421b85b50b56087c2b184230c22139402b40c5831e1d242a984650be6184428680291822171c2e5833f06de0314511841504521a2c37d80e10ac6039c2d6841b041d))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc631401f80560bac0c083510ce2001200dc02b008a1724084817300e218442e580b900360bac1558221022613a400f86730be6313c23a88ad105e110c3ed84c9010615d200fc045021201c42e5802b0b9202e400d863302e620a402285cb101e08a4084801d00562de448981050536007c43540b9803a2fa4089863310d621f42ef80b9034d01c6084802b008a01c40ba804500e2044a00fc02b044213fc4b4805f0e82007a0b9c02b008a311c0ba8045188e05ca0bac2a510dd05ce08481138c66227a084c61100560114029833f082e17cc2e483890226105408485cb06de08a4383893d15d20d34036c14100da018a084c18f082a0e24022802b00a6105c214853d07fa04242b18427020a172c1a6836f0cb6110a084c53d031e01140158053082e17cc00480990b960424082815b079d044e022802b050e12740c740458b8e002c022818e821310541b7801900d101f62fa81aa80cb002c0c7404580ca01140cf84da808b002c032807d082e1724005841508520e241fe810901ae0e742e5804502b904261ae842880fb01940ba84da80cb01f42f5806480fb01f4032840d021101f600584150b96006401583f501ae0dbc03281ad0052105c08985c900d317cc1a682290712133c03d86dd0b7a2df403e86d50cba01a41888237039e05ca0d6c34d0b960dbc20a8229003200ac1fa80d70b920e24267807b03ee0164067832918520c443578b2f126a11dc58480e8835711dc55641a798ce244c5bc4189905a06243ec417f80560bac0bf41a182720c941b1418980f608a43914073845201cc5bc418180560bac0a8c35106c10356015813908a210bc1a480d50e8503d6274866f164624440b684bf02a20152038c02b0ad215042134065801603da023c4391529002e2e580078b8e011c015815d0baa002c08e800701ea06040388be903121224212822b0b92133c36e871300c906260c0802b008e03d400383270c4232f45a9898a8303002c07a802b008e001c4c583270c420ee40ae8545073a31742e48b8902ef189c44f88810fb210e432a40f58056011c003898b064e18841dc815d001604742ea83f5137e2d9c002801d0242019432387110302011c0ae800b023a00ac1fa801d00ca1c4c4ac8007064e2d9c324837c800f011c015800707ea22e40158047000e0fd42e48d3901e9001e00381a1117103f61fd896e800f011c0ae800b023a0e7400e80650e2624d409780fd189a17244e9800681fb15140bb8831118217e407e4177823a0622097c02b07ee26fc1ce857b17e604bc6b58004801700ac023800b033e05dc5b0419f80560a1c009409180560a1c4c5817b04a9002e04888b9008e0574048883104520064015839d0baa0fd41fb8175114600744c788c10bf21b745568713013627043ee84d30a420084240800a8123011c2e4819f1846069404880f5808e308c0d282c9003205741ce85d501e90696331802a82eb00ac1fb89bf07ea15ec3ae83f317e613bc002817514490686324889f033f0064023815d00560fd41ce81898c9200742ea889d10522c5426a8229139d011e02384da82e32fb4354416f80560c6c5b941638fa209dc4054125905228b43ea4047824a011c2e48cc08213042401541338eaa12aa096c0cf0afa0f0447781a6819f00ac1a8831716e61d240674109804206f414d810881230fb40158ce30122133a092c0470c62172457240478b8e011a08ac07b15b227d2068c02b05d60c6c50c8b730c1e0a1c0608114819f062419c407588a206e2023c04700ea22fa048c091037901d622580478b9200ac2e580cf00ea233440e80d1024a011c12c878b02f62752023c8b509aa222c4e0871312b2256c0968046824b00ac18d83170e920492096c5d502590496015873714320494144820c825b029409d86dc808f00ac26a881d092617fc228804701d2213c09682d704a212ec0a9802f0a31034646688b509aa207401585d5118e14a406889c104b228640528be916250346389871112b22b64577884f001a200203ac0cf0b9601d4318881702c6047203ac0d10b92033c2e580750c62221440b816f0e262d94099416f80ca058e2f5887282671754389871112f227a404b8125159e2122092c02b18960bac18d83170c1e34f4112811594561ce203ac9f90b92033c2e586310056221440b88c1024a21cc21b8075022a0a2414387dd0a8a1952068c0cf0b9603440998451005603a4096811d0bad04ce06780d108a2172c3188259102e047413b817b0fba21cc01584ef07a600840de81ad0ab903464fc80cf0b96172431880d0825b0a1c0bd84d081a311442ea8885102e0494460804701d221240c58a61045603444e74125805621cc03a811504560a1c424854500ca1fec175871302ae0ef430740cf8b96172400c80cf086e049444588cd116a135428c41258b92033c2288467005630dc21b85cb024a05c441841258056049439c80190c6200ac4428817168e1f740d785450a3104964fc80190c62221440b88c1045201d443940cf8b9600642e4802b02660494067812d111620dc45a881d0b862704389895902de058c09d82eb0312183c0fb8527153a20020b7c5c313821c4c4ad893512b2124c2ff8047109e0b5c07481f704a212ec0a98159805e0f62074c0e9005504b63188124819f04942e580190c6222d426a80cf1381) (ReplayFast.packedGroup 6 0x74a01dc0070056007c01d8141048200642fa89db00ce2054423831101060fb44388b750e1202ea041cad1145d019e12089db0bea0184033407f805605041d983cd09ce02ec3a482091585019e405880507e217ea01dc241003217d401580070ba608a42678924803f001c00d802b003e050401d87e705122e8c1d987ec8077001c015801f028200ec415828917460ecc436403b800e00ac00f81410036019c12c811d0075019e003802b0282019c1f8882505122e8c038c3b319c5019e26c8a2f0e2625644e3802b0282200c144803b97460ecc404401f8bea001c00d802b0266007c3f387e50fde1f141ff807b16f2307439b816f0fee00ec26984df083607a42ef874301a6001201dc01b00761f1200fc01b0266001c00f8067115a220c40a88470fb613641ff81570456270448c89b680cf001c00f85f500ce1f1c3eb87cb04560182033c007003e019c408887f10860ffc08a406d84560ffc0d489c080cf006c09984cf09b228bc3898959126a04dc4ca880b100a2784639804788821414388897908ee0c2c336811a808b00ac2e98006803f006c099801f115a220c40a80450fb5007e00d8133003e1f1c3eb84d9099e25ba00fc01b0266007c401882b104a011626c83ff12dd007e00d813300560c6c39b816f003e204443f886d079a00ec2698c07047a106c0fa820d143900ee1ff8066803f006c09984cf00561cdc06485d7145e1c4c36d895b12b2136401582eb05560d0c2ff81570972149c297860f03a610dc08840078b96001a004c4711555001e2e380070036002400f803b025e063a01dc39d000e0cfc1b78009082a08a400d84310052105c2fc8aa908da104c2698985031d007e003802b003e014c26d401f800e035c1b78009082a006c00f80d7082e17cc218833f04522aa4209401f800e002420a836f067e105c0c785f3005208a40738044800f171c2e480070012006400d801f073a007401d8541008e01b40f885d70c6601c2036c54100560bac0208b3f02aa0b1a023c0070076150400e80090032006c44e87f31052203c43e8157145e08a4389893512b608d416588f70c1d00ee00e801f073a002400c801b00560d0c2ff803b00da22d441b881d100215ac44588c7045227040ab85fb0d9a1c4c4ac895b008d01b600d8009003e0e7400e86330075011e0e984b88077006444e87f31052203c4548a2f04522c3c4e5401f800e002400c801b0056007400f85ef015e276c5f480330ae2132426989ce8067301c4e7401f8066002400c801b007615ac00f403b8c6600ce00e80090032006c44e87f310522c54407870d145d007e45a881d100203f444540098b96171c015801f00760024175831b0e6e05bc0bf8289041a28cc12b800306c2053410f81ca801300cc01d80090056007c00d8047064e31642e4873d02ba252c2bb8c0702ed011e00d804717d2007431988b5103a1e2c40080a51249011e5f4801d113a1fcc4078c6704ea2492019c03b0012007400f801b073a00cc0f88be90bae047411580470c660372023c01d113a24943f9403b801200ac00f801b0b9202bc2a0804705d60c6c39b816f167e28fc05980f91682036c2b7803b00fd011e00e801b00da22d440e878b111620042b58047109d01b6319884100da203a038c8b5111620042b5804680db006c08e801d0c6622743f9887d09b2011e0ab8130801300ac00f836f067e002406b83271296063a004c009003e00ac02984170be610a402383290e6e1724064838902fe10e41448973069a1d6c36f4047801210a400f802b00a6105c2f9824104562b3c61f86d50dc217241c480c50872011c1f0856712e6033404e404594a20e52004c01f0056014c0198009065100ce01582eb06361cdc0bf80d901be0a243a18145167e0d8410f84b4801300ac00f801b0862055c029841700122b644f3401f8b8e002c00d84310056151419f8cef1316172c1b78157003e00a420b84b90dda0b7456c81210c8e0ca200fc02b13160c9c31083b9073a10a400d843117121724313838907e60d3421c832904e608ac49d401b8056006c26184e5094e0fd4048401b8b8e0114015801f054a006c43c83f510dd007e2e580450056007c019805f90de0fdc4a5840b16b500ce022801b006601b4015801f0bde2fa40ae85c90106007411084ff12d226343a0805f00e226fc1fb8201000901c60c4888080bf00ac082805e803f020c00e8033008a006c00f806d005622a441b88c7103a11c411485f90e0e1b5c0388d768107011400d8033003e01b401580d70a7a105c2f785c90bf20ff40c18105015101b60578582803f00cc00d802b008a08841ce85cb0946172440e888b00da02e419e801f010622fa05cc8370452035c022802b17d22de403d87e300e322fc43c810502b501b6022817d033100ce00d804500560884143810700560924193803305b9006e022802b0c2205cc00d82a500da01c42e483bf10de00ac11084e9142e106c00f86071389024e01582eb01260632038c5cb021211dc0388be9008a00ac00d82a50c2205cc036851b0442276c5ef84e9017205b4266811f0ac6082409c8bbd13320c1c1e5874106c102e64ed80190a3601f436e80b90db10426022861102e6006c036802b054a088422885c9077e21bc2748a17138a001406ac48301a901b6036802a81731abc2f488228107)) (q (ReplayFast.packedGroup 6 0x18441b40658006002c41a87e100c308a43d040578006206c314881c800f001c01b40538c5e035a01bc0030879001e003836f008a00dc2b480ca808b088414381a1091500de001841707120d3419f840f004603dc27383cd006e16cc2d5821f0abe0ea40ca4037899e158c2ba8325027200dc241847d027a04a201bc07b068a1a9c363403181be138c0ec8128800f001c3c38879005b000c015c62910ed001e001800719e621da00dc22109d22682003c4cf001e04cc003801b003f000c46988b51002231c0ab860c8037003c0998003001e006c00f86291165007e00184cf07d218a43ff401b8006133c0a388b30af225bc3ff40078006133c40d8811028e001a007c4e7044205ec14381a1023d001e09980070fc9002e07d80038b96171c00780030baa007c1a6800b003600ac01883f5137e130c144832705ba04d4016403189ca000a00fc0030baa1a1400185d506de006c218833f02ae002c2a289a70052007c00185d506de006c21882730b7210a44a8839d09c9007e00181a509c9002e001800f00161392007c4a70005002e001802b16aa130a001c5c70b96000a003ca2f0e26256425b40038b9200ac003801b0006002c218836f001e007c12c801904e60d340a08037006210aa01bc02b146a011400d8c4507a60b7c1708064803f003c001800b067e0dbc00d8545003e00dc20a800b000e01d406781a501ae062c00d8431031e014c293846c80a711440748a6100ea0014067802b188a06ec0954037800e01d422880e9000a00ac5f680370512331c0fc824e806f001c03a800b019e0ca411581a501ae062c00d843102ae00dc1c4401f800e003c001800b003e0ca406780530e92181c0df8b1880a700ac175800b0036034430787390a9204fc5a6818f054e014c206812c80a7033c2be802b05d6183c39c813f003615240ce8b4c803f000c0058007001e069406b8389067e0dbc00d84310a8a104c00f805300c20aac2fa805680c3001c02284ce80a7001c115801b0016069406b843102ae104c029834d008a0aac2fa801b0862015e23b841508da165c04c405380f626dc49c8b08808b00ac3038c3700360504144836506be030458c8bec8077066c4db401f8056001c007801f0e7204fc018801b000615245a6852700160dbc0d280d70bea0cfc2188545007611b420a403b845617d41c48157051200de575834c803f000c005836f0456001c00781a501ae17d419f801b0862055c30782cb05b5003e001800b067e0dbc0158007001e035c1fa8064801f002c209801b086213b420b40038056001c00d800301fe014c00f803b001e20043f287ef00ae001c01b802a801f00ac0038003007603fc029801f001e204443f804500af10dc28c40458056001c07f88b5007600de02281f100a600dc1f68076807700ac029801b09a60e64603401f80360474030881c801f00ac001805309b2001c02281f10a8203fc007801f1116055c1f88130801f00ac0298007008a07c42a080ff003600ec00740458056150459f80cf0e9215b4477403b81060fb401b8c370e92087c203836506c2334c01d8341054e08045ba8ce2807700ac10984b1078a2fb201bc5410056183c62283cb160212a409c814b06ae00dc002400f8ba600aa001c02b000e006c007843106de0e2419f800308a203540c7803b003209cc033834d0e8218240a083cb1a5e03aa01dc00701260ca4228801b0862105c01d802a8007105c1c4836f003610c4003802b008a035c02b800304e60a8a022c007061200aa001c4170bf200a400d84310056001c0c7805700760ca459f82090006105407384c8800700ac1758743027e000c104831b0e6e05bc1c68121014e07d201dc15704562b6435089b70545003e003801b001e0e7404981f1008a0354038803b100212ac03b87e48077001c007804501262fa41ce801b0076057c00f888b014a04744be806d0a4e0632038c4d304c6301a01dc007001e018406a804508a200ac01d881110fe01b40c682090e8604fc1a388ab000a08645d4836080db001c06a809303e2124c00d802b0bfe1d04304839700da1c4c4e084d3180e15d45e7406d926a256c0a982d702b1019e228802b031a08243a1813f068e2fb41b0838d04320742030c01b005604742e9404588a200ac03884ce8077001c04981f117d211440158045045625f436e85270e26311451783cb07da042c259400f800e006c015800f003e0474033803b10021fe43f785ef07ea17e460e806080cf006c007801f023a001c01588ad10fe22d42fc85ef169e0fd44ed806187e200ca01dc01b001e007c08e8007005600ec1148061118e17bc1fa8507027600ca030c2290bf2018201dc01b003e0474003803b0056222c5f088248077136400f83f112dd007e0ae881c801f00ac003801b0c2217d400f800f0fca1fbc11487ed079a1e843e28141076610340338c3708ce1d240588743043e125c2c98b0506c1003e00f8241003217d4003801b007620444568dad10fe003c421809107e201b40194091800e00ac17582411b5a006400d82a70fae0de41ff803300fe177c436407f86a2001409c835e801f001c18888ab001e01b64368067881a01fa007c00700361f5c03684df079a003a01dc01f048200642fa803b0556175c11480670a0e1c12033c22902ae136401583430bfe11b44d9852f0d42) (ReplayFast.packedGroup 6 0x26001800b114e00243f0402180060054248801f02f21bac2d2815d004218fc45080870fe50086001801f02ba005424881790dd6169411587ff0006002c1b58924802b007c0108073011e15c41c084e9009a0fd44a5861f002a121c3ab40738042190400f815d000e023c1c0807310ba20e404387ea80e70e0403e8072810f1d8449982e280e717543f6887100e620ea010c003003e05742ea80cb010e13dc2df80d5138221dc00184ef00420812043c00b000617541c08d8f009a276c06986dd1b3e1abc043879f02da0c02043c38113b613a433a808702da0152065c003003e001c06583f509ed032e00180cb06d221da065c003013b21dc03ec4010139007e001800709c213ac21e807d0c52207400f822110f210041d7401f803e0fb404e887880fb000c21e84eb09c21754003881b11a6033437988350452033c2f088770196009422687e1013601f2067c00309d610f437985d5019e03444e040cf8006002c40d870d10690336001881b087a13ac27080070ffe033c1f483ed10ee027627383cd013a033423181e703c216cc2ba81390715033e00180ce81bb07dc19a8b6681ab002c00180d51189036e39380d980161a2a06ac7130e221b7456c8229022d034e0018571003621da051ca05013f11dc5164087800620d431282b904850086003829b013e248c01084090ede028c043800481a321dc0128204819f149c43b80cd89ce02741e68ac308c5032e4eb814f0f0501de1e2813f00ed0276273840107662f5401185750bda28a410c800480370f3427385aa800f006c0c78003000e1244001801b081e001c275808f87ea065a030c0030921006e00180070922000c003801b09ed017e00184f68037001c00d875100ad006e1fa801a8067000c275401b800613ac003c0030016017c00c801b081e0e240038429088a0dbc01980af01e200a419482d9049a181202fc003000e05e400d80f700360e2400383fd031e000c005840f085211141b7833f00ea0e7405786eb00520ca416c8ab70c0a0d3439380250d1e1d8421840258de6023c0ad401b80be089c00c806110120474437801b004a05ec245832515a5017e030886d000e018431d8033015e019c04e805f018b000c0bc40bb89d215c41108a0f0b660ec430f4061800e0184113801904b202ec08e827709fe088424e8033064e329c4d58bfb13ca1f6205dc00302ba1382030c00300c22224003863f10f9018600180070b82000c0038179000e0184059c0030b3d01d600184e080c3001c1fe84e7000e05a42ea80330ae21bac059806100e201d43898a2f0c7e1fcc05d87d480c3002c0018061124a1ffc05dc08f166102ce001822b0b4900ce00184e1000f001c019818e814f000c1158472811f088414d810e8067001c440800710de000c00580b31166175405380070176190442c815d0cea047404780328177000c0ae8dad045603c442140b3800e21bc00380a7016602ec60386750e2902ee05380b3000e02ec047c00307da02bc1e6839d099e19040478b69097a00f43a340bb82ba0e7421f86550c8205743ec885b017619d44b787f681771d3408e40b98c5222fa059c003000e22f2053c007012722fc034c62900af000c45e4007800e015c034808380ca03da034c05701ae0dbc19f800709ca03dc034841501061d3407b84e50862055c2b4841504520f3427385ab0a4e002c05340838006002c114833f081e00a431789b308461bb439083b3086e18141658063062a10c2034c05701ee13943c380030016015c1b7833f000e020c2188157081e00a420b806900e60ca404984fb13e60042058c229076610dc054c00b121901a6001800b04b2103c0348431086a0ecc049843706520b6456c8d2a814f1964337409387660a241b8831b0bca2882039cad90d421d8202bc00700ae0194039806681230fd442c40738c8201941fa885080e3002c36e40658ae202bc273840d079a0b542d985ab169207843a384a880af000c03283f1012601c40498057012201cc314817d0b8620044e0851902ae1c4c30087ae812701cc001878710ed01ce1f8805700e60246048822680e701cc0388003001601cc0a380570baa001c049809d09d2311c21e862904420a6c123883711e20c1c1a8822901ea213a04ec14709be0522049c0070e9a18a400f407380ae001c00180730ac2024600c8045023901ce00180730e9a21da041c28d00d101ce00188b30af22ddc3774069801e09c2003c0030016001c1ce815d015e0e042678069081e0e241a68029065210fc03d82d912c61812034c003000e133c2b880af02ba01a443f888902c6051c1f486410fde214c3c1886680d3002c1ce8571070202bc0ae80610c8201a402689db00ea1f243e6878300e501d600587a080d3002c0308147026601a43eb87cb0f8a08ac4be4069887e2adc32a884309b21fa2030c00300161f84426807b04562de2003c00309ca001c00c8061081e0cfc1b78389069a035c20a8231084601a42b480750862088427484270b660c641e2813f00ee333c194407785d2054203ac0030452103c0ab803b01ee10fc0364069801608a41a684cf0052105c03486dd16fa186459c40718c5222d2036c56909ce0f345148543060a08640218129027e178c1a381d080cf000c43b4061800e000c02b806100cb222c314888880c3002c03286290fc6))) (q (q (ReplayFast.packedGroup 6 0x4c45a4021800208b401088c70bf6200408882930f0608841838b4b0ae90086022888b00da170c010404389ce15d42d78a2901d6086410f8043000a0ea451b405380021e0c0a7894080a3007400c800f0c5a01f426780130c52200444588b50ad628bc5d88712803b0314000801d00a2017431f80ff020a1f54055810880a3006403a8b550189005e00b85e6809b000402e808d061d006600c80fc808b1744000403b864e02844b24039813600e200cc0130031008621f85188033043c04980210002024c2ea884501662f84416822d00e21c4c437801913810086603886f0cea02ca00cc05d0b89004e2e780018026000402f4015864e01aa009c019002a0fd40094019800200ca00ac00100c1004e00080fc800f07540dc8004800300040098007022a005421183750ae2014a00ac001044e001e00a80130002006402284ab000e1d5434f836e800f000400c8013002a011412c80550282001c5d9807d080a03cc01380c70286022c2ba800500860f1410f8afd09662c1c61a4015818a000400c801316aa01d2009c00106aa004c00a800117c20062009c00106aa0054000801904b2004a00ac18f102601d40008277023a089c3ec822100020064123806302822fb41bb83c509ea001c202849709662c1c2d840018002005452284a7002a00045228020804b15c41b483cd017e0b5441e4021821e00540008081002a00040348015000229140288025002a05741ce8021009a01cc2678881105a1f643fb843f045201ec04d8655007606440c989de80e71edc4378141079a10341d984bd160e07fc1b0404d8042014400a815d073a19d41c08ce3009a1edc1234069948a015a028c01500022914059403d8c7e21aa012c01502ba02bc1ce80f10042009406880a700520ca41c482d9087e036c0394025802a000452280150042057402b839d01e2009401e84cf009b2b6c422403d93160a240a085f0804b18fc44f401589ca00dc026881d007a008400a883711160244114802501ad013600a8021007a013402880d106de0d341c48bd10829014626780510c52185c05b80cb01a6100c36a893501f1013600a803d004201d4026836f07121054114847701a210fc06c8112809b18a40668107016e034c0588066804b0fc421f80a8802b00dc0008075004a07bc192804509ba013400a89ed01c90136000802500aa0084267803d00d20244026881c80d3133c03b862900d20ca203bc4cf019a007c07c822b01be1b1a034c36f069a2adc1c4405583de01641b8405180a218a4066822901a5014631480cb167a034a026c84f0fc62adc445403d80ea0004012804d01a2035c01e805101d900f6026836f0002009403a806901ee034419482d9045617341c4803d086e1b3c02a403d8b9a120c06b80d1007a18bc23d842280d300040f7802480ab0d3401ec03d006d0136000802500ea013401b80518b9a01a40288031863e00c2028c4dd0aea014409f805480d3050402881d5089e068c094405189ba15d402880558a9e16ac2d683cb11e9014622982e9068e0c4a026c037009a207442780a5000201443f1809105b21734592888a80a301340008075004a00f443c404d804a01d401b80010c52019c26e83cd0bbe08f40028139090612bc22981290a9e2b0a01ec3cd16ea0ecc2418453025215d41674025917e01a40c740218b9a000200ac4dd0ad218e429f80510a3a059427880c30989000600080150042129c02684c28043139400ac01506de03440008021004a00f41c0832904ba1abc02a836901ed01561c083290ae2108c274804d082a2e845064025802a008418480008043005406b800106de0cfc0688007007a00dc04c86f3004a1054194822900ee008420b834d022203a430a853a804b00543798415002a03441b7825d0d5e30a41a68001000e009402a405b80b615b414b4055845213a411080d104ba0c443578243048a2d0c0b68097069a015420280f318be040422340e786360b0204cc07d01ed01de2b4822109d2109c2d98077063100f600a818e800300541b7833f01a210a403a839d0876018406280af0052000425384c30dd61bcc194843105b21d8447180728003029c07386e10001002e00580988007000c01e40958006025208ac0030ac10006001800081e3000c0784039801600e2008c00b0021044e0058a7e8223002c5be410f80060a7a085c0030b7d04260058aaa820f000c2d441058006169a07fc0030b4903f6001859c81f7000c69d40f98006353a07ac0030af103ae0018b2a81d3002c33740e780161c1a06fc00b1365035600188c481a7000c41a40d18006103a067c00310c50336001881a8197000c3f040b78006222204ec003114d024600188d2811f002c20f4087800622ca039c00b0c0900ae00187fe803f000c4264015802a22ac00180150b3e005400f815d00061674001829f03da000c00580af116e22f40a385d5180e1fdc17186f50cba285442280f108da20b200fc01f002a02e2010c06301e6304a00fc003117a00560018015116617043148641012222d200ac003002a007c05b8490803f000c00a8bcd09d610f42b4801f0f0600ac0be401f800600545e684eb087a001c03e8cf3002a2f34003800309d6027421e40158006007c1ce815d002a12440bc86eb0b4a008405d86f3004a169c00e80090c7e097405586d50249) (ReplayFast.packedGroup 6 0x540008521008a009c02f80070012000426980050076007c02e832107ea01bc519806b009e314c1b34027800e0374004402180660056003800900aa00dc6798009000e00ec006c05300e9001e009810f000221bc60382c90012024c33a80148003004c0108001000e017c03083f500ad001e00280210196011405b83ff00120004078805913821c444bc80d3073a08741c0809c800300dc0198021000e009c04880050196011405b83ff010e01d4006802f005601c4517871112f200d400080d2806b0084002809f019500be01080090076014c033400d8926008406a80050196011405b83ff010e003402480d300b200ac4e087130e3225644a989e1026e24d400280cb016e0ffc639802f01de01e401a4007800e00ca006c0090076003401e4007801200ec0108091000a032c02280b707fe021c03a800700820004015807101a6028c5174041803200ec00f804c8003002401d803d06360002003c0410776001a013c05700430024010802700e6065c0308321074101ce0108027001201561c086eb0189008603d8629116a01d40198037004e001402284cf00922004010877d145d0126004803b000a13a4039801f044203ac0e3837900fe01542b9804880f7002403a80330c52009c002856902fa05ac0108007008a133c445871b1381016e05a80ac807b00140048c4901ce012c03781d70079009e00480b900b6009c0cb8061064201ac35b86230772080c2c64027808a00140138009017203c453284cf13821c444bc83810c7e0014055812480b702bc07e4027808a02e40878009000a00ec00f805d064201bc035804f007a009c02d8a1b0c41016e057866300c10136026822100fe04fc18c805a80330c740e2806a800b001400c805e800310440004073865e0002035cb71000101a60b3800080c7261c000405d928a000202ac58f0001013e6408000809b2504000404b84fe0002023c8e9000100f611f800080770b94000402d85ea0002013c1610001007e1498000803b0a540004019803200241c080050189001e09480010082001a00cc005006d001e0258007071e0bb2002c0010b9e0024002801d0032000414a82e5073a25141908b7103ae030411f835b011204d4335401d8002002400282e500320c843d48060803300cc002c0010012001400c81cd003e0074039401f8002002400c81cd000a01d411d86290de100160028067000201743168056800b00040048019039a1744172801f004e137c01689c10e2624d403a83e3009e0012016c0010ba2338a00fc001001200640e6805d003b08ec03a40198002002414a82e506e601d400ac00104420b944a28321192900260048015003204340008009003200540168187050615940234019802a017c0048015003201540348009002a006400e802d06d201aa00cc019003e002400a8102803f005402f80150e9a031200cc019002a017a00cc019002a00b400e809500bd007600a80c4803300b4147886e802b00b400a8009003a2994038801917c2007a00cc009002a0074038863f0031007e31e807a803b000400a802d073a002400e807312ca0c3c0228097013a02dc0838439140611aa00ec015005a002400e830f009a1cfa00ec0150012007431f801e803b00b4193800904b20a4200ac02d003a002401d801507ea0a1200ec0090076005402c863f003900ee000808d00ce0004046803d00020234016806310dd0056000802d002a00ec17b80fc80770004016800904b200ea016c02d006501ee3ee827d0ff500b601b807b005a0024378862900e501ee01680930012096403a807713c618a402c407780020884274808d0ba2091c1b98c1f0796012469f8575024e13ca039c02b04d2034a02cc0d304d6032a016c0370126002412c80750de600b401081710ae627bc004825913b200040a086f3010a2412016c09300121bcc016862900e1005e00087870086016400b402d812618b40164071805609f4065406b9ac21fda02ac0cf04f200aa023ca5510b5001600085d10432087c0128129000a340427940398002038c0a08bb3004a12bc2278129183e087c1f1402588fe0742010c80104fa1f8a00fc7f304d220a200ec82904d61f5200cc7f304fa1f52004c019003a007c023800900be01840338001009a032c1fc85cf0baa042c4e087130e2201c44bc822d0042034a004c047003a006400f80670baa002406780c5004a0da40328051019600e4069400980022d54069805d01960fe41fa80090739011e00e80670026000400e8033006e01d400c8091003e011c06980fb00ba08b408880ca808f021c0228107016e1754007862d0f0e00ac07a80cb01aa28bc3898959126a04dc4f08c73008e10dc316804509ce138c1314021802a00041ce89650042025c235809c80430154000401d80420074034c64110a1008600e8021007b18f443940218042007400c85710d6e00f2031c3f50175015613f8327137211e40f9400580020a541f181410432087c1a3835f000a048c24180bd09e6022451d404f8c52013a010ccf3003b00740cb8019003a00841fa8456804300cc00ec0010032139c00e83cd00420154057857106d2009416a801b0b6615940328b49107a07841ac833b02321d1c23e4055804200da028c2810001008600e801907ea000400e8019008a014402e84cf0c52213c3f188370042)) (q (ReplayFast.packedGroup 4 0x288401d807e80170014000800909ce003423b8007002a003c20a8045071210fc2b48783145210c410c800b069a100c1d586d506521b6c02d808f030a03245fe8351008d002e004856909ce150c00e8b7504de018a003c001002a003c022800d00120fb4267801d028203dc59084e716ea0194001846f01ae001c3a385af0036049c2b1835f0076002a003c001008a0024267801d002a03dc1e683ed02822c84475806516ea139c03b800f001a15a40038543069e018a00ac0050002003c26180450712003421f800907fa01d437581fd0151003e00080f7001e0024028803706d20312007c00101ee0024273862d16aa27b403a8017001e008a006c39d006e000407b800100320d34022800d002a10541ce80d7001201b400f84310046099c0218031065207f41888110803f0034004806d00320114029878306f600b42ba874709c50066000800d01ee00741e68b75076623ac012401580020024025800d00721bcc0708023002e03da006c39d00e90026000818e800f00641e6803b003a2da45ba807f00060ee41da805b0e9e00fc034400581a200060008005000e004c0854007801200341c080070189003601b80078026001400480070dd600ec00080f5001a019a002c013000a001c00080090a8a015400280010c5215aa002c0130042) (q (ReplayFast.packedGroup 2 0x2bc1c0802906520b4c4d78010801f000400380450012133c041800b800600da003c0c50007000400480150006245406b4003800203dc0008005001a11dc003800f082a01141c4843f00060d34501840280070014000800b002a0f34004800d000e003c2618045071210fc00e83b3000623ac054874703fa) (ReplayFast.packedGroup 1 0x1001200141fa80028003000403040058002017a001c0330003004c0028001008a0e24006843f0006108c003800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477972 : (runProg 6 (evenMask 217) (s2477972,get4 s2477972 0) p2477972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h64 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477972 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1150 71),Z2260,(R u64 Z3172 64)⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R Z4117 u51 51),(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1403,Z2411,Z3433⟩,⟨(R u70 Z676 70),Z1528,Z2693,Z3830⟩,⟨Z939,(R Z1847 u99 99),Z2846,Z3979⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,Z1207,(R (R Z2301 u37 37) u41 41),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z503,Z4142,Z503,Z503⟩,Z1421,Z2472,Z3563⟩,⟨(R u71 Z727 71),Z1564,(R Z2750 u125 125),Z3873⟩,⟨Z992,(R u70 Z1944 70),Z2895,Z3997⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1322,Z2336,(R u64 Z3277 64)⟩,⟨⟨Z576,Z4158,Z576,Z576⟩,(R (R Z1476 u89 89) u125 125),(R u122 Z2581 122),Z3615⟩,⟨Z784,Z1586,Z2781,Z3908⟩,⟨Z1041,Z2042,(R u122 (R u121 Z2974 121) 122),Z4013⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4099,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1379,Z2367,Z3351⟩,⟨Z625,Z1499,Z2676,Z3739⟩,⟨Z882,(R Z1637 u128 128),Z2805,Z3946⟩,⟨(R u70 Z1099 70),(R u122 Z2155 122),(R u64 Z3069 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4051 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),Z2264,(R u122 Z3202 122)⟩,⟨⟨Z459,Z4121,Z459,Z459⟩,Z1407,Z2422,Z3445⟩,⟨(R u7 Z695 7),Z1535,Z2697,Z3839⟩,⟨Z949,Z1851,Z2853,Z3983⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4069,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1220 57),Z2311,(R u64 Z3265 64)⟩,⟨⟨(R Z526 u107 107),Z4146,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1427,(R Z2482 u128 128),Z3569⟩,⟨Z735,Z1569,Z2754,Z3878⟩,⟨Z1000,(R u70 Z1950 70),Z2904,Z4001⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z4086,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,Z1347,Z2346,(R u64 Z3281 64)⟩,⟨⟨Z580,Z4162,Z580,Z580⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3708⟩,⟨(R u65 Z821 65),Z1615,Z2788,(R Z3916 u36 36)⟩,⟨(R Z1051 u69 69),Z2049,(R u122 (R u121 Z2978 121) 122),Z4017⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4104 u36 36),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1384,Z2377,Z3373⟩,⟨(R u6 Z635 6),Z1510,Z2680,Z3760⟩,⟨Z896,Z1731,Z2833,Z3954⟩,⟨Z1105,(R u43 (R u35 Z2179 35) 43),(R (R Z3103 u123 123) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4056,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1187,Z2269,Z3211⟩,⟨⟨Z469,(R Z4134 u51 51),Z469,Z469⟩,Z1411,(R Z2434 u107 107),Z3488⟩,⟨(R u7 Z706 7),Z1547,(R (R Z2721 u37 37) u49 49),Z3858⟩,⟨Z955,Z1892,Z2857,Z3987⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4073,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1277,(R Z2326 u125 125),(R u64 Z3269 64)⟩,⟨⟨Z552,Z4150,Z552,Z552⟩,Z1450,(R Z2486 u128 128),Z3578⟩,⟨Z761,Z1573,Z2760,Z3883⟩,⟨Z1004,(R u71 Z1993 71),(R Z2909 u128 128),Z4005⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4090 u36 36),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1371 u89 89) u123 123),Z2358,(R u64 Z3290 64)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4166,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1484,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3715⟩,⟨Z845,Z1621,Z2793,Z3926⟩,⟨(R u6 Z1076 6),Z2060,(R u122 (R u121 Z2982 121) 122),Z4021⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4108 u36 36),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1388,(R u43 Z2383 43),Z3382⟩,⟨(R u6 Z650 6),Z1516,Z2684,Z3778⟩,⟨Z925,(R Z1743 u97 97),Z2837,Z3964⟩,⟨(R u7 Z1127 7),(R u43 Z2226 43),(R u57 Z3112 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1198,Z2276,Z3231⟩,⟨⟨(R u43 Z481 43),Z4138,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1416,Z2463,Z3512⟩,⟨(R u71 Z720 71),Z1553,Z2736,Z3863⟩,⟨Z977,(R u70 Z1935 70),(R u64 Z2876 64),(R Z3991 u36 36)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4077,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1293 u58 58),Z2330,(R u64 Z3273 64)⟩,⟨⟨Z566,(R Z4154 u51 51),Z566,Z566⟩,Z1454,(R (R Z2563 u49 49) u58 58),Z3593⟩,⟨Z775,Z1579,Z2765,Z3901⟩,⟨Z1032,(R u71 Z2004 71),(R u57 Z2922 57),Z4009⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4095,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1375,Z2362,Z3335⟩,⟨Z616,Z1488,Z2662,Z3724⟩,⟨Z863,Z1630,Z2800,Z3934⟩,⟨(R u70 Z1091 70),(R (R (R Z2138 u34 34) u41 41) u58 58),(R u57 (R u43 Z3011 43) 57),(R Z4026 u51 51)⟩⟩,⟨⟨⟨Z434,(R Z4112 u36 36),Z434,Z434⟩,Z1393,(R u43 Z2395 43),Z3415⟩,⟨(R u70 Z668 70),Z1520,Z2689,Z3803⟩,⟨Z931,Z1839,Z2841,Z3972⟩,⟨(R u71 Z1142 71),(R u43 Z2233 43),(R u57 Z3122 57),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1152 71),Z2261,(R u64 Z3173 64)⟩,⟨⟨Z448,Z4118,Z448,Z448⟩,Z1404,Z2412,Z3437⟩,⟨(R u70 Z677 70),Z1532,Z2694,Z3833⟩,⟨Z942,(R Z1848 u99 99),Z2847,Z3980⟩⟩,⟨⟨⟨Z188,(R Z4065 u36 36),Z188,Z188⟩,Z1210,(R (R Z2302 u37 37) u41 41),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z506,Z4143,Z506,Z506⟩,Z1423,Z2474,Z3564⟩,⟨(R u71 Z729 71),Z1565,(R (R Z2751 u113 113) u125 125),Z3874⟩,⟨Z994,(R u70 Z1946 70),Z2897,Z3998⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4083,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1344,Z2340,(R u64 Z3278 64)⟩,⟨⟨Z577,Z4159,Z577,Z577⟩,(R (R Z1477 u89 89) u125 125),Z2583,Z3616⟩,⟨Z786,Z1587,Z2782,Z3910⟩,⟨Z1043,Z2043,(R u122 (R u121 Z2975 121) 122),Z4014⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4100,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1381,Z2368,Z3352⟩,⟨(R Z627 u69 69),Z1505,Z2677,Z3741⟩,⟨Z884,(R Z1638 u128 128),Z2806,Z3948⟩,⟨(R u70 Z1100 70),(R u122 Z2160 122),(R Z3076 u58 58),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4052,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1158,Z2266,(R u122 Z3203 122)⟩,⟨⟨Z460,Z4122,Z460,Z460⟩,Z1408,Z2424,Z3467⟩,⟨(R u7 Z697 7),Z1537,Z2699,Z3840⟩,⟨Z950,Z1880,Z2854,Z3984⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4070,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1223 57),Z2317,(R u64 Z3266 64)⟩,⟨⟨Z527,(R Z4147 u51 51),Z527,Z527⟩,Z1428,Z2483,Z3570⟩,⟨Z739,Z1570,Z2755,Z3880⟩,⟨Z1001,(R u70 Z1951 70),(R Z2906 u128 128),Z4002⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4087,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1348,Z2353,(R u64 Z3282 64)⟩,⟨⟨Z590,Z4163,Z590,Z590⟩,Z1481,(R (R Z2642 u113 113) u123 123),Z3710⟩,⟨(R u65 Z824 65),Z1616,Z2790,Z3918⟩,⟨(R Z1053 u69 69),Z2051,(R u122 (R u121 Z2979 121) 122),Z4018⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4105 u36 36),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1385,Z2380,Z3375⟩,⟨(R u6 Z638 6),Z1511,Z2681,Z3763⟩,⟨Z897,Z1733,Z2834,(R Z3956 u36 36)⟩,⟨(R u7 Z1116 7),(R u43 (R Z2193 u41 41) 43),(R u57 Z3106 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4057 u51 51),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1193,(R Z2270 u107 107),(R u64 Z3219 64)⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,Z1412,Z2435,Z3498⟩,⟨Z709,Z1549,(R Z2722 u49 49),Z3859⟩,⟨Z967,(R (R Z1900 u69 69) u97 97),Z2858,Z3988⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4074,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1283,(R (R Z2327 u105 105) u125 125),(R u64 Z3270 64)⟩,⟨⟨Z553,Z4151,Z553,Z553⟩,Z1451,(R Z2487 u128 128),Z3579⟩,⟨Z763,Z1575,Z2761,Z3887⟩,⟨Z1013,(R u71 Z1994 71),(R Z2910 u128 128),Z4006⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4091,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1372 u89 89) u123 123),Z2359,Z3320⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,Z1485,Z2647,Z3716⟩,⟨Z856,Z1624,Z2794,(R Z3928 u51 51)⟩,⟨(R u6 Z1077 6),Z2061,(R u57 Z3000 57),Z4023⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R Z4109 u36 36),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1389,Z2385,Z3384⟩,⟨(R u70 Z661 70),Z1517,Z2685,Z3780⟩,⟨Z926,(R Z1744 u97 97),Z2838,Z3966⟩,⟨(R u7 Z1129 7),(R u43 Z2227 43),(R u57 Z3116 57),Z4040⟩⟩⟩,⟨⟨⟨⟨Z141,Z4061,Z141,Z141⟩,Z1200,(R (R Z2297 u37 37) u41 41),Z3237⟩,⟨⟨(R u43 Z484 43),Z4139,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1418,Z2465,Z3519⟩,⟨(R u71 Z721 71),Z1561,Z2742,Z3864⟩,⟨Z978,(R u70 Z1938 70),Z2886,(R Z3992 u36 36)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4078 u36 36),(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1295 u58 58),Z2332,(R u64 Z3274 64)⟩,⟨⟨Z570,(R Z4155 u51 51),Z570,Z570⟩,Z1457,(R (R Z2564 u34 34) u49 49),Z3596⟩,⟨Z777,Z1581,Z2766,Z3902⟩,⟨Z1034,(R Z2005 u99 99),(R u57 Z2925 57),Z4010⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4096 u51 51),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1376,Z2363,Z3337⟩,⟨Z618,Z1492,Z2665,Z3733⟩,⟨(R (R Z868 u2 2) u17 17),Z1634,Z2801,Z3936⟩,⟨(R u70 Z1093 70),(R (R Z2140 u41 41) u58 58),(R u57 Z3012 57),Z4027⟩⟩,⟨⟨⟨Z437,Z4114,Z437,Z437⟩,Z1394,Z2398,Z3417⟩,⟨(R u70 Z670 70),Z1522,Z2690,Z3805⟩,⟨Z933,Z1841,Z2843,Z3974⟩,⟨(R u71 Z1144 71),Z2235,(R u57 Z3123 57),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1153 71),Z2262,(R Z3183 u58 58)⟩,⟨⟨Z450,Z4119,Z450,Z450⟩,Z1405,Z2416,Z3439⟩,⟨(R u70 Z679 70),Z1533,Z2695,Z3835⟩,⟨Z945,(R Z1849 u99 99),Z2849,Z3981⟩⟩,⟨⟨⟨Z189,Z4066,Z189,Z189⟩,Z1212,Z2304,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,Z1424,Z2476,Z3566⟩,⟨(R u71 Z730 71),Z1566,(R (R Z2752 u113 113) u125 125),Z3875⟩,⟨Z998,(R u70 Z1947 70),Z2898,Z3999⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4084 u51 51),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1345,Z2341,(R u64 Z3279 64)⟩,⟨⟨Z578,Z4160,Z578,Z578⟩,(R Z1478 u125 125),(R Z2590 u113 113),Z3620⟩,⟨Z787,(R u64 Z1591 64),Z2783,Z3912⟩,⟨Z1045,Z2045,(R u122 (R u121 Z2976 121) 122),Z4015⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4101,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1382,Z2369,Z3355⟩,⟨(R Z628 u69 69),Z1508,Z2678,Z3749⟩,⟨Z892,(R Z1639 u128 128),Z2808,Z3950⟩,⟨(R u70 Z1102 70),(R Z2165 u105 105),(R u122 Z3092 122),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4054,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1181,Z2267,Z3204⟩,⟨⟨Z463,Z4132,Z463,Z463⟩,Z1409,(R Z2430 u107 107),Z3470⟩,⟨(R u7 Z701 7),Z1538,Z2700,Z3841⟩,⟨Z951,Z1881,Z2855,Z3985⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4071 u51 51),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1229 57),(R (R Z2323 u105 105) u125 125),(R u64 Z3267 64)⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,Z1439,(R Z2484 u128 128),Z3572⟩,⟨Z745,Z1571,Z2758,Z3881⟩,⟨Z1002,Z1952,(R Z2907 u128 128),(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4088,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1353,Z2356,(R u64 Z3283 64)⟩,⟨⟨Z596,Z4164,Z596,Z596⟩,Z1482,(R (R Z2643 u99 99) u113 113),Z3712⟩,⟨(R u65 Z830 65),Z1618,Z2791,Z3922⟩,⟨(R u6 Z1063 6),Z2054,(R u122 (R u121 Z2980 121) 122),Z4019⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4106 u36 36),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1386,Z2381,Z3376⟩,⟨(R u6 Z641 6),Z1512,Z2682,Z3775⟩,⟨Z898,(R Z1741 u97 97),Z2835,Z3958⟩,⟨(R u7 Z1122 7),Z2223,(R u57 Z3110 57),(R Z4036 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1194,(R Z2271 u107 107),(R u64 Z3220 64)⟩,⟨⟨Z473,Z4136,Z473,Z473⟩,Z1413,Z2457,Z3501⟩,⟨(R u71 Z714 71),Z1550,(R (R Z2726 u37 37) u49 49),Z3861⟩,⟨Z973,(R (R Z1901 u69 69) u97 97),Z2859,Z3989⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4075,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1291 u58 58),(R (R Z2328 u105 105) u125 125),(R u64 Z3271 64)⟩,⟨⟨Z554,Z4152,Z554,Z554⟩,Z1452,Z2541,Z3589⟩,⟨Z771,Z1576,Z2762,Z3888⟩,⟨Z1019,(R u71 Z1999 71),(R Z2911 u128 128),Z4007⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4093,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1373 u123 123),Z2360,Z3331⟩,⟨Z610,Z1486,Z2658,Z3718⟩,⟨Z858,Z1625,Z2796,Z3930⟩,⟨(R u70 Z1086 70),Z2117,(R u57 (R u43 Z3002 43) 57),Z4024⟩⟩,⟨⟨⟨Z421,(R Z4110 u36 36),Z421,Z421⟩,Z1390,(R u43 Z2388 43),Z3385⟩,⟨(R u70 Z664 70),Z1518,Z2686,Z3783⟩,⟨Z928,Z1745,Z2839,(R Z3968 u51 51)⟩,⟨(R u7 Z1130 7),(R u43 Z2229 43),(R u57 Z3117 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z4062,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z1202,(R Z2299 u41 41),Z3257⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z4140,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1419,Z2468,Z3546⟩,⟨(R u71 Z723 71),Z1562,(R (R Z2747 u113 113) u125 125),Z3866⟩,⟨Z986,(R u70 Z1940 70),Z2888,Z3993⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1312,Z2334,(R u64 Z3275 64)⟩,⟨⟨Z574,(R Z4156 u51 51),Z574,Z574⟩,Z1462,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3602⟩,⟨Z778,Z1584,Z2770,Z3904⟩,⟨Z1035,Z2011,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58),Z4011⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4097,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1377,Z2365,Z3339⟩,⟨Z619,Z1493,Z2674,Z3735⟩,⟨Z873,(R Z1635 u128 128),Z2802,Z3938⟩,⟨(R u70 Z1095 70),(R (R (R Z2141 u34 34) u41 41) u58 58),(R u57 (R u43 Z3015 43) 57),Z4028⟩⟩,⟨⟨⟨Z440,Z4115,Z440,Z440⟩,Z1395,(R u43 Z2401 43),Z3427⟩,⟨(R u70 Z673 70),Z1523,Z2691,Z3806⟩,⟨Z935,Z1842,Z2844,Z3976⟩,⟨(R u71 Z1146 71),Z2236,(R u57 Z3124 57),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1155 71),Z2263,(R u122 Z3201 122)⟩,⟨⟨Z451,Z4120,Z451,Z451⟩,Z1406,Z2418,Z3441⟩,⟨(R u7 Z691 7),Z1534,Z2696,Z3837⟩,⟨Z947,(R Z1850 u99 99),Z2850,Z3982⟩⟩,⟨⟨⟨Z190,Z4068,Z190,Z190⟩,Z1213,Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z522 u107 107),Z4145,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1425,Z2479,Z3568⟩,⟨(R u71 Z732 71),Z1567,Z2753,Z3876⟩,⟨Z999,(R u70 Z1949 70),Z2901,Z4000⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4085,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1346,Z2342,(R u64 Z3280 64)⟩,⟨⟨Z579,Z4161,Z579,Z579⟩,(R (R Z1479 u89 89) u125 125),Z2627,Z3707⟩,⟨Z789,Z1608,Z2787,Z3914⟩,⟨Z1048,Z2048,(R u122 (R u121 Z2977 121) 122),Z4016⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4102 u36 36),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1383,Z2371,Z3372⟩,⟨Z633,Z1509,Z2679,Z3759⟩,⟨Z894,Z1730,Z2821,Z3952⟩,⟨(R u70 Z1103 70),(R u43 Z2177 43),(R u122 Z3093 122),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4055,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1186,Z2268,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z468,Z4133,Z468,Z468⟩,Z1410,(R Z2433 u107 107),Z3472⟩,⟨(R u7 Z703 7),Z1541,Z2704,Z3854⟩,⟨Z954,Z1886,Z2856,Z3986⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z4072,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1269,(R (R Z2325 u105 105) u125 125),(R u64 Z3268 64)⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,Z1442,(R Z2485 u128 128),Z3574⟩,⟨Z758,Z1572,Z2759,Z3882⟩,⟨Z1003,(R u71 Z1988 71),Z2908,(R Z4004 u51 51)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4089,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1370 u89 89) u123 123),Z2357,(R u64 Z3284 64)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4165,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1483,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3713⟩,⟨(R (R Z840 u89 89) u113 113),Z1619,Z2792,Z3924⟩,⟨(R u6 Z1065 6),Z2059,(R u122 (R u121 Z2981 121) 122),(R Z4020 u36 36)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4107 u36 36) u51 51),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1387,Z2382,Z3380⟩,⟨(R u6 Z648 6),Z1513,Z2683,Z3776⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R Z1742 u97 97),Z2836,Z3962⟩,⟨(R u7 Z1124 7),(R u43 Z2224 43),(R u57 Z3111 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1196,(R Z2273 u107 107),(R u64 Z3221 64)⟩,⟨⟨Z474,Z4137,Z474,Z474⟩,Z1415,Z2462,Z3509⟩,⟨(R u71 Z717 71),Z1552,Z2729,Z3862⟩,⟨Z975,Z1905,(R u64 Z2861 64),Z3990⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4076,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1292 u58 58),Z2329,(R u64 Z3272 64)⟩,⟨⟨Z560,(R Z4153 u51 51),Z560,Z560⟩,Z1453,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3591⟩,⟨Z772,Z1578,Z2764,Z3898⟩,⟨(R (R Z1025 u5 5) u17 17),(R u71 Z2000 71),(R u57 Z2919 57),Z4008⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4094,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1374 u89 89) u123 123),Z2361,Z3333⟩,⟨Z612,Z1487,Z2660,Z3722⟩,⟨Z860,Z1627,Z2797,Z3932⟩,⟨(R u70 Z1089 70),Z2130,(R u57 Z3003 57),Z4025⟩⟩,⟨⟨⟨Z433,(R Z4111 u36 36),Z433,Z433⟩,Z1391,(R u43 Z2394 43),Z3386⟩,⟨(R u70 Z667 70),Z1519,Z2687,Z3801⟩,⟨Z929,Z1837,Z2840,Z3970⟩,⟨(R u71 Z1139 71),(R u43 Z2230 43),(R u57 Z3118 57),(R Z4042 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4063,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,Z1204,(R Z2300 u37 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z501,(R Z4141 u51 51),Z501,Z501⟩,Z1420,Z2470,Z3548⟩,⟨(R u71 Z726 71),Z1563,(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨Z990,(R u70 Z1941 70),Z2889,Z3994⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1316 u89 89),Z2335,(R u64 Z3276 64)⟩,⟨⟨Z575,(R Z4157 u51 51),Z575,Z575⟩,Z1468,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3613⟩,⟨Z781,Z1585,Z2780,Z3906⟩,⟨Z1039,Z2038,(R u122 (R u121 Z2973 121) 122),Z4012⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4098,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1378,Z2366,Z3341⟩,⟨Z622,Z1494,Z2675,Z3737⟩,⟨Z875,(R Z1636 u128 128),Z2804,Z3944⟩,⟨(R u70 Z1097 70),(R (R (R Z2142 u34 34) u41 41) u58 58),Z3052,Z4029⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z4116,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1402,Z2410,Z3432⟩,⟨(R u70 Z674 70),Z1525,Z2692,Z3823⟩,⟨Z937,(R Z1846 u99 99),Z2845,Z3978⟩,⟨(R u71 Z1148 71),Z2239,Z3158,Z4046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477972 ok2477972)
