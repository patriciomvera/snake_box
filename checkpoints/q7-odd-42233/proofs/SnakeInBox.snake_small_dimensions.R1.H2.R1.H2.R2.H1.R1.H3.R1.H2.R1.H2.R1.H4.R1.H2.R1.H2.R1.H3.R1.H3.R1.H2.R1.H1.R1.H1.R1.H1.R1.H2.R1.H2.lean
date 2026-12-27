import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2156351 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (lf 4228243495) (lf 128107668906183) (lf 66527500755017)) (node (node (lf 98966516727957) (lf 116558433779736) (lf 98966516727957) (lf 98966516727957)) (lf 1396149973036613654) (lf 14698602707) (lf 9445818463007429755056)) (node (node (lf 10537361557) (lf 125357211287616) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 119311307448473) (lf 3449251)) (node (lf 125356406538405) (lf 141300197630113) (lf 9371954918371161194702) (lf 3277119))) (node (node (node (lf 110512261243017) (lf 15301640197) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446957) (lf 5436448837) (lf 128108608659625)) (node (node (lf 118209782161559) (lf 14631108648) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558569) (lf 990909030104334484) (lf 140754200363192)) (node (node (lf 86441664369572614550798358) (lf 123159530176596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12685107381) (lf 122610245066907) (lf 3211535)) (node (lf 127005875364007) (lf 1613893) (lf 123710025212121) (lf 3424585))) (node (node (node (lf 1302673) (lf 11274616849) (lf 1302673) (lf 1302673)) (lf 8855301943827363070096) (lf 6376005711) (lf 136904835670185)) (node (node (lf 119307280507029) (lf 126455917625396) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719541) (lf 66526426882133) (lf 140754602934462)) (node (node (lf 53328528777241) (lf 16107913328) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405495) (lf 121510733455517) (lf 3359007)) (node (lf 128104984289445) (lf 125908377215173) (lf 195720049893444) (lf 3539287))) (node (node (node (lf 1543675923) (lf 15033171985) (lf 1543675923) (lf 1543675923)) (lf 99517816152213) (lf 62128917192781) (lf 925775)) (node (node (lf 102815008792731) (lf 12886425664) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 66526963769369) (lf 17249018097)) (node (node (lf 29139809902627) (lf 17047617648) (lf 29139809902627) (lf 29139809902627)) (lf 7084410014100092207262) (lf 123710025195735) (lf 3309873)) (node (lf 4094009381) (lf 14430101703) (lf 7047274567) (lf 3457381)))) (node (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (lf 11879702695) (lf 128107668971721) (lf 62129454227529)) (node (node (lf 30238247673875) (lf 125354526933016) (lf 30238247673875) (lf 30238247673875)) (lf 100617327796375) (lf 51132995510293) (lf 15168323762)) (node (node (lf 14832378013) (lf 17047224384) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 136904298930329) (lf 3383707)) (node (lf 56627600613411) (lf 9445602264933595480224) (lf 9371954918370892693662) (lf 3506497))) (node (node (node (lf 368669) (lf 2080773) (lf 368669) (lf 368669)) (lf 97318524526761) (lf 13758980293) (lf 136904835915977)) (node (node (lf 117659959279767) (lf 131952670539816) (lf 117659959279767) (lf 117659959279767)) (lf 66524279136297) (lf 1540282755513507910) (lf 17248919773)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 999920078253801626) (lf 3326223)) (node (lf 126456052433063) (lf 55531042086981) (lf 141302345490593) (lf 3342673))) (node (node (node (lf 1695903) (lf 1523729) (lf 1695903) (lf 1695903)) (lf 102266796671155) (lf 778319) (lf 9150634525732254580904)) (node (node (lf 119307817394325) (lf 12483739702) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719529) (lf 53332287348761) (lf 70926621089889)) (node (node (lf 87046200935750735069642768) (lf 126458870415456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372719) (lf 15101305045) (lf 3178789)) (node (lf 6789194545579406164104) (lf 47834058006599) (lf 130307766132963) (lf 3277151))) (node (node (node (lf 46732801122323) (lf 15436226662) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 123709085573321) (lf 843823)) (node (node (lf 102265185861787) (lf 1786042) (lf 102265185861787) (lf 102265185861787)) (lf 7084382990303170461848) (lf 136903762043093) (lf 17248952513)) (node (lf 55528894275619) (lf 35738356260913) (lf 123710025162959) (lf 3473717)) (node (lf 15906218155) (lf 1035945575865450695) (lf 128108608413863) (lf 3408231)))) (node (node (node (node (lf 188423) (lf 1187845) (lf 188423) (lf 188423)) (lf 12819226791) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 47832447000599) (lf 17046896664) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 1531272257522401300) (lf 1693423836756377656)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1423172670715166748) (lf 9150593986187843240088) (lf 3326217)) (node (lf 30239724199971) (lf 1663173) (lf 53332689952801) (lf 3227973))) (node (node (node (lf 1417361) (lf 14362001415) (lf 1417361) (lf 1417361)) (lf 132503030849705) (lf 14832771277) (lf 132506789388489)) (node (node (lf 18143619768329) (lf 12483723316) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023605) (lf 999917878962176198) (lf 17181802716)) (node (node (lf 14966841503) (lf 125358687682646) (lf 14966841503) (lf 14966841503)) (lf 12685058221) (lf 53332555767885) (lf 3162391)) (node (lf 26940786647049) (lf 13758963909) (lf 9445746397716005126304) (lf 3473749))) (node (node (node (lf 139273) (lf 13422362641) (lf 139273) (lf 139273)) (lf 1387141674337476644) (lf 14966972619) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 117659958689846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 53332287332425) (lf 17249067257)) (node (node (lf 123708011454617) (lf 126459138850916) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 14832804045) (lf 3227943)) (node (lf 8560118009301034123400) (lf 12027736546106405347334) (lf 128108474179749) (lf 3408225))) (node (node (node (lf 46732801187861) (lf 2080785) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 8265082710607389065360) (lf 141303419347177)) (node (node (lf 2214830101) (lf 16107651184) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433495704) (lf 123709622509721) (lf 3187075)) (node (lf 55528894341157) (lf 96718788228421268288241712) (lf 140202833862815) (lf 3408183)) (node (lf 12684992677) (lf 44535120437257) (lf 127558852591782) (lf 3441009)))) (node (node (node (node (lf 40134926082057) (lf 13422362629) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 14698520779) (lf 66527500509225)) (node (node (lf 84023517438318590189256710) (lf 105564391079976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558581) (lf 121510330671253) (lf 141303956185273)) (node (node (lf 6375612447) (lf 136352864600136) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 122610379350219) (lf 3260685)) (node (lf 88859811120685952419553286) (lf 1728711) (lf 106390194929471084095537184) (lf 3227975))) (node (node (node (lf 1679533) (lf 15435874311) (lf 1679533) (lf 1679533)) (lf 132504104607913) (lf 15906611405) (lf 128108474212521)) (node (node (lf 84628054252200188107194376) (lf 117659824472116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953443865) (lf 999917328870719638) (lf 15839494332)) (node (node (lf 35736342749209) (lf 17047404630) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211759) (lf 123709890978005) (lf 3424537)) (node (lf 89464347826477860678565896) (lf 15369609413) (lf 1876195) (lf 3408215))) (node (node (node (lf 1187977) (lf 14362001425) (lf 1187977) (lf 1187977)) (lf 103916265447603) (lf 53331750412361) (lf 15906676941)) (node (node (lf 7969822190145161576584) (lf 126456051843126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 48933972287513) (lf 141304358969585)) (node (node (lf 8265006124671624741008) (lf 131956831289446) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866543) (lf 53332690001999) (lf 3457321)) (node (lf 12483657899) (lf 15503794375) (lf 1044961022799544484) (lf 3514795))) (node (node (node (lf 99516339658901) (lf 100065759117336) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973103861798) (lf 8855446076609772716176) (lf 1153054011597586608)) (node (node (lf 6241361941) (lf 116561118134336) (lf 6241361941) (lf 6241361941)) (lf 105015911276715) (lf 123709622493385) (lf 3252619)) (node (lf 125906229469349) (lf 106115691389105) (lf 140202699612367) (lf 3178813)) (node (lf 1433647) (lf 99135754527527676485861384) (lf 66527500755045) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (lf 385063) (lf 128106595147913) (lf 66527500754985)) (node (node (lf 116558702772373) (lf 117657945423896) (lf 116558702772373) (lf 116558702772373)) (lf 101717107957927) (lf 1761491) (lf 1859795)) (node (node (lf 12684861595) (lf 126456722931776) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 136903762026649) (lf 3482023)) (node (lf 125356406571173) (lf 7121298999747529801888) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 92369178460297) (lf 15435874309) (lf 92369178460297) (lf 92369178460297)) (lf 62126769446953) (lf 6241787981) (lf 136905372803303)) (node (node (lf 100066162573463) (lf 123156577386536) (lf 100066162573463) (lf 100066162573463)) (lf 35737953558553) (lf 990910679573102740) (lf 140754200232120)) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (lf 12685107373) (lf 122610245001371) (lf 3244303)) (node (lf 100067236446375) (lf 46734412161093) (lf 141302345490653) (lf 3457353))) (node (node (node (lf 1433745) (lf 11275477032) (lf 1433745) (lf 1433745)) (lf 12282405043) (lf 663631) (lf 9150666052579048063176)) (node (node (lf 119307817394327) (lf 131953475846196) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974313) (lf 48934106603545) (lf 140754602934462)) (node (node (lf 53330676293661) (lf 16644784248) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 14832853197) (lf 3277089)) (node (lf 128105521160357) (lf 125908377247941) (lf 195720049893412) (lf 3195229))) (node (node (node (lf 1220629) (lf 15033573472) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 62128917192777) (lf 925743)) (node (node (lf 120407194837147) (lf 13423296584) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 66526426767385) (lf 17249018081)) (node (node (lf 55528088969251) (lf 17047683192) (lf 55528088969251) (lf 55528088969251)) (lf 9371810785588483047582) (lf 123710025195727) (lf 3375413)) (node (lf 11879686315) (lf 15503843527) (lf 7047274535) (lf 3506533)))) (node (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (lf 12819243183) (lf 7969930299079227113608) (lf 62129454227497)) (node (node (lf 47830433718291) (lf 126454038577176) (lf 47830433718291) (lf 47830433718291)) (lf 105015642742935) (lf 1531274456747122756) (lf 2039929)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 136903761928345) (lf 3178761)) (node (lf 30239724216359) (lf 9445602264933327044768) (lf 1843297) (lf 3522881))) (node (node (node (lf 630829) (lf 1187847) (lf 630829) (lf 630829)) (lf 106114751783085) (lf 14832738507) (lf 136904835915945)) (node (node (lf 1253401) (lf 136350717116456) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 1540282755513507862) (lf 17248919741)) (node (node (lf 14966579355) (lf 17047388244) (lf 14966579355) (lf 14966579355)) (lf 12953559221) (lf 990912328639266970) (lf 3178773)) (node (lf 1384489) (lf 11953868503918762827780) (lf 141302345441441) (lf 3375445))) (node (node (node (lf 1695919) (lf 1523857) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 14027448523) (lf 9150666052579047833768)) (node (node (lf 101715094446217) (lf 105565330604086) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719513) (lf 66526426882121) (lf 70926621089857)) (node (node (lf 106113677910169) (lf 131956428636256) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 123709890928797) (lf 3195173)) (node (lf 8560118009301034123428) (lf 56630687899719) (lf 128108474425541) (lf 3318163))) (node (node (node (lf 29139004497941) (lf 16107044881) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571364) (lf 132505178595529) (lf 1974385)) (node (node (lf 119857371906203) (lf 15033909344) (lf 119857371906203) (lf 119857371906203)) (lf 9150449853405433594024) (lf 119311441764505) (lf 17248821441)) (node (lf 29140078370853) (lf 35738356260897) (lf 140202833862871) (lf 3506485)) (node (lf 11879686309) (lf 1646665) (lf 127558852821190) (lf 3457383)))) (node (node (node (node (lf 319495) (lf 11274616837) (lf 319495) (lf 319495)) (lf 855780697969082534) (lf 8560262142083443753096) (lf 66528037642313)) (node (node (lf 47830836371475) (lf 98967321215016) (lf 47830836371475) (lf 47830836371475)) (lf 855785096552431766) (lf 121510330785941) (lf 1693419987324829752)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 1423171020843745308) (lf 9150593986187843141784) (lf 3178765)) (node (lf 56628540137507) (lf 1728709) (lf 53332555735073) (lf 3342661))) (node (node (node (lf 1679505) (lf 1785863) (lf 1679505) (lf 1679505)) (lf 106114751766697) (lf 15906513101) (lf 132506789388457)) (node (node (lf 84628054252200188107210772) (lf 105565196386356) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339638497305) (lf 999917878962176150) (lf 17181802684)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685058205) (lf 53332555767837) (lf 3227927)) (node (lf 89464347826477860678582308) (lf 14295834821) (lf 9445746397715736690848) (lf 3490133))) (node (node (node (lf 270353) (lf 13422960712) (lf 270353) (lf 270353)) (lf 1387141674337476628) (lf 14966972615) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 14631223350) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 66526963769429) (lf 17249067249)) (node (node (lf 7084274890716363292816) (lf 131956697071716) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309487) (lf 14832803997) (lf 3309863)) (node (lf 8560118009301034107016) (lf 12027736550504854511622) (lf 130307497435301) (lf 3440993))) (node (node (node (lf 83417800140907063963435012) (lf 2080913) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 8855378520966094717072) (lf 141303419314385)) (node (node (lf 4093911069) (lf 16644522104) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 136903762043081) (lf 3195139)) (node (lf 88253503491431971867082756) (lf 96718788228421268288241696) (lf 122610245099727) (lf 3473719)) (node (lf 15906218149) (lf 99135754527527676485877828) (lf 127008761233574) (lf 3457393)))) (node (node (node (node (lf 79790579942186610048679940) (lf 14227767301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446959) (lf 14698537163) (lf 132506789404901)) (node (node (lf 84023517546408279781031942) (lf 109962437656616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772813353) (lf 990910679573217476) (lf 141303956054201)) (node (node (lf 4228112407) (lf 17047289928) (lf 4228112407) (lf 4228112407)) (lf 12953559227) (lf 122610379350171) (lf 3293453)) (node (lf 100617059377319) (lf 1859783) (lf 106390194929471084095471648) (lf 3342663))) (node (node (node (lf 112161730035856) (lf 16107044871) (lf 112161730035856) (lf 112161730035856)) (lf 7084346957107568115856) (lf 8707854109071898132676) (lf 136905372803273)) (node (node (lf 88520954929301) (lf 14631206964) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023593) (lf 1777753) (lf 141304358756543)) (node (node (lf 53328528793625) (lf 15034171488) (lf 53328528793625) (lf 53328528793625)) (lf 35738356211743) (lf 15101305051) (lf 3490073)) (node (lf 97318121824421) (lf 15369674949) (lf 1892579) (lf 3424599))) (node (node (node (lf 1319057) (lf 14362484822) (lf 1319057) (lf 1319057)) (lf 101716973740197) (lf 62128917192783) (lf 15906676909)) (node (node (lf 7969822190145161560200) (lf 131953610063926) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 66526426865689) (lf 141304358969569)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 53332690001951) (lf 3522857)) (node (lf 1417261) (lf 118211393167559) (lf 1062975421309026468) (lf 3375461))) (node (node (node (lf 117108525703317) (lf 12483493912) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103861782) (lf 14430150867) (lf 1085497268139327664)) (node (node (lf 6241624093) (lf 117660629778496) (lf 6241624093) (lf 6241624093)) (lf 105015911276699) (lf 136904298930389) (lf 3285391)) (node (lf 125906229502117) (lf 141300197744825) (lf 140202699612319) (lf 3195197)) (node (lf 3288719399) (lf 119310502125765) (lf 57731273498697) (lf 3375481))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3506553) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 516143) (lf 128107132035269) (lf 57731273269289)) (node (node (lf 116560313417877) (lf 14630977560) (lf 116560313417877) (lf 116560313417877)) (lf 105015777091735) (lf 1794259) (lf 1859763)) (node (node (lf 14832345243) (lf 131954281152576) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 136904298930377) (lf 3514795)) (node (lf 1368103) (lf 9445602264933595545776) (lf 9371954918371161194654) (lf 3408193))) (node (node (node (lf 109961364504713) (lf 16107044869) (lf 109961364504713) (lf 109961364504713)) (lf 91880723694654925561987088) (lf 6241755205) (lf 132506789404873)) (node (node (lf 117658348617879) (lf 125355600674856) (lf 117658348617879) (lf 117658348617879)) (lf 66524816023607) (lf 1761367) (lf 136904768684216)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (lf 12685107357) (lf 999920078253867210) (lf 3260687)) (node (lf 126455515512999) (lf 55530505183301) (lf 141302345490649) (lf 3490121))) (node (node (node (lf 1695889) (lf 12080783412) (lf 1695889) (lf 1695889)) (lf 12550840499) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 119309428007063) (lf 136351522422836) (lf 119309428007063) (lf 119309428007063)) (lf 101717107974297) (lf 53332287348809) (lf 17114579134)) (node (node (lf 53330676293657) (lf 2080986) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 14832853149) (lf 3391779)) (node (lf 128105521225897) (lf 1026937276964864197) (lf 1603338648727093284) (lf 3277149))) (node (node (node (lf 29138736029715) (lf 15302008932) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447573) (lf 101553901283135817486237712) (lf 7584145455)) (node (node (lf 120409073885339) (lf 14228602964) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 123709622509781) (lf 17249018049)) (node (lf 29140078338083) (lf 9371806279240076607646) (lf 140202833862875) (lf 3391797)) (node (lf 11611234469) (lf 15503909063) (lf 6912794663) (lf 3539301)))) (node (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (lf 11745452199) (lf 8560226109437932765320) (lf 66527500738633)) (node (node (lf 30238650343447) (lf 131951596797976) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552530086) (lf 12544200349672429617172) (lf 1693423836756508760)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (lf 35738221977645) (lf 9150593986187843240136) (lf 3211529)) (node (lf 56628003282983) (lf 9445602263833815416992) (lf 53332690051153) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 1523719) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849709) (lf 15906480331) (lf 128108608430249)) (node (node (lf 18143619768341) (lf 17047027752) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542185) (lf 1540279456911376406) (lf 17248788669)) (node (node (lf 12819095703) (lf 14631485526) (lf 12819095703) (lf 12819095703)) (lf 12953559213) (lf 999919527894007962) (lf 3195157)) (node (lf 26940786663461) (lf 11953940561512800755716) (lf 9445746397716005191888) (lf 3391829))) (node (node (node (lf 113261375897744) (lf 12885426193) (lf 113261375897744) (lf 113261375897744)) (lf 33538661720085) (lf 14966989007) (lf 9150666052578913616040)) (node (node (lf 119307280490633) (lf 109963377180726) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184567) (lf 48934106505241) (lf 70926620958785)) (node (node (lf 106113677893785) (lf 136354475212896) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117047) (lf 15101305037) (lf 3162407)) (node (lf 8560081976655523119240) (lf 56630687948871) (lf 125909316706469) (lf 3342687))) (node (node (node (lf 46731190542357) (lf 16107315312) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571348) (lf 123709085556937) (lf 7583965233)) (node (node (lf 119859250954395) (lf 15302344804) (lf 119859250954395) (lf 119859250954395)) (lf 9150449853405433594008) (lf 123709622509769) (lf 9482770504547611443392)) (node (lf 55528357437477) (lf 35738356162593) (lf 123710025162911) (lf 3522869)) (node (lf 12685025453) (lf 44535120453701) (lf 127558852821158) (lf 3285391)))) (node (node (node (node (lf 581639) (lf 12080021509) (lf 581639) (lf 581639)) (lf 1450033) (lf 13893214411) (lf 66528037642281)) (node (node (lf 47832446984211) (lf 100066832859176) (lf 47832446984211) (lf 47832446984211)) (lf 855784546461073558) (lf 121510599237781) (lf 13872528070709319761976)) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 9150593986187708924056) (lf 3195149)) (node (lf 56628540203047) (lf 1859781) (lf 106390194929471084095537232) (lf 3162439))) (node (node (node (lf 1417373) (lf 15033171975) (lf 1417373) (lf 1417373)) (lf 132503030833321) (lf 14832738501) (lf 136904835899593)) (node (node (lf 84628054252196339615170568) (lf 109963242962996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279119913) (lf 972895731106496662) (lf 17181671612)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 1567305453124812828) (lf 3375385)) (node (lf 89464347826474012186542088) (lf 15369576645) (lf 9445746396616225063072) (lf 3539285))) (node (node (node (lf 401425) (lf 14227767313) (lf 401425) (lf 401425)) (lf 1387139475112755220) (lf 999913480378728646) (lf 16175177933)) (node (node (lf 7969822190145161576596) (lf 123157516910646) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703145) (lf 53332287332377) (lf 17249067233)) (node (node (lf 8264866511433774596240) (lf 136354743648356) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309471) (lf 8265136760400524181660) (lf 3375401)) (node (lf 102816082665643) (lf 13893181639) (lf 1062977070778040516) (lf 3473761))) (node (node (node (lf 83418980732527781374738436) (lf 92369177608216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1499191) (lf 8855446076609906966672) (lf 141303419314353)) (node (node (lf 6241394717) (lf 2080954) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 119311441666201) (lf 3219847)) (node (lf 99517413531813) (lf 96718788228421268019740704) (lf 140202699612375) (lf 3506487)) (node (lf 15906349229) (lf 99135754527523827993837576) (lf 1908841) (lf 3482023)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1785861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416605737) (lf 119860593524939) (lf 136904835916005)) (node (node (lf 100615985504407) (lf 116559507521576) (lf 100615985504407) (lf 100615985504407)) (lf 31339772813337) (lf 990910679573217428) (lf 136904835801273)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 121510733439131) (lf 3326221)) (node (lf 127005338443943) (lf 1859787) (lf 106390194929471083827036192) (lf 3375433))) (node (node (node (lf 385055) (lf 2080775) (lf 385055) (lf 385055)) (lf 8855234388183685070992) (lf 1695823) (lf 136905372803241)) (node (node (lf 84122774184073) (lf 123157382692916) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023577) (lf 53332287348821) (lf 17181958366)) (node (node (lf 53330676293663) (lf 15302606948) (lf 53330676293663) (lf 53330676293663)) (lf 1432179870104141854) (lf 121510733455565) (lf 3522841)) (node (lf 92919941079177) (lf 117111747322053) (lf 1876069) (lf 3473751))) (node (node (node (lf 1450129) (lf 1785873) (lf 1450129) (lf 1450129)) (lf 103915996995749) (lf 53331750395977) (lf 1080994217999302828)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 66526963769417) (lf 141304358969537)) (node (node (lf 159431736459299) (lf 17047535718) (lf 159431736459299) (lf 159431736459299)) (lf 140200551833775) (lf 1576312652513787934) (lf 3178801)) (node (lf 3288703013) (lf 127007486189767) (lf 1062977070777794724) (lf 3391845))) (node (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501730326) (lf 14698586323) (lf 1153054011597390000)) (node (node (lf 85837127663781805736280084) (lf 14631305280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 123709622493337) (lf 3350935)) (node (lf 98967590600869) (lf 141300197744817) (lf 140202699579599) (lf 3277117)) (node (lf 4228259887) (lf 119311039013063) (lf 57731273498665) (lf 3408249))))) (node (node (node (node (node (lf 73733) (lf 3539321) (lf 73733) (lf 73733)) (lf 11879702699) (lf 128107668906181) (lf 66528037642341)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 1744981) (lf 1728691)) (node (node (lf 10805813397) (lf 136352327729216) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 123709622395033) (lf 3547567)) (node (lf 30239321546787) (lf 9445602264933595545760) (lf 9371954918371161129118) (lf 3440961))) (node (node (node (lf 109962438246537) (lf 16643981317) (lf 109962438246537) (lf 109962438246537)) (lf 91882494582086001678942224) (lf 14027432139) (lf 132506789404841)) (node (node (lf 963870386419859607) (lf 126455112319016) (lf 963870386419859607) (lf 963870386419859607)) (lf 31339772715033) (lf 52232641372183) (lf 1153058409375531192)) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 999920078253867162) (lf 3293455)) (node (lf 126456052383911) (lf 55531042054213) (lf 141302345490641) (lf 3211601))) (node (node (node (lf 1433759) (lf 12215001142) (lf 1433759) (lf 1433759)) (lf 12550856883) (lf 647239) (lf 8855486620552901755048)) (node (node (lf 101715631349909) (lf 17047126068) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297269) (lf 66526963769431) (lf 2105473)) (node (node (lf 87045020344130017658339344) (lf 125359358771296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117051) (lf 123709890928845) (lf 3522851)) (node (lf 128104984289417) (lf 1630279) (lf 195719848296484) (lf 3342685))) (node (node (node (lf 46730922074131) (lf 15435874321) (lf 46730922074131) (lf 46730922074131)) (lf 101716973625493) (lf 114912858317001) (lf 843855)) (node (node (lf 120409073901723) (lf 14362820694) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 119311441764553) (lf 17248952545)) (node (lf 55528357404707) (lf 1581121) (lf 123710025195679) (lf 3424565)) (node (lf 12684992683) (lf 127008023109831) (lf 1612345848116068390) (lf 3359079)))) (node (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (lf 12819226795) (lf 8560262138234951729288) (lf 66527500738601)) (node (node (lf 47830836387863) (lf 136349643374616) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552530070) (lf 1531274456747122708) (lf 1693423836756508728)) (node (node (lf 14832607389) (lf 14631370824) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 8265118743802991411352) (lf 3227913)) (node (lf 56628540153895) (lf 1630405) (lf 53332690051105) (lf 3195205))) (node (node (node (lf 1286289) (lf 13422362631) (lf 1286289) (lf 1286289)) (lf 106114751783081) (lf 14027432133) (lf 136905372803301)) (node (node (lf 31337759301653) (lf 100067638165556) (lf 31337759301653) (lf 31337759301653)) (lf 35737953542169) (lf 12617996333166656798742) (lf 15906611389)) (node (node (lf 14966579351) (lf 123159664394326) (lf 14966579351) (lf 14966579351)) (lf 12953559197) (lf 1810525) (lf 3227925)) (node (lf 22542605918217) (lf 11953940565911115702276) (lf 8302034753247350751392) (lf 3424597))) (node (node (node (lf 1187857) (lf 12886089792) (lf 1187857) (lf 1187857)) (lf 11363464596172608667668) (lf 13893198023) (lf 16175177957)) (node (node (lf 119309428007061) (lf 116560447045686) (lf 119309428007061) (lf 119309428007061)) (lf 101717107875993) (lf 66526426882073) (lf 70926084087873)) (node (node (lf 123705863938201) (lf 17047486560) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117039) (lf 15101304989) (lf 3211559)) (node (lf 8560118005452542083208) (lf 12027664488512367419398) (lf 130307766132933) (lf 3375457))) (node (node (node (lf 46732801155093) (lf 16644186232) (lf 46732801155093) (lf 46732801155093)) (lf 828761849185206420) (lf 132505178579145) (lf 13577380161131920359472)) (node (node (lf 1286173) (lf 15436562534) (lf 1286173) (lf 1286173)) (lf 9150418326558640242840) (lf 136904298930391) (lf 3162371)) (node (lf 55528894308389) (lf 35738221944865) (lf 140202833862863) (lf 3359031)) (node (lf 15906250925) (lf 40136939708425) (lf 1044962122311188646) (lf 3408241)))) (node (node (node (node (lf 1122313) (lf 1523717) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 120410416455883) (lf 62129453998121)) (node (node (lf 47832447049751) (lf 12483625000) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 119311307415701) (lf 141303956185305)) (node (node (lf 4228128799) (lf 131954818023496) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 122610379350227) (lf 3244301)) (node (lf 88859811084653856798556166) (lf 1663175) (lf 106389051217826615441096736) (lf 3211591))) (node (node (node (lf 1679517) (lf 15301640199) (lf 1679517) (lf 1679517)) (lf 132504104607917) (lf 15906480325) (lf 136904835899561)) (node (node (lf 84628054252200188107210760) (lf 116560312827956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279119897) (lf 999917878962077846) (lf 140753327849660)) (node (node (lf 53328528793629) (lf 136353804124246) (lf 53328528793629) (lf 53328528793629)) (lf 1564735) (lf 1567303803253391388) (lf 3408153)) (node (lf 89464347826477860678582280) (lf 14295867589) (lf 15504023779) (lf 3359063))) (node (node (node (lf 663569) (lf 14228267092) (lf 663569) (lf 663569)) (lf 1387141674136010772) (lf 1712209) (lf 16175177901)) (node (node (lf 7969822186296669536392) (lf 125356540198966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 66526426865737) (lf 17249067201)) (node (node (lf 8265006124671624773776) (lf 17047519332) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866551) (lf 1826911) (lf 3408169)) (node (lf 11678351531) (lf 14430052551) (lf 1062977070778040484) (lf 3490145))) (node (node (node (lf 83418980840616371454885892) (lf 98966247473176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 34638307581975) (lf 8855446076609906933904) (lf 1153054011597586640)) (node (node (lf 4093878293) (lf 109964048269376) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 136903762043033) (lf 3227907)) (node (lf 125905692598437) (lf 96718788228420168508112928) (lf 122610245099679) (lf 3522871)) (node (lf 8707709976289488486564) (lf 99135754527527676485877768) (lf 62129454243941) (lf 3506545)))) (node (node (node (node (lf 79791760605864921497911300) (lf 15033171973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672361) (lf 1679437) (lf 128108608659657)) (node (node (lf 118208171548823) (lf 117659019165736) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136309) (lf 972894631594852500) (lf 140754200363224)) (node (node (lf 6375858207) (lf 14631469140) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 121510733373595) (lf 3162383)) (node (lf 127005875314855) (lf 1017928978064261316) (lf 106390194929469984315408416) (lf 3408201))) (node (node (node (lf 9961593105864873607174) (lf 10201735192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855301943827497320592) (lf 5436465223) (lf 132506789159081)) (node (node (lf 101715094462613) (lf 125356405981236) (lf 101715094462613) (lf 101715094462613)) (lf 66524279021593) (lf 48934106603593) (lf 17181958334)) (node (node (lf 35736342732825) (lf 15436824678) (lf 35736342732825) (lf 35736342732825)) (lf 1432179319744348190) (lf 14832853205) (lf 3490077)) (node (lf 128104447402149) (lf 125907840344261) (lf 57731139018789) (lf 3490135))) (node (node (node (lf 1712273) (lf 1786001) (lf 1712273) (lf 1712273)) (lf 103915996995733) (lf 62127843418185) (lf 925799)) (node (node (lf 17044376608787) (lf 17047142454) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280857) (lf 53332287234073) (lf 141304358904001)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 1576312102153994270) (lf 3211569)) (node (lf 4094042157) (lf 127008023060679) (lf 1892455) (lf 3424613))) (node (node (node (lf 117110136348821) (lf 109961363914776) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835849238) (lf 1745107) (lf 1153054011328954544)) (node (node (lf 10805813403) (lf 123158187999296) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 136903762026697) (lf 3416479)) (node (lf 125355869667493) (lf 141300197728433) (lf 140202699579551) (lf 3244351)) (node (lf 401455) (lf 114912455614601) (lf 66528037642343) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p2156351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dea530c65714bf0cc43594729848a0c5413546fd807e1bf43944a5d88c6167252dc7ad101a1f4252cc5570b391946328803a94af0cac35a475b8e0e1d6a52aca0b13b1294e006800b0b8929461e085d49477195451d4a19869a2862527c3cb0bcd29360cf85ec9497091c1ab8302949315f435e4a4784220132522c7010fa5290e311869e94830b1c35147798ef20c4251fc80d0ec928f640687dc9477195c01d4a39900a28de3ec873a946b0ef424d4a338e021ffa518c7ff10021e1a517c24706360c0a516c321060528ae13485da9453003400484908eb31c0c3ac4a27876e126a512c65b0075288e31582e30d4128861f284b8943f15443584a1d88f612d250dc4f30d3d286612182c1051d27c60da869313e21d6250bc5770971285636386bc8edb1c1c3b64a13865a00ea508c7fd101a1d9412a4a0f84860b0c1484a0d8e0a1eca505c49114131f843fa87b0940f0954502c7b30fb21daa501c79f140320343d649ff85ba1a924fec9b50ed127ee4e5869293f31ffc4fbc8010fe127d62ba84b893e71e8c4f8c7f5100527be3fc875093db1b5c35849eb8782104a4f4c6c707190fd640283f50f4b1c143d249e7879a112425449e58e461e663fc879893c70b044ef49e18c3e17ba4e4c9c90ec9277e195838c93bb0a6c0c782550bce1d8c4edc80f0fcd27661d385c493ab10ac4ea49cd8bb2175c21b86530075260e36c86bc85fb10b40f4803a85ef24ec17e89cd05ee260c242893a85ef0bdc17e893b13af121429349cd85ee0bf44a7893b10c60c94191803b139a14a420b89d10d89273617b894f05e61b1217bc9d705ee0bd44ec42f79276253c43189af06b20bdc35f4521939a252217bc9d91276275c290894f0da21b4c4a6894b0d120bdc2dc894693b324ec4eb852105fa260e4c186b893af24ec242894f10c624ec17e89af06b21afc29589d70d720c9419184190075275e4a786d3129624ec43189af06b21aac1828303041a1a141cb85f3132d275621686b085fb253c49d88630a86151401d832305fa274436289af0a36274e0ea830493a30d6c1ac804c85fb0bf4343893b129e15e420d852d05f61b1217ec93b0a86218c2a2803b0646253c17e83030a361b124e0c48b078e268e1d0839e85fb270449d854310c6151401d8323129e0d644d782fd060e14744d149cf8da61af24e6c65f1295268e4a789a30d79272e3ee89c9901a1ff24e3c097012a270a4e2c7f50fd5270e0c98195131f263c00249a38da6268c4a542fd85fa121429649c19276150c431854500760c8c4a7851f060e0c0c0ea835b083601324dfc063091d26f6128815f0bb526ee1ad857f0d8926e60318254936f200c2e089b58e061f824d9c09104f526c6255848f135b26b43db49af8af615e402649ad8e121eaa4d2c00502e226924d5c543007526a636886c08e431c8440fc02d0e2b1bd438a42f785ee040c17980e7103e0c2c3038863129e0c6c191832111fe00ec45e86cb0a8610641588525130a15e43fe87ff009a1bfc38087650fba1fc412885c102de0e84451843b08ae19bc32f82151292067410948358dde001240fc10310c607d401d84370872107c185860710c220d440f831b064223fc45e86cb05621a3c3fe86ff0eca0944129816902e2018c250892100d201c44d3c005134b00b437789a190121c4a4cec2790ff6266e407876e9333181c2e14983929e039c4318983009a15e420d8524932b1b4435e4983929e0d644cc894f06b2265407288630a4a155c2ba892f13360c0434282450d6a22f436b86d30da223fc4a5894d12ca260c3fd87fd0e121bfc3db87e70fba12a44ce83c7007610dc1cf499b86b2218c0ea82070076196421b8655128e252c4cd894d133f1b4435f499b925e24842608607133612a43db87090ff61a3434986c70d960a5c1c288fe93370f1c4d0839e932b253c07280e710c611f44ca804d0d6a0d6436b86d30da223fc4a5894d133614942ab8575125e260c3fd87fd0e121bfc3db87e70fba267c17f89a38d1226862dd8996933f218c1808685048a22f44ce803b076e0e7c24d83c7097612a24cec65b03de251c10986070b8617040c2816f0742228c1cf819d078e179c4a4499b90c6039c02683591333148c3624995883626524cbc65f1291265623e85250af2253a4c9c3df0961264620d839e931f00fc379880b0e412636390803e93171a3434885ff054a24124c4c4b9078e179a4c3c3df0bd50a2614485f2930b181c34749838d8e12944c2898708fe260a4c3c297054a0aec15e82b111aa228c44388bd08fe259434685f50bfe181c3098949128e24440cf81790042073a4c2c4a50d8e261c14b82a5057a0ac446a8887117a090c34489850d1a12ec4b2807d093a1ab41364987894a1b1c34785f50c0e184c4c2894712221a444b2897107821aa42ea49858bfe181c4a485b7128d260e4b28690930317fc346497f80fa09ba4bec1790bb125ee46085ff118525ce4b5896d12e605e44bcc8cb12ef0aec44a4975924a17fc493497392da0aa41528179113125c625d896509360f044b7c96f125e1374486496f898e132c488496d852e09ac4b5c96911960ac44574969853e0a94459496792ce25544ad85f712bd259e4b389510bfe254a4b3c5f90c0e25624b2c96512ce2474263892092cf134c260892e92cb24a449b84bd1299) (q (ReplayFast.packedGroup 6 0xb2416182cf10a61a544278845107e2b0c1d287fb0ffe20140b4817110ae1c2438087050f6e1f4c39d812110b60a04035802d0e261bc4377800500ca12b41f7c3ef016901ae09f806b01650a064158811009e022c00286ef0de21c4c016806b061e094a090c83f097600bc272847b10c6118c0a2859f0a5e020425040df8b7e0e8443481ab0fba12ec41588110d1a1ffc38087d30fe2268443180df02420a0414b874110a62b0c23188570cde13ac37a8663107e056c0cb8089000a1d3c379c80b0de51d0602f80590c5a0f7c20646f583ba12ec2df868d0ffe1c043e987fb0e121dbc4158811009e2b0c1d2885709d61984331883f10e609e40468337007e1c7c3788713005a050452c4281810e16fc0af882b1022017402c804f0392074c2f4862d090612e44298557074a118c2ce85950cde045407a81dd03fe198439041219342218c25d85bf0d1a2014382873b0ffe1c043f887fb0e121dbc43487dd02be017402c812115da074c31688531586215c2758ae9107d04862df88690356057c25d882b1022017402c804f030a056c0e681c90c5a0a5c4298ac3074a118c42b866f09d607740ff883f032e1d3437887130e9200b40b9806b028202ca06fc9a110c612ec2df868d0ffe1c043f887fb0e121d0434588690356057c415881100ba0164027885b050206140ad81cd039218b44298513074a118c170866f109e07740ff8661032e1d343a787510de21bd437c87130de61c8c0168005007e050c04a80df0ab60cec090428190b612ec2df868d0ff61c243db876f0d16057c02e805b00b20a040438091107e2bbc14b829f03a60344422862d00fa1432577c85b02be12ec2df868d0ff61c243b787b70502024441f8097010e218c3ff87010fe21f4c3c3868b0eca20ac408804f04f20cdc57782db05c221144278171067221cc5788af306da29663368a590d892bce33783770cc210840a187218e4200fa578c33706160dac35c86c50a5e155c2cc4aef866e218c02e805b00b2074c068862d00c6214c286846300fa19bc422825306160da41c1884e8503216c25d84ab0aae0a044394aed852e09f2140c6c5066e0a02574c2ab04f9268625d85bf0d1a2014382873b0ffe1c043f887fb0e121edc3b7886903561f74574862d10a62b0c1d2885709fa139441f885b0556024413e809110562044027815b095a0fb41f7866f016a02dc0ee81ff01e2065c01689a10e992ba61d0815f0976017c02e8059039a074c0c28ae895ab0a1c434862715a92ba657483a710a6141c276840d107e216c1e3809109592bae0f081dd06ed2ba642b829709fa139441f8ae710b52b9602f805d0d8e2b9443686270cfd2b9e048827c95cb1b1c2de8033006219ac365865d109e2b443594287850e2b7e32f886c850f2b7c1434ae1827a0cec1ba4adf8da621ca4e1c2dd03a50a1e3d689c3050d2b6e02e805b05620a7c55e884e9387057c25d805d00b217d42fc85fb0b7e074c437885305ba13fc285884510ae20fc4bfc06f09210a1e3ee815f00ba01642e08adf10a60e9c42b8ae110de270c14b81c9052e017402d8873050e211c152829f109e277c4224287852e1afc1a68287109e0ac415e884512fe20fa4e1c15f15be214c1d3885715c221bc25d805d00b21a4c3fd87ff0e121c043b787e70fa6270c0e481850bce0f2c1f6887310b613942758863107e1afc35e83370aae09e4423834d109e1b340a2859c938712ec56f8853074e215c570886f0d261fec384876f10e6270c35f833704f22b8c42349c390e6199c0af8ae5108e2b6c19b8ae705c220fc4e1827a95b72b6c4394ae78086010419b836115ce211419082450d6a12541384ae7908e20ac408804f04960bb413d84eb138e216a572c6bf15c70d5c42549c3905620440278089011a270a570c05f00ba18f433f47738fd60244381877304f92b7e02f805d0c7e19fa56ec16f0b852b6e32f86bf0da621b256cc5f50c0e2b5e4368ad590e62b4e02f805d0da619fa565cacb15a30c6c4254acf8e2600b2565cacb156a21ca566cac310a52b2e02e805b07121b5c4394ac9868e0e22563c4bb0a1620fc562c06f091d2b0e3068ac1874e170241ac6f110692afe1e584a8957b2adc4234ab99572201255dc60710d92ae6506848e956f0d341c54ab5868e212a559c3a70b8228242454ab188fa149a50fc6e9155e284c32a8a1e955f1ad4359855314752ab60cf81d094270cbc5094aab85920a32553caa71553153432c86b0954f289435886b30a9e284a552c4391547153c01d4aa187ca17aa549ca931542226c30589129543185c30488a4953f246c308895695272a4c4a94a99865a196432d8a98953b16dc2ec4a9b865a195c32a8a99935600ec54bc32f0d690cb635886b3065a26aa54ac2b3003202e2549c9170c2222a2548c52d0a4a151407449ab8a8a26aa547c34d0d812a36170815101b12a2e195826c94f30f742f5481594f2205250ec4eb14392a26327867694ff1a4c5388a7e950f0ac4542c6cd0d212a0e4e5868c95030cdc35f4a7f898228a253ec23303a529ee519868c8f471fd43d14a798016002412a4a7794221a4253aca110d1d29ce0c2827894e328043fe4a6f83e200ea536c2df0d4529ae16f86a094d328042464a678e121edc25447bb90021eea532c80f0f6d298e11181b89043294c410477b9016) (ReplayFast.packedGroup 6 0x141441f80cf00ba016c52786c70d9a21cc4278ab50715293e03b84bb15b21e2a058c0cf0976140c03e850110de2114429860d13d202c24fbc30b0d7102c6349868d0d8e02c23f4c13b0b391e2e54185c28a0b14140558077097621cc3f4886f0f161b1c36b86d3109e21b415e86070d2a27a64e585c28f1702ac282802f0f151fa601786d10f171ad424a80828ee314ec35a47138da61aca383c6d30d61141605585048e031c1c3c54505805e212c190808089df0e9c50585c680ef057c04d886f00ee1c04421816f13ee211203bc84b013621bc03b86ff0ee21c4c42787e9108a0b7c41f82c7108e0b7442182970e6e057c12284ef10b602444f484bb016a02cc00c814510a6141443144ef80ee1bfc3b8809b10de1c4c42787e9108a091416f883f05ba210c14b873702be12ec27784f310c6214c0a28019017227a603189a1864209c23f4c69d0d360a5c0af805d00b205bc42182d105ce0734423883f030a09f413c8091066e216c43986c10e7715d442f4713813621bc38982e305b2210c0b788448e27057c04d886f0e02210c0b788450e52212a380c05d00b2074c31e862b0de321b4377c65f10d10a1e367821788c619ba06fc5f90d19026e25d80770dfe1fa43fe809b109e057c02e805901be21a42fc86930d1a0a5c15e82bb0d9a20fc4218863039213c4283818510b6293c42940df95b21a4c14b82a50576211c421805d00b2067c0e4409b82be026c42180df052e2b6434940df80ba016c02c81d30bea1a4c34686c7071a0cac42280b195b621ca04dc05d00b605bc307884506561a4c346829713d101de06f88431342037c421821702de21140af8077107e01f404d407781be210c0b7884502be026c143886f097601dc06f88430c1e2be414b8693100a1c1439d87fb0e121dbc10b816f108a058c0b687dd10562044027806315ca024404588470582213c05880b9028a04fc43184f910a6001437786f10e2600b41d285c08163037c421816f108a2be403b828710de085c25d860f052e1a4c3fd87090ede2014382873b00c62b9404888470582213c24a87ff0e021f4c3c3816d0b7a00640d880b110a613e44318ae90d9a0dd419b8811009e2bbc2cc859d01f6108c37dc02d0e321bec3be831295df00cc018855710e61b0435c86d30cb92b9614b84bb016a02cc00c81af10a613e44318145109e0b0413e88468fcf09f40d780b4842f0a1c03b80df108605bc42287ad02be12ec01788570e821f9c431821715de09bc1d388530a0e020a10bc0df108605bc422874102be00bc10b8ae515eb020c1384ae581be210c4d0c16f0eca21123f3c4a502be162c28887411342085e0678ae480ef0a1c43787dd10b62bf40af87dd01be210c0b7816d02c60a1c57c8077005e020c10b46f98a66123a10bc7dd050e21bc06f88430c1e057c0b7816d02c6216c57c807710ae1be44318731042e0e842e047318902217a37ccaf510dd085e3ee828701be210c0af816f02da058c42d8af900ee21142de82170eca00cc018827104861ad435c82f10dd2197210bc4bb01be210c0b78845050e21bc3078af91606162c3ee885715e620fc0b1816d02be0104019802f0aaa1f9c28c839715aa2bdc1388243014612e203bc83f10b6210c437860f108a12ec24384e709ca214c4318b030ffe201438087050f0e1f4c39d807705e212ec30784e510c6139c429801908f60cac04d8497092a17041d28afe81371d04138407780320a5c422882b1022013c13a82c10486213c0a286cd017202dc031806104e20c2c1b983770236085c04d87310e661bc437c872b0e4601dc01f80f908b2167a581c2970d251f9e42187fb0e121f9c57286850486211c1cf83c707ca21a4580c18f0bcd2bfe14b882b1022013c250806304ca2c0434a88050e0a1cec05c8aff0282269a580c6c70d692bfe14b80b9016a0514044884f0582211a57ec4f509d6214c561885695f7018c2484af981be210c0b7884502be27da57bc30b06562ba44274af589da2b32579c3a90b812ba615f81450d9a1a543ff88050e021c143c3873b06ee06c405c428781be210c0b788450fba1eb40af828715d12bc63b7880f0e692bbe3a0849100c609ba574c5c10c22214c27f8ae910ad2bb6569886c95d312ec248874100c62b92143c0df108605bc422815f005e0a1c42984ff0a16020c3a08ae58eca09c256ac82b1022013c033806d134d0a1e06f884302de21140af805f00ba0a1c43689f714b31a6c34e867e93ef1d044d047498c462b4a143c0df10860e9c42b8503107e006427d88630e92216c2df816f108a057c25d84630e820a1c4d0c26b0ecb0c84425428785b20a1c3a8c145109d1d06122884a8deb1b443584287852e0b1c16c8847109e024411186cf016e19bc4fb873881bf057c2de805d00b200cc018828710d2037c437862b039a074c0c2819f052e1a6c16e82e7108e211441f812110da197437a83a10e921d0442d474989e613a442983a710ad1d0641f84bb00be0164252809104fa1dd4382885f0f7e1ac4256853b0a7e0f1c206850e8deb1f743d684bb0b82182442984ff12fe215a090c05f00ba19fa06fc7dd01be048456b82818c0e1702090c5f50b81037e14388690fba1d940af85bd097620ac408805d00b2013c0198031074216fc5728ad510da197406f8847033e07340e4862d052e))) (q (q (ReplayFast.packedGroup 6 0x214c43683cb08c612a43db87090f3a268c1f9469d8d0a215c42d8863097a010c34e8a4505ca142c53582d305ce213c4298843158e068c57c88650bb2175c32783a110da122c11186170f660a1c38287f695f3298c1d38869091617bc3d583c714cd2b1e018817c948b215c42d8863097a20fc2878a450e822112522cac70f561c243db8aef108e1efe123884a8eeb1efc3ec87748e07145c0538a410aae14bc38187898dae2ad435f47038d12213c381886f0b761e22277c5f509dd1e2643185b910d2215c42d84bd10ca298c429850b148a20fc34e86410c760514421886d05721b3c11185990fa21f5c37f87050f5a1e24247837706162be2531c3cb074e12a44d6848a948b017c02c89b187360e5420642578da217d42fe86a110860b9c16e8257107e01bc4224703909e215c42d8863097a017402c868b0d9a14343818a870d221a34422829705760a942fa8843108e074c0e88179033e2912381c4bd00be01643fd87fd0e121bfc3db87ad0fba12a424583c7074210342fa85a18b72219404dc09b0b85029e28b885710b6155c297805f00b601642d085a3014e1c0c4d8886f109e130455e8a630ff61ff438486ff0f6e1eb4254848f09160f1c03183a101a6102c41f885315de01bc1e583a7108e2114434886515ff090c57ec5b70d112af602d8059052e0af406c883e94c7017c02e8afe948b21a42fc88649363291442b885b0e0621bc26080a70aae14bc02e805b14c620fc57e8873157a1a4c57b884500de26c424780910f66211c382834d0ed60e24583c30b04a52bde2fa805f00ba016c195838d05aa210c33f8af695fb13043fd87fd0e121bfc3db87ad15de123c423806f108a28644394a41948a215c42d870310de130405385570a5e011402088630b1229044278a63107e2af457487fb0ffa1c2437f87b70f5a2bbc247884700de28644224abd80ba016c14b82ab15792ba602f805d0d261a442fa86c915f9298e260805f00b6016406c80d305c20a5c0318843091e1eac3d687090dfe1edc3fe84a90d260f1c2fa861915d12906260805b00b21b345204a4590ae216c381886f0982029c2ab852f00b6016402280410d8e168c43185890dae213c520c737107e0364069829700c61f8655c86908e6f0af40a286910b321cd652287fe8e07011402087030b461b442c447038d46029c42d88570aae14bc02d8059005e1cd42d1873716121cdc4228297098601bc24787ab0f5a1ec438486ff0e061edc3ab87e115de211c16682d1109e210c34f84a90bea290443486290c3a188c429886510da00640b78a62948317d41e3805f00b20f2c4298635081621941d0875582de171239bc29714820b7c16e82d9108e20fc421884f0122130c25587b70f7a1c2438187550f561fac34f873710a600645838a4f10c92c1e2fa861d0c5e21a4436818f044606da39bc5f500be01643148869031e122c2f383a1078e102a39ac297014e215c42d85570a5e011402088630b1212f4368869f0e6e211452082df05ba0b64423883f1086213c048814509561edc38487350f9e02dc2cc8019160d1cde34f885700b60164017824b0e6e2c2641f808501a51cde25e806f091e1eac3d687090dfe1edc39b87d10956024442382cd05a2213c4218145152a1664583c8530d9e18ec43640a790b6215c2ab852f008a01040438b1110c6162425e8b0910de1b4458386a3108a2c3414b883f014e01bc166848f109e1eb40a286ff0e6e02ca584c85b097a021c02f805b00b226c425580630f6e2c2438488450f561fec037848b150e20fc1d0884f01b60b8414b8b0a9623021c42b885b0aae14bc02f805d00b601642d18b07108a2c4443784c1095626c43db806300de1c2441f87ab0ff6036c245829707421a4c2fa841310a6184c57e4b1190ae14bc2ab85a3160e2114043885b161a20fc261806f13612c3602d8059005e2c341698b0f810a036a586c04101512c1e5838b0896070afc5814b0b8d26210c2fa86190826214a584c05b00b2010405280a9058a036a583c08710b6010403180a9148221bc26089b0960b29943fd4b038c321a4a57fc6930d2217d43658afd8cfe21b257cc06300de09b442245178a2e217a57bc61510d92bbe04884aa95d31044429428580b6016402080d301b60a140544ae5805e021256bca0504a52ab6277887300be017436c867e89df13bc4394a558aca16c2277c0770b8612ec3ed870909de18ec311885314aa21a2527c3a7091513be34b80310b7a00cc32e86b109de296442b44ef8a5e1f8438187b10d3a02c42de84bb0062122c1d388530c822b1c422874102fe09ba12bc0770b7a12ec019803109de13fc42b8a4f04ae1a5c31d865d0b861f8438187b1091e14bc3584a8380ba01641688aac949f17d412bc87304ae2bb2502ca650ec5095e25d84ef09fe215c43980770b7a00cc018866b0cba212c36886b30d620c84185852f108a123c502825689df13bc42945058a7e1492277c4bb00ee13bc42b85bd006600c42828a4f0cba21cc36886b114b314fc42f4a4f90e6293c03b84bb0db21a84311886914aa1c243ed85c294ab0f2c36c87b70952155c35e4a4f80be017452c45058bea182456b40b180ee12ec0318505107e02c442b8a4f0a1613bc4294a4f80ee141441f80b110ae018c25d886f149e218c28388530c1a0e9c52a4a4f90de) (ReplayFast.packedGroup 6 0x2d9e2ba86c496cb048c07f815496c718dc3504b618afa1b12329c3bf0ba9194632986508f2b20243ca4b5f833e0a325aec037006a19725adc47d0a7e1ad45588b598a4a07d408189d500752d5e04884cd09592d561238301060e0d540754b538d222d464e482509547154c2a8803a8a9b15345514b4f8ab2167421f84a896631b6434f4b11897a122a55bc26f04d6042c04149e386960274147480f886611c23ffc6d90d7d1fae2ba86bc8fbb203c36c87eb0ffe1f744e8c3590d7d203e2be89ce8fff1b6435e857511d11fae42586d9094a0a2435a830b06360c844278845164e219402f805d0db21afc33f83570bea18f4423884305321eb23eec04d13a215fc36047ad82de1eb456e47b7820614aa38fc8090e3d1eb64fe8250815f042c51d40ad968a21bc43287eb015a17d430389e310d902b60538b4510de217c29d886310d22adc144853f10ae12944b2805f00b214bc5208b2b0fba1ff43ff87fb07420e9c41f8511101a200440788530816104c3d687870f6e0f1c3168625091e12b4421886d015a0244057884710e62a3c362884f066e2c4255bc6c910e6273c43647dd8512217c29f8857094a2d1429d896510c621bc02f805b00b214bc5208b2b0ffa1fec1d083a7101a203c42987dd0f5a1edc2478063156e102c06983c716612cfe0b58b21861a094255bcb45013621ba3f5c52f05122d1442f853b10c614fc2528965014e21bc3f58ab7109e21942fc86cd01be1ff440687dd01352ade42f853f168a0a24252853b0a5e029c437886312ca1fac439886510de17e434e869313bb1ff440687dd00ee170a34ec6d7052e1a7455b88468feb122c50485c48fd721942fc885700ba016c02c8041005e21cc3f586c70d9a213c590883f13ba1fd458a8391090a14b4074834706360e223fac7f51663021c25649dd8f721edc406880f0f5a1fec2478b310d251fd602d805901a6036403182cb05ae0b84423884513ba210a3f5c5f91056017c02c804f008200bc40880df1656200c3fd83a1074e1fd44078b1510a61fac3db840b13ce179c2568185010e271c2428397108e14b459f80e906ae0a52501c5f7074e0fcc501848a84af095c5564b4d844619ba58ac05f00b20f1c1e58b149697091c14a4b3589fe2cd23d7c8010f5d2d2612386888fbf20043ef4b478da221ca144c28910de2d16053899510e51ce64008738967f2cfc5a1c3970a5927760b789dc9623088c1ba47a190021e82144c85b051221ca4d1c8630a72215a3bbc0430062075a3b7c78d0eed0a26144886d014e273a2d0c83f0142211a144c85f0a7e217c29d886310ae268c25d82890ede1ff440687dd0b411e7636b86bc8b4316ec43485ff0b411dbe364868d0f3a181c588428990be12045a18689014e217c24084b9010e0a24423853b10c61b2442b89a30082028c27a88530c2629043fd880f0ede212c1228845053e09ec19b8b1310e52d0e1f286ee9683010401780e885131bbc42f8481014e0a240508a20967f0104017824701d10a26053885f0902268c345853b0a2a0f7c25c85bb05121a2257bc2430d112ad61708382934721cc29780a710be120429d88630a7e215c4d186c914821ffc40087d30ff6203c3b784b10966021c57b80a1108e2ad442782a504f60cdc5894ab58dae2ad43604af7808220fc05186c909a62a3c42781450b3e118c57b88529347184c4d18852967b27143de4b3b84921a22381c4c50e052ce6069883e93cb0b544f24b3789c61a5259ac63513d52cce2fa861313d6214a598c063052e036a4d1c05f00b217d42ff89a3082127ae02f805913d52cbe1e384a88fe71fd43f94b2d88c60fca595c68d165329c42454b278c9e017c02e86e10c5e1a02592c5b702f218842ec49df80ba016c16c89de964718842ea469d852e2b6c34e88448e471c8c01f4b2184be017402d86ff108a0cac55a8388963f186c2ea425f857a0aac15b884f108e097c4224b1d8c9e1c4a58dc05f00ba17d433f4b19856e1a4258bc5f50c262bb2547c6d7151d1f5e3ec87d696232c444344b158816214a589c0a70d892c462db8864961b075c1804b0980b6016416f850316110e2e0a28aef0f9e1662166c6dd00ba016c1a682cd07151f3e53287ce814f1cec0538045008214fc2a485828e771cec4394b0b848a0c0a584c07d01b52be63158842956f017402d86d7156d2bde1ef86ee8e6b1b2426e861315d21cd43464ae98d92118c26e8594943b028450e473789c21cda55cc2eb00fa0bc2522c3a10815029e019802f014e21cc2b585750aa92906269868c93cb05e40e949e380be017433f86a90cf5270602f805d0dc2188c33f49a387be21a23d9c9e5007d1e7626989808e1301bc12a470589a21c0e23185948dff136c0378ab90d251a7602e805b052e0a944ef884e8a2f028406c44ef89b60af4348425f80ba016c4f140a790e6010402280a70b06146442b885b10c612f452085170aae14bc381868509de21bc288869d048602a437f825f0d221a4c36386cd15ee213a12fc243108e017402d8059052e0a94068884f04be1b5c1c6469d90de1a1425e85570a5e211437f8a870d3a213c14b86d715b51bfe3fd87fd0e121bfc3db87ad138212a234ec6910d8e2ba2277c85710c614bc368869d0da21a8442d84bd0e0a13bc43247058bea1a1442d80450c3a18d4317886907d2)) (q (ReplayFast.packedGroup 6 0x1fbe51e87ee98c709ec62c833b0e3d31861ab8300934b05a44d24c5f85ae1ca262ec1270145316e222811f1319316613d820104f9315e032825298ab18e4010840e98a7197c4ae4c518c1e1a3a627c4e3099a24da626c3a10935312e37386b49893136c0378b19139327241294c47898212aa622c6071149310e0fa83349883182c56e4c3f8a9e1ad2512c659144916ce2d9805b00be029c2da4c3d8a9230ee23d849c8b67016c02f85b29823005400884ac932716dc60844ed89da264a61cc6150d1d0ebe1d787910e2d30de10f866e986b12f42544c338a5e27da618c2b9028a0dd2617c391093530b65d984a098570f2c1f94c298e1e1c5a613c14301f21662612c0630941308e23d84e70935192e2db864a9373057c4dc4c2188fa14fc24e47d98a161f625d0c05717411fb628587ec983f1aa42924c17982e149260ec61b0b6e193c2eb4c1b898a118c38180f50b3930665d9852a982f04ac2954147828e1c643a14c158b3a108c2cc4c13834217ca5d9c1010101003e00a800f176620ba608c61f130d303e0b08254981b04942c44c0b908a0132604c4c71271301e08f855913192ed62708b1880132ed40044c0580c212aa601c3c10bb930061e0849a97ff0eec24d4bfd80d2123a5fdc44709512f6e29f86b508fa2f6c5ac4bf98a5e0c2c35a4bf78d6a1acc32d89aa97eb2f645eb4a958ed628dc50687690f4601bc26a8019074e293c54a859307f12fce3878189036b00740da4be78a162f9a5f8c4f507be12d25f7c1ff040606ca5f5c4d317d52fb638f898d159e2f641d4848c97d71c8c4c68bd9000a2fa603487e097cf18d434f4be58a8a2a5a5d8c50b17612f8e09e837297c301c41294bdf80320fe25edc32f17b6284a5acc6b50d622d642934bdd8206042c2958b5b872212823dbc53f0d6a1ac40fa847d16b61edc085803b17b727545cd852a8f6f07d423e853f094210dc01d83910f6d2f662998531103d27f64fe8254940f01bc5038bd6979f14c45e74bd789aa2b125eac86710721c825e9c52f0b292f4605084b2831b06340c4898e979f11742ca4bcd82be17725e5c2b50d212f262ec85d503e605f25e3c22306e12f16050828e9787088c3e54a6794ce1fea5e0c49104aa0e840af8a9c977f12a43e78702977b2ef449084bf12212ef625e84c512152eee2db861d0bd52ee623f83bb073d2ede16986a2976b1cbc38b4bb388c60fda5d8c6290d3d2ebe02b80530b392eb642f804c975727541cf8437086a1ac25d4c1470dee1d0a5d3c5310752122a5d2cba505760ac44494ba591320ad44594ba397460aa415a88ae9747224c14f88949743118422d8720895f02442574b9f92ae183c45646518ca200ec1e185da973b114c228839e88ef113423b4b9b825603a25ccc0b110c92e56456895d1602237a2c2c0470b1116062c280490b011dd6255877504f920264048b9509ba138c4434b959222138443f4809929a223c26f89188ff320243fc4ab3825e02a2553c5bb0bd5298e305861512a9009e02c8026945f28bc44a82a310e928be15c82a110f12036442809111a52026404892f099e221a405c49f021a126a404c4c709c2220a3fcc94d126e132444747ed8c521a923ecc6350d491f2e0a282b906ed1f0e0f2817c8f5b05b42e1478d8bfa1eb23c1c6eb154d1d362dd8aa08137181c04d474b897e298a3a3c341145d1d161038b94803b014400e401b80a2006a00fc051003d0076007801c8037003c00d401f801e007a016c78300591c463c18710807f1f2c01f47198fda1c6237bc7ed0ded00163fc80048e671fe4399472f8ff21cba387c7f90e1d1cfe40587c28e7b202c3a5472d90161cb2393c8090e990576406815c8e3b1e3438e47258f1a1cf207ec7d901f905763a2815c8e3b1d1c0ae40fd8e7e03f201fc727007d1c66392803e805b1c7401647178e2e00b237bc7190059001637b8004953717ec55949c78022271a37fc2b70dfd1cde366873693c71ba454d49718d1625c2035c2af00d50b2e16589e2945b09145164b1b8bfa2b7256dc6d316352a1e14b8ada94ff130453f4227898e2a1a04cc0110131052602a8226828f014c0a3407580a60522004c00900e9089602a822482e7002c0b941978026065a0ccc01303310f3e00a83ce87a700541e943d1802a0f421d6c00d07590eae00683aa875f00341d7401d800e007200dc0070035119602b8464803f001c00f4073801201ca5b8c63516e12e5e0f2818296f31b945bc4b9580ba2e525b6c2d516d9277e37289de901f017c4074a838c562a0a23bc05f08ed11e602f847888e3017c238447580be11d2239c05f08e508f602e823c8477017411d424180ba09020a9c05b02a5056602d815882ab016c0aa423f80ba08fa0abc05b02ad2d9602d8b64972b078c11f4b93848e2d7a5c8c145055e0dca5b5cb6b068e24aa5c7c02101b12e36233840a9717113433f4b8980421042400c02101b51d9e4008766970f27243484b85876a0e7a5c1c12b06051c7e38f803e970307a40eb4b7f840a080c13c471b805a1f2c38d4b7d84ee02ca3afc185010e09f2379c6f300091c56112802d0e2a1d7a3c8c7f90f2107ee0fe81fb04f11e3e405878e96f7197c4924b7986361aca5bbc10101092dd601080d096e7057c1284b7189e61a925b7c3b50ba92db60bc872896d724ac5b4c6d70d7d) (ReplayFast.packedGroup 6 0x18bc31d886910ca214c1ca849b10ae0e9c26887dd10b6170435e87db0aae299455f4ac980ba016c56449eb8cd61a7c5a2803100661ac42e4865c8b7f1b1c2df886f168a1ac4018803313d621b432e8a738b6e1bba12bc9c110d21f7442d8b2704ae21924f5c5bf10de21cc4e08869164e1f7442d88650d8e2d14341805f00ba1af433f85570bea18ec42983cb13d616cc43184c5072a126c42b83a7095229562e08a3d0f7127ae2df886f10e61f7442d805d00be1b1c33f85f5164e2ab443245bf8b7e21ca3bbc65d0d6116fe2dc80430082011405685bf109e1b34431875f94aa2eb22dfc7770d0a32cc42542858152034a133c87313d616fc421887315a621b430a82230d16129413a8d6306ce0bac1338297098e1a543fe8803100e28043f9870106e20cdc4258321048a2c4c14242678b7e210c43982670c2a2bb2133c8730d16129413a8d630b7e0d9c175875f10c6131c1858843052e1a543fe880314021fcc425824504ce21cc55d828484cf12946b1829710e61a2c1b382eb0ebe218c263869510061fcc3fe8a010616210c1228267050b131c439805f00b200c40198ad310da1ae4111828710a6104c32e83a11abe174c42b8afb04e1099e05685b716261aa414282670bad16fe43985bf13d7218c3afc6d50b6516fe43980450086010425282751ac60b6c60582e1109e0a5c4f585bf0ebe2b4c187830d06161a3c3fd899b199a00c40198a730cba02b435c4a7395a621b414b85b70d1e1fec4cd88030fe620ac4088b7f174219bc1b48a730bd92aee05386bc8ebf1a3c3fd899b0ffa28fc02e805b00b22d44129815f00c607343af80d293d71b1c3668d548b7f01140218041094a09d46b182db18160a5c439805b00b227ac04380d300c616fc42b8ad3157621b459988648b7f130467787fd140228fc59c8255074216fc0af8a9d10c9358e02d80590082356a4f5c87300be016414b8ad310da181c309886510a627ac2088857078e130465e8cee9ac3017402c819f059e07426afc61f13d5357602d8059058a036259cc05b00b21244031806f1671356e05480d89ab301f424e4d5788220e3c2094d558b66218a6a9c63d1aa30b443504d4f8642091418041b58ff6266c13e8095012209e408d88030eb20f2c5bf8c7b0e3e058c38581b49a9b135c5274ced852233b41474d4b821a020a6a3c26f04d6042c6a34d49848a09ac18fc31d063e00ea6a3c1f500753516303868c89d311ec274849a9a8710e4087803a9a83091469940ff81fe03aa69fcd3b0a9e153451d8d3d86461aca69dc6b50d620c9451d4d39833a17b269bc6d71a6b0d3c35f4a238dba288a340c6e904721a02699c07d04d934c64c289cb050134be03f80ea94b712f40388d2b14b6123a696c29904f134ae0a185330b3134a61cc840e9a4f042c0404d258c6e18f401880330cb92b6e018802f069a0d5c19a4a558daa295255dcadb1575348e110872081631284058849a9a43010c02080451a3f11f45d64bf580de051468080b917ea1c3400f4d1d8d221a4c3648adb10d9295602f805b14a9346e08781050609278634289e09917322c2474d198a020202030c061106908fe0f6823e9a2f040c0744d15820a03aa5a8c29f16a21a3a689c26d04e20b740bf49a587522692688c4ad088a12aa4d3c5c30f5a269a687c16d134f058c4d34d0d82de09525c9c2c906822e4a685c16904a9342604880b29a0f29c424849d980de2762682c1270149282e303869493b30e9c50589d89a0728042484d01861a05c41274cff947a2c6a67ec3370d8133ee3fe8a3d15b933e63fe8a3d158533de0a280b299eb0d5c35f4cf38dca1a82678c19f16be0724105823e99df13043484ced842206925b4c34d16d133ae36986be99d3056c1284ce7835a170a672ca01149d338e2cf844108c933862618aee99bf15e435e4cdd8aae273a66dc4a9078e17c266cc30d04a2335e0ee837099ab06742f84ca580520c3c129837701f232940a44cd38d9a131c187814319953346614801a8db71b6c35e4ccf83ae0c1a666c2990676025c13d4be1861e2f82665c69114620dca664c3370d89331e3498b05157d331636a86be998718ac3524cc18d461a7c31b82e8952b01bc54a49d982de18444ec4cbf834617ca65ecb05095932ee29f8cb988fa128265bc3110dee1df265ac097095532ce1a38cb186360c02624c2b7189132be260848e995b1b5435e44238842108c24540f199560dcc07a80f1091d32ae07d8ca981ee123a653c6eb0d693296231859e9947066c1a48292964305c45904ca18912095264fc60f02de32764f4868e993704c40958304952b05bc54a8254993313dc64bc2e70d45325611181b295af130c0378ad715dd1f3e55f87cf0e09324e25e8c91828a2b14647ca5b0b3132361d3816f0fe9322e5fe817102d232260388c878752269a642c4bd15de26b45eb4c83826a1662640c557132931fe092815698fb1b3c3814b3d82e2170a3b7cb3d0bcd06de0c780910796181400c8b570f7a1f043ac87250ede06dc05b836d04fd31ee1e6898e98f30cc4199803a98ef314c4b04a6f8d661ac42eb810f14dd31d61918325154600ec21b86b098e71edc29f86b50d620c8c1928437007531c6261897e98df197c4b04c6d820a0c1a635c4c3158931a618181e70611319e5858307041e2e02632c1790bad)))) (q (q (q (ReplayFast.packedGroup 6 0x1d9222cc8730b7a02b43a881af136a200c3f2870102b621a43af886308b221bc35886b50616282c3bf884f028a2a041b9477f8ea216f405689c08ea306bc4da880302b621cc2de875f10c61b1c36986d112ce21bc270868c88b3138406f41fd86e60ddc0fe814884030d1c35f41af835e056c43485bd0086010402280ad08b2214c2fd85c10742347c10041af8b7a02b43af886310ae13543bf886d10e61b4c0ad88690f3e21bc12f85f90d26201451b8803138a2bcc02f80591582214c2e185c100ee0e84209840b0c7e0f1c42185e716361eb40b181af108a2b5405c89fb0ea12b0642b877f10da1e7c561886e8f3f21cc12b8b310bea18ec3cf4aab9a4a1a82511c6d10ecb1d9435a4a0b8da20a5c3508a0b109e0ae469288429417010c0208045059a0cac423829d181527ee36b8a5693832b4435a479f9582214a3bfc15b0ddd1c9e1e380430082011442d84a907320e5c4e0415b8ebe218c0ad88530efe21bc393862d0c4a210c43682bf14161ff451e8a2310da21bc3cf89fa9447056c42987270bd2358a4fdc86f00be016404d840a8f3f21b41d082808e4f056c39388528eff056c42986290e4d1d3e314873d85ba1b44350472781621b7e1ec85ea88bb214c22cc5bd015a16f423f83b304010cfe3fd899b04f909fe36b83608403126c5cc84a082b7056c43782010b7a02b4439803100662bea0adc87302b605ce3c4884e82b71d7c431820110da1b24231814509be05cc15e8b37100a1f5c2ce85570b3e201c38087fb1336200c3f9887302b620ac027866f0892086c11086c5066e0dcc07d833f108e09fc6968313011a2fea19fc75f10c6080443686c908c6051426f8173057a2cdc40287d70b3a155c4398ae30d89080643986d310e61d2443781730ebe218c26f805f00ba19fc3138843057e27ec100420388fa160c35e420190e61d2443781730333170c2e08ac30742215c23f85bd015a01dc24d417390e61834304886f0e9221b20adc0b1030a056c2fa85ec82b721cc0cc884714461d7c4318d6710a6137c0c280b10be617b41e3815b0c4e188c421886f030e062c00c8693100620143d18a3707ee116422e820102e602da100c82b009e20440468089131d05ce3af886309be1a4c3fe8a3d1056013c408813b028226343d6881e82b7061405888730be60f1c2f68199108e288c3af88631ace214c26f85df0b7a013c408886d08c60cfc3c387d30fe20804437864d0d92282c0d587fd100628f451f87a307e60e942d9866f02b6077410181970e9e1c9c39e881f0eba05cc0a08ca50449056e0ad85c2840321b419f87f11ace214c0c280b10be60f1c2f685bd015a18ac421875f10c621b423184df00320fdc3cf8a3d0b7a00c4019865d0402339c337433f8ebe218c6b3885308c6061405888730be60f1c2f68199108e288c26f87a114660fdc505801915f221ba100c6c70d6106666b38853033221bc541884310e60b34427875f10c6137c0c280b10bda188c43686cf19021f520ccc1990402213c0c281ab1ace1a2c425831b10e616f40588ac90dbe19342f642019ace214c0cc801910e635a4306875f10c6137c0c281450d9a2cdc4028a37016e021c3df8d6483331efc421818510e60664427834d1555066602280430082210c6b58c0b10e635a46b388530c1a09d43af886309be06142ef81450d9a2cdc3fe8805100e28f451b87d70e022b8c14a8087016e01ac6918201033227bc3bf8d6d023e0cfa6b6c60d0ebe218c02788110b3a30541f8871702e21712691c87315c61d7c431814501560104017837310960c2c18180eb014a12046914d6b90e606141618ae3051935a614b82bf057a0adc421884f108a0d341218b5e9acf06146b1c3d91ac5359657182949ac702c42f94a0b89c21b245054a2385460a9c155884f1086288c43747d58c22051411184630b3a1f543f982869abf0db40d94d55903e1c3400e4d2381622d222d0c75f10c61a3c34684bb098e1682659c2bb18a12fee3bd898c968318ac0d481c8962b018c129807d10892c3e02d8059005e2c3a566c82b009e204455ec21b1a451f363fd8a650ffa280402d805909822c5424784ad00c6021c069455d8dfa1f342ae4a7388922fea42fc0b10a4e1a241228b408ebf21cc42f8043008201143af437195020dc2131c22306ed096613182590bb227761c9868890bf14ec42f45a1854a2af415e85a110b516fe30683a7166502c605885bb10d116ce303878a816316fc53988650b6621bc2fc80b10976277239dc15f0f1502c6566873b01612b360588683073612c2058ca7310ca16cc43785f90162215c2df885b09821a343fe8a3d159a0e6c1ca805f00b2102c2df8a7310ca16cc43785f90162215c42d84c113bb27743464b39813621b2058c39501612cce3468b1393961712058ca73015a219434180b094e716dc4348a7315be017c02e8b1294e7017c02e85c914e621b443986d30cf92c4e327867a9347217c14484c70982268a4f5c7a708c927062ab89ea8b6716cc43285b710d22b7c2d98b2710c916ce4e08b1310da16cc556885b162621b43ee8872938317d402f8059072a270443485fb1666214a4e0cb13138221b2599c39b08192c4e0198b450b7a19ac018887315f7197437a4aed8c122b024f5c525175916ce5a388730b66218c34f85f5168a1a0c4f5886d1486) (ReplayFast.packedGroup 6 0x1a24130819917910cfe3af8863050a21b443786c90162010c020804510ae29043fd887314ca17ac1e384a907320e5c2ab86bd183e2eb20d2c0a70066219405885d5050a2b7a0b9c043008201142ab8bad090a217a053c0a710de00cc432861d10d218bc56f40a78bea0694053803310ca1884421861b10da1d7c43186c910b613140b98845067e29ec3f8433f8ebe218c2318b4d109e096e43989fb0dae2aea0b9c75f10c61b2423184c51796200c3f98873169a05ca053c869014e2b7a12bc24706ae0a32053c1a510b621a41e5875f10c613142fa803310ca18cc053884710860aa43498803138a2c02053c28510e61d9436987070e26029c56d86c0834b00cc432825710da18bc319861b10de210c0d28297056a0afc1548845107e211c12180a119d9069612b886d00662194317886f0c3621a431988430bea010c2d08845034a1d043a48847031e1d7c43184dd04b6021c19f869284b700cc43280b1050a176c398805b00b21a24130825b01a11d2612180a1058a0a423a0c03310ca02c414285db0e62057c3af886310de137441f801913e2063c42380b115ed168612b886d050a00cc4328633049600cc43280b1158e176a142c0330c9e219212bc03310ca095c437861d0ddd095e2fa875f10c61b2426e8a7b04ad099e26e868c84af1fc43af88630d92118c2fa866f159600cc432884f0446095c42141c3808a010c02088730ea20114021804118161ff4500875f10c6134c562883f04ce21b43f88789109e212c0e1803310ca1d7c43180b10086210c30a8223050e214c32f88690d12187c2f682470345099e3fe8a010ebe218c58883a1094a121c345803310ca02c432785d50c3618c4434850d0f99097e40187590ffa28043af886309a6013c408861504462d3414381b9084635520e1c7fd14021d7c4318b110742011402180411816134c562883f094a121c345803310ca070c327825f10d9070e01988650ebe02c42ea85db0c72070c2868b0e84bf1ff4500875f10c62c441d084a5090e1a2c02f805904be197c4348d61108e099c28683d90819097e019886504af188437742038dae0c6c564415b80de0a74129409b805e056c042805b00b201041738b0f013603420adc03310ca18dc02e805902b506663af886310a621bc26e8045008601040198865164a302c05886210bb2057c24d84a10a26018c6b08847053e29da0adc179138501de0198865168a01dc090c3bb094101de0198865005e01dc2818497164a020203bc03310ca1884017807713fe0b9c04040778c3a1a92019c87300ee1b44439807702b620fc0cc8033161229b412b8856806701dc43981990fba216c3a4886902b620fc02d8059008200cc09088430bfa2ab45db8284806701dc43981990fba00cc05886890ebe0104022820315c9048603b8b450d62056c41f82e7155502b642187f3169900ce3a08032813713dc054403390e601dc5a286d10d6a00cc568884e806701dc5a288730da21ad418586b1008a010c0208c0b0f7e211c2de803100660a640c1809b10861e3443487490cb9026e03b815b107e017402c804305ce2d040e9407790e602b4437812100ee1b5c42786c70b421ff451e86d310da056c41f805b00b2097c04d80da84bf011402180410eee097c42380b10f7e1a2468f8ae48eef097c42387658162090c3448043008201143a8c4851759097e05685bd0062097c4258751108a0c84122817f04d51d4643980770dae213c12f884310de04843638cfb0b41097e43980770dae213c12f818510de0a9405681210d8e16843fd899b0ffa28f4369886d02b620fc02d805904fa021c04d80d88e4f075c6a7427586421ae212fc05900ba02b40e4815f10e601dc36b884f10de048436389e90b4102b6425886f024221cc03b86d7109e1b1c2d087fd147a056c41f8043008201140568847058a0b3c6058add108502b643980770da616f405680310066097c42283210e4d097e13a886f024221cc03b86d7109e1b1c2d086d310da092c175825f10ae1d443b288530eee18b4377477780be01646ab476599f221ba3a8c87300ee1b5c427886f02421b1c2d087fd147a1b4c59c425f90e601dc36b8275052e21bc090884f0d8e16843fe8a3f147a1b4c43685bd015a056c41f875106162c5404d805b00b2010424e825f01a51d4643980770da616f4056803100661c9e32e86b882432b64437407790de01dc2fa8607024111763af88630976134c26389a310ae216c03e8c3a88b312044fa425f88f602a20ccc5bd015a00c40cc41af85b6140403e880080ef16f4056886f006201dc0ccc0330eed01de3af886300ee21a44398ad30c4a214c26e8627108616f405681990ebe218c0d789fb109e1b3415d8694835f010c020804518162a1c34940778ebe218c03b84d309ba117442b40778b7a02b40ad883f00be01640d787fd10061fec51e89c514ca097c42985c10b860e8403b840b08260f1c393863f0bce210c58d818f108a211c0508d5c84bf06bc0ccc7fd147a06620d7c8730ebe218c349868d0d3a1b344274121824221b20adc751035e26d4401815b10d21d7c431845910de13842fc825f0d25116622c88730b7a02b43a881af0fca1db40ad88690ebe218c0218041008a1dfc35886b5109e0c2c50586cf10da1d9460582510f1a01dc421863d16611d963a885bd015a)) (q (ReplayFast.packedGroup 6 0xcfe0cd828c85a701bc1578cf682b3055c0ac81070042035a166c299097a0244037814513662bc405942b382de281a144c02103a5080e1598202834b13340d24285853a26ca12fc02f020200ea101c6111529070e0058d0e836f002c4d241a5854206da0c6c01518f5004e009818c8333135c2df4147856a327a058c29d15ad029e029814680ef208c5ea405f855a2cfa02ec4d1179d016e2fe87ac80b3005462d404f8592328a026c4e5187901161238c60808716e45dc404194f200ce017804c8063291c017c03310ca01dc42981a5040601140218041014e302c027802f05620abc4378289107d00be439802f10de1b443af8863040600cc432802f10de2c9c43686cf008a010c02080a7181601dc4298b3510ae013c144883f00de2d1402c86a10d6a0b441858843049e088c51f805a805f013c058802f10ae34845a4884a805f1d7c43184d304061b3402280430082029c605805916a6013c021884b048e02c4344830b006200bc24281d716a9016e3c287ca80b302c4019886502be0cfc2ec404f84060d9c02280430082029c605807710a600cc432875f10c602c402e805b00b2211c14c82cd10de1b3416984bb0d221ff440187fb100a201c5008a3f0fe6266c53287d70e021bbc42b8be108ba02ac27a885b199a017c1d083fb09222c44031852f0a62070c2eb828510da013c126825f0b1e164c623808701a20bac0e681851a5a0db433785ff0331097e101875f10c62d3c5668376809f01140218041014e302c10182990ebe218c36686910ff6266c66687fd147e2f8440287d714ca200c3f9882b00ba0164027881104a20c3412f8bd9108607340c28d2d06720dac5a7898c838701140218041014e302c019886502be174c4fb825080bf01140218041014e302c423820305320b34437875f10c61b3416984bb0d221fec4cd807710a61bbc42b845d09ea216c66687fd147e2f84403870114ca28cc0198865016220ac02f8059009e20442ec85d5081a057c14283c704a2070c43684a9061a14c45ec85590b1e2b344c6833906e91bbe1018045008601040538c0b108e0a64166886f0ebe218c36682d309761a443fe8a3f00ee214c019886501620f0452c85d902be3484612825488bb080c05382cd107e011402180411816211c14c886f0ebe218c36682d309761a443fe8a3f00662194058806f0e12057c2ec83a11a050b4e019886500ee214c02f805908b90b360198865164e21b437782cd107e029c019886500ee214c59a850b161e0b9c0588043034617b2166c0b10066219442382cd02be17641d082d3008a010c02080a7181601dc4298b3510ae080c14c875f10c601bc0a286f109e6216c048849101661c943da46f1815600cc4328203014e0d9c5a38cc0859b0b4c3af8863040600cc4328045008601040538c0b00ee214c59a88570532017c02c82cd107e01bc0a287090ed628dc059809110b613cc22ec3b508250b36019886500ee0b3442942d38ebe218c019886500ee214c59a885709aa20fc166cb4717cd0a2603b88530066219416987d884b70c6c35a425983520742101c84b109e080c439417387821282053c0a7051221bc0b9884304b60aec4274173814e0a5c03b88530066219402e805902f218e40e940a782e6213c4ef82cd10e621bc22e8173109e01dc429875f00be017402d8059014e104c4fd832b14b21b5c28882d70719029e0b9884f04b227ec1d080a68d3b018c13641738066219403b8853034a05cc42d845d80ee214c02f805908ba0f5c2064173859a0a24437875f10c61b3412c803310ca01dc42980b100be016434887fb14ca11742ea840d078e12a42ab817310e61aa435e445d8066219419fc077076a214a166c03310ca01dc0d2885285132d14511887284b301dc429803310ca1d7c431825910de2cd442b84bd09aa216c41f82df16e109663af886309c2117441f41a58c62187c37840ad8532094203bc0ad050a0b344278077074200cc432875f10c62c9c43784dd0d9a21cc3838b170a5e29645958856815b21cc4368259034a21bc30980ac834b2d1437a40ad90da1bbc4368077067e215c1c7875f10c60b3442786cf08c600cc43281a514821884056880284b31d7c43182cd109e21b4367846300ee0e8401988650162173c12c886f09ba184c144868c867f00cc43283bb00ed069605881a484b32d1c5a2803310ca01dc2e786a10d6a01dc0228391006621942e782cd0162010c0208031005e09641c983350d120bd42958bac859b21cc19f807701620e4c34482cd168a27ec10182488b4311ec344433f90de21cc01988650ebe218c26e8077074202c458b869d014e27b414285cf10da118c36486950513200c3d183f3078e069632f81998bd621a2053c75f10c614bc1448a591a3a215c3fe8a011621026e4fc869480ef01dc42d81a510d202c40538aa080ef029c1f5875f094a066403b88730da20cfc34f8a6b0a1d01de05381a510d202c401988650bb206640af8043008201146058bc91506211c2d083c7073201dc42b809b107e01bc14e8b57140a09522d0c0331776219219fc0b1006621945a286d10d6a1764690849b0942140c34482611a4d06663af8863016200cc43280a70baa0a1443681a510d2131425283eb10de184c19f80b1006621942ea828514b21d7c431886d10de1b242ec8d210942) (ReplayFast.packedGroup 6 0x2b8e5ac843507220e542428ccb0a5a2b8c47a4b3b846e316a571c4850d7615e457186b313b62cea66bc92316562552668c7e3136a2834401868d091624a2665c105025203a2660c31f04e132f6152868e996f1ae41918325077200ea2b4c247090a1a221fac96319221a3a00cc963123622b4463895d127222441e5856900320fd227bc4b9096213dc62e4cb3899613044854ca5924a197c4934ca39206197c482436180960d8264fc3910a4909be121826e993b17dc4584c9191be0a7c4634bf785b609b2202c405085e11c25accbf7072212145ac4c7b8c5632fa63cc4d1125d31d61218a8a98e725844a786c912c531862bc84850a49316e374867c97ef0e44242852517ee23d262bc95712c20a044b14c3192c630c44634c4b880a10bc1e24c3f92be30f632f895a9877088c4804c3192ae258446f829f1a61309654a868e983f255c484896111be0a946984c09915a32cc4844ba397461a3a5fdc8ad12c6231c15a88ad12ba258c42d88de8f671ecc4954bf78d761ac24b7c10101d113164b78919126e13144a64bef9a0e1a3206cc0d701b2041c0424be791e22f7632f88ee97b712042584bd590da1ae25e7c32717970b041354bb985ae34ca5dbcbb7118d2d665ac852a976f258c456895702de2cca5d6c9590796245a5ccc94f1812258a5c1c6b90d620c6c3764b7184d609c416d808296bf24dc49882811269130e5af84c31102132449044c3897a130c4434b5f925e247426a888296b30bcc35c4969918a22bc46188bf12d234c25abc24517652d5609380a8950b18c452849a189a62a123d9c4d30982253c2b089388f0705e416a82728adb1bac61f87828ad30adc3008692888f15b42b48032879f09144d041b5831e111c3fd899b036a09f413c8b7f079e046c3d94b4788fa2d161c8852a9683128424d806309762e1c1294b3f8a7e11f44d786b117ba2732213c3b1081a109c1cf4b3989f21de259bc5b70bd617cc31081a2966b184c15d8223013529ee53d84eb1ab12cb60ba8272964f050c0a28cd0962f1d741124b1580fa212a04dc6cb09ba026c1434b0f8be617c42db864c961316dc31085ec96031b2c15d8bc68aff08440d1457d8afe15f257dc5bb0be52be63698a868afb15f40194a598b6e29623bcc5b70c3e1d920f3c12b048e0c243bc81e703ad2b4e3428ad295ab068456a4af7861e0dda4f6c9ed0d6a0cbc4e64af18ec207f2572c19b05292b8e1ae835f00652b7e24f880b01012b760cd829295b71284060849a95b316942d1849a90a718b44294ad78ade32b256ac5bb15a70f942f94ad1841619f2566c6b10caa312a10eca05043a06e21a4c34b069200ca033c06703852b2e48486cb12c12b2612182c316bd2b1e12182c305212b1638f8ac18e16007a2d5c4e10c2a16ac5414abb93962bb2557c24305860cfa51cc03b0786126a518c2bf00321a5451c80b4851b06841ae828c8b5728c434a40d1804e035c06885ab0a192ab61ab86c4955732140488709016214cc29882d302e232da552c4390dca2a941c4838502120b9401d81e9060a2d94091853b01d52a9621c81ef0076346c10381d695470b8c1c283870466042401d4a9b898232f442346758d5e19d254cc32104ea19d6136807913390a460cf8290865319d433881f6864f0ca4193803a94d71b3415e81451995191e5358a6d0a16191a54aca9510fa0a9443c4a95857a0aac4654a87934a195435986b10aa2276a541c6cf044630c2540c6b50d62195632a89da94f711ec23e892c94f3273435c4a71860e04a40754a6f8d0e01fc138431986320c5c01d4a598c3e0102523c6b914770c94191803a944b1ad435883251399288e19187d8943f1b4c4f44a1384d62ae413849f58dce27d2505c4530be5281e4608925114e222c0d78914940b078466b402f805e350a4ffc02f1a8d27de0178d4893eb00bc69f49e9805e34ea4f1c02f18e5277e0178c7493b700bc63c49cd805e28924e1c02f14dd27060178b58935f00bc5fb47b7805e1eda196c02f065926ae0178bda8ca300bc328454d805e1532057c02f015d26960178aae934700bc552499d805e28ea439c02f143d21be0178a988f0700bc3c1486d805e284a434c02f13c5219601789aa85fb00bc17e4863805e2732011c02f004500960178024807700bc01d485f860e0c040948d1490b7180c0c7899d0d1d215e2fc8b3c90a70f742f8484f8bf2170228bc2cf0a2d150601785410a7a00ea425c47b09d6127a423c4c10d1921161578c56908700bc63c86b3107f07cc138482b805e26ba408c05f103d1f660178aa28f9b1a0c21b843909411f2e017817918ca176421b8d46863f00bc18f47bf83ea07cc139479f896212e427a80a28f1300bc242803b135610642924785890214b422c85250eff04143a8477982622e0a2a5c29b031e17f40b785c50fb61f944ed899b0eb61db42f3827904fa2fbc0d9825104aa111c08d81df06d203dc38f87788a8f00bc2a3854b00751dde2628abe8ed7181c64e4765805e0f0460085d50bb2202c21c81f3007518160c786050bcd1d7e31585ec8ea3049c07447418c3e17b2398c2ab115d08b6116867c8deb29c434946f185ce2002377c1f10601184625f8a9a8bef23b40b788968b7f245430483a709a22cb222ec5fb0bee245a1fdc8c30cbe23021b6c44b084e11d21b5c4d51921))) (q (q (ReplayFast.packedGroup 6 0xf1420386250962359a0d2c7df0fa5060600c82f9030226a447a8da71b4a10d40d283c5090a0604320839507422d2434482451b0906066d381a51b4a10d400c853b078a101c1c7852f05f20e842fa818117b625946ba8cd0830323d46d381a50722369424280190a5a2194625838f05f20c8c07381810c8a115453f80328303369c0d283911b4a10d424280190a5a039c4328323078a312c1c782f90c7e1acc6068180834b006417c81a5135218d20d2c635034a0be46d2852f0032369c1c8838f0f0a35941d085f513a635dc4794d658da61b0a692c9db1a4918de4ed8d828c6b069447a45d18d0e147463441a59aca0692194c92108c6242a0d2c5cb0032369421a822b0c6e18d40138391090a0e3c5a4852d020a039c01d853b065a0c8c0ab89af0d2e1a6427b8d5b034908ae19485d10032369421a88650a8a14ec19189af0dda08ac1da839108f212141c7852d08aa039c01943298ba200646d28435072212141c7852d020a039c01d8323135e19cc60683289b13330412281e51b21359617c80190d8930360ea8d648633187431483c4846f0c64182401980320be44cf82368feb22a4493895312961fd446142378032369428d843505f20e84432853f046e0f143208629181a23d2196c6e5065930366348a2d048e361211bc0190c3a31dc6d280190c5e10d431d853f0789006600c857505f2369428d823710c9036e10685f2803300646d2853b05f2036c36386bf18e5274e3638da50a7621944d7886f0646343c47586cd080b1b2448240db9b4a14ec6d389650a5e0e842fa8cd10032369429d88651b4e0e541c785570a5e0be41d085f50ba20ed406d85790af600cc20286bf0be61ab41068d92880b2594202894d125224dc4ad895f0f9e2462202cca51a0e24d449787351219036e6d28019071e0be447a88650a3631a41168247166e31da00cc0db05f2369428d8865003208de6cf88f5045b0c8c4e9401981b6369429d854510ca369c28d843505f200643638d9710da08dc1c48d891819036e6d2853b10ca15e42bd86d3080a08b4019401992ca0e842fa8019078a18fc06d88f49b53090c69240db86462c2c5db401992ca0e842fa83b50c66186c434850d18fe23d4013832318d22c2c123808505d6036c00c4da78a7e36962428391072a368e35c852b182e1a246d0c2f51a2d367e2b9857700653676493893511b602c4446422b863208ac01d4d9b921613744904ae7919e2b9c4404d999596258a6cbc9631b2b253c366890894ff08a453f418183020ca26c9c20903ed364618f8300830306041804317862e08ae0ea822a9b1f066c1094d8d89ae244253fc1d514fe07da4bcc9791b170a9415488989b13113433e4d87974a1a3a6c2c95d1ad721c441e8957115a231c2a588de834b2574456891b1272237c48481a5112129fe0df8212903729fc40d4bb99ad6234218ac245062a2ee26c1c271019e09aa6c0c2450d1114a607385670a512bd6122831518be2bd26bfc82d109223b444b88ef0a9623222c2c04b0b0935f623e8391167531e632f88f08feb05bc25e87f4977b2ef44868c79123935ee138826b05be020a6bcc6870a56305c0744d7791ca341c4734d758d8e1b0a627c89f108e2272267c4810ac21492265c4cb189e133c48649f393e62f7a50bc481142d08ae11581f69ae7231c15889089ae3090c161826a9adf24cc577888a92ff248445e897f110d098e4818263114d35b646d865f11b130ae46688d511a2118c6154d6b919a2afc46c4c2b919a30ac46c4d69924a2474490877712152cae5d7886081f32fbc07c8b2a987730ec45249c993921a3a6b0c56511e9335e14f82b710f1332e0ce85f296b305d41354b3b8a4a15a42954ae3968e30842b4c12b12dd132e44184cb10fd0be65ac8ae305f212141c88395199615a42e88b491676219466b8b7906c5335e1918cd695a31c1447b456996b214fc571848519960e541c882f916b210d41e28641090a2cec4328b4916f20c8c1b18cd70d120606122818085f32b8c5ac8435090a0e441c7839519962b442e883b510ca14ec19189af19ae00cc2b484791ac21bb41be82f89ac3358c22a456995c612146658ad10ba22d64432832319ae0e5443487130ad20d8a66bc20f041607da59dc4851ac62cea667c353048e333a568cb590a7e2d646258ad1071e0e442428ae30a5e0e842fa8ccb0a76335c6b08d6792ca31cc6684d619ac20d0c019857308a9358643283230a761bb43594cd786b23582668ccd10b82335a6b1c3590af200ca59dc52d05f61a22568cb590a7e2b8c5ac88650a76312c1ca838f072212141d08ccb16760c8c6b184850bea2b445a4836295a3083c1058ad103ee1b1c0af896312ae253c49584d31665359622a80329ac70d641ad8d61806615e422a4ccb8262332a5edc57517b533061228cc09abb219419189ae85f30c8c0fb82f90d113556363886f1a853526041827290b70aa442d4d478dca21ba6a1c94f12c21b3c4844d3f929e24ac463890906d6224269dc1310ae600c42f94d2584e209ac16280829a470434087827086cb01241b24d21858609ba68fc96511e62cac4724bcf84862f3a68ec6d710dd3456162826a9a1f25344af86cf120d16ae15e85aa9a0f13045954d03858a09ba67dcba5145e241a673c32704d90d960258364999704a462dc3910a59) (ReplayFast.packedGroup 6 0x18c1374dc1828a02e237ac4c10dea32ba6dfc47d0a7e27026dec6cb0d9a252a202c40511fd369632c85430d6128560098a151b491dfe292877f0a5935660388d589b770d3c1a880329b732194354817b0bb536de47588e511622384169887a945732e453f89cd14561ae26dac9cd0d72176c0f883349b6723b46d8c5b311e136be499865f126936b647588e11192239c6c3887a9b572d7435c436180920d826d3c35f0d8936962388be6981b303402b4d9f884a17026c9c8650d5a05d46b84bdb87b62f6a673c2d519cd19ce11983828b37193c369867288e3166c31880131b2615e42b2864f0da61c1c38988650a8607b42384d9b82f615044d4496f956232e4094896e8b37004c6bb859a9b1b0d646754d8990ca195c69e459b91e621a42cd46c3868e1b0a028c86700a221422cdc0130b3635de50f88650cae0c8c38949a79b3e244a3c2c51b0f091fae48089471262235c6c388888b37004c6c4859b0aca1af22cdc0131b12359c6c687eb0c7e364c2ab85750bea269c2cd8c60934f359c297886514c21a3440287d710aa1ff45008a3d11da205c41688e111d635dc4728897116234ac1d48bfd134d1fae0098d891ace17d46c6868d0ff629943f58d930aae366a6cfc951157e24c22cdc7070caa166a6cdc8ef11ce2afc4714d938026362435e4d9186ba1afa6c6c7eb12c9362636980129b0f05146844c6198c223b233ec47d0a4e25bc250447188e219f253fc03514fd36161a8857b0d85359639488f49ab301a40db401392ba004c6374d4984b626aa67fc53f08fa1ad4358832113b610dc2168cf9967632e2672c5c3036e170207ec68f0ffa280451e876b0b8205c407e4cc7893a015c5d98b4681fb0ea40db802d01fa2ff2654c5010935328648182b111812b3616a832b0a8621940ba823310b22f3c0d48211041a0e1435481f6937f0b54195853f10ca15140ba8d488f8f05d401d429f87662c52127c02d01fb1f1c29a40dd853e09ea009c86912c6004c23e853f0b360c2c07e86c70ce2006406e88c71ae62d0206ec0130a7e166c07e8671003232e423e80dd10c2106459d40fd8a7e3592009c24f0c7e246c07e801312ae25744b185f5125626fc4a78d9719f229024dfc7b30aae2b342b08d73198e24e2127c86911ea004c4b180fd137e22b46cb895701ba051c46340dd8642037412749bf915a255c4ae85f5159a231c15a89bf0dce14ec25d87b318422694057c0af0d612ede37486b7071a05344ce49bf8d2633fc3fe40fd90d203f2324c5011ab103f647a80fd064a0c8c3c440fd81fa23d22cdc6490d6903f62cd8d97129e24244b1801301ba093c6b980fd134a192633886b881fb231c2fa895712c61a3c3fe8a3d167a28fc41e882910e224ac57984d301fa14cc56786490c7e246c1d3819902d22fbc03488348c93231c4ab88ad176e05bc65040fd92c6134c2fa868f0ffa28f44ab8af3118e28fc500883d105221c46728bfd01f9166e3738770849f09d433889e881bb2424009895712c620f441488710bea14bc29f854310ca151429d892b129e365c52084d30ffa28f451f8af301ba231c6b98be919ca03f648d863f115a05bc12789a681bb17d4495896314821ff450084d3048a037418381e5137e330206ec95d0026255c49581db12c6134c2fa8a410ffa280451e8af3049632a412280dd01fa19240ba8b7081fb092c2fa8a41100e1c0440287d703b620f441488710cd60fac31f88ad057619a4333859b028603f41b98063066e36222cdcacf103e2f8c38f87a7023e166a654c82910e232a437d420f841e0c0a504ca09163535d60ea83009acf14fc4d28d658d6226740578103168e32e23a8c751097129a653487fc90b30b540ba81c880af11f424d405180ae014442c83cb07ed0c7618e8175048a09aa6aec01b07f1355617081510719347e2ca881f087e1e9c2cd47e9805a207c3d4898d08ca1fa22cdc98d08ca04f42cd4c619162051c44b405580a601541ba486193b61ae242acb2b10aa134c43049d388fa13e44e94be3903e1bec5f1898c82ff07940bf4acd8a761b9c566424f80e20c3c1274c4b8dce1ada606ccb90a022eca43ac2bb057a21d2009cc770c9e004c47a4a7f88fa01fc53f4bfb88363182339cd5d0d6103a619188648027257463785b90bea27d44348d9712c618cc00c85db034e231c6c387fb14ca200c4e286311236253c26e8d73115a25740be81f10d7226bc297853f0ce624ac2428be901d22e7400940e981d20cdc5fd83e186aa0d4c0194013905221c421e841b08aa0f1c1f085e71272004c2ad8abe834f09d40bd886481d305f40f881eb0f860c04074824701ce069a5a8c30b16a129fe2a084a0942f11f42a084a11a32126a0d3c1a7042600ca074c7c301d205f2377c6ef02f9274e29c849a9353126c250807d0a251e1663485408c6b106c01942f99b36134c6c6418196160c1c10781d681d307c41824019830200646d284350a7e0c6200cc01905f21b14074422b890a00cc073852c81d306046d284350a7614fc31a83c50c4a31cc6d2853f0c6a14ec115838f0a8a121400c83910a5a1d440748a1712ca14bc1d085f519a118d66d2853f0a760604115838f0a8a121400c83910a5a1d440748a170a5e0e842fa861b1aaa347a115cda50a7e14ec4328181003210d429782f9074217d42e8822b071e)) (q (ReplayFast.packedGroup 6 0xea284c5d903e617520a9c6e30a761dc4074825b064a28ec21989d50b6216b4294850902a5069e0d384df0aea2652101c94f040624aa14ec29d0e110b4e37282d29023066c0e844df89be23d2107c20f060d137e5fc8c7689ab1b846a944d189a2242c26a887e89a3134426f888085c7120425884b3072e0b8a3fac411081e10bc23a47e3928e252c576891080a7014c2ce47b585a22d8a23cc52508aa150c23c42af89aa0aba3d7c395081d0cfe1238353067d1e9e35c843b14751e9614c827a8d5f368c35c8521883228ea1dcccb70ba90cb62a28865139a0b960bb85d685c7317429642b3886e0f120d3c68b0d4a069c3c682b312710b661dc85d48567069c43481a705b2069c34586a50f1a0aca169c6af04b50ace290892b034e1a2c35286e504b614bc16984bd118e255c501832d052e0b8c17288ad05662242196c6e504b60cb443281ef06362f941c2834519191c9667087b90f8228fc3928aaa8f1b1b7410042d39a8e069e1698dc90d161a9416981a718ee091419086d10d661ad45ae8acd1af5069e34586a5034e0b4a3c3c31f007603940c0476d87961812237c46f08191d9e122831f13ee09b40bd80790075069e1228a6d064218443548545034e35ea308c32104ea27340728c6685a70b4c34586a50ece18444ae47678d161a9416989c30c2231ba39ccc6903ad086e19c821b06e91c0e3858acf003a05ac0dc40b7958202da308c6d10b2f26bc6d28a3a85a70b4c2cb895c8bf704f42ce45978cbe31e4169896088bb050c57b42d398f20b4c1b8c9510cbe254a169cc7907f61a2c3528c7919460bdc6d78ca50da212f422e87870fa61fc416986cf0cbe165c45382ad0446182c5a683710cc61984230830b061a0c3c35a80770a5e37822cbc6cf097a1b442fd85310a66165c48a8463074e2bb4304866f0cc619843ed87e304421afc4cd87a500ee0d5c6668c2a8b2f1b446a886a711b2222c1668597016117ee36786d10bf6245464087028bf712f46a886a711b2222c2fd838a85a71b444ac82d30a5e1ad418587390c2222a4156878c8e73320452a46119aa21a9c46d888d1b3a17ee16685978aae33f2169c4bd0c220b4c4548b1b0fb61f8c3f28a65141a1db437c85fd115221ac41d8825097a1fd41d489e70cd220444c687a7027a156c232859685a7371c6c48d510d4e1ed446d888d0e4a0244169445d897a1b443ef87af0e721d9c514845d0cbe219c6208aed114e245415786a71115117625e87af0df228a43b387390fbe25644358b1b1152362429786b5061621142fd845d055e3582422cb1b115221ac41d85c119ca0e9c4228d61122d36266358dc71ac31a9c44640e98d6203a43594d3b86b20d6c0194d358a1619046e74c798d161a945fcc6e11b1227a2557cd611b991a9635288f294c305e432ac1d3039e08240d446478da6298443286550e0d0b666a3864705b11a964778bf91162372463c429386ba2aba052c6411aa20b4435286bb0066142c0cd80a505252fe65fc88f295bb0b3c56e4bf99a7635845fc480f8cfe203c33c4bf99a762fe447a86dd0af615e469a80329b7b31ac4484d7f91222bbc46f4bf99afe2f9a52ac95308ba254c48b83a714aa12fa058c0b117f232126a8c6411aa135fe69d88e711ca23ac47089c311ea23b42bc857b006633ac19b835d11920b3443d8b311b72238c1d38d7e938718bc4e14db98dc218f46eb4b318c76142c5984d9b97fa33926bec43308e934ee6e688f29a4b08cc0bb82888df301c437c4aab897a2aaa0dac5fd03692fd62608c8a95c7090c69247d589be1f52515cd7d14552a9629f8ae280a7014c55245ab8d9216aa518c4e31461079e09881e68d5f1abc5bc4be387ca34ea554c6e714c21534540456d8dd615b4554886c8d4f190428586a6855f0abc5fa4baf80aa2f8a3f4cbaf0fd12aae14e8aaa991700346454c1f88fa366a4bfc4c312fd30365658c1e8fab1b3c3ea47cf89a21f3a593c53f18190606122818095c72b8c02b4aa5800e2c9a535c4c714d528c630c8a308137184c04d41e7808e079a54cc24515311abe3578aa4908700e44214a5b8a66296a633c24518cd35f66dc8a6c9ac712646be4d3b8b7634ea4ecc4d913b10b4e26a82d299a70ac466944bf897e2afa42cc23310b1352e0988d628e8316dc3a04a7b894a29ea607c2b5181d31d62b28cac80af14fc02b44059b7a1012160c2c118e9132e34584ca824712646a540ff824603fa017c1f5005d0a26170828882cf2fb439181670009378e0388533195d37862ad813d0b31215e5d3885713ce2b3c334871e9adf35bc46c4ddf885a1972501c92b12c2255c49c895d129e280c48d42038406255a4e1c6e10b72270a6eec1ed0cf1372e6e588c29387369432789c29bb705e46b84dd982f20ed42ec46f18a161bc2353c2e70d4d375e17386a09bab0d843624dd38b7217526e8c1010105373e17386a49b9b265447a4a038796118c5014dcb91661b3c45e4c8d8d460e342858154942b23d44ca8a14959b150c43289db03e61aca536c9af1b4a276a101c8c7123622b410188908f7f231c48d8c8d1159191e16e832d0dca295c4df8acd10ca29b406687be85b3372419686e505b22f9452b88650c8e020c3df4dc98dc229844328a808cab195435a4dc7926a249c4a98611122d371610881a89b870e9c48d426f82be) (ReplayFast.packedGroup 6 0x15e41f485650f6e11f465d80570a2601ec415839f0a461064116803a844315d40258c2a813714fc04d857508fa14941c882210aea25ba110c47d0aea0882413ca950d211fde30989128c1318244aa45cf8b9e00623f8c12906be14b42dd8397197d026e29f809a89ef1b546df409b88fa13dc2928391013625ba27bc4f70fbf1b4c6b344f78a7e13da3d3c19d15ed13de2dd84f7013611f42f58a6d071e33e227bc53f0af215ec27b80328f4310b435c44f78b76159404d87b708fa1a2427b8ccb182619341dd89a9049113de23e838f072e33e21fbc5bb09ee00ca04dc53f143e026a17fc5bb073e14ac2f482ff0425088655082208137026c23e83f70a0b0e44282452181ce18d21fbc09b154211f42dd84f70066039c29f85268137026c23e87b70aca11dc29f83bb045332e424d851300f627340bec6b90a421e9a04dc17d0f6e193404d838f072a332c415409b90561edc2b2847d06b21afc29f89a90d8e05f4326819d0356131423b85570bea16ec66583c7072e14ac69b80570d121e9c5a4851305fe02ac10982150452197420f80530d1a25ac40187f3042e0fdc4a989130136251a10bc90511fe085c47b43f78d1a20143eb8b2b0ffa28fc40a87fb14ca200c3d187f3147a121c36d8b41061e170459e87170e1e1e4400d83ab07ee1abc23182f68db722f446182871169014e48c894d12be255448388c508c60a1c3f887f70fbe1e843eb8b3d00a60fda0bec6db02f9110e2dd899082fb05f4550847d0a7e088629380e717f600ca104c14b156905f62bc857b02fa082436989d082fb15943db85b70a12176460f817d1056067458442098af615e410482210066068457b420988860d1c3db856508fa15ec2bc8cb90936144c06780c9006616ec5368689041214ac6d0838288870d1c2a0853d0a3608dc0ea882a84431edc2b284c508fa14fc4d4853f0af215ec2b287b708fa27442ab86c7006607e42dd85ed033a2a4c005c2210016241c4808899116605bc2d9400b88c2110c005446192aa244c4a38b351149110e2438ba3088622ac44a88131082224c6c58b411a620c3c21285370f8a0c3437b4443844628cc3f882871232051c45a422192be254c46181471151002e006800b174611841108a3302da1fc42d98287123100364aa89130e6a251a005cba3088600340058b33104d2e8e4a688bd028e228a221c44308c322ac39a889a8887088c51987d30fe22cac2ca8599050e110c230813d028620bc3904a338fbe28cc2e18ba302de2312637ccdf0d7a1afc2bd85bb05f531a629f896f92de1b123afc19d0b761d7a5f2cbe51ab5316e6c88032985718d45484bf99a0a0a523c2c2470f091ede36887b697cb055c083810909391ede66f87b70d7a15ec01947b78d7e0d643db49e393c6015a5e3cd2706091dce23e853f19fe1ad44f18d270941181632f8902854f0f2c302818f054e1dca36ec6dd1b092efe47388e51192338443d49c3938623e252ac08514aa15ec585c35b0d892bde2dd85ec95cf226c0b788b495832bb43f78b4c8fdb0b7c3f64aaf833a2f2252ac08514aa15e436889d193a200ca550c3590d8929564ca80848ee303945bb815701a50c662188474810b069c2dd808485a710d41e24085810a1dc409882d30631282e0bf83068ee30c6404281a705a60d041a1803308a631ec2d847398952234218ccbf9063116c622985ea863312140d38a0b010a36045a48319008e159c2bb873918f617d4315861d0c520e5c5de8c170a5e16c44954739810a282c18c85770ace350c0d385570bd60f1c1ec8397177a305c2978939129e25845df891a8d5f12a449a4319834e0214344873900661dc42c483e517c6036c18c822d060a219452a8a3a8633069c28d85230d5e0e7c21b83188ee31b8c29d87711476368452ac4190a551ce639c85eb0dc614ec1cb87711b4214aa39ccaa10b110c2639c8308841308242f64a0b810a069c0258a0b08a617ac315848514a92aae49c88c711be0a1444849c19186249c4a9888d1152276448b499187c617aa2e8cae71239054e4958dbd127102160a980848b5b24245e388ac85f700c42f640858b5a02140d384850ba21a245a482fb0a5a0e5c63d82110be51746242868905f629b4296408597f2021227bc3e31321080e372825a810b069c04285d10b7612045a484f707ca316c10185ea8ba3120429385bb09ef2d241f284f6810b069c2dd8085009601240d385d10c5201022e8c0851382069c025804910ca17441f1863508f1270604288458096012424286350a49021604285ad8b76069a042c1a7010a18a4115c3d9154d080e43285d1073e147c1168c7a810b02142d6822b0a8628ec4228bbd0a5e24ac54985b0810b069c0428629155d021611585ad090a009c0d38b490d1227042938aab048a1a5c0728b550d32021406b82028457069c2dd81a70c5629b40d3862b1a7208aa557c48515571494536c3970bd529565a481a2877316dc19683b8877f0efc51d45ad834e18742d681a70c3a16dc43285090db70e3c55345ad8b6e0ee64eb80e5139a0ee20d3c5ad034e159436d4a0d8a5a0bec501c5b90d110cfe168833e938723ec4658ce110f922061da8bc88b5b069c2d68aae8edb24c4489895111ae1db44524845848a2c2c18080e502fe35ea2d8c7bf12ad16b663b89f5034d14a628485d5085a))))) (q (q (q (ReplayFast.packedGroup 6 0x26420bec1e903b1014e34285f3072e14ac5098d7880330d6411680530032121410b817c845b219428d822c842f15d4029800b12ca155c2dc8c3f12ce1a343fe87fb147a299465189a710463294561865f122d05f60be852b168a1a241ac822d0aea002c4b281f90aae091c20c8a3b0076291c32e80ef0bb230fc651815f12d635b434887fd0ff6201451f899b14ca1f5c40a83fb038e21541288255061a018c6d78111199a04d460a8b4f18221c820bec5750af20fa4005852301ca1a2417a86b9073e273415940538aea15ec24280190f4e009c005850d0aae16ec55385ed14da0e3c0c281a10a5602a43b88bc9152627040298919129a241c4aa88ab0faa223a029ccfb12ca1a343fe87fb147a266c53285d1138611845768ae70b65006623b8053003205f20e3c9491242244425f892e838b1f8c490405386b21afc3558485001607144e680530c8600e411681ef0a120f1429182fe838b17d41ac800b0aea25940fc855716ba03942e4852b14960c141cb820d0be630fc651868d1ada25ac3fe88030ff620145008a3f0f46266c53287d7102a01441fd8daf199a329462384a914e630445d6898d132e071404a8bd90de60c340b28ce902b90716247806319060442029c5f50aea002c286835912ca15ec2ab89cd007619343218ddf083e10dc0d585bb169226441cf80a905fe0f1c10a81c5038e014c06c868d152a1ff440187fb100a280451f87f314ca1f5c40a82170e721abc42a86db0cde0ca43db8463121a244c392887e8f6f24444a383a712fd1e161c480c707091d060ce802103991cc631284708c6b2e9434845658c4a17c2005c7df001514161188d8e89ef00bc41f41cb86ba2b92021ccd70e6221da005c00b00861b1c59f88fe8087010c2b284f6808714140e5804318d114f609486c48a330b845c7440388fa32a441c41cb8806072c00583c114fe14fc4e682748a0b010c23e85048a130d646ba44038086072c23e82450a7e149c19082750a4a039c6ef81e906020d6431a42378bb617d40af8a74839714fc021847d0016149c0728c9f0fd5033632f895080871edc0e588f3019a1d040214229828a0a8c684404390560d6400580cd078211f411485410a7a146c3c281d5046e010c2018ade8453072c066847d0016300428083c119722ecc29587b710560d644d5820d12be1fac114839713c230f20e5c53f0395010e28c854100160f042dc85090802010a3c2c3570f09100e00583c108fa140424f85190af615d43db85b90eca010c31c840315722f920e5c0cd03961d0600583c10b7228aa0e5c0cd00160f042bd81cb0e822f9a0e5c82b0016033459f86bb078226ac68e8cb900c611f460085010aea25c410681cb129624d4461888d120a2c6415b8145100a28dc68480b311b6021c5a541cb88fa03342ba89710016300428083c119722ecc2bd8b3f0e821aec4d582f7040e083468e80630f6e349c2dc8a4b05da272c2fa88810396209a4e5c96b0d2a201451b8a331b5e197c4e54a338cbe222a0e5c805146e1ff451f896b0c72072c0e8815f002e28cc12a88b910ee024405a47418c3e16dc3a08aaf14b1033659380cd0f6e257c23e8c3d0b761a2412288f2964f2c9c1d9800a964f14fc3db80cd11e620ac1ac800b08fa015c65d8b270a0214ac1168ddf1a4e1ae24d5c47d093632e42808bb3178d23fe29f8cff0d621ad44d581f50cb9033629f80cc8e2316ec50b439d90c2276c41f40cd80160ecc23e87b7001623fc5b28711019a15d465c8b3b1656090c1ce868896cb17d411589669657192454a80630ff21a544028a371b592b6e21284210b292ad6316822a942f0f641cf4a079186181c45f48ff8e2215ec50388ff168d284e68b8daa940f002c65c87eb021636aa4e8c64500461032388c711105526462dd86888fd711f424d8d1919711c46388800b04ea1ae451d8323064a0ef450b47cd8c5a072a388c3590aea002c1f587b708fa121c5ae89910496192412289fb1a9e0c8451687f916ca34140ea820d00760a54344841f152a16ec3e6896700c61a544028a370fd61e2c388815f0356284a388ca950d2a201451b89d1152a1a544028a370ffa28f42e083ab0f261c4400f8a330cbe281c49a4a3391aa21e46e088ca940f197c4a5888d1b0e24124e8c949140e24cc4e5c8d91b0e240a4c8c3591322002a4d5c47d077a10b4593852a93230ecc50b8b27045920e623e8527176632e233ec5ff0c02245a005c53f0015026e11a817503a5002e3ef809b00162f9a290c9cd00761ae40f885d68017002c33e847d0a4e1484292467d88fa002c2928391008e2a8433e48238d1a200c3d18051100a1f5c3f987fd147a208c41c8915126625244ac895108c61cd460d866f0b3a367c330884f827a2af2005c7df00150dc606f89cb109d08a6072810b041e20aa005c53f06e2002c2b284770aea1edc1dd847d045125be5ae8c4291ff345c6d58b9a8017002c1b8c09b17cd033636b89aa801714fc1b8839501360dc441581f90f6e352c2b285750aae11f465c849b00c6144c06780cd0936144c56d8685051e002c35f4405880a343a005c6c70dae30fc4d489670c861314346896b0ffa28fc1fd825502be195400543719a960dc2420c9df0d690dc635f884107421b1c3db809b12ce15d42b284c5187e1a343fe8a3d0b820dc2420c09b0aea) (q (ReplayFast.packedGroup 6 0x23b405285f7112e170c15682230fb61f94532875b0366061466d40a591ce212440b8557014a23243928d3510f506963af88e311c223ac476889708c62b020d0c00b001a295447240778fda130a029c00b034e15ec2bc861d0b6e0bec4cf4019858e090c146400d803230fc2ba80191b5e014c2ba8019001a002c4b2855700ee17d40d289590cfa180c45481790526256446d898b0ff6299457781a1111906962fa85ff0c2618544818915114e0a4c0bc88d9054a1a443fd8a651ade068616d80210ca901de02985bd0aea0064006824b001625940fc855700ee249c435883b129624144ac88470ff6201453287d713ce12ac3bb8d2b010e023c46d81a111e1023e42388050fae1fec5328aef012e02544c6872d0f1e01cc5f78adb075901de2ba8019001a002c4b28557034a071c42387fb14ca12ac04388070e0220143eb88030eb207e4121835d051e0a540e58297058a061432f89971206222c4538d2b0e6e05140478223036614c45a7826303c201da0e3c5750032069400589650aae211c3fd8a65100a1f5c42a87fd140228a440187f300a600340fc81c705ea2324122848514050bd632f83eb0cc208b642387fb14ca12ac04b8c1109521c8c3cc83d0838f259460884a91946071c32f8d2b122a017417a41a58032085a029c5750032014c6d741a186b2091414a820d1a9d014e00c8967001615d44b2868d0ff629942ab800d09520f1c02981a511e2254c12283210a121e1c3c583b102be06820d2c019019a00644b3800b0aea259434687fb14ca155c25483c70ffa014c51e85b30502057c1d08bdd001a06861ac82450af2002c1908a2d045a0f3c13586b901ca020c06780cb1afa102a029c68d0ff6299465188230952197c5d64019801a0064479800d0032014c47885f50c26185430388ed034a1e9c44d4053801a0064478800d003215d4473800d00322384006801900a6002c2ba89650d1a1fec532855709520f1c40287d710aa06842db81a5199608ae11588ea85eb118c1e48287109e1672115c8e3166a225a0d0c68d0ff6299462384a9078e30443fe8a01145220143eb88030fe628f44758d2b03f223b46d98aed15e6238c0ec889703862d340b680931741014e00588e4803309140d0400d803230fc2ba8019001a0fac00589650aae014c1158927129624d448288c312b2089c3fe87fb100a266c53287d70952311c47884850aea24d41e6800b104a20ec435892703f2155c0b288db138e05720b2c247140505761e68a0114b6333404a818d131a05740b28bd9103e108c2ca422b845600645ee422b8016155c2ba800d07d600644b282f512ea25ec2ff8867126625244818ca1044e08ac3fe42f580320fec2ba80191b5e006400682f70c0a002c2ba8965042e197c3468557001620143eb885507d61a343fe82b104571fec5328c47100e1c0440287d7147e280433084a9182228a40fc83d10f2e1e6c37e8de1023633645ec421780162dea029c96512ce2f9c34688050fae21543fd8a6513361ff451f8a01147a07e41ac8217124e20ec412894b126a2414461895312b21abc6f18ba70956279c1588b3d1a3e1fa40438acf00a6223438f88a915ba333446d421787f61a3440287d710aa2dec0668daf03d716cc34687fd147a294c59e82810ff629945008c11188e356417b8de3036e024c3308bec803300644798019001a002c2ba81a503d623c430388ec83d723c42ab896511621a343fd8a6503d618b40ce85f1078e12a447341eb91da17dc2d94019801a002c2ba89650aae069400c895f118a24dc4838955042e298c0f54217956a22aa0f5cc4102de0ab411187db0fca29943ad81b3030a12a41e38afa834b187c1154019801a00642fa822a8033002c00683eb0aea25940fc85570d1a1ff43fd8805147a280451f8a650fae215400c8927107620944a589051186254c3578ba70df20ac459e83c71a3e014c0ec88a880a705bc68684891665006600585570aea259434688050fae215400681a500a600620ecc62d19a9014e115800b0aae15d40ec85330a620fac3168053174a1a343fd8a6510061d643fe8a01147a2d7c140881b095220dc45f88a5187612441e38c710e0601a42dd85f3030a20d40b081b280a70d6402940198ff629943fe8a3d125e0064316819d19b5076634687fd147a22dc4918c41156a22720d2c00d06b215d4005896519a2014e1d08053034312144c84053890a1a141ec87110be6148c20c820d14760c1200cc947117a3104451400d80322f9c00c800b0aea155c029852f001a21942a28c7f034a068447941a58b6e1e9c10b41a1801615d42bd85b70cb614344b285570bea173c310868d0bb6009c3fd81f10f8607ac53289af0d76084c0d082eb1ab62efa006c1a5001a17d43d38a92801b25943468cd10ffa201451e87d7038a21542ca81d90d1a1ff451e82b30e6a003445a42b3922e2b0c4a9400d8d1a200c3d187fd1402003439a800f0f162fd448641d98652249a0d2c91912be253449b890712aa24a463e81a515d9014e2bd84850032014c0ec86bb0422090431085b7135e2c3c3448da1072e14aa120c6b512de1ac2029c7a700a616dc10bc5eb071e2f22029c485003226442bd84850566014a0ecc4850032085c2e786210b6e36d4344803503b2090410982b38342092210bc57b090a0064326819d00a6) (ReplayFast.packedGroup 6 0x2c3358ca50642091403b843d007a0a944b6873b11ad00f632f868d0ffa280451487fb14ca0bdc190824510ce23644a881a10b6600f40af833706720f3c516898d00c604043f08b7117b205b4453407780a6003400a4055801e1814007896b001a002c4b286910ff6015410b82f714ca00443fe8a01100e1c0451f866b00a601dc2fa85ff0c2618544bd88d9122a068400a843d114e219c514866b001a198c362898d066e0b3466c888b17b200842458485074228341b6844f081901de006805300162594007896b0d221ff450088030fe61fec4cd8a65042e004417b8015087a28a44038701100a1f5c51f866b0cbe198c1fd886711b233346f1898d0e4627bc03b86c5066e34b466c819717b22e84674859f06de19ba03bc05f0395015600589650cd6003c4b38b7b0c0a002c4b586910ff6299400882f71036014c0068015087a0154102807680ab033401ec691100e1c0402a87fd140203c451e85b315e60364502803d0ab607ac5d74015961600ca007c00d0f3a00344e7800f11e2003c479800f11c20054071800f001a014c6d38a59045602f60cf8b08802b038c005896500a6003400a82b105761b141af82970016273c05e8113048605f41638033114a313c66f85b30ffa057c51e826b05022bb44ed86ad0d560e8444d841708ce10ea0bec2eb0065044e5d28c0b117e281c0be868d157622d205ec923116e22742d9815f01790056071800d00a6044c6d380328023005400884ad1061044e005800f001a273c2ef843d0d8a0cdc08942eb99be364c422417d833e214a05ec243158e067c6908d7105862adc05e823f0391044e4b28691100e1c0402a87fb14ca1ff45008a3d11ca23ac40b882d11ce23b46d98ba701e203645768a05005a156c3cd83d10951038e071800f11e5038e0068053001e3754089803302fa25ac0718978850b1c7c41a80951a2105f6029800f001a375401988c90016259434887fb1336044c6648279030a12140be40e38b6e18841968c6513ae038c4e6417d80a600343628b090fe1044e007800d139e23c4007811311e5055e2ac84a88227002c00788e511c2044c15288c88227002c4b28053001a375401986c511da0cdc089860701a2239c06cc691100e1c042d98a050ffa28f43038a5315e601543fd8a65140203c440f866314e62632068c01500222a6c4184027916a25a41d388be801f0034556800d139e014c005817d066e0d6c17685970b6e00cc52c843d07720364175802701a2003c493894b126a241446d88c3059a2232068c94d05fe24a2013c0270a1a356c0ab81070152034206cc4851b01003e142850d12ca0bac31a87fb13360eb400780d8850b184c30a889a81b30bac013850d11f6232c459828501ba21f404380d8801f003c45e88b5166a224a007c66312d618d440387010ff6266c40187a30ffa28fc500802705ee003c22182230b560dd409a8d5b166a21fa221c055113e225444d881301e233344c68cd917b2207c1d18d06875b248447c83ad12150ee631083b887ff28143c542ed82fa0d6c17683ff00a600cc2dd83dd197d0ffe029862d06b90fa61d3860d03322fbc0af83c580c60f3a1d6cb3511390d76221803286530e9c5f742ed890a0bb217fc937120e237446282cd111d0bb6029800d05da05f217ac3a30e410bb61ad803305a7002c42282d307ed0b1e5318c4511550a4e143895f12a6183448b4287850e182448c428d801a2652143c6070fed08c61eb879e84272a6c2f2827c84030a9448041cd95e62cf46f1881e838f25242ff894a834b218c0bb803a8343156c65a4183854a25da029c00d139e014a03bc65f0d1a1fec5328c110ffa28045148a3d10ce2544460807703d5014e0c188f100a6060c5ee407790ce2544579807683070d640bec00d0d8902966f1885680ef25244a888c10ab6156459e8de30e41014e00686c50422011c55085bb0be612141cb8a90801b003441540198dae0802006cd370af2002c0068019034e1ffc36c86230422082c52185f1101e0ff433f40198aea014c47380190aea002c02986a5001a259436986471b2225ac348800b0aae00342ba8965003211c402986a50da6191c472807707d619ac3fe87fb100a1f5c42a88ef11d623840be8a6509520f346088a01145228f40fc88b11a560294476417d9512193c22b8bd30d6102962fc8af3167a00b440f87a9131a11942fd4077801a006423885790da6203c1058cea80a736340064019801a15ec2bc80190c3616dc17d8cea80330034323800d00321cc46c6805318c223ca029c231033a07640298741039a1f3417683ff06ba14140be867a80a72e5c0c1821303e61aec33c4019801a00646c6800b11ca23cc47688e3193a066200cc6270f4d0036005800d14aa23c42ba8579001a002c0d38053003229542bd80770bea23b4305873d112d01de03b88e511d622c447680a50c16225a03bc75f1525006600680530016295447881a10016003452a81a70af615e42ba81c7003201dc5de4019801a002c0d385750af215ec52a81a1038e00641258557034a1fb414388eb102e212447088e711da225c4648bbf10f628bc11187b90f821eec0a2838b147a1c043e98377182a14cc2e181e10df50a1e006800b0e9e069a131c7ef050d072e5d08b4c838f071c47584bd11cd071e0d286290aae23ac47088e71162))) (q (q (ReplayFast.packedGroup 6 0x315c06e83df02fa231c195818d0d72219418b88f4831b255c2d9815f16ba2bd447a417d9882076445641678aae259434687fd0ff6201451e8a0114ca1f5c42a8965107a237c4ab894f125624e462b85b3095635fc0af809502ce231c62f88f482cf378c0db41138226057600589608227002c08981578c0e255a089c00d0a7e155c00588df12ae253c06885770ae600cc0fc80d319220aac074ca7b1121034e0058871107a20a429f89851a621dac401880507421fcc3eb8c2300ae246c25d84eb08c60e94448859d0cde050409d866103ba1c82068c00b11be2e6434687fd147a0a041d080571976034464882ab00fa2242068c9390ff629945cc87fd147a253c40287d71336200c3f9836701a2231c47a83151afd03461408b3d18822b6c46f887110522dfc068891b0a0235fa068c46318361c54337400d801a03160058961002f002c629400d8016258400588f5001a16dc062800b0b2e1bb42d485a50b4e168c2c585610ac6159c308801712c617d44b586150c26155c00587b3127222b448d86910ff629942548d7f078e2e2200bc00b12c625ac34787fb14ca266c40187a30fe61ff451f8a010aae002c49588df12121ecc49c88c71afe33345f08557095212ac043800b006607e4438883d1052177c539898d0e461cfc3cc83d101a2341c248853500c6108c069801707f103461f683a3157a19ba062c00b08fa2cfc29f86ed0b4a2b6455283c3168e173c0728520801b002c4b0800b12ae055c074800b12ae002c4b180c501a214ec2c5800b125620a441e887111be242460687b301ba0e84242800d118e0c8413a8c670b76148c50b400d997a1ff451f82a50019034606880e9801623d2068c00b0dda155c07481130d6a0c8406841578c0e258a068c6ed0d6a0c2c068895712c625ac4c2876b0ffa201451f87d710aa24ac41e88c71ab2094a089c00b0a36219401781e919360c141b18be30b0903764958dc312ad031600588f5018a14e423e80dd19fe210435a8057197628ec27e89d51831037623e800b15b20e84068cc0d12c503361858b40818b002c376847d0a7e33fc42086b500ae32ec51d89d5182e14ac5d984eb0b0a0fda047c2a3111d01de0f781f5071101861278acf00c232ba02ac3570d81014e44c82bf10f900365f080fc801731d400686c700aa337c00586dd1a6e00ca005c00d0d8e002c02a81a700a6188c6374053801a014c47588f10d9e238202ac05500ee00343638cdf1b761b0203bc0551a6e20aa02ac05311c2003447586cd11e5014e00686c719be1b1c013cd3b0d7d003e6918d7a801b0a3401388f3001a2ab4013800f00a600344e7895f011e01dc02a8c3c811f257c0478459137630f40898032811f257c1f28c3c804f003400780cd004e2ab402484810441009e0138d1d019a003c047836116cd023e066800f001a01242408231001e003424080cd004e023c4e7841b08f1023e240844f141a2d9a02ac3e7166d009e00580cd001e00344e780490902055c4b38027151e015435e8a91089e112c1c884590962021c05084bb0a2a2744346808f100a28dc6db4055801a2ab4013c0cd001e00340248053004e1af413f8b66804f0334024800f09020034013805507b61e7a02ac00b0a2a0b8a013c0cd001e009c27a8bda804f003402a800f139e055c4b3800b09020be46b6868d0ffa200c3fd8a3d0f46266c652815d066e034422c84b1010e031406080dd004e0c84122826c81a3002c00689cf038a0f1c068865f056505765b3800e82af03340078b6107ce11640ab828b15f5055e007800d019a0f9c22c804900a6044e051848107ce12c402484f505a5038e1d0848c81a325642df8950819b0034029800f00662d9c240812d02522d0c22c40158e2e2b3c0028285012a3162007c00d002a0154007886911e1003e007800d002a2f7402ac6d70d85005602a800d139e0054478408f9b262fea02ac00f17ba005600a800d15590056007800b002a1a9402a8d7712bd01560078c3d002b005402a89351aee239a02ac01500aa00344e788f080ab005402a8d7711b5015600a805512d60a94323890480ab00340078015019a002c4b2805505ee33bc3fd899b14ca00440478d77120a180430185e30bc212b40488d770bea245c4548967111a008436283371a5a230c16d8a60811f33bc3fd8a65007a06843fe8a01145228f4334808f120a2134323859b131a22cc0e68900811f35dc43580d119de1fec532803d03421ff45008a29100a1f5c4cd8803138a201c10989c7012a024438f872b1452179c1e584a7031a34ac38e807302ce023a068ccef0ff6299401e81a10ffa280451488070e0220143eb899b1006271451f821301a2064c13b8cd917d503465008a290bce129c0ae40cd9aee256202ac00b124e35dc472403d879a055a00ac00f17ba19ac0078daf0cd6003c005896500aa0914190801512ce17fc30a8975038e25cc48188d9114e33bc0bc8805079e09ac51b806305b608a4445401580aa19ac007800b12ca00f45bd80d11946197c190824512e6002c5bd82f700a6003446c8015087a1a543fd8a650342219c40387011336200c3ac87fd14020c84122824b001a198c4c687230ef61c3c362833701e2033458085ab0626087406ccb3500390336453817904d626cc16d888a807b0154335800f0016259465280d10c0a) (ReplayFast.packedGroup 6 0x28404f83d709061e7c0608113013a19040b380a9053e02ec1eb848303420cac04f80a1004206bc0198587045e1bac6aa41af809611340d4840b10b20ec401d41a186561b5c4fd84b10d6615ac096c4390aa902ee1708079029a2002054c02105c2030404e80a9048604b40d0807901760cac6d48175038200ec1c183b106920f545c641a1858202a2096c0c100fa11fc24f8ce7086a1922054c12d035e052c054412d825a02a20c6cb05188d059e0058012825b0274320811301820b84096814b025e20040318079032600e40b3854d031a259429785f50656123c1c38a010d8e1b5c3fe868d12c506365b58a15123d059e0968b5513f6057651688f4822f10c4219832b0d71027606082e1022e052c4008079022602740108d570caa05d4134803b086210cc35c4117818206340b3815d0182059c08982e1004208bc0e8819b07ae045a0c6c11301820b8401080790176063420783d507ae00cc054822f102106361d88327007608cc0c6411381820b84010862d0226068401983dd0f5e29344c380a8834318b41708021018204b40a5880107b201e4208840f085e064e19386730075030655a80c08227067411781d08187119c20640c181820b8427a80c306561b5c1c38351069a02a2060c2e10182044c195827282270b8406084f50362068419382c1015204b410481c10226064a0d8c6851515068627a80c105c200841958a8b05821a1c054812d041207040898426832713d45aa817502f2142c06080c30a0212ec1708021064e00ec0c68111047214bc4b38193081a0e84054812d070e1b1c668419389ea141c23a80490152090c673418d82fa07441c1828b035105f60258047045e0744018838282cf0b8401088010822103c0a6842f02770c9c596803a82270f5c17080210226074409d81170596066c0aec3d5006504ee12181178352011c054411385c208e408b86c706fe0e0413987830de220040af811309761a1c121824515660e5c3bf893d1b62258a08bc2e10042044c121865501520974096814b070d044e1708a8a81a716dc30f85d481a32aa456540c5848a09b44fb807f03e600ea030c00b11d101760ae800d0016018402e88de80c311f429f852509760e4402b405d801a36fc29f847d0a4a01740ab8367001620f44388957129e181c6a285b30ffa200c4028a3d0fe628dc62b83a100ae32ec0318061089203141f58c230a0224e4448855b0556024468480b50b2219bc33181b115890316303800b1a8a200c3f984490a7e2ac402b85b3129e11f448d84630cde197c33181dd12ba03142758c5d144103164a78871107a24e44d4855b118e1c7c0a38b1680c3002c4ab8d450ffa28f462b83a1100a1f5c303800d1b7e14fc23e852500ba055c4a78adb00c2246c61180d080c3002c6a288050fae200c3f985b30c0e055c4a7887110520d9c39a84630b3a19bc33180f503ba034438a82a901a5017600586ed00c22584005828711be0e4402b84bb00b901861c889d280bb01740058061100a28dc2c5883d10e2242460682a50742112402b8cbb09fa139403188911272342409c86630ab901866a282010d290176005890912ae30341528d4507421fec40289d300ae32ec5328a37123613f42728063112224e404883ef095d003600589630016258400686c700162b2c4378c7302ae14ec52b85610b16155c414883d10e2255c49587b31272324446386070d261ff43fd8a3d140228fc5328c570b862bcc59e84ab1ab205a403080179956094a006c00b12c60574062800d0ada005c062800d0016237c02e86130c2a17fc2fa800b1236257445685b71bb2002c48d899312721ecc495894f06ce155c648811319dd017600588df0aae0174005892b0f66002c48d88710cbe1984331895d132608b449c411382261fea08ac1a11271044e532899b123621c441e865f0cc2198c4ae861f132624e40d084a90e320f1c3c085f1030a0cf413c405d86ce002c089832b07d60be434688050fae21543fd899b10061fcc4a7892b0e6a118c02e852f0a66167435c89cd0cde197c330866312ba045c448811500f20aa43c188ac822f085441e8829015604ec012871f159e087c456862113c9045641e836701fa029a089c3eb05f21a3440287d710aa1fec4cd87fd147e20a441e894f12563244463873508c60174299859d01fa2dfc33080a70e3e312438481e1159d03f608b811504f5005e00b800b08fa03142db817d1922231c07e861312361de408984bb170d03f600588df001a03142db817d118e32444a78871107a20a429f847d0b7a0d9c2ab83f50ffa200c3fd8805147e1fcc3d1899b0fae044c48d84dd0e6a118c2ce80f502ce15dc2b9803303f219bc33084a509ba16742ef80fd07e60f1c1e985f30f36061437e811704f1059e005855702ce24e20bec3bb1455059e34688050fae1fec53287fd147e002c4a788df107a324446381131236118c60d859d034212a457783c90cc6029a089c5b70c3e0f042ec89b9197503f624383a101fa077c5a040fd95b60eba062c00b12c603f408980c481fb002c4b0800d02ae14ec3758a570b16002c414883d10e2255c49587b31922231c61886071a8a16cc07e87fd1ab2280465589c882af1bac29d8d4882270034005811312c2002c0ab800b02ce15cc2bb8957129e24ac3d980330b6629040af87fd147a)) (q (ReplayFast.packedGroup 6 0x3382130cd431a7d009e524802684bb295448f40e98aae1af407440c384b212ec64b80c284b3190450d423d94aa0c6c5bc86e508722a8c1a38944846722d425f88b8839b06140e64157899624dc44784cd123105562a38a388247048c49e413b868a00ca091c6071281003600680fe822724f42d9894081ff16ec23f8688801b003434282d510e633cc0898b2516ba03fc32e813b03e601f409140ff8d0e1a142168439142e03fa091c65d0466074c36f802482270b541dd843716ba197409d81f300fa08f2006c24305aa17d4313862d0c56188400683a1086e0e3c5ae813b00fa048c24b89fb14ae044c363896304b21ff451e8c56801b18ac316800d085a10e407fc6870d0a295c1cf86eb07ca26a2006c6210c5618b43138243048a1a1c16a832716ba197409d823300fa009442c85e901fe09740aa841d02ae00344df89a90ea22ac20aac04906ca0e0c1c286eb02a90976343868500161b5c20e8b9d0d790966265868c847b10dc1d9803b004a29f211cc437094108c625184a108f6144a117c6450632104a116c883113e243448e89d91261078e0f1823c84572cec5ab852a84430b145e2421380fa03de27e81ca801305a40018d0b04a203dc004420d85860c743ec827482b30b6c010863902f229841da8a9c824b00845e880a10a2e04940ac42098c1a099a100c5490d6907462638598818303044e6854f064a1ad2094c3610d7d043621b849a806b09141908307030200d401c81e90aaa09d2007c00f14aa06bc110400f801e09d41108321021a273432c807f018a0f3c34d85d309450436086800f04ea04a40e8820d044209d437086d10cba10dc02b849b04021a0c10486990bda31da106c20d1701074611086e10dca1d14109824506421a6c34b84ff04d600940bf81d7041a0742094c221021a003c13a86e10da21b8c12283211a9e0c1c094822b04da0314697842d086e11f429284e900ae162434b8453154e31da115c245060e1a6c23f821d8936127421b825e821b003c13a82210dc21b44122803503d2081423e810c801f088437086d10426091419086a9010a217c00787d903ca09c4249810d8d1216ec63b400f801e0794115810d043a09b42dc869913ba1752115c083007609b468984350d32374a110c3210d6a088400580858a7e021210ec0350439088619086b30d6a10e40fc824510be07a401d821d821a344a109c24506420b7c6a0826b04da295403c820503ca00ec10986b308721ad2102c2450642081210bccc318ed084e368832105be35040744209848a0c84135826d02fe01fc102ca711a9d0806122832105ba2d64136807f18ce03ac02381290e4d07e619086b30d6a273432d8105030107de4e6865b064a2c320f5c6c914b9073619b8d2c8397152424e41c98c9e1c1a0e3c4f90a9230020c6c18d19dd07164ce807f0099070615289a0837f090c3e541bb866e2a0a0d8c06d091d06be3688944835310d41388d23093215520d0c06300fa123c4954193928a30846b1805682fb2174005887082cf0e3c2f5415d801624ea0a5c2450dc227a419086b3133a348c0828a0a826720344964117886a00ea089c47b014712d4258812f014503b65ac803a81d302144a240d791be25740c7827c8193253c27080e91731030e268891109b2221a060c6b30d620c8c2a640bb8c561a82054c26f0921027e248892a813b0f641da840c809f00ec4e68652802702ec027803b00260084316811707b20ec4206404f802618b402740138176004c27a85010a0e142c04e82e100420cac061809f0c72101c2048401015204ec01d80c902ea21640c98d711b8902a619582e101522a2c07f842b0f4102a619584bb05c20324054822f07060e341088343069e1b1c0e4815f022502a60648167065612ec17080a90352030406b858102961ca413581c901da1a14343813306fa2eaa0a5c0d702be07041c1838d068a1b1c089c9631b62255a060c0c9065600cc20a80ff0182360a07fc6850d0e0e7a060c03306560b840e0838d0dae160422a40a99b5206fc507409f81760b84010809f046608bc01d80a9022e0ec44d8840d0732030434440d78dae0d441c340c18486098432a40a9813a0b840108b750296030204fc09d05c200840e880a915162dd4122814b013e23d2054c0bb051205d401d82e1004207441958013019205f405480c081870cac05d80130a02141c17082390c7e21a44ce8bb70d0210c42aa40c1876200cc1ea80c2813f004c27a8507013a286404f804b042200c436240a9837602a40d440bb813a0b8403c814d16e902a61a58208813f0b840108258809f05d411982888027027428c814b00420b8406b807d01762a341958013009e027c01d817504660a245718b710c5a19040d7868702ce00c40d08586809f0f5c1ea80318b06002c2c4401380420b8404e80bb0a32052c05483d907aa00cc02780310016137c3c4801302ea1952018c09d00420b8406b851902960f54019822f07360e6406080310392098434440c180420b8404e80d70a32052c1ea8033045e0cac3c286d701fe0572054c02105c2027406b807d01760cac54684b7013e00ec0ba885918be08cc5e782890c5a06a41068a150c7e07dc01081a90422012c6be8a4500c60a242fa86410f0a25943638ca517de250a04fc3b1081e102c31f84671afa10c435c409d8152) (ReplayFast.packedGroup 6 0x3244b1412b825614f20f5c4dd03d500f625e803c842f1324114420b84860a1a068c0d11b29080e121822083e311fc5ff41ef857232520f6c3db09ea12da0ddc28f00c30d5c03041a78016250a0b3c4db00de2fba09ac8070e02200c3f98223169a0dd422b81350b5d04c62608a6719dd04262608b2919dd030e1a0831b04b61acc21c8387070a04240f7803a817703cc07d81d0810b04c417d402f806e2d744304011821607c41348334801f00bc00588f5002229540078503017631da007c02f001623d404282031212003c52a847d0022126c61083a1168e018c0728bb30186059c173821682cf231c456896112ae0ab40b7860b13fa1702061c3c3139a291a05dc02f001623d452a847d010a003c663802f001623d452a847d0176021434b85bb0d12059c2dd847d197617ac1cb822a817729544f185030ee500be4a286d10d7e23a44a286d101861af41ac826105ee0d6c019845306ae155c017801112821e3400788bb11fa24b446981a7053202ec31582e70d3e17c409984bb030a1dd20d3c8a1001e22ec0d3893d18821f94380878d11fa1b440f6888503761afa0d3c00f034d07b645088fd001e22ec5d8890f03da069c49e41ed8c2e088c1318c40834f187413741a38cbe24fa0a5ca250fb2196c69e412984320bd45ef410f86ae23a2061c93f0cbe00444a040518cbe2502017c6d1004d004602880110f1a068a008c051005e18f40f686e10346052c67a8cdd002101460948944802300bc3118129127e00bc31e80110fba18ec0f688f5018603746b540118252004406188e8802300bc311863b0c7a17d40d189f500222474485889d124a233c6b4818f07961dba008c6e1034627a4297802f0c7627d45de8129021e02ac311863d0bea07b4008882f1032244c45a889b10a223dc46689150536152c0288769136a2c6a028c3a902de017c5f0825504fe01a43ab823c8023068c017863b13ea2ef4311863d03da00444d387bd138a1db2008c6e1034627a4297802f0c7627d45de86230c7a17d41d3848b0f561ec453289b50f4600445dc8051034e2afc119854b113d069e01783a70c4618f42fa88c10eaa229a0d1c8e9025300bc31186e11ace069a087c02f0c7a0ba4370810f0d4502be4d28549015e072a087c02f0c76188c31e81ed0252143c4fa88e311da068c087887b11de0a9c44b41a3915e2254467887913b22332094c6e109f6030c4a2812902a60b1a061c6e101862692087c22d1171015603088f4805f1b8401789e911ea1b8401789e900c100be08786570dc2268c3ec802f03461f7435f86bd02a61a841bc820b006208ec02a8d530251068e087865710ca2512017c10f0cae1f6443289a3005e015447441538d7e04c435e402f85661b84350810f0cae268c0a987dd03460b04598802f058f00c44c1402f8cae2674084810510ca00bc16382e90597292c47442c786a20e22160c6e102a6068c08786571346203a0d1cb8b139d054e08781ed03460acc370869f0976195c3ec852f058e07b4370869f0cae1f6429784f30a16231c456895712ba28240a941a3821e195c017899d020a068c160886511d10b0612380b083470acc37086a10d3e043c4ce81090cae1f644d1802f05820ba41c482cb09e6203c02583e7034617c2165c50f0cfe0ff42bf85f085832ec416086850bd60f8c40742c7915a255c4958a9f0f7d0b062dd8689073217aa159c10f0cae219400788e8821f1b8435886b3021e0acc6ee803a85671b8416041ed8dc218bc32782b30d621acc08781ed00760b0621886768567193c31786e10cf108161228321079e0c1c08082048553054428385b4853f1524625428d8b72175a096c6b5025a1aca142c33305090a2e45d800b118d0a262db8b1e850f01e4162826c850306a435c42618ade0982137c5b717920e3c5dd42618ae200ca097c453025e00ca12ec627033e2bda12cc5cd094108f62fe871717e6321a0d7c48315f903a61228306818728ec370855113d102c6667830280ab29540d78a551276097452a80e900aa02c426a80c311a629544968a55001e22ec52a852f190a2212061cdb900a902c63ee894480ab2954058805505a2234a02ac26f14aa098464c825d0186096405880e9047a003c2978b63050e0a0402a88db0d9e232a02ac33f00a90a0649e8281121d0a1e6a1893d12360a0614088ba80ab15f402a4281874e221447e806f028a323c246426f94aa24ea130c0b104ba03a4297826111aa24bc6a882d10f6a244405d89470e962522130c0b104ba03a411e800f0a5e09bc130862b01761a7c173850e84df1a9c6a8887911b6232c45788d10d9e324a130ca55127e2954058825d01d208f4297890f125a1d2c130826f0f6a236a130c7cf0d9e328a058c25d01d208f452a852f04c202c43538c99177a1a9c64c893b05ce243c5b1826f074e122c3d58a0114ca1f441408abf127d0a0649a88fb0d9e1c12137c9311202254c4a886cf0f9d02c612e80e9047a2954007852f0162096449d88851176250413786cf11f909be5eb8a010fa20dac56840b184ba03a411e8a55001e14bc261826f0162221213fca3d1402366a058c0b1126a22e447d86cf06d502c613f80b11b950986074823d001e14bc31580bb05ce098414086be850b2d74359428186b60d641ae427f81620e2c459426f917a24bc4438c6b135a)))) (q (q (q (ReplayFast.packedGroup 6 0xabe0be82ae836b04dc0be81b485ab05f437d41c3826e05f40e141b7826e05f40db42d382fa04dc5fa42d182fa04dc631405982fa0162166c17d17b10b1e09b817d17d5029e09b80a6858304dc0be898e857f04dc5d042b9826e05f460342b3826e20d2156c13702fa2632155c13702fa1c8a153c17d026e1c7a14dc13702fa1bf2143c13702fa1c6201fc13702fa00fa142c17d0ded09ce0be871a805b05f4016422d82fa1c5a112c17d103d08760be8ace84330c8402a4207864231b40964005800a255a0f1c20703c507fe297827483bb120c27641d18c5a06861ef8aa682c70f5c50e4137826e20ca0a0cc0302ee1f6209bc00b1079049e4968c35123d007e659890d09ae2472003c17d000e30a400f411989ce0f0423f880a81eb13f410c40ef84de0482049c1e90439022e6718598810b253c269892a80cf00ec2a38a3480bb138c4f98b0280af16c4042402b9922004a014c00f115a0ad44b14013801e258a006c9db04d609c414b806314d21a42002c96318e62584303868d0ffa28f42de80e9129e26642e0815f000a004c231802900ae231c006802b128900364b18c7312c2181c34680e90ffa2804195800d112206c4495405792c6181c34687fd140221c441e8c8b0496246c1d086070d1a20143eb894f1256251429f80570806308c2808557127222440a081d080532584231891b01de0e840af89630b7a14cc4a2892b1976015c0158d18802700a44b189610c0e1a343fe8a3d0b820e844cc815f100a1f5c2de836710e220f414081ff002614bc07a85330b3a2514495855700ae00ac463883902de13ac11289390eba156c116402b8656019c02e40138c0e1a3414081ff00521ff451e899902be20143eb8a0106ce21c441e859f0b2a050409b8449112200fc3b08225028e231c195800d85ae0684139400592c2258c63986070d1a1ff451e899902be170440287d70ff6266c0748367129e21c4414883d001a00ac20f842508422b6c2cf8281089204640ff80a70e4600fc3b08225028e058c15f81ad118e00145e788df011209f2006c96312c2181c639868d0ffa28f42e083a11332201451b87fb14ca200c3f98a0101d20d9c4a78871105220f4006816f02e222b40ee8acf0e2e115c231845b0f2a1c3c48d801f002624ac6ac81b7091e16342c9808b1272197c4ae862d07be10340108891056e02e2045c4a90956024c1e8866517d9004e231882910e21c5c3c88487075500364b0896318e6181c34687fd147a26642e080e9129e231c009815f0656019c46f84870c0e1a343fd899b10061fcc4388829107a003414b82d505ae22b4448816d03861c5c044879104fa0eac0d68463050100360af832b00ce237c243860706ce21c4414883d04e6018c03e800d11221c5c3c883ab08c607740e180891461019e1218bca801b0cac0ed816d0fb222b435c800d18a5004e46380e912c2258c63986070d1a1ff451e899902be004c0b688ad05aa3592009c6070d1a1ff451e85c112562b0c2de80dd118e266443888290e2e1c3c195892b00ce057c303868d100a28dc40187f30ffa28041b3894f10e220a42478285011622b40ee801f002635c42c98891024e237a045c32b12561ff45008067091e14bc35c815f10e220f40e1808b1122317c02a408b928a14bc495815f100a28dc3fd899b01560afc6e8808b12721204295842d179e237c04487e68117022c0c6858f01650a161e7805480cf057c438883d00c609cc16a82d7115a019c44842818d1a27e433742678c26099a13fc07f139903a647a8c730dda258c07489570b2e2512102c685137903a648489610b7a181c13f88c7048a0c8414286b30d6a10e401d81f309ee07a44fb82051a9e0c1c14b8cff066e1a3c6988dd1100e03a416d87010b5909fe3038871107a0ac43478d310ed61ff41d08a3f128a03a412980631976356449540e9861603a4495853f0d6908ce29f86b8845f0f8418041ed9272002c49641358096011c0188aa0815328f450080a90b8903a600585bd090e03741d4866b06ce2b2c438883d01d2231c6b9830d061e1dac0db8233026903a600585bd090e03741d086070cd60d9c565868b061623d412280e90a5e14ec4328543129e1bb452f8a4110862b344ff81e90ffa018c1838a01195e146c28e8dd1127218dc16d80cb017e2fc40f6822e826b253c2698be90a5e03a600585bd090e03741d486070cd60d9c565868b061621c4414883d0d6a1bb42c580e9099e24e442384c10ffa16cc50081e119561bec1278bf481d316f4335830b0d722d7400583670d161ad437684870c0e2b2c47a842d05fa377c0ed81f30466231c4fb83cf048a03a46a782971ba2360c2918337130a0b6c09a88ac8467162c303800b0cd60d9c565887110520c3c158824f130a1dac3fe824d0cbe280437a848f12ba24e425d823283bb19bc0ee81ff0e2909be3ec83310aa61f644e6817b04de09c434283bb0bb509be3ec817b0aa6273424c826284b3052c12282590fb214fc354817b0502098e2dc85da84b3091423f8275139a196403f8cc104b21a220a9cad702a6316a11ec2c51a65049e15580b881d7049c075423b995e122c5fe8c8884670f7c24085610961005e0388016845b11240ff871e845718344db8208845305c44cc4125859e13d4092422180d2095210cc54903e104a626c81288193) (ReplayFast.packedGroup 6 0xb0c0dd412f84ca0b2a030c063025604cc08781f91282006447e800f128604e449d86cd017624fc48f84d313021fec53288030fe617fc1628243103a018449689e7025e33b2030c061040504ce12181330d12120c0078943027224ec00c88fd0d9a02ec49f810f123e134c0fc894113021fec53288030fe617fc16280630256207449689e7037604be043812f188d06ee12181ba8267003c4a181391276006447e86cd017624fc087891f09a607e44a089810ff6299440187f300c617fc5f782c5048604ac40e85b9127a0e9c4878125125a279c09784ab010e06ea097c5330a6216342ad82df0cdd04ae0078943027224ec087891f09a6006447e86cd0fc2123c15282bd1402234c44287fd017607e4346812f127d043e0078943027224ec00c88fd0d9a11fc087852f04de0a5403e8495110a138415e87370d22155c4028a3703ca021c4a284b3026604ac02a4295928a043c137893d0fb2003c4a181391276006447e86cd15f2250402a83cf0256057c0ba89790ed5043e4a28af91282043c4968055048a16842dd81a2821f003c4a181391276006447e86cd098e043c03e8885057a1a444028a3703ca203402a8321128a0964095410f827224ec0078943098e11fc25083a101de043a147c27500a9043e49e800f12860a3c0878123136d0a3e57c8944844f08944f5420b801e250c00c88fd056204e449d86cd1342089c348868f123e24b426e8349121e22840e88119069503b612189db041603b20dcc18506020bd20c5c3c7166d03660078943003223f409c893b0382201c38086cd04462b8430a88030eb2057c0d981b90316063c49f81af125a1564153870b01b106e630a81b88507110412b40eb848a0b141ab820b149603ac1474073845a0ba4397807284cf1b3409e835f06e507e609c86d303f223a211eca4f011600741b781b8840b01f45fb412b95f20c840228a4b040a05fc1e7812b1a5d081609c893b001e250c1218321047a2214270801911fa1b341a741e5803223f409c893b001e250c031807d110a138467b40cd819a1ae20ebc6b91a360d6459b830707320e3c0198afd040a0d6c1858c9b0d89036e2db80bb0272075c09a83e501b5075e2db8b3703ae07941c785da80af16dc4e7805719d50416369810483c70e1c1c186e903c5006647480191289095e2af82870f9107de36b89ec825f17fc4a0410f827224ec007894312821b24133868d1302243c19f812281770d841a88139063a011c08780bb11d2091c14a812f15f502ee09c893b06c607dc1628885028a092c0cf88a1030a043c00789430d9a095c1a8831d02ba24b42ab881d19d6250419686150446200c40288070eb21f5c38081ef182a0ddc57580bb05a907de1b18283033e22840c2810f001e250c09c893b0d9a095c1a8831d008e0574496881d1176089c3fe880311d228043ac829f06ca247c67589410c2a088c0d9816102de05ac49e85b703ee176c1d08b1117de14c417d4365801e250c23f8afd127a05bc35f86d302250d8e087800f128604e449d8351063a0574496855706c622ec11387fb11d22994123828f010e12aa1b1c10f001e250c09c893b0d9a095c1a8831d125a155c121828f010e063407f891e84af0a5c1b188a1033e095c4744363801e250c15d836196d223f21a8caad11d10cb609c893b001e250c364898506a22684196893c84c31b2c158868f0ffa28fc5f04139928a0984656408d82720234059435f8236047c623435d891234041274351921e003c4a186130d1d0d3e190800f128635c41a6c15f022509864a28cc504c225141ac88e882770d0c09d426184c225121a5c93d0bf224fa1a4c00f12861864301860f121e24fc0de893c868f11b4154434588fe289a0dfc26908fe1272079c0f30b3d056631c85b9037e056219fc1bd127d0cf6369864f0e2627a421a8a3a866b0cec156432d837a247a18cc35719d503e63fd8a6514e5025e04b827b023e0632039c49101f201ca103c1bd0c3e24ac4c988df112224e404888c700de003c4b184db008616dc18c899b14ca09f42568185078e17ba0dec335065a187c1e08a9d07b2081c0de85f0866b187c2db864f14a10cc62ab89450a82100a196c61f0b6e2944327861f0b6e11fc3b285010046081e23f8b390782187c2db8a51013a285c2258d7c825b11fc077849704c5041608289a480af186c02b41059446287a01ac321025a041401a41f99502002c0fc8321048a1c4c0968675040e348c16d817e864f1b1c543405390ea014a0cac195067209e2092c48302490c962fc83fe863b2b542be43198f561d8c5e0431785361ea2189c3950d110c1e1f18b36860316e42418d8085ff16e41c885d485f701a403882b285f3255c6988960856b16e454241ed856a05bc5088c5082bb07b4263815d0d162e6214fc7c30ddd011e0258047006107160e2829e85d70f04207839b1a521d920a0c6390aa6050208cc63905d604640a0c9cd02810bde121823c85eb0d5c5fc8a4a85a30cac65340b785a202da176c5db0c961772175c3c1184505ce23f8172834f069c4b142b38566087211dc2a7043905f60be8ba8826f05f409b823a825305f409b8128801305f400442e9826e05f46434015826e05f400a42e7826e05f42ae42e382fa1c52052c13702fa029216fc13702fa2af216ec17d026e3562127c17d049d)) (q (ReplayFast.packedGroup 6 0x3c1494157801e055a064c00f019105b600784048273003c4d44135801e365a099c00f07e904be0078c728257003c62b4127801e1312091c00f1705047e0078808822f003c3fc4113801e1432087c00f05e1043600788aa820b003c4834101801e1bb207ac00f0a2103ae00782ee81c3003c46e40db801e257a06cc00f0a25031600785148177003c4ad40b9801e190a047c00f152a23740478906814b1404175405788f6224402b80a511bd015e02b896113ea21cc484889100260a9405c89570176231c01a87fd147e0314031807b04a626741858233004d00d60078d97129e004c3478c090bf200d44ae40c5912213ac06c40bb801e02e44ab89f510e6365c009824514f62c5419082050a7e0e840d48b9f1812057c58940b993ea02e419082588173003c00989f5129e193c15a891b09ba21cc48482a51b2e231c34887fd147e02e40318b07018902e61dd884a80af003c44884eb08f6004c33580b90176231c648805712ae052c36380f501d20c6c06280d99842009a062c06300f6273435c84990b7208dc2ea40bb801e0c5410980e8817311ec052ca1d07362d2202bc5bd0cd6224402b80618a7e009a02bc4eb08f6004c24d83a110821b1c17c400b84de1ad2003c00b000d014621c810c808b0c7c062403f85be0a641bb821b061a08ea01ac691041205740e8891a804f001c4a2401985622c82003c0071176082c3fe8a01147a006447e800f128604e449d86cd11d2207401a893d007e2504082891f09a62e9c0138045121e18341d38199167a12440b482fa804f003c4a181391276001c45d88e9007e25043698027125a041448f84d304161fec5328cdd0951011600c88fd001e250c09c893b000e22ec474803f12821b4c013892d020a247c2698035127a082c3fd8a6513361ff45008a3d103a0f1c18c88d3199a029449f8ceb039a159201fc035127a001c45d820b100e1c0440287d70ffa28f40078943003223f4158813912761b3440e82291a620e84331803f008a014410e802d0f26015c33082a70cbe04f449f859d017619b457088d280af003c4a181391276134c26e83aa80a3001c45d820b0ffa28f462088a1001e250c00c88fd056204e449d86cd1a6220143eb83a515b6197c487815d03a224fa022c0071176082c40287d70ffa28fc0078943003223f4158813912761b341878be104a6247c0318c2708fe12ec24f403f808a00d449e800f1286006447e80071176082c22485570cc61ff451e899902d231043fd899b11d200fc3a9865f155a065c4698cc91a59011600388bb04161fec4cd801911fa23a42ab811d023e2ab43d288d2806b001c45d820b100e1c043fd8a650ffa28fc500801911fa003c4a18139127623a4158881d006a24fc02288a10cd2197c4a081050da62c740e4891f004e0c2c29784d3125a09445fe803d04ce05841604045806a24fc02280071176082c3fe8a3f003223f4007894311d20ac402b80511281015e58e833d0c660c2c5b985dc80a300d40d140458c9e014201ac045139a006447e8007117623a432c8a3b00ae250405d88d3006a228431085b704161fec4cd85ed030a0674696833717020c1407083070065011600c88fd001e250c00388bb11d2015c4a080bb11a600d445086210b6e082c3fe8a3f056217542eb815f02ee094406d830b03ae045c35c4035800e22ec10588070e02200c3f987fd147e003c4a1801911fa0ac409c893b0d9a207402f861504462b843318b4d08ba0afa003c01911fa04e449d800f1286043c48f8007128a018445082bb1342200c3fd875914ca00d44a08223008a1854469813311d209141e7826d02be0bc40d980ab031e24fc05c8afd01b2120c0938135031502e600c88fd006a003c4a181391276043c48f800711d20f3c0af84d30d9a044a022c0611142006447e80351282088c09c893b021e247c0078943057626844018759128a001c05d893f0c06011449e88e904860c841e780eb02be06e40d94035928a043c09c86d3150200d402a4045817222142de801911fa04e449d810f123e003c4a1806111420aec4d088070e02251400386cd178623a418583cf02fe011205cc00f128601844508945017624fc301801911fa04e449d810f123e001c26986cd0e76340a030c945000e003c4a181391276043c48f84d3003223f436688e9079e057c0bc81130da600d450f4007928a018c0078943027224ec087891f09a6006447e86cd025614bc298853300c2234c15281c10ffa20144038a3d140228dc3808491020224f41d382190d6a1b4c4a0899902be23a4122812304d606ac16d8885028a02e4575800682030a3c4e683330202319c02a4123801e250c087891f003223f409c893b00c2234c0e088070e02201451b88030eb20a94031812b0a5e134c450812302661ad4135812f0da6057c03c8941110a2a0c30a81ef028a2df2099c32111d104be0078943027224ec087891f09a6006447e86cd0d7209ac4e6899d0699048e450800f1286043c48f801911fa04e449d806111a6070440387010ff6266c40187f3054a018c09585330a5e134c366881d04ca0bc435c86b500f21b4c4e689410246044c49e8223169a2dfc0b68ae1057d0186031800f128604e449d810f123e134c00c88fd0d9a02ec03088851ba20af40a284ef100a28dc0598087026604bc1218cec8267) (ReplayFast.packedGroup 6 0x2c02940938b6e2d22029c14b0a92014c35c807d007303944e6403788fe00dc27e854901ee126c1c8823b0a9200dc27e849b009a0e440808027041600e41db8a3a80731ae404981cc806f002c077803708fe152400582410b4a02d403e40378016152423f803700a61ae201bcb5d009a15240058053048e00dc01c843709422ecc0584037807607a401b81cc809b001c02680af01fd040623f8c2f035103fe02684fd0a9207c402684fd0a9207bc23f8c4c809b013427c800b01df152423f849b0396036e5d98066809b013405cc9f500a901360268012816b06a45d98b5a809b002c026805300a901fe23f810b0206019c250404d809a152435a86b9139a01f407288f480fb11fc132806715b10136005804d11ea014e23f854914760ad44ea89df185a009a026c00b009a152435a86b900a623d2026c47f0a9201341048bb304c9014e484891b02ee0ad432e81db16ba11fc015807d00fe0cdc46381c717662d04029849c80ff30943fd899b155501f661287fd147a20843fd899b10061fcc55588c712c20da4187866f0cc2117c46f800f844a07da005c00700160afc0b6400b8432001c030800b001e11fc1d984a080cf0e44013400f801e018403f801181d2267435c400f8016152427c800f08fe30bc11d400f8022003c2a4827501a227d400584f908fe126c1d082f880170184003800b04861ad435c806708f60c4c05c40678d721ad400582f700fa019c160810080fb002c1218aa901fe31da01bc25901b5002e00580371212003c00886b9155203440bb807d02ae1a5446f8957112220a448d896103de24e44028091074a16cc51b815f11ea0f3c0318d09016a023409f83f10502198416f407d80fa13f410983930945034613f80ee8017002c01b8127001e1ad435c894f12ae246c306822b0f160e840af80d080cf03640334037801e004423d803709ca071424d83a105f2013403f8a78806f003c53d800b023e1ad435c8101017219c41d0874d12ae0dc44ae400b801600dc08040d18172040409c8a6f133902e623d84a1093601fc27280d080cf065c1c9849c80a716941c881a8806f193c137886101de16e435c8037007209a43284011800e02e4007806700a605d42a88011006e0414190820d0d6a03464ce81008173003c033887b057a2382033c1750aa201f423f83b70941009648482bb11590046008847f042500461628aa90a9203440078053004a057c0bc81bf002212ec15e82c2804b05d401b8039052e0414007805308fe019c01282c51552090c67880b90cb204b40aa40b9804a02e40e981cf033608fa008c00f155222340ba80370072014c23f806710fe184c16283210a9203440af801102f206fc250888909760e8459942c5955215240ba80d1001e0414121829705ee09ac0af805302f20d1425d82c3057a22342d98888858724142d9890082eb003c0828243052e276c17b826d04d601fc01d817500a50b0603f899c81a3034400742bf9552062a0e9c0250172074a082c297011e041402a416d864e05b2082c3211a810386070897902090ad623f82b51766009c132842915b10ad623f849d0942169421481a882e705cc14a83c30fb22f520fbc3390669071e01382fd0609014629b82850f890116030847f024604ec1a1825b06f6071c06c849d00a201145d9826508a2009a0e3c06108fe07e412c81a8836714cc2988311050a1df20b9c5b71645050637582050d6d046609d8382813b00842838d7d0139045e1ec81b281b7082c0d440bb865e013a015c007005502960728026808706f405d8043028205cc2dc83c10c7217640af897d00c60464052847f038e036c145816d022e29da06dc043028205cc2dc83c10c7217640af897d00c60464052847f038e045c0fb812f14ee231a021c0a5028205cc31c83c10b7225f45d980db0086068c3a3805481b706f405dc0bb0cbe036a052c63900420292150c20505410ac6181868704c90a8e1028274854304a40d4423184621ae42dc82d91475069e31981a701ca16e417f85d5034a10d40d441a78c660bfc0d3429f944a1acc1118a3a853316e45c242958b6e18841724293846e088c01d42718642353c5168dd104da09c4161817e8437120c1228990834318940d041f9843607e401942918d661ac4111886c836314cc0d8423b835215a401341838a0228d2023c309008e099209ec143027a08ea086c3db097103860c180e10542043210fc60d0651034600380d084231d241088202815f13f423f80ae8013087c00442618c260982147c039073903be23f80ee804f14ac01342658a4e009a12cc41b004d08de2a280268467147c01342318a36009a072c0e5004d039e0738026845f147401342298832009a111c543004d086e2bb80268417158c01342098ac2009a102c53b004d07e62b980268253121401340098c2e04a2000c001001102be37380ae83df303400941e583722e52033c4f900cd069631981a4811b0a8c046405d8c3201720c9c0070325075e604801281db0b1407641cd848e08ba0e4c6391a49027630f809c833f0b3c0cf415985b605620a9c6d502a506ee6b9801283732e7c00941b3876a31520cfc0a1033d06a62928026833f067c5698290834f14b401341a3800e35ca007c00f034d067600782ec832f003c11840e9801e03a2002c00f0009062e0078d9882ef))) (q (q (ReplayFast.packedGroup 6 0x155c40189c5105219ac017889100b222b402d866900da24e4241807511be06d40f2406d900a1f5c3fd8a650ab600f414d82ad027a1ea4166808a805f092c3fe8a3d1256255c4ae85f915e628042698829028a06c4017807305aa089449c8669057229aa02cc24506420b6c5fb8a9904d601e411187c6805f092c24184a50ffa28f4495895712ba17e45798557100e1c044028a371402134c414814500b200bc03f835506a614cc0368033091a02cc06e8087021901664ab895d0bf2051403987fd147a2bcc40387011006271440284d31052237c334808d011208940d5885b00b20792039c8070e021ff451e8072811b05143eb8a370a6601b42cf808d0505022616a827315e101fe125802f066e01fa039caeb0b8501463fe8a3d12ae00444a7800112562424414804d0cd604d402a807304ba06e401288ad0f5a00b402088c6805b134c3fe8a01174e20143eb88030eb21be40f6816f005a08b40378b3316a61ea4387808e808324ac269895700a20fa41aa8353123618942dd804080e700044958011129e134c4ab87fd14022e9c02a88050fae200c3ac8a3f121220a4026866b026a237c15280730436231c37c8019005a08b43d4870f0112183c0f6816f00de2ccc5a9808f891208f2044c07d0107068448d407d90061e8c3fe8a0109a618341d38d4d02ce16346ae40739212237c1528001125600444a784d312ae1ff45008ba700aa201c38087fb14ca266c51f8829026a24e408a8559001e0a2c37c8019043a089415381f703f634b41ba81910b1e04da007c90911be0a94000892b0022253c26989570ffa28045d388070e0220143eb8a371052013433581350496091419083e900fa06e44568083001e14cc0a180f101160ce418b400f8ffa28f43d6800f00d70a9440387010ff6266c3fe8a01147a09ec13c806b012a061c03940838156085c087869c80fb246c31281ab0106224401082db013601f2041c805146e1fec4cd8145012202da03fc32505aa0dca03eca99064209140c0822304be09b2028c2470642014203ac749014206144c4401f95e6007a035ca050b85013600880e8806f289414f82371399007e59e821c802302e463b8011006e264c00f403791ea00dc00f805718ed00fe1908dda806f007c00880370056023c0ac80e0806f004c02a896118a6062c000892b127233bc3fe8a3f1402130400f80110c3e000449580c1040a00dc02689cd0d56231c10380e5029e04440318bc0806f00dc1df80d2806b10fc2208130803f0154008818b007e004c4b08957003e231c0a388ad006a314a00fc03f0022000400f8c76806b0f7c0ee81d9088d007e19082450546007c1e7826b006a02fc2418bf0803f0a8c0f98ddf003d00be122802e807f162c000803f0026062c4148909125625844ab8939118e06ec30382f90d1e1dac1d482dd0ffa1bd451f8be106b9019612782d2807f0a8c01f801280a3353c564827102fe345201fc001040a0c84122801103162424495896112ae24e426086070d1a16cc3fe88030ff6057c51e87f314ca0f3c13585c1006a031c06780cb07420b6c4568b4d08ae16bc2058557165d00460088054806f081435c40118022004a00fc209040a120c0d44011803e00441048205090600dc13282f30073039453c40378182081424180650d7206a41148a3a802300440c58001006d00be101827080230914190801f000208241028483054606a4132842d0072197414781f31ba209ac2788010803f004c028802f0316000446389090376007c4b0891b0cc231dc49c892b1052162c01f805711bd00fe34888070e021fec532899b10061e8c3f987fd1402184c13080970cc60a1c15582e70e861c3c5778075007e0e8c2118b4d1ab901964e686ab01ca0ac202bc12901250146017804d86420a8c01c865b030100e601c82a2808f05ec1e2402f805e004a01bc1a301ba0be201acdd118cd00be000818b02ee007c34689570ffa28f406e85c0802300bc19086b90002020c06385af086611cc22582a08003001c00081350172062a000c0070026001c00088f48017019404480b280030044000804d0c9e002c0d1806108fe1ae451d83c30199004600588c68003001c47a847f000200dc03f800b006e06ec4ab8035100e1c0440287d7146e1ff451f80011272004c01b815d129e2424414800b118e121c0308057002222440a2805111be091c023833719a601f45c84051828a024400c806b00a101fe273800b00c2004461180db093901f61868050802314040c1849d147601ec008404780c2002c03e8a3b077a060c2508bb3008d01f6030801101ca0c0a02bc0610016155c13280e500220c8c51d83bd0661000623f88f50002002c01b848700c201f42ab88c7002620a448481bb00ae255c4a7891b09c22c6439b81450c1a1ff44028a3d0fae2cf40288c2701f62722028c599182a014203ec10104ca06a42758bb30722065a000c05500c2004c00588c7006e049c0d186910ffa28f44ab891b0c1a2cf449c894f121220a440287d70ff6299451f848700a600441858a3b083e094c031849d094203641c880ab035200042ab8c27180a0aca029c0e500ce128424d807b01b101360748037809a054c05c847f006e15240578053006e31dc2a4800b0b6e0eec6da84a100fe2ecc03e86b480a700dc2a48053015f13f40f84053806e) (ReplayFast.packedGroup 6 0x3ec0794011918e255c4b08607000604bc09987fd147a266401582f91402253c414889109c2008449586f9147a2bcc59e8a3f050a06dc3be80108043231c001812f00560be41d0847f00c203342508b5d0101007e231860705022dfc171817103be094200ec00105ae1d9c32c82230245006e17085b70c4204a413281a916ee0e44294814d049206bc0898b5501a90066030847f024607c44e684eb00a5002e00c80010e8e091c00580e501ce27340918293046608bc0ea803307aa0a6200cc0010e8e091c00580e50f862734091828d033a08bc2e58b48802f0a4c091401589060f944c980c50145003e13780010656034435c400d80020c6c01c8264801700041a08cb0800700042b6800b000624ac26d889109ae246c02a800106360544375820502820d1c154865d08d204ec03b400b800215b463b895712c2181c00a800d00021bac00588c7002e003c349401780520adc0cf8890802b255c4b08607000624ac000800b0056231c34987fd147a28fc095899905ba2c1c1028ca6802300041b380690442094c0f08310801b003463b400f92c200043fe8a3d188223d445682c901850036005800d12c2255c30388c700021bac0078693052e030c47a400f8ffa28f462088f5172622b2006c961001600ac001858b105224ac49c8957118e181c34987fd147a280451f812b13322bcc59e801700c9002e10282d10001000e00086eb0a92096c23f82910ada08040fa8ddf10da08ec11c4001800e004c0008011010a002c001800f001a23d2007c055001e000c00a895d127200444a7890910520134005864f026a006c0d188c70d221ff43fd8805100e280451f8a650fae1c0437c803d003a12fc48d8019115a19a400f82ad00be0b341128adb0211007e6f08c3304cd0066318864f003204a40f38231006211ac228867b004e08d4149401d8d221fec532803d0ffa28fc50086f91052155c2ad8019115a180c33482ad05561c3c02f82cd044a0b1c08486ff074606240b0801d13e1006e026864f007e09d401288ad0a5e08dc11186030dea011c01d40158016015c02a400d89060592001c00f0016013400881351212253c00a800d118e006c02a84a512ba237c0e087fb13360a940ca87fd147e20a400f8021115a035c42d805f0676199c15682ab058e0b34399873700060262010c0370906193c0d3863303f208c401086b9041e08dc11186850349008618586ad015a019c5e6401f8aae006445680d7023a112412b401b92ba237c4a781c10ff6266c1528a6510062714327893900aa006c25f891b0c6204a4501868516dd006e4ae88df0aae0064456818f0c06035c25385e68033193c09481a6801b0154026800b0c9e004409a824504ea14bc11b8223007605ec00683a104c50056008894f1212237c0e087fd147e2804026800b0c9e3074144815f0742005446380ad06161ae4297848a802b122c0ff8054801f0004495400b80260134008813500022424495894f12ae134c00581d70382037c46f825d12b9002e40287d70ffa28f4000892b0022253c2698957121220a4026866b026a007c695800f0346231c005895d0bf22bcc59e8273044a1d8400a802d115a0064448801b11be0494561891a8037201c380866b0cd205245708667055900664028a370ffa28fc50084d300de087c157401592561ff451e882909a620143eb8d2b0bf22bcc59e87fb14ca19ac49c84bf007a089c2ce86690279002e00788c70022068c000892b1212253c26988050fae04d400f8d2b12ae013400a800b0c1a020a005c92b09a6255c3fe8a01174e20a451f8019044a1c341398761100e1c0440187a30cd600b4456825d11be002c00d81d1123603746a68199043e0fe4126859303f9002e4028a370ffa28fc269814500161c240db8166802b177c00788c70022068c000892b1212253c26988050fae04d400f8d2b0ff629943fe8a3f140228f44ab8829009a24e45d38131003208743ca80210372183412e88df022a00540b48d0b07a200d42ca84890b8d00563fe8a3f00321fec0d18014804324ac26989570ffa28045d388050fae34ac4148a3f00321fec532866b005a22b412e88df022a00840b4878a804324e441487fd147e00643fd801594ca266c00a400f803e1ff45008a3d000224ac008894f09a6255c4848829009a19ac09a802100aa2e9c1f4800f12ba00bc0a2889100b222b402d86690cce04f2007c001125600444a784d312ae1ff4500801f00422e9c02a824b121220143eb81351a561fec53288030eb220a4026821b1272063402088df1afe025408a8ce100b2003c0dc88ad169e070c03582771abd00863fd8a65100627143fe8001125600444a784d312ae24240268297004a0af4152889111be0974076895d0bf2014449c80a909520e8406e83c70c7e00842374051890601d410881f8805f1ff451e892b12ae17e457984d3100a1f5c69588290b3a01cc3338226803f201c3808805146e1ff451f8a01147a00044958011129e134c4ab890910520134335813500a225742fc8af300aa00bc0d188c70df22cf400f8273044a00b43b0870d115a01f448d82af112201b449c812511be19a40a48ae10cce0a9a036c7fd147a17e42698b3d15e619a4036402f8022253c484804d026a00040178025057a0164448402f9256255c26983e90ffa28f44ae85f915e6)) (q (ReplayFast.packedGroup 5 0x195c4ce8293152d000e0038013000e002c002800302522bfc63b400392c2314c00180050016002400e88f48013001400788ad11be00340018085025e258430a868d0ff629943fe8a011256253c41488910046005449c811501ea338404881b10ab22a6c1e380091236187c3fa804900962962004c6150d1a200c3d1846300120a02007c0050002002c5b688f4801b0014007800a800b002c001802100c20324002400b800600440068017001623d200bc00d002202f463b400d8022231c001894f12c220a4097802b004a003445688f50c2a30e43fe8a01147e197c4ae80171256021400c861f0036018c00f83b501a5007e01b800106362734354814d01ca044200dc00106ce09544e4815f02d606cc0718a9c8033000c0088025001a23d44b088ad11be04bc01588c71872200c32f895d002e021449588050fae1fec4cd87a30fe61ff451f8a0100020c6c30a80ab129e20a41b3891b08c6198c61b80190d7214bc574859f01fa006c1d083a3033a05f40af807104a9006e1f9848d088a01c405340199872200c3f9861508c630dc33187fb13361ff451f803700020c6c4e686a90502053407286610222018c12a8c0f035a0b1c13c811b04f9005e0de8018801b31dc0008025002216dc31080170392013c05d82930d7204a408b809d11ea0294228800c802f004431085b70056231c001812f004e021434887fb14ca1ff4500892b004a237c4a789611236184c00f8939022a378c00b801b052a175c149815f16a21ae200dc02b0d2220143eb80ab00020d9c32d80f90526198c00d80a70aae07aa00bc003129e258448d84630c26009c0088129010a000401282e1025e00a414a8016805300dc000831b139a1aa4140814d014a003410a84510231009e00080250022018423f8c7702e6273403d8120804b237c00888c70006253c4b08829025e00041b38891176a1ff44018a01147e1fcc01288ad11ea03ac30a865f12ba081c48d846300ba30dc1d080271256056c0d98bd6804f000418d806108fe011435c84a1139a2ecc08381e306090096001894f118e04bc4488bb50ffa28fc50084e111be0044012892b053a057c63b8891118e24ac0378621153a0e8404f402598ee0044021847f00c2000c0008173139a009406c805303250096008801f8c421d32008c0030042007c0088003129e009448d84dd000900960b1815d0009007e001894f11221384002401192c2255c30388c7000604bc46f802b02661ff43fd880513361f5c17c8011003e00860428004803f255c1d0894f08fe007c25d80610935007e1d08a3d188228fc414800106ce018424d8b410a02246c23183a5003e) (ReplayFast.packedGroup 0 0xc00086e90522))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2156351 : (runProg 6 (evenMask 217) (s2156351,get4 s2156351 0) p2156351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h21 h37 h49 h53 h54 h81 h97 h122 h123 h126 h181
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u117 := (R u53 Z2700 53)
  have u55 := (R (R (R u53 (R (R (R Z2723 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u61 := (R (R (R u53 (R (R (R Z2725 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2156351 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1127 7),Z1833,Z2655⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4021,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R (R Z1348 u25 25) u59 59),(R u121 Z2102 121),Z2911⟩,⟨⟨(R u70 Z664 70),Z4095,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),Z2264,Z3333⟩,⟨(R (R Z895 u66 66) u81 81),Z1633,Z2429,Z3610⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,Z1178,(R u6 Z1918 6),Z2677⟩,⟨⟨Z510,(R Z4039 u45 45),Z510,Z510⟩,Z1380,(R Z2168 u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z709,Z4115,Z709,Z709⟩,(R u126 Z1514 126),Z2315,Z3384⟩,⟨Z942,Z1693,Z2462,Z3654⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3981,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1215,(R u7 Z1967 7),Z2693⟩,⟨⟨Z557,Z4057,Z557,Z557⟩,Z1402,Z2226,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z752,(R Z4136 u45 45),Z752,Z752⟩,Z1561,Z2362,Z3460⟩,⟨Z990,Z1733,(R (R (R Z2562 u49 49) u54 54) u58 58),Z3724⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3999,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1303,Z2025,(R u55 (R u53 Z2809 53) 55)⟩,⟨⟨Z609,(R Z4077 u29 29),Z609,Z609⟩,Z1418,Z2242,(R u126 Z3301 126)⟩,⟨⟨Z847,(R Z4164 u63 63),Z847,Z847⟩,Z1581,Z2409,Z3550⟩,⟨(R u6 Z1074 6),(R u97 Z1783 97),(R u55 Z2600 55),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3866,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1142 71),Z1842,Z2659⟩,⟨⟨Z477,Z4025,Z477,Z477⟩,Z1362,Z2135,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),(R Z4101 u63 63),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2268,Z3341⟩,⟨Z902,Z1637,Z2433,Z3618⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3937 u63 63),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1190,(R u70 Z1938 70),Z2681⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4044,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1384,(R (R Z2191 u41 41) u59 59),(R u126 Z3198 126)⟩,⟨⟨(R u71 Z726 71),Z4120,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,(R Z2326 u125 125),Z3390⟩,⟨(R (R Z950 u67 67) u81 81),Z1710,Z2471,Z3696⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3987 u29 29),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1263 u73 73) u81 81),(R u55 (R u7 Z1978 7) 55),Z2697⟩,⟨⟨Z566,(R Z4063 u29 29),Z566,Z566⟩,Z1406,Z2230,Z3281⟩,⟨⟨Z761,Z4141,Z761,Z761⟩,Z1565,(R u126 Z2367 126),Z3488⟩,⟨Z998,Z1751,Z2568,Z3754⟩⟩,⟨⟨⟨Z431,Z4004,Z431,Z431⟩,Z1312,Z2042,(R u55 (R u53 Z2819 53) 55)⟩,⟨⟨(R (R Z627 u69 69) u73 73),(R (R Z4081 u29 29) u45 45),(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1422,Z2252,(R u126 Z3305 126)⟩,⟨Z854,Z1589,Z2413,Z3568⟩,⟨(R u70 Z1093 70),(R Z1797 u67 67),Z2630,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),Z1850,Z2663⟩,⟨⟨Z484,(R Z4031 u63 63),Z484,Z484⟩,(R Z1372 u123 123),(R (R Z2141 u41 41) u58 58),(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z682,Z4105,Z682,Z682⟩,(R (R Z1505 u29 29) u62 62),Z2272,Z3359⟩,⟨Z909,(R u97 (R u65 Z1673 65) 97),Z2444,Z3635⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3959,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1196,(R u70 Z1946 70),Z2685⟩,⟨⟨Z532,(R Z4049 u29 29),Z532,Z532⟩,Z1388,(R Z2217 u123 123),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z732 71),Z4125,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1525 126),Z2340,Z3422⟩,⟨Z963,(R u97 Z1720 97),Z2485,Z3712⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3991,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1999 71),Z2791⟩,⟨⟨Z574,Z4067,Z574,Z574⟩,Z1410,Z2234,(R u126 Z3291 126)⟩,⟨⟨Z784,Z4147,Z784,Z784⟩,Z1570,(R u126 Z2372 126),Z3501⟩,⟨Z1002,(R Z1769 u33 33),Z2583,Z3759⟩⟩,⟨⟨⟨Z440,(R Z4013 u63 63),Z440,Z440⟩,(R Z1320 u122 122),Z2059,Z2896⟩,⟨⟨(R u6 Z644 6),(R Z4086 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1426,Z2256,Z3318⟩,⟨Z863,Z1609,Z2418,Z3574⟩,⟨(R u70 Z1100 70),Z1812,(R (R Z2645 u119 119) u123 123),Z3828⟩⟩⟩,⟨⟨⟨⟨Z161,Z3915,Z161,Z161⟩,Z1170,(R u97 Z1883 97),Z2667⟩,⟨⟨Z496,Z4035,Z496,Z496⟩,Z1376,Z2161,Z3096⟩,⟨⟨(R u7 Z695 7),Z4110,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1510,Z2304,Z3376⟩,⟨Z923,(R u97 (R u65 Z1681 65) 97),Z2458,Z3645⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3967,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1207,(R u70 Z1951 70),Z2689⟩,⟨⟨Z553,Z4053,Z553,Z553⟩,Z1392,(R Z2222 u123 123),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z745,(R Z4131 u63 63),Z745,Z745⟩,Z1539,Z2356,Z3434⟩,⟨Z977,(R u97 Z1725 97),(R u121 (R u97 Z2522 97) 121),Z3718⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3995,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1296,Z2016,(R u126 Z2796 126)⟩,⟨⟨Z578,Z4071,Z578,Z578⟩,Z1414,Z2238,Z3295⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,Z1575,Z2387,Z3512⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),(R u97 Z1775 97),(R Z2591 u122 122),Z3763⟩⟩,⟨⟨⟨Z459,Z4017,Z459,Z459⟩,(R (R Z1344 u25 25) u59 59),Z2063,(R Z2907 u119 119)⟩,⟨⟨(R u6 Z651 6),Z4091,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1465,Z2260,Z3322⟩,⟨Z886,Z1618,Z2422,Z3598⟩,⟨Z1110,Z1825,Z2649,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u55 (R u7 Z1129 7) 55),Z1835,Z2656⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4022,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1350,(R u121 (R u97 Z2104 97) 121),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z667 70),Z4096,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),Z2265,Z3335⟩,⟨(R (R Z896 u66 66) u81 81),Z1634,Z2430,Z3613⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3927,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1181,(R u6 Z1920 6),Z2678⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4040,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1381,(R Z2169 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4116,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1516 126),Z2317,Z3385⟩,⟨(R (R Z945 u67 67) u81 81),Z1704,Z2464,Z3656⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3982,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1246 121),(R u55 (R u7 Z1968 7) 55),Z2694⟩,⟨⟨Z560,Z4059,Z560,Z560⟩,Z1403,Z2227,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z755,(R Z4137 u45 45),Z755,Z755⟩,Z1562,(R u126 Z2363 126),Z3472⟩,⟨Z992,Z1736,(R (R (R Z2563 u49 49) u54 54) u58 58),Z3743⟩⟩,⟨⟨⟨Z421,Z4000,Z421,Z421⟩,Z1306,Z2028,(R u55 (R u53 Z2810 53) 55)⟩,⟨⟨Z610,(R Z4078 u29 29),Z610,Z610⟩,Z1419,Z2243,(R u126 Z3302 126)⟩,⟨⟨Z849,(R Z4166 u63 63),Z849,Z849⟩,Z1585,Z2410,Z3563⟩,⟨(R u70 Z1086 70),(R u97 Z1784 97),(R u55 Z2601 55),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3868,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),Z1847,Z2660⟩,⟨⟨Z478,Z4026,Z478,Z478⟩,Z1365,(R (R Z2138 u41 41) u58 58),Z3052⟩,⟨⟨(R u70 Z676 70),Z4102,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2269,Z3351⟩,⟨Z903,Z1638,Z2435,Z3619⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3940,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1191,(R u70 Z1940 70),Z2682⟩,⟨⟨Z527,Z4045,Z527,Z527⟩,Z1385,(R (R Z2193 u41 41) u59 59),(R u126 Z3199 126)⟩,⟨⟨(R u71 Z727 71),(R Z4122 u63 63),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1520 126),(R Z2327 u125 125),Z3412⟩,⟨Z951,(R Z1715 u33 33),Z2480,Z3707⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3988 u29 29),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,(R u71 Z1988 71),Z2698⟩,⟨⟨Z567,Z4064,Z567,Z567⟩,Z1407,Z2231,Z3282⟩,⟨⟨Z771,Z4143,Z771,Z771⟩,Z1566,Z2368,Z3489⟩,⟨Z999,Z1754,Z2570,Z3756⟩⟩,⟨⟨⟨Z433,Z4007,Z433,Z433⟩,(R Z1317 u122 122),Z2043,Z2859⟩,⟨⟨(R (R Z628 u69 69) u73 73),(R Z4082 u29 29),(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1423,Z2253,(R u126 Z3306 126)⟩,⟨Z856,Z1590,Z2414,Z3569⟩,⟨(R u70 Z1095 70),Z1799,(R (R Z2641 u119 119) u123 123),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1158 u119 119),Z1851,Z2664⟩,⟨⟨Z487,Z4032,Z487,Z487⟩,(R Z1373 u123 123),Z2150,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z686,Z4106,Z686,Z686⟩,(R (R Z1506 u29 29) u62 62),Z2274,Z3372⟩,⟨Z913,(R u97 (R u65 Z1675 65) 97),Z2450,Z3641⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3961 u45 45),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1200,(R u70 Z1947 70),Z2686⟩,⟨⟨Z550,Z4050,Z550,Z550⟩,Z1389,(R Z2219 u123 123),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z735,Z4126,Z735,Z735⟩,(R u126 Z1526 126),Z2342,Z3425⟩,⟨Z973,(R u97 Z1721 97),Z2486,Z3713⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3992,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2002 71),Z2792⟩,⟨⟨Z575,(R Z4068 u45 45),Z575,Z575⟩,Z1411,Z2235,(R u126 Z3292 126)⟩,⟨⟨Z786,Z4149,Z786,Z786⟩,Z1571,(R u126 Z2374 126),Z3505⟩,⟨Z1003,(R Z1772 u33 33),Z2586,Z3760⟩⟩,⟨⟨⟨Z442,(R Z4014 u63 63),Z442,Z442⟩,(R Z1321 u122 122),Z2060,Z2902⟩,⟨⟨(R u6 Z647 6),(R Z4087 u29 29),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2257,Z3319⟩,⟨Z866,Z1610,Z2419,Z3577⟩,⟨(R u70 Z1102 70),Z1820,(R (R Z2646 u119 119) u123 123),Z3829⟩⟩⟩,⟨⟨⟨⟨Z162,Z3917,Z162,Z162⟩,Z1172,(R u97 Z1889 97),Z2674⟩,⟨⟨Z500,Z4036,Z500,Z500⟩,Z1377,(R Z2164 u122 122),Z3097⟩,⟨⟨(R u7 Z703 7),(R Z4112 u63 63),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1511 126),Z2306,Z3378⟩,⟨Z929,(R u97 (R u65 Z1682 65) 97),Z2459,Z3651⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3971,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1210,Z1952,Z2690⟩,⟨⟨Z554,(R Z4054 u45 45),Z554,Z554⟩,Z1393,Z2223,Z3247⟩,⟨⟨Z746,(R Z4132 u45 45),Z746,Z746⟩,Z1540,(R u126 Z2358 126),Z3437⟩,⟨Z978,(R u97 Z1727 97),(R u121 (R u97 Z2528 97) 121),Z3719⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3996,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1297,Z2019,(R u126 Z2797 126)⟩,⟨⟨Z579,Z4073,Z579,Z579⟩,Z1415,Z2239,Z3296⟩,⟨⟨(R u1 Z795 1),Z4155,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2389,Z3515⟩,⟨Z1057,Z1777,(R Z2592 u122 122),Z3775⟩⟩,⟨⟨⟨Z460,(R Z4018 u29 29),Z460,Z460⟩,(R (R Z1345 u25 25) u59 59),(R u121 Z2093 121),(R Z2908 u119 119)⟩,⟨⟨(R u6 Z653 6),Z4092,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1466,Z2261,Z3324⟩,⟨Z889,Z1620,Z2424,Z3599⟩,⟨(R u7 Z1116 7),Z1827,Z2650,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3863,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u55 (R u7 Z1130 7) 55),Z1837,Z2657⟩,⟨⟨(R (R Z472 u66 66) u73 73),(R Z4023 u45 45),(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1354,(R u121 (R u97 Z2107 97) 121),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z668 70),Z4098,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1478 u125 125),Z2266,Z3337⟩,⟨Z898,Z1635,Z2431,Z3615⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3931,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1184,(R u6 Z1923 6),Z2679⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4041,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1382,Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4117,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1517 126),(R Z2323 u125 125),Z3386⟩,⟨(R (R Z947 u67 67) u81 81),Z1705,Z2467,Z3658⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3984,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1249 121),(R u7 Z1976 7),Z2695⟩,⟨⟨Z563,Z4060,Z563,Z563⟩,Z1404,Z2228,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨Z758,(R (R Z4139 u45 45) u63 63),Z758,Z758⟩,Z1563,(R u126 Z2365 126),Z3479⟩,⟨Z995,(R Z1745 u66 66),(R (R Z2565 u49 49) u58 58),Z3746⟩⟩,⟨⟨⟨Z424,Z4002,Z424,Z424⟩,Z1307,Z2034,(R u55 Z2813 55)⟩,⟨⟨Z616,(R Z4079 u29 29),Z616,Z616⟩,Z1420,Z2250,(R u126 Z3303 126)⟩,⟨Z850,Z1586,Z2411,Z3564⟩,⟨(R u70 Z1089 70),(R u97 Z1786 97),(R u55 Z2613 55),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),Z1848,Z2661⟩,⟨⟨Z480,Z4028,Z480,Z480⟩,(R Z1370 u123 123),(R Z2139 u41 41),(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R u70 Z677 70),Z4103,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1492,Z2270,Z3352⟩,⟨Z905,Z1639,Z2437,Z3620⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3951 u29 29),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1193,(R u70 Z1941 70),Z2683⟩,⟨⟨Z528,(R Z4047 u63 63),Z528,Z528⟩,Z1386,(R (R Z2194 u41 41) u59 59),(R u126 Z3200 126)⟩,⟨⟨(R u71 Z729 71),(R Z4123 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1522 126),(R Z2328 u125 125),Z3413⟩,⟨Z952,(R Z1716 u33 33),Z2482,Z3708⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3989,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1286,(R u71 Z1993 71),Z2699⟩,⟨⟨Z568,Z4065,Z568,Z568⟩,Z1408,Z2232,Z3283⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,Z1567,(R u126 Z2369 126),Z3498⟩,⟨Z1000,Z1763,Z2577,Z3757⟩⟩,⟨⟨⟨Z434,Z4008,Z434,Z434⟩,(R Z1318 u122 122),Z2048,(R u55 Z2869 55)⟩,⟨⟨(R (R Z631 u69 69) u73 73),(R Z4083 u29 29),(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1424,Z2254,Z3315⟩,⟨Z858,Z1595,Z2415,Z3570⟩,⟨(R u70 Z1097 70),Z1800,(R (R Z2642 u119 119) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1163,(R u97 Z1879 97),Z2665⟩,⟨⟨Z490,Z4033,Z490,Z490⟩,(R Z1374 u123 123),Z2156,(R Z3078 u58 58)⟩,⟨⟨(R u7 Z691 7),Z4107,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1508,Z2275,Z3373⟩,⟨Z916,(R u97 (R u65 Z1676 65) 97),Z2456,Z3642⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3963,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1202,(R u70 Z1949 70),Z2687⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,Z1390,(R Z2220 u123 123),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z739,Z4128,Z739,Z739⟩,Z1528,(R (R Z2353 u45 45) u62 62),Z3432⟩,⟨Z975,(R u97 Z1722 97),Z2487,Z3715⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3993,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1293 u25 25) u58 58),(R Z2005 u119 119),(R u126 Z2793 126)⟩,⟨⟨Z576,Z4069,Z576,Z576⟩,Z1412,Z2236,(R u126 Z3293 126)⟩,⟨⟨Z787,Z4150,Z787,Z787⟩,Z1572,Z2377,Z3508⟩,⟨Z1032,(R u97 Z1773 97),(R Z2588 u122 122),Z3761⟩⟩,⟨⟨⟨Z443,Z4015,Z443,Z443⟩,Z1322,Z2061,Z2903⟩,⟨⟨(R u6 Z648 6),(R (R Z4089 u29 29) u63 63),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,Z2258,Z3320⟩,⟨Z882,Z1612,Z2420,Z3578⟩,⟨(R u70 Z1103 70),Z1823,Z2647,Z3830⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z3921 u45 45),Z163,Z163⟩,Z1174,(R (R Z1902 u69 69) u117 117),Z2675⟩,⟨⟨Z506,Z4037,Z506,Z506⟩,Z1378,(R Z2166 u122 122),Z3098⟩,⟨⟨(R u7 Z704 7),Z4113,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,Z2309,Z3380⟩,⟨Z931,(R u97 (R u65 Z1685 65) 97),Z2460,Z3652⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3977 u63 63),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1212,Z1958,Z2691⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,Z1394,Z2224,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨⟨Z749,(R Z4133 u45 45),Z749,Z749⟩,(R (R Z1558 u29 29) u63 63),Z2360,Z3439⟩,⟨Z980,Z1730,Z2541,Z3721⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3997 u45 45),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1300,Z2022,(R Z2802 u117 117)⟩,⟨⟨Z580,Z4074,Z580,Z580⟩,Z1416,Z2240,Z3297⟩,⟨⟨(R (R (R Z814 u21 21) u25 25) u49 49),(R Z4157 u63 63),(R (R (R Z814 u21 21) u25 25) u49 49),(R (R (R Z814 u21 21) u25 25) u49 49)⟩,Z1578,(R (R Z2406 u45 45) u63 63),Z3545⟩,⟨(R u6 Z1069 6),Z1778,(R Z2593 u122 122),Z3776⟩⟩,⟨⟨⟨Z463,Z4019,Z463,Z463⟩,(R (R Z1346 u25 25) u59 59),(R u121 Z2096 121),(R Z2909 u119 119)⟩,⟨⟨Z656,(R Z4093 u45 45),Z656,Z656⟩,Z1468,Z2262,Z3328⟩,⟨(R (R Z892 u66 66) u81 81),Z1622,Z2425,Z3602⟩,⟨(R u7 Z1118 7),Z1830,Z2651,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3864,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1139 71),Z1839,Z2658⟩,⟨⟨Z474,Z4024,Z474,Z474⟩,Z1359,Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z670 70),Z4099,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),Z2267,Z3339⟩,⟨Z900,Z1636,Z2432,Z3616⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3933,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1186,(R u70 Z1935 70),Z2680⟩,⟨⟨(R Z525 u67 67),Z4042,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1383,Z2188,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z723 71),Z4119,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,(R Z2325 u125 125),Z3388⟩,⟨(R (R Z948 u67 67) u81 81),Z1707,Z2469,Z3690⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3986,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1255 121),(R u55 (R u7 Z1977 7) 55),Z2696⟩,⟨⟨Z565,(R Z4062 u63 63),Z565,Z565⟩,Z1405,Z2229,Z3264⟩,⟨⟨Z760,Z4140,Z760,Z760⟩,Z1564,Z2366,Z3486⟩,⟨Z996,Z1746,(R (R (R Z2566 u49 49) u54 54) u58 58),Z3749⟩⟩,⟨⟨⟨Z425,Z4003,Z425,Z425⟩,Z1309,Z2038,(R u55 (R u53 Z2818 53) 55)⟩,⟨⟨Z622,(R Z4080 u29 29),Z622,Z622⟩,Z1421,Z2251,(R u126 Z3304 126)⟩,⟨Z852,Z1587,Z2412,Z3566⟩,⟨(R u70 Z1091 70),Z1789,(R (R Z2618 u49 49) u59 59),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1150 71),Z1849,Z2662⟩,⟨⟨Z481,Z4029,Z481,Z481⟩,(R Z1371 u123 123),(R (R Z2140 u41 41) u58 58),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R u70 Z679 70),(R Z4104 u45 45),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,Z2271,Z3353⟩,⟨Z907,(R u97 (R u65 Z1670 65) 97),Z2439,Z3633⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3955,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1194,(R u70 Z1944 70),Z2684⟩,⟨⟨Z530,Z4048,Z530,Z530⟩,Z1387,(R Z2195 u59 59),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z730 71),Z4124,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u126 Z1523 126),Z2329,Z3415⟩,⟨Z954,(R Z1718 u33 33),Z2483,Z3710⟩⟩,⟨⟨⟨Z315,Z3990,Z315,Z315⟩,(R Z1290 u25 25),(R u71 Z1997 71),(R u126 Z2790 126)⟩,⟨⟨Z569,Z4066,Z569,Z569⟩,Z1409,Z2233,Z3284⟩,⟨⟨Z778,(R Z4146 u63 63),Z778,Z778⟩,Z1569,(R u126 Z2371 126),Z3500⟩,⟨Z1001,(R Z1768 u33 33),Z2579,Z3758⟩⟩,⟨⟨⟨Z437,Z4010,Z437,Z437⟩,(R Z1319 u122 122),Z2049,(R Z2885 u54 54)⟩,⟨⟨Z633,(R Z4084 u29 29),Z633,Z633⟩,Z1425,Z2255,Z3317⟩,⟨Z860,Z1601,Z2416,Z3572⟩,⟨(R u70 Z1099 70),Z1803,(R Z2644 u123 123),Z3827⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3911 u29 29),Z141,Z141⟩,Z1168,Z1880,Z2666⟩,⟨⟨Z493,(R Z4034 u29 29),Z493,Z493⟩,Z1375,Z2158,Z3095⟩,⟨⟨(R u7 Z694 7),Z4109,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,Z2303,Z3375⟩,⟨Z921,(R u97 (R u65 Z1679 65) 97),Z2457,Z3644⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3965,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1204,(R u70 Z1950 70),Z2688⟩,⟨⟨Z552,Z4052,Z552,Z552⟩,Z1391,(R Z2221 u123 123),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z743,Z4129,Z743,Z743⟩,Z1534,(R (R Z2354 u45 45) u62 62),Z3433⟩,⟨Z976,(R u97 Z1724 97),(R u121 Z2516 121),Z3716⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3994,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1294 u25 25) u58 58),Z2011,(R u126 Z2794 126)⟩,⟨⟨Z577,Z4070,Z577,Z577⟩,Z1413,Z2237,(R u126 Z3294 126)⟩,⟨⟨Z789,(R Z4152 u63 63),Z789,Z789⟩,Z1573,Z2382,Z3509⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R u97 Z1774 97),(R Z2589 u122 122),Z3762⟩⟩,⟨⟨⟨Z446,Z4016,Z446,Z446⟩,Z1339,Z2062,(R Z2906 u119 119)⟩,⟨⟨(R u6 Z650 6),Z4090,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2259,Z3321⟩,⟨Z884,Z1613,Z2421,Z3579⟩,⟨Z1105,Z1824,Z2648,Z3831⟩⟩⟩,⟨⟨⟨⟨Z164,Z3923,Z164,Z164⟩,Z1176,Z1905,Z2676⟩,⟨⟨Z507,Z4038,Z507,Z507⟩,Z1379,(R Z2167 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),(R Z4114 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,Z2311,Z3382⟩,⟨Z933,(R u97 Z1687 97),Z2461,Z3653⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3980,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1213,(R u7 Z1965 7),Z2692⟩,⟨⟨Z556,Z4056,Z556,Z556⟩,Z1395,Z2225,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨⟨Z751,(R Z4134 u45 45),Z751,Z751⟩,(R (R Z1560 u29 29) u63 63),(R u126 Z2361 126),Z3456⟩,⟨Z981,Z1731,Z2557,Z3722⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3998 u45 45),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1301,Z2023,(R u55 (R u53 Z2807 53) 55)⟩,⟨⟨Z581,(R Z4076 u63 63),Z581,Z581⟩,Z1417,Z2241,Z3299⟩,⟨⟨Z845,Z4162,Z845,Z845⟩,Z1579,(R (R Z2408 u45 45) u63 63),Z3546⟩,⟨(R u6 Z1071 6),Z1780,Z2594,Z3778⟩⟩,⟨⟨⟨Z466,Z4020,Z466,Z466⟩,(R Z1347 u59 59),(R u121 (R u97 Z2098 97) 121),(R Z2910 u119 119)⟩,⟨⟨(R u70 Z661 70),Z4094,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,Z2263,Z3331⟩,⟨(R (R Z894 u66 66) u81 81),Z1628,Z2427,Z3609⟩,⟨(R u55 (R u7 Z1120 7) 55),Z1832,Z2652,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2156351 ok2156351)
