import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 958563) (lf 286739) (lf 286739)) (node (lf 1053937981860438178) (lf 3441009) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907571876035) (lf 68725987057741)) (node (node (lf 30238650343447) (lf 1720445433782452286) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 119858847760436) (lf 3691405347) (lf 3691405347)) (lf 8560262142083443769480) (lf 106390194929471084095471648)) (node (node (lf 120407060603027) (lf 3277079) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834534455804051498) (lf 123159932829786) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 53331750412361) (lf 131407143297191)) (node (node (lf 106113677893785) (lf 3424585) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 118761685827734) (lf 139104396091597))) (node (node (node (lf 1679533) (lf 974951) (lf 1679533) (lf 1679533)) (node (lf 12684992683) (lf 3416479) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 139103322218701)) (node (node (lf 118208171532435) (lf 17249050849) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 128655075131446) (lf 101716973625493) (lf 101716973625493)) (lf 1053955576194228418) (lf 141302345441489)) (node (node (lf 85837127663781805736280084) (lf 3162407) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 131956831289446) (lf 68723570860077) (lf 68723570860077)) (lf 1008921229322191048) (lf 15638257865)) (node (node (lf 6644129827) (lf 3473749) (lf 6644129827) (lf 6644129827)) (lf 96718788228420168508112928) (lf 14564384981) (lf 7584210991))) (node (node (node (lf 82814444134824463330082835) (lf 2072811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 102264782405656) (lf 7449468971) (lf 7449468971)) (lf 127008023109831) (lf 6510338135)) (node (node (lf 48932092846101) (lf 3326211) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015777091735) (lf 117660629778496) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 7181459491)) (node (node (lf 6375612447) (lf 3473717) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 48933972369429) (lf 13355938164705535279146)) (node (node (lf 125355869642914) (lf 3342687) (lf 125355869642914) (lf 125355869642914)) (lf 141300197695649) (lf 15101272217) (lf 1080995317913796814))) (node (node (node (lf 99516071190675) (lf 17249050861) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 1638472) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485877768) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 3162383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639157) (lf 138551887888456) (lf 12416639157) (lf 12416639157)) (lf 7449731147) (lf 129757943210180)) (node (node (lf 14966579351) (lf 3309885) (lf 14966579351) (lf 14966579351)) (lf 35738356244535) (lf 990910679573102740) (lf 62129722662989)) (node (node (lf 1400875) (lf 3539301) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 14967070923) (lf 132507192074449)))) (node (node (node (node (lf 1597587) (lf 974931) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 3359091) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 105180088500219139439820828)) (node (node (lf 47832446984211) (lf 8658067569) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 128654940913716) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 123710025212065)) (node (node (lf 981871590655615122) (lf 3490073) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584834533905444192282) (lf 131956025983066) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 62127843418185) (lf 1071984270166769830)) (node (node (lf 864779649745649816) (lf 3195211) (lf 864779649745649816) (lf 864779649745649816)) (lf 864796144299327662) (lf 53332287348821) (lf 9298240007368016167116))) (node (node (node (lf 148439304618014) (lf 7986798647) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906250925) (lf 3539325) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 9298167940976811344076)) (node (node (lf 963857191877664914) (lf 141304224555201) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 101167217803412) (lf 109963645616186) (lf 101167217803412) (lf 101167217803412)) (lf 5167996997) (lf 9445746397716005191840)) (node (node (lf 14832345243) (lf 3162411) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 138554572243056) (lf 68723839311925) (lf 68723839311925)) (lf 1080987069898653896) (lf 16175145161)) (node (node (lf 93469629776035) (lf 3408215) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744829) (lf 123709622509721) (lf 7449960527))) (node (node (node (lf 84672462880915) (lf 1925307) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702699) (lf 117657945423896) (lf 11879702699) (lf 11879702699)) (lf 1035945575865450695) (lf 6376087639)) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465954168982) (lf 126456722931776) (lf 104465954168982) (lf 104465954168982)) (lf 15906513101) (lf 59930162520101)) (node (node (lf 4228112407) (lf 3408183) (lf 4228112407) (lf 4228112407)) (lf 139101174472885) (lf 102762974726248130400632852) (lf 1071986469458493610)) (node (node (lf 56628540137507) (lf 3473761) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595480224) (lf 52233044189259) (lf 1076488969238724782))) (node (node (node (lf 117110136283283) (lf 16980353213) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 1835104) (lf 106114751783085) (lf 106114751783085)) (lf 110514274869385) (lf 1008928926440472734)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 125358553464916) (lf 106115288703129) (lf 106115288703129)) (lf 14027448523) (lf 1892455)) (node (node (lf 35736342749209) (lf 3408193) (lf 35736342749209) (lf 35736342749209)) (lf 4362592303) (lf 47834326425623) (lf 68726792429645)) (node (node (lf 32438747488291) (lf 3457383) (lf 32438747488291) (lf 32438747488291)) (lf 1613893) (lf 53332555817045) (lf 132507057856721)))) (node (node (node (node (lf 17717329929) (lf 679987) (lf 17717329929) (lf 17717329929)) (node (lf 3288703013) (lf 3506547) (lf 3288703013) (lf 3288703013)) (lf 954875284611965122) (lf 139103322218715)) (node (node (lf 10256777044239291965458) (lf 8657969217) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 93089501971846011145191444) (lf 105565330604086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12175328513094859710530) (lf 141302345490641)) (node (node (lf 4093878299) (lf 3277083) (lf 4093878299) (lf 4093878299)) (node (lf 1548349) (lf 128657893703776) (lf 1548349) (lf 1548349)) (lf 12396716465226540220488) (lf 57731273498697)) (node (node (lf 1008911880453062808) (lf 3342667) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 860289795624386718) (lf 53332287348761) (lf 9298226494919463764140))) (node (node (node (lf 13825851550) (lf 17248755897) (lf 13825851550) (lf 13825851550)) (node (lf 8707709976289488486564) (lf 3441023) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 9298154428528259072156)) (node (node (lf 1253401) (lf 141303419248833) (lf 1253401) (lf 1253401)) (node (lf 34638307680279) (lf 123157785346106) (lf 34638307680279) (lf 34638307680279)) (lf 6241787981) (lf 6913040483)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (lf 68723570810909) (lf 5704933395) (lf 61030211084363)) (node (node (lf 55528894341157) (lf 3539287) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 123709622493385) (lf 110620845065368920025317422))) (node (node (node (lf 46731190509587) (lf 70926889492573) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 48933166964805) (lf 6376054815)) (node (node (lf 119307817394327) (lf 3178761) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515577) (lf 116561655005256) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 107598382910851810972958756)) (node (node (lf 10805829787) (lf 3522871) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 121510599237829) (lf 62129722712141)) (node (node (lf 100617059360931) (lf 3228003) (lf 100617059360931) (lf 100617059360931)) (lf 4765294659) (lf 51133398212635) (lf 111225898279995991999184976))) (node (node (node (lf 117110136348821) (lf 8657952863) (lf 117110136348821) (lf 117110136348821)) (node (lf 131953275027628) (lf 1966192) (lf 131953275027628) (lf 131953275027628)) (lf 119311039013061) (lf 53332690051153)) (node (node (lf 50031738740763) (lf 3178773) (lf 50031738740763) (lf 50031738740763)) (node (lf 864792845495992472) (lf 138552693194836) (lf 864792845495992472) (lf 864792845495992472)) (lf 13893198023) (lf 108203214782563847118798918)) (node (node (lf 53328528777241) (lf 3490115) (lf 53328528777241) (lf 53328528777241)) (lf 4228341815) (lf 103367511432038939215052822) (lf 132507057873101)) (node (node (lf 10994736874783114616866) (lf 3441003) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 51133398294605) (lf 132506789224625)))) (node (node (node (node (lf 630813) (lf 8389566517) (lf 630813) (lf 630813)) (node (lf 7315234853) (lf 3187075) (lf 7315234853) (lf 7315234853)) (lf 1026937276964864197) (lf 121510733455517)) (node (node (lf 100615985504407) (lf 70926889394241) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025196665124454420) (lf 119858981978166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 129207314784459) (lf 141302345474265)) (node (node (lf 6241394717) (lf 3277089) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311931) (lf 128658162139236) (lf 68723839311931) (lf 68723839311931)) (lf 132506252353743) (lf 15638257893)) (node (node (lf 6644080675) (lf 3342673) (lf 6644080675) (lf 6644080675)) (lf 96718788228421268288241712) (lf 48933972287513) (lf 7584211047))) (node (node (node (lf 3422724115) (lf 17181638840) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 3211649) (lf 4228259887) (lf 4228259887)) (lf 127008023060679) (lf 53332690034767)) (node (node (lf 31338296188951) (lf 3195139) (lf 31338296188951) (lf 31338296188951)) (node (lf 93696104703966975552176150) (lf 131953878499386) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7315628109) (lf 7181492323)) (node (node (lf 1302559) (lf 3309873) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 6107586627) (lf 59930564976683)) (node (node (lf 125905692565667) (lf 3490139) (lf 125905692565667) (lf 125905692565667)) (lf 106115557171361) (lf 119311307448473) (lf 132507192058063))) (node (node (node (lf 46732801155093) (lf 14020102025498824769596) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 1474612) (lf 16040452263) (lf 16040452263)) (lf 57729796874309) (lf 123710025195679)) (node (node (lf 101715094446217) (lf 3244301) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 125357748158536) (lf 35737953542169) (lf 35737953542169)) (lf 6376005711) (lf 130307766132933)) (node (node (lf 10671579287) (lf 3440955) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 120960776315076) (lf 59930565189677)) (node (node (lf 100067236438178) (lf 3391845) (lf 100067236438178) (lf 100067236438178)) (lf 5570617411) (lf 12765570287955624935450) (lf 111225898279994892218925104))) (node (node (node (lf 954862087519273109) (lf 7449862207) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769540) (lf 53332555800657)) (node (node (lf 87421711769747) (lf 3326229) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064487979) (lf 126458199326806) (lf 33539064487979) (lf 33539064487979)) (lf 16040714439) (lf 108203214782563297027211302)) (node (node (lf 10625756950164884652056) (lf 3162439) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 4228309023) (lf 119311441649815) (lf 130307900350637)) (node (node (lf 129204227498147) (lf 3309935) (lf 129204227498147) (lf 129204227498147)) (lf 11953868503918762827842) (lf 68725718605853) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 548883) (lf 958547) (lf 548883) (lf 548883)) (node (lf 1053944579064430763) (lf 3457393) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747289283) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 14093888997944969642046) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 123157382692916) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443753096) (lf 106390194929471083827036192)) (node (node (lf 102815008776339) (lf 3375385) (lf 102815008776339) (lf 102815008776339)) (node (lf 11584834534455804051482) (lf 125358956118106) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62127843434569) (lf 130857454854342)) (node (node (lf 123705863938201) (lf 3457353) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 999917878962077846) (lf 139104396091565))) (node (node (node (lf 13691617436) (lf 974935) (lf 13691617436) (lf 13691617436)) (node (lf 15906218155) (lf 3441021) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 139103322218653)) (node (node (lf 118209782145171) (lf 17249050817) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 131953610063926) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398221003) (lf 123709622460577)) (node (node (lf 10805813403) (lf 3211559) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860061) (lf 138553901154406) (lf 68723570860061) (lf 68723570860061)) (lf 1080978823360118984) (lf 16175145189)) (node (node (lf 11208532131) (lf 3490133) (lf 11208532131) (lf 11208532131)) (lf 106115691421881) (lf 119311441764505) (lf 7449960551))) (node (node (node (lf 10134659219) (lf 2072795) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 105563317338136) (lf 4228243495) (lf 4228243495)) (lf 963883583378350274) (lf 53332690001951)) (node (node (lf 84628054144109948558278664) (lf 3350935) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 101717107859607) (lf 119859653066816) (lf 101717107859607) (lf 101717107859607)) (lf 15906480331) (lf 106993846205060452603936802)) (node (node (lf 2080595991) (lf 3506485) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 51132995624981) (lf 13355929156955920744490)) (node (node (lf 125356406513826) (lf 3375457) (lf 125356406513826) (lf 125356406513826)) (lf 7121298999747529801888) (lf 14564270233) (lf 1080995317913796782))) (node (node (node (lf 117108257235091) (lf 17249050845) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446957) (lf 1736788) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614661) (lf 1008928926708973774)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 117661971955796) (lf 106115288719513) (lf 106115288719513)) (lf 6375989319) (lf 129757943210148)) (node (node (lf 14966841503) (lf 3277119) (lf 14966841503) (lf 14966841503)) (lf 4362592315) (lf 1761367) (lf 62129722662957)) (node (node (lf 32438747504683) (lf 3359079) (lf 32438747504683) (lf 32438747504683)) (lf 13624713411) (lf 14967070875) (lf 132507192074417)))) (node (node (node (node (lf 1597603) (lf 974899) (lf 1597603) (lf 1597603)) (node (lf 3288703019) (lf 3391859) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 105181121531399715726917660)) (node (node (lf 47832447049751) (lf 8658067553) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834789) (lf 131953475846196) (lf 33538661834789) (lf 33538661834789)) (lf 58829979639883) (lf 123710025179345)) (node (node (lf 1286173) (lf 3162395) (lf 1286173) (lf 1286173)) (node (lf 12819325099) (lf 138553095848026) (lf 12819325099) (lf 12819325099)) (lf 62128917192781) (lf 130857387475110)) (node (node (lf 1008894837821505688) (lf 3244363) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 864796144299327646) (lf 48934106603593) (lf 9298240007368016167084))) (node (node (node (lf 1433759) (lf 7986667575) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 3359103) (lf 12684992677) (lf 12684992677)) (lf 12027664488512367419458) (lf 8265136760400524181660)) (node (node (lf 963870386017198226) (lf 17248952545) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103366241058964) (lf 116560715481146) (lf 103366241058964) (lf 103366241058964)) (lf 6241755211) (lf 9445746397716005126304)) (node (node (lf 10805813397) (lf 3195179) (lf 10805813397) (lf 10805813397)) (lf 68723839311917) (lf 5839167571) (lf 1080992019110461640)) (node (node (lf 1351717) (lf 3424599) (lf 1351717) (lf 1351717)) (lf 106115691389105) (lf 14564384969) (lf 7449960495))) (node (node (node (lf 1220629) (lf 1794235) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 119856968712216) (lf 11879702695) (lf 11879702695)) (lf 1035945575865442498) (lf 6376087631)) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (node (lf 101167352037526) (lf 128655746220096) (lf 101167352037526) (lf 101167352037526)) (lf 14832738501) (lf 55531981545509)) (node (node (lf 6375596055) (lf 3424567) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 102762974708232082422267924) (lf 1941613)) (node (node (lf 56628540203047) (lf 3490145) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933327044768) (lf 52233044189211) (lf 1974385))) (node (node (node (lf 99516339658901) (lf 141304224653533) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 1867876) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013063) (lf 1004422578034032798)) (node (node (lf 50029859676187) (lf 3326223) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526453) (lf 126458065109076) (lf 12953526453) (lf 12953526453)) (lf 14027448519) (lf 61029942616135)) (node (node (lf 53328528793625) (lf 3440961) (lf 53328528793625) (lf 53328528793625)) (lf 4362592287) (lf 103367511432038939215151174) (lf 68726792429613)) (node (node (lf 58827831894059) (lf 3506535) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 53332555817037) (lf 132507057856689)))) (node (node (node (node (lf 1245321) (lf 13651122103079349665842) (lf 1245321) (lf 1245321)) (node (lf 4094042157) (lf 3539315) (lf 4094042157) (lf 4094042157)) (lf 1026932878649893058) (lf 123709890977949)) (node (node (lf 87421443301523) (lf 8657838145) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337380) (lf 109963377180726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 113813212455107) (lf 123710025113761)) (node (node (lf 6241361947) (lf 3490077) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026805) (lf 131956428636256) (lf 35738222026805) (lf 35738222026805)) (lf 123709085573325) (lf 62129454243913)) (node (node (lf 1335331) (lf 3391821) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 48934106505241) (lf 1957999))) (node (node (node (lf 1204243) (lf 15638143161) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 3473791) (lf 1433647) (lf 1433647)) (lf 127007083520195) (lf 9298167940976408625308)) (node (node (lf 18143619768341) (lf 1157563658807279808) (lf 18143619768341) (lf 18143619768341)) (node (lf 93694038668630720082395158) (lf 125356808634426) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7315529805) (lf 7181475939)) (node (node (lf 14832345237) (lf 3178801) (lf 14832345237) (lf 14832345237)) (lf 95507501207548606221221916) (lf 6107619411) (lf 61030211084331)) (node (node (lf 1315079681447600162) (lf 3359067) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 141300197744817) (lf 15101272277) (lf 132507192090855))) (node (node (node (lf 46732801122323) (lf 68726792364093) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 57729259987013) (lf 105784551419033653416149022)) (node (node (lf 101715094462601) (lf 3227913) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558581) (lf 117661166649416) (lf 35737953558581) (lf 35737953558581)) (lf 1695823) (lf 107598678058756990325784612)) (node (node (lf 10805829783) (lf 3178809) (lf 10805829783) (lf 10805829783)) (lf 7084401006900703232156) (lf 121510599237781) (lf 62129722712109)) (node (node (lf 127005338427555) (lf 3309923) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 52232909905995) (lf 111225898279995991999184944))) (node (node (node (lf 810733705035423890) (lf 7986864223) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 131954281685166) (lf 2064508) (lf 131954281685166) (lf 131954281685166)) (lf 128107132035269) (lf 70925010329693)) (node (node (lf 50031738707987) (lf 3195157) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (lf 14966972619) (lf 108203214782563847118798886)) (node (node (lf 53330676293661) (lf 3178821) (lf 53330676293661) (lf 53330676293661)) (lf 4228341807) (lf 103367511432038389123694614) (lf 132507057873069)) (node (node (lf 102816082665643) (lf 3457387) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 68725718605909) (lf 9445818464107210014928)))) (node (node (node (node (lf 147339658756124) (lf 7852564565) (lf 147339658756124) (lf 147339658756124)) (node (lf 7315365933) (lf 3219847) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 123709890928845)) (node (node (lf 118208171548823) (lf 70926084087873) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593222676) (lf 123157516910646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 120410416439491) (lf 123709890961569)) (node (node (lf 4093878293) (lf 3178789) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504365) (lf 131956697071716) (lf 33539064504365) (lf 33539064504365)) (lf 123709085556937) (lf 128108608659657)) (node (node (lf 2886000675) (lf 3375445) (lf 2886000675) (lf 2886000675)) (lf 96718788228421268288241696) (lf 53332287234073) (lf 62129856897103))) (node (node (node (lf 5570207763) (lf 15571026104) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 1245208) (lf 7449485359) (lf 7449485359)) (lf 118211393151171) (lf 6510338139)) (node (node (lf 31337759301641) (lf 3219847) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 138550948364346) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 100344827939109294114947140) (lf 6913024067)) (node (node (lf 2214846491) (lf 3375413) (lf 2214846491) (lf 2214846491)) (lf 106115557187741) (lf 6107586579) (lf 61030076801099)) (node (node (lf 125906229436579) (lf 3277149) (lf 125906229436579) (lf 125906229436579)) (lf 106115557105825) (lf 14564368537) (lf 132507192058031))) (node (node (node (lf 46732801187861) (lf 14020102025498287898684) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 1490998) (lf 16040583343) (lf 16040583343)) (lf 44535120437257) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3260685) (lf 119309428007061) (lf 119309428007061)) (node (lf 1405158271937331224) (lf 126457259802696) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 7449747535) (lf 130307766132901)) (node (node (lf 12819095707) (lf 3506491) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 120960776315028) (lf 68726792478797)) (node (node (lf 126455515504802) (lf 3424613) (lf 126455515504802) (lf 126455515504802)) (lf 6644359235) (lf 12765561280206010400794) (lf 141303419363565))) (node (node (node (lf 1237015) (lf 1720445434319454302) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 109963242962996) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 53332555800609)) (node (node (lf 102815008792731) (lf 3162391) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064487963) (lf 128657222615126) (lf 33539064487963) (lf 33539064487963)) (lf 16040845519) (lf 131407277777095)) (node (node (lf 88521357631641) (lf 3211591) (lf 88521357631641) (lf 88521357631641)) (lf 96111964126363120197550110) (lf 122609976533143) (lf 139104396091621)) (node (node (lf 102816082649251) (lf 3342703) (lf 102816082649251) (lf 102816082649251)) (lf 11953940561512800755778) (lf 53332555767885) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 141841429446674) (lf 958515) (lf 141841429446674) (lf 141841429446674)) (node (lf 1053944578930204834) (lf 3482023) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840311491) (lf 68725718556749)) (node (node (lf 47832447000599) (lf 1720439936224313406) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 125356405981236) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 106390194929469984315408416)) (node (node (lf 120407194820755) (lf 3408153) (lf 120407194820755) (lf 120407194820755)) (node (lf 11584834534455803985946) (lf 126458467762266) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192783) (lf 130857454854310)) (node (node (lf 123708011454621) (lf 3490121) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309487) (lf 122060220711062) (lf 139104127590605))) (node (node (node (lf 385055) (lf 974903) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 3473789) (lf 11879686309) (lf 11879686309)) (lf 47834057990211) (lf 139103053717709)) (node (node (lf 118209782210711) (lf 141304224686305) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366442524836) (lf 138550679928886) (lf 103366442524836) (lf 103366442524836)) (lf 1679437) (lf 9445746397716005191888)) (node (node (lf 10537361557) (lf 3227943) (lf 10537361557) (lf 10537361557)) (node (lf 35738221977645) (lf 131957099724906) (lf 35738221977645) (lf 35738221977645)) (lf 1080987069898670284) (lf 132506789388489)) (node (node (lf 11476967587) (lf 3539285) (lf 11476967587) (lf 11476967587)) (lf 106115691421873) (lf 123709622509769) (lf 61030076833871))) (node (node (node (lf 10403094675) (lf 2072763) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 109961363914776) (lf 7449468967) (lf 7449468967)) (lf 1035941177416278210) (lf 6510338127)) (node (node (lf 84628054252200188107210772) (lf 3416479) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 1876069)) (node (node (lf 4228112411) (lf 3522869) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 102762974726248130400632900) (lf 13355938164155175485482)) (node (node (lf 125356406571173) (lf 3408225) (lf 125356406571173) (lf 125356406571173)) (lf 9445602264933595545776) (lf 8265118743802991411352) (lf 1080995317913600174))) (node (node (node (lf 99516339626131) (lf 17249050813) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369129474381430828) (lf 1753174) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 119310502125765) (lf 1008928926708973726)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526455) (lf 119860995244116) (lf 12953526455) (lf 12953526455)) (lf 7449731143) (lf 127558718357668)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211743) (lf 48934106488855) (lf 68727060930637)) (node (node (lf 58827026571307) (lf 3408231) (lf 58827026571307) (lf 58827026571307)) (lf 13624729795) (lf 999920078253801626) (lf 141303419363537)))) (node (node (node (node (lf 13020446866) (lf 811091) (lf 13020446866) (lf 13020446866)) (node (lf 3020251173) (lf 3424627) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 123709890978005)) (node (node (lf 10256632915856673923090) (lf 8658067521) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 33538661834773) (lf 138550545711156) (lf 33538661834773) (lf 33538661834773)) (lf 58829979607107) (lf 141302345490649)) (node (node (lf 2214830107) (lf 3195163) (lf 2214830107) (lf 2214830107)) (node (lf 12550758555) (lf 125359358771296) (lf 12550758555) (lf 12550758555)) (lf 62128917192777) (lf 1908841)) (node (node (lf 1008911880453079196) (lf 3260747) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 864796144299262110) (lf 48934106603545) (lf 8855504637150434525356))) (node (node (node (lf 1695903) (lf 17248887001) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 3383707) (lf 15906218149) (lf 15906218149)) (lf 12027736546106405347394) (lf 9298167940976811344028)) (node (node (lf 963870386419859607) (lf 17248952513) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 846777897163456660) (lf 117660227125306) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497035) (lf 9445746397715736690848)) (node (node (lf 12684894365) (lf 3244331) (lf 12684894365) (lf 12684894365)) (lf 68723839311901) (lf 6107603027) (lf 1925227)) (node (node (lf 29140078338083) (lf 3473751) (lf 29140078338083) (lf 29140078338083)) (lf 106115691389089) (lf 119311441666201) (lf 7449927759))) (node (node (node (lf 29138736029715) (lf 138554170359994) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 123155503644696) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 6376087583)) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (node (lf 855785096552431766) (lf 131954281152576) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480325) (lf 107598678076773038304280644)) (node (node (lf 6375858207) (lf 3473719) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 102762974726246480931749908) (lf 62129722712165)) (node (node (lf 1324087980348203042) (lf 3514795) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 9445602263833815416992) (lf 51133398278219) (lf 62129856946257))) (node (node (node (lf 117108525703317) (lf 141304224522429) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 1884262) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035271) (lf 1843297)) (node (node (lf 32437539397651) (lf 3490067) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622745) (lf 128657088397396) (lf 12416622745) (lf 12416622745)) (lf 14966989007) (lf 61029808365607)) (node (node (lf 53330676293663) (lf 3522881) (lf 53330676293663) (lf 53330676293663)) (lf 34638576148527) (lf 103367511432038939215151126) (lf 110016382146554406048989228)) (node (node (lf 58827831861283) (lf 3359083) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 68725987057755) (lf 141303419314385)))) (node (node (node (node (lf 1638537) (lf 8389566565) (lf 1638537) (lf 1638537)) (node (lf 7315267629) (lf 3252619) (lf 7315267629) (lf 7315267629)) (lf 1026937276696404162) (lf 121510733455565)) (node (node (lf 100615582834835) (lf 70926889525345) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 116560447045686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 120410416455883) (lf 141302345490593)) (node (node (lf 2214830101) (lf 3490079) (lf 2214830101) (lf 2214830101)) (node (lf 35738222026797) (lf 138553498501216) (lf 35738222026797) (lf 35738222026797)) (lf 132505178595533) (lf 62129454227529)) (node (node (lf 2617548835) (lf 3178833) (lf 2617548835) (lf 2617548835)) (lf 35738356260913) (lf 53332287332425) (lf 62129856929895))) (node (node (node (lf 1543675923) (lf 17181769944) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 3506559) (lf 3288719403) (lf 3288719403)) (lf 118211393167559) (lf 1826911)) (node (node (lf 13745439023113) (lf 3162371) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 126456320278586) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6241755205) (lf 6778806339)) (node (node (lf 14832607389) (lf 3211569) (lf 14832607389) (lf 14832607389)) (lf 95509714830349899516968988) (lf 5839151171) (lf 59930565173323)) (node (node (lf 1315106069726666786) (lf 3391835) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 141300197744801) (lf 123709622493337) (lf 132507192090831))) (node (node (node (lf 29139004497941) (lf 14020102025498824900700) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (lf 40136939708425) (lf 123710025195735)) (node (node (lf 101715631349909) (lf 3178765) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772813337) (lf 119860189937736) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 107598678076771388835266596)) (node (node (lf 12819112095) (lf 3359035) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697964) (lf 119311307415701) (lf 68726792478821)) (node (node (lf 127005875298467) (lf 3342691) (lf 127005875298467) (lf 127005875298467)) (lf 6644342851) (lf 12765570287955625001034) (lf 111225898279995991998988336))) (node (node (node (lf 954848893111279762) (lf 7986864191) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 131954281685164) (lf 100067638165556) (lf 131954281685164) (lf 131954281685164)) (lf 128107668906181) (lf 53332690051105)) (node (node (lf 10404224882845128286226) (lf 3227925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638710399019) (lf 123159664394326) (lf 34638710399019) (lf 34638710399019)) (lf 16040714443) (lf 108203214755541699262988326)) (node (node (lf 53330676293657) (lf 3227973) (lf 53330676293657) (lf 53330676293657)) (lf 4228341791) (lf 122610110881991) (lf 139104127639781)) (node (node (lf 129204361732267) (lf 3342701) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 51133398294557) (lf 9445818464107210014896)))) (node (node (node (node (lf 1417373) (lf 7852564533) (lf 1417373) (lf 1417373)) (node (lf 11879686315) (lf 3375485) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 139103322218709)) (node (node (lf 118209782161559) (lf 14167680481138104336448) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447589) (lf 125356540198966) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 141302345474257)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (lf 132506252353741) (lf 16175145191)) (node (node (lf 3422871587) (lf 3391829) (lf 3422871587) (lf 3422871587)) (lf 96718788228421268288176160) (lf 123709622509781) (lf 62129856897071))) (node (node (node (lf 1812127763) (lf 140753059381432) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 98966247473176) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 53332690034719)) (node (node (lf 18143619751945) (lf 3227907) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730988573316399126) (lf 109964048269376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14027432139) (lf 6913024035)) (node (node (lf 2214846487) (lf 3391797) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 1744981) (lf 13355938164705535475786)) (node (node (lf 125906229502117) (lf 3342685) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728417) (lf 15101272265) (lf 131407411994831))) (node (node (node (lf 10182836931263069331474) (lf 14020088509751603462204) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8781505959783715651750) (lf 1523770) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485877828) (lf 123710025162911)) (node (node (lf 101715631349897) (lf 3293453) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719541) (lf 128656283091016) (lf 106115288719541) (lf 106115288719541)) (lf 5302214727) (lf 128108474179749)) (node (node (lf 14966579355) (lf 3522875) (lf 14966579355) (lf 14966579355)) (lf 9298023808193998979228) (lf 118761551593620) (lf 68726792478765)) (node (node (lf 126456052375714) (lf 3457381) (lf 126456052375714) (lf 126456052375714)) (lf 6644392003) (lf 12765570287405265141786) (lf 132507192107217))) (node (node (node (lf 30238247673875) (lf 1720445434319454270) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 116560312827956) (lf 3557187603) (lf 3557187603)) (lf 8560226109437932765320) (lf 106390194929471084095537232)) (node (node (lf 120407194837147) (lf 3211543) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115755) (lf 131955757547606) (lf 34638576115755) (lf 34638576115755)) (lf 8781650092566125297862) (lf 131407277777063)) (node (node (lf 123705863954589) (lf 3227975) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 122060287959238) (lf 132507057823949)) (node (node (lf 129204361715875) (lf 3375473) (lf 129204361715875) (lf 129204361715875)) (lf 11953940565911115702338) (lf 68725987057749) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 1335443) (lf 974947) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 3506545) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 68725718556701)) (node (node (lf 47830836371475) (lf 2105473) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959840787) (lf 126455917625396) (lf 3959840787) (lf 3959840787)) (lf 43435877294147) (lf 141302345490653)) (node (node (lf 837756402579759250) (lf 3424537) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584825526706189451290) (lf 128657491050586) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 53331750395977) (lf 127558852591782)) (node (node (lf 123708011454617) (lf 3162443) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 1777753) (lf 139104127590573))) (node (node (node (lf 647215) (lf 7986798679) (lf 647215) (lf 647215)) (node (lf 12685025453) (lf 3506557) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 139103053717661)) (node (node (lf 819742003801809042) (lf 141304224686273) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 103366442524820) (lf 105565599039546) (lf 103366442524820) (lf 103366442524820)) (lf 5436448843) (lf 8302034753247350751392)) (node (node (lf 12684861595) (lf 3309863) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 138554169589866) (lf 35738221977629) (lf 35738221977629)) (lf 1080987069898670280) (lf 15638241481)) (node (node (lf 11476983971) (lf 3359063) (lf 11476983971) (lf 11476983971)) (lf 106115691421857) (lf 15101272279) (lf 61030076833839))) (node (node (node (lf 10403111059) (lf 1925339) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 1035945575462789314) (lf 6510338079)) (node (node (lf 84628054252196339615170568) (lf 3449251) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 104465954168998) (lf 125357211287616) (lf 104465954168998) (lf 104465954168998)) (lf 14832771277) (lf 59930162520133)) (node (node (lf 6375596059) (lf 3359031) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 102762089264516544363790356) (lf 16040960235)) (node (node (lf 1368103) (lf 3440993) (lf 1368103) (lf 1368103)) (lf 9445602264933595545760) (lf 1794139) (lf 1080995317645164718))) (node (node (node (lf 117108525670547) (lf 16980484285) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369155862660497452) (lf 1785946) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 128106595147973) (lf 1008928926708908190)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639129) (lf 123159530176596) (lf 12416639129) (lf 12416639129)) (lf 7449862223) (lf 129757741613220)) (node (node (lf 1318945) (lf 3375425) (lf 1318945) (lf 1318945)) (lf 4362592311) (lf 52232641470535) (lf 68727060930605)) (node (node (lf 58827831877675) (lf 3424615) (lf 58827831877675) (lf 58827831877675)) (lf 111063963566275) (lf 1810525) (lf 141303419347177)))) (node (node (node (node (lf 17716936713) (lf 811059) (lf 17716936713) (lf 17716936713)) (node (lf 7315234859) (lf 3473779) (lf 7315234859) (lf 7315234859)) (lf 125908377247941) (lf 123709890977997)) (node (node (lf 10256777031044749778962) (lf 8657969249) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 29140480991253) (lf 102266795671606) (lf 29140480991253) (lf 29140480991253)) (lf 12175256455500821782594) (lf 123710025179297)) (node (node (lf 1946378261) (lf 3244315) (lf 1946378261) (lf 1946378261)) (node (lf 855787295844155546) (lf 126458870415456) (lf 855787295844155546) (lf 855787295844155546)) (lf 12396644407632502292552) (lf 62129454243941)) (node (node (lf 1008911880453079192) (lf 3293515) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 864796144030826654) (lf 53332287348809) (lf 9298240007368015970476))) (node (node (node (lf 1695919) (lf 17248886969) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 3408255) (lf 15906349229) (lf 15906349229)) (lf 12027736550504854511682) (lf 9298167940976811278492)) (node (node (lf 963870386419851410) (lf 17248821441) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (lf 5436448837) (lf 9445746396616225063072)) (node (node (lf 14832378013) (lf 3260715) (lf 14832378013) (lf 14832378013)) (lf 68723570810925) (lf 5704933443) (lf 61030211084387)) (node (node (lf 55528894275619) (lf 3490135) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744825) (lf 14564384921) (lf 7449927727))) (node (node (node (lf 46730922074131) (lf 2072701) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 6376054863)) (node (node (lf 101715631349911) (lf 3383707) (lf 101715631349911) (lf 101715631349911)) (node (lf 104465886920854) (lf 138551351017536) (lf 104465886920854) (lf 104465886920854)) (lf 15906611405) (lf 107598678076773038304280612)) (node (node (lf 86441664369572614550798358) (lf 3506487) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971885) (lf 102762974726248130400518164) (lf 68727060930667)) (node (node (lf 1324114368627269666) (lf 3539297) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1597507) (lf 51133398278171) (lf 62129454063665))) (node (node (node (lf 117110136316053) (lf 1153060608667254972) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995961004) (lf 1917034) (lf 105564995961004) (lf 105564995961004)) (lf 128106595147913) (lf 53332690051161)) (node (node (lf 50031738724379) (lf 3522835) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526425) (lf 131955623329876) (lf 12953526425) (lf 12953526425)) (lf 16040730831) (lf 56631493189671)) (node (node (lf 35736342732825) (lf 3547567) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148511) (lf 103367511405016791359471638) (lf 132507057873125)) (node (node (lf 10994520702001000833058) (lf 3391851) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 53332555816989) (lf 141303419314353)))) (node (node (node (node (lf 368669) (lf 8389566549) (lf 368669) (lf 368669)) (node (lf 4094009381) (lf 3449251) (lf 4094009381) (lf 4094009381)) (lf 1026937276964839618) (lf 139103053766869)) (node (node (lf 118207768879251) (lf 70926889525313) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568007182266614972436) (lf 117659958689846) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 120410282221763) (lf 123709890961617)) (node (node (lf 4093911069) (lf 3178785) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026781) (lf 126459138850916) (lf 35738222026781) (lf 35738222026781)) (lf 132505178595529) (lf 132506789404901)) (node (node (lf 2885984291) (lf 3211601) (lf 2885984291) (lf 2885984291)) (lf 35738356260897) (lf 53332287332377) (lf 7584211051))) (node (node (node (lf 1812111379) (lf 17181769912) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 3539327) (lf 3288719399) (lf 3288719399)) (lf 127007486189767) (lf 53332690034775)) (node (node (lf 31337759301653) (lf 3187075) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 128655343566906) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315497029) (lf 6778806307)) (node (node (lf 8117414157133615939732) (lf 3260721) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 5839151123) (lf 59930565173291)) (node (node (lf 99517413499043) (lf 3440987) (lf 99517413499043) (lf 99517413499043)) (lf 106115557171377) (lf 14564368585) (lf 132507192090799))) (node (node (node (lf 46731190542357) (lf 14020102025498824900668) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 57729796874311) (lf 123710025195727)) (node (node (lf 119307817394325) (lf 3195149) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953558553) (lf 123158724870216) (lf 35737953558553) (lf 35737953558553)) (lf 5436465223) (lf 107598678076773038304034852)) (node (node (lf 14966595743) (lf 3391803) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697948) (lf 121510330671253) (lf 59930565189709)) (node (node (lf 127005875364007) (lf 3375461) (lf 127005875364007) (lf 127005875364007)) (lf 5033746499) (lf 12765570287955625000986) (lf 111225898279995991730552880))) (node (node (node (lf 954862087519248530) (lf 7986733119) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (lf 128106595131529) (lf 53332689952801)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638710399003) (lf 125358687682646) (lf 34638710399003) (lf 34638710399003)) (lf 14966972615) (lf 108203214782563847118569510)) (node (node (lf 10625612834976808796184) (lf 3342661) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 4228309039) (lf 122610110881943) (lf 130307900350669)) (node (node (lf 102815948431523) (lf 3285391) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 68725718605901) (lf 8892402629997261095088)))) (node (node (node (node (lf 1679517) (lf 7852433461) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 3391869) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 123709890928797)) (node (node (lf 100615985488019) (lf 17249050865) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447573) (lf 126456051843126) (lf 103916265447573) (lf 103916265447573)) (lf 981897982156300482) (lf 141302345474209)) (node (node (lf 6241624093) (lf 3309861) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860085) (lf 128658296356966) (lf 68723570860085) (lf 68723570860085)) (lf 132506252353737) (lf 132506789404873)) (node (node (lf 6644097059) (lf 3424597) (lf 6644097059) (lf 6644097059)) (lf 96718788228421268019740704) (lf 119311441764553) (lf 7584211023))) (node (node (node (lf 3422773267) (lf 140753059381432) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 100065759117336) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 53332690001999)) (node (node (lf 31338296188949) (lf 3260675) (lf 31338296188949) (lf 31338296188949)) (node (lf 105015777091751) (lf 116561118134336) (lf 105015777091751) (lf 105015777091751)) (lf 13758980293) (lf 7181459523)) (node (node (lf 4228128799) (lf 3424565) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 51133264076883) (lf 13355938164705535475754)) (node (node (lf 98967590576290) (lf 3318163) (lf 98967590576290) (lf 98967590576290)) (lf 106115288670369) (lf 123709622395033) (lf 131407411994799))) (node (node (node (lf 10182981046451145187346) (lf 114852675792886373586534460) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1450033) (lf 1572928) (lf 1450033) (lf 1450033)) (lf 99135164195684672269221896) (lf 122610245099727)) (node (node (lf 6789122479188201341064) (lf 3326221) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (lf 6375989323) (lf 130307497435301)) (node (node (lf 12819095703) (lf 3277117) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 120960574849172) (lf 68727060930661)) (node (node (lf 126456052433063) (lf 3506533) (lf 126456052433063) (lf 126456052433063)) (lf 97322144410151951708749891) (lf 14967087323) (lf 141303419363561))) (node (node (node (lf 47830433718291) (lf 1720445434319323198) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (lf 8560262138234951729288) (lf 106390194929471084095537184)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115739) (lf 138552827412566) (lf 34638576115739) (lf 34638576115739)) (lf 1712209) (lf 128108608413863)) (node (node (lf 123708011454623) (lf 3342663) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 122060287959190) (lf 132507057823917)) (node (node (lf 837765199746654370) (lf 3408241) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111478853827) (lf 53332555767837) (lf 974965))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xaaa630c09d18c130ee1f4855c928f30ec4a34d0d8b5e3132685cb7f1335342621c87210b561202683c5ab107534162cb8d0382ea19fa680c059052d33fe2ca8cfd8a1a19f267dc89106ce30e467cc2b519ef28c44a5ca17129533d651889e7942e279a679ca3511961512678c371110933be4d789cd129d33b64d48a21141533ae413852b08460fd42b58b550a8933a66188cda934f20ac4d34ce7903e327a4d3c0850ad9233e4cd882b010a233c4d3856c99c3338414a4ce587ea1512671c52b0a893386617893a99bf1e5c43d4cdd883611f261ec8931879336e295854899b305ac3414cd783aa1c2a66ac1d50e0d334e33586aa984b05d46124cd1946e25b61cd88cd919a25b2667c7a30de13336320887a9997303c42e4cc98a1a22543ec4cc784fe0ada598cb3113b5331617082a4998714343e84cc18f461bca65fc3f30d9932f629a88b699770d8415b4cb98eaa215a65bc6b30eae0fdc3664cb58e3a227c41b4cb3928e28b44814cb180960aa2657c27f102511562b78455018d22e650d88b8995b05d41d04b4d969a00a2655c41b0add32a604282b8994f09dc15b4ca58e8a1cfc256848e97bf01645ef4ca386260e6a650c1c70de5235646a801a993f14ac64ec0590a91326e1fa86cc96932eac36648b7916e2d2264cc4230ad5325e51388cb0a91325602c829499270fd436689dd0a89324601487b111d226fc4fc4c8f83ce07b42eb85d501de03cc646c48d09122d1a645c89106c622024c3ca19130d0d5e1f184bf082d0d561ab801d06a932260d182c30551321e42c8a1d119e28ac5a04bb5869a2ed2642c4c9098a1b82641c7bb03a61c1262ec44118b9320607e85e498ff132c2084c7d887e31ec38185850f761ee4052803098f7002c21f8c798e0631de38387bb03b131d658685a715ed31ce6388ad70b4e2b4a638c5ab0b7a2bd2637c4cb082d31b65388a610e2a29aa635c7bb0ff531a65368c678e2229822dfc5bf0d5931961a482a698c710dc3814c618b46160262fc7fd049e1fca4c1ca05130531763dc870298b71d2c3704c598d2a039262bc41b0e1531561b88c0898a708ac0114c5186ce21f2627c1c70e093136176883898970bb441b4c4993ae1e64623c8cf14562212622c1c70595310e42a8c419742287261fc6e110d6156261ec641187130ee51689d69873209461bc36710fd30d63208c0918672e342b549ab942e26aa618cb550ad530be51689a6985b2d4443d4c2b96fe275a4b1c16701c90dee014837b11ce27dc4b14c2988461bc25fbc4d917ed270619b82a491d72704461c029118623aa613c31f060530962868682933b267451089c498470f842224c2190421eb443d4c1f85c220ea60ec77d0045306e5d089d69833058c12b838c982f304442c4c1597562dea609c40d0dc12fc63c08bf098232cc449f4c0f9662267a606c7990daf1ac437846d18da2200436b4c0b86fa0b22604c641104621fa603c4f90ff5301621c8702980721ec600cba113852ffe12b803096a32d445154bfd8e3a20d25fdc2e110712fe649e896897ef136c43d4bf585d620e249eca2112792fce32a857e93b328844ec4bf18f06008a484c9cd12112fbe394883497db1e8c37c4beb928e28b44b3490b9432242a5f4c163071d153e43f84e710f9151e2a388030a9d2f9e01480f711c6243650d890c97cb15ac272887a97c70d2416e83c697c3103c0114bdf8a56152a5eec2e105912f6e18c885897b3204c49d8a2d14112f5e3c3802297ab06941004a1f9442287a462c8c5143e21625e9c5a717a322bc41a4bcf910a2f365d0893a9797168441d4bc98b4220e25e3c2eb106d2f162d5883497872d0c49d4bc18c7621fa5dfc6350afd2ef616e82c8977719842c24bb98f261c125dbc313060125164668944976b0d2c0114bb38a96232e46589a29763228c41c4baf914220e25d6c41b0b012eae2a589dd93ba28144d04ba9852e2e9e4d18ba5939a250a5d1ca2113392e865168a2a973f17b442c4b9d88421bc2492ca1512492e6e451829b85ca20da148c291100a0a6a4aac8cf12a92e661728838972f10e45c34b958e3220d24c2c8cb13092e4e2db8834972315ac5c7c885171b26ac50b8a3097170bac5c4c8ad106d10be014842f11ca25f650a897c970f167c2c04b8585c20b2a5c1c8ab106924be4fb892e970309e418f829296ff28b44f14b7d8996008a5bdc81b07ea1b4a5bcc6b10d9d2dde2e0883896eb0d140114b738a5a204a5b8c5a10afd231e13b8a2b1462233c463893b12ce252c14a839b01660ada5b7c23503dd2db637286e3099a1dfc0114b6b8dca1b8c266841096c713e45b14b698d661d3439f4b678d661d5439e4b65943a27b651689ec96c7096c0184b6190320ca4446885696bf022c0448b5a96bb0ad4379894d929a27a650289e896b707240e58b35966a00125acc04b0a91232646489dc96af021415b4b5596a2269a5a9c42315ad2d46467899a968b06fc3734343800a06c45a2434186860d040114b4f8986008a5a6c8e31177006c45d88d696971e543794b49916a00125a3c005168b006c45a8a1911a92d0e5168946968320941b8887c967f1d7c59ec32910ad2cee21c857c96730fd456b4b37904e1bc224dc49b07cd2cd601488b91436238a599c8e300512cc64638a22965f02742c04b2d80de1572595c1250045) (ReplayFast.packedGroup 6 0x20ec04e8dbd170e038c234855c941716dc504c727107527de10f81be93ab22246b749d3903638fa4e8c81b192527362c58cea937f225c59f49b9911638f24dac70f181925964108bec8037259400d400592ca001247cc96511f100a64df8028931f26fc4c748db93ee236a460c9f7118122fe4fb88be931b27dc4c6493793ee24da474ca1511d122f650a88bc923b285448e48ff942a23fa47aca1511e9234e50a88d29313286c4c4492b943624aa479ca1b11e524a650c89289243286449048fb943223ea489ca17122526ce5108a0a8977288425d49af944226d24abca2112ad23be51688ee92df28b44d9404192de01024aec96f12b90f7e4e683de829f27340a74121939a048246fc9cd11bd264e4e689b892e327344d748139426204a48aca111025244e506881291df282440948ed941e204a361c9d50d8523a64e886c291cf274c36144bb932612ea1efc97107bd053e48a814e8243244c090404191de010246fc8ed008100a6474802891b7239c014401b91be006a46cc8d90035230646d801a800b230400248bf917e001245ec8bd0009390626780229a8f20a46a34d6f8e1e35ba71fc6b316e5231e16a88c69a53208c6944deb904e37aa6a6c82b1a9933ee4128cfa9b0b206c6c24d918d623642649c711192537364058dcc99d7206c6754b3f902a2cfa02ac81900a938964128e249c5320647144db9912a36e26e7c82b1b9d38f64118ccc981b20846064cb9902a32e25f6c6b917d9378e3878de29c770b8c6d94d31903234c265bc81b196d2e0640c8b809c731c9c6834e3785d627025b7c20b16dd365625f8d9499570aec15b81c7102232ac38448b58d621aec35e8005036a22d450c891a9c6b05d416c839a9c6700841ae4e31830a0f32717c7f509de1ff2716c44f0fa128164458ae693e728144f9493f942e24fa713c64915c927be51089ee91c7048c1e348d79c521ea401488e31436235c713875d0eb6006a3b9c7710ee6008a470c8e1005138ae11182009a2b108c68a4e298c060cc442c4e2790ae2154198832f0c02006a122c247048a0ad2712c3791c47191c43f405580aa0cc414a48dd803626fc46e4e218c9214cc2b54e1f8e9e215a70ec5ed15c9386e3fa84c90ff534a6444850d1a523332501ca03140a272270cca1f1351379e6f387d09c2f337c70acc411a7d384e3588ae8917322e40024975942a25d2708c239046e0ad2707c811134d38363828aea9c171d345764e09808a049403b4e0789fe106c2404e058f26106c3814e0394561f4a700c5ed10a937fe0428a469bfb2e344d34dfb800e011c1878849040137e641481c90d7a1bca6fbc4c30f1d37d63d1887a9a4f106c6934df382a2048c0c54deb9bd61bc26f8c3e91a4f13fc23d49e39a4e278a6f7c49d07cd37b62998ae49bd720342b74de98fa6379e42b8de5943e27fa60ec40b0dc11e2e3bf8c1c8f131e24010878a92f328644bc4de38d6220843cc86f29bc309fc1b883029bbf2d0443e8ddd86c62a426edc82510462a5a6ecc82315f1375e0ea82ce8f1b007c00e878c9a97201440187ff010a352c6e7438b82be058c5b84389871600ac1c44dd59446271c3018859022e19fa6e9c65110fd37466948b409b9f02142c9856e9b9b203c6e5cd6910f9372622184eb09f21fda6e3c30f109209541004dc58c4e18940114dc38c42188c0114dc18c7e1a0c26b856a86a7007c01083529b7b0b9c04e8dbd01ca36fe23785809b7b04ac0c681570afd36ee0b1838c9b7314343ca87130e9e1f426dbc58919c536d615482a5026201d26d9c38301320b226d8cab706322b2a6d7c4c90a4136b644c8d5699271ac46494dab86c20ad2505ca0b102536a63918a6a96bb1ae45ae4da787ea29826d2caab15522ac45578da38b2a14b46724da18b562fba6cfc1270045367613c8277151d366e40f881d15d12dce1fa8b730d9a23245074d9980b228ea6cbc6b10d662c7a676c82b195f32bc67689a691c328644704d9587c612826c9c5b715a936463788c2b0d99363e4098ced0ad5363640e8a6a9b1716842ad4d898052023447389f71201361e13c82929b0b15144ee86d29acf209c6b34d8384ee2d5a6c0c75510a935fe40b875f07ea35f642a8d7b981e15124cfca17133d35e62c88d0293b7285c4ed4907942e241a6b4cd69146535de4568bfc9aeb22b45fa4d7384ee355c1698d6a9ae31c8c41d4d6f8ebe303469588549303285c4c04d6d8b3e2cea6b5ca2312960ada4a8c96f12a135a64f486f09acf15ac3788d6593d226b26b1c59b0cfd35863878821181a33d443f4cfd8b1e33f26afccf510f535763c9887c9ab70d7c1634d598e321c126abc329103221626aac7971a52337a5d2ca051405268e4d18ba50529354e1b1887c9aa31e642118d4f986621ea6a6c08505ae269c1b38d4b99de0ada6a4c6b30d9d351e15b8b5f0569239647280289a8b1c5c3704d438f261fe26a0cc010cfd272e4e689ca9a7f1d3c42a4d3d96ca1cfa69dc4070dc21bec1f34d3982ea269c69bcd2f0cfd34d617283ca9a670c4442c4d31863e2162697cc2f138534b63cc887a9a572dfc50e4d298fa228ae5158d27945a27f2692c06f01cd348e62088589a43310443d4d1f8cfe347642c8d1b943e271268cc2e701c9345e3ca8d158d721bc2689c2770525344607485d69877012c61d4d0f80d2)) (q (ReplayFast.packedGroup 6 0x16242c78ad09d071c9c38c87231d062b9456a8b09160a14ac6a84e9d971a21ea741c7270e321c8c2998e8316262c3c6a88ad69d0714cc13c87270e461b1474e8e831dee15aa741c9a912e22e8c51a887f10f60d8c3cc8e8315de3bee02c8ef98bd2152277bc53308462b4456f85e90f3221ec757ca31146a267c48989cb1d5d3a0e4b88c2f146a270c43f887b06ea0dcc3cc8e8315dd3a7629987190e462bac76d8b210bd233fc4e389c5133e26ac4d785490a8a175c2ea805900a603c474e483f8d9620fc5394ef5919a28da41fc83f14b13bce38c8727150e108c53d4ef18846359a41fc83f14d13ba639186e2907f39ec774883f14c93aee7668a96907f161c2c78591107e2b54497c727106920fe13c853d0a663aec52f8363062630245188a2f146e24fc4898957119a0c0418181a101de03cc7788ef3107e0b441cc8295046a082c02f88f7125e1ae40f84ef38e4e298275dcebb1dce3bc641a8edb8e321c9c56d4ebb9db63aec3938eef85de20fa774ce7b14ca3ba45334eed852a0c0c71a839b021a00dc09d80f700be23d44874eeb86e20ada774c2790a7a14cc7748a5f06c60c4c6048a31145e28dc49f89ab1226255c466856b0ada0c041818e3507b6068407880ef01e622dc45f88f11202017c04682d305293ba64208a6f1dce29b438c88371d7a0b9451d8a5b1bfa390a773c6b90f4626cc772ca2f10f53b8e27c84429dc30b945664edf934e2a8a76ec033011201fc00681d5147d3b6e4208adc9db33b643cc884116493b664208b1e9daf1c643814ed58ef61b8274dc40707cd1b2e53582f31d361b2a769c37506e62d3274dce7b14ca3a6c5334ecf917e23da761c71d106d3a6e74d8a730b0e14cc7618a830b1e164453d8a3d1b4a2a1c3588ec914ea3b3c768c27f1d2d3b0e2c3853304f229a42c88ec3136628bc43f8ecf06c63b32767c2f31c923af472f4ecd90720b941738a429d373a6c5398a5906be14cc13c8ec3136628bc43f4ecb8b763b2617388389d373a6c52c4ec780f60b22762c0f3168d3a6e299827914e63b0c48a89b312e23a6a761c6b31d8321045374ebf917223f40464ebd8b763aca75dc84114a53ae612f81670795369639088348d971b2c1af8da49d6f2c3457b863716053ad64e5856b1d5f3a7c33e4ea187f600144bb4e9f87b6135c2a4854500a6113c2578e9e9b4b3a846d24ea384f226ca6d2ce7b15622aac5598a77155e2ab42f4858910fe3abc2968a31174626bc4d58da51b6e336c2eb85d5089a0fbc02d80531d453a865318e7b1d422992759c2ef10713a86533852b1d662c3454285e90b1209e443f8a31145e28d44cf89ab122626bc4e5854519b615ac1ed85d50cfa12a422780531d413ace759858914d13ace52c887f04f214ac5188a2f133e26ac48989af0ad629a42f485d509ba3a3a365ce7b0d962ac45558ab314ee2abc55685e90a5a208c2c48eaf174626bc6d2854519b6175c2ea844d07de016c0298ea312e230bc51a89c310fe21ec33f813f09c2091c758ce7f01e93a8e2b5856d1d46050c4d980f504f622f44874eaf95562ac42c48823155e14b42f489a9138a28bc2b5856d0cfa19fc43f887b09ae04f412388c311b625fc4cc89111d62175c4db899f1b4a1514757844d07ee1e642884eb1827a00f408680f49d5f2aac557852d156217a46d28545089a0fbc21646cb9d4e1b2a756c82315c53aae4118af29d53208c57b4ea790462992752c2e7106d1b2e3658a589d471ac435b8e908d97298c3658a6a9d43137474fc3fb12e625e445b86bd08593a762b5856d09ba113c33e89c3174221fc72183731b113a2e47f88e48d9709e473d8a670a5a29a453285e90b123a745d189b30a8a1ac41fa86cb14da2984745872105a220da74eca6914ca162429689a91d3728bc2b6887f1c8601ec1b18a5b14be0b941644e999c863a5e4d98a2e9d1f1adc35a86b10a8a336c1fa80531d1d3a560bb8e9391822462748c4dd1d1f10b4746c00512fd3a2e13c8ba3127a26cc14b8d870d6a1adc02d8053063622dc46a8e898bf60fdc2a24e878d6226ca742cae715ca18dc5714e838a5a17a433e867f17ee236c48c8177021a04542eb85491d03267c4db4e7f921a2cca73ec5330ad939ee73c8b010c922bd273cc63b0c822bca73bc27f056939266ee8e489ceb15741f085809ce713b427b84809ce3142c2828b4c995b29a452f8cad147539be0388347054d39b604285709cd72a843aa8a9c9cd3055c0c54e6784aa09640d44e6583a61c2a731c4f709e60f9a730ca5514a236e45224e5f9482390c51f4e5d8b26269a72dc1750d01330635c88211981396658885ed160d395e7248ddd1c86208454f4e5586c60dc45484ddd90fe390c6ee4e539c862a8c66f8aa09ca31e5439e4e4f9b2e39363aa86cc9c970c6465c4e49954e30e45474e478d661b326b7cd6f164a1d5458d4e458056199a721c82506e221fa332c02b0cd1198e332802d0cc538fe0b080a89c7b33bc15c4dbd94b60b5c51d4d6f8e9e1d7c58c4ceb8b2219fa649cb0d0bda2c0a606ca4b010a2a625f6cb3f0c5e156259fc55d02661562516c0a3059128560038a14944334c442a875f1509286e00f81068ad315a415c49f7834a27da50cca3d05ce29d250bca9d05ce293a50ac06914270aa41538a1184560702507c5b7141b1c8441d44698b72) (ReplayFast.packedGroup 6 0x1e64543471f8e3e30121f6c8d507da22e27bdc6b70d6a22e27bcc6411e753dde3d18b109eeb2c4c3cb8b109ee714bc29888b89ee33b5c21f8b6a9edf069c0ff4bbf929228bc15b887f00f62efa7b6c65f1ed70e040184bf986262fe27b4c5c3125d3d9e4d18cda9ecb16bc7644f5f813a3d7a7b1cf5d0b0a3d8632f80309ebf16b421c85809ebb11040184f5b87ea152a1f6c52f07da15127acce8b007a0c0a745c2b7048a3a2c0474f5797ee19f27aac3f50da13d4e2d58da49ea31e645644f4f958e3c4c391879915993d3658d879716313d2e565879715993d263598afa9e8f0fd42a34f45838e33027a1ca4f15ee0c6e177831a9e83170c6d24f3f8e4620da79ec52f0d7e244a5fcc0591c6a2fe414a402786c6009c43f4f3b8a5615b279ac31302da0e6a49bc36314bd12ee5328487810a28ea013ca31127e3ce451b88cd145e255c13c836306263cd41cc83030602361c14a8027006e065c07b890f1222247445e8937118206d41f782670bf6121c3b0850b09753ce613c831d1e6f016c14a4f35946e23345178957146224fc13c836306260c0c1808295073200dc07b82351cfd3cce14a810f06053cc639f84ad0e893cbe3bc86e69e5b1c5c3714f2b8ec2142c3e8403b8076210c5394f29810a295a776ca37119a28bc4ab8a31127e09e41b183131dd93c9e0878be784822f9a792cf21060500ee52c803b14d13c8e3d987029e43257451b431b8b5e20e201dc03b06353c7e3cc8b409e3b1cec2ea4f1b87ea267c2a24ba980b22ea47874f198a5e14c445b4f178bf63b8278accff14a93c4e563871915913c46286859b0cf90c6e5398a670c76298c2f4852d06363b02787c597193935566cc8548995b33fc530431b84f23b9c53686cb146228bc4898957135e3c243608c8f0bae175407780f301e2122424588bd11b2239418d837306011b2e66f887f1c8629c41b18a5b0e3a0a6c52f403b807629a214bc63500f62dc201dc03b14b1073629d88bc807700ec7608a72807700ec3658a6b14ce07343868c3a839b18ec2d08839039a29b46d28bfd14c229c43a6850d1aa9073616885a10d6609e43d18ee710f614ec29c8a31145e28dc4a589e7052e233466086f1035e106c45c8581124601ec77582d114b6073417282e7046e297c1898cac9877168441a445188a2113c33e429793b224f43698c3b052d3c362d18f0b813a15fa784c6bf1e0b14e44d94ee18a0e19f276cc6e50dc208b40df4ecf990a148247cc8f90ab520fe04e82c880771b2c53985a1106a1c64391870d107200ec31a857d083620fc31d8b13161e21043cc8b110d721bc44f48a3310fa2d041b18a9b05ca2b1241fcb09160a1e644208b070d721bc44f48a3310fa2d041b18a9905ca2b0a01dca5914d23b3c13c85a110720b4441a87270e321c8c386883f146228bc51b893f13ce255c46688411db229bc3d18ee70d723304378841b0afa16040b0866709a63b841b18313052a361c18083030732065411a839b00760f6409d8b349dc3297c5308ebd0b3628ea76cc71914d93b3e13c85a1106a1c9c38c8723107220fc5188a2f146a24fc4d789cb1db2179c6e28209108229a433e8ecf1612143456a4ecf85a209e449f89e712961c9c391870d0b4214f42b1867d0cfe3c0c782880d0a7614e478387a319821bc420d858100f63c2415b8ee1062605d40b982951b0e017c0ca8ece9dc33c2c2868ee115453c2e55e82e515253c2626b837506e6230c4bf842b0a1a29c2783cb250a1a2b72782c9130baa175c77386bb094e13540778491130f261c46a4f038e321c8c76d850d16413b662d0883905a220d46c588f98ab2012c36c8295062221ba41fc87b1db2337c3d18b208d971b2c41f88f914e53ad62c4852b146228d44cf89ab1d6a244a77dc99d0a893b764e5867c91f323e45324eaf8e461c643938afd15f22b4c741c799180633fa47cc6c51cf63a0c4208eaf151229f45418a810a5616242f48edd146228bc51a899f135626bc4e585490a8a15ac2b685d50bae19f433f803507a21224077844f01660fec02e88f912ed3b7643f8e4306c629d414d8a789d5f210473d82791d5e161c77b8da51dba14ac2c48b111dce2c3a76ecae515d62bb42998ee69d5f09e44208e7b14ce14cc7578ae716223b9c587883705a23b74518899f127e252c4d589130ad615b435f86c108361c1c0e38efb149a016403f8cdb052a22dc2fa85f10636235277dc2d105ce0bbc54d8ef39caa39da76ec87f1c860d8c54d829b15893afe1f481ab0dc93abe13c88411cf614cc7578ee714dd3abe29986c51cf60bcc781844d1d5e36942e18ebf135225c45d18a3510fe390c1b18ef30536397c77d8a949d7f1b14757883705a214cc13c856b0ada106c76b87070f26096443d8a31146e267c49f8913119a0f6c76e81d9055e0a6c779836306260e6c6c382951c6a05b40cc80351d7d3bce5218efb157d3b7612c800b0326068c76e86e311721dd43bd897b0f8a134c2164eaf8a663bcc7578c329e070bcc7818971146a20d441b85c505de0b9c7244f038a661b142b5841b1d5e3b5c3838835106e09642e282e71e03076477fc00b03462daa757c27915d617a47578ef390fe390c1b18a9f05362b22741c7230e4e3bdc7418a7d15062a047798a8b14f614ac2f4856b1dfb34bc67e4ef79dee2b9c2c58ad69def))) (q (q (ReplayFast.packedGroup 6 0x28ec13c8313145e255c18083031462171c47e8a65004e16bc16882d314b63abc04e890f0cc2005407180e502560632013c27906260d8c43f8a2f12ae0c0451b88cd146224fc6c38f35041a009a487c5c305ce02747af8a090b0229b4535841b1ac123f64d5893f062609e42c4852b0ad63d0c79d891307b6050c0d088b9117a23f4487808d05a63a7a234ca7308d218ec4b1c84314cd11a629e803b14e6228c52f8363113e29c413c887f146228bc51a8a37127e26ac4e588cd1f5a28ec2dd884314ce3ee452d82e708d20054530850d12c62994786883f013a16041c58fa89f7309e4189836312ae0c0c07980ef06020b4c67d8d87052a08f40cd820d1f7111a62dd82e7141a28242348a6d14d62994358853313653f1e20d85891f8b14ac2b54fc38a1a1e643e84fc18e423012506c5c31419346604e85af1a313efe2d58b3a92c714cc2c7856d0d0601ec4b14fbd92de270a7ddc6b112253ee602f88f1125222dc78481f09f6f0d8c43f4fb582d62d327d9c5b71f013ec62d08d8b0ab23e6c03983e10bca007c42384f109413ebe3b786e09f4b17bc7d2413d8cfe19f409e81770a163a4a7d6c3631f570c4c71a4fa989ee199a7d3c58f0a1a33f408c86828ea314243a887d09f4b03bc2eb4c57838e315a7d1c15d00913e860bb891991b624627cfc1d70e153e760e882c69f37049402280729f33255c4b44f978e3630125f3c279052a0c0c1808053028e2f9a7cac4b911753e4e49581f097f309e45fc403b807629627c8c32110ae083c1804f8f86ea0dcc5994eeb84fe3baa7c6c3631cf93cce43f837306ea216442a867d1eae0c842598b4c9dc312f42904e7d863218260ba839a817302cc33f40558d8222da01dc055007618241688a6914ce17b431d89f91a620dd41b8837306c6288c50e8a2714b6267c4d5896f1742272c7708a631d9628ec41c85870b4219fc53280b91cf93b8631d887b0a5a3c3c2ea84e111c2254c16d4e1d943e34c26d4c5fd1c39182602a827900760c7c5348a670bda18ec4fc8d3106ea0dc41b98363144628745138a5b14be24fc4d5896f1742272c6c3829510f60b943048a631d9620e451d85870b4219fc53280b31cf918262968053122617540cc860893f317b431d8d311377310443f460989c20f7459a40c3828600f407b405580aa29a205ac609118226ea02ac0c30b8e09e401d831f00aa298c05a82d113f221fc5188a2f146a26ac50f8957139634c4714885706060c04300820f118224446648a3b05b20b5452f8a5b053620e42c385a10b6e29945308f4301ee050c09d85710d06108c2868f8c999316ec41c49f985a219045e48a64816b09e418f80b513f221fc5188a2f127e287c4ab8d87052a34c41818301041a065c01b860111b22374460891d126224440da80f7197200940f849f9816a09e418f86470c8a27e45118a1d127e25545d0829506060c0443e803717cd27e63208a650c6a09e418f8d310bce19bc33885a11b1630ec2ac857d00961c341f4841b08ce0a5453089411306117205ac279063e38a45118a1d127e255479940558186171c01d837506e20dcc1b18a6314b6297c172829b10723af42c385a10b6e28ec5328a610c82015405a86031c5205c405fca27139619fa05ac0b5005227e446d8911166619043868279063e3e445118a25143a289c49f89ab174a25545d089cb10f602ec45d8da9017e0a640d8821114d63324365c72314e102fe13c80b7017e01342b8868301ee108c286830703ce1ec205dc6011dc102d6320870d083e14047c7887b146226044d58461017615c202ac64104f20c7c05a88db00522ccc488891f12621b2c02a893f1ba91b2e3868279063e3e445118a1d13b624fc4aa8ba11b0e0a5402680f7060e065c10681b503e222ec1f9872d0d96393a7c8c31f1a62215c3008da9117502d6320870d083e14047c7887b146224fc4c089ab052a118405a85709b531d9c3b58da914e13e3e3cf87ad1f1b29c47c5c71d14d93e2631a86411e1a29927c3c0350a6e15b27c2c72305353e0e2d085bb14911cde39b81f09f0310342ac4f438a6e00f42b64ecd880e156275dc13f0cfd030e01d80c314d2171c13c831f0bfa34c45118a1d127e25545d08303060221f443f8c09048218d432386451d76161c2ca8a6514c2236c488857d1d3e10e41688a6d107a1e643948a709d7717f46988a1d174221fc322864710fa0c7c13c8955060209041818a23127e267c2e38c3311b62ccc48880f700b60a642a481971ee53ae602d82989d5f16bc7854e9f84f23ce414a805301ed30ce29880530a91030e01d80c314d12f964f488ec91ff193c5f2445b8c9e30cc61040c386c60dcc1b883750b8e0c7c2fe8d311446289450e8a27133e241c49f89ab174a25545d089cb14b63a7c04885870b2e3b32048ca5f14b60b9413c8f5711c22ccc4728953121a23fc16d80591e1e0a642a38cdb0a623dcc5328091032e06bc1838a6b01ee38e40b88a610d0a116c0614e9f86c6297c1b88a5b05ca0dcc1ba82791b0e3ce414a805300b228ec74f85871d993a7e5d08e9f035e06c47c04e9f9d5e1904295867d0ad63a7c4774eaf86be3aec7c185af0b861c347a18eaf15a61c8c43c8afd0a1a1f5c75c86849d770c6c75d4f8385360c6c54b4f8187da3d5e3228f5687db23841f68b329eff1acc5444f7d9516) (ReplayFast.packedGroup 6 0x287c4ab8d3110ae3e2480283030eca402e08980b4a01322bc3525007915e3af2399c95914621cca474c8af173107a6295831f04f234c442b8f890c0e18143af874f1182236445d891116663fbc5188a2f1356244c4ab8301060607a407b80c3000615bc21188e8a00b1934325831f04f234c47c485cb0bee17e418188bb12ba2ccc51b8fee9fc31d7c3e8473386021ccc43e4f939a623e24745c6070c0a3b4a64aca1d12de175247cc95d1451184607980ef00bd05e601680a8811f3f5c5398a7102f2023c2d38a650c92258a064c8cb1229023e31a88a104f219b43088a5f10860d8c189900714ce192c326864914ca0324531852d011e24ec49e8955174223bc4b483011fde21f40d0839916661e5c1318f92811f2994189836304f20a5479c805900a628ec7b28a5b11f2252c74582b710fa023c51b8901119a236c130839891f30d8c4b58a3107363fbc39b4611914209e44208b9914de296c3cb837110fa28c44a5900911422e6452d863500f618442bf8a648c2318d4324808514ce28ec30881870d5105e6538827911f2297c1b1831310fe28c449f81790b8216cc51d8a63116b0b6464a417994e223e452f831306c609e443f8a2f12ae0c0c51b88cd1462252c49f88a10cda401c14a839b116a012c0878037027629947f38a6300b228ec0bc8f65122e296c47d808f056d22d653888f914be0c4c1b1827910fe28bc4ab8303060228dc4668a31127e228433682951b0e0e6c1cc804b021e00dc0cb820d02ce04ec1308fe114c614ac02c8913147605e445a8ec9122e296c49081cf19f53f86450861d0ac21abc35484ed098a20d4239852291f3228413c884114de337c51889ab11f2161c2e085b30b4e28ec5318a650a563b9c4d3891314da296c3598fe1053523e6450884114de337c518894b127e276c13c8b9914b60dc48028a6517a620e438682d1056e01ec5f98a6711f2298c2968ee7122629b43598fe18e3229aa47cc8a110720b4430e88f90ab23f84535500591422e6452d884114de337c518894b200a402615b900785a220e2802c8a11732296c0428eb31475400e2958a628193228430e8fe716e2400c06486a8a007228430e8fe716e21aa4021812b00e523e645088f9187540066c5855d0c363ffe2338ffd87c2104a475c60d0ab5194e47586529ff71aa435784ed0a4523e630e88f89fa3279c4d585931fa13fe679e89ab0a563cec489807f0d8222f27fbc87b19be1e6458f492f915e16f44974ff58cba196c0184ff385ea21f27f8c8c911d93fbe1b98fed8f4221f25ebc78517ad3fae09586ae9fd30fc422e4fe78c3a156a7f2c6b913653f8e30886550d51266600d89989d7317742ea80f301de17c45a3431d84f20c7475c4fe187d23f7e3598fdd8e9a1b327edcac91ada2b027ecc0590a952cee2d28b3a9faf009c52c4fd188461bc4406856a9f9f1c7441d46038c060c8c42c4fb58a1a166c78880bb0d06180c7da43fd87fa25d446c4fc7938e375405d88d49f130c843b388569ddb26ac4cf8f3b0166336a05cca31146a267c4d589cb19b602e479d4e9f8ab238761f184bf082518261b1860891a7234c46c4919806a023a013c02714d11cde48c81788ceb068439b4241927e0a52048c5c3141100ee18f893b128a2e84514887b1a62215c3cf86050c0e1d9c769402784f200ec013831f0cea298c2fe8d3114462874513899f120e24fc4d589551742272c04889f906060c0443f8c090a9e21f40a382410c6a2994599890d1d3e387453888ad14be23f41698a3b1d5e296a70ecfd714cd024613c837506e20dcc1b18a5b14be22b45388e1d0c6a18ec3208a651d5e28ec02c859701220a5270ec87b19fe1e4c3cc8a6114da3f043908a651f8e1c0a33ac027063e09e401d8fcf13f2299c7e88a71115a297c776887f181218d45328b7100f6387451d8f8914b60b4c15b8d73168619d44b3839a9c3b16842be80b105b239f46b089690bce3872776c8ad14be299c29e831f145e3bb450f82d105b228ec2dd883b0e4629ac65c8fcc9fa327e45338fd110fa3f5e3cb8fcc9fa7287c4a44fd194ce0c7c7e84fcf804e0c7c01d837506e20dcc1b18a5b14be0b944568a711fa628ec2dd8f8910763f3c3868d311446289450e893f174a2e8443d879f0f322384536893312a6283c38c82db14c229ac5c0850d0ebe06c413287d89fa700ec1b18a5f115a29c41b88a5b05ca0dcc1ba802701623f4c31a863b0c8a190443c8a6711c2299449985a10afa2dc441d8d6101461c342f386150c3234c40118073144a08242ae8ba504ca119c3eb8fd58a1a29827e9ca7106c6297c1b88a5b05ca0c7c7e78d31143a289c5d089cb10f63c443cc8a61141e29b27e7ca710bda299c7e78fd1945e287c42b874f1f993f3e5388cdf1f9b211c5374fcb8dc61b9c39384109f9330446984fb998220a527d8c58710753ea63918ac69ad31eb42108d6918413d7e206855c9e6b14d42b54d6196e2362c0218fb097f317b45f3cd311a3619f2487c5a108d31c6441d402784f200ec53988a314be0d8c189846914c6009c31a863b0c8a190453288fd147616bc757857f14b601ec1698bbf056e24f44ab89511e722f9c51b887c91fb0b645fc40279146297c1898363113e29c413c887f145e255c4d78301004e299c29685e9191e3b02013ca5f06c621fc51b88cd1f5a)) (q (ReplayFast.packedGroup 6 0xf2a85bc533216d311603d8c44a16f19242b650b58bfa24244088f0ea16701ec1af82c8a1630dac5a650af8c9221fa856c5330c6e15b2855c5fd19c542a64518836a14f16f423f4f7990463de2852c52b136504fe09f814110fd428e171809d181516a604e85a917e542864108fd6a13f095c0ed509d84b2076a84cca1f12d1090e1219098a13706740ca8292a13308dc1cc509799de15ba84ac2830a6226ca849c035168d42461f58b46995720ac4a589ab1955423e2c689a6a11b205c2f98858a117227c5fe50898a5a17cc2a4508791562ff2192c50d0fad0846192829304220e62469c8990bfa34c2007c8d3001d42162f386a8a10722342f986491376355a79bc329111a0e621b2c82b04ee0b4c1b2808b056d0c9e40f83271e6d107e327841f0ad5328e1698361194542063cb887ca0ff054c057507d87de22f2484c329103201642fe8295127e288c6d644558a56163402c881f13460a5449d8943185e242422a4f4785e220e264fc5991e8d233e296881f0b1a327c32488cea0f722b4394883ca0f320647dc8856a0ef1e5c5b4507583b21c2a839c82506f2020604082b6a0e31ac46c7506f8c0a21525e1cbc305293fe62e08ff8a0db0aa41d182aaa0d70f4c2474e238a5a388a75dc6431d7541a6045856c92bf23044af83329c47016480c437586ea388a833c63719f9419625784b119c5418e831839b0232045466d5063823e046c66d4d4f8c9e353a830c6372065417e1b382b4a0bb287c42a8ba313661b1c2a2505b8b4e41664578bf4a0af169c5d750559e32246c0d9505381360632828c6b50d6e22da827c7991bd14136355882d0d4d2cde21186b9166d338640f852b0b1a016467089a6a09716346a6504990562d5a823c0e701c6054c0c650458a5632646978cfea08716240ba8c9f2083267433f503f87ee0fbc5a3503d91de287281dc5890a56269c5aa8f0ea0731ae46b3503782ae063281ac8930c823922720c22d1c8140ce44d8cfc9933209c64c4b378f2a2cda42fc76b0656217a6a4c59d0ab506c60d88d48a0631de43bb8022a05f0bb4816c06f054d40ae00f801d0f212cf640c8b3ca053209c2b786f59aca1bd2813c7290905409621384291669408e1a78351004540864a88812a03f13340114fd98a5616347ec49a38a56163402c89a30a95112e1f0844aa03b1e4c3fa501b847a066c0f74d6b86ce09dc6b58b60a02b27644ff4ff182ae0622716c4a907f12dce40d8b729ab73fc436649d58d6e142613d8912868706bc1a1444f90fa071c6ad432f902a0cbc3b5885687e71adc13d89b2829b22243af88150d621c3c4108799089e21f443d814d20360fcc3788d9113aa27944f384b513b2287c5008b7910ae1f4408f821711aa2fdc47043f391121e64410844f10fa406c43d870f0d621d7c40a83f3140227fc4ed8a1f16f21b3442a8857096a047c10b85088ce30b8416343f391121e64410844f10f6138c1f9887d2036053438786b10ebe20543e888e1118626544bf8e2d0d9a23245128855096219c42874e2d89c60f44257842b0c82143a227c7990e1e1ac4444875f102a28c45178a3313b6279c50f8ba516f21b346f1885510ae1f4c10b8195096a08dc08f88bb11ba24d448f826516c206ca1f9c79910421c3c35888890ebe20541f9887b146228cc4ed8ba51c5a1b321f9c44f0f32208438786b111121d7c40a8a0113fe27f44ed8a1f17422de4366885510ae21f410b83f3023e406c284c8bb2029113e3cc88210e1e1ac4444875f102a1f443e98509089e1b344eb88c91742289443e885510ae406c80a811f042622ea80dc7990e1e22243af82430472378c4f187d2a033207c18f85f3174f0a545d38548a02f0564053501589c605345995013856e090c15c5011809a09f414a4f85915a3e12807c55b0aba04d45f0500d9cde2dd25a5c6b91695401636d86dd09a13fe60c380e69f271ecc3824e8b8b0213dc6114d458b662e62473c7e90d5d1d9e2078d4487ab192457b41e984da0f220ccc52d0bad02de0218072811f09b43fc403b84f23f5c047831f14e200ec05b858703321d9c2e085a70b7a21fc7f7887d0a9e28ec5328a610ca219243cb8059005207a44988a23143a24fc4aa829907aa0c020ccc5b314c502de18f8279016e1d9c43f8fef10fa153c3cb879914de29b40cc8a23143a24fc4aa83010606051c46d80291666244449883d517020a6418e82d100a603dc29689131ef611a45354767863e28bc50f8d3110ae17cc3a786119f9a299a1edc64914c902de18f82790cda02dc8068a2f1fde21f42a7879714de06645118a1d127e25541808303028e236c01488f712620f545c0829905a200dc087805f10720b644578a5e87ab065c10681f083334014060c84714cd02de531831f04f221fc5188a2f127e26ac50f89571a62215c7c483010606179c08987650ebe02d446088dd11b2173c07988f7123e244c0d081b5117a2e0414c83db009618446c580b7018215c4532403b94e20c7c13c837106c6296c52f88e90b0e17042d985a70b7a28ec5318a6514c20164295803b10f2193c7c98a23144a267c49f8ba5193e152c14c8e8b0ece08446f484590fa900ee295805906e60dd418f827900760a646a788e500523e4c511899f13563fe4489854b0ad606641fa83d50846239a6a7c79f083e353a806c31f04f2) (ReplayFast.packedGroup 6 0x2f0e5e19048a3db057c5b151eb84b200c28f4c0a50afd47364848a48a35302640184e8f8a563a3a84ac80b212945163889144a293206c8a451478e22451a8b0c895235140662969018a06b0e4c81a49f9911627e2013c289004d3b9e4108ee6a16b0b5c8b04f71903e42d26b5c8251ad5338613b8ce09c9f1c647b84d838e5a393a667c88f23991f0e16a8d8283631d640d847c19042333a316c7c1005e1f0a314c629003e18b275cc52d1d713a3e4008e8ea12b203c84a505d903641728a2c6b12289452638a9148a28720548a151e7905645728d4c7152351410e40f9042a09f2224827501984f2406281ac82320693bb62c68eec80770a2401d4ba9903e2ea28afc79522bd23fe41188fea2c3208c8b04e2384f2388a841c82321053f464138fd09347207c4d14d6b85a635aa81dc81f2075338616a8ce08c13224c3044f8d91323e3273ec8991cf923f640f88fc9ee33e5c7b84e4f902a393a8e6c823239944a635991289a03207c680505f904a417a6c1c82b1b05242616c8908883f208c20f49d5903a275242fc81510bd1d9e3be8766836320740d843f3903a0fca7d6c8931f593c3e40f8f0e9e2f165478b4e9187ae3a42736c82b1cd9333e35c8cce9b0320546c04b378e262cda885c6b32215448e3d19122a15f208c8575089902e422285bc823216d47964468d569867207c6194f39903e3ce2716c59d1fcd19d61e98e2c841f083c33a4f6f84a23dba8c2c4f12309437e0d290dea02f011c80b51e39afe2a4a631cc630061431602390c4a3c32bc47bc8afea3bf0b9c04851dd86e239da8edc31100960a9a8ecc007037636d28ebc63b0cfd344e40c832905a6344a8eac04b0a8d474e31d85ed0cf947465d18db6a39f068c38351cd8c82337a8e5c57123932e3460451c7834644928e2c09d05be0b2a8e1c00700e547066da915b000e44928dfc009020d46f63918b8aa377222c42a51b9863e41e28dbc05905aa0a528dac645184146ce40c831f10ad46c61b390f48ad315a44d34bb9838e2ee28a3c6b1228d46be0d281c0998f001c03b43a186c2331a133c39b074208e413351ad800e068c6da51ab84ee0ae28d4c81507ea17f48a151a78016110a8d2cebd17ea01ca8d1c00900e546865cc831b014d467e691887ca33b17f442a4d1b9a3621528cdc0a9224946662dd8fce9c33208c320852b0bfa15ac70c88548897409c2258480a32f1ac437950b585b242d28cac63b10f53de62c48f78a32720543aa86b319721b3c8c8c31103560a928c7c1a30381463640e8fd68ec71d8c46a518b946226ac79d5189912617b46219187912618ec61c518587ca11128c1c9ab230328c461e4b57904a19042c88b5719de39b28bfc5330c9232626f5c4231bd545f60038106829321fc0a4856ca2f7205c19691798c0e21621f8c8170c0a0fc42a2517785ce20ea874c26121d145d638c8836a2e701ec5ee517185ae205c02c832904ee2f0c8b0516f80b20a4247fcc2f174223fa8b6c1bb055545ae1f486e0a2d3205c5188a2f133e287c2a2916790aa45961f48c5aa2c70c6442b44d989b2139c3e8516186ce2d5a8afc7130d7244328aecba110fd456e15480431b6905ae0b5867ea2b31d543674999933214428a1c75f228535f63a788171af9455e4f48a33137145562958ef0a2a742641cd515182ea35028a7c5fd1a7d442e40d8715221545363898cc2a297205c6dc85fd13fe287c69f51498a1a0fd43e890150d99451e2fe914587ea20548a1c6cd228323245128854a27f26cc4a48b56a27b14cc74b90aea2770a843715139865241e289bc1c70e0d44d607380e5008602ba899c35f10fd44c6037855aa25f1204225848297ab0df416e801d225a0494095830f078621241248bd5054944b616e82a6a2570c6454751298e9a1cf22b4c82b102215a2893c8cd07314496165909f0591448e410887ca24304cc63f911f801201d288bc2a9054a04c488b511d854a446e19e833f0045446615482a50dc61b9409884cd222f08bc0114fed84723fb288ac85510b21d9419188d4a2270bb40094ce78b1a339a888c9931469443e12d8391005a1f12886c5931de1442e3a68c9aa21316842ac5107899e04d401141cd8a720732882c5e5109605440918106a20726bc40d85d5033221fc2708145006e043c12388db11ca2ccc48888bd1ef603d414289b29d6317742ea814502263ac265fc86f0abe1b7c1554501902a1da465f4117915a09b41e240bb817619f433f8501022e2d32880cd6d172e058405350ff90fa153c09f823b166536ae5678abb1b562a9287ec51f11621aba87dc7050e0610cc0ea800ca12b425414088bca1f3006c4fa876ca1ef01a40388108931b12444c68910a0e309dc415881d20e143d613b82d3056917ee28585fb219d43ce0b985ff0cfd43c60af80a8a1df04c403950ed8f2a2a22875c47518fd43a61318b4c9e6b0f4479a50e7899a104a872c64910f5438e25f849ea1c3049c08350df843e07fa86ec22504e1436e1a483ad02560a9a86cc12b0791435e097818aa1ab070415550d38a1a3742868c52b1a99433e320867c86870fdc1f78342a19b15bc271856c818b021406250cb8e5242fa864c5bd1b49431e2de907a9a8b22bc6a24fc99f922e02862c1590151430e3248cdea183228485fc5bd106942f605282cea177193c61050b98496)))) (q (q (q (ReplayFast.packedGroup 6 0x35f2991d323105620a457c5323952e209c54f532195262a8c5508a9f1b722a6a98fc471263b13142084213842602d298dd2630d4d48fe412923ea63318646c55317964617cc5824985884614ac22e898512294c5600f802106b50dbe00a80e686db0db41b78b32a627131426586aea3e31ae48f8531187020f2a5a4c81b169115a64d489490ad14c3e67185450a5a2bca87fc02316ea43fa2dfc51f0b7d4c3614388eea6171d3c39e530981421612007c17302ea003a762c06f0b4503be0778ec4a60f0d5c23e530590121ffc6724d7b87ea35ea981c71b1c81499e01881d724cd4c0647c830285c717a478742cd813a0b8c16652598b3e496297fc55d167e01ca97dc68d25f54bf62f38558a5f71a1c2ac52f9a4ee156c96b8072a273202c3a79138a03301645539019159d4bde21f800ca5eb0fac75c52f3870a0e1c01852f1a3d61c1a977c0a507060b3a976c38307023d72975c5230d5d4ba605185849ed70e0c7b552e78ff61fcc114826ea5cb1e2c3fb5127a24e28a2971c1d71eba1612468c49309fa13141f3401191a20042970c3191cfa25a450f8b9ea5bf04cc03a52dda5ba04cc93b8074a5bb4b5c03a92db8046103c2ac52d7803e04ac96b52d986b2007c096813525af148c35352d59b6a01d400e81c0a5a713ac22152d183760aa2967c2a9054e284c8028b74a59b00540724921837a445c373423d832a08f41068920a597300c34052c98a56208c6c752c7849609c27f4d0651fd14b161718c0aa1ff01ac15350938be6176a5bac34716e9407e6c591090262407a7cac3290486206414982111243073c49081b49e6f22341b388250dda1aec8494119865222344b58a2314623cdc1cd8b611aae085487f81191f294216194896b14460e6c6ab81672109351e4a589130d76351a961cc4b189a170c39552c1915a368295fc5a10af93fc63578ff10d493bee2f483f51df64842849c32910320b4c13b887d146228bc51b893f1296287c46682b5056e355c59e8211052a426c08e84b921254af60eb82c6a5771c8485452b98f46357c6604f7b81e63dea771c7051dc61c1a17cca31145e27bc48982f90e7d07f60fe8030a56f1fb435452b58f462be219dc33b0672008a959c71b18c54ac62448b4ca55f0df416352ad8c924432955c4231b1d4aa640a881915091ed63da87b700614a9e10d895ea54b42bc58552a38d0e18a2950c6190c2a008a94fc5330c6e32622d1c5a30ab94a76096902ca2b31acc8ac529b845a0aaa94cc4f709f6335a94bc75522894a566e2878ea5270d9c5665291900a1ffc1b382b69b9720043ff87990e26372a947c8190075131e35486ad098e148a4a6c8291a2e253415b528d91563682945c22b251304d41ac5287845e08b415652859f1a42648b152838bfa3602915c7212455467640b888b233947b6165870723da1c12940cde50fa149fe2bf927d8086029a93dc36706e22b3c71b8abaa4f309640ec52778c36187c0115275800e2e141708043142549ce2c78c9883ff094c0ff527185d60a9a937c2e1054d49b651889c70c8226e444585fd102e389485d87af0cfa375442c88551666419410d88ba9c8310347c086e10dca2cfc720526b93d228cc3cc8823111e3332934c6411aa135962118593104e2cdc076cd650ae1014627883e5093d010645d88b900a203b4020526781460b3a932c0090151480e0ac9202a4c704ac0c452618e9e2a2292fc7170e0949762f98854a4b71c6c3825259886a15f292bc7a3151149560b1921e9243248448d52538656098c1cc525192522352927c26d079949363fa87f304da14746e18bb510dd492e050800ca493267c67152478062320c00652458e9613fc3f95243801a49060e98030933317f432089cd0b1214ac4108a31145e28d44cf89ab143e272c6718cdb0ad6215442c90cf07ee046c214876b1331346e3fd87f509fe1d2c68d867c9dc313a4770523f86e209fc15e523d8a56162c6bf523b8a461a9291cc855104a348291bc855188230e291ac14d151548ce34981850ee61fe2918cfd714ed48be776867ea45b201c4448715228548ae23c847d0b86004a914cd531882458a913c5a70af939c60eb87048cef26cc5178884846b34846c04121912a17f46c08a2513e62da45b38a1d12de2e9451189db144e1d543599143196e1b3c3e887d307de065c1068505046a39c4599892b13123dcc45c8b6f091e03cc0288fa5064619dc090522589ee2ffa911c42324431e8c6c8521f8cae00c290ed163243731047db4c91974225bc43f887b0baa091c2708c90a433075c17282c68897004c225485187ea162c29586b1193221444d44e4d8d663932438c3f50b16208c29586b108461c4442889a913ca326443886f090a327645d186cd10a2151290bc7290a3e16f483d86a505de004c813848107c231ba90ac52b0b162742909ca7704fe29d2908c5890c6e19f248ec8d9123a06ca907c2d319754836295920ba07a2152904c2d314b5481e00e8632a40b2ae43af8ab2a407011c083520185ae0d8473e51ff9556016452051fda3fa2baa8fdc6b123f547f65438b0f15923dc452850ed951643b454351fb8de247e63878a709b5336a457385f3160147de511898108b947d627484bd0a4947ce04d857ea3e32f9468b50418b2e05d48208f0ea3df14ac2c48d8f102610a421389511a8d) (ReplayFast.packedGroup 6 0x2450d53d188e6131420c53cfa20a1a9a9e6c01f00420d629e5c46707c2105266bc84b19ad4f266b792a910fe28c451789db143e1b3442b93c7958e0ca454253c194d628c44ed93649ac306dc1184cd799ae392c018825317fe358436e81a8a6574cac5384f9995c22c9c5918aff1652295c6b28aa4984f2ad49c08f99184d35960428d64a69f15d42214e4b82c6056c2f288471b293586423825304ae00ac9a78cd7000e0fa43868d952782358423a84671c9606a40d587290ab6210c9e3888710720a840e2801d234a01cc1738388a78f18d46cb835f278e4d0c43f8a3113b629ac9d3c6d30da220549d353c78c6a00ac1af8655170e4f1405393ab00de4ec49cc8d8d9b1a2a329e2c381058222cc41c4e4b8bca4e442ad4d61a782335c6ca824d04b600ac005800707d2104c00f84c5020e17946b08e4b110e1fe439553c38b6619a2725c24d04b60d7c31a81ab10861c3439587f9115a29cc5358d97102a1b4c46493a1144a208455a8b1f1c962b229e0c25b2782119c73253c199ae365412b825b00564d3c005800706be0fa43868413003e00846b081070356179442186351cca110c32a857b0aea156c38e81c5170a0a8441c8887277a4efe6b793a716394ef69dd86d115662c6c54e8b19161a2b64869c79721a54eee4eb8ba110fe4ee64128a5aa2b320548ac534f90964d3a9dbc1fb03514ed631a932927564ec49d9ca73266b222499a53b19b2e29ac43f8a3113b61b346b793a7964e1d34594534f99ae4d3c39393a6a75f21fc43e93570f324d629d3ccd7269e119c23a800b07d2105c1ab918d003e35840108007020e179442393a6a74b365c1af838117f6221c9d253a78c6a00c412d81ab0e1a210c73293291b2e4e9c1c48729038a2fd44438a71275629ac36989d7275b2e847fb53ab9042209454f53a991621fe29d3c25b1cca0d7c1c081c51b2e210c994863503561c343948bfb110e22cc32a9343274b4e843698ab316322c745638b1b27471d3c90e53a1a2ba275a994d329163a206c578539f84fe296a9a7c00b082a104436e84bf1ac335848c6c16302b617926b0c03117fe094c0d44cd790964d3c6b0847508ce1034204802d005e0e441c6802d000e210c2ad939119ae4a649cf865f0cae4d0c394918ca73f156c94c88430afa4d0c3948d45231b2e64443939915762c748c68a8ca7334aa47eb8ab3156a053455c5299a6fa01c40db802299af335c94c84f50bc94e4609281069ac300b4425802f07220e349a793910dba103c9be88432732358432f8657108e4e769a1870d0e464e726b0c847005a00bc1c89399071a1c346b093430e4635149ced35326764e6c40c8fd715522ab455a8ab715622ae4211926b0f814e6e5438a7f15062a2c935936e9ac300b401783911e1a358495f5399805e00b4003884703aa06a494c8203003a041c2f284f109ea335a9c8c02d109600bc1c8838d269e002c0038413003e12fc26281070bca211c42186350cbe195c27d92990e561c341d588ad0ff23af441c83a50152155416582a7038e4e449cbca73272b222c534539391162a0a9c8d343271a4e3e59392b916454e369a192a927173f5c52e538984f2309a9c3cd6f236629729b7ca8714fe2a2459b8a7aa69f002c9b786dd269e12547e5538581c603940958076a7071ae43795381961e2ad45648a871f5629429bbcab9159a2a2c58988fd14a94dce577852b15f94dc657686b915d54d3e9b786dd109600bc016800b07d20e441c693730e463f2c172802126ee18d432f8657108e080c0d481c7058a210c9a1801f0e4e0054391800706be1c349a9933b269a4dc415280772702038c06f858702ce21fc9bf8a35102e272c7eb934f15522ab49bc8d50a7034d0c9bf88171fae2aa45568ab5156e4de48af8a40a6e34d4c99d835f06224c549b892d10b0e012c9a1934d10fe28c4517899f143e4dfc40b854b1c3e14ac57d537f95da4ae4575537d96ea4dee16e82a4a6f32ab42958aaaa6ef00b40058007108e17943168107003e1044233847309f94dd623a84670af94dce36e802f0016211c38d81d5082206a40108202a6e34c541d380e523b14dbe425802f005a002c003835f07d21c3420b8357082a007c23a810707220e3439487212673211c4218b990bca365c44388af0c6a197c9a093431ade4ca499c532da65a2ba29b6cd9713b6279c9b488150da54dae4ed89e726ca4da658c8af7162e2b649b3c4230f814d966c18a6e87570ebc1d587f8a6c70ba4816536196321e8c58b535395c24d4c594535f9ade2c845928b1b15fa4d149a187a326bb20546c8535b95fe190458a532fa65e2bda9accb0f0c822be29abcafd0c822c4a9aac42315f54d4e57f8b27162a2c8c9358b36a6a340e457e534f8e322c3c7818682a0732c8459293450f4640e29a6cb2125722c929a5cae116522bfc5938b2322be295a9a4ce6114a54d1e2118a60a68b2c842118adea68720846ec534196522bfc5938b1d15e22c543a6881b0d9a306c6674d979b2e2c6435c8b16a67f28c44ed933d8da229aa99dc88911162c4a99cc87f14624cde4ed86cd14d54cd64468acca667306c36653318f2e34a2997c64116194cb62fe8b0ca657225c44a8ac4a653205440b8ae8a64f4c9c9948a470b222b9a994c5890b1a2932993caf515c6165c524532595ea2b8c57e8afb0bfa)) (q (ReplayFast.packedGroup 6 0x4fbe0168d952319309e1c483ab0dba335c1c6802f04b6095c6ca85e5184e002402382cb27de502c38587271f962e149ce8833105e131435253ff84f20c4c18153ef906615fa613c38d005e36542f2939101d2095c12d86dd001a441408383e108021014093870b0556309c391939d0a464132160c0e10582039a613c70b07120d7c2be8585013a1c8c2d393dd184e4f5455d8af1151a207c7eb53d5a7924a3c5558ab715522ad455c914b15614f265458a8714f62a0c544914b14f9309e9ee8c27201320845914c27901620846138a869c972b2c8918ac88757212c1d54b878f4622121d5c8432012392c66b93c907564ffc1c8910f005e095c9f78b870caa502c2d988af0e1620e49ea84730e552e1e72593ff072200bc3348d8b170e0e44017866906be0fa439585a127ba18d49df870d28324eec52e9415283f1ffc40388250d9a2a72a0cd1310ab649f403492f70b014ffe6a293ff0c6a392c1af83e90e1a3db4a0c855505ca4f749df8ea710fe28c44ed933d03560aa4a0b5419a7fe392c7b6863507d20b945cc83a927ba4efc1af870d1d4e21fc51889db267a06ac152941794ba50567eb8d8da55236329ffcd451c964ffc172941508ea1caaa0ac9e10ab60f8c006804322494ffe1c08e4b0e4238742f289e127224fdc01886ff0dfa13f4262852893c3505c2f243aba7924024725835f07d21c341d588b1282a0e44017825b04ae09349f787f927fe18d432a84731bb650642ad804b1d7a416441c82d1283a4dac9548a31110a4d849b289e1128a495c6ce8295063e297292bd257150d488e3aa9222a83b2c9c5528a8d15fe2c8c52b87a328371f0c67b8884a833502c3855417a722156aa0ac3ab27923514804541388463642a07c2dd14250eae9e48e4b07560e44017825b049a4fa445687f8970f119c1ff8b8727cf010c00643aba79240247258cd706be1c34a078635282211d42aa85a10cd213ec27683ab0e3a22b42dd93430ff20e94153938d272a2c9c57f8b2314ae2b843d188851fa228c29c6d38d1b1a4f9aa08c8ad1731503e72587290e3a22b470e909f173217942aa93f6a80f15fc2be80312807028c21d800ca7934024725835f07d21c341c68389005e096c12b93ef0c6a500ca038655281616cc3858d972686503c9d0d3b327922c74546881d27423f72a07c55b170a44c403480a8a81b01a4006540b88ce4fe2a03c02f280e19a2a04c0a30019501e9ee88b30c6a0fa43868d8b0b4220e45fd804b05a229cc954940714d64f247eb86b3156d501e9548d6f100e202ca0294070d9a2acc8dc8a84a80f275c4648ba1144a22049ef87971b61501655c91b91515500e725838d27de18d4126825b005e0d7c1f4870d27fa1954394871d2686500c5399405111a2b1aa02d36513ae2e84446888515961e8c5645403a68629cca00c87f26d628c29ffc68b0d1a1fe29fec63507d21c349f487f9110e1c7453993fb94d64f4c9d093649c9700b472553efa0120d7c017802b04b6095c1268d950bca4e442ad93ef27f60e042d98d950bca4e442ad847507d21c349ee8d8b0b7620b44198ddb1be60f3409381070012104c22193150e160aa49a981ab275e4db451853fba7224fdc1c453f987c2110a9fbcd8b0b7620cc9fac2cb008e02a29f7d00900564e442ad824d04b600bc2d993eea7e32c9c3d18b22a7df4fa441687f8a7d311cc2628520a013212c80441c3838608c29c3c52b1acd4ce62ca8af4a463222c9f48ae6a013210c80493d127960d5c918815b0bc6286c01884fd0e521c843165231a0120d5c1af83e90e1a17940b18391071a48c423a87290e424ce40185231a0120d5c2f28163071a0e4466b82e50c6a4ca49e893cb06be0fa438684190062008432f865709f64fbc9ee934127e2161c9f9887f145e070450f938727be0c441529230a7e31c342f2865f0cae4d049ee84fb05ca4ca41af933917321c2c1da83a9002a070416280e5054a4c9c9f993f11fae2aaa9a0cb1d164e1acc9a053f1a7ba4ca49f98fd7156e2acc5548ab127e22ae29f9c80910464c929f8c6b322c14fbe17293290e1a22b438e87f9173207046cb83a50b0e0a949f393eda7da281457853eda7d22aec5708aff16462a3413c93eb88464b229f4c88b15ae2c3c586885115e94f9e9a18fd7271a2aea9f2ca7327c3222453853d5875e4f829c8c04527214e964ae8812a013095c12d802b27a24f2c1af88430e164f549d283812012221c9ee872b08ea4f8e41c93e1875a1aba9eed33b1652223c58a5009a7564ca41f4870d201218d49d85009a7564ca49e893cb06ae0fa438685e5143611d42be93b114d640249edcd9726824d5c0a69358a74b210c9d983892796095c12d870b1b2e210c99493d106ae0d7c1f4870d27b611d49ee8635278a19549a193a110fe28bc50f8fdd27924f7c9d28311035633127eecb1d164e3f7459453df9ade215a9e2c02b005e4f142c08668a7bb1c342f2857d26864f7435286a7105e441402382caa7bb365c459934117f64e629edd3cb04ae096c9ecc70b0e554f5e015802f278a15dc33453d590864ca49e5825704b61c2c126802b005e4f441ab8cd706be1ca43fc84191436221c45688ab105e00849e685e507120b2c0e086350cd20a9404e93d310fe3f5c5188aab154e2aec5588a771482267c7b853d3904229b250dc4150832) (ReplayFast.packedGroup 6 0x1534295887d256a2beaa28d45115d951666989457951634fc54454558f261c2aa29c2ab054a0b7c03a506da0da2dd403a82e9054951468918aeaa7d304cc09a82aa8583023c36e83ab0996179c9f4860d081a155c2a88617288e1c641608389072241b4222857d27390b0638c93dd081a1b741af83e905824e742be8f0b083647dca288ae11646372c594545190322a2c5438dcb14f547de38c93dd23ee3f5c55b8abb15622ad455c8aa9289e34fa8fbc71927ba40248fb88211db629442cd8b0ea3ef1c64386882116422c7c76d8b0f1e0647dc69f42c1a01a0b021c8c02d0721513e6f28db8a89b2ab40428a40a6df4dbc545544b964e2b8457f8b23166e2ca2a23c723011d4fa604786dd0756132c7e543ad875a0ebc35653d995de2b9c44d8abea74f0b7c154535f86322afa047c847011d4cde7eb93991575427e320923898930c7c18c8a788767012400641c395662f6c563408f8756177c1d58c492542185c2a885570c1a132c7ff85e706be0fa4386857d011e0ffc394872127ba4d0c0e182c105d62dd450a83a3855a06dc00642c18712081e4598bfa83873634160408f811e0eac2658fff189215442be86172542155c30685e706be0fa4386841300160e8c9ee909f0386365c9a19353275e4d7c8a18a3113ce4da20e1c2070386443c83a41c39732503c1d983a90385427e1c68389116600b441c87c5057e4f621d1c2070e1a1c7484f9343266e09b4456883917ea0e8c0e1533786be0e341c4815f170a3634160919ba1362c544498acea13722344458ac485833f5c55b8ab315761d5484d408f8756132c7ff8c490c3215442be92a10aae1834017802b04b6095c12693e9266e002400583ff0e160b0439588ad011d0b061c4818d0e561fe400a882f0582466a99bc3ab189218342658fff0aa215f4950861706be0fa4386841308ee1ca439093370712511c75e8bf5274d511e1c4824d04a600ac1af83a9076a0ebc1189135274e06dc50a800ca74f4d0c9ee9399162a2bfc320941ca66f4d0c6cb93dd049a094c1af838111662fec9d78355273228c41188b1d13b606ac9d34391805e0e42995d3bf2656215499b8a229f2b4efc7ca4c4990863122a03c8a317314f8e451831a98930eac26584190bce0d7c1f4870d26524f8c0b18c490062195c32f87290e424f749a19341277e426a624c6352652179c1af870d0e521c846cb93d3280e2ca47ee8c491645311e62389d6a80f365c9df932906be426c99a933b11120e0432a8ab916364dcc55193ef84fe356a9f1c3e90756132c9e593d1083211d499485e70e1a15f43948721268629cc9df835f2136221c99a933b0d5a0eb441c509b9b2e21545118a1d13b62e84366936110f93e564ec8a1f10aa3f721d5c84707553db688d82aa9a1f1d7c53543ab90960eaa66bccf52245178e84d8f948757210c2f193ef07561b7466b8f6d080e103420787230e32501c1c8802f001a365429184451a1e511ca2486690b6622bc9f154499b1616840218580a88f1c644f092bf287716cc9ce54078e320e048068d45273a16847b094069a1f2dd4687500d85ba40341524733a2462ad413c831f0e6646ca7b6c5e307561b7466b870d1eda1c8c38c8727275650eca23943527ca4fd29ead43527ba3f5c9ea8abaa88f18d49d5835f07d20bac152831116ea0ea42028bf5001a161c836804b00c2510c32a94231f325114444937326a1511640b887f146228bc4cf8a1f0a96215c9ebd3730a564f5aa21d3ab27ba21fc5178a1f14d229cca20d43d287f205c531543d90b217f45768e1f15dd50ee9f78391005e36542f2939120da4f94a1cd435286f4eac9fa5435a86a2bc440f8a8ca86b206440b8a7ca7eb296492ac03b14b93db62f1838127de0eac36e8cd70e321c9c0ed942f27ea3db4a1a9255273950d61728b85054a470415483a9019a3b229fac71903b61c8c31682e50e4e1b742f29391055250d49ce88af173217049fa54358bca00c4a0185a7224a480c2bc801f0a5314a427e5433957600ec546542f897e0f8c20854038afe500c2be53f7956a1e6455c53c5a40617929e1d37d05ba12fc15493910bc9309e5ba82aa8bc7210c61393ef071a00bc66b824d04a60eac36e93c5080e103c00693f70ab6178c024857727854fde034806706aa08c401153c5984e18d49f7838d005e095c1c483ab0dba0d7c1f4870d0e461c643938c23278a4d0c9fb93a315762bc45678b29151a207c448803aa7474cd49a193a3285e50cc43f942d1462162c2b289e715b61f0456e5433902e4d0c43f942d146214ac81c89ab13ce15ac9b78a6d084600ec554542fa68650bca1694318b162982a17d34310fe28c44d58f3b285b2ab49478a7ea7ef4d0c5c282e100f60aa49fb82a5009603341888bfb110e50ac5788aff16522b84591852b0b163542a15d3432746205ca15887f146228bc4d58a1f10b2215c29f942d0e9e2b742c58afaa85b2bf49a28572a7474d0c5768aab157e2b445778ae315d6108c6e593a2a8574d0c40b887f146228bc4cf89ab143e152c79d885726e64f5e3a78afaa78b095c1c4865527ae4f1441982caa853019402453f7a2b60b2a613d3ef071a00bc6ca8257071217944219391184e4fdc2ad542799ea1f02a12cab70e9e2ae2a11caed15c62a545688aeb148e3594577542195822af45648b371599))) (q (q (ReplayFast.packedGroup 6 0x4ecc78993ab2a6a4f549d1c5a70caa4dfa789c723276650d439387190e1a3c4c41982c70592071c90185e50c6a15dc9a193a29e271c8c9d98727002a1c64362942326fe198431a8655031a4f5468c88212a5e3c4aa11c723276650d438c87270e1a4e749a19325058e0b240e392030bca18d49d1d43326864e8ca7c934ba57253c2992c82f05ce3fc2836c4c50042007c393942f18fe1c6439186dd07d21c34a9e82eb054a0aa4188906d27564c94416942300ea01142f286352696416c9ee9443199a54e4539534b8b0e4d2c2e2542380c2035c1e582710492092c0d4800ca6974eac025953729ce4e442f286351f3235949a5947328465114729837114622a4c54f8a971fa228fa992d3ab062241649ee8a73264a4dfc31a8ccd288654e65198ba514ba0dc4990537fa78a15fa992d05927ba29cc9d58311002a54e403a80450bca18d466694431aca28cc1b88ba5264141b61759513238219c471d93c326864c94a9b81c70c6a4f749a9937f0a5641b2a9ec01f27664f34a9382ab054a018402282d1105e0b844198ff10bca18d45398e57146628dc5d288cd14d229745378e611f1a297aa9dcf9926974d2c4449372a6974d2ca11888915be2bf42c59350aa730bac62683bd226a53ac07255378b824162992d34305d60aa41f48bdd0ce238ec03d80cd038e4f0c82c863527ba4d4c77b935126fe4c948c58ff6aa6b4d0c9fa4d6595522ad46b28ab8aa6709cc1184d65955a29045478d65156d54c640c8a58a67329a42fe8a729def3bdc569933915c554bea668aeaaa5b534c57f552b8bfa29a2a94cb290bfa2c4aa66d4cd1645549e15582a505da01d290dd21b17b5549620d87c08acb14ac2b28544aa472f6c6208d52aa431e646a9551f90b2312453b91e5154d547642c8c49156229dc6d68aa6aa373124a6d8a76aa33216442a8db10e9e2ae45ed8accaa2f3edc7a8887aaa2b354c53c547f961e2ac4a3f8ac4aa2720fc8e055118fe20f2aa87c2c701960b3aa86caa906c62af2a85cb2715f62c448558aecaa1321fca83d47d0f4653c2a82c4f70889540e32a859d13c23654278857caa031d3c3e94ccd9ca6333455b54ff8caa4dd2a7ed2630d5153ee55b8cc1156912c655c803b1515084e3a78e1f1a7e1e5c3e987d1023e12c410954f9956e00ec5444047808e0032930d261151553de9ac94c6a9eb2adc5588ab529422ab2a79cabb156217f455554f1956a0d8c56454eb82c253aaa77c367154d53b64dc8ab0a9d705642f254e78cb2539c2f254e9a99221ea666ccdf15710eae6668d5315760eac55854e782a21aaaa72c31f168229d2a71c26904613d467a88acca6ab2c7c56e8f0726aa1172a70cb0f18522b5aa6fcaf9134e294211fcafb134e294a10ac7d7042a1f420f8c307060608fc0f854dd955a534c69854db86522a9a471c12711c553665498c99153d535e5758ae315ce49cc56854d596222d2c58750d982624362a69caf50bfa2b8aa67d4cf152953460e580892049533e1b08abea99b17f458754cb95662d0454e54c9a98e1e645518e431571531e55a8e43153d531657f8af1151a2f7c52b54c380561f1aa60cab91a622a2aa5fc105001952f63af91b2a9772cc48d954b98caa15f2a5bca9d029a2a8aa5acac929062b3ca59c14d159952c660d948ca95f46cc54154ad8a56356aa55c6cd265952a627a8d949ccb003473293cf243f196490f54a7954e0d9c5474d6180e201a45ba80231ac20032a52d3e70b0133365608ccd1589019e033800ca9474e4415552139b3a484aa50c6412571527e57d8b1128fa3022a4ec3711529526e5708b2315fe5244614949999ea2212a4bc65f0cc25256516949380623e74006549195760dc4552548da9160dc4a46507f81ce285483f80e2a91f11d423986a4a91b5234559548ba9162a72a46ce4d156d522e5508e6b1c8d522620b83570042179488284fd02a2001c01881dd040a0972a43c5e50d4e05444f054858b3a2fcaa41cab306c62b1aa40cabb06c62b3aa3fc7a31aa551f655b8363159551ee3068c6ea8f3001c0e05477838621646c08db0811f212c0475475a8e621f467a9474a8e751cc3cc8797163d51d643e8a33174a1f5c5908adf15fa3454592547396421e8c59254718cae13f2a37cd3f14e13d867b092bea8db1c8c3948412a8d7094c1268230a8d31b3446489d9144a27fc3e98b291b022c92a33cafb0c822c427a4cf4915ed51960af8030a8c72a843a78aa2811f211c04750eb8aa243aa1d5c9b91559023e1d585df011d5186a2d8b1311222b12a2dc88f11262b32789c80910422bac5288b0f150e41047895447980233faa12c613004541b65698af515f62be48a58afc8e675164a12885485832bc42958afe811f023c36e83ab0996179c1af83e90e1a0b0400483e10802101c42194470e3241b4a2d93e5268650d4a19934328be1ccca16858b155200ec53d545f955600ec53e4733a68650b4671899b133e2e845bf8a2326de51643998ab6a8b715f42c385a727aa4f74410880920122bac5908d7d163d41b62f3835f27d218cc836838905c2514c8e082a906223abc2e08ec90096221c95ad2b528ba205c5708aff1646516c594545d95a22bbc5718aeb28b7108c6e552b5a6864ad442c8b2715e22b8457f8b2316521e8c211852b1b9a47c295ad343144628744cf8ba128a2) (ReplayFast.packedGroup 6 0xaa418881ab231e19c44238a73272a4db45188a23274232e453753a1a6c2532a9a6c4cb0042007c70e83e9279a4d342aa8833054d4d36817855b00d24d349bf86610cbe11142c080a705c2525a9a6c8470e1a4d345fd8e65a3364d0c732534da686211c3868887105e0a948c786711ccb251c1d5949f1cae1e8c9ac43a382f20e8c3954df39cd237cc2f24d61a79a22cc153855510710e8e2338179011e39941d18d8d18de4d0c9d5937505ca525a1d1ce6506ae10240bc82eb16ea28546b0855707464a826b0ce6506ae10245ba82eb08ea156c0388023054a087c1128d609ccb119c0bc8e651b1a4f4c637534b829a2aca732c46727ba11d44598bfb275605e41f4870d108e51cc4a383ab1cae18d49ba4947a78229ca233c35702f2023c1f4870d28f616cc23387210e3a3874209801f098a211ca439549277e18d432b8659281600c47328d8d267e22bc6a290071072376c90982d1266e29c44448b1d154a524457f8b2714ae391c4a39048a66f4cdc666533f9b1a1c7442393bf0e1a4ecc9958ddb1c924cdea7c8a3113b62974723803b15094cae99292bc9ccb16cc4758847290e195c32c80310c6a4efcaa4943b00d241646ed8e65001a4ecc73381ab267e3922233c3570b6623ac0bc947b07d21c34233872928da22ac70e801f098a1a9435795490c6a211c9a188391b2e03547f88d45077e4ea43c9949b26d628c44428fcb94ba394e1b88a5a88cf05e4395846729fe4d0c9f28fca88cf0d5c2d9905906ae16cc475817928f644c4239846707d21c349d994b92686211c9df8d9728e6550ca43863510f628c453989db14d62054366435782f20fa43869329082a1ca43908e5306ae4f746378807201220845908b1715d653348a14c6fa7ba4cda1abce5302f21054390872908ea4f44637835729fe22bca4786af030e23a4423863526864ca49fa93e1082f5244a0e43579ca605e420a87210e5211d420b801f06ae4f446379329011e0fa49d993a327661c349928847058e0b246cb81c72406179431a9497268653e49a593a09ca705e420a87210e52105c637808f0e1a4f2c1f493dd094a0084994932b26724eac42393bf1b2e29cca39934d27be2154a79932d023e0c8436689d71742394c43e8a690c8a3b4a9a6ca23143a276c5d0948b1682297299cc2eb27ba0d5c99483e917ba19c4a7581c7231e4f0ca8982a50c6a4d0c188884726824d349ef93ad14394cae99488471b2e29cc531933926554f2e0bc84150e421ca423a93cb27a2023c386948927665212a44c47520b152161f4841728764eac010932904ea211c3168a73290a18d49da94b11999521663794890d4d50ee01082e10ce241649aad18f279a0a920bcc84302f147dea398ddf146229b4875c98113ce29a49aa8f138f8229842118a6482f31c9c38c87230dba0fa4789840f02f243ac2ab860d27ba50ec9d187230c1a179c39387190e1a211c2ef939d1d5e4afc20d91f728e629cc4f1c8010ffe206453d8a8b150e2a0c5448db913c61bc2a1dcc270c1a4f742f388b317f64eac626883905a2211c73085df0afe29cc990c07b14ba51cc6ef8a311466252c5d28eeb264139869d593dd26a651cc1d58a31145e28cc4a58a1f174a29945348a5d2a324c845378e55100a39820bccf13081e1c9c38c8723011e05e4a4288472876156caa295332a064f3caa493dd274541b67cd906d0bc9552632a9486aa6750ec2ad87270e321c8c386939d115e401c7cd95470c6a29c4a9988891f3154cea399532aa8f179435284e91b29551639387191a8a0b949ce82c9145a20fca8180a51f36179432f9492aa7b4eaca11553394e64eaca16953d10f552160bc8f130e321c8c9d98847287652149d1543b8e4e1c642d0943aa90b1c8c38c8f1302f24ecc36e840f108e0d54047855b009654ccaa29485116620e41688a7314ba551c4108b21163e2b2489c8a86aa8f54c47eb5503a30a178495f5485a90a0294a8155458e461c643168727273a111caa2553380da018c173950f004600347ce81a72a6555162ad840f0e4e1c8c7cd9543279e1794a38865924c61abc41782c90086524aaa1cd950bc200b4274931aaa832974a9fca5914e620647eb553d9462508c5548ab51fa22902a11d28f14b14e8e9d58fcb94b229749478a7282f33c4c20786dd02f213ce1758b75054905e678987270e321c8c36e808f02f213cc42393a30e4e1c642ad913100e23f2c9bf906d8cc2197c93e84450b013f2e3918727081e4f3c898871927564ecc8368fcaa79f148c01684ed13c141b6207855b00e2008c03491310e324eac39193b30dba1c349e78ff10c6a20bc1528221001a06a40e38a6f257229b2279c08f0dba1c8c38c87271e2605e48c288471b2a00b427984e9257e41b49d1c55510660aa2836d3ab2766156c898807103121a9c7e5c8b326a620e41689473075628c4519894b174a29945348a5d264229bc72a827f1cc34124730417997ba0b84154855500de01a44238bfb116605e4a759503015105e642385e1230a36542be81789e271c9c38c87230dba023c7e58c7f285e007c01084c5108e41b498a8f1328464eac9ea93a32a771c6439194352a6a29cca9cc72327c1511645788390d4a0bbc31a953aa8471c9c38c872305ca0b1c16492c724060f0c1e285e5115e4e7441f8e689e2750d439387190e46)) (q (ReplayFast.packedGroup 6 0x18d41f4870d128e55345fd86710fbe1fbc0ed802f27fa520ca40881526d555366c6936b27f72aec8048fd6a6d74f4c9fd950928fa306c726535da68650049b58a312a11251e4a38e568d271c74394872307d222b49ae93d10832526c419869305920b1ca75857703b600bc33446939066161c01081c1003e4ca46cb86350e1a4eac5398693259e549c6da804b062216bc535922324ce559457d4693803e18d498a8693078e16bc734549ba6522e645fa93ab14e63f5c55b8aa9156a2ac4559954d15554d769ae85a1106615549a18a13282d4d7641c8b9905d64eaca0b46939dee4ca49b58a23146221ec9b0922326ca277c465950b0f464a0c587453f9086550c32c86570062211c047871d0caa1ca4391863500160024386884b0d264d749e884190042070429f88330b821a3c6da93152ab2557229fc41911560fa4989955d1b2e4d0c455826b030e41645cc93a924261e4c29f949aa6bb1c74391934311561ca400483e90e1a16cc2ad95770d5e1fc4ab99401111a2b1c5658ac115922af43aa87a308464d72a00cb2715c22c8c57f94810f46526468a46938e3a19549a188ab0cb21ca43918635001600241f4870d2ac61a4c34795772652106400f88392aea556c99289d714e65234a005575a686061c82c8b992ae955de004855b107204ac8d280d50311558e38e8655268622ac39487230c6a0fa4386956327a210643578021106617040e08e3f1b6a0b24abaca73242614faab1c71d268622ac1f485b30ab61abc3f895730e3a5424518870d0e521c743919562aae743648d2555da652365cab88b2715c22bc4591955d15fd55c64468ac7157e2b045648851157955b62a08ad30b3229222a0c58b0b1a291229fd3291b2e55b4ab7936513ae277c47788cb244614ac29f854115a6327c5245223a4462bb2ab7cad915d21664527556da652365cab4936513ae23bc53792232ad714ac532556995b22ba457b93eb162d559e4468a5eaacb14ac2a5899b174230bc477887f1e760ac4a6c5563a6d629caab0cb7529460aac15280fd05d201d271acb2715962c445298a891b6251f471a54a3a1c2528a726d4831c9a520295bd2b70d4d557e5938b230f46526aaaec7a3270d556e5d0950899532a546548a46aab322c432b83c904d600c2a84d50910f54e1e211858b270d555e3a695558d661e5c8a4555390fe552466f9292a9c707cca715551958e30e454e522395e22b8c568922315d5553e2958c98aa9b1d548a3554b89da13ec3fc5549959630e4550554593ce30a2aa1c84b06ad49ae58f8add15f62c44592947324d630a27eecd9728e63f7443d900910422c7c9338b169fbb28c451789db143e4f7c7ee553395422bec6708a52aa1f1d54537550394da53fe3d18a6ea9eb51cc43d54bb95420d9c5654e0399be1e5c70154b989ee13ec3855241a4820e8aa50c1f70351525e13b8a5aa91f51cc6904d0ba86a512c68594c4a9132224590526995ba2c949348b109a7b1d3c69e8e1ea5274a4c551548595920d9c54f543baa522bbaa0ec3291c3d4f2ea6c8a96a77b22ac39553bb866e4d8a9dbc8330b8236d206dc2ab01b60a929a6ca690bfa2bb2933cd83166232e2869d1351b6935f65908aeb163e53346be4d61a8e64d0ca2e887d102e28c44f3944a88cf2a5440b8aa487474edc0184357908605e404783e90e1a0d5c23383a30e421c7470e8413003e00842658d6121a616846c693dd23233a9c9c550d39b1a4f742ad8847277e01cc869919105de018c933937f0c6a4cde99b8825283e2a9453a94bb151d499e9df8d8d27ba376c7eb933727962aea8c8d3bf1b1a3e6c2f2863527724cda869c2e505920b1c0ea93e680e7156c6c693dd11664e2c4128a5b1d9601cc7cd8ea70bca198432f92669ac31c8470e8413003e132c010871d27ba0fa438690d30aaa20b42d08833055228546b081ab231e19c44238ddb277e464431a93bd199a4cf4a4851918bca441408383cb005609c2869d3dd0ab601a442393bf21a64dfc330865f001a18d401881d30ce24644175934d267a29ca9a6d3b919994cf65188a2f13b6287c99e81ab054a0c449e08856a323211c9df93dd269a4644539534da83e20949dd8e55151d464653588152699434e2ad8847277e01a489893dd1d4e4eb417593c317ba464455d8ae116522a9459390d3162946468c88815161a2c6c56c8af726622c628c8d3cb199a28c451789db143e4f7c8c8933ca79718d49ab85e513c24414074802b04e20f0c1888857144628744ed8ba112aa522ca46887d1bc21e5c55b53c3a9d602a29d6c8b317f629cc9d693c1902a29aa9d6d34d1be737cc534534da77e4f746668a6b1462276c836ce4714dd37ce3208a648747119c1ab8179011e0fa438683a30e5251b470e801f09964d3498a906d105a16ec2d0883326da37cc1e3536d908e4d0c6c6919b1cca3f5c1638ab1156a2adc55681c7294141b66c6855b108e4db44568b99234a3af49d5804520da179452e86351fae105e9ca8416a6db156c6c6919b26da4dfc32f84450b025124039809d27434eac9c5536d908e466c6c6936d23034d0c6c68a731fae4dac5588aa7151e4604556536da686211c9b68ecb2a1e221c0e38fd729e94db60398f9b000e010c2f282cf03b619960178664a69b1ca4a36802107d21c349a688ad05d620e42aa85a1054e) (ReplayFast.packedGroup 6 0x4d5c9ac8ab7155214fe558914b155511ce42585e5220a41349138473098a148c9e8802d0dba1c6408394a30a7e1f7ea1a93b32a6914fe45788e310661aa2039c11707c6002c4258009220a0f8420383ff080614fc03940fd820e4e44870801d21a901ce95f85e50e561f7c016802b01fa53ac3e2907505922f7441982e500e51f7e2f2939121c2538c4f0453f8b664f3c353411787c6002c42585e5001244141f083e90e1a1c8c394871d1b2e045c9948a1b08324f4401580fd29d600840ed8bbb03820b3c2798ca1272a14fc9e69527230114fe38687230e521c7499493431b2e32849ca88ad0a7e0bac154952700960c443ef4ca19dee2aec5708b2315fe2c545528af10846190413f92c88fbf3bdc9948d9714e629ac911926715f62c4432095648a7f4c541e38833272e526a279c8ab29cd045e38e872307c6002c42585e5001244141f083e90e1a4afc20184f3022e14fc01594eb03b60b3c732453f8e3a1c8c2f2870d020e4e4487089e1003a4354419936c822f1c8c4568ebd022e3e6c2ad883311c60f1c1e58227004513ce2d992b68427212c29f86352a86211c1f0800b0012023c1f4870d0fbe00bc015821319424f7433484f32652393423a87210b023f74734809d24322fec45982e52672007403a8a12a4334f7463793fb10422ad418f8a869cd34eac9d88e6914e539361f48e4d083139a6a5894f49c9b4f748698021003e4ca49df870d0e56070473493cd2a4e4cdc8d0938b03ae201c3858793110251f472689d7119227b4512873f2a3e4f7c17a94f29cd34f748699329277e486499b952705d60c4473450d3a77e4ed45944e69a67a4f7c6668a2313b6507a279c3e90dba100438c84051afa13cc73482e12a2539a69ee93ab14e633345198ba514d2297472a94431b620c645668ac91b722af26bec71927ba4f54a1a93fb1012208476d8b0f15d616546be4ca184261f7c31a83e3001600241f4865521a64cfc23a872127ca19549a18d97265218d438692551cd229b4a399231146246844f38ca10ce14956457925520b24cda99fd3d107d24cfc20c532b9b2e4caa99fc0210e5607049f2801f0e1a4d049e69527267e4cdc41992bca6831c3490c9337276e4162869c65504261f7c01783e3001600241f4870d0dba100438c84050a46434c44393b324aa54ec9db9444a4ab0b945cc91250b824f0a869c02f0a46005432a86350e1a1c640159231146228dc4f388cd28964d04a10925521a60b843388bdd05520a940e3807b00960c44a7d83632855434e9db8a5d1caa0c649ae882f0d2a434a9aec6af189a059c6de839aa4ab4d0ca1a925526dd4d0632a84f32a754b3e17582a484271f7c015802f0c6a0f8400583e90b8e101c1ff92cf0cd2362c02585a127ba4efc29e802b0e1a1cac9a081d7257a1c2c33882d105ca1e4c6c691a110f62204405948128fa5434a028e4d1192276451289ff0fa214341095341a8324cde6c693bf266d4b3e3ef802f07fe100c2918407005600241f485b30ab64d04443882f115e16cc32a866d0a7a18d42e3872b26ba01c49678a31145e28cc4ed8a1f174a29cc38693c127be36c48c9821316354d7638685b30caa18d46c6933f234201b471f82c91bb633329a0c5b32aee1aba3efc635243e55343ef955921d71c341f4935d26824f74005800921d64fcc39081db268619c49cc53f3a6520fa49a093bf27ba106477b9331003e00849f982e10382514c99e831110ae288c4ed899f2a16337c7238b1aaab3197c3308030a6bb002c38c81db08024f74875867127391f7e90f83e107c6002c00483e9080e0ffc3ef935d116655349ee872b20ea3b2c71f8ea717ba505a9aec7df2a9a4f74386872b20ea0b949ae82c9105a4f0c8988d8d26622aec57f955590463f5a998cd8d277e4f74aaa8fd7285a53e42588aa926622ac2aaac8071d521b344648a2510462ab48d98a7eaa9b13ec3e254e390664f741538ea7282d52ae586889516355086a108acaa7fb0ffc39553ed953617f454a53b5964e2b845788b1d2aaa2c52875c3e1001641d41f4870d246228c45178a3513b6287c4e58a7321d64efc9948d9729562152875c70d14d20fa42008ef721d62c8476d8aeb299a33fa9b5caef15fa2a8c6708a54a657276c4f386cd26d14b3e918932b1bb6554a918d34329e946869df8a31145e276c50f906d163a2c6c58c8a85283a2b1a734ca6d276a29ac539814d2525251e3a78a6e8d270ceca7180228a7f210c425853f0e3a1ca4391954307c6211c1f0800b0012023c349894727a2106401081c12652466c4438d970c6a1c3473482eb1b6a4b3c5fa85af019a48c49a18bbd2abd39a600f919b110e365c98a8e6917324682734d329110e18d4386858710660f1c73485af27d946868cd88870c6a20e417784170cc246842c04947a3360f84005800908061c8c08b8887128e4d765cc82e51d96168471f82c8822f2dd417581171ec3070415249478e3a18d44a385bb0b42105a4a3c8870e3a18d42ad883905de55cc13584170fbf19847b04417a756105a349d54307c6211c425853f0e521c74391800b0012023c34987df2652106400f8021279a0704a9387efa7a64e2a3efc08f2a86002400583e3108e14fc42586930e3a1ca4391863507d21c343ef85a126b91f7e04795430012002c1f188470a7e212c349871d0e46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bec8248a52ab0f2c440ba8a529b3f08ac6cf558586c24122ac1ca9b152a29d47878a3ea76b12d49da5581950a1ac454350eb89f213d4875557f8446080aabecd3f163d43fea1d90ff2a5a54bc59b934c9ca31ae4728557b82aa057c07255798386481642a8859240a1d7c18c8accaaef2c8458b952f0ebe2152852c27f214955d65788aff19ce2a321f6c1ed07d93c6635885fd10b2288c4ed906b143a25544cf859507ea2dec8a385450a8e1dac408852f06060c0408781971e314a0e5718af525062bfaab1d56315b155ce21388bcaacb157c50982a9036e4a829a6d34d164d54ee5678b15154a2bfca9d8a56aa87550c57d5563962e2ba4aa78af6aac32ad45568aa926f23262aafc27f06055576a3b94f3265a4d343aa9163157e4a0c562554395962c445298aa12a7705d406255399892215a695c01d1a55501657090ff280954d633f94faaa432bfca968ac117b62ab2a8ad40515c1544e57a8aff155a39f4560550b812e0032a7dcac517b62ac2a73c9e9174a1e748cb82370fa53a36746842a99a3334489154e380da23aaa5acf0b238a20fc32f866117fd4a1e94392a0937b0534589460b803626f430554b196522b3ca908abaa94704ac09682a6a93729045218bdb14ad5256577814d15e14c3657e814d15fd3c6646a8f19261a22daa38c27911dd48ce13587b7246551a616e8021054e4df403a8043036e4492a33c52b15290f263c1834b10dd0dfe19d837f0791514e0038074a89724a480d544595b637d456e5443955a09e453f542b956209e454153fd95a6190456b421795ba1e8c43d8217284d14064ec8a1f0a024ff2a12ca771f6e29e29fec32127f9126628e8498966306c4598832ea83f18043b4885486431dac1908856a8332ad45ed8ac8a80b2aa45ed8abc8a23265c28850b186d242c2288cb330a2205b434044d789ae1bc2610cc211da621fa9fec6031da54fd64ca8510a7e70c8c76944998ee201cc24c53db8ed60cac42b53d185ba10d42188f6b29294ed625c86cc89331dc424c93b18c1e13428bcc33122f146be10f91aea16345ec858506b87ee1da4366498789be41aa10bc87b145e27bc50f8a3113b608d48ac8d8319722d9c25a8217023e13744c3906aa3271904534456793b2287c8c944e389c6159c1ec842a9a1705440918188889f1e8c5118a1d13ce2e84227938285f328bc17c8d0aa75b3dac1644921804224822d4c5a914d14e4655a87a3156d4e36034855ea6eb2c945888f070fa14db6a8a8a76a6bb09fc9ff920f028600f45ad534195722d04551533f93e628ca99ec6070c0a2352798ca1f13de3cc470f45b98b722cb299cc09500194cc636d8777222d34ae0388d2aa56b0c7c13c83009e630c8419182f51e623b4a047c6d9011d481e43f887b25261e64a42515d974a36e226cc6b90f2a34fc91c920b1446289450e852f0a62279c5d28ba11982136443e837916b543fe83a8ae0a1d70f9c006507595a217f456b4f9595c2108c57f4e69974245749ac912328cd35f62f38d67988621f2695d2a10abd342e50f8e1e91c70ba487f46338c1e509230bc1bd1ed911d63d18d668833008490343959c9621f492b82ad2246046459142ad82322c9a0bcc22b06b901ce38683e900e6132c83a808f0e321c8438e92231ffe104c2a885570c2e183495f800b108e212c156835726622c9c5948aff0f2e208c0bc435785d6284a156d3dd1096211c1568d8d2662468458a8aff29023022156cea7275905e69ee8d8d1fae2aec55488e31561023e421907506ae01cc265808f08324dd4875847507d21c34425884727ca179c994934302f2365c7ca8a2f29ea39a482c93f482f34efc6cb93b328e63e54517887d2902520ca5a947d28d20e54933408f908601cc265835721d6212c0bc840107c2002436e9075011e0fa415688471afa18cc6958d0b16ea549a685d43500ee54d468585c1030e0bbc1b74d0baa72342a6bec61327d235f2695c70d0bce4ce49d993430fbe549c188867105c2071c154804b256a34aca408817157e0d8c5554d2ba76651cca4094f128fa54646959382a6734ecc53993392a32358440b8e5515554ce6a399343144628744f38ba12842354c52e42ada44e15f43198833026604d415688471af907a6309869b0d3207a4011533795ce143456852b7943e34fc5374d0b95e2342c2a08afe9ccb2a248f28aca882f1464a384357882e399442593fd06ad39962039542882f01cc30686170aae154483a84cb07d21c34391946d1ffe002c95f88471096105c95b8a1305c2399295bd19b2719105e9a188ad17323af46ba8d8d14ba3f5c9ca935b082d49563588c28a4471c64390841881db209c07651f79622226c565518190864f72875c7230e52106283ac5df00e53f763a68a6e9c9b2bbc545881f09612eee5948815163503b668a842301d9286e5548ab11556411455a48e3955a48146944473879220bc1e14213962a2ac490d8ac4822f0954128870a80e7023c1f4870d2a86002400583e307c2211c42182130bca212c08b807308e6238c9948a1b0e424dd4316934318de39a407e802b21d5286e9ee83e9143600b401594eb21a61f145dd8e4c9cd34f6c9974e4d8e1a1cac9988bdd20e9238e9ee83e107c600241f4870d0dba100438c84051afa18b4a519561005653ac5dd8bdd26a643ac77b934323ee) (ReplayFast.packedGroup 6 0x56ae0a68a70ab5301ec0e38b851549569e573889515dd32c60d58cb0a6974d2c55c5529a7ba3bdca948ad916362ba4586932d265e411457b5529a61a52540a6952915be4d5c4e64e1596362c64586932d15ee385466747e7a7ba4c34a4a814d16264d5c3f38aa2ab4b2c3cad1c88b1fad0476423811ca0ff01bc17685bb20fd5686530959f94ca566e4388a62ab331704764559392e22452aa3c5c1189955161758b75182954464558729002a0bbc0c385c101ca1ab489a815f2a21541e4eb8b7aa9db162c2c98a46982b0fd415382a5009606ac60a549383460032a13cac7265e486aa09cabd20ea4ff490d53679042400c18c8363186a3c645714c359042108c61a5003957e2b042fe85009b232ab45558aa9156253cc28047578e464ca439487cb0eae2b5c5688ad327fa2a4c3f3c9991c851d5e5348757145e1f9a3abc7291dee1ac4391932910421d5c672d00314c91f9e52d8c5514c91d5e5d189b304fe2a549f68ce4882f3daca49411d94da29cc08e87e700e622ac456882d110e1c8c394870d082e15642f388211b221d5c40a9365a8ee28745d0932ba93e1e8c1d5475795b21d5c2118af69b234afc20d8757102a51dc51189e70f8229ba3abcb19284e2dfa08eca6d14e629bc2e3870d0e520474391875714d6365c6c89365104220543aa87a3234a4cac8cd83ab245228c4aa28ac0a6cb208456b93fd1116085a995c7a30e1a1c8c08e875714d6365c6c891a5272a4caa806cecb201a18542f293c3020e056c5ee532b8f462084a0a82eb0ace279492a8a64a34b20845568c2913d228cca765085838e0d7c3384d9196e24afc20d8a6f0b42208440a87550f461f046c889e507d2287c8848b3f0aba179c02191bb10aa46944468ac49b073abc8e044178e461ca48cd88212b3a4ca4386955d143a2e845bf841715ba543489144179042105c55b8db1162251f478c4b7f9632520c89147578eae29ca3f4d15515fd1d5e3918a6b0e522984386811d14c629bc20bc3f50eaa360c4648a25233a29a21cad32926860e5420b8add15ae2b6483a958f27fa222c11a44179dee365c20b8af726c24cbc8aa4417a6860fd420b8afb16224d34280c6411399105e99487550f464caca098a232a5a46ec57a4395a686365c5738ae315562b44574958d0c8226e44458d69145e1404ac9411d823a18342d986a50ab21fa4039411d882e1c8c394870d023a2ad458b8b1f15d62b6c5918ac907ea223418c9266823b1c8c99484170e521c342e39599023a169c9138bfb083620e441082d12b3a29cc4108d972ace0e543ab936515ba2af4554958f2b351d5e58c8ac7150a520c3e089e721090e5641089d713b62e845bf83952a0e1bc208ed3290cda365c9a1959d26ce2bfc5938ae1163a14ac2c5842327e20fd46c886f10eae1d644f28ba3023a338a9b3d34326524d9c56e8abd1552551c56c5367a68656749948d9726ce2bdc563936126d2520c2958423111a27946e689b2a6cf4d0cace932914de4d0c3aa936715822ab4aca9220a6cf0fd46c189d716fe4d9aaced32915e22afc5558aed15d256349db559b8eaa48a2accc72326521ca43868c2b244e106c5318a731d8f4eac5358ec715ba2af45549547ab1e4ede3aa9221911a48a2763ca6b14de0fd49d58755244130aea468a64882f29b420b93b70cda1c8c3868ec72a8e0b945cc82c70b4e31cc63a81c726862bfc57d8ae32b2a0fd46159196aa8f105c39193b70e521c3453285a717e620e403d82d114e629ac531954714c24d961fa9364aa8f4eac4eb8b4314ba51a67758a5a985730ac6c14ec7882e3b1c5cc85a714c93b1e9db87230e521c341c895990b4e0c6c9138bf3088a057c4efc009014d105e39193b72652365c394870d0ac64d0c76384172b322ad458b8b1f15d62b6c591860b0a320fd43aa852b0b160b946c18d5b1692277c13c804b11962a1c1538ce3074e179c82653b78c1a16cc803855b20b215647cd9546882f158c39187290e1a4ca4763948d2b3229cc1af8729082e29845cc858705ca158c9a187231b2e1c342118a630a5630a44f289eb12e215bc03d91250596001c0d193b728d2565e5598ea3150951a64389592882f14642b187290f2651a43078495209a441420b8009088d3b1e99493431b2e3b1c55a8b17163e2bac56d8b230c160fd43aa852b0b160b946ad8b4904f2012c16482c7150e32241ab4ec7a686523453082e51b2e108cacb8c2913d625c4531852b0b163b1c2b755978846365cac6852b0b163b1ca7fd029038e0b1aa46d3292686365c85294ff14c2524461489e513d22764a46949d0a560fd4acb88eca93b5274555411d823a152aaccca6506be158c7b5860b214b158c9a18d97265253fc5308c292b32279455d8af1214a2a92acccc2913ca27a4519887d14c614ac43889b32b2f2a7413f8ab2ab2b1e8c57d55938ac64d0c6cb8c2913d228cc43e51c7a38e2e12a34c56326860e446a285190e46365c394870d2b1a14ac9b0958f0b160fd443895910bce1a9435585c1030a0e9c1d88023275251a43a593651ab62d244648a2524ae0a3442b5591a52e29baac7c7a315b956363d18aeca95b2d9c535460ba6464ca46cb8ab5163e52b4591411d823a182aa56cb1715d62be456d8a9f0eaa0fd413f94aca41b17f4906530184fe0c648b183612601562e27a84a0ab13)) (q (ReplayFast.packedGroup 6 0x570441b82d12b8a20d42d784e71042084a273d19b156a2c8c5878ac929e22944a0c90991cf9084e2f387cb106e57146d088350b5e158c2e38a5d2aea0b448cd93292b8e2c545628a9b04262934a7d952304fe139c51187af129641cc32955c7aaea466c9948a6314e629ac72a8c6714be0c6478c8a60aaeb466c1709574ab8b466c99493432b96576cae393292686572cae28a68abb7466c9948ea505c250549358aad15562ac4aebcaa71482190482155c7955a2aac55d8ab3151e571c55855d5a33657545528aff26b6295c56790d184fe4342aead4271caa5754aeb921b17b619045148a49119a576616b8e7cabaf2b044cc8c54abab2a5c54889992069574e35895d187ea4f3aae1d413284e400c38895c2ab9f2bc45718abf2b9b190490d55c9ab922ab2ae5d19b156a2c8c9ac921b1591572655d8ab3151e571e5538999187957168cd932914c629cc72a8a65181226645354d919b222acaae1c3191e3114065498a970a022a72ae0c10705364eacae082eb2b7d57060838836a68b29a453995c11566222c9a255c191165052adfca6914ba50544458a72ab4b2ad4ad28b22ab7b31a453541079086041aadacaad15c62bd456095b5149148565438a7d150a29fc90a8a7aab772c3c44d8ac8ab7329e444d8a82ab6f2a143a68a88a6ef4ddc57755b5913623f2ad8c81f14c556b60519124aaeb4d146cd54c3958e2acc5428ae9161a293c1b188fca90f2a1c5878a51159253c447e545d9dea3eb2a1cc5c31d91500e447938aa7fb1f2c573888f28bd4f46534889314bd4f3e0648544a68b4d149c54d9b95662a145638b0d1b364e364498026a6bb2b9c4498abea68b207440d8a7ca6432284ad852dd9ef2299296cca63103629aa94cd3cf290d46967578a50820f041c5364dd9961e376457c93af1ef245ce1af9172823b209c5324107ab5a023c083811d234a4a6468b85a116e24f742ae804325fe3abc9d1529994e6041c08e929927c250e294cc107234a56b4393811d2532169c4748a5d27662084a1152999042211c9ea526ba14229da8d2ca73023a041c52c8a7111124d0c9478a5ca2bb2f946145147a86a4d0c77b93dd1fae3934a168ab129e6190450d510580e61562869c36126b942ee13c8a58a0534f74814943b21a605349965075892e29c22dcc8210b7140e69478a84a0534f749df90d310aa451c5128b1b15b22c348ae8b18a01b1e6459450058f322c6a7f9c02d29853fa645783c49cc32c5452b8acf151a520447e49adaaea295a2dcd3b31c9a29cc24bc14d14d5041e4d695ad011e345c6958727023a16e49c68559106620b44908023092e1794730810706b200b415285272009125e26186e70376125c0064e61a20a1794083802b02b609c41e545b98b7256b408e89ad011e345c9ee884714e64eac39385e72542248416882eb05da39849908b708c2b29acad58a728b7326b417085b9011e34ac49092a1004644249c68559105a16ec30a8359054a06ec892800d092e4f0a30ac2e112424a842ac85bb271a442469580230c2a06ec37384c32019185617091251e8a02a22dcc9ad023a0b84423878900e6345c39585b70b7215642ae8bfb142a18544599299224a3d1405493d1257d3d1601583831a9f076c3384d178c1a16cc2ac49ad94e626b442395ad0e4e04743868d4f09b34eaca3984d920b6489c9d9841b14e229bc68b89e9146614fe6ef8a5c89b34eac9ee8a710a7e2b445548add20ea2a4c40b874f04fe136229fca7114de14fc3a794731e8a452c5344f45952a4cdc6e84d4f935a56b4393811d05c23abc6c191d9037a44940518d4f1d5e0b8482d85a728064b6496e82a69a9f047442388212b5a0b84393870d27ba29c46a78ad115ba41d440b8f31889e34fa6a7c11d108e29c49ee8a6f14d2452c53149ad94e6211cad68727023a1c344d68a7111125174530934314ba51cc538894714ca353c5374d61a6864f7477b903928e6517493586b90e9e4ff48d28a691a9e452c57149ad9bd64d0ca399345111226b45688aa915a62b7440b852b0d721d3c17c887d21760d7c798867113ca3d124d6d3431bd64d144449473128e26b44008803102e35845558aed15c60d7c1b18b4b084619c455f807b038e41642c39028935b299444482e1084626b455b8aab26f21ae42c591f129fe0d7c6e649ad8846222491495b500f6353c576858b1359353e44486b9166e27944f48a1f13de28cc70f8ff30e7d26b64448aed0a56353c2b789a9135a26ac5d18a1f130628c47f48f8910ae4fcc43e55b585c244945a591d92a6e2b2a9a2d47305c22bf45928aef26e62b7c9a2858b1a2a1ae440b94ff13ca27ac1af89b312e237342b7888700f656648ec91249bd74d0c9ee8ef728e640e4935874f169601ec6f58ad715a22b4c4dc90ff988246726f5c74f0d7251cc8d28deb102e2b9c6948ae296972e145ee81c706be335c5a54deb8e9e51cc77b90ff1a7e4a04511850d1356279c6f58af4a1ff1ae4a398ef72a5a43fc07689e513d2193c7988a33224549ae9a1926b15f6203493450399dee2bf49b993572071517640b949d28b94ff69fe907524722a4a6c1c2e11b0556ce9f38a12a28f4f740a6949515be451c5894227844a089c15555ad94e656b453555b18b7a2feaad7c89722c553fe5ee807b29fd4fbe1fa93eea5034a0442a55ad823a) (ReplayFast.packedGroup 6 0x47361fa89a2a04b09e48128059052a24fc1b18118a04b09e45228a4906c640928d2c0c3020e22ac41b512385a60b5452150258232279c4c2500b9f22402c1815003957e533caec8a949d1f2ad45758b0f15922a1caba8a509bb31ac453548bf84fe2a4473e8a3e8b732ba45b38aec81874ca40618dd918de16e427388be8b7329cc9948c6f137a4f749a585b905a24ca4176900314c537660618dd9137b2c5458689bd161d31be17582e5275631ba6ecc0c327ba4ca40839025156a2c845918aeb162e54bcabb875f14462874513899f13562e844e58dd9150e09e4747912310124eac78791a4a2474ca406193dd16462bac58b952f2aee288c4d58a1d1742041c6ec95a49d1f4d0c57c93590b1214ac906856b1eae3a3a6eccb211bb220ec2c385ab15b641568b0880d1afd37666ec94f6a04b409482a9342a04b030c9948c6f01864f749949055204a2aec5788b1d15fe4d6c594900d0d6214ac43d8a311356279c48991e11bc609fcad4505581864ca4083883b0b56211c814502581864f749948b89204a4c9c82a85fd200a2bdc527932f017302e44dc505581862e249ee9329261a05343208999108e53d2812c0c32a52041c6cfc5c310752e26a4a8ae881874ca45c480c31b3e139c8128a6889cf0b448cd8b232a5e53c4a0c84e7143e3abc2d782ed2756484c5df8a9ea04b208453980c31712466cae382d126520bb45318a5d200717f452f8bdb145223347c68a3a9b3f030c5c487cb26524d0c45f8d9f14d13c664898118917f4d0c45f4d9fa3364ca46cf8abb15e22c7457f935b159e1ac42958fb7146228bc4898ea304fe2a341708aa49b3f466c9948d9f284e17f4a0a902524d5367e8cd82e105da4ba4ae44c1b82322dfe4a5920e92130b6402c824184820462109c27f1366252485a40c394d22e248cd93290186084c5bf8ab516462baca978ac929e2506454382791212287c5288eaf0b5e4eac54f82d3177d2dfe41080c31712571a109cb8926524d0c10988bfaa5e572a109d34301862e248cd932904262aec5788b1d15fe4d6c5678a8d0d621d0e2958fb7062b3a8c517421381862e243e5810710764d0c8cd932914c617f480185c329861ac48e6902514ed030e5c4919b04264ca4083828901862ad45918aeb162e54bca7894191446289450e89db133e27cc5d08c0915f220ec42385870b5616bc1828d97163e2b6c2f2875507ea12143a186d50a8a079c0f6905481872e248cd8213020e030c41d85ab0b5e211c6cb83050bca46142c2915b03562084ace8315163a52045708b270e22448c60d8b7a862b20848cd93292aba28745d08b7f265256742fe8315117e2aa494b8ab6917f17f418c83631e32548a18acabd252e2b2a182c507054e0aa49e68d9e81872e248cd93290b8e4d0c92a8abb15e22c7457f935b159e520435885890a563edc5188a2f146a267c4d5891312ae272c74491e10ad609fc142828721e601ec2138429154a2f745c288bf117a095c48888d9071a030c18a8139060a078c4725255a4aa4ba62fe8a62a4ab4d0c5c4919b2652211c9b25245943a2e848fed19b2655400e8018d909e4b17f49f68abf299e09fc61e83191e492e268fe8b8905ca4eacadf49858a561ac447688c907ea1c4492a89850d9a1e4c9224b89820e2e228fec1071715141e022812500e9084e99481070bce10641098887115a4a24283934320124eac75792e92a3a288c4cf882123f94ba6170883b0b564ba2283c213115a4ca4a12850714d1509608385e72b9656942f3942510760b4417684e6a84b2b2420c92890bce20c42d585af09ce294497482d7153d141e52e8213110e5054a1281070a0e20ec168857f00f6084c45688870bce4ca4170884714e651dc5118ec7929651a2283d4250426221c2f385ab0a0e2aac55d8ab315524a5c4b6c847156d141e1098887282a084c45684192512509441885ab0b5e4ba444385e7265239542838b1d03862b1c54e8a4f14520c6416b817512d9141e7638a72847705d472a896b138e28c4304839f1eae1a141ba8ddf062a0c5c11d850716993b1ea128ec72b9d3c66ac787111e312d664088b59054d3b1e10988ad08324a2441885ab0b5e4ba4994884718ce0a9c763813300ea106c0218584a5d30a9c099807500124ba40518a2d088a2e1412b802d0719573e10988ad284f211cace5025a65257145568abb26f22acc55385890c822664a8e887b1812288c3d7836b133e26ac4ea8c33204a15aaa12c7cb042622b4a1293290bce221cae28107284e572441d82e1282a49acaeb8aacab934ca4ae295c9264e4ca4aea95c4a84f1f2c10988ad284a4ca42f388872b8a041ca138aad15762acc320899922ee395aa13c213110e509c1769414a84f041c41d5425a652179c44395c51062509caee8aad15762acc5538a410c82266482195cf2849577699485e72b8a573ca6186b1239955d613c8908a39b576c13c91cd2ae9576e53f8a8d2b9a29e2ae7c41925120a9c152813328f351e403a54278b8636442e185e720054d9ea0994270e224d9aae3d19b282d5716ae78aaaab87303c7b855c1957a290c02c8c9eaaeb466c57f935b159e410c52b51cdaa3a288c489852b239a2b02801d3292336573c8018b1d2906570a801d3292336573c8018aff26b627345705003a826570c1b190028427179c3e59329020e))) (q (q (ReplayFast.packedGroup 6 0x41c991902724262f0c55a8aab26f229dc5478ab714823f942c6805905aa021448289491352031c83990130ade4334470842300212f0e08390272646484c876916b150e2a7c528831f06e22f0a8b5d323020e409c45790ed0a56484c8b58a75151228f41b88fe50b1a02144a489a9056e15bc1688423107a16f453d516b94b60c7c083902706e228ec5e1c05905aa2f0a876d21315d629f454a949d15da5634523831f0f860b544a4894b127a255c7f28a3120222e0495a8535110a065c0f5864f0ca22cd2230c46114e54076a1a8fd69e4b162429585fd0c8245a4a6489b89bef26e45a08a9a88c3484c991943501861b144238461156a2baca978b0f15f22a1c54f864111163ad462a4461a42650d42308ab1155a4de455b888b1b6319047734461a64650d49ca8fd6811b2b9c53e888b004d003e539800f0186041c0468db108c20b84812879d10760c142de86990bca50bc42389211bee1b82230ca5d14be003c0468db1287e211c230475d8f3229c2230d3b3268611843ae8e9326e64f5c3cc92289d274ecc3ae94731aa648a4518946304fe509a6d8c1071156240452e8bdf94be50fc812934314ca36f451d8909129611e452d490986c6223418c896b144628c41cc916310fa097c3a5901c92031704176883c8fbf01642c6899f127e2f7c75f82908f3b17048bb408d811a1f7a156ca8b21da0ab4544475d963e2c84a3982ac88c32bac5778aed2b1a0ab63a79228811b50d4007810711564d0c2308ea5106e0b4442382ad011a2ad45758ac9150e1d6c52842ad95c62ab45608a7f0eb62922046ca5f26862974a1a8a630a5631240468a5904f222d449d893f11de1ae4a3e82ac811b28f413c83630119118608384608eb70d8c48446f7a2460b5c51e4461915620dc41a85c105e1023651e8a5325d20462007ca7314da36c477b919b011a003c5558ab129e62ab45548ab90c824112007ca69020e030c6d893430f3a0234459902508c2466c77b9425001d02369a18db11dee211c0468ab1155a19048fe8b8d2ac1023608380c31b621e74423919b26863bdc74982af05c220ec2e280b114c6205c7928af5158a2b5c588852b23fa108c3d186f7146248a4a91828713561d6c3ae86072a9e15bc460865112020232792c81723364d0c2fe8f2515825654a914f25820e14ac2fe919b26863bdca3d4e93908e3bdc230881716be2bd454d852b04fe1bda5afca650bfa205c8cd939f17b6288c922899f0ede45ac8554461a3363bdc5738ae315a2533c230880318691e768cd93431b6250d47eb943523363bdc55894f3155a547c3208a231356558237bd1fd16223f945174461a3362b9c5718abf2b8a19042f38f25243a03a43a585e5285e1b82007cef7020e29942fe9323102e003c5668abd1522108c822850d0e2609fc31f864308c2271c511868510aa180c7c481770eca3a4a230c52b133e26ac4f3891319b615bc35d86bd006a2d7c45c86f70f3a2cca007c52b0bfa205c5ed8a23144a289c4cf8981174a272c85583e90dc21d2c5308a710846143438983f108c21f643428263001d509e48986b914dd4cae0dd8b6a9b63030c08393432336298c6d88ab129e62ab49bc8589108e51ea6d8c107265636c42e182ed107536c608380c326864cac531881723364c9c6d882e123b2211ca138b11224a2bd456286b90f4651fc03d852b2452548c5188a2f13661d743ad860713560a1414388d92ae615baa13c5fd264e466c9a18847284e2b04295947ba2d247f2a13c5fd2336205c9228bdaa84b205c2fe939f17b628745148ba1119a480481a8a96a73f17f45608a910a5645a462a4db1a686298c8cd8817252e36c457a8ac5153614ac10986b926cb211c5884db1908e17f48cd8817252e4c9c922952110b22f6c2958db115221ae43208ceca657466c9a180c3286a3f5ca1a919b15562ac4a798aad154e29dca8f8641143a410c5d08a4123be395a974c6b912254836a158c49158a48345415297949a290c52485fd2b99485e1768090a34b533c54a8abf148e0b5c5738ae3157e2a545238e7d17d72fac23c40c3818629ca60dc27f05a6306a813c8af0b823bba061c0c314d5409617088368187030c5364909863209e4484447984fe0b5cac240c3818656aa22acb8915d5037620d84ff08f1030e0619329020e22ac8d282d114c60374172921705d60bbc5e99213264640945598a9d15ee2a145278ad9010a0c7c22a5025a42629b45f2ca650d624c8c2958541252d037606188ab020e03744c2c5a7106916fe35686a5025e112e0a9818881bb29745368a6b018622ac083883514ca469406e80c30b7a161c17082e72652298c16888ab020e209c8128a5881bb29745368a6b2652030c8d2932b14ca1ac49918a631156041c295844b05da484c4d989e501ba29842c5898481bb22ac28f85bf0d4a0374813848107c251ea225d32305a222ac083844b0a824ba45f2444b9156147c35686a5025e0624016844aa6574c8c06191a514c6041c53293291156161c2de85c117ca0b44974ce55273e14ac35889b31292279482489851525495613c858724aa4ba4acf8c72a5d31ac42959297936627944c28a60a4ab2b44acd8ae2a41f22ac41e85a70b7a29b4ad08a6a97cb28fc13f8be4a41b0d8c4844be58d622914524852b17ca2612812c279189240945608a43157a) (ReplayFast.packedGroup 6 0x486295cc7272739084e4158212a2bb209c8ae4b4b90422d2a734d3431cd14a7e9a193aea52b22649704efb8a563bea942d33b273135464118d5096b320145ac4f67903e3d9a92ec821296130d62c78c34a4a70b94992524da86a5312428c81510a144f644592849c33222c70c5045904644f222dc595208910a6214845a9ad320846b4441785ba105a922c70f29cd183ea88902683d3183c0f45237911a548a90dc88d243544e644b9138a09714ac825523382664b5a1b7c09106dd48be41092b8a43b223490e4871902e21c2914c88d246d425640290948bf716242fd5171905645c2510d2a9144122d640f88b4a4231a549194321902a0c82906c81527b534564138d14a0d720548355179903245e2744c81b1d1147f629e93d6a157205c85551d3904e30a28dcc89724a545ae40b925ca297222c8e951498bd248428a3c8b12499448613c91b8a20f22548a5503585e640d27b1c1d71ec50c7640f831c8b6b16d4a7142df85be52d26fac8211be943b62c5954ea03f08bc80f50e38a5a0b8a866c4cf252942662c7929e9dd7209477548a783ae3d7237bc3930ded0f2645383c8930f12a44c3503d85ba319280ec4f7269d404e2ab912087c70f8c8714f71845e441a798c279103e17f481e8d309e43190c0b6867e8f4f1e9c0e59382801f210c0074edf95ae2af453d8fad148932965878b21163e329456d4ec786c6354c79093fe855b0d8c1564eaf90023f5a747c81f1d453986993937315fa29549ab8ede9c97537c54f4e3595c62afc5238479152937fe06691249bfb2b145658ca5157937de1b193769b6334f49c54d838b5e20ea69ed5b114b133466de8a5e997b4ff45774ca58e9a4522624c7fd1c5e1482616cac111262bd25e1ca83112629e25bfd5b915150ab6ada8a7e81730fd455440119bfe2b8a007c107001e00442d38bd3106a20ec2bf888711560b4403d80b905c2211c9d5947314ba377c7638a308173003c08380110b4e20ec16888351156221c5e9943501723abc42382ad09b34024a1942ad89b20ab452e44d990422bac5648a871642294458f805922710ab694782ad14f102e600780110b4e15fc03d8107106a22ac443883b17a6211c9d59213286a0b44a198e4d29f202e43a78aa714ee35ac54740b9a8e64eac26c8ddf055a48a45188b7f28c5004600880b905ca0bac49aca73272a139ea1a93a089b339545488e4b19ee3baa227cbdb21323e3205cca730022003c4238a5d01722bac40b84e6817329a48cd80b8818705d4668401194e629b4061800f1c72041c41b8935115a211c00884e3110e20ec2d78563178613644108ae718e62c4c58888170e26360cad681bd089e262470f85e706220a9c28380750bca007ca17878f0dc12f0e00780c3020e20dc49a88ad0022138c4438e3928e613646c1897d2b5a06f40068a7114c6205c2fe89891e0e4a043a586e1285e10145ba8023054e049409985e49313208479844d9906e22b471c84d912fb29843898a70926b29cc5348a5d14da041c41b8887108e02e65318a6f104217f440b80b886e729bc41080b98f46548c52f4011820e20dc443943527f6003c0618107106e00444568e39108e51cc1c99435110e20ec2d7856306e64f2405c8ab1161e50ac6398b1316220c7c41087130e9e1ae470f8d3d1bd2288c0f681eb03ce09944898f73126902e64be80b9156925f62fe943527921ccc5118a25133e2e949a48f0f101200ea1b9c107018600440078837115a50d44438e3915562bac5738a7d15a20c7c4238aef15da513ca1e4011801e041c41b8887107616bc2c385c70022211c1b98e6115750dcea1a8e8f10420dcc558920d14990dce41085fd2a3e288c5128a1d144e28a44cf89f31742272c4668f572a1238d432386b90f464db41b98aa71ee229021b9cba110fa51c41b9852f166626247b981ed194902e655c8ab722962aa2008c00f020e20dc443883b0b5e2bc45558aeb15ce2afc53e8a47189205d416c884706c63344576400f820e003c00880b912a722bc5e340b994e6299408380c3001e004405c86ef85d6298c9ee884728e629a441d85870a5617f48b489b88a6f14dc65e44e38376446215ec52b26864c9c15e8ab515622ae45478a410c821e646fe887a857b4c9c29582bd161e2a7c9ac94df171a315215ed32726860b6c3cc8df7146228d44e582bd04fe28fc54d93ed0c8248ba15eca311356252c295891322d23c949f68a4d06e202142b786ef05790b6e7928b128173041c0078b8b0023003c083943500220a6c44388af27f6003c08380c300220a6c9a182e51076161c45788871f0a0abca1a839301722be4571952d155a2bf457a8a7f29ba09e418f879914462874513899f127e279c5d089cb275e0dd443d8fef1eae3e3c47088e512a625f427180b123be0b6c5698f390a1a3e8434244e395ea2b8c2e28a49089a01647878299101a138c7b981950df102e600781070186004414d88af1f0a02e48ef9146920b2b6c2868be68173003c08380c300220a6c9a182e51076161c45788871f0a50d44828a7d150628f47be85fd0c8202e2482c00f020e030c008829b268622bc4438f85120a2ad45558ab129e64de455c8a410c823c3c3cc8c2c920b003c083801105364d0c4578887203911865268db114a50046a1a800f08c2004453940c787e22352008c84714ca)) (q (ReplayFast.packedGroup 6 0xcbc00786651b760c5452c867117ba076c0038c891c7e03345fd8daf908622ca670ca310c2b26ac7bc432f811a298c42183152686003c31a88b31212338419782ed0b8620f439386149b3b293c6998a9c9b23296c51d8d33934e33bc23c4b599746287c4d98d3316b102fe0ba80be862b003c42186651b764d0c31a919b121236745ee807b062a2bfc58a94812392478218acbdd00f619c4170919b2686205c9a7852b1b5e3bdc2b689a9143e501421194ff0e1a1c4418a8d909b5f1ca441d85c322b6367e0d181da9b3b18d4670832f05da30863948d9e865f39548cd832f15fe2c54570852b18690cbe40b934f065e09fc6104ce1a3364c9c6708aff159e2a948688a5699c34c9c40b9297269e14ac6578c2195224fb490d4909a3362a0c54694350bfa576a303c81714e518161708671062b138c0ed408d801e023418a8a5d10024d0c32b86590c6a1814421860716460c7c484803115f22bac4578635051230841358a5119c22a7c1728f850702365c90883ca9213522401d46079086200435886b914c6181c53993e123dd181e1448c211b3a29aa302c843101e20049a186570cb219b431a85c71b5e24240188ac9164608cca78921b243a223443f86050c0e28bc50f89571f224ad446e8931041d24262e386350cda4d0c6d786b91212211c593947d15962bec92a8adca6cf2c74a418ac715ee2b6492ac88d10fe402e5c690ec9213171c31a866d268636bc40086570cb224249d9803a921316f435c880111561ca441e890920161d2c3b78b27243a2b2a805cc5f0061242616886b1101e200458e8ac70eb6242450b894b1e6f3cdc82f431594da0c5452e4bcf8f322f3a18ac84306292f96538879911092f3e38991d2865f14ac48a89b312e228bc876900a862b003c0468a730512196432b8635062a298ca1a827926860cbc5e790d90a5624544b890ed17ca222456f4be5863e16f45f2872720e92f96457902717ca20f286cc88915f92f96172888926d52f3e144831514c650d413c934318422f3c391872917ca495457b4be597ca567c5694be590a229825e7c31f04f24d0c86c8be524aa292457b8f85108e2a5caca8371179e46da92ac52b0a8224546c789710846558c79d8a451f0a02145494be5915e09e49a1866d24aa20f41728be4865f0a2432c86570c6a50d419791efa68600ea197c31f05120c54531943504f24d0c610832f26ce14ac48a897121da47bc391872915b147be86c91eea6cf09e45248af71f0a2a5c7218bcd236d47be9a1852b0a8226cc6c78a2f0846211ca2250d98b7a147c009912e984322bc0c382ef0b823f6400a913501ce039404a803100ee09ac1c090d8865f299413c852b11de26cc50e8a2f1a6245e4197860518410c56144943504f24d0c33685c71b5e0c545608aff24360d8c189888d0c0a181c7db8a31145e24fc4898a1f12ae14c429785431f220c0414c88d9032e22f218ac3150e87559c53943158a5609e49a182890e86245447789b312e2287451790ed2a7200c43a5900b062a317e45587290a3e317a805cfb7157936be144943504f22afc5788313111a486c1b1921d1f6e12e45178a1f12ae402a046c08d14da1ae44b6880710021ae46d74f31901a2ca46a88ae09b5f210c14488471fae2c9c4458b109b3b3e144238b27063e54ca6c8cef723362c749969367161932f6555935d1fad2d4e3fd8daf0fe902360468a6c823b28bc7db408d801e04749a1808d16a632f455c8ab1103e0a24a014cbd96a64d0c0468843103e0a249ee8fd696a74d0c0468289108650d465e4343817e2152046d3430512210ca1a8635011a2ab455d937915562ac4a79858911160d0c5208fd92ac236444d48f851b3a26ca1a1c5891e1e40ec4cd8a8f174230bc1728c0921663cea046c289108650d431a8343011a3f6477b8f3104f22d4c9f58ae096a714ac13c8b531b1e108c4458ad69fb30bbc2e1907a811b210c04643438512210ca1a8635011a47bc1a18f3195ea568c57f43439f0a4c9c13c8289286a18d42958f31149a2c5458680591d460c7c40988ef135225144cd8f3b05323f64673807f0c0e0d0a798cf3114e547be144943523de2bd457f8a97111653749c1cc411c8547be8f78a4d162a2a6c18f8ce0a3df09e47988a5729222a9416a91ee9e6314ac4458f30811b50d40468af0823b04749c14315862a545a9cec5c510714e0e52e93831086466a9ccc89314994e0e531881f004d1d0e40f8acf0e862bfa9bbc31304f222d451d536d899214929a7c84f2a5a486c5604b5384f220642958f3116a6363a9a4cabf11322b9a8dbc81f236d49b65178d5284770e4c11d4f3391163cca881c52d220542c644690b091af162493647ab8f56235a17cc74f05f1266640a89989837209460d52b98e324ae288acf8922290eae8cd83aa9df7162477d52539066494a428c71110a1386640b8e188853209c2145325800e56b2974c897283917ee44785faa41b223490650ab8b1242aa7ecc81f1fb1424e2969092a03f3dc480f4bd5867e2f528f7c82b23dd351e4158d469d6b207c75a50d3903655127b9c82921a501067b980409f6b22547da48d79116235a970d3432ab546866c691a0a5af4d0ca3a499991162662090c8170241346e4458d1a977f20945df4989911226223efc81f0fbd306e1b38c1a8eb720643ad52199b1a) (ReplayFast.packedGroup 6 0x182a3abcb1d201a1ac433b46eda96e2a92305cdd905f10b6e4219329001e196432b868f05d622bc9a186350c0a1bb45758af900622c8c29584991b2e182c16d870d241d1bb600786590cae1a3c3768a628d1f0bac45788e91ed60b1c34790b900611bb600786570c0a210c17588af0cb21bb457b803115a61c44615849984d61edc90883cd16ea126470d46ed801e195c302884326524d0c32c86350a561d5c4b690ed135226c44d589511462214413f83711366221435d86bd0dda1eb43d7923f0116022459a4851954a214454e496d90864ca417588af001e195c32c8a9315c200c41b8920f04d61c3485292110932235e5ba83cc8eaf1d5c3588ad9153a43b45c68e428eaf14ac17c8aa5153a00c4549826b21da0fd4388858b1352434c8aa89d9003e14743c9948b0ee64ea2377c5c122690c5618a8a5c8c0b1ca43ab431594b20c544218a6d001e4d0c31a88d70d7225b49d99517146228bc4d58a1f14360b841ca860516be43b43774a1b91ae1ae44b693430d722034400884715963a4c593496d91561c8c480884717be2c9a46bc00f268618d446b93b32a2e28c451789ab13ce287c4b682e1072a286c5af90ed15822bfc57e88170632387c3774b5fa7662b7c5708abd102e0c6470f884715b9286e5718aef179e2b424b6c8d7001e18d45318a65108e14ac9a193b32a2e28bc50f860705f22a44552946322c5235e455872312022f7c5394757915616f428f883d222644ba1cac5bd14110c561ca8ac9062a210c591431595d62c5c40d800f268618d490e875506290e5652c884314ca235c994800f268618d41ca8a732766545c5178a1f0eae1fa6a598ac68eaf0c6442393de872b4ca4531800f2686195c32c86350b8e22ac1ca82e1204a56643868729108e47040d59367280255c49709507042d0e569948e55072a29cc455852b111a2b1c5488851157a1ca44808a430b1a32ba1cac52b10fe0be45188a9100622a944d5921d21da1d2c62f8a9285f309fc74c42bd8bfa2e8c50f9167215502ce0ba82d708f232cc0624035811a003c31a803501662004403880d101e210c17c82bd161e2bac57c94cd1646162444583951746287c82e90ab233a2c5c1f4874b0dc21c8c423957d16410e564d48a2f1ef2531c8b9887e857b00d404680b310861ae415e8847164d0af6046803501660be43ab839510864f7435c86b1101a201c15e8aad15562ac43f48ab2857b210c9ee86b9101a201c40088d70dde298c00786350fd22a6c7218a31135643b456b872705791fa62c487e9108e49a23f4c7271e491d5e046803501660be435887e90eae3e1446bc8471b2d1fa68de8ab28eaf023401a80b305f21814358880d001e18d48de87568fcf021471e475795ee2a745868371111616246048c3514622b644d58fd9134e293a302c84726e10be60598a870d72211c54440b3801e18d40598b0f15d62be455a8a870a56210c59188172686222c16d86051642211c58f94f528e60be2302c84316462c3c4458aeb102e0bac57c852b0b1222b47c2829b162e1c343948adb182a0fd41889267062b211c58f42db956a2a7c76894c68167003c31a8315108602cc9ee82db155a2aac5588ab9157653cc2c48a1b0c0a4d2a16dc84301660b6c5398395801e210c9ee93430c6a298c40b839515fa54b43cc887b145e287c69f86ef908e2bea1cac843072a1814377870d16bd1bbe42186ee8c0b210c39386ee872b298c42193dd2686003c31a89bd108e53d49df90fe85b7210c5398a65001e02cc42193dd0c6a0e5453182db0e1a1c9c4238d6085b714ac40b93430c0a3bdc16d87991aa221ec7688a928c0b205c15ed21705790e569ee9343137a4ca43f38b89153a14ac13f8e9718a902ce0598a5c865f11c437040b3915a210c007863514c602cc7c2829b17321c343948587108e0e5457093f10fd102ce00780b30cd213ec2768a63115a210c31a91bd065e2bd457f8a9715ee222c7218757145e1fcc50f874b23390cbe421800f237a4ca453193430c6a14ac19791bd14c6205c295934317161ca453485fd0a0209fc48a88ef1226232c50e88d68167298c456884305d6003c31a816302c2055c5ee83c7062246f499480b315ea2bfca968a9711164e0c42c40b3a6524d0c00786350a5602cc197cb15154a32842c48caf1fb2295a059d343001e18d4059870d0e52211ca4640b3915a20f42c39395102e14ac0598fd914d200542fe80df10b2012c64b40b3902e14ac0598a9b195e2932059c8170bfa21645118a1d144e267c4d58ba11396336c79d867f0166397a18aca7714fe209c4219435151a4e4c7eb403594da0c5435c896d062a023419786051086003ca3086b1101a201c40086351166298c8e490d11a8e395401a8ac5159e30d479287272825351e812870d0e4e2d7e4238deb26a500d640088070d62434445994610d724d9472a880f101a20042c48035154a49747988429209628c43938d4714ae0b442e1883c8c0b51844038eae806b162435e86bb0d62201c40083190bfa21645118a27133e26ac4e590ab19b643b479d867d006a4194750432f8d62201c400800f0c6a19946dd832f1086298c8688723239218145af51c9a69e2bfa5afc801100e1ac48688a690e4616245af8a72a1a32c745638b0d121317f490d432f900e29f44218908862b29b452e808d14c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c329fdcf5515b94f6e542827715394f5e383870304b21f129eac79715d94f261b38cf8a0e31e5c5384dfd957e31465638acb0d6637f232bc70723d61c0a278c4f509e21c0a302c70509f21c1a1bfc4eb0d590c561948a5e85b7108c838408dab1e2b6a007c035011a1954425800e811b00d41bf884b011a003c18a8a590cae22bc17588430c0a182c16d8c508fd31fa452b5345915e42fa90fca7321b329acad58a6c886310c486c51b78d721cfa8b9c6b114d944d61948a58a1b352cc5644e9784ee3a5a83eca5f209722445384fe995822a4452187fb8a56423a24ccca120f90dfe01a837f1156212c046800f062a296431a86570cb20bac8de82db155a2ad45558aa900622acc2c587110d6212649c891548763146432b87fb04da0ec431986aa9f3321fc62088569ccb1a5c41a4de9810a290a347c00b1db10dfe01a884b011a003c18a86570cb22964347837f05b6210c628cab3156a2ae40a68aba86ff00d4046831514b20bac00786590c6a4d0c4218e6523b240a4531884728e6487c7cc837f18a2097c7f4835f110a28c44d58a650a561504a6c908f147531469a18c5115fa2bec86c874f1c053146a3993430a5615049a888891fee28c451989ab174a5404628437f94c6205ca39862d205207749a18311068a08141bf825f04ba0d7c4428a31145e26ac50f8a650a56150462893511112387a1bfc81706fe2be457e8afb0e9e413a1bfc81728e64d0c295854126a222247fb8de914621d3c4d58c5084d309a41bf4e6585de061c2e0801522691bbe17781870ddd37ae15380231b7f04ac1e64ca58ace29aa637c5c10e5620d2628caed163e43b456e4b4f88f62d3c3704a21a8ce2a5a49ac8891acd1d5e3ab8af8920b09dc8db47e994a229540a68a4e8ddb1fa456445e1a8e621f2273c74f1cc911ee372822d0dc110c6a398c50882f1bb454f42df84ee0b4c7dc42179442530201ac0351096003c330865f0c6a0dcc42382170b564b0416f884327ba115401889bd277e1e249948c6f107601cc9eb8dbf264a0e040098f9d001a10c423d91f507cd0b7e1b98035042e4b04425884309cd085e423884b001e18d41b985c705be210c20b85e1268a2e2c3868a73272a29cc9d58a632a5629ac10b8b1f298e31046c0421794d6564410b45e186e60b7c01a88ad0636212c00786610cbe0b94825441786e60b7c421884b1f0a46f449a42df908e0b7c4218ca485bf212c423800f0c6a210c6f583731086211c01a884b001e198432f863505ca005499282df120a105c8e485770af620ec2f0808f07cd24169ee943527aa45cc9fd882124ce4f245908ab52a5e2412273d3dd1c720b9417584e6a68b4eac9a25235950e2a3491a8a84a09700c4135838120954f5e9d58a730bfa4ebea4791baa74356345754deba7564f74a7a8a35139629a46f58a62a73f335c537538f899e1e3a680c2d51a0132969ee8ca4a01340249c75383813a0b9c832883e86e7212c421884714da466c52e8a7314c6205ca958372a6d717f4a4d81752a694d9e4498fd685bf16bc16f48c5862223129a7c7fd0fe6093c13752698bfa49a29a5c5fd14ea49a451f530da652216442b934d0eaa4cb2970ca1f177d4a5eae08ac6a4d3570c8f2525da4ba521443f5267a4ce2b442cb8a44a4cf16542cd8a46a4bb37d4aa447cf8b2e05d434187cf073d4956240847f098a1492908c1751475483e1768d82a3f70adc77594eea3f3182451e51e1957e291c16b8a94a2cf459c5654dbf8b5602741738d831b7e0b7a8e4d1c9170945ce5738a83103e45ca16fc2df013a0b9c9929384a3932ffc5ee517395624284587502992fa29b26f5ca7114e617f46564ca5a65211546cb8deb205251cc65251679622561c7838682a25f51cc4418a3113ce47ec5365107962e48bc58c4cd799ae1f0287fd1f914d937f65668dfd158d434eadb8a8a994f0b4c65350d1953a2a843a68aa29107220ca4288831bea52ea85cc2d314b142969d58d23240d41f6117835ca0cb2ffc165504b87960f14096818a99f333e443e4fb99f722162064c0c91e1d40164458f189e6f11544de858926522c5c5908b232a5e1d7c66d8c0f23393cc680289b89e4b223c5384f19902e17f4320887f16a2336a768c2ef0b893abe4cf8ce69d330bbc0484e93933e244c2a28283050241f264bc58923362b1c54e8b1d265e325c5274e5f8eaa48a26f5cdeb163538f614188bc9bd72c5c5868b1d15b2441c58c4dd9945e287c8ce8a72910751cc4414d61a33621ea6a3c387013e2f72674c52b19d1024e0308093009132ce3be8c1c9943007c00e878e992f14ac2fe8d3898bf00740de8b6c96b3205c5ac43258e260c92615cef723be4c9a5efc27b1d412f3e32085fd0b1247948218a23143a289c4cf89ab1742272c6198f7918723c846c44b5f8a1a2d7a5c4caa523be2b825afd0e90fad286e3918fae90a309dc1698f3710a117fe2ff817182e219fa01ac84b0069185630a89c692db0b4c4a589ab06ca43d415b94d10ad5214613b836705a63c623dbc2e71841182e2de872710790b6e00786590cae1a3c42182eb115e18d499482db0062182c5758af9162e2c8c54f8b21291214ac3af94c7146228bc4d58a1f211e215c5288311030e0f3412683c68c17210c3058757a61a2bda305c6ed06e209fc5c49329268614ac3ab852b27c2) (ReplayFast.packedGroup 6 0x1ee462f83e1080210140188707002a008c0ec8c1f05c2528c69d8b7d18fa0294a94c16317b934ee04c8d3a82f702640bd8d3b80d6037a5becd3b08021712082c09f020a2f74024918d00ca2df2a6dc83520f322ac5344fa39e5a31740dd82a1001a3e8c32b803108721eec34895289f4702847d1857ea0cb3a2c611802d24f931861738f0d107e027463084f7071641927a7d12129b641e262dca23136e29e415788251c9221ec72185ed0a66175c2ea80e92bfa205c40a8abf158e3d3caff83112236216c2078c5aabff0abc4128e4910fe0d7c43d8793061e2124aa9925d24be0954ac755fd90aa21642568111254d51ee61c836728f628c2afdca9b0c762a624b3c967174225ac4a588251c920a5c8fd55e98b0215f40b095e8abf357b493e55ef8b424bfcaf78e8aabef2a0c5628a9b06ce329aafac5e7221157ce40e8294abe33bd47d54e8b8b423a2c5b855ef8b4257a4af6c02d02c257ae61192beabd349f4053855b0012189420952ff8aba4bfc02180092a0b2dc4a828580a50f0214415859121591d8e2dd92868ec31d843b155e780b216642a543b59a320ed441f55e58b6652d2af1c1bd0045312644f824f189221bc41b8225076e09baaf0c00b17df068c77145ef915a2fba0b8c5ef02e1577e5748b030bd22c32aeecda916162c542f48af0abb7499c56b8599149911be2378014abb3414435f876cabaf0fcc13d876d0d8226ca120c329048157560258a1290db40bc037886d204610242b055cf819a19c46448a12ab9b206c60a54cb902a458a921ca97155a4c045604f4d9e9a532a79dc5e519020404921497f89e21282216c8c312fe14ac79d856b1b12000c216447d8866100423e4c1d80462f5c60e53b5ab964ed42a455cb8a5a14ac57955c996122c4c8568afca76b36a42f48b0a866327648ac81af0362287c3598d8119724ed41458331136623640e680b48e371c6c370529d80e20b8460f82a9054e1b7409a8560924f0bac7374923802a14d603882ed0b764a74073424f8c7e1b84017824f0a6a1fca31fc6e11c5e1ff429ac4711d9d10960e78923124e22e401485350c7e10942b5551f9c923104a8f411992960462ae3caaf23662a02ae2ca8f236629d2ae1caaf0c762ac2ae0c65f0aea4f5a999c6b30e9a4ccc66f55bf95222b1c521827f2b394fbe35993eeab73458c5118a6f14d629844ed910aab6f212c52e55b5837a1b8a39bc13b021a1cdaad8c74b2b6239aa837c76520dd56c60dd86e2989f313c15a55ad8d662b1aad5c5871b4a3bdaad4c89b14e1568e0ea8cd5105e0b1a159c36105a60acaad0d32915e22bbc574954f15a21c54940559d95822b2c415959d2091567e57a8a9b16222b145268b0d105609fc23c881b2b3b1acc810509795c62aac54a80111c6a20ac84b559b92e215baac8c0591f714cf63bf87f6a22b1c5c3814f899f124cf488a558f834e076284acae7157e29f47d58a46a0c7418c50f8ba30a563a2442f83ef1182236447b9095056e4124044805c843f087c100558584c61d4c3e95307a60e2b2aabec175148955de0628a4696732b9c59c8b0ca60f2af48858ac6a0d309fc82e46438c8641a25afc75116bd47d68fa9306aaeb1c6432b523da47a2af2ab9c82d25994fb655293ed17b50d6e1e283cb06762dd4117812d06b555c655591a515e1541e13f9506aab71acc6764c579056252c4d582b518ae3f12a83c82b1b1d3c5e879850d1e2e0c9421095070d05553e99b8aeea1db2c3c5738ad721da2bd2aa2cae719b62bd2a9aca732a671d7c538529b9ee24a6a5b3cb1d0dae2c8a059c0b3158d2d965b28b66818b05d416b80c49b2b365455a44af896a12bc33e552f964e1acc58e552b8492437a797c1bd1e5d54a676787f6aa47005406f551183721b8aa83c16d21d13656543831f16452d3e2788d950dc232845a755018db201caa7fd47714e552bea578ab08937126c01854f990562992a7bc07310861e22a77c3e50e053f567ea87d0a9cf110c38154c99652532456654e38fa23f5453454c5a98a296216fc32905bd537e0c6812b025e156aa6ec75f15394a1e031855c965b16ec898806f05da4a1c2dd82ed165a01cc41d54d1a40228ea2b4ca23143e26ac2b48e6ca99b205457b54c994aa2a8c5898afd15722fae5f59200a98b448452e54c3913229a2059cb0d149e2a7455980b315ed2e4e3938b929f7320647dc54c18886195aa5bcb6b1db206fc0108410a96b228441a54b388ce38d440b8acf29632bfca4ac47914ad488e007922300e54b5696a8a12a91f205c90e548d955a2aac9bc8a8f211e29027f4cfe9157d1a3641b868d1075522e3a586e1277d52261768a0ca903528c0c6547f915a0a6a8b0d161153951ee4a58ca69da33b4441b5475990600c2691cd2310f551c656783671549519e54b8a210ad5513e27b84fb0e05488e2669222a78f21643af93c6a88b0f8476c4691849e092c382468b8d161a4441a425584a2095438253d5a7aa2bbaa1fc441244d32a66548ae2a7f745649fd4e33803e38caa1ec2ef141950d63598797267d50be32b8bff16c61c12a13c25b0f894cfe39e933f10f950965718ae7157e30f454a541d87ca0032a09c4372455126e21e849aa807525c52c509f96222bec593934d213e2a82a00cad315ae2b7c6678adc920b241452653fda7da560a64bcae9192e)) (q (ReplayFast.packedGroup 6 0x141c11d84f30c6a179473c44f39bb635845188a2f120e26ac50f8fe9233a2a54abb8ae28477466c552927b26b62bfca9d91e7120506467b695711bb214fa0c7cc3b1b422daa07dc71d1716041488a80a103763cb43bd919b0fb620d43b78707034e071c3c981270efa002c4bf874b0dca0fa427182ed05c20b445b68a6901f6376c2c381bb27d215541558f6d0a7e21341888a31145e28dc64089ab143e233431a8a7310ae200c2b58a491582182455641058836063c4558104831f1c7405081bb0dca320c0058b8b106a11945b58c3b25a6110c0bdc7b925cd041605081bb1e5a1df43bd874b0e3a138c17682e105a22db49f48c8300162e2c44388310fb6497c0e381a7020a393c0388d8a820b4fa408280710ab5041637283e916d64acc53480fba64e376c082884b1eda03ecaee8e7b00964b941af887f146228d44cf89071356272c2a394671fd255dc3094105a64e376cab881051caa05ec73b94b315222a9489e8a3e82f7376c4a4894b143e28c48ce935b1c91028638e80a1001213cc4558b91031e307c17081911dae497c87d843f07c210f40eb85c5002a1b84018817b0f15064627988ab01421f6c5be418f814208ec21f80a104760f84279871d0dc21f6c92f81d90056071c3c5874b0dca227c20d8d03172222ac4438b8b03223f3c16882ed053a0a840c78d471096371c6be8a729b8f41e42794d7daae217f48ce84670202288a6a3cef71bb618a409b80e91a8e2bfc5718af515822a5c5798817231108ee38e823a832313cc455871d0142340c5c885c500122e2c370878b0fb601ac92f81d9005602bc0c84d2bab9637b2681c43304752e4627980a10e3a317c3b3840700461b8459f8071106221e62af8f71054d13ce050871d1716409441a8837189631ec11d858708360f84219843d0dca1b84150877b0f1613cc2d9855f1a563b3c2f38c6b25ce1e4c8cd8ddb1cf621ec5188a351356272c309856b0ae214cc606461394922bd46818ac089e7028438e9025047620dc1f086e50dc21e2c3bd874b053a0a8450d843d07ca10cc20d88350b0e31ec6258c5f1716171443c87050f761f74018817d09e6376c3c98b911af913ce30984f29afb213454c8b0b15ca2b0c07d888d102e0d9c6be813697231e4c2e3884d01f6371c09b835f0bce37ec3248533172137ee57f8ae312b2572ca54487981421c74812823b0866312c41a8c7b0b8a20dc1f086e50dc21e2c3bd874b053a0a8420d82d10b0e2e2c0e381d918d61a5c35181371bb603a443c884b14ca351e53386490a6615ac4d489b1135626bc4a88a310bae34ec6a38a950be62a926a3c36718720aec4468f289a772b3c2f98abe90f31d0c43c495995fe223456048799bb631dc52d810112b228c429f8e4910f2297473b8de1129e25c469d856f010a290c18c8a569a77200c2958abf26022bc263bcaff15c6205c92141019bb6252c4d58ef314822aa455693791b9d028638e80a10202409441a823b1a7616dc2de84651daa31da69dd2d3088631ac0ec860498ef1c740068101204a08ec20d883705a220d42c38c4b0142317c5c585c51966008c0328465086e11ac37286e1053a1d2c635803125ce03e43c9919b1bb63e8c03d815f02a637ec09b85e708ce0eac518894b1dd604145584c6b8d2231aa11dcc772229064617694892902548a082caad1556386455d41019156227c44380a10e3a003462f8b8b020200b40158105003e03e47d1809300f6057c0b0809f03b2376c38287070f261ecc3ed958b088608043708c1325ca1194ab8884d29b63f3c64082d10bce119c1d58a31129626ac7758f7915590416080802b005a227c050871d001a317c3c580230dc2102c25f84431e461c1c0ec8d47020a2132080c0a10e3a317c5c58127032204043c580230dc2102c9fc8dc9005e09ba0c8c7050c0a1eec0184127a22a1ee4aba41018e3a0034032801f113e0284380812705c20bb40ec80ad005e095402480ff0202127c426876f0e91049e3808065003e227c38e8c5f171611a4153911b024e4a240248191242e318c056825725790646221901d005e13c42f2826f109a1dbc6e440a18e3a003462e81910142195c018942f23d610e434882551a761d2c3bd878b0ede1df4032897f130a2d4c443823b106215e41538127009108ee38e898500ca10e445381c7241e2e2c7e782d123ae01ec80b857b25ca213498c8f3b0bce119c11d8acf158a2a9c55f8eeb1fa6467211dc82506ce0aec4a4894b143e08ec5588aab233a2aea11dd30915c2295c58a926704754c2618c885a88cf2a6c5488aa508ce28fc2278a8ea5cb0cfc18751d7809215fc0808666930b22ac4c24d3b8fee1fd44558ece81431c7462e8c5f171600ac050826f1a7615d47d18f971d9e4b920c8c71d001a2e2c38287070f261eec7ae80a1170a15d47d1878b0dc206441f491d69f4703e4a1445758cba169c2bf41918e3a1b8421c8c5d241e317c5c58ecf269e227c0c88fa31f9d064605085a1106215d4208801f032205940818304a3af0284907835f07120e2c0b1815b108a212c2bf80490b0e169c8cd95dd2612475c5738b151602209429694a9a2d221f28ebc04b104a21f45188a35133e272c2a38abf15ca291c0ba91d6a613577454a8a99154a57ec2969169110134ee050870103b254a49844b7d8f661c7437094a90f76) (ReplayFast.packedGroup 6 0xbe461c8f4914621ecc4a58c4e8f2305d46998a99112640d42f48d40891f39ec9938b91147e29045268a43148e293c5248a4b04fe224c61e881b208a28c43598c570f66294a0c8c71d171602840558ce5020a52246ed93292ae207940c88a411486292452b8641121107960558a688323466c9948b91032255c43208c09146228bc4d58a1f291a3fa484793ec8323466c57f94d315822ab46de844e820b02ac050871d171604141768c4b196a221c0bd8ef71bb629a49948b910c8230245188a2f1356287c2b5841b1e46296caae952f05f22aea0bdd3291dee2bfc57b94d315c62b4c6bd9520820b02ac050871d1716171484594db1f9e4ca48cd82d1020a2bfca698a491582113c5564105a3364ca477b8b91192e041420d8f2314b619046048a311356523411f86b303c90416ab8919b1dee2e446ed81018c8230245c68fc481571c745c588ab120226148128835106e161c2d982d1020a002c63c841b1bb602ac42288431722196484b8a6714ca31e420d864902ca26ac51888850f261c140e3810082cb19247e24101936225442b48a5a81571c744c288ab204a04140058ddb18f2106c41b82d1106a16cc2de8587120202845c580ab0f661c140e381d90d221fd43a588471092196484b8a7302022a4454b8a99151e1924a4741018cb22e4453990971bb604042b48a5d1446253c4b8816515ee2b044ac94ca82cb1d0c2b7916b181902ae050871d115620d42d99329020a002c41b82d10b7a40944c28901171605944258b9114b602ac9bc82c102f6064455f8aed15d238d44468fd3197106469bc8b911bb6064429587dd0f262bdc9db8afa82f72df49af40ab8e3a22ac41a85b317164094082800b18f2106c0b2884b1202161c4c29097014216f45398b910712376c994843d07ca0024055883705a206443c987bb02f600c448180e91692123a0c8cb9118f2106c38281c703b2040452e869114461f745be87f5111a1d2c42b4165814222ac38e8901130a409441a85bd0b6604140058c7908360594004866d1716296c0c887930e0a07643488e1b0fea1e44815822f2a4d06462c3865914e6376c9948190844f17cc5334165820a1c744559025001631e421e841b1202261400480ab106e0b4441a85b30b7a161c33680a117160a7415081c1044e08b43fa87fd0f261eec3d9868b0d2e1a8c018886f02ca212c53986592652376c2c38a5b032332040c88c75158e293c56c8b030c920d9c5c78dce99032afc1b3877c8323299c2f9819115a62af456e86491cbd06461fa930f133630bc51d8dcf14c905eea97817b153a1acc550417b9e92203c0c8817b111a21f4518894b2b1242d43598a4e832352ec1b395ac82f7290cace8ac682cb4ca46ed838917220594074817b101a54bc84b8c8114b629740c887dd145e223429f4c81a6522d265be8a5c82f72e440bd8b49190232a6548912b154932069948a5d0fba2df452b8aff0a56084a5bec3190fb92d262478a5a82f72afc5788a9515560c6424741058e3a22ac41a85bd130a2e2c0bd8105239e1c7445590251716261441a85bd18f205ee22192d3005e05ea082c71d115640940828c788efb376c54a8ae300222b9485b8b8d0ef91f76560852b2b7d196669595cb15c507965c88ddb14be09fc409891312a228c42b481c70e121e4c29f81e512b1123e9948ddb03222524517853f12b21f7471a8de104fe14ac9d241e5911a52520c8ca1f12ae37845be41058e3a3c8c455883705a220d42d99025130a24040508b8b000e02ac38187070f261ee48f581c7034e04140c8932903ca19644258389091e0aac18893cd12fe240c0748b4917233954a534b499bb62d245c88a91154a48845474b918ad2252450f89572abe2df65598abb156e1f7465c4b499bb618242b489491296255c5188de10fba14fa481c6590bca1a6c0b247dd954e223455d46099cd62a922b4ce77289a0aea247c50700ea04ac0b241e581421c7445588350b662e2c4808837000e06449948985204a376c16885bd0b0e21340f2804b0a0e01d4972835f091e188c3be8a31133e252c30485688efb21f4442864912b1188e5818b0b0eaa2c1a304d5cb0a9615242dc95b10be60aec279cc0d15e5123e9948ddb14ce123c4428a31133e252c27985690c0342242a585b995c20fd458e4569952a004415d44f39022572c654448f8c922bfc571895906b317cc6b3423b87ea2d220f2c2ab1eda0cf40f2419183220aac1a7902303cb14749a74191853e063e03a813310dd04163c9871d115620dc16888350b6616f42c39025130a24040508b8b0fba04144228bf10c4605f435586351bb6297472a88851462252c7798a5a820b1d2c00393292056549c188822f06b2212c082895914e622345218a9115862afc2f986490ad22172082cddb265229cc42b8a23144a28744cf89f3174221f443d80fb0c92041457b8ae315a60fd498741058be617242dc40fb95320d9c56140a18e3a028400581bb1e5a041488a87db106a03ec2de85b316d503ee08291150e3a028427182e1001606ec79687db031e376c41a85870ef61dbc09381390f261df44bf8b6d02161d2c17682d127d21b945c5919b14d203ec0c8855505563db442683110a7e171c5178a1f13de29bc539885b10ae1804400873d0e7e0f5c26e848f1322006c0f288c28323466c6ed81910096))) (q (q (ReplayFast.packedGroup 6 0x340c3c98cb98b423a9c65c4d038e0a1c0c0ea941c99730eac51789ef14de52b45394c79a78646345ee4b65818a0b8465a80ab14ce29a42f68a7292ff2bd457f85ed15e5198606282e10142024c50a871d183e16848cc80a923920b2c3dc81d5001a10f43814093818a0b8465a871d015602845c586612bba212c1708c1f12fe03341658bdd0126075c0ad838c92ff522460f85af05c20aa4af08a128127307c2d7952d291257744259329204a221c2c382e10bce0b2c5ee81d703aa0d7c6dd838d14261794049804b108e121400683e50e061e4c4bf8b1515e20b042dc8c0916a2152a4bfd34d26524cb45b2955c8cc302ac06282e1196a5774425871d183e02845c5897f18f215dc3308f63059525fe38e80ab0bce03141708cb52bba212c5c583050142179442384f119720b2c0ea92d5001225fc010935499730b84050871d190251d40ea815f0ce13206509804325a931e617086651b7619c45ee81d52b66002471f485390a630f23c1d35b10a630e2062c5e719021e0c0628a7283cb2e848c340c58bce32046bd81e51f9e0bb438e8b8b01561e0c8cd85ed1b8e376c0628e7b15322bcc5258ac301f621fc2c888539462252c4d58d2a818b179c6408d7b03ca17b46e38c791bb63f3c88982ed17fa1c745c580ab0f06466c050855b0ab2012c1ff8409108e25fc4258b911906106c65c80c501d2179431a88530cde16447248d03146232a44d58e6c8cdf466c521866f1481214e8cd8ac1155a19be18c8d02818b32e45c88ddb2336214c60486411462340c4d580c51952290c2c88e6c818b214c3208d030cde031418c8a4090a7205457d87552485031660486411462340c48380c5195119be40a866f1a06214c18c92430b22290265cca4f15ee16440594c838e061f942404c7983ca3f3c176871d171637642ad8559190601a463c800c9907156c0258fcf05da0b443c180ab01421c745c5800b19063b8c0e3884b1972293c56c8af70b2602ca65ccddb2336156487384130042131413787f70f261ecc4258b910a7e28c4517894b143e15a45378ca91971376654c8af314962b0c2c88d469b8f179c6408d7b03ca17b47e782ed0e3a028463d8d8b221201a4038800d2202387462e947514ce212c330937e9af71c745c580ab190229a46bd8a5e9afb28c44a58eea9af7296c2d085bb0b0e29946a3cc3d0c8228c46a0c94b135628ec695ce0f2169340e40a950f1f3131e61f08c78990f17b4533478381421c745c58cb52116227c2db8781069e0a7c4339023269e13142af4781913e21bc3c18bf10f0201c42af90d50016104a640c1e50296210c5318c578bd2299a5abd59f15610416082814b211616ac2c380a110861c7490780ab1716297c5348c57147e291c5278a4b148a461c40d852d16ad315e0ba8c5726ba2a543ee8ae498af224c304ca6702ea182440d87dd1539182629681750c7619fc4e389c3133e2e842a291872aa20fd4549414b8e3a041490780ab1716466c0f2814b2bba2df438e8b8b14be02acaee80a126521c749078609147e293c52588250c76462490d87551482212452946098e3a483c6de80ab2bba0284994844f02ea315c54a95fb151e165c33f89c5143e2154424860898af05d438e8c5715d22b9431d9187231228d43aa89cb15da19fc791843924cd315e0ba8597189e461c5334c4f946a272c33f8c378c76299a5beca57159e2a945788b0b02ea165c3eec63b1a82461a0a5c1e50e3a2e2c055919b01424ca4082920f10961f74423814b144653fa0a5ca7314ba4ca44a5856314be2e448cd8dbd06322f6c233844f190e2874412827f1dd62e844aa921b0296153c7ac47dd8e3a2e2c42581e50156466c0508105241e53cc53985fd0fba2afc4b48319143e217e423930c8fbb17f48018a4689b72b9c59c95db0a89041605580a10e3a2e2c082884b1cf62114994919b2bba1f7426d8af5158a293454d8ae729b6522461c85871672492451844db8fba041442580a1108a02acaee871d1716466c99486591cf6217c26d8af715c6292454b948918723bdc5698b579e3628c226dc71d17160284082884b015639ec422919b0fba217c9948ddb16fa2a5454e8aa5147e2a642c4948916ae2a4c60489b907ea3bec123836b09b642ac470899f1f8e288c9064b7d8156577405093290cb20a2461e8367146228bc51b899f129623345ab9327148e293c52b8dbd19c6418c2a44b57946a272c5178a1f146226ac4cf80ab2bba028499486590e3a0bb4a448ef7002a15b42b5867f00f6106c0b38f2301be012c533860115e22d265748d8115d9217e1448acf14862b1c5488abf15822b0ca448abd07ea42ac4cd899f1742316a3eec1051096028442280ab2bba1c745c5919b0cb239ec14480b103ca06445678a9115822b0c7f4848f935628c462d419181624c9c8cd8ddb02ea19fc4e18ba1032230dc54b419182ea02c4993919b0cfe270c5d089c5143e271c4cf8c971a722a5455288ff1d12217c8588c08820b02ac050871d171633940829489264e06444218cb51cf60b4424787dd15ea240e5628a9b1a662ac23eec48f1cf64c9c5c889090fba2d244818ac710362afa5a4caf710362b8a484caad15562a3c5538aaf112617a469c47dda64e1f745488ac12b7e09fc791841b16ad1f7673d87dd120734cc3c88a948fbb376c54b8c2d04fe) (ReplayFast.packedGroup 6 0x3f3c2d58a630b0e04145308a6b260a327c6a9804b0f26284c0ea870482f702ac6f980be822b02fc059871d106e221c65a8fcf012602ac050884b1cf6483c2d58849022a2c540bd8ae6822b4ca408a819110aa288c4ed899f0c762b9456a8b0314962c1c64f83f50d66012c36a81ab0551064631d8b0a822b18ec31140bf814232d405993290e3a20dc4438fcf0b0e024c0558b8b022a02fc5738abf15e22b8c9078a4702ea19fc4e28a1f17b62d244248aaa817f04540508cb501664ca438e8837110e3f3c2c3809301562e2c0c880bf158a2c3457a8c7318e205eca7d8ab11446486c4cf930482f71c7490780ab01422c3465a80b3265220dc4438093109621245808b110a5a360460784da817f1c745c580a10156024c7e78cb5106e221c059811503224ca42c380bf1746267c4e28a230cfe19f48dd84b302f65484907936b14bd05ee38e8b8b014202ac0498fcf196a20dc44380b3022a0644994899f1446216410d899b12de2e84425817b241e212431182c10a5a17542458d810e622b1c85888808583561c565417b933e288c57b928310922bea05fc71d1716028405580931f9e32d441b8887016604540c893290b0e02fc57b817b10964c3c9da83f500962b4c153948906223474309417b95824ca455695212436289c40489cb02f6522430940bf8e3a2e2c05080ab01263f3c65a8837110e02cc08a81912652161c90785ab017e151c160804b08ae28ba05fd329017e212c2dc83f5158e293c2478b028b732af45228ad5091f05d4844867f0096271422bc8c5054d02fe994845707ea2af452280bf2809115e5638a4f017e070a160d20f106e221c2a28547101214b4025887f06be0b047248bdd0ce228b464492d48583212c15382a901f60cf466a81c083234ca42c38b15159e2c7457f920f0b56295c57085b902ea19fc4e389c3133e2e8498285451f6e14b455d884b161504560508cb501664ca438e8837110e3f3c2c3809301562e2c2b181912912045458a8acf15e22c741608ae10b72208c6db899b13422e8c5d08c2f12de23244e28fb71f8a19f455d841b08ae212c7918b0b2a5e2c9c43d85d50e621b3208ac71d1716028405580931f9e161c41b8887016632d4994819114d202c42b186e91046123c5118a1d144e267c4d58ba113963d5c4dc8c09048e0d7c08a94252b9e2f7208acebb0cfe208c7e290ab19b6114408a842d06ce3e82247c8230e3a2e2c05080ab01263f3c2c38837110e02cc65a932903225224534848f28ee3c8c20d85ff2a2a070c90d8abf1f8a0fd48e889a88bff158c5598aa915564de41fa8c311b6d123e38e8837110e024c0508cb501664ca442c8311171602ac7e78587032229a4153804b019a21245a488230ac6336c6748f191336106c1af8ba117ba19ba0c8c563014232d405993290e3a20dc4438fcf0b0e024c0558b8b091e19840c88ac51536208c90d8ab119aa17fc511899f2baa55122ffc0ab01422c3438e8837110e024c6c088491621064638e8b8b014202ac0498cb51f9e161c41b88870166123c3309329051206445218ac715222afc41187830cfe17fc7768a23146246ec42c8f330ed24a9a0c8c71d171602840558093196a3f3c2c38837110e02cc2478563142228840c88a3e94231c745c580a10156024c65a8fcf0b0e20dc44380b3091e1984508867f02ea291c64b8cd583aa47b41634c97904632045098bdd00960d7c78c4a118166028465a93290e3a20dc44380930f07270c5d089c5143e2164604831106be0a943388bdd03463202330d32914ae2c545678aa515e205d4411867f138e267c4d58cdb1f8a012c20d82a9054e3354508448f8ac64ca41578c97091e295c3c18ace891f20ac1578563051229a43308fe9091e2b0c4d58cb9909628c4724466190560abc3308853245230f44cf8a47145e42ac29586c716b119a63348a5698f3200c40a856d149e021454e4a159046472a059c0ab14d23f3c2d08a650e3a2e2c52f871d05122e2c05580931f9e32d441b8887233216840598a151cf6161c63c92110cfd31e641189c7138626ac5d0887f06be2f7403d90b714cd28565348e7b0b0e299c50a8ac1152e184c5b2cc01230d28566ed8e7b0a66123c33089ab0ad6106c3378a35139619fc0ba8d47147d19be6ed8d610f261c0a330c9c7146219fc61e8175147d123e2998acf14862a4424789a681fb376c73d85871c9228c45178a35129626ac50f89cb0c260314533867f0a6615ac20d8f2301fa2b3c563881528ed03f65c88ddb1cf605d4539866f149d03165628a9b149a11e455840b39f9e466438e8837110e32d404980ab01422e2c06280fd0f261ee43dd87b30cc2002c05980308cd32b3c3c18aa4816728542d085871426012c2a9884b18f22e440598ddb10fa28bc50f8a731b0229ba330ca0f0b42285441b88870b0e003477181d52bc20aa44258ddb14e60a940258b9101660c4440a919e81fb28542d08a0f01fa1c143819493203a110c152802d0552212c87085530bc903f62d0800b0e061c141f0843d0cc219a450a95650aa6212c07e85e48cc328542d0802b03b231e42a99564818b3f3c2d08a0f0e3a0314a7784f129cd03160508fcf0e3a32d40558b8b0f661e4c242884b1971024e05580a10e3a2e2c2f380c5183e0b8465a80932332168450a866116ca212c4238c79090a)) (q (ReplayFast.packedGroup 6 0xc2402a85eb0ba21d143a086bf0d821d4c07740558baa19fc09e848d02ee1d4c48b80550e7d1026421884510822ab457d8af3189a221c44f88a110c62bf473d8af522621e5c840865915c628bc51a85e9135e27bc4e58c8f19fe2da4569921715ed0db62ac855b081201c4011408184fe1f443e985031c220db40408b329f47071c67c409798ba15f42bf8097013651d497b4f638c76389405dcf1b01753ac61408283117a12347584f5986a6104a79dcfeb1fe13cce67790b68313528c0c44f2983460762793d0af171a42da39ac5ed101a200450f89af23761cd42ea4f1b90f6091c43f4f198e3a00ea76ec2e906920f1a76ac50d112a17b49404ecf8a66457274ec29f0f0111d632484749d130bac73ec8af107939e63938a0b081a2e4c88984830d3a3eca739c5a7296939ae52f8e65a6ee298a72fc8a10fc239926cecaf7158e36745594e5585d62ec2727c4cd0ab1386e017838e9c1f0fd45224e0b94a62c1c5508d398b2214cc69c4c3194a22be45758a9f18622c3a703c35f110137ee2f48a629bdb267467f4dd9a68634b457c4d639ac633fa6e3c5a108721c846b68dab9ce649526bdc81b0bd23c446b1c99d1b4535861758a5e9a8f2a848858a9c8c472aa45698a4515a2188c5494d2b912a20543af8e009a3b05d42cd86849a07483c2d787a5013a11bc2c14cf38c763eda675cad90e9a2b7266dce0b15d1335683788ba993f370c4374c9784f214cc079807f009a404446f89429907211ca7b4c73904642dc3248e9c98e314cc3248d50986302148c18f788a2f190428b4b7d8a5a33cc8c34b5399de46aa5a4c5b70bdd090640c836705a609dc1204b3b8c9233ea55dd19b162a57745be4a118aba132c6c546698cda2bfc52b8591233619a22d2c5a50872160a4fac1350c61241e21c87030e0e2cec12c8ff491ef36ac55d827f154902fe5a980bf25cd231604d8097248d195e2bd81610cad1f763ee8a6a9183015c2a447dd8bd2206c2968d0d1ea6499c3ee8f5314c122fe1758671177a07546404853a20621ea3eec3f50a8a2e8c4e2888f020b18ec67f40938166024c170810481fb1684176853500de03f407180e71146414a3d2c2ed1a3220fc0aa94808f0710e46848fc109de4f5a3b6ced70cdf49e4383466194ca364451d858d14c5188e2c68d328b731a94356812f0311046e30e8e2d21de21ba01cc48b0f4a1cf2001ca1f174614b484688550a8a086c08d84b711aa230400d88f712ee27d4311800300ba0a342dc95d91365000e001803920ba0fea311cba30a5a151425b89af07ea0fac3b685b900ba00e401b89b30e6a424a2dccba30a8a12dc61995d7116d15a66c5855d081e18ba290cedd146912ce3cc88950e26163c08a8641101a35420a5d5011a2d04568ab91d281fb16ec29a8b2d1d8a44c4265862e817f1484010826e80d3213c05982ed05c2024c050871d1716052c05f80fd022a12cc0348af7158e293c54e85178b22214a08ac2ed05a21ba431a863b0c8235b47ed8af31492113c4258aac80d303f405982e105da024c38e8b8b0966376c0348a91147e2a5c0ba85910cfe27144e18a1f174236042dc406981660b842598ddb01fa213c0a580bf0b6e444c17682d1012602ac38e8b8b0a2e21646c083110b7228c451a89071296272c31187b30e0a071c0348b910ad101a62db8bfd0166444c17682e105a202ac050871d171601a408a462385822bec6758a5280d3001c034884b0aba156c86a84cb0bff007431741158e0a320c21994930556012c42481148b73392442495488a2f288c50e8a2713562e844e58c3914862b042c890cf1c0e39b2259c0b305c2213c0a580bf22260bb40558d091ada10e45cb91010a2e0584a2485df0ccd03f605982e1109e052c05f85b70e3a536a05fc0ab14d21c745c580a1012602cc17080bf10960bb405580fc86870c4469140fd909212cc1a18a43149628fc07e8a52868716e454895fb152639ac0ba859b068516e62598a670c7616e48c38a5e8b7328bc51a8a1f139636041608d6315b912ce5638a4f15b22c0c54e81750b361f7208acafb14a61644aa140fd8eaa462205fc0b305c2213c0a582ed05a202ac38e8b8b017e29a408a80fd14b9045604980a10e3a2e2c423947681fb2e4450e8a29143e2e844668c09117e03f45248f83177e28fa07ecb91109e39f4a898a910b422efa05fc0b305c21c745c58b91109e0bb416880930156028405f80fd022a53ec5588a9b08af287c0bdc27f177d045608a8a431496290451f863b104a486a08ac17b0b36045431d8ac3089e2aba0bdcabd089e2aa208ac115143a289c5d089cb1c9219fc412817515210456427885928ee32a43d988250e0a39240e38a31146a252c4e58ef30cfe05d455340fd9722213c73d8ddb1c9228c45178a37143e233442c947729365454a898ca90f66164c0428caa817f02cc170814b05da024c05580a10e3a2e2c2d080fc816702ac38e8b8b196a02fc08a8a69016639ec0c8920f0c76292c5618457155d02ce65a8a730e3a2e2c52f811514ba32d438e80a10156024c7e780b3017e29a43228647106e221c994817b241e16ac53185c70b0e2f6c1b18319144628744cf8ba112aa115c5278a4507ea4c142a285471aa62044298848f86063c9c1804457814232d405993290e3a20dc443809317b628745d08a23133e) (ReplayFast.packedGroup 6 0x15653282e9264e211461387cb10061ffc17583491146210c4208e7b00aa3dd45268a9b15620dc45c789a680ab39ec1c99327184e1f2c5318817103e200c3ff888f199a28c45178a351356255c4d789ef13963de48e8948d0bf6303420d85e91f4a452433f850502ce0f1c8878ed728e601545508753066901564478803134e08fc64780548c47200c3ff8a4d018a2a6c4a780852b3515be52e8a5f14ce18dc6c842e994ca22844208845184e1f2c40188010c461c3438c87270ade19241748b371072161c2e091d913d6449403d918329e25434a3e842308e927ae4508b371072170431182e90ade192439387191082211461387cb100627aa59bc62305d215bc32487270e3221044228c270f96200c17082ed13d735943308a5e85d31c9c45082eb06920a9436d82e910dd15be4208c270f96188c38c94730e4e210c4228a6310061ffc5578ad5160e2c142c58423166e27ac4f48971146615bc4808ac3069254dc97284f2920322446a94623914221044218845184e20143ff8901204a52d45e388370b7a2e4416885870c4619245618aaf160e13cc54c8891210233dc65d4623908a309c40187ff1ac22244311887f1462252c4d58c2710061ffc6a8808b0ad6106c76b87070eda0964794800b16d531ee17592ba98bf516c56691511f6d309e5388c2725b131261a48bf10fd636fc1534c27984e181e3038a62984f093c69e48a58e463cb438d8bfd219211c4232863f0fe61c1c1128d03037d188600e862a86a7188444f8723106a1dec371884510de0d4c65a8c488c43227c3918837106a1dec370829b1cbe3b4431f8c7b076e31fc43742e9869218846e181bd184e1b9c15282e92025093e3bd91bd113e1c8c41a8c5f114a18fc127826e866b22ec7c788dd12c2201419a830301e24b9a3a9c8010ea6079c39f52e7900a235446e8ed311c225840f5833506014b9645482dd054a1b6c64fc1bd193d22964528dc3269e21bc28e9022a28f019400647878f0e56d2231c4632639397e38e877b0dc6227c14d8b8b228e261486487bb1e521a3a65ac71d0ef61b8c3708503113e43244c280ab196a0bc434781d5296e06fc1f0822b044a44544378e5f0ff94b6e31f824f0dc6089413752d59db220dc1788f410eda52dc21e93f8a5670bb42e08468a5370d7c45f949ca5131fac1e65283a20605d42e486828a4b28ac66f447d88fa10cc29284ef1dad3ba63b78ee8a4f70f1c8e9c3cd049a09c260ec7271839437e86f874892b720043ff91d319ea43922eec80510060c0c2ee899312b549e63ff8801267d301e22192d3180d4926acd89149c8316dc7205247907620e439488b2a4871fcc3fa851907c654ac3a4468f8c0a1c1c77193f90d1d340e005800729261bf43714c1985ce20fc8e28c191a0548a645095989da31c647688b94a42305540a982ce992b325442a479b8b7a22ca26bc70f0f36135c3e84cd592d6288c8dc917b19a947ae52a8aa315fa479e042858d1e4d386e0168e1aa0432a0453c8a7514fe29f432485f3245139de13f90211ced476e4458b009d2f3a5c61c51d7abb63684993516f865245ba8e8c56b0ade18dc60651cf80da04d42ad51cb8b760bb403780e29dfb1104a2792be9c070bbc5d8498b805a00bc1c643f79dfa42620cec6b107de0fdc4f3852d1042378c3cc89b5122621ec0ce8a2f135e27bc0cc85d5007e137445e892d131612443a68e0316d2323c5b74d63962e206c6b151838ac64d0c2b69473171d455e4e389c5133e287c30091db211944ae56f8ae115b2053456d511b9a0a28f2147c81f13b6267c4898b7b051e15326b1cb2115b6358c58b508f95be368c58d4f218f3243924c6cf210cfa03d426a898ca0c32b0453c8a912076290a5aaca8315ea29346738b55211d34be5688ae515ce2b8c32c8ef720c234bc64c4a03940619f2881c89b0a1a3472880c9cb1e2143ee445863b247143be30c800ea1c304a401150d58b66400c2ad8ecd00cd340613b8d00a19b09440ed50ab9356267c32c8ef721da4ed4a6b509795ce2b94aa7914a9e8b1b843a582e109c6353c8928c1f204a221c054800d0b4e16842bc800f07ce21842428a6914c629cc7a28a66a12745ac607cc0f21113d1631d852d102e422a6a7c2e1224a00ac0af8d4e892716bc41985a123b21c64007882d264a47047a29125001a06f436e857907ce37ac2498671258e0f2a6f5d4a30315124e1be8f6b0702127424990dd109a408c6f55091902e14b42cc90890a8a0fc402b804f2121422e2f68c951c013c1642380510e911aee35d8f04a0f300c40e981fd0f7e0972831c1d31cce1c1282ec43f20a715f432d8656a02300840fb911b061d195e2c086570af9400e93b92da9fd700c47edc65d0afe054c3534fc78ab64a6c8664be18dc61b840de8be09c2301c430f855a845b08b40e04ccb8c762b9a48bcb0d0c762c0a3fbcb2916122bbc84485f319951f162f98af28ee355ec5ff47458e0a18143e2474191462f1a2f5cc2f174242bc606856e897b1ecc01087710fee12f42f546c39de63f4c8b145eb90921d247b78f928a07170484344b58f761ee401841a18c922c2a0bbc4b506060c0408981a11d42001445e8c9911b2079c361413d8be22352045cab515922a7c23c8a5080ab208c8618a35139619242998a2f135e3e944f789570f2e09fc1b8808b0112)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c31f89850b66170434b93430086196498f886f00120c445da80a9059e2e449098471052624ec4a18ba112aa23bc46593710a8a152c44280591486292c52085cb27fd11c651e8a79150229dc53f8a750c9234ca1a9c77b113e1c8c71787f50ffa2104370824f106a1f24238863f0b661a5c1a9498784b2092c3fa44fb8b561c8421c8fbf09f6195a26fca7b221629f20f7c4df03de24c44c780290c9a261a6dfd3131ffd36ae18c91269acb131c00f812f2475311e5388c47111229ca623ca71111e29a46238d618cb650fa623c88714e2223c53485a71ea62e546368a6b14c2224452f905b063623a44208a5914b629bc40e8277104a1acc3a687971ac218d432a8a6716e6298c30e8559108a0fa452e906d06e2311a6b0ca71108229bc3a686b314c2131c0bf927f108638b45338b7314c532ce5fd8a588e4b1c946594be385922f8c0a98dea9a7b287c4d788590bae0c44670c0e9061d0876537875514d502561e18ce1003a0874187884b1c764b1404a810899c34b1c1634c27984e370a65dc18721fa4b3265acf1b1b11309e1a5924e978321bc1d2954a971f09ac9884b379c1e291a4f5c67121e22e12454ca7114ba29bc3cb89008f9f1e5c6e8466f8cde1c0a330c349115221ba303c0130c4514862908fb68087010c96c445b8c8229fa202cce1199d010e0218d3c866b021463942e98c6e116a030d017169e18cc2f24049907620dc2d388b28087181c0218049066a1c64030800f1a1a228c45082e8866b19840078335204a221c17080430e8201249078a631ce6576c4228841264a3d141f48865054e012c2028c270f961ffc4f58f750f9d27ae6138a670ffe18ec7fb4661866a40944438c1f05c2010c3a08049241e298c73995db108a210461387ff1086219443082a70dc2012c1f484050cc20d7c5ee85790e061e4c3e7919514cd1f3e56289011561198661387cb0ffe19847ba887c8cc31ffc5e08a66880b28c44cf854718ae29a219ac0430e8201249078845080a20dc4438843108239cc19a40498086211461387cb0e4e485c71c85ab1ce60b44175911305c20124443884308fa188c20d84351082198403d857f0cce05740ab87270f0e3074432886310c244ec09b46619722309c3e58a63100a20043ff94730bc228c451a8a371296279c4e588cd14d247ec51f95fb153e2a443e786f08c4736ac2be447d8b561c9c68484391f2e13bc92a44059086010c0308e73108a21040248887066b29a46138a630ffe299c2f4863b066a2982024c04300c220d42d580db1082210c7398c270f961014150946105d21db42bc92f7009203a45348c270f96298c40187ff14ce17a431d95532222175a202c04300c220d42d580db108639cc5b586e507c21db4174ca6914c6315c17440db80164caa030c043108a309c3e588050ffe1c6439380610016476416882eb05c220cc42080db1722296c52f88910bc228c44a582b700f615fc2c0865b0889018638c806105c2210441982eb05a2010c3868845184e1f2c40288010ffe296c5c8947314be22442f08a311296279c15b807b08fa1602030c04320ae0182174cc270f965184174406180c21012174c2e914d111f620d86f114d91016393871901b60d2445182a50db621bc2f38c27080a10264478a68880b29a400782e8866b1f2ca238ccc85d3309c53187ff14da299c530818f8c763a0a06dc8410e32003c3938845184e1f2c53187ff28c22e442f08a35139629a45308a3b14be315c881406180861c640078845184e1f2c99291252382003436e884100c22fec249857928c20f9c2428a6914c6299c40187ff0bd218eca8491110ba90316151818e80c3210438c800f0e4e211444388a300c201ae61b8a6880c3309c53195db0ffe542451a89cb14d2299c53685e91d0619fc02ad57d1579010e174805505c201848ec806b0e321c9c6a791250b8a02a45fd804301b501ae02a82e100c247641748c270f96307c2e29119002606f460e801f06a20a9c03580650dbe003423e8f4480d71b8460e8401228d018602a82e1018a138c19a806b00c22f5c00687870dc21014011433585c2409406dc865054d031602a91df05d2309c3e580c528c230ac170884514c6200c40087ff0e1a1c640078e7b01b64b44892807b10825424a398a31146628d44d589e7174a272c876856d284229b45698f170de1036e42282e900aa0b8461580c523be1c6400780db1cf61c3461387cb28c220043ff884110ca5424a398bfb146203344f38b85038e1bcc53640db9cf6309c3e59461054a0a9c0dd912500f6033461387cb10061ffc4209509146226ac4f3856d2ac250841b18408818b0b841a488a3053640f45cc82a50e321c9c0dd8dff0b89015661387cb00aa0bb4062834911462ec415380db01ae06f48e98edc818b21145c882e9184e1f2ca308a63018a003c94f8e7b146228d44d589cb066a1c9c8768a6118ae33fa19ac2e9184e1f2c0078e7b00aa0cd490b884128e6309c3e58a63100240a45308a6d22aa299219ac2ed1f61031602a82ed05d2211461387192912138c77b876d083603144218e7a818b1f2ca3088030ffe392451889ab0ad6299202aca65184e2114174932700aa031432088030f9651845c88c09146226aca4686611fd103165c887cb28c21ffc56280c51562188c4a5841b14624a7c48087931dad) (ReplayFast.packedGroup 6 0x15f42c095e902c249f42ae4bc3908605dc394824f113e2f0c3bd8bd914fe1e061758bf506920a9c2a9878097b3227c75e81770e521c7412785a11aea57ba5e1c89f1d7a05dc394871d049e0a24af78b7d90862d5e3bd8a64956f05dc38e93ab04ee0d4c40e824f108a210455b8a2f14ba29bc31f8a6c956f365c4d9490394c2299464c8a6c86a7093c53542db849e29ac0bb871d14da297c1a98a59103a296c0bb871d05b64eac0bb870d06ce329c03d89030b4e211452e884114de18fc51889e72a4a1602481ca6911263f5c230c84514b90d4e52f81770e3a4eac52d894b14620d9c44287a31d810b6e0bb872914c2093c5358a6502ee1c745368a5b049e05dc38e88432646118448185bb108a1ac49098a6714ba297c52c853321720c4c40e82db11de163c49d8a6906a6187450bc04b0ab5240e4228902926f3e2c0bb4903908605dc38e8729049e298c530865914d6484c021932314da29942b7c58b0d624aaa230c2f1113e20e42c384610cb221145328a5f1b222972230c1770e3a093c2d988450b0e299c3dd8a5f2646297452d921308c218242998fd71a9a4e62230cb91155a2bd45248c2d14fe2b0454b95f1187105de421889f106a05dc2d085b31cf616ec2c38837108a118417082eb14ce2994299856f120629322b7c5330add1eee57b8d9d0a662c0a230c24f14b229ac4208791103a11823c8c6b314dd118644f883502ee16842dd88430b6620dc23082e5108a296c52e8a651bb639ec51d8587195e1dee2998a6688c3227c41a81770b7616cc2db85a10b0e20dc422824f1d4e118417882af0c122a14a418a171dea3742304c81d14b111864208845108639ec3048461161a2acc9b38ac68c1318247eb8aad0a662aba304cc2d0a6630dc58044619cbe29747eb8bc3185a09e47518d8f12d226a420d8edf193229b43818793126e19da0bbc89f106a20dc42088451086093c02181770b820bb417785af05ce1f2432c8ddb08c2182453b8a8f0f222a9a304ce5f1bb63f5c5e18c2d1d1e28bc52f903514d111860218cbc82ef227c41a8587106e21044228843049e11840bb85a70f760b841758a630173024c53380b915661dec54e40b98126299c05c8609147d02e63bd80b9156d18265488a9b112617a43044ab780861dec5538ab10bd22df23bdc52d04fe29a42f4877a8f77227c41a81770b4e11842c3883710822114421824f0f76268e533852d14c51eee02182d10f760b949098a5b104a299c4d1949d15ce2ba45768aab0c761acc33b8e770f2656340e38e0c9347299c4128a3b008629741b889a3161a2a1458c95df122e438c064899b174225bc78e8884934729bc5348a610d6617a4ae84791904a2ac45578ab7112618ec3598e9682ef28ec12788430cb21e44532889f106e0b444208a6f008620d42c3884514ba05dc17292131bb6296c48480851292253c4d989710d6642dc581490986e241220bbc24f108a118442186590f2229744208a6f008605dc56c8a7b15a62b4455e86b317b105de1278845113e20dc16888350b0e210c32c879114ba010c4848a8515d22bdca418ac71d522c0c1ea827900b20c4c7328f671346325c49d83eb12aa30bc0bb88ee9213211444f883705a21e4452e8a5f14b238ec1898e2e8f23210c32c8461113e20d42e28043106e0b444208845049e0b840558a5b05d62e446cb95bd1752084e3c88a5d042629923c8ca411492294c5228a5104fe1e8c8ae44618086227c41a8587106e0b4442088451086093c2d590cb0cb239ec60682e105d6024c5c88a63175230c45ab88930f2229945208a3f04fe11823c8c65912121e445324c0d913e432c41a85ab0b0e20dc42088451086093c73d8659008637fc17292131bb63b7448a88cb12e252346068a7f15c62bcc57a90e3149130360219213122a25c4465856d181a28ec0218ced14ea2a6c8718a949dbb3d245aa8a6f0d662c345748a9d149e577c81d4e5f900e397a6ffca5f00863b746ff8a7f178655526ffc3631cca24ec5d08dfe9dbb39ec53b8aab155a2ac45578a41112617a48214e5f96aa1acc5658ab7271a2c425ecc82326ee09e45ec4e3ba1762972717ca3b14c629948e68a588f771eec5344e0f95860d8c5574dd1961a2bdc6e88ac69bff29a45328a5f1ba3224c6044a17961a2acc50b8fad158d370e5418a7723f229e26cdcf1314dd30de4498ac2975356fc5534b559efe2a124c7c36714bd140654f8501153523f66cb80430cee55a49e783f5011922965888b0115ae274c57347fd985a184a04fc09f00191f267548d9a8f77297c52c8a5d1476298c1b1889311f91dee9d58d970086245446584db14c230dc9d58d970086244c5188b911cae22149ae95d126c118fe1b88b8688e32be43248b0487ab0f545814353a4262964af98a6a849f1c8c44f883508e2161c1a987230ef61b8c11281ab0dc20fa444f884310822114127883705a206fc96d800b05ca0bbc1db921310de179c2a8804318fe16ac4528e7b1bb6196431f87c9279e1eec54486b9150d1f260218aab15c62a549b88cae8f772ea45aa8a9a8c7f010c5238a5314a21ae49e7447186a61c8c3bd86e3044a1b8444f85b31b8621bc1278837076e06fc9a7800b263d0d4e3bd8723113e21043fe87f50f260d4c01587bb04b6096442186e10dc632141f481ab108a093c41b883505a2)) (q (ReplayFast.packedGroup 6 0x32ea06fc07502ee1c7402093ab017214f4021877b10861ca4127889f108a21049098d97122a232c06f831b23ae299c53485e906a617c49e740df82ee010442288410e3a093c6cb853d00864eac3bd8075242626cc52e8a2f1352210c3948e7b1dee4f2c55b8a6f0c7e2a1a03ac1770e3a01049d580b90a7a010c3bd88430e52093c44f884505d621041a48c491b2e21bc15385e7054a2fd402585870f9215241e4899b038223bc0038a5d25be09fc9f18500808302e429e8843049e227c5cc82e507760f240208075069240f415294a301ae51e203ac3bb1082211405c889f1732161c3bd884302ee1ca438e824f01be086403a40df80820eec0bb871d049e21046cb88450172227c5cc858705ca14f4021877b10861ca43868f6501be4f4c0e382c724220d7c1d390d70eb221bcaef8e3b0e9624546ad88a5119617c203ac041077605dc38e824f1082365c42280b9113e2e642c382e50a7a010c3bd88430e521c349a18e7b0b8a0ad40c080d117e20b24165835f074e071c33b888510de0f7ca218a310bce299c8aa899f1b462c5a020c3bb02ee1c7412788411b2e211405c889f1732161c172853d00861dec42187290e1a2e3c3f58075176a0d24434804127c6084c9a18e7b0a2a07140e381db00161054268848504320ad41ef83a5150a2acc13c956887bf2b6c5548a7b0de63a3c4f243a58a7a010c53385e91b463a042ea42b595ae2c04a158b0f1d9e2bd210cce7b2686365c29e92572722219c5338e8f0bd226a487641c5858e0b2c1d28d4307bd0106421853d01720eec1e48177049e01d41a481c5176a12944228841113e0b945c782030e3a365c5cc85870726010c3bd87290e1a1f2c42785c5264a4f4c06f81c7058e0b2c0d492ef06be01ec2bb8579001a00c43ac83cf11a2577c3c990eb1c7619dc1f489b311de204c6ad8a2f13ae21f43698673113a29740ca8219008228e206fca6d0a7a4f4c6cb80431c7626cc4f28cc114dd01d644f817701720b943f58b8f07762e6429e88430e521c7443783c7079a0e0c3f887e30062037c099862b09820ad42e2932500e90ad61dd80b905ca227c5cc884302ee1ca438e93e3019a198c89284fd0016111a06fc0b905ca227c1e3835f02ee1fac43785e7077621044228b990b0e14f43bd88430e52005438e824f207a1d649f180df268639ec03d88fd10ce0ad23accd970a7a010c9e9875910cf365c29e8043011a495c9c8936107ea09e49e747eb90ce4a221ddc0b905ca05dc44f83bb17e2219c3f58e308777227c05c8b9905ca1f242d39229108605dc38e886f176a14741dd8b8f209a25741c18bc10cd5257616482c712ba38fa1ddc3bb074e05fc9d482c9058e02a412c895d800e076a3e4c69b184d1d663ac89171c7624549e788cb0be22ce23acc53d008619dc442942b146228bc4cf85452b2e17c629e83f5166e2b548718a7a87bf161c29e804300f603441e5835f0cee0ad6442918b2885084e6d98030828705dc3948a60817305dc3948a6112c614f415a835307ea1dec0bb871d0e1a093c44f8143042602e41708bfb2382161c2d381ab1082365c6c285e914d102e61098143056a0d4c42282890ef605dc38e870d049e227c2b780b90b4e296c420883905a228ec536859917224eac29e804314ba29bc13f8e772ba623bc5b981c90bea17c44eb8759123a2dea05cc2b5108a210c29e8143113e475c0bb8729049e210405c4213828614f415a8353108a010c0bb871d049e0f7c3e482130adf21046cb421382ee211438e877b0e521c3452d884104250f7e29e80430ef605dc38e870d049e227c1708bfb2382161c4208d97182a0d3c8c7927513d5050e15a8353108a1dec42181770e521c74386889f1a1a4d0c0a187c912ba39ec29e8ef707be15ba4aec89f2a8d1f2629e804315222b245608aa704fe1ac4324858b27d5050e0bb871d113e0ad4686934301620d4c422877b10861ca438682af17f656642c38e7b0ade17a41ef8143158115be5878af50d62108c23a884116210f7e29e80430bd2368c449899b174230bc6799560856b093c53581770e3a29b43bd853d113e0ad41ef8f6507ea010c358882114b228ec2cc80590a96266c47788451c750f7e4218a67108a0f7a0a1c53d00860fd42a2899b12de06646178ba1139a107c85b8f431592050c4498cb487bf05dc38e9343056a14f43bd824f113e2994324856f2b321f241ef8a6c8adf29b42c5853d193226a449e83df150a2acc7328ac687bf14f40218e3b0add0ad60bb871d14da297c127884314ce0b6c5358a5b14b205dc85c86b107ea1c749d5853d00861dec13b864b06ce204c48a895112ba211415a8a5d1ee62104537841d091a0f7a3bdc8430ef6268a5abcccb15c9239e582852d15d50f26010801d0c560f22062d03d189203146da477b9086239c3bd889f173216845ab48e7913e1dec76581770e521c745be85a117f64bfc74580a3014a30c408dc61d1c5a046c93188e698631dec5be85a1113e2fec42293d11012200c9c54bc395f248bc57d477b90862f0c3bd8b570c4b16ec0bb824f113e343441c82db0c6a2dc42be80cb0ab615743128ffe8ef7227c0bb87290e3a093c38688451786210c3bd8a652bde21042d08839181a106c61b8c3114d930de0bb8729049e187474e8e2c98632e44616ca6914be29bc4498cd6981b) (ReplayFast.packedGroup 6 0x29c465ec79914d932ee3cc8470996b577473d8659195e53a48b4949c849b0f3412683c6995f010c94f95dd1885325e57791eb1611314e531916b14cd30de02193dd1892314c54795c51fae288c4cf8c3698a7010c9ee88251fae517c52094f314ee46742cb80591446267c49f85471d7e3402624d433104a2a9261bc809104a4ff2618cf41287a22ca556d43310462bfa554caa9156212cc5564c2d89c6451c1534a41947a4a3c5204c2780621ef46314c17899e0f1c1e2812f0452008a126c24d21b9305604e82e7002a4c943d293849573192480590ae8ec701bc17680150a6a1d8c55c907f081e40b462982a895732ae46864763a3960bb42dd8d2502a61d8c76280ae981f20640134c0580de4e9a597c5ed21f507760d181dc8233046487a446f813a0b9c5978c0508de360a602c2c901ca038cabd806d03192fc638c8ea5172a1c647b485bb18964b5477f868e95730bb42d7913101fa1a7c692445796362ae422b920497b3305c1494bc1801610fc3b64b398e4210e47a98c050e0e221c3c98fa2945b0b9c2d78f0b165e2f045168b38978316bc59784411e16058c9c14605a85e1814a2782c525c52df61a383c296734bdc2bd8dd693c7058ca1749299042208c5908afd0c7b1c8427d434592e625dc49488e1116e006c5b7863d0a763e92166c00f107654042ac85e7108620e40a587231166282c00a8345110e1c34a398b3916fa212c08392b90c6a556497f8381165e3464166841b02ce071c5e0900913c61cca5e0c723143a289c5d089cb29ea1a044108f0296fb20ec391870d16262c3c58a8b11150620644c44b3994d2003ca80855914de1c8ca3985e710862ce4391870d16462c847818a870e9e20649404b39a7561c8c3868b3913d228cca7a863516f7212c0834b39a756003c4218a7314b21f0440c841b167229c43a793ae967318d432092bf14c90d16007883b2a021564950884310722ce439188b3068a06f41524b39801e052c9de4ab780de411a559c5b7248d28e67bb8b0e93f32c4458f8add022a2bea4f5d3f1102a4d824ced4cd15fd24de6fa89370f81258e9df8d9728e644ac08a8d29164124de31a841b257d23f625a87088cd319a458a4143828628fc53a82d91521239e1b38a78914b2a6c3208a9689f713ec602489f88864f5a44ed461159a37dc55c4867879a0f140aa90d690273f5c403c40914e11fae5698af715ea2becaab8afc8fc715fc81b80e08f93442c5354781a102527a3bdcaa31a8e2a4a3accfdd14d51bde21f87028deb2094a3d425784ae077a377c807104a2a4c55191611549063e021866d1fae1ba472683bb1552063c55746ed808229c2369c8290f324f22339c82900860d9c53983290c7f298c113919e8c574054367462583562daa307cda9181e355a2f8c37113f115e693380431e1e151459b8a4e8aef4eac02192132b4a15dc2bc8fd723fe3ee22bcc88b140a293455895db1c4515de9c9926a82ff00b40bf865d098d14564448b0915be29545458ab90b32388a280d315077227d497544df8dda2b3a223c59914c10f7e1948059116a152413c859915510f2651d8a5905b2297a1ddc04315d62084a2f43a7957e290c55e8599049d0e967d58a3a85c7292c5228b73149d0b6e55f8ac51e1e290a08dc11b1621093e55f8a4314f2406456142199516137c542411b82362bb20bbcac914a22c145908aeb161e239c56d80c50bd2267488141438dee448c53c411b94a62c1c8718a88818b29445828b0f05c62a1a05cc48b2561028e4118ac080eb2104592888f162101060bb871d14da210c03a889f00822e6405c85a10b6639ec0bb88451082093c75e80a30b0e1dec3948a610e3a365c38680cd023603145278af726c2443208dcaad05b62902066ca3d14fe495c88640c58e3a4d0c394821312e2240a051c07500820b9444f8b99108605dc127903d04320d24624886f198a1f241e4918f170a49d406680c4808301d4020889f0286028c5fd80c38b42298a051c1770e3a29b4422889f00ea050c7b2804102ee1ca438e824f14c6168441c92ff05a23a2c05180a51082046c1a98b19150a2acc5278ac7161a0c4c1b1889301850d4e52c8a5d14be29a440e889321410b6e9c8910c82870104531884314ce05dc38e814314d9084e40e82791229050e12781770e3a1dec0a18a650846227c03a8ecb0e1a21046cb8a3b0b2611d453741c588461bd464c4075842602e40e2807514c90ad63248a6680eb210c5338213017205dc1278729002a01d40e2907f0c920b6a109c0750082298c44f8ebc838b189403ac93714b605dc3948a6100ea02e44228219172205dc38e824f10821dec42181c50426297c5328dbd0846352c51d4219913e05dc394824f0f01084e6cb8a6714ca28ec52e84230b261924a8341c582ee093c44f80750172210442287290e1a16845ec8839181a2e4461b841b185902e60208a6280eb2114020877b108605dc394871d049e01d45438a9f15d657bc2388ab680eb01045318a5b02ee1c74394824f2bde4c8c1a986b124261dec5308a6514b228ec2118593010a207492440418ef605dc394871d049e14f40218041275601d442288412426365c48a88cb017229ac29e804314c229640e0ca3b07ea579a06fcd9b14d902e606f8041017205dc3948015113e4f8c0c382ef0dde17043078c2702c2))) (q (q (ReplayFast.packedGroup 6 0x1dd408580650e9618d428a85012212197432d86df1d1607f416181a88a2b546c8149343285a12c45188a2f13ce287c42b880110322a1c7be8c2914f512c643d951727ed111e123876f0eea1ddc81880e5021601944598b931092111a123c76f0eea1ddc818818f01ca042c03288470e960b946a28e0d20522124280824716462c2c80684d915c2256c57f4247a05212c412345018b422cfc36c883a89631ffc40c8a8b15023df453d8a830c76330c515887a888f350c5399531048f4d0c7eb95a5155212c2085c88727ba4ecc5c98e8081cb063c03288470ef240c43ba876f0e96010c072888727ba4ecc5cc9599030a0b942c3927b062229cc4448a8b14aa2bbc02c87f681cb1dd4539806514b2063c3b780e514c629b4538872723be010c42387750ede1d2c4108799251e091c08582d105ca299c4918a3b14be17cc51180590652267c49f82911d7e1532123c52d10922aba085c7271c720e546158e7b2bba45a443d40e594c61dbc8148015031e1dd442390310e96042c1238a6722d6288c4d580e510420f2e947827190922972072cadb14a20b9c2e081831a32039457c807b0b1642da123c74b108e0164223909314cd042e02195dd10aa288c512899f174a042c05880591c6242241238b088217010caee8855144e272c5128ba5030229c40858247960a0f2c5804181948a29344718f148217288c4cf95dd02160b9c1238ec91166060468c80e71856012c844424794e2289c4e58a1d1742288c4d585870b5e4d0c94f8e7b21da21ec1238dd904923d5c5e78ebb1f41063e1388e0d0e961dbc42380650eea4eac73b818f04e21404539892f195e16ac74c8c368a031c9c1acc887217e4f72138c18f1cee1dd442380650ef240c43bb876f0e9609c49f28a731d02061445793ab06b24a3c2808b0515d62b6c55a916b0676288c93d899f05de294402c859921110d660218a811efa0d6453e45018eba3a049d58c5284e31dd453980652a621dd43b793dd2052063c9d5884700ca1d2c7eb827110fe28bc5198a1f174a29a47008b09160a0f2e7e18ad484e3211c42495c2831f4eac3ba88470ede2d5c53b818f27ba57746604249944e272c33f8a68831f063c1248a7716ae0d7c73b8065108e1dd43b788af17a62124a4e857704e23dc428a8c1684e31dbc3ba884700ca2d5c1248e77031e2f4c1af8a77115e40c40c28849293a15dc3bc87770a0209c41e5851585a214522bbd3ab148229ca280c02f0056148c669418f849229dc5ab8e7700ca211c3bc90310eee1dd43b7874b1092063a1adc0c515d5063e1af93ab293a2ac41ad818f030a49ec23982d1106609c401785231aca1abc31a85e70a02145628a94908a03010c9d58a73188653a20c7c04327ba063a1add3ab1562010c18889f5025a0d6c1e582d1106614049ee95dd1fae29cc2bb8aae8a03140435784ed0d510d6e814825f04e200bc015852306b61abc82685a70cd50d6e02193ab27ba5694726904f14e509263b78a77205200545ab804306be39dc9d58065108e1de481887770eea1d2c538818105de2a3c1248ab106b60f1c12f831102623fe49ee95a5209e50ca558c043110e22bc0c7d5dd1fae56940c78ab084930bbc19d83c324f609c4124882d061e2cac1b74a8f9cee0bbc53b8b570eea211c032876f204e360caee8e7b0cb23bdc42493dd00864eaca4e943322d253a253bce771d321c9c4248b57108e1dd43b7874b14ee16f42d58cb494ef2d5c73b93ab00ca30da520d53d148250b453b8a8f155e3a5e2f988ce996b4c9c65a4c378e4e010c3ba876f0e9620d444388af1fae212461b8ab0996b4f749d58cb514e52d5e7068e7727561dd4423806520621ddc3b7874b1d024f744248a731d2e28745d08b569d2f52bcae295c71c020dc440c8a769d0322bc30f85b3030a3fea73bc7750e961dbc42380650ce6397e72f8d6ba76629cc52f8a712756296c52c8cbb90322d846b58329143a01ec7cc8ba10c6a21f45b88cba8ce729c472f93ab14e6296c65e93b31cee010c6b38ccb0ce6296273bc0431ea22b0c69d8d6691cf239c53a4e5f94be0d9c52d4e4b828a2cca71fc59514c138ee561852d157d38c693395db15cd38be58a8acf02ea295a706c7271c8137fe03685bb01c137de9918e4b29b215b464c80851489374630f90d49b6b0d8494a4db395622a6c5628a4d1a662bd26cec1bb03512aae0218af115ca2aac5238abf252a2b9a680c649152e0d9c56046ab8d4e20c43554c5390fa28bc50f892398a629ca032c84920620194493806520621dd43b7892305c24a7499885b3116620da491d3b30e962e4468088b31726248c8148a6d1a864a7ca648a330f3236165d294e29a87168461d86d9167d34062d98e1099af42bc5324cc194da29a45388a6314c201ac7414b5780d653a2471ca4d0c76292a032c775108e1de481887770ede1d2c66b93311076445c41b85870dbe221c6608b7511c622bc153804b00ca3d1453995dd0086215450e8ba11446267c9d594e916ae268c2a44cc199ae20dc443883b0b0e0124459839519822ca457f8b23161631c45704cc199ae20dc4598395107617040248659110e161c0218cc11e8a0194153831110ae288c4d58a6707b6240a660d34300862e446604cd780860bac17093b317224eac5398cc19982089e1138a6299974c5c5754cc19ace) (ReplayFast.packedGroup 6 0xb4452e8b91213e2104a3988851462252c7758a5aa13f4eac9d9942314e50dfe2be837f098d424686a91c30ac1022e0458a64a0ff008c93b86a5098a1562837c31914bd415ea4b8912a0ab096ca3246ad8d5a054c2bf504f93be1112823c5331909410e40a875f2b5d3216415913e9767321429148b58d620fd45d982128b9729fca218059062622d449d894312aa25bc46593ff060215242a585cb0ba2079c0f692f4a0732c8c81c8b20a07b17cc44b8bdaa07701645285039909e010c58f8ccb1592225c69f4e23950e2c145758e2314a13c063478f01005e00ac0e994c1288a55d2780cf010d1d391e2f9909093bb0fd43aa930f13ba391a81bc84b14fa45ac54050358b4e23a2810cd8d14ba296480ccea7007540567549038a01729e4051803a91f323e469847ab9116288c5188e250f5540262f6853321161cec90549c194b63514a3f941116921c3438e85a11b2e29a45368a6f14c227045324bd59b2e2c5c9b08ad917aa2c327fcc81513b2287c366885507d257d2237c46f14b527063d1811488df16ec1738ecb2822466441d8c211156365c3868015138229848048ff915922b2c56287a3022a11bc56050098b760b9c41d870d24ae2a0c543811508de29fa7fcc21d1d96221c59e8a2313ce16ec173883b0e1a29b42378d9a9fbb17cc00147e3aa161f8a7e1c65b24b13efe32e91e89f57454c42c4fa3803e14742658ff09f1301cc68b4f7f915a3b2c3b14f778b4235d20f2c1e514392ff62dd8bfc9eeb0bc47614e21904638827b4c2c50e1535be4558d6e9ecf01dc1874f5185c202ca7a2ccf718a93d0e30d8d8a9e83003c049884b282d231621f844111890526328814897ab045457b49c180de16ec76585351156411a458c8b116ea0f1c1e2818504da008a10fc33717aa0b741be8c0b058e05641878251034e087c4e041599e8205640034f41808e05640844f21952a45ac54c459d8b3a11042be4b9d8f5a2e7278ec64d06d621fa78bc32921193c5645090c8941b0b9c5064e7d85ca39f2303c5ab1ea610e445786069e27004c23e4dd18b8252d2692c59520a92f462d99086877b16cc5e8418d8b660a840de86df24ee1582071c6e317c206f40dd8dd081330b8450785bb1d9601bc602902f002a038c11585351a4a026401183bd031a22849e64f0f85c20b1c5c2815f24c93c0e17081d51e053c2e68b9277109a06dc0fc81a89e070b1c5c28eff82be02a277dc8a7059d27864f0884c9de716cc84389069dbb16cc82c91091c223fc4767c4c519f13b262db8da499ab33545994ec199ce2d444974c158b5e305275dc58b18e10ba62f482e884e718ec621423183f208c40d4824b04e52e0e3918b829d4750247454c13a6da304a74ec8271bea28c44d589e70ae231144b24d378bda34da749ce8b0ab934de31b8d3721313a0e3328dbb12b9067631d85e90a5a1c3c447892f1462267c0ce85449d0309dc0644e038b86380a726c5bb107538be437813124a613b6291802d09da53f2483c5ab00261c8421c89070c45169632e809b0b4938660ea809e9ba70dac6e94e158f420da443e4df78c6a15eca2a887a82d7191c0b540039746000c8444dd9a0622f824f0c59d17e6195430694eb13c1350e0368bd70dc2103c2038d430045368e3718be1037a01c42ad8627254221325dcca23143a252c5d08b41177248fa6b2d1b311f323e495a4d43aa22018a69dc0f9076514963a787970c763b5466187ff0a4933e629184eb0cb615f2134c61b24ee1a1c344826899e71ac40e24331903a0cc25afc89b16bd25b6414896c99a7225cadc481b90363a4a066c0cd150d259e157896698b7190462d4cc191164eba428c82910a130565168c1482330b4c08c4b39904a2ce21efc81907bd17ae41185ea8fbb14f43ee4467a336119a65ad3ab225d32be021909e857b205c15e47ab90321eaa629c0432155310e4478e82986f010c8104493a0b6124a40fc53d2769032640f80c8985752ac70a4c29909e55724ccc14d13312f662b18df6912720645ec41018b120402369c8910da50e9644d83a4838b209c0e244d78d62135a290c8930a4128563208a148483209412044758d7211d226dc04309b5305e40b8f88979f4eaca744883a756220a5abd3ab24b92ac64128cf8889f222c2274aaf8086517a554c82523f52a3e1578ef294ef010caa242df90320b7a17cc82505f1290640d8efa925f208479045f1904a17c2484c27f1211238e16c916e80731ae401c47f79046430a0b2c82302c91e9e40d8da28eeb224c67942b384f20aca3aec81720dd190e41586428d53205c8a745ad8b1238622bbc82321c9040e41487a681ff2064974400d81fe003207cc0f9001901de081800c80c7018c0064045808a0032019c033001900260048076821300240844007800e0422053c007014d02a600380a8815f001c0574515948e292c8468a568a0334ec5614447886a16b42c142478c9248e20feca7f15e6292402c9092831f192454c412b96122c145808ad50f324532085c6370a1a419c34185ed1c5d03962c98c7080cb0394706877514e61dbc3bb9031108e063c07284471092091c3ba810b00ca1de43a585011ba207f40954501a68650b428a864915024a3c557412b800e16cc30f8d490a02318495f92f9025613ac35541fd831e1dbc3bb903101ca111c424861f048e)) (q (ReplayFast.packedGroup 6 0x7d445088af0b4e489c2c083a30cb61974098803124fa045c32b921e86df05345364117910e3e6c02583c90e563e7c08b87bf284e0c3c53993bf298907d604d85a703ea489c2c0865d07720dbc93e8f42877307d4913865d0cb600c42d3858118761c3441c80cf013640d4161872b04d2179c30f861d27660e8c2ae83e91f3e1efc53991a114c237dc538922d14d50e8e8d191c3294909a604d85a72212352493186af262633e20fac5a710720b4461d80cf013609a402581f5206a3efc395926308821bfc26380310af60b3c1c28a5d074636fc88443a38c3a4ecc5398a6b14e21d7c1d142698b4e40020fac5a710720b4461d870d019e026c02581f507d20f848098fff20ca439c00f80212626131483f8ff10c6a0ee443782691092311c218cd8d14d629c452d8a6f104a4cca134cd8d14ba311c624843100c729c403194dc83eb012c2d3883905a230ec067809b25fe345c2ac8b3f08821bec21f861b24ee18748e182f1093e4f9c0bf8b71006209a452e884d03ea1d243a58c470863363462483a3a2422962067c09b0b4e033c61d88391dba2fec30d92770c3a1cac1b78fff087e1bfc2ae940d05425284785436f8b4e489c2c0865d030749f44ef84130ab9033e2d3809b019e489c2c0865b0cba1a1c0188d4924fa0b8460f872b03ae4af482a870a819f228444385a720b2026c20d80cf183e20ec1688c6d03060dbc2f383a31092169c60f88a1082e4eac4439059277e29ac6cb8a7308623fe451743a3882e29745c88a7304fe137c89583a3177e287c5368dcb17b50dbe88490651a91060e2d380cf1076417422081832212352420982a1281a13148318fea8307169c82e883b183e22844438e1120b2026c2f3860d0d0e186c93b8b71082601ec0ac855d053e0a84a06927f0716404452e884d04621d2c1b7818314b50e8e5dd8b2908ae2a8a1b7cac715222b3c40a8bb92af1060e5dc930914e5033e45085a71c22026c06792fb0aba345c2ac8b7102b20dbc7df872b0b3a10fc37f8031030650341c28f0a86df345c2d38e1116e2056493f838b0e56060e93b88a1087e1bfca0690111e15033e38688a1110e169c82c809b07d23ffc1f080210c3613142668d491f12503406786350cb619742bd84450062472437d86ff04ea060c42481fb07464efc12e81ab06be29ac36889d7174229c444087972a91060e1c490791099033e2d38e1120b22dc4225904c8137169c04d8c4d05da483c06791311d8a01bc34f86870c360dbc7ff92be819f026c2d38c4d1142221c2738a71019e4acc00a800f030629743b893ab172232f4539863fa0de010c31f477185da02745ee91c513161dc20c1d2b30b4e313445082ed14e2220c04e81829107003c4248a730d134eac0218227028f296c4c79473128e24d2067c09b0b4e31344508a73028e28b404d920f0b4e3134067870d110e0bb42738a7114d6298c42582270ebe212c02188551446276c4cf88830d12296a441c043157a38ec1fa86959eaa32c42a64689904a215450e8ba106ce4204329c84914dd051e04d872b241d033e04d920f0e56026c90785a7189a139c52f8a2d11422974386888714e2158c3368a5b008620945358a6114e6298ca9a904326020fd490e92211446051c3cf87a113b62ccc3298f7b0d99026e2738a710b4e002404d80cf114248a441c8c6f0d12211452c8a5d14be010c44893b91e311a2645085a71c5a187406a86af1d9e4422067c4e7019d19cea39888089cf22bc18d40cf813600243958a2d2766033c52e8a5b00c736340318a58819f4ecc04d80090e5628b45398a5b14be169c85c8849277e033c52c409b9ce629cc2d3800917a639cc41d879d14e20b4452d8a5901364ecc070ca5f019f09dc1b392e11679026e6878a7280c7209401d400994e2169c0048bd31ce620d43ce84e720a641742208bb301c2018c2f3868724ee15fc03d809b2a1600c4a8881b903a61d2c9208d5917221e4c52c80cf15222b3c41288191269033e52e8a731836296a031c5a71076417482984411b16033c03680630cba400c01881b920c5038600485a7107629c43ce84e720ba414c2208bb30ce620d47398bd3002a52dc5b589f70372068c13a8d590d123f6ca179079109a033c34a857b01c2331c7048131061d033e2d3857f019e1aaa344cb6b03724a8c63f857f23e61b8482a9079271d19ce2d3865517e6033c06586ab11d618cc63f847a89cf39cc5e988831096139c73b867289cf21246b58e5e8013169c00a8a710012221c45088af105e060c03d809d09cd148e111830e89cf139c38c814b14b2297c52d93ab14e62064a1b83671cee32ea273c71914e6296452d800f2756297c1b382271ae50dfe01d8a58830731642bf40098e32169c00a8a7110720c6cacc837f17e615fc2ba85810c6a196c61184450062002c29180090306035434485a309ce1b9c5a2822b10de19cc4418e77909235ae4a38a7289cf1d2c5eb86728013566438c8a7101c21abc2f381330212002430e9277110607cc273874b1cee12646b5835f061d139e38c86e702f2139a441d09f14b9139e9d98849061e29cc441835f145e35ac50f84e68a47148c264802116890dfe2d38839019e42ac31a837ea157296418d85a70e32566403d8839215621141688a5b04ee42ee9d993ab240e28c44a5898f056d42ae9d585a71072) (ReplayFast.packedGroup 6 0x432a193c02f005619aa09ec5c3064e14f409e8a8d1616111c00788871b492a36193853d008604f44c091df0b861c9c74c8a8d28c62a64548800f109611a40698a5d1bb64882546c82514e22224193853d008604f44c091df0b861c9c3f2948908d2034c537874f151a212c52e922120152a363a78ac3167230da3f2c00f0d11111e021844d17122c2c412800f10965224a19432794e61c9c1938447204e1f9453785c314e21c9c81391df14b626045468a5f16732094444836701fe310443e4a8d9cf229623f2ca71111226048ef8043152a2bb455f88250e9e0d9c910887d14ba28bc50f8b3d242e40da223c5a315cd0c9e538898123be19b42d1844700862a545788ae515da1d3c597413d94e2113429e852d008604f4336888f0c7617a46b58c31064e2e245938b2306cb09dc77343278a7a010c1b2413d8a7a010c5388d6f027a22242f98d3f143a2e843fb832706cb477c9d58a711d32051a193c5c30e4e11a40698a64827b485c6b7853d008614b44c085c723be1c9c2268b89162a2a34412902704ee2b3c9d9947105a621f45588a31145e28dc0e3893f12963cf44898a1f135e3f944668211064e329c360903916721d1457f823306ca022401d88b7027a1f926b7c53d008629c44c091df0e4e2c4459388891542409c2f98825159652ec8cf832915124acc0a34d6b8a7a010c4c091df242e2a3453a9261165d111e618800e81a710e43c193d701a6513c22345a39726168c74c88b28b47004c23f43c58e4e10345e580d90b4501fe041807f1669055645182eb06920f141e6815521b6062a69cd4890ec533d62a283e907d9304e2cc8c12998f0b94915941308663dac95e82c7059238640184cbb9f8a26a45d18ce2997316dc9814cb195a62bfc5718d7f15ed32863b18a7a8217163c0854c5b8e9e380262cc2e71c99313637281a31db131261778e4c98470bbc6c14c1b95962b74588910314a5304e02c823a97c722cc5ca45118b3622ec28846378c6e34e25e0d45d0ee92ee64438bc726692e5e31a922696fb012c11d4b638c82208c867867f0f9a3bb4511919c956f17a48474aa7a50e33bc824498f97c609341c18dea930341c453747658b2642da342c5931e4d197e2f691bb0c76440451345358a663972297c5b320b113d617685bb0a6a2ada249c21f1099117e8068b22885f1c645e0414194ba2164a8c831124e2516205ec0c30b5e161c007863d10864f7427a80bd0926288c5128a1d144e267c4c08ba513e62e844e58141068f251c53840bd81860ff42d0884b0926289c4e58a1d174228944f98ba5144626044cf8a5d0b4e00d437484f5109e16bc2d585630b0e29c405e87192b8200d438c884b07da2d3c23d8ca1271e0d1c2f28ed92406375c8c6917c868f00d438c82e1068e012205ec84f18da087453580bd166e05ac21793d52b4110be1fa8add0f2e04821f6c7190dc105064258a5d006a1ba42b183e914e202f60218a6f017a2b44522816b0f2e15142a3880d101214c402b873f1eae3fbc0f383ec817b010c286867d0d0a050451d8a630f2e19142a285470faa202429780bd1fda10bc22f44938b42212c52e85a7109e010c2d785ab10b22154188874b108e5464a2c93bf068e49bc24990130dc10ff653385af147629c42c385a10b5616bc2d380c309ea298432f850d008618ec8a589c7138a267c50f89af10b22154695821b0eca268c18885d70baa04441e983fd21c64224025926f14b1258e02588968cbf010c531852d0a8a2e8c4e281810c763c4453845858a1a452a27ac5a714d10d1e1728347005a02949d6434785ca00d46f583471ed64af4018434785ca212c017865f088216148ad90dd12c63da427a85e50a0e480c1a3926e92c70b9442588bf16fa1c645a793c48187169c53485fd0185225e188926e91071e5c894424d8692093415247e58172176c2ea80f50c9639fa3c2c59322fd1dc663689628e130aa40de900f054d1abe4978cf51bc511fe20687270b6e120c23f84eb18251a7e5cb843909020b0c3f287088b3b0b8460f872b0af7211c16644e78846164c736449f906a221c5488a3101462b04144849f158619247248845159e316c56290871092554a24fc835110e028c5608cb90c82115c8438ac488af028c5608acd0c82193c3288ac510862b3c9d9884b154e115c5118a311fde238460b8abf0b66307c29f88471e95115e31a8641158a212c4218acd13b6115c8128c1f05c21e742d985bd0d322afc18285e5108e2d3c98344579356252c3208ac510962a9c5488457157e14ac24f883b0b7a170455e8a431b9e021420d9137247d127e16882ed1212290a22bca9110962a9c5968a430897334448444319db21b9437081a30fb635621a7cdc5069e37140de82ab1b8a06f43138bd70aae1b9a1dcc0210f0a2d120fac3290086225c5378e1f112e28944f98a1d00861d3c35c8e5114ce268c245848d1742208470a88ef1e3a045e13e827b1669033e178846880c7026c2d380cf03ea018c343861b0c3e2dc495f80b71ffa1572031d109022e0f846a4809b019e104c00f91c327ce3a2c2ba8f5d03ea439c70e8c6d14b222bc1e48b710c6a15d46a4804b1142363444383b90862018c6244431a2120fa4424843080c7297403191208773228444388a7059e0e145b1825314e629743a48d6f2241045e04d80cf1a92)))) (q (q (q (ReplayFast.packedGroup 6 0x373c011437f8e4e0bac271846906fe1db421984650eee1c6a1bfc72705d644640de895308d209d438d8cc708d64db43de8ed684eb1c9c17584e3081610045ba8023228e49ba07cc0ad0e4e010c07c8275053613ec4578849232109d6056943d0e4e010c3038ddb04e207d67eb8b89219103e64248a5d2a7a1c9c14d82e5171238e49a140ad81a61c9c02193b304ea02b41e480f903ea13ec032800f072a1b8c42481ab14ba29c41dd843514f22a1c410837e886b3f2401d8821262d0e5642484d883eb034c07c80ad04ea004c0be800f14b229cc5388a5f03ea29b207cc275015a0f2400980d327661c9c0218395130210d44258457071203e45458a7d14fe2a049308a890fee11f6620916a87132c2c5948af115fe295c59387f70b1a28c44cf89ab135a493471095dd07d2106c85340f980860e2407c8aef161219ac56640f981f214045618abf14862b2c6738b510fed03e6194847d15da2b943a780f90fed11f6194847d144628745d087df0aee292a23ec32901fe423458343898cb2010c5718ac115e62924194908d144624fc1c48ebf11c5115e1e488231252028c7568aff14fe2bec5248059227110d69d98a5d14e2402c753837e872b211c05680d32766010c4248a5d155a402c7538aaf285a00ec54085f30c92486a1c4c99f00b21f7c3e2854c81f3010c5188a2f143e215c28a8af10fbe2bfa056c2750026034c9d9872700860ab4056898101f2003c425817d14ba376c6ef8a31145e252c4d58a1f03fe0cd41c494b115490e2618c8e1f14dd0cd600784571fd107fe52a8acd154611e457e40f9815a1c9c06982ad04ea004c02180f902fa298c0ff8a730fca2c220ffd3ab14e617cc0a38a7082fb1c9c3c140f9815a260439380d3055a09d49d980f916162a945788aff14ae163419a40f981a64ecc13a8727055a05f46ed80ad1302010c07c83e3031e21f45178a1f14ce19242f98d3f15f5063e68080fa82fb4a4c64b40f9815a034c9d982750e4e0ab46ed9553146226ac5178a1f1fd2089c021885528c60d9c64b8d3f15da294c3fd8afa815b1c9c06982ad04ea004c9d981ff015a11f44238271264e19a48d28ddb2bba39ec32c91691bb902b639380d3055a07fc13a8cd12766212405681bb0dc6418c8188c2727d205f41c4872703761b8c423874b0dca002c52e83950872118c6ed86ab0e8e18d46ac8ddd038e28c4517894b143e23dc5478f20815b1c9c06982ad10922e4452e8275002616f424081ff072a42fc66893b3108e1db420d8433087210dc6ed8659192e13e421a82ab015a06f4074802301f200c43df82551ab23c140e3874b18ee063c5858aa5159e09fc59d418f99a24ecc02184830a021b0c0c7921c89072e4466893b30086298c42a8a23143a252c2f58a8f0b1a28fa21ac2a1228e40c437140ad802612046688043055606f401183b300f602b40a9802b026e07642f3869d24b6120c3c983e90a7e28c4517899f1296287c21a8eeb17b62a4227ccddb00860c4414e89f50dca1b8c231874b206204b435586351f3229ca240c51b0816120a21ac04315e22bfc52b858d261d0f8e7138ae2855b40943cd8c1e83ff21249d5827501a6019439386e30dc206f40dd82ad0816003c009804314ba07fc5398a5f07c61d2478284e9090216f42d58da91cf6486a1f1c0430f2613e42779237090216f46d442ad801e4ecc1f1884914ba0ab40ff87490f26096412d8671275629cc5c8863e83ff29740078f6f03fe19c45398a5f14e24eac0218a6d044e1e6491b42ad8f8e437a13ad21704ea477c069813d055a29c402188491bb64ecc52e837f20150e263b687071dae1d1c68142ad827a1c9c1a888b31f8210e42d287bd25e109d6069813d23be4ecc0218849286d034e42280d281bb36dc2c483e90cfa03747e241dd946a272c51889ab133e36dc2c485fb1e6a30cc5ef8eb481a709740ee87270086297442080d304ea228c14d82ad10250d463938bc4855b4eac7898dda84eb010c0ee8a5d1082034c009825d27a222747eb8821104609d423e9487077509d602182ad2015097639390c081a71c9c2e180d3218208167eb88871dde4f42069d1df0e4e4eac6ed80d3012107764218727108a210452e921700861e1c60e835103ba331437286e307d20aac152804b05d62e4443090bf106a4f442c385ab0cb2376c64b87811462267c4a5854b1c69077639381dd08021b84393884514ba485c4308741217e409441a85870b56299432c8e7b1b22297a0eec8450e4e1e1c42081bb040a30741a89217228e49c4937827521820e245c88a5d27a2315c00987270b56188c23e843503ba18b412e80311a77492c69d4c57992e4c9c32c8e7b1bb61e046d98a31146a252c4d589cb1c6a3fa462b8e7b1b221ff271dd1ad1901387617583831c3a499470c4e1d85d60b2c89291ad034616dc66283a917e9386605495b29c2b01bc3844de3910e378c18d8e09808251826fbd1091b16032e0658e8a9bc7221c18d919a9b7f36fc52e47778eee40c45ba8dcfa28e49c26dfc31f1f7136968468963211135ce17588b29adf11a40508d7705e135ae0b0927d1421329e2d08d771eee4bfa0c1c5a1257e16040b08182912f225c42c4c31836e06a25c4c887115e3f5a1bfc89106fd2ce63248ac2951b399c3e3466b865217cc3248d2286df0dbc53544479156) (ReplayFast.packedGroup 6 0x242c2408a71137e120c6c382d900be40f4469854301ee009410789b31046089c90483c90b522992241c1970369120650f8b6123ca12e44ab83632712044c40c8279111a3e4418f893d256a105c46c88f511ba247c01b853d00be0b645c081972a6606d220bc8190532065c53888dd137e105a23cc021003a18c2235c5570aa21c2222bc5050c7219f221bc86f197e01c45eb44358d6e0a144774417923e06d2202d2bd23520b2219ad39b10324d4a124d53d14e504f61158131004503ee07c80d3276603ec45983352bba04f42d58f531a1a2fec26f8455137a06449d587e9240e165c0ba8c4e827b03ec19a95dd01f222cc9d980d3008639ec20282ad17f650e439085870fd2137c4de934314e204f40ba804b0492225c5394405866a03ec73d95dd01f24ecc06980431bb6101439084df137a1d5c5388a73082e04f428b90a500961fa418882ed054d101619a80fb1cf6577407c80d3080a376c9d9804309be11544de8757240e105c28b8a31146a1fa44cf89ab1396170c06e44059bb60cd407d8e7b2bba03e49d980d30086522455d8395109208d64c093bf185608d46574395aaf23104724433581f203ec45980d3001e212c39094891ea60ab4a64833506ff211c4c040fb94e20e544c08847072a1e7c3d089810f260dfc0699489120e03e439082ad1bb616f49d98a63080a03ec52b9471154a2bfc8f38b0a880b127c4d5841881f7298c0218a65080a33446e9843501f62a6452584f30b1a32ac66a44358c922124724439586fe034ca44890701f21c841568ddb27660e5419a818f080a298a20ccac116723fa20c7c87b031e21f2202ca31145e26ac50f84010ebe248a200c3d5149e2a743fd8af6866b4ecc1ca8ddb1096297429f8a31145e26ac50f8335208629aa1cacddb15e22b3c52b9471154a2bfc43e80850b1a28c4639894b161611e4adb437f86fe29c21c4c769228241aa1bfca7314da034c24b43598eae0f542388649029a2c2a07cc0f90b7a416217ac889029a1d7c98b885481f3034c07c872105ea487a0c8c9bd122e100431d8191029a2c1217ac2eb1146380c123c15503eb0d2412682a51bd600ac86e413d88aa1d5c4de85891cf64f7479b81f51a5903e6069874105d6341c07c883b0b0e170c09e800f0fd219641238e1d0ce238ec5ee42479cf61d5c9ee8417134e26ac518817d90922f3a09ec2eb1076170c68380f901a61d049ee8043027a28c4517899f1356287c0be87930f7a09d47308247265e4d6c3af8855232654b2123c2eb1076161c423824684eb3dac45f4247abba28c44d593dd0086376c73081f5009649c41888d2314e507d6aee8659145e287c518899f0086152453b8af115ca34ac574417d85d620ec2e185871a0e1d0402187030e0a106c232846b235a331c1ab88471bb6012c32c8e7b2bba15ac2a48ae2827b0bac41d85c30b0e1d046838043027a1e4c38187050836119423591ad198e0d5c4238ddb009639ecaee884910fe297494d837119d22a5a09ec17d108e39ea07cc98101a61d049ee82eb01f250f45e38013264e04f44258a5d048e18d49ad81f5145e2d044528f03117e503c6408f6b0752141c5c28437054a463c8fa84190bc9091e99380f913024f740be8a2f14e607d64f78a1f277e26040218c2b261a2154188934d2a5a50ec9388b691046012c17a8a69200a298a0bec87b1102376c0a0c35f117d04f606980f9287a4c9c9df898127ba010c32c8e7b2bba29cc21a8855144628744cf8ba10a9221ec0258ddb1e060d5a07cc00f1cf64d0c02193bf08aa26f43ab95dd0b12330458e8b291616067459140d380861c9c06980ad01f204f40be82eb1c72138c123865903ea4d0c13a83592bba4c9c73d9231146228bc4d58a1f06fe353c10f912524ca01ec9f3856d02822bfa1bfce7b2bba19645399327008648c45188a2f1356287c7308d3f047e2a821acc5bd1d1109d6443860b27b907d6056817d05d638e412386590e4e138c06980f9027a2604021840b08d207d49ee95dd264e39ec6ed876d10f6106c2328a31145e522c4d58a1f0ad6215457f42478e4e05f405682eb09c638e406980f9027a2604007884b081611a452e93dd03ea1db420d8465291632bc1238aa516522bc452b8aff162a021420242479bb6091c53485ad14c5091e0218afd152e534c1b8893483eb1c9c1759119037a09d438d8cc709921e3a0bec0d301f204f400980ad0086091c007884b02fa102c52e93dd03e9091e06980f9027a004c056872706b2091c0be8389081639ecaee8435072a0dfc755443580862bbc5768ead1c2d0dfe06980f9027a004c123817d015a102c993872706b20e244c085f306fe0e542bb892915f61d3c0fe440b915e43221cac9811cf60dfc43d424781a629cc06980ad048e22bcaee835901f204f41ca8e3905ca4eac4c0837f00d621ea200cb090c762c4a1bfc04306fd0e560218e7b24620dfe5188a2f133e287ca37811a848f0d6406980f9027a004c4c080ad0e4e010c14d835107120dfc53e8a8124c229fc53a85f3048d0dfe538837f152a28fc54c8a97153e17cc760437f9302298c51d8a65010a16346398a6686b3034c9f240f981a61c9c1ac80f9015a0dfc069872700860e5427d8849155907d675381f481f302b41bf93e101f10dfe39382eb09c60dfc03286e30dc206f4205840116ea)) (q (ReplayFast.packedGroup 6 0x217c0ad8719285d056e925815b0765217e220838b04a5214ea06855504a6057c0b1857e84a700c45ff82531b3903764e580dc8d0b02145628ad706ce1a1241ec79918063c423fdc5a301a51fde8b98a6a8fcb1aec56947df94fe14cc54046098c1229aa3e3c799111e2c3a3e2ce1315d508361068af88f872b4c56a8e9714891e6e4db8a231462175c2ea8e432bf91e1e17590c701f51e164468367010a45c47938a808f0722445328a6714c22ae4531478194ca0ad452c8a3b14c21f0c67784e68eef29fc5408a3d0f0a29ea3b7c6b12089039653293e514ce29b45388a3b01ca29823aacadb15f22c145288747810a164c639445fa932465a1acc7570c920d6458441a19646068422f8f951abe2d9a38dcb2315fe2b849f88b2714ae03b604280ec8dd7145c51e46c9958a190456046c3919a370a35dcabd0a2e291235accfd14e106762c4819c86871e4c1a1469d8e4610a63c58be0871310a432485f30aee21fc6fa8f1b1e3a230c4c8838919d23f1465d89a909230fbc42943898d6219242f986eb084e0e242488c950baa1dac4c98a2721611a4652c8a5f004a223493645b185963bfc163436da4ee16c41b646398c721d0a335c59913a1197e93b8d488c7f2e1433895991dfd18e6020907c8c632e84724462d82ba0c3a158c8110c823024158856c8c4742049ab887e84530f34114927a8c23298c0218a6713463be2305c1bd08d61b9a303c7210bf750f430345eb9a1a0b845e491c08b9f22ac0328a1b1dd2212492145a9911617b470088590baa175c10d84ad022243e22d2c2811c790bde2eb82f710fd154657185e915e9150e0218b231996506222dc45b1505147e0208b088a370d9ca38923d158d06860d08afe8a2b2d04452887a8a0f349454945018ebe197a26cc4d915490a6627c8501137e0a6227cd3c710a913ce0c7884b0a7d137e37283e116d5136e6958ad889b3478c54e44c9869e157c2079023055512fe1a4937a897b00542dd84f50ec6228c5fd44b98b763c3468c815729bd127e296915682133314937867117ba068c0ed8d4f27ce0944187884b024a042224bc2e12231120e4568ec287ff0ffc2ac448186924b3a028c76f1f5e1ecc4238749097e014479142659fda09921a9cb091c422bf2196c32d0bf217dc46e432d90b22154196876911b90a6657485f3160508363588af681831fcc3fa87050e06146428f8691234e076205ad44f13c501362f68a68804f14cc5324025804e030405a8d45004a296c41293e1251d00960128a5f004e02d45e888ab0b6624f418f881904f2351475e8113052a012c475893d063e206413c8113052a2e049d58957143e296c51d8a6d14ce37841b8804d0d764ad4106819701de22dc2fb891b10ba1da40da411394b60b5451d402794d2044c3e58025143e206444591b30e960d4c362829903563cb40f880268533044c1a98a1f10320c7c44588590bce02d449e82791b0e0a64025872305a22f2c144855b0b760f247c28ddb004d0d4e50f888b10320c7c5cf8a67143e222c8d982d9908e0872107c2d51afa390a089ca6914e20c7c40c8a1f109e4f745cf8e1f0c2102d649e8a1f063e206442780b5001e0304089820f05b2105c1a98b1327ba387c9b244178bfa222c6984353915a2c347c2917515360bbc48242d9816a287c3628113272a0c7c427885e841f044c06080b5143e0c7c4278a05041e1b1442f420f943e206418f885923661d2c007893d05120bcc57487190dc606ac6c382d122ea11a445680c31d5a2aba089ca63018202d40078a1f041e0b641a99027147624f408988af06a620f42d385bd0b0e2e8c40c805919ca3d6c53043538e3a29c2107c0c1016a003c49e8113115e45d4535411385a20bbc1f940b5816a03060128a5e816b030450f8ba3063e206442783532bba02d442e8d31110e222c502933b0a5a1c7410786c5022608744118f2315ea10e418d84da86a724f4137835305a20fce18f881904f20a546cc8a6286a7287c06088af22ea29ac16c831d9d8629c216cc889297909be457822785de2dda060c0c114cd02d642795dd016903060608025127a206413c828905e6089c55f8ae915d6208413787231f0a2a542f88ae7204e2f4c523865905aa3f945c08aed03563ba2137caef11120eea113ca1f063e42344448a71041f0c7c50f908d110e14b42f98a6b143e0c7c40c885d0e9624f45d187230dc21b8c1f481ab0a8a361c2c382d1107907c64108a7127562c5c7c28ac88183030453641138eaa1da43b58957127a0c7c13c8e8f07e61ad436480ef03e20c7492840c1903209e441086b1134626ca05ad1db1a61009613c8819143e47945b0874b12ae0d8c95a81e1004a083c362821d044e22340609389022612e47c8839305120bcc13785c714da02d4336835284df287c8f28b610e96255c1b192b503c2009410786c5043a089c9c4881904f2299c53685cf10423a1a113c3930e3a1ecc7c98f231e0a008425e824b04dd030650f831f211a0302107ca1f16c2206413c895706c622347c891e509724e24089893d041e23745c092b5123e120a107c02507260a24168820f14c60f2453585bb1ae1083e50f88d307260a241e48a6b14d217045c14025943e47944ab83632712044c5b084b9256a206413c888d1f220e4c49e831f0512105c01b88dd11b2235448f893111ea) (ReplayFast.packedGroup 6 0x1044208843280e018c00a946109722e7653880eb94c229a451d806b14de299c52f859b19be30040754b898afe2e145ee858102c648925bbc5b311562fea5b3c641186a42140e24b5f940227f44f38ba1126d2d462c3804315a602346398d92967720f45384b39a8124492594d40d1a9e49924e7d5ed1d1527264e489cf174a23346dc920104e229ba265c4cb1ffe060a593d1bd159d145640c851514f12c76456804316923ddc6538c3b1b1a103c203946c932f20545274995962e2054591497b968a25e62dd82ed1c29253600a84f491bf16445ec48bd9fe60e32436cb1715ee3adc5858ad88cf329c4a308a5d13021ffc33c89e9146621ec43e89011c1e18ec5624679a8c21ffc5368a5d008616844c088010de21bcc20d81c70afa160431a816100f6545c3338a311316252c3388cd128d1143e3388f0f02be3862095c5b7008221b4961408781b239ec9188a3113ce4da42158a33174a3cac51789ef135e255c4d58a35100a200c40087ff02564dd43e98cc30fa212342458fa52b0a1cfc46a90e9191e2b4c0f688b701e219e40438f8711bd098e40087ff0a1a40cc9658af915f62e7413144a79462279c06f442b90021ffca708af4878b199caf5425d8082097423f83c50025098e0b9816d16bd053e45d88d912f622f4215807d129903ae286928281070f5c26e8ba50f321f4c92287d104c6129c2878995132e25e447088bb085603ac0b4836b0106053a2ffc0210bfd2c2e40188011de12c2638c8608960f223c43d4affa81a156a101c0211082080a579ca4d2b52290a578c719159f4f045394abb962a20645414ab9805e00aca604ab1aa6229ca556c7ff27ba21ea418cc3b10622f2a501c50d1406330a552ca49158230945694a998b2228ea547c90914751bae3758a78937f2ac452d483191460bc2268c04316ea103c37282a30abd0aae2078bb481b326fc155870d090a010c06c84a108da211420784071082408c5f08da309a220c461646eb94ea14563758a7e84a7293457a8a9b010a57da06cc04305561c34af28041137e1ffc06c8b9b114621048548b9318762604168902914d21a3c0e3884514ba29c444785151462252c8ee8a5a81b3010c155870d2bca01044df87ff01b2004c23f902914d2296442089811086297c12991751796221c73d887b146e23344228a8194ba10367d68a3a84a70104420898100865794009847f07921ffc17882530b421a3c62681d50586101c2aa8845076629749e880e91d8d094e02195e50ffe20d49e8884510c2218c52e86e30ab606ac0258d530626094a06cc04305561c34af28041137e201462c8a711c9a0b44540856301b240a453486410d1e071c52d8cfb14bd036602185bb0082103423f80d90ab92a0652c8043151e2a0452f4a8f8e1a316452d4a8180860aac38695e527a239341688041100a0d9c540844d2052299442088431dfa26040358ab10dea071c03d87451c8a2dc2540c04305561c34af28041137e299453083c5878a11fa4dfc60905561c3402089bf241e31b44838a77a1fe29aa4dfc043008226444df49f5948a1c5453849bf8e1a1d0402195e51076307c1768a5f135b299451d8a690a2e296a4c8c5b718d90aae53982ab278124a621f8e9a8a23108c6a544d582ea396c33f84a709aa144244ec5b317050aae53988190e1a121402182ab0b0e16dc2d985a1113a23dc534902914b2247c532892385d6138c5e3804310061ffc32089b9146226ac2b5856d083601ec74d876d281a2ef41d4912c923f010c17589811cde376247bcb8b14b1227602182ab0b6629cc84d889c8c6f295457e8b09154617b431b489d80860aac2dd85a10b6616dc2c38a73103223dc44e49178142010c17084e31a9e4494932940d054e0b84050912500f6010c40187ff0c8215b44d58a311f6e297419fc33f0d3923de52f8a6914b2298451d8a65014205d4320851714da296c2118d3705c2299c74e8fcc913b010c2dd85a10b6620643868a6914b222cc8128a5f1476296c28b8a64855723dc5c180430e1a0ef441d82d1106a221c5398819100a227452c840f080e307c071818d14be296c1b3891713021e3c558822f0446071c1558d9d2819245e02189059c223762293c043100a3db4038940d1bb2008c4c08527294123de386883b106a29cc40c88f71ae6296247bc04314e6206444e840714b21c3441a88ad0142010c34e80710ab64fa4877812903760ecc03d870d10760b4460f88d3146220d44438a5b00d6238e61c8a5e91a7252c52d929114bd22968c38cf720bd2276386889d107510a60218b3f0851227638680430dca2964150855c912f0b0c1d947ed803a4cf41128b6c8dbf578c9be446d88da1286021834f09411a86021840f0042007c8484527838e2ac2268c043069e1342275c77514b913a662e84b51ce200c2268c4a110dd021e24488030ea6323c2e8808689432f5c0218071094113260f581ed00fd021e40288d51da60c240f581ed11c2021c45b446d80860d3c2ac855f00e22f8437381bd03760a8c011940d10de134474d87ed08da1a8427585268943132436f855e8783183444b84a109d200b435286a70782498a44bc60d2531132603884c890bf087442a430b96be3a52129cbcd0521056e220843f02b6503403888530376094c37286e700561bfc8188d9d061655fa0adc441087e))) (q (q (ReplayFast.packedGroup 6 0x29c21c8c8a31d790c2e02185bb172a1c64431823f9a86156a118c2030746010a06ac20300860e8c02185bb008218744508fe70ab2332406a93131ff5080e0758a65047e03ac02187ff14b628ec1c8820300822104422830b1302297456b8ad506e216cc4508649107222141688a3112962422101c3911476296c0758043100a1ffc5588203046216cc82c84a11462063c19288491722112c40a92a4894302144a589ab216a2af43b28ac28897010c2d99059010a213422583d50f76164c56c444b808616cc82c8e11100a22746ec8cd10e320ad485d423194b608fc11843919476296c11f8843108e212c5588203072208c61188b148723297402187ff0b664164192853f1462252c2254325808616cc4c0889d210e27aa185ca3b108a297402088411302210c40288030b260c946a6830b0c92147a192c84514ba0dc402088411302210c0218803064a0e442d9847b11423d1a23dc59317620b44484894f12e20ad44d343918ffe2a0c73d941a864b01040218a5f0a5e228c0fac15505d607d2185c8050ffe42d467b8900847f296c19286410cda03ac401823f148a16444d389ab14620c2c020884128010c2e11f83250cda08c4570423f864a190433680eb01b2200c3ff858f047e2ac4101823114ae19a44d382eb135628c462a887b14ba212438d80b3130108fe2c7864101b2200c3ff80411082210c422898114ba0dc44428a31145e28cc51a89ab13de2e944e589a7083e190c11f8a7114961224286888f0ea63e9c1858682864b03ac532423181d608c45588203102a0c9451d851714bd0c9640288030ffe2c345268ad715ea1a1456280850b262c046de836725223534423851112964d645888a310142188a118c0eb1562080c593823114d203ac53282eb090a200c3208325146226ac1c8871908d2247c2c389228723237c5ec858f14890c964dc8c5504e22602118c8150ffe2eec429899d04964cbc56c850d0b2631e44d589c71462452c4dc837f1605080e53988151116223410193dd27a246f45864203910e010c2d99059106a3ea49d940eb84062ac4101877901d6010c4188b0904061de411880eb0086168497f8e8b139e49f47168807008603ac3bc8203106208c42d092ff1d16273c93e8d8b10c63d1c4348e2d21ae211442183c5072211cc12f8bc900f6297442080d914e211ec53682d100860c945008b5f12963bac550447b808603ac3bc82030b424bfc74589cf24fa38b4534432593020c9453042038ef203ac02185a1090a080c23d8841108a0d3c250846d1b16368c38c89be88f708c402185a108f6221c5fa93b288f703ac23d8a5a8a4f16845e2447b84061de411880eb0086168423d8bc514d229c45308a3b008616843ff8a6d0a4e0bac5e58bbd0ab224842f392a100d620f2293ca6d14c229c4534850d147629cc02185a11166297c61d89c9177a4bf468e447b846229c453082030ef203ac02185a1100a384482c900319a22edc52f802106ce33e4293847b14da20bc6e585bf1759149e02185a11c22400c0de8021090a24a438c8dd90a4e27825e2c90f1ae62e525dec0430b42023c36e8e8b139e49f46c593e90ad116fe03d90bb0c6a16fa23dc0430b42384480180e31bb211ec4df8fc6976f010c2d0890f17921c244598071200624844dfd5f91d15265e1b88a5c8407010c2d082031caa2b3a469cae1102a2b62429c99714ad19e672182971dd5092e58a88151619080e02182031792221c3bc823100c61ffc459884110862e72101cacf01d608c43bc804300c60b441759461108226044228a5d17221ffc29f88d3038e28d44e58a2f13de28c44a58843049619e4220843f0b42296c775807b0afe199c015874510a60a84a0681a903c2080c20985590bce29c460d8b6914d5234e40289be8cf31de4021823100c603643958bcb05d62b3c4208843108a19e2429c0430b42362c265855c8ef3010c07587630ef24f8c5584779808603ac3b1823114e2026c3ff8ab1108221144c08a5d1722378c43e8a2f1466255c5d28429972203644028a5914d229bc5308cc30e722edc52f423181d6010c020823107471d8c5584231808208c4567424b808616842c081831ad615f2118c0eb00822c7466880430b4222743918d6f27a22ac434e842900e24c64745807b14b6297c03588d3146230e2075c0430b422ef400a80eb04620e8c1258723183e2ac21d1c04309720c6c17383b4849708c40758bbd07462ac402182e5179616842428b890e1201c4052818b0dbe103c2ac84cf0dce06ec15194091d3610ec7b580310ce2092c23943a3846203ac02185a1040e03ac558435594ae206451e426995c2206453d423181d6010c2d08bbd113a026c4748fbf0462362c8848ecd24c6103c67c86a70cb600c455882e1281a214c7ce41fb80620e147cd826900ce04c40fd830e84d30e8c05b8efb088908c65de80eb04d2010c44e85a111d2026c93b861f0d0e183430d8b710462213455882c385c206f488e4231808616843bc823105c2182a118c7791092010c05b83550aba101ca0481b9046109a602185a11f7e23a444e809b172a2fec61d8bc904d24bfc0a59277080e1b747458ea3058652840d481f9109903ae02185a10082501c075861d11423efc13440eb8082210402185a1280e210c00a87ff0972518407586ec977b010c2d087ff159e) (ReplayFast.packedGroup 6 0x102c6e346859e8a3baa294c49d11a214a2334c14b077919966c18b9505de22ca321c5a11c220b848018b39080e2482111c1b92a22088c0d441d398762f2c343865b0cba11d4018825503a6367417843738e4e13ec1b945ef8e4e4d142f787fa8a1f170c8bb44d790521c3c4f289ff0dae37e426b8e8c87a320a438786b1136623b48f889151ab627944ff89f3248a0f444c98df909ae5614287425184a2563a311c0a713be56ca2efc74b07d9174601289a88b933e142cecddb1fad157e38c8b7a8aab0fd45d58f548aa711dc2b0451f8e9e27c45118e510b922152034c0a1278201a228ac84f0a2a2aea288c08724f110ee21d8dee8a1f1e5472891b71e561f4c1a2867489df0b8445580ab16ee551c8e044d191162054a0f44bd92c62162103c3fd040d03764cf89ab01b9121644388ad181603e48104475a21226fc6c5446d8b42442459f862e88972e8461e442ba3be005425c8c148233209408c41279156383405640518e4632e40508f2d13ee0144426812706a6075477e84e925e642f2093c0a11e5a27dc0df822b044a049c1c38f66824f1c8c09384e91b9110a60ba8d1e8773010412e80ac86af56ec0208b2086a72fbc37143178f321c4c4ad40518e2e0142185cf6f0e921bf484e401f8086007c20783b92386157a118cfa51f7a05c20d0c42308e903660f581e70171021e0d0804114e2021c0218e0d0342210442188450c120a2452e82210082260422680d90a7a20143ff8a6b14ce29bc52f874d091a12244808363146228bc4ed895713de1d4c5b481ed01de0c0c18b891d00361b444bb86748443010c2db8e550c11068602180871c1a2b3a08ac72311ed03ae44a8a0281bf2a4c5228ad315ae2fac55e40d584962674469858f14e6205475b87ba810f03ac24280430ffe035406f82e1010e3d4408a871903422104421884501323c0c509940d1e1e1bfc1f385551072501c44388a1173906860438af10229058e0a982c8822b035404380df1ea20b84075804318b2307c8128f030b6604544598e6f02c606841ab8be11ee213420d0c0430aa6134456741639e063d441708485008649c49bd8555281a0f9c787843d03ae4eb47b5803121ba054c1e1411581aa037c81288870086307c2d9858701d6021c62c8f031ea20b8424288030ffe2104421874110ca260473d82a710f61554a068a31146a0f9c4d589cb08360d4c2b58aa515e9021e06a80df05c203ac06c84850086200c3ff811518b2307c81285870b66221c0b180411082210c422874110ca260473d8a5d2a2e0a9c9a88a31146a15544f389cb08da4da4a1091670e9a021a0b1c0d501be045481288870086307c2d9858718b20b8407580d902c6138c0d08d4f224a22cc93293e71cde1b7c1538be1099e13420d0c0d501be0b8408a80d901d6307c2c380430b664094443816309c63164242947f0d3a01c489282a700f6431409a822114da06845698ad7122e2af2110c6350bca39ea0d0ca65204a221c60f8587100620043ff856d038a26ac0e38a31226619c20b1c80310022674125899516ce234a08ac0d501be0b8407580d90086200c40087ff0462088408a8723133a092c4ca864111a649cc2c789ab038a28c40e38671170a0d7c43f88871992143a08ac2210462035406f82e101d60364021880310024f7408a8b2d108e212c08389810e564d4c4fc86350cca177c5569501059a25742af8a311466161c0b18dbb1ed6279c5d293511cc610ac3a7940d198602a45a58ada822b088411880df01d60364021811512f2039208ad3dd10021ffc4ce824b1776265489581a10f320452110c0d501be010c5bb872b01be010c4bc80430b66037c70880d516ee23a411882e101d61214395859d0e12400c01082c3037a24844268cc5222e101c2358221281a1d247338ff3151a13bc45e895d263508c606a80df05c2010c11885b3175d08c606f8043097a03ac4218e7b108a297402088411302035406f82e101b2200c40087ff04064f44a8b8a31146a26ac4f389cb085629c453686f3038e2e1478785b100f64f9c937886517f6161c5a88c991549080e02082e11146263a06fc0d501d6036406f8ab10082210442188451302080c11883a31cf64e6c1858263148a2b4c56b8add15aa2b7c56d82e50b22223c9178c4518e50e8e02080430b6623a4450861d1fce20e42ac872b0d421b64717430b84062ac402088411302211442180df01aa03ac06c8803100239ec9cd881d04c6501c2c3886d26a20c2c5268af5221a2c3a185d4070b0e228c17280411082260406c80430ffe2c1c447850d146628d45d289cb19861f5c341874b04be059c1e68bb50696103c5a286e7034616c2131ca5d13021ffc9e89517146228dc4f388cd08562a04a10423184062ac44228a5d008221044c0884301be035407580d900861ffcaf28b9b1cf64e6c9e89517146228cc51a8a3713ce2e944e588cd0856508476f8a7104c63eb476385d11495080e06a8ab1108621141018a5d01be1ffc51d860914b229a4533871917822e6c52f4203808616cc4508b950c11037e558804301aa3b2c44380eb01b21ffc0208841108622844c08e7b10f628c44f386090616037a06ac0eb00861ffc10180d504620104420884313020e44a308763031e28cc5d28a2f12ae08c402080d50086080c1c89461108a297442089810852)) (q (ReplayFast.packedGroup 6 0x252c4d58e3501de09fc489808b010212847a4408b94ba0d8c1c991750f06022a077ca971a8e19248ba94d880fb296c42080411302224452e8b41146201f45378a6313b61f22040ca53148e442c527407d820628ec52e8041108226044488b41146209fc42183930942020403e8a6e810339cc532407d904a0b4452e8041108226044488b411462252c1d0807d1086299c517827f00863c2416a89130d8222e45198ba5135e255c1c9870d010256143a880ef14c50b5642189a2836307bc0f38a730106010416a8a711086299c52e82890726040c02088910362010c183865906122104a5a85870076010c1b188231d5a2bec56985cb14910c2638c91ee860f010c4488a5d008239cc38c93d3007506c6144810311420104af2861d0b6606c438c85591d9a3d1c2ad83a3026200ec8e18ea326850b560f381ef14ba0c4c13c836314e6020c45080410476224416a95e51086018c30e85b30e1a299c42085591072156c1f482d1009629ac40e95f3128224ec4648ba1215e3f7c57d42d585aa29aa17ec8cb03810b56021889114ba010480c8a630206010c73288a10b4e20e4168810311220c4c1b18943127a232c4b4839b02ce3f8c53382ab8a5a07060e08a6084771bb453941ef908a29ca0f3ca73108a079a0a7caa3154229d454e8a3f15262a5438a86b3029d079e539808314be072c0f78a6b14ba072c0f39035242639cc38688431082010438c93ab0476268c0218a5b13020dc45388a6d14de1ae48f8867708362e5a11dc1030c3a11d20f7ca731086299c0138a730106297452f81cb03ce210c533810303de08ec5428a4f15b22bdc54e82d5121202142c98f328477376c4218a67008221044c08103043229943248a7105560dc4442823b14610aae5508a3f1526457c54f423b9086299c324810313562f642c3854114c618740d882ab0ab1086638c83bd1e0107be539808314be072c42188411142501c14d858714d6299438c870d14ce298453781a114d9079e53582eb20b22284020824d0d3606145eb86608397210c533884114ba010436281cb0a5e41644a9905b05d60d2402185870e1a19640f781e704fe12046328a95152643440d5804b0aa907be82d895320b20bac36281031142010425f872b049a3c0c34d822d0cc107b636281ec83cf1c342c386c503ce07b65698f492b9a2b8a0f3cddb0e1a161c021804113022974081864914de29c4359874d136623b433b81ed145e27cca4e81e7166d072e362884314ce210452e81030082072caf280630c3a16cc6a2870d0ab2484c6ed83e914c207bc51e87df14fe11ec53a41ef80822604421881d14ca14cc32481ed0d662a8423d8a5283db1b146ad867706e243420e5ca5d14c6010c4218a671082040c020852d039628f45298a55166e27d413c86b30e9a356c4118825149240d451f41cb94c2210c53380430d8a0104420898118da07b473990350e564ee40e58c471e3107b63628c6d14e2299441181cb04f229bc3a689d28397166429680430d8a2a245aa90d30432274c11d89d7050e015c0e540ef8e96297407781ed0e7207ac75c85db0c9a192c2fa8b4c83db2974450830706120c445c88c9f1989079e39e873f0916123424481eb03da079c0f788ef13360bf445d85f511810bf67c78b330c9a19da0f7c28705fa22e4442864d1665072e4f688ef0e7a1cfc142848d0912079c5a341b19142579430e85b310de1b642ac414f8a5a304a081c8a10b8220e41778a5f008229c40818a6b114231bc914809b1ba2551c42288911bb6297452c881d1e31040e45085c110720bbc91480410136376c5389547108a210c5ca8a5d14ca299c52c8a5f112200ec530831714d9020e53988a100823c542de94b510721c9c081954705de48a45388a590c124eac0208a5f1122020a081ca730b7a52d43938f15008200e4990940714e2297c52c8a6d0c12224441080838076118201cc039108a3f2a01cc04114e2210453780411e2a16f442194b50e4e228441c82d12756020c72a884114da26046cb870d14ce296c52c8a6b1476182413b874d0206221433b845f146228bc29c853b039607244a589ef117241cc01c8b32820716f4a5a872714d61d3452d8a5904ee18240208f151086228441c82d1275629b44c08d970e1a299c22686490c9629942c189d7127606c48368b7907d206bc2e98a63134632dc1f790571366053c4f889e51e72220c5b4810303dd174e30e91088b0727b447785d31105020e78a93ab114216f441c82d1296a1c9c386884314ce11343368041108a210452e8b9113021bf453280830c6a29b452f8a71275624045188a6b1296279c4da841b0b0601eca344083910a28bc5198a3513de29c45378a5f112229ac5368cb511061d340418a3a8dfb365c2998649110a28bc4f78a7114de29ac4418a5f010e224417c8a5a8daf181c4598f528da3212c07d90208923208c4d489ab174628c467184910a91037651880dd14691a8651789af1462267c2fa8549021e175a239cf1d1e362cca205c5a1115a329c265883488072fdc47093f48703371c6b68d090e421a2a112c2e50026102c03185a1171202946f586a10afa08941c08f691ed61ef4aa642258b420294350857d124e0b945e58b99257a568c01894091cc6100c9be8b750046089423946a1a5da229c33846238afa16040b086228817) (ReplayFast.packedGroup 6 0x1e9a09bc88b109e14f42fe8a2f143e037453380c90dde20949d5810d81260af206ec8170a7a2164007884b2a36024cabc40c98bfa222c40b8a2f143e217c39688592376086c51a89cb135e28c44cf852d0c7617542eb84ad0222014c3d38abd24360ac452e405395b233fc87c403f945e287c42c8a3105e60beca0c8fbb03850066534888b0bfa205c29e8053001e4eac533863b0192037409b80191bba486c5608ac913322b1a00cc13701ba29a402981650f9614f40078a670c7614b49d5844d111617f440b8a5d05aa288c50e8a27174225bc4e5887b10fe3c6caa885d50bae521427081450d622ccc489890d007e03d400c810d08061a0216aca69111603742fe881703c904de06e853d00a6003c0648a6902ca1ca43e58a672756222c2fe881707262e2c7ec8fd7264e297409b82d50c763c6c29e93270a5a288c513899f1356272c1ad958308023d5c3588e251036239216ac88b03c904de31d852d111617f440b8a31145e1a844cf89ab143e152420091bb211a134416a40dd819229a402981650e521f2c29e800f14ce18ec296884f0c524eac44585fd102e03741c985ef171622b42e481030b0e04dc5188a2f0d42267c50f930f0a9246ec84684b705ab4a9c02c8fdc826f161c31d852d111617f440b887b0f26346c13683bf076e1c9401182d50e9638048498a1d009625bc688813685ab0cbc3f940dd819229a402981650f9614f40078a670c764eac44580dd264e05dc2fe88170a7a28c45178a351356272c7f481b18cfe05d47ee41778362395a06ec1650e5214f40078a670c764eac44585fd102e170c90b951f14ca03740d840c994d2014c0b287290f9614f40078a670c764eac445884f0bfa205c2d581770d8a17bc064920f2a3e06c431d852d111617f440b8a2f143e26bc84682bd226a2b2453c83650b510af653a8dad1521032642785ab02ee17bc534805302ca1f2c064853d001e299c31d93ab0bfa205c15e8a5d2436297a15ec63b111617f440b82f3036228bc50f91bb211a28ec51a89cb1462267c29685970d42151468284b7254d06c64248b5682ef29ac0298a6d14d2014c15e85ab02ca14f40078a670c7614b444588170d6205dc6ba81b105f2297452f8817046a46220d8ca6900a60af40b285ab1aea334429e800f14ce18ec445884f0bfa205c51f8a9108ce341413189c482ef1ac4534805302ca14f40078a6727564b0444585fd02ee06c215ec1650e5214f40078a6727563f649078a6d14d61ac444585fd0c76205ca8f852d056221fc4738315211a415c51142b1911617f440b8a2f04c7287c0f2c84910bd059629e80d321b1014e427805302ca4b0436b416582ca29a4445884f0a7a37cc6ed826303ca03ec14fc8492041098e6ed8df302ca014c3908a69111614f42fe881701263f647eb932714ba212c533865904c63c8c10e885f03fa288c50e899f13562e84ac1811b10f60ac480442638836079c11ac8490439079e44585ad03f90596029872114d2222c427853d0bfa205c0698e990bde024c96093271be6376c2e48a5d109619648b4887b0f261c0c38284651899014e3908a69111614f42fe881700a6034c04981e71be6376c532951f0b1214ac15e884b22d226a4533887b1c0a05920f3c72106a210e47cb876d0e0e1f6c68140538c7a1c84374844d14d2222c427853d0bfa205c6f98ddb03ce0e5407d884b14ca29ac5388a670cb21624695875f1446422c61b85ad00a6424a0f3cddb0dd2222c29e85fd102e024c5328a6b2a3e1624295884b14ce12440b2841b1e46087442f908b186e424c511805380a6275474841e594d2222c2fe88170a7a213c11a41778a5a17f40bb8a431d022a420d8c63b147a29d453c8b651a0904c61b9800f01421baa064c6c514d2222c29e85fd102e04c41b98a670a5a18ec0bb8a4305b62a442cb80591336267c13b882521262e844b78a23019221ec39785a882ef0a242fe91e503ca4d2a098c28914d217f46f990611b5a49a49a58a1d08962922081c8ad1e7d03be38c80ef05ca11a41fe8847017903be443829b2669020e536863b0be620846218a608103291c52786b105c501e6539883500fa010404085590086297c718808300f204c44378843108221143c6946114ba1c6485081768107012c539883500fa0104422884117f629744c0884314e2299c0418901146229a405bc99f0c21020e4128ddb27562a6c54a87190fb902065398839106a01044208081016e020c52f40b780f2447c14f84150db221ba041ca73108a297402088351082020403e94610e1a210c0778289016e020c38c8e8b1cf6098c18440ef94e621145398839106a020c36c886f053e2962041ca73008220d442080811072020c437829f23463d62041ca73106a01f426690e71ffe468c5fd8c0d13590206098886f0db21e3203eca7300822284041810303ce0e4c0f781b1047601f430e85b30ab2156c79d84c509d901f65308a59112229741b181031142210c533807d17f60b842c385a7010247648ba912500f63c9c5324081914221044218bfb0b4e196453380411302010c0778a310102298a077c891011715dc5324081933e22848128bfb0b4e161c170804102061cac7818a130096152c1fa8a6a80fb2284420884314ce01044c08043112229741c9810300fa20e42c385a70cb2376c2798a3113b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc04181810f006e03dc488890b11b607ac0f180c715b9006e00c8a69111617f440b884f0106288c513899f1396044451686d70036212c52e8fd71012296400c8a2d0a7a213c36b8e31102e29a42fe8d5482fb29ec02c8a448223020c50e8ba11446267c00c8a69111614f440b800f14ce29c4296863b022203144108d2c8223213c7b288b321461fba05dd3d31fad020e00c8a691116213c2fe881710b202ec0418f651166428c52e90a11b2902ee00c8a69111614f42fe881701760ff4077885f1092085c52e40ef909e03bc5f140bb902e212c4238732810729a444585fd102e213c29e88590106034c42f88492431020e29e800f14ce29a40418adf14d214f40078a670c7614b444585fd14e200ce67f89c7133e03144108c428037299c53881810c76438c67f8a7a80334ee429e8a690036299c4258a5d001e222c40b801901263f5a00cc53d017629a400d8a67108e212c52e800f0e32222c2fe8817109e260400c948b1ca6359a00cca690036299c40b884b14ba222c7eb8a69006637cc31a853d003202ec00d8a67108e26040078719109e2d3c4258a5d1116036c217876d082231fc22084a50bca52fc0188233022205965a08a5a8223191c322888b0bfa205c5178a1f23762164301821b169900ce29e8019017629a400d8a67108e260440b800f0e32212c52e80331116213c2fe8ccd1a4628c45178311063e267c50f945723765464a4582eb054e0fa48ea40338b0e3bdc933920f0409006e05d801914d2222c427853d0bfa14b4019801b0e3245a40b285871dee1994933401b94d217f440b8033145e287c8dd863b0a5a26bc2ea84ad1116216410d85d7022228d44e58a3113ce02ec362816502fa0f4c00d897707f6165467f845122962c842d484590f8105f60198a31133e29a429680190bfa205c0be4165806628c44cf8a2f0a5a02ec00c8a690bfa205c0b2817d9c7e15120b2c7230bfa205c50f9165237500ce534863b0a5a171c05d8019111614f42fe8817057a00cc9d5887b02ca15141f4817d14362d5c8de810305de0d6c6fa811a82fb4eac0be94f482cb14f42ca8ef724ce059456d831b0f3222b456f403394d2006405d82bd0c7614b4362888b0a7a17f440b871905c621ec3c98ed70e0a106c26f81a300661d2c1f683e90a8a165477b926718460592019c63b11163c6c43d887f0a5a17f440b8e01211616b45118a1d144e13844b789cb0bae05144708b3312e624340198e4305f615342a4830787a612a42ca83fa85f700dc08780f480671e4c374863b0a5a14f45498a970b2a33fc37b85451546324401983eb01261cec45c850914e90b8e05d871914d218ec2968019111617f440b853d104a376c54985950a8a0fa4370874b1c02289c4e58cff1546024cac185af08622e5215ec63b0a5a1b14445853d0bfa205c4cd8ba3133e25bc4e28a230baa175c8dd885901d21d2c18880dd104a4eac549871919fe1b8c55185a901261cc4a72888114ba0d7c4fb830e81bb086c2eb81110baa12b443f887b1e3605142708b4c81770064534888b0bfa205c05d80dd14ce14b431d82bd27560b8c5498a9d153e0bec2ca86b1228a1c444cd899f1baa35a43b4876b174225bc45d887f1e36392c2eb42e394d218ec2968393111617f440b82e3146228bc51a899f143e26bc4e591bb10be21642ea85d7095a1cb4088821b00a61e9c56d88dd0d62258448982f904ee0cca171ca690c76222c2fe88171c862974171899f14460792171ca69111618ec7218a5d10f617f442482d5811a1e9c9b042bd94d20374533863b0a5a02ec00c888b0bfa205c37482bd0f960b545118a1d133e2e844b785d505c6087417d88251c4a390c597887f1e363244270873b11ca3ac448942fb95261e9c54e42e3909229747218a5a85ab22b438e888b2376217c3a587b31f261fcc4c38ee103b2069c3a442bd857a1ba431d852d1116213c2fe88170dde0ac4086887b1e361cb416a82e3156e2a8c4cd8e2519210b8e44585fd102e21648dd821b0f3e34ac3ae8a9d150a38947148b4c85ab18ec44588170bfa288c513899f139632b455b42bd8c760e4c445884f0a7a17f440b828905d6024c377810d056221fc16a82bd144e272c67f8a931092265a15ecd2b05790b5631d852d111617f440b8ab71546267c3cd42bd911617f440b884f10b246ec10d8ad9153a165424f8f62856317f440b8a31145e28d44cf8a1f13962adc67f84da821b2604690885e81bb0064534888b0a7a17f4007884b14ba037408682b10126211c4c093411682141a158ca691116205c4258a5d27723f5a086c0dd0a7a212c52e8a69111617f440b8a2f143e00948dd875f021a29d409bc8251fad0436007809314e10376534888b0bfa205c06e8a2f143e211c42f40dd953a209429e884b14ba29a444588171fae212c0078093108e3d3205dc01914c229ac53485fd1116006405d8a6701ba289c4e58a1d12aa288c4cf884b1722297409b88171a4a165498283f51eae14fc1ba85450a8e2044298810d0632123a086ca69111614f400c80bb14ce213c7a08acc817704dc44585fd102e14b431d955102ca16543d3899b1746267c4b789c51446175c33f91bb10b2043409d821b275602ea0b2ca93230e2af2086c6e9111614f42fe8d2b1b0205940868aa282cb18ec29688251c4a461c6488abd1336) (ReplayFast.packedGroup 6 0x3ec400140d190f6212492b40c9818e29a404a809f14ce18ec00d8019111617f407b9581150a2a1c088917b09a2483445d80d10e1a1ca453d80c91ad211ca068c63b1116034407787ad08e504465118a27133e272c3d38d0514f61edc51e40f7818e006453485fd102e025404f8a670c76486c52e852d0036222c8f283292082288c50e8d231092267c5d082d50e52143c5288df514a5031e00c8a690bfa205c04a809f14ce18ec90d8a5d0a5a006c3e5888b0dd21c7406380d101de21fc78d8f1d06be03dc8f28a1d109225bc648821d0baa1cec246848b022e482a07bc0c70dd2006453485fd102e027c533863b0a5a006c3e5888b150a03dc68289c51386287c6c08c9081ef18ec29682af0a7a28f450c883f141a0b2453f8ef700f612447bc40ef8c76222c2fe8a2f146a032450f89cb0a1e36b488d40d18c76222c2fe881710f6348c51a80c90652272c287911a818f006c38e801914d217f440b809f14ce18ec29682af1116031c3c9887b1a4645a419485870b2e28647e740c780361c7400c8a690a7a445492f841b03aa31341f08463296e1fb438f91df037e4c9c796874b03cd027e00d8a691116205c29e809e812b006c534888b102e14f404a8a67013f003c42580932715025600d87cb14d2222c2fe88170a5a18ec04a82f3013e2e844b7887f10f63c6c1ba85d50bae138407982ff166623bc39d83dd19221af445c409f803229a4445884f0bfa205c4cd8a1d10b25474188809e812b29a431d852d00320abc445884f0bfa205c041899b143a2164188809514f2027e17082a7009615242c38595248e2af204aca690bfa205c50e91bb111614f442c821b1386266c31d852d00361f2c00c90e305b638a41738c21157a16541f880030cfe28bc09f8e9481072e844b7887f10f63c6c2ea85d7028a13841bd401b803229a4445853d0bfa205c00d8df3018e0254007934301061b140778a31145e027c4cf8a1f14e21aa406891df1092046a077ca690032006c6f980c7012a020c29e800f0cb24d0c44585fd246221ec7be80f70a7a003c5118a27133e272c5388cff0f322b6c8ef80c4810714f4007865914ce4d0c157888b109e17f440b92350eae020c0868589089a03bc78d80f7144628744cf89ab11fe29c48718149125e10b207bc41704e103be29e800f1116213c2fe8817145e287c53882f503b9034651a89cb19fe2b4c0ee8a7a813f006c04a9343018e29a4445881727150256063801b1be60064534888b102e14f44278095013e034c38c8ef70d1e0afc16288371166302c5388a5d01ee3f5a04fc09506be14f453485fd1116006400d8df3018e213c40b902106fa22cc538809f1d4a56ac27c8a1d144e2e844e58c090ff9025629e8a691116006400d80c7109e025438c872120423bdc4258a67013e0b94605807b01a2260463987ea81a30254427801b14d2222c0638719053d027e534888b0e421c6400d8df30a7a006442785fd018e40844258a670562196477b86e9055e205c53880f709f232c443d8f1b1446287451388ff1356272c0a48cff16c610b204ac53d14d217f44458019003637cc063884f102e025445988351d4a56ac2e280d30da24084533865914e20bcc27c8a23143a289c4cf8ba112de272c40f930f0baa175c33f84570ffa12bc1e9810f006e04ec4118ccf131a3bb478d8fa0812b0064427853d14d2222c00d80c705ca0b1c0ea81d71076161c14d809501a650f4368848514ce01ec068809f08661c0c3c98c7315fa07f43af8af681a3318c6138793043a31cc0fe4095803214f4534888b0036031c2fe8df305ca0b1c0ea883b0b0e205c2e28a7101ee3f5c52e92c5080a4ce4068843d012a0d0c38140c780360064534888b109e14f42fe881701f63bdc0638a31145e267c50f91bb10b20c44937804b0a92207c42391fc818f006c29e884f01f63bdc063801905c237cc534888b0bfa205c53880ef01ee21fc43d835f0f2626045ee8671080a0754423933914ce198c24e843d09fa3b5c27f849f229503de445884f0a7a17f440b8809104632c45698cff138e27144cf8a1f0a8a46ec1f485de81df3bdc1708f030b8a11a46408bdd06be302443f88091961031e00c801b1be629a4445884f0a7a17f407d80ef018e29c2077c53d001e37cc00c8a691116213c2fe8817146228bc6298a1f0979031e9a1929f10f60d7c3cc8bdd15b62be403d861519fd020e44585fd109e44ac1588d63139a3cc200dc01914d2222c29e801b0106003c170884f01f60ff400a8c1f17f61cac45983b523b247040de86db0dba124c05ec2e11672353c60f884908763dac33386710afa461418540838032006c1708a691116213c29e85fd102e28b436b8e31010602f453383fd01de2fec158849f116619f445f835f075222049378a710f9a012c84940bd803228b429e884f0dae38c4534888b0bfa205c4238981017a217c636821d144e29c407589cb14d6291456e816b0241020e00c8a2d0a7a213c36b8e31003629a444585fd102e18ec533884b108e297405e885f1446031c4cf88090105031e10e8981003229a444585fd102e14f491b8c510282359a05ec0bd01dd020e29e88471302212c52e86470c8a18ec170888b0bfa205c2a2854907d2012c9378311288228745d08955010621f41af8bdd0ce24af40528c8909365022041c80b10ee)) (q (ReplayFast.packedGroup 6 0x29c434488af068e05fc94089df014e13fc352847918fe4e3c5a24121a75617cc40b94f514e24adc51740dd80b603bc53385f30a5a017429e8003102e376c090813b1706161c2e08a650c922f644d489ab143e26bc518908d01ba215209dca65027e016c077805d0a7a048409d413f80ba50c4532413b94e201745338a6d18e2298202dc0ef14ce017409d87190e46051402d8a7b14fe2a2c75d8a8680b7000c09d8719028a4d0c39180ef14ce17cc02e853d102e0c240a48a7102d61704474817d1e2e288c50e899f17423c7402d813f15a624bc76d413f8b16299202dc52d0a9230cc02d813f14c905f655e8ac11d762b220b5ca49148a2944a768c708293017442780b101c9051609d872301de299c02e80030a7a213c81a809b079229640a283a7148601644248148828b3c5c511893f133e1c8c38c805d028a21244c08a3b14da20840b541458be614b402e83df147504ee0778a67027629640018985022e213c02482d10f3a01740a2928f14ba21244c08a3b02d717cc296881700b205241948f171f72467c6918a23144a203c13e827b06d20dac325899f13e62ccc844854d117216641e98adf26162b720a4cabd159a052456541458006261408b884f00920b442d3879d0be6017429e880b104229c40a280591b7e3ee4424832915962af40a4c74f0b32424a0a2ca4314a20ca482e8625112504ee00181170f3a0abc07783c90276296209fc64910462e844b788ff08e6175c48680f48277299c2f9813b1016208c0518a490652564209dca670be614b402e813b027e290c56086490283339c041899a827f17cc29688171e2e288c50e899f13562e8478e813f00b2339c2a4859915a504fe2f9852d0a7a292452294ed2106107c85b8c3306d2362209dca6700ba14f442782f3004a0e9c51783630eb642bc52440ef80ba14f4001800f10961c6452e80ef023604ec09f868f03aa3134a5b83e11dae1e4c348413f800614f4007871900ba046c077884b14ba211c4c289810d2104ee001805d0a7a003c077884b14ba1c6409089852845048638c8f0082371c645e98117043103be29e800f0e320174001884f01de376c5e9898501360bc402440ef8006208c29e800f0e32045c077898514c9045e457829a81df14f40078719109e01744238b4f00061e7475385a717e619542be905d009250fc26f9409176606e431985e51a161aaa02ec53d000616f402e8b8301a503262e380c914f229fc51e8a750b1a1e12064c0c91492290c51f8367210503262f9805901923c5c16f8a231d5e2a5a064cac1119e2a4202ec003088e000c064805d115e3d4c86c405d8192017452e8817266a03bc01d88210c7a29b2077c53d109e03ec52c40c9909e14f407d805d27ca408202ec0030a7a213c179884b00ba111c07d80c9072622bc077811702364f8407b411b8b7a23a208bd0c9246903de6ed8a670be6205c53880f7144621543af8af702232a744678a4e81ef26ac20083db102e17cc3af8855143a14b40418a65119e28ea077c0030192111c8138a710e420dba064c00300ba111c063d3351096299c2f9881714ca192441180bf9092043204fc8170be613e450e8ba114ca19244718a5a80bb000c946805c812b09dc1b382d3177d017631e90d880a714f4993867d0c2613fc66e8fc4806f28ec6da8a5e80373b5453040198e32260442f8de5112a1c3438c821d1fa9000e001882114da014c53485fd0032006c0018037111614f440b871d00ba28b41e484fb013e025431a863b18fa299c5b5884b03562974a8e951b1f921b0c514409f80320174516805314d217f400d8003006e2024445853d102e499c04f8a23133e15242bc817d260a2a1204fc1e52a39025600c805d145a006c38e805314d217f400180371012222c29e881709d2317427d802b014a499c8b4809507d215144cd899f12de288c8dd88592a3a1d2c188884b070e3cb453389f719c2175a04ac71d08623b6405f8dd70f26381a02ecea70005014e00188210032006c7a88a6c806f20847c5947e8007006c00c82af14d2222c29e85fd102e000c1c9947f1f0a1c740078a670a5a18ec01b8fd714ba020c50e81e4806f29a429e801b0032000ca3f871d001e299c31d852d0e5250442c388ad1f0a0b94445884f0bfa205c24f867f02ce2e3c01b8d9f0ce20d7c43f8a31145e1a844cf8a1f135e2d642a291bb10b2175439a84a90d8e086c029403794d214f400d801928fe1c740078a670c761ca445682e51116213c66282a90bd60c44025908d18a6288a001c01b0f960064427853d14d217f440b8095013e299c31d921b14ba000c170805d006e161c2ca8597248e291460a8ef6806f0a2431d888b0bfa205c063887f1e363c7406489c50cfe3d5c1cb88e5211a23d401b40c9911617f440b8262818f17f440b8a2f146a272c0d8405d9ea214b444585fd0e46307c2c39169051217f440b863b24362974445887f1e363c741af8109062242345138037139623c47ab88e0806f14b45118a1d144e267c4b789cb0a92175c68290f3006e0172001ca690bfa205c04a809f14ce18ec90d852d00360064445853d018e0324362800323ca0ca45118a1d1a46267c5d0896f1e363c742ea85d709c2239446d897512220bec30783070a99000e39185fd102e18ec90d8a5d0f960abc44580d1145e28d44e58d051432) (ReplayFast.packedGroup 6 0x304063874b043a013c4db8a231462423418880f7054e04847b040f7804209b445880f706be35749d44121862222ac424945314ba061409982f7079a18d43f8904c818322acaa380ab024213ba02bc0c100ad04866cf8b850c7e3202060c00300b602ac2d393430b0e14f40078a670be614b402e88170182212452e8a5f07b6486a02bc03f00ba016c00188ab015656f440b8bfb024214640188139027e276c0a080571092365c5358c9b14c1015e001853d00b602ac0078a6711562fec090803f0a3200c409c84ff00ae05048b58a1f10720b4452e8b9102f6296a0a0c05b000602ac9d5853d001e299c2f9852d1156551c02e884f102e08744248a5d14c205045178a1f211a526c0e18ca90b3241a20a0c0031722016c05593ab0a9e14fc02d8003015605043d78a6c82830874396813f0006016c455954701561f2c47288c313f61ec40a28a1d028105164cf93ab0a7a003c533852d00ba205c52e8a6114d610d43b586b11c8e244c13f8a3e8283016c00180ab275614f40078a670be614b4455954700ba213c40b908d1092526c0e18ca914c21ac42cc881a827f016c00180ab275614f40078a670be6213c40b8a23146245ac846885f0436212452e8b910a86070c29f83230a9e1da43d78b4c80af016c00180ab275614f40078a671156551c02e956d018e013c02b8a311e3613cc3d78470824300fc02d8003015622ac5fd93ab0a7a003c53385f30a5a551c02e81212ada0304063804f14462124846906f14b90486090865d0d590486018865b0b7100fe02d8003115602ac29e800f14ce17ccaa38817005600fc3c987b504b2096c42f8671143a4eac5d0887b0aee18d453285a7130a416c3f085b8807f00ac017853d00b6000c055800f14ce22acaa3805d007e0bac6ba905b04d6161c07b87f90e96031c27793ad015208b207bc6a30a3a235a01fc02b005e016c00180ab1156551c02e80f70b4e2fec01f8635244e413c2bf403fa75605dc29e800f14ce17cc2968817145e287c4d7885f0bae212401f8a5c81ef00ac017800300b622acaa3853d01ee048417091c901523202090c05d0006016c45595472ada14f4055800f064e08cc0158a67018e015c09084ff0b71015e001805b01564d0c02e88ab2b7a14f40078a670be6551c40b804f144628c484684f3043604fc3b4805707ea4c3c4cd89a1185e260c20c845d22f63c742728b4c8243000c02d80ab2686017445595bd0a7a003c53395470b0e20cc0278a23146242341888121027f0f54aa841218a5a015cae686b1041a521485740578a5a205c56d8abd07122b4a027ca670be614b402e853d102e267c4d585490a8a100459b86c707ea1dac027805712262a4c140903e81ef14f402d80030156003c53385f30a5a22acaa3805d102e20d441b90250b0e0b4406080c70e961fd412f884914ba2e4452f8dab17b5031e2f9852d102e45ac511899f135615146d38400818356f440b821d14c229ac4e889dd163d027e40b80f680b7016c5358a59013e299c29680c100b6017440b80c7144603de4cf81c0818f299c2f9881710be34c4138409f818e027c00188ab0182016c40b853d001e212c38e8ec314ba045c1688847043a54e4511893f14b214f41f940c78182027c02d805d0006205c42780c7109629748108a71206a29641e48847043a448466980591485031e02e8a610182031c077c5991475031e53385f30a5a030404f82af00b6000c33680ef14e2031c6bf8393115e40d45cc8a4f202a31d475483d5028103be2f9852d150a35fc54540c7902e14f44278a71053235fc5118a4f133e3272060c05d0006027cacc88ab01361704474805b109e031c810409f8006027c45782270182000c04f839300b6017429e881727722964089928f14ba212c53380f70a5a17cc2d38bd314e21cac3748849043a053c42f810d130209dc51186350c9a192c49a920b129615fc1bb807b11ca46ac492819f039d03060778a670be614b402e805b0a7a205c0608a23133e29641558a4f2ade3272060c05b00ba03bc53385f30a5a1f2c8b5908d0436030452c881710be1cb49dc9179024204ee52d827711de266c0e041218a7a4f6cab790f9096e4f3a060c00301de299c8b5874b00b617cc40b885f013e22bc3fb90870e3a1ecc2d380c081df017402d853d0006027c457884f001e212c8438ec314ba169c1688847024203bc3c980c8824308749098817236657145aa8a3d14fe0dc42958c8481df28745d08164819322bc38e90870b4e211c76187030e0a030481580c900160f940ec802b18d646fc34586970bc903262d388af203a110c9698c0707620edc1df81e90d55027e29e8003013e22ac0778f470b4e03245338f75001d03be001809f14b2016c02e853d102e140c00793ab2b7a29b45358a670d6214b42f9831510b2298451183f5051d027e52c805b00ba000c53880ef01360484425809f14cd048602e800300b62964077809b109e4082077ca71028603bc4258a5d24260484412928e82432a7451f875f00b23d3a077c05d109e14f4001881714ce0a6429685f30192288c50f85a7133e4a5c04a8a93147e166426c40dda772508a067c8ab1e8d016e02e80dd0006169c5c1809b00b603bc08d80ce81df000c02e80dd0b4e213c29e80ef14ce016c5c1809b274621244c081210c6a15fc81485f3102e))) (q (q (ReplayFast.packedGroup 6 0x3048de93e481830174001803f110e0194aa380c72ada015c3628889111a03040f8884714ce17cc40b884f266a2af44ac8ac91436192421183e91975031e0328057007e000c2d3905b17064cd2032c057007e22243658057007e0304032853d00ba211c53385f30006221c40b8837106a1b8437182d10b0e17042d383e903564c3c4cd89a5185e25144248a5d1c462e043bb40c18a7a017402b8847000600fc4468887109e1c648ba8b9505a2161c2e08089023621241274089807e000c0558bb880af000c01f884f00ae013c05593e4809f29ac001804f12a601743958a6100c314f40078a670be6000c82d95cb20b2161c175803f110e551c02e881707ea4c3c4cd8c2f00c221c4532406194ce2be423890b717b201ec8e384ee80af000c01f888d110e015c1138a5e80b73acc53c405794b201744278817007e4f9402b8a6d104229ac5308a3b0a7a003c533852d00b2166445a827080af015c01f88871d85015e01f884f27ca013c177805d0006213c3d9871d0e06106c02b8a6710922f4c52e8a652ada38844d4802514b1015e3d982e510960322027d567007d01268b18a5e807f00fc02d805d000614f4427804905d654dc457905b009e45d400780e4809f29ac001805b0092017482d95372ada00fc40b804f14ce17cc02b8a23133e369c9874057aa6645aa027c049007e211c4c0853d1096297402d8003001e254c911870d2a6e0bac01f805d102e213c10e8789009e276c9fd81ab054a0c445ba8857143a2e8402b8275092a144c9d8405796824d04550910b1525013e29e884b14ba016c001800f12a61c3402e905b2a6e55b4175803f102e288c51893df16820c440278aa11526288435995cc809f0bac45f835f10fa202441181ec809300fc02d805d109e14f400188170092013c2d3809b00ae299c007884b17e6195452e857d287e31b4423843f130201840448a2314624f7c5a0831119525024937923328a5022610e807b007e016c02e853d13b6252c9fd81ab22b60b441708eeb0ef5018610e8817158e334c58d405780ba00fc001804f013601240308a23133e29ac02e8a610be614b401f881707ea015c2a2859914a901862f9803f0092205c42f88492af1015e2f9852d01de35fa027c049007e016c02e88170a7a013c170805715fa2b0457b8ad300c21d7c38a83f514ce19648b585f31446276c4cf869480af00fc538852b00b6013c1708049007e017429e805706be19c4164807b0112299c007884b00c20754a4188472a1a31b45658a130ebe162c3598b7c81130174a1890b7024226a202bc04f0092017402b8ad9158e162c0308a67215e048451740618092017440b884b14ba211c10e8cd280af208c3af806114ce212c024805d007e31b40278a5d108e015a030c47d215d015e02d82e1007e205c4c0887d244228bc2b38aca809f012402d8003009e015c05885c105da20ec386806114b6000c4258a5d172229946ed805b051201743368a6b14be1d7c13f852b102e0c64821948f24424c045118a1d1452193c32887a10e6e276c4aa8435119a2384180839d14c2246c10581b31ea901865328a670be6376c01f88170c920434424839480af013c6ed804900ba213c29e88172ada015c53386590be632c426c86490a3621fc7938a31010a267c5278b37261d015e6ed8049007e205c4258a5d1722211c10e898114ca4884668852b17510126024804f807e29c2024c05b00ba015c06087190a7a213c01f80db0eda137c0de80032566334440b804f0b4e01242178d6105420a740308a670a5a17cc044884914ba2e4452d827f177e2e8c50f903d22d6031c3a58cf48113213c42680890afe0ecc31a89e301d20c342eb8d3d132628bc5138d3f2a91022680b924b1eba50bc12a830e80c3169c38c884717e61954030404f94ca000c02b8ddb00b60304959803f19a2205c295804f14ce212c4238a5d172226046ef8a5b146228bc13f894b143e244c5549589182e1b0435f8089116d013e001805700ba016c06092b32ada1c64027405780ba016c29e803f0006205c02b92b314e2026c007934314ce17cc0be81330c92486c52e8139145e2124a7a413980ba50c409041338006017402b803f0136299202bc05b05c2015c427853d007e000c099871908d21a340248699027e299c32c8a65104604e209fc71905c2212c4238305169e179209cc05b05c211a42c387190be604843249169135221fc85990b6826700fc5388a5f0a7a003c53385f300ba205c0998a1f024234fc81e8a5d10922b742cc8a52826728bc53688210f32354c52e853d001e299c2f9805b05c2017401f9029102e2624329412180b62e8c50f8da481ef213c0724057909e016c02e853d007e000caa380570e32003c0608bfb0b4e0392063ca430b322af2060ca5f007e29c49d5853d001e299c2f9803f102e051c4248a5d197a48da02bc00300b6551c01f8817106a20dc81285870b4e0b446ed804f14ce212c4238a5d172226042798a31145e252c50f81ff14b609fcac4874f22c6290c8248ac0809f376c01f852d0be645a4279898110922e4466b403f80b614f400188ab0156003c533852d0be600fc5c191bd0e46161c2d39025268645a427987930b9e2d5c324959508e100fe29e805b000602ac0078a670be614b4455954700ba00fc02b8bc705d635d482d85872686) (ReplayFast.packedGroup 6 0x6cc6cb8d4500b60874157810916ee111c2378a79150e2a2492b8c6914f628f444681c314fe1f7c95641c39ff20202084c1851a8a21240d9805b0d8a16cc42793b321fe48d40e18c1f0eae1cac7df836d1f860cf40188385021106ce362821d1a8a16cc4278bd1276626040d981c114ca070e4c086c5043a205432488230aee043451885e713b615641f4906c83832f4431e80628367213c362870d18da297c15684fb036329940d6c88d0aee28bc50f8b6114b1068e1c0836e833f081c5394185908a05fe01f8a7280a7014c2f4861282f7208c4e389c313562e847108e0510f505de57e8af515ee2b8c2a88ad31bda1e9a02ec05d215d053e0a78a7082e717a4621879918e62b4a0b5c4271d41014e2f4853d264e010c4118577146228d44cf89ab1396338c1f4805282cb163c3898b0a829f361451941498e1a264441a41458a222094359943516d21b3c2e6848d032e19dc5b785a5125905062758a5e827f0b2c8d691248277167c7af41398a6e246a099c44111f9049e1ff8afe82330ca408c82770bc50486424821e823b0b747b583c31bd6054c9d6411182220c3a08bc4f10945044612a8200821f03bc52e40ff89c6503443c40f5858a47b2077ca6514b2208c94740db881611d2067cbcb0b424bfc2ae82a10dc90326427807d008211fa063c6b9270d03066ab8c1101810226194921d1a461ea404440c18652224c7e482911022202c13d85d70baa348c08784e1011102ae1c98b0f242e25e404f800f15b62bac5828595000617a431d8b23108a010455a8b210a1a148204fd34308564eaa01dc03b00f902562c3900e80bf223400bca6d1bea29ba000ca5f00b6213c8cd887b051220647eb8a5d0792299c4248a3923ca28a4466887b10fe0dac78d832900063fdc04a88e11266000400b817304cd000623988f3121a479451389cb143a25bc511893f10fe0dac78d832910320224000827b01ea0a5414985d900be06b426a4095a36a1ea458f4089a3ca28744b7887f06d63c6c194847311ca24340e685d705f63ee413e80f481032794517893680c3049c5c9405b8076297a02cc6b9104218d4326864b0a3e15f44f3891308361be429c853b16b500ee5368059108e00ec1388a67111a0d8c0128a2f19ad00ee02d88ab007e0184acc85b3106a111c41080590076223414492ff1f463ffc424857d14ba18d4012811c80c3016c223803f0b6622ac41c8289019e018404085e71bed020644691e5143e019604a8a5a80c300fc02c805b051216cc067806114ce00ec446881914b609dc1b38a6b0ede2992030c5b3115620d47c485b50ee5016e02d805880bb2e34710405b904222341e5405994da00ec10e8b61143a2e8451189e7111a00fc02c844720e90166ade8a6f126e366a01dc03f113a22342d9881914da208401d8a5d1096299c424898100b2016c537888d01fe288c50e89e7174215dc53289371f0240a202dc03f113a29c202cc89d1302223440c8821007629744258a67065216cc2f3927723ca467c6918209144628941b583690c6a192432589e713e62ccc4958a7114ca29bc2be874f0d7246dc20d901b0df1015e50b8240809f161c2d3917f15c500fe5318003807e223452f805900ca000c01f888900ba19b429e805b0102013c295937315a631d453f80ab00c1013e040800300b6161c02c805700ca087401f8889110e017440b808914ce17cc52c82eb12a61c340278a6113ba29aa027c06500ae00fc4448b250166013a044c53d001e0224172831c811314f44258a5d001e376c52c80ab15be2c6c6368b2527de2a8a040c00300b6170402c805700ca00fc444805d0a7a205c538956b14ca208c04085f314ce003c425871d0906297408b82d1004a027c4a48a4f12122a72040c53d00b2000c02d85c100ca0174ab58a65007e2224538858700ae0874443884f102e0224511885d063e29744258a670c92020413b828b051a296c30082e5022e266c4d08ec30e1a30bc4648a6d16f2558a040c84f0006205c02b8065043a017402c805b0b8255ac0448a2310ba0c7c52e884b14ce2994411803f111229c42c3888701820b9408b8ec30e1a365c0408a6c8183299410e81110c92208c40b879114b603049e792c908a61f0a04fc79105fa084a044c99f14ca027c6738a4e80b7016402b8065043a000c01f888700ba213c29e881720b2022453385f300b6365c9a195bd242a089c5cc80c680b7213c02d803e8113213c01f93e50a7a35dc0074059800600fc29e884f0b4e0164007805b9aee4f9202cc00320b6169c02b8065043a00fc4468889110e0174533852d0be6016453d8a8b150a016c6bb8a6d0cd628f202cca670a5a000c02e905b0b4e015c032821d007e213c40b808927ca1c748138e7d2772032409d852d0a7a0162064c06500ae1e4453540c78a5a14f40608059aade293c9ed805911de266c30040c194b609dc5b98a608113365c53388872b7a089c5368821010209dc81a8a5a810314b429e808111de01644cd8601038255ba032c003007e213c03285a717064f92032c03f111a297c3628057000600fc446888900ba14f4032800f03e2299c0448b83237a3e142c385c114ca572c40b864917b226a45d19089018e030481d8a86818f2a2402c8a528183500c7f24089a7c200fa032c05d00061c64044811a80af00fc427805700ca)) (q (ReplayFast.packedGroup 6 0x69c2978bd12766000452d882503b6554c5178a1f0b8e34e42d98a731cf23bcc3908acf10ae0c4452f8127064e02d4a278745006209443164127830a069c5e88a71108a29cc4248185034e14bc5e893b30002296c41281db2aa628bc50f8d3919a216cc73c8acf10ae0cac1b3810d0bce049c0c98a37119a28cc5d289ef13020bcc0518a6b14de41dc196893116dd028e3ea839f09fe059c05141db834e06140008d390c6a19240ea8ef314c90756532815b830a069c5e885b3000234e45b892bf00c6384480b87192006056c071833d0a45069e4228a73000206144248a5b034e249c1758483104a260499d884b14ce06cc0e7ca69038718ec0448ee483671d2c10e871917c1069e53481a7035f212c53341a78b8e06144228a730002466c0348a5b104a34e4424863b034e554c2938a2f043a02220d3c5ed1092000452d8df314be18dc0d3874f1c162bea0d3c0891352064651d928714c9060e6f9853515e9019e0338d3a82e31684060855d08260f840c140558cfa19fc2868054829326ac0a441439446252c000814314b6376c4dd812104ee239a0a4c533250e244c3598a5282673d4c39088ad0bf504a655f85e9158904966cc8ba68243417c15c8de91581045e2678e4e822314ccac9856c8213133c260874881ef29648d88a5e81eb359c4018087103217543248a7e81a30b7c52f40c18b422842051c5b30d4d00064258000812b04d41ae4001800207ba046cb11161e2bd435c94e08037005c5398041220e29c45e186af14d9005e539804114ed000653381850212006c00082e506fa4abc6058121038e005c0818a0b109240a404681a7014602542d080a525fe103c19d830f000e02fe09281291b15025699d884f0129028e99d82e5255e071c1be884f2146025653893431be60cd49188bc3146228bc29989e71a7a17b4a6a408d80020b940c280171416006c081810918164abc424898120524cec0e3812106fa213c86681db005e00ac04685bb21464ce422484071d9a0f9c2608bec811b299c04685a1078a4bfa046c07b1be643145e19265061e31cc9f383390129017e0a9818a802f00040c282af002e21244e040178002048495482e5255e071c00d8109109e299c0c2853d267606444de92350bda005c5e5870d109208746cb89811982217c538910701124a0440488211446289450e8ed5228627fc51785050a16422c58f89db13e625bc1e986750fa619cc83b8b3122b208e40cb8344802f4d0c05f4001830a042400d805f109e005c0c889bd11663b2c4248000802f017c084801b14ce0614157884908de29a431d80018002208458b8017163d0006533884f233608740448a2f138a17b443d800126c2495c00b82e10582294c559867f0b360232044ca1f135e022200bca670bda213c8cd8d81143a2e8400b40898bda3804041c803010e175202fc849109e04248cd801b14ce061402f85a3205229a403b8b21163e149456d4077909e466c5338a690c762084a7a85ed11663b2c07b819f0105017e084818500ee017c53440778e46390202fca670c7617b40c2872318b21f2c362884f0212466c00d805f0b42307c04180770ffe20840f88a5115b62a1c194859b0851020e5178a1f14b2355c52f40778e46307c533863b0bda061462c884f0212466c00d800101a1017e0c2872318b2006c02f82e109c64494594833f054d017e00d934314ce18ec2f6884f0212466c03b8a5f00be31046d64077830a1c8c62c8a8701a22e343bb401b8212213c5338185003632e438c8c591092020c8cd80891ea201dc6f9868f03aa313420380510e961dfc3c58067001a29a444b83b30bda3f3c03d80f50b0e0444188885b1446289c4d589cb216e184a03bc1850e3221243b38117026613a449490bd00a207543bf901f00ee0442044c84f2336299c4599025187629c402681ce8107061442482e50906302c4c0890f08d24cec03d85870365006e0848a67030a08d40e1808305ca120c5078849130229a463692a9003629c2041c84914ce042411a81c32552213c8cd81e5144e272c50e818502921c7462c82af05e6078c6f98a6912de2e841e485ed01122b040518533010502262f692a9011228f46bc8a7e811317b40608ea714d617b40d78a6f14762994044859102e10796700885715060ca456241e3830a1c742d0813303c612d43dc90bd0e02195a099c71d030a2f2c1c38385057e04cc01841e38e3a1bdc0c28c590026168461d8bcb0d3e13a438281d500ee0794209802103c507960c2910908da17fc0f1ce3302210526427810903864aa411a8a67030a22cc764814914c221244c081dd94d23b5453841c3846a0424427818505c23d44507933b024222cc41c8bc90292161c6f988491302070c03d8bdd06be22045178a33174a32949ba41c394ce06ce6398a648213299c08481b314d606146a2884f17a24ecc2d98cb90e3211a462c8c1f1092070c34781d703aa0afc626840703ba156c2f381cf14e107767cd81dd00ce05e437141dd9c561264187417993ee05e418741cf909e29bc5328ab10c92208c70b41c3830a16cc38c8c1f197231647df8d6120ba414c30281fb114e197c1678223281106ce0c28d45109e016c0d98a59030a16cc5c18d4500c20b844bc81c324ee43540dd911d081e442407241c380420b0a0d9ca6b02131b14424818514ce) (ReplayFast.packedGroup 6 0x8bc2be86e30cce1c8c0044045808e212c533884514e6003400093ab1c1a16844248a5b0046400c20781170ab24bfc37085e71bc61c8c4c08a71008a09dc40c8947038648e45888059161d0116930804480db000452d80d114b1011e014884b14ce2114539800d00024eac70680070b42212400e8b3f1d16273c05391cf00da00542ad865f0bce04bc1e28de301ce0b441778e1b061e0694023874b0dc61c8c5388ab1028d011e0068001275616844248a5b01c2011692b81c3150500a600385a1001a2124000804500f6542c9f3924b027615742ad8029003a186431381350c3e299c53983c5005e0804187835f071e249c0238c3b075e2f2a023c00d00024eac4248a5b0e46260499d887d1462252c53481c324c209dc08982b6805301149f380c10046185c02293e70182212c53385a10ab6179c2ae813b2496542c003800d0002011c38687230dba1b644228a730ad233e4014804d80b62962014ca731092008c10485a1115e0cec3498bc91fea00c495f83ad09a6106c18781e1068e003400093ab14e601349f288190002296c1c988491302003491c8d6710aa19341bb8a23144a287401489e7174a2e8449c808b164a1f04590408b84ca1f4a026c849130200345448a8b150e1ae439f888913de0202023c5a1179620c417883bd0ad101162d0800d16e2160427b8e0d0889001e2d0800d000e0114023813b1d25001e05f884b02b2001c0ae8b70801b00040c280a3009a1d2c045809519721c641f686e3081e101c4fb80970b4202d4187800d2a222cac870855a801b022c051804d0e9602540c287190dc627dc0008cb907da101c04b80b5061e211461d884b001a02ba05acefd071650ba057c5a102b201145b885690d0e156a04bc3530d1e2ae40ec4095809a212410e81ee81172124026808b043a29cc020875914e1022e026874b0146061465c871907da1b8c2078407027a08ac0df833b06820d4c04a8d8a809b21240008a5b0116212c533804d13022114539933b104a073a026c041030a013465c80150e32022c051800101c602bc2d08efd1ade195c4628097016a199c0ab815d1bfe05e45b640af830a013438c80a30002038c07b8431080e299c0208a7319720054045868f1572071c12881d91e520d4c5b687db1dae110c0168e1b015e03a46ff8123025a0c3a074cdf32136000452d851502860792071ca67008229cc02681850ece1c6465c808b0146000462488ad1aee120c19d8c3b1cf6161c168868f038e09446268407157207640c981150002296c090882504ee206407185ed1c0202245978a1d137625244e28a2f048a25bc1af83791eae0c3c47280e9039a175a090c8252726222c071ca4d15ae2bd40428b530305013604580a3030a21240008a5b01c6010438e8a731b1a209402693d1110e4e4c4458c491aee212c61d8e7b04ee2c445868a4d15ea161c53386b3010a0442026c00114b6209402681ae81ef2ff47ba404d81ee028c07180411b1a29cc026885514461c7404581270726048453441279296028c6c681851092000452d82f114b229ac5e5827704a60524532412181ee028c07180411b1a29cc0268855144626ac38e81850002296c09088ad18760642090c00114b6028c07180411b1a29cc597863b01ee1c740c2884905e229645658bcb04ee402453240f78146038c0208d8d14e6013442a8a1d17421c7404581850002296c6248a5f230e29a2026c0e3008229cc045804c81c7211442580f7011629cc6f980a31b1a038c42489810002296c5338ddb021a21ec597897f1cb2324c5188a830a661acc82b40f7835e18f40008a5b104a038c4248981011631b4534863b029e21ea071c08b230206144438ec918da21244c0808b0146299c530884514e636340ee408b9096000452d8825109206145e88981108a16cc051808b19721c6408d846927660bc4004868f031e071c518894b01ed022e4258849030a2f444c0884500fa19b4051800114b60704071870d0e4229849f2808b1092028c03e818517a2212c53380e30e1a260480381b10241022e533808b147a1d1c53f408b94ce022c412853d146228bc4d58127066229ba093ca6707aa2bdc29a8a4e8243212c0008a5b104a21240c28bd11302211403e866d014614f49d9818f14f22b2c5638331145d038e4258a67109206145e8898100fa028c1de8a65035a297a051c1851092211453981a701c6028c0d740e38e96087438c80e28147171c0008a5b034e20940c28d390a5e33444228bd1276621244c085b314e60a2417981db2aa628c4517894b143e26bc09380830bce17dc2fc81d302b60754051871908d23b340718ee3031a071c3728121081e20143c788570412257c4128367090e0aea051c185034e2f44538800114b6069c1798849108a29cc0c28bd10a5e26049d9882503b6554c5178a33174a26bc0418a5f06ce28c44ed812718da171c2f381d3146e23344f78d3919a2028c535814514dd074e4248845030a069c2978bd12766000452d88252aa628bc50f81e3030a069c2978bd10b66000469c88491d9a1c6457f944f03a6227a0f1c1a7030a14bc4228bd1276629cc0f18311159e215a041c0832471078e00081a7030a14bc5e88063064e2fa4424954d0b66078c0ae90f70ab5078e0c281a70b66000418782510ab21c1438594b92815049e4248845030a)))) (q (q (q (ReplayFast.packedGroup 6 0x29cc00585ed035d002e016884514e62124003800d1be64cec9188a2f143e002c51a89cb005220640009323021a33f470b85a315b9013e56086c915962b245668a43157a14cc8af402d909600345368a67000e009c006807d0052016c00483bd0e1a20640008a5b04ee001c9918849005a365c48988ed146227a40278b491b35013e427835927ca48c2016c00d00fa00a402d8009077a00b4457884f000e1c8c5c980e4805b00a403e8003001a016c8038a62805300a40228a5900fa000c2978a62805300b452f804f000e00a40208a731be6000c00688490002296c52c8d75171628142c3870d0e52222c9dd8af5161e28e45888a4d01da2b5a027c029008a2964456804114e6001c00688491c6e0cdc1758d75237a2e2c0d592711b2e08748d7870d0e522f5440a86cf13ae39a41af83c7061e054402b4045805a297a014c02d14be2114022804f14e62124003800d1be648c45178a1f00160bac03680291075002e001884910962bb40058ae480530004006800714e637cc424870d14e226049188a3114ca29a403682eb14662e944d58a5b2776004c0418a0b043a00a43c487e90fa2299c03985911a4e39b2041c849000e003439582cd01c901b65398003000e0034424806d08aa26f43ab85b70ee101b62c3805910962124003800d14e637cc9188a351396000c00090970ec6039202cc5b701a5015e06b8dea809f29cc0018007001a212491a8a7d0b464e6a022c84527b900b60168045009e0104a618a72809f412c0164045911a01f2016c045008229cc0278849005a1b1410e88150002296c5349189035d013e022806d005a001c424800114b6111c6338a6106ce2994211939e808b29c4036802d108a0534539402f93524262016c1ef0002296c1b38393001a001c9918045146228bc51b893f129626ac50f88cd005a00bc0278a5904ee20646ab82d3065243d468982110232179c46381c910a206d402b81391f05013e1c9800114b60d9c0228a31129626ac016802f1092087470683930002296c1b380451462252c4d5802d005e212410e897913ce00340039323009e26048148083011a29946f980590b1e3502027c84b0726000452d8367008a28c44a589ab005a00bc424821d14ce22740008979000e013c52d40598fca2b5a027c9ab032229a2017c849043a000c427800114b60d9c1c98007001a010c4258ae515da2bac32c83e310a21d3c53e8aef005e2b44a6b804f170500be424800d2742212c0038001088e485c993877c805b0e4c0008a5b06ce01145178a1f1462279c001800d000e4c8c424802d00b200bc021884b15ca2bb45758ae326e2215442b90451bf24cfc2fc832b05063232017ca6b0726000452d8367008a28bc4248a1f167a016401689af1462279c0068007264600bc425889d14ce020c9b780f50bce3eca041c84b0b66279c0008a5b000e003442489791cf2366c3aa402f8726000452d8367008a28bc50f8b3d00b200b451889e714b20e4c0068001000e4c8c4248a5b12f23834532808d0a2e1aec0178d1514a101660018007001a21244c093a126c222746f98a39011206ba022c003001a000400393231092178443e945116ae4d8444e8df2805b213c0008a5b06ce00340039323109228c4517894b143e2cf40168801100a021c02c804501620b5c85a958915f256542884059a4ae4cfc54440458086000452d8367001a21240178511064a4d843d180ab14a100be58c897914a500b65178a1f0006000452d8367001a001c991884910aa215c08f832b005a212c9d08ae515da2b8c9b8933f0bee123482285a511b100b65178a1f10ae0cac42a811f0622179c59e89ef1462279c0008a5b06ce001c017902f005a161c2d98df3000e000452d8d4114c900be2f3800d0002001c991884905e6495c5438a89150a29fc35c91b71f664cfc53d84ab08462354a258964805b00345358fb31d9a40a457f916d00e21a72003c00714d621240069503005e297c016804114e6205402c85a1008a2124003821d001a00049d58d9714b60d9c5378d6710fa4cfc2f38a31145e12ac884805713b6287c4f783e910ae483439f86d5023e065c48e406d801a29b2017c059005a22b40174059805a011e020817e808b00b40208a730006298c016804114e622344438a5f005f00b46d08007001a000418d80da805b21140068007243d00a6424898114e6087400680012756070c4de400b95de2b9c02195a718b5002601f807c800f21140bf85a1000e002c2038ecd167e1574025802912f23b643938723001200bc422802c805f008408b897a805b25e42f3800d109229cc31782cd23020bbc03640298b42001c76685e7080e157459f800d1092000452d91a3108a1a74539884b1302299c01490f724fe18d47318667006214bc93b81f327662d5c19e81bd145e0c3ca3589af0e96020a014c007080e00342d08b3f0aba468c70680cf10962114766800b109200ac1c5802916e215d40ae802e805300ac016884b1c1a2cfc34e88450aba2124000901702a60584014802f8c5e17fc08b82010dce0a8c1874029a4ee131c4178920800f003400080291c1a001c3b1802f014e00b40b08445257d00be2d09504800f00a470685a1001a000400392ff1d16273c0534007805201140dc94a103ee212c70680070b42003400081df04ae00bc015830f088a) (ReplayFast.packedGroup 6 0x1343208a630bd201544e3899f261e369c535405d904600b4704856300ba2fc40208a71291202040468a67009a298c530850d148229aa02ec081005a158ca448ef7008229c4176808d14ce0134320800114ba221c0498b911bba3c9c51a807b1396025c0b39573110e0204016856329123bdc0468a670002024c5c8805d08361c0c383825905da219479482a4812f1a0c33f85e9266d024e0208841110e0204016856329123bdc1768001011a299c4c0857718e628c403d89ab170a2f7471081d713160e3400a841b284e55ec4168702811b020402686410ac6024c411808d108629c4021802d0002297453988b300062fc455f8ae90ebe4872046c8430102024c0458563005a03ec459939c811700b49e8804d0002297416882ed05c2296c2438684810300b49e8806d011602044118563108e00b49e8804d0002297442193bf130229cc45983ab1d9228bc5198c6d143e2e947ea8acd1776458a045c081104600040448563005a297405088470e32260442183ab116628c4812894b012e296a040c0010112158c026802d14ba299c040808b14b602640468cb9108229cc9d994c901be042c4e389ab0321026601693d100d9025e6688a8e812b4f0401b408d8116296c41580810002299c0268641005a21049e88a730bda2b3c1ca408b8102299c0008089009a19040168a5d05c23d44507884127a229cc45988230bda45d453588152436290c566850115790206000808910460202044c0991a7102060268a9914ce158c044808105c23d447818a0f142650341e78a3b14d631b44c0804d0002297452f8a6f14e205d4299874d11363f5450089ff140e26ac4f789cb215a37042648b6881030004044804d0c82158c3dd8a5b14ce29740458ec9110e01b44c08a3b0a664a1c69989a915962b344f780808117000402686410ac61eec52d8a670a662974016808b0082020c06a8acb2ab6290a045ca5b14ce01342b1898101150226533804d0ac602844c0808914b6022e0c8804d0c82158c0008a5d136226ac4a88a31160e07fa044c0a113021c64812888701122f7403d8c728113221c000835f1316017420d93d681070104036889914e5020629986b32252021c676406d808201a45394065805a010400685ab248d016e38c8ee31e1e1a3a02bca131652449201fcc590b7600b400084f500de301400a926f2516154a01dc00d005a51840068a7114be0b8400a802d0f4a29b40008a5d14c228ec286859b02ea20843cc8d53146a272c341863500d600d40838bca801b00345364029a70200944b4400d805a297c5348029008229cc01f88210e4630ec4438bcb00022974016800d05da54fa006c00114ba00a40208a73007e16843918bcb05a200b451d8f8d12d200940068a5b183e2962018c3551fad00a60208a730006298c5368041005a00c4ade8029145e0204537884714ce29a44108001028100a650f95bd00022974539803b108e299c5358815009a17b4014404d805a29a201dc21d14d6365c7fc403180821d0a016c63900fa000c531800114ba16cc0188bd1115620d441c82d100762ddc1768a5b275600b4022894b1462377431a810707b6299a022c00114ba296c25d8eea807700c403e8bd1009900c603e800114ba00c42b180ef0062297c02d805712f2208c2b1800114ba16cc51d803b1076307c1688a5b1212252c5188905115100ee03e884f0e32052c072403180b6015c018804514ce020c532403194be016c02b85b30002297403e8a6514b200c40128064806316cc03e884f0002299452c808300763efc38c90531dfa229c01887050f7e2132022c5c700b6015c022806d14c90116538805b0b66000452e8a5b104a3844801820904fe25e4668807d14be0c641b1805714ca28ec4b38045177e0e6c1cc898114de287c0b4816f04c2387c3a780b924f1020e2d9814b1076345c207860d1d9a23ac000809b0caa211c1e0406d813616cc03e884f00023844801802119f201b4426405b80b6297a030c5f727e5016e02b806300fa213c0008a5d06c60c645328acf14d6208ca9a8f9924420dfc15a405780fa018402b82d100b5015e03e806100ae016e50790d880af000452e807d14e241bc000805705c2296c176806114ba01f4427808314ca2b3c02d408380ae444c03081a300f9016e02d8a3b14d624247e9904280b7290c56389090ebe252450f885680af018403e884f0002015c0e0902080af01f4427805b24690116022807d109e169c0008a5d00c6026c02b8e112006008467c806d1bb23cbc52d87191d1609fc23a85bf105e11aa036c5a71c22400c0de8fbf05c2307c23493310312190c30581f903521a9c0e88ff480af000452e942300f9011603e85a717a222ac02d802d1966296a016c8ab179222749468bd10002297403e85a7055e09fc1b88bbf0016287c2f3884f159e000452e802997b6297a006c04110520abc0008a5d27a200341688cd117961d8c3919414801b4f442d0804114e6000452e837104fe0abc5df8025001a1d8c52c400d8002297413f89671476297c0208a73000229749008a68801716842ad9109019611d2003c82916b900060038a6500ae011400588ad000e00b44228a731be600a4001800114b600344248a6d14de298c5a48ebd14c228ec27389ab14621eac4dc4057805a29a2005c007005a29c45328a69108a)) (q (ReplayFast.packedGroup 6 0x28c44f3803b1b35005e00b82e1006e210c5338005003201048148981005a000452e8bc9009e4f449a184a71aa5005e01b80411302210c0028019005a29b49e8882100f10016002801705c2282c0bf804101a5005e0028289009a00b400b80411c1a04c403240178026001400b80c90159005e01685a3015900160028007803229b2002c019006e365c026802d000229740038a67000a14f400185e90a5a010c5398041130200d4170813f002e32040c993d1235a19c41af815f071a08cc31d8821096219dc51782871b9a26bc0cc85d501e20f5c26e8b34806b001c53380050a5a14f4021803714b620a400c8d970002297413f891512e223bc4eb89131402000c539804113020134009801714de29c453591f114be064444d874d0fa21b3420d85ab1be1001e01b8019005a000452e803510864f442db8a731566087416882e114b62e4401f827f177e29bc50f87a30a220122002c00514c616dc5fd8c1f110e1c34394803713020b842e380191b2e013401680010c7620842588a3113ce1bcc37881c708362e14338898b02be199c95f80a900ad00160008a5d14b609fc2e38019006e365c226804d19a2297c5358a3b14de0d84036898114e243fc44d874d000e0724040904707a214e429d800509ae25dc4ec89ef0d9a19d489440818e9a013444d80371302296c0008a5d06c21442036c04101150196539806d0006478201bc03700c900fe0168df327a2011201bc037007e383404180810082211c045c00114e6297452d8cd1009a02545334083806e00b41708841156502060168841108e4f440408a72806f210401693d1006e023400c934314e600b46f98001007e0134022808b108e2fec2588a670b0e020a01bc08d007e16845fd8a5f108e00dc533408d803200b4459800d110e00b4459808b80324d0c000803f009a211c533814114e6013453385ed0032000452e802d1be601bc5178a1f0106161c41d872314d620545ed949b0b222b02041ca35139628c44d585ed0ffa14cc481404580023344022406f8002006401682d105c200346f98045808a33dc72b406980de16ec1768e4d005a13d40008477205a0aa4945856080cb21040bf405d95d62afc7428d2e807f0064026802d0002297401f8979013e211c0218a670c76017401f897914c600040268019005a4f4401f9217108e0104538809f14ce18ec2588a35139617a4656405594ce196402a405d94e65774001806480ab00b477b80432686013431d800127a229c42588177146226aca6b95630bd206746b1403f803200b402a934300ba211c73d8841005a000452e8a73007e5774001804300cb486c55f405d80aa000452e802d27a20bb400c884114e6000c6f98e57145e287c02e8c210ec6010c0078abf2bba2f6a02ec019005a22cc9614055805a0bb400c8d0d00ca210445940538002297452d827f03c246bc18083110549006600c8053008221044c0405380a60064020804d005a000452e805d0e32483c483884314ce01a493393d10c7601e4538882514b64094432926f0096020c4e38a3100aa322c0944083a4ce02da03cc04d14ce18ec933802d0002297443d8a351396298c2f4818100aa317a034c719000221042d08c3b10c2368a02ec019008229c40298019009a000452e805d008601a49078d0d291228b4386888714b62d045178a33146a26bc5d289cb1faa01e44238a6714c617a431d852d19fe066417c8fa515b203cc828876080f3210c66d8ceb14ce17a4082406980ba014c00c8041120e020c4218a6700d201e402940699086299c020804d005a000452e88871bfa0d8c31d8881145601a2041c05300320104483805d009a499c0008a5d108e299c04188870c76298c2f4805513862e846458a43157a35ec563408380a6211c5338079809a1f74531405d803221040008a5d00320174443805300820224483804d1086299c31d806913fa2e846458a5e80d331b43ac8fd480bb014c00c8041000202244838c6d0b42213c026802d14ba210c4208bfb14ce296c0b880790bce4f4431d8b41146628d45d289cb1faa015460d874d19d6166c527405380a6299202cc73f01b21cf200cc05314ca016402e80690e3200b40418acf05c24ecc5398003009a067c4598bfb1792030c57788470031020e034871900ba4ecc0008a73005a02040418acf2af2179c04588471851022e38c8c832211020e52d88250002297450e8ba106fe377a040ca5b104a00040268a6714d617b431d8815072901a6034805d005a22cc8124069a41e01746688068806f33440368a73009a17b452d800114ba00dc3ff8803010e53440008a5d12d625a44a589af07420a5c2ea403794e601346688a5b000200dc52e406d94e6000c016800114ba533c555406994e6000c026802d0002297445988351876030c0218abf089e291a02eca73005a4f440344059a91201647a98907110e01b202cca730006014c026802d15c62b0476480831165014e040817f009a0104a2d8563010200b402e804100a61c6404580590b89014e0208a710102298c049872100ba02340098052811b0234533804d0bd2158c040802d00ba4c9c3208ac7149e05ec6824053811a299c2b18081005a01749938659008601342f487210c82158c0168823092205ec0298e050ad5022e045883a8127158c040802d00ba4c9c0468a670086) (ReplayFast.packedGroup 6 0x1f401c93e52a79006e002800114ba221c45188af282900660028a0910722ec445789bc800f001400382e514c22d242db8a09141e501c90f4013800a0b9473784830e32016c36f849717c2075c20790dd10f2130c07f82a31d3610f408e40078c8200140008a5d14b620ac00383911d7a29cc443837110fe28bc50f80251942001475e88ad110e0e44539866d000250f474c928526c62cb41888a67159e2e7a003ca5b000a000452e8a610b6e001c4218bb105a20dc45338a5b0002297413f8aa71475001e0028b4914b620ac33680071c1a487a003c0050002297465c8ec9141e221c1759414800b297c0028a5900362064539884314ce000452e8313000a004c52d90b90036021c40180071bb62e4401693d12426013431d8775114a1bd42ee8a31145e28dc01e8a6501e226ac4ab89af119a0c042ea8ca30486066c33d896d0849001e0038018803718e40098a5b000a00b4000813714b9001e52f800114ba004c52d801b006e00b49e8882906c216840029213000e42e47eb8a59177e255c5388f1f0da629845188dcb1296108420e8f72803729b400d80350d8a168401b8563002600140168b950e32221c77e8657087e00ec533803f14e620c461f823f002a155c6e2862710d654443f1403f800229740098a5b05a60c4c1b080052426001c0268819004a17b46da8fab129225a416f889311f229c40b691b9032e08f40da82b3123623ec48c403b800e00b46d740358036001400080132426296c52e831305a600d45368a6b007e57cc025803a807f013444d801314b6000452e893b17422d0c33c403b809a226c2d080370026296c060855d082610fc73a92bf00f618d437a40378026296c002802d000229749e888251fae00dc3938608806f000452e802d000a004c52d882527a23f5c00c8007187622cc1dc86088033004c52d8825000200b49e880051b61004e002802d00022974009853d008600dc05d8013000e00140168b7f0a7a00dc0078a67009a00644438f6515e6438c4d28945000239ac52e4037803228b4009863d000629cc4218a67000a296402685e90a5a00141e4800114ba297c13c853d24ce010c1898124802700d40098a6d00320014026800114ba28b401b8a7314b200944b48a8114bd00de00c8007145a00144218841130229640268a670c76297c026800114ba2a0477a8c8a802700640028013089a1ba4003804d005a000452e801527a220841dd84b9006a1e6452f836314b2354c77a83a4802720845318005006e1ba4009800114e6001c01692848027001c9d98019000a00b40008a5d0856004c23f82691fad00de00c803704ba298201bc005005a000452e93d1002d00d60038a70803300640218639000a00b4000919080570004aaa8a5c80532fe4539401b800a296200cc01900363b2c443800714e20014026802d000229749a18fd70052477c5368a6114ca37cc3cc816480530014304401b94be001452c804d14ca190400c8007009a00b40008a5d27a24d0ca8b8ef51501006600c871918b2299401693d114be208c0268641000a000452e8fb7146e23345408a58803329940008a5d005a4f440028823002f18247eb400d94ca163c01a40078082000452e8005005a4f44a9f802d27a2001c0208a73000600140008a5d104a296c0068a7d157e3ab40128363145a25a484a400d904a296c3ff80070e3a01045398005009a000452e8c5907923a9c006801714f228f41b19295227a0b645334017800e209452d800114ba01340208a730e3a316452f802512d21032006c71d18760104000843109d202d4203802b014a2dc46eb955900ce01443b9884c800f00b49e88047008229cc002800114ba001c0068821275653c45438c590051003601693d1008200140009540800f00b49e88041000a000452e87230e5250540069342800b0134016800114ba006400282ed000e01046108a73002e000c9a48043001e57745758ad1157e2f6c5338a23135642640068ae2800f00141768019000e024400d812b00d1006e0028019000e0bb404892c3110e00dc6cb804d005a000452e8043001e299c53180030a5a18ec17c8a5b1832006c91881c714622e144d5807b25b9001e00c804d002e003c5338dfb0032005c0078a67008600dc4c0800514e20134016800114ba001c9078c4b00ba3bdc32c888700aa39ec9a18b0702fa02ac1b1852102e61b146218a31145e3c1c2858ad3133e3f940808565050a0a1c0b54007802e05fc5308019002e003c533800514e201340168007007630549d5827314c500ee00b8019001e00b4538805d0e1a00ec0268a6705d2299201dc037130200145388019009a00b444393d911360d5c8fb8d0d15821b240634017800a00b44a64005802e29cc0168019000a00ec0068df3006e00049e89343007e54240378a6d146228bc4f38a6f008a307c2c38a65268e3a72022c70d0e46159c9b4403b802e29cc001804d005a000452e93b314c622cc01d85a117922fec1688a5b04fe297c4b394d08077001c0168017116600640008a73000600dc0028a63007e0b8403b90251d06041a01ac5911489005e0008017006e210c5338005003201044c0804d005a4f449d58a710c76297c03c80450c6211d44e18a3b14c2179c8814017803229b402680371086299c00b863b110e001400c80412052000452e88212a2e))) (q (q (ReplayFast.packedGroup 6 0x16cc018d397282900be00d800f000a007c4568ebd1086001c226855b0ab201cc87388472056468a005c00f000a22b475e8007089a16846538bc91876504404784cb0015007e00d88470036007c534800f000e113400286690e560ef200fc01b108629cc003844d00022974336888b005e007c918939b004a28ba00fc01b001e001c22680050b42007c39582cd2a020bbc97f401f803600144218a731116003c000801e805f006c002884314e6222c336800f000218d46f98107003f2f2c17293a28037006c53180310066299c003800114ba007c52d8371005e29cc2f8888b14fe2a1c3ef8c34805f000452e801f14b60dc40188033000e1134002804110820e445388981111e1e043aa401f806600bc0208f25000a00bc420804100624d0c53380330c7653d45198ba5145e26bc5cd870d1302228c01d85bb0cda001c226800114ba3f5c3958803010e29c42ea8cc30bce1d2c437801f176900be01d8587000a0b940189343006619b40008a5d14e6222c0178103282900be019888b14ce17b431d80070002297401c802f0a1a12cc5f38a7e805f001c0008a5d15162bf4012802e8077299c019863b0062001c002800114ba501c5cc941114e6221c2f6803900760fdc84c85d1151500ee5399343000250b201cca67006617b4003800114ba2a1c57c8b21004a271483340318066299c003844d000a000452e85a10c7600e417294071732504453988870bda00c45438b21004a14344e28f110d0229440b3809d259900c65338033000a168401c940714e617b45cc8887282219b431d8007000229744108c61167600c201cc0330cda299c002800114ba296c01c803b0722378c53985f1156249aa01dc039000200cc33693ab14b6299c31d85a1000e11340028a5d25fe3a2c03d803b14e617c4445926b163a54f201dc00114ba0dc4002804110822ec44c082d11afa221201cc00114b6299c019866d0c761684003844d000a297454385f114e601041c88b2125fe29442048e8b00f6083a019c03314d2006c002803b15d635149d580388077208401c801b14c500e603e884f0b4e00144578007089a000452e8bc91d7a30ec6a2800b05a24bfc52d92130c36132c2038e8b06e251b403d8249056e22244a48025151500ce00d8a67000e001401c803314d200ec53f8a7d150e2a243ef826f0c920ef435c870d019900e6002800114ba221c45188af115a29cc5418b0f15ea2c4c0128a2f125d00ce00d8007089a00140008a5d006600ec53e8a8704de00e201dc07d0036299c003844d000a000452e802513522994299864900762bac75e8d4514a2164c5ec403b94ce299432485330002297403e802513524d0c003844d000a108c8bf85870ae601ec01d94ed030e0bbc966403b800e000452e844d000a3af401ccd4514b60dc43c040338036299c0038005000229745738a83161e2bd44208ebd0a6629cc5268df3004a164c4d48c988037000c03e8a6914ce17a4002800314e6228c03e853d008614b4003800114ba18ec00d888f00663f5c18d93428037000c11d4019911e33fa008c0d7054d001e5308007008600140008a5d00221c9c9a2801914b620940698041237a011200cc0051f0a034a008c0070022012401d803d268600140008a5d00322e6c01c8a73007e505200cc03b007a4d0c024801b001e19640218005000229743948019109e380c03e8e7b1fae012c026834b069a4b1c027835f00a221046cb89810ced01460008a5d04f250ac4478a8a809f001417282c900be34d2026c84f00fa0014172804d108221bc114878d03160e0c0b1404d90ce4b1c010862080974c9c007865914ce001417282c705960d7c03d804b009a42dcae4888f15e9013600789a913562e8c5188be50189012e0078a670086000452e8ae30f8a29f413c81108093001407c872928fd00f600282e5257600f405980fa807b001417292bb14e6000c3908039140a00ec7568001282d00e600285bd1cf90046003803b000a000452d8ddb007200f4539800315d20044223878715de22245574011800e000c571800114ba0dc413f8043000a37cc5028ae718aa28c451789db129626ac50f8957004a180c7c884d114fa236446a943d05d602cc4ba9327148e00445778571134e48fc3af83d9101a14dc1fc81950da900f66ed8007008600140008a5d00823c5463d88128073296c01d8005007a006470180390ade003c73d86590002297452d837104fe376c02182f9136619dc4d487c71cc100f601d800f0cb2010c0008a5d0082111c5398e7b000628143e282f88077010c002800114ba16ac01d8133275600f40208d75088e01165398fd7007f000c502403d800a00ec09993ab0b56010c0008a5d0032380c72a8039102500ee2d5800505ca501c31e907b003329cc0018454800f001c5308a65000a2d2401d85b70032395429785a314e60dbc0028b4914e100660028b49007616dc00c80050bde487a00cc005169200ec2db800114ba213c12e9407044201f400c93ab1e4a3f5a01dc607000900de2d0800505d615ea01ac6350c76157c533402d9116303a003c00500022974003802d15ae01f46a288af200e14bc2d98a5b107229149098a7b06e20b440128949209100b62b1800500022d2400c8cb91d92283c44388a305d6408200cc005169216dc00c82e500020bac1778a5d14d2) (ReplayFast.packedGroup 6 0x8400e85ff226211d436f872a80470094002800b0006002400382eb17961134011846b0e55008e002800b0006168472a8a730a5e00440128b0f0bda002459082eb1792221c00c80072262362c52880711e22008c4e2840f143e34ac58b4025800a002c00185a105d62f244438e55179600640048007089a000452e8089121e089452d81710c460dc472180710df610fc37f8a2f281a255c02981a9036e008c08b8025109a042474f8748804b000c00585a1000e113400282eb121e00040448009044a05c40388623087e50345e586ff14ba296c1b880191792221c7218a2f12ae014c0d481b70046045c950910480330024001800500160bac0008a5d0c6a005c00c85a117922f2c95f8b711caa221c31d803514ce2cb4083843f0dfe089442395b314b626043c48371168201cc517910912ae4a840298c308033001400580030a5e37ca00ac003001600144518349069e10da008c0050016000c2978007089a004400c8f8317ea299451d801501f90066008800914e2001400580030a5e001c00c8a6710862cb453984b31499006637480110032002453880050016000c29780070a66009444388a31aa2163c5268979137900960048a71000a002c001852f000e3af45fa8a4d0b0e223c6384011800e001400580030a5e29a40048a710a1a11344be80111012203405886e900321e64447887b1ad228c45198a3513ce3f445d289cb0de600943eb821514e608dc7da4011802202c43748009000a002c001852f05d6001c22688210032009453993dd14ca2f2c3958a7114d200dc643883c804b0024002800b000614bc1758007089a000452e884111461d040aa801f17921c3412f8a5b15fa2bd41b8850d111e4b5a00cc635000a002c001852f05d600046f98bcb020e01aa008c0b1000a002c001852f000e000452e85630b2600441b88a5b003e37cc00480050016000c29793dd000e354400c8b12803f001400580030a5e080a00cc009000e29cc2598a70802f001400580030a5e29a2008c0050016000c2978a69104e0024002800b000614bc003864124e630d44d593dd00ea28c45c340098012001400582eb016629b2004c003000e11340008a5d00120dc4002800b1aea161c7bf8f77008214bc9cb8a65147629a4211800f810a2852004c009008229cc002800b237a000c42389c08013001400580031eee299c013800500160bac0598a6d000a000c0058f7714ca299c002800b1aea161c5c5870d000614bc0208a731eee37cc17580b3000e11347bf91bd0f9645fc0d089a91356287c4d78a310012296c02b85b1038e33cc0e28b0d100216a2004c00708460014001800b1eee0bac05993431aea161c297804114e637cc8de800114ba09fc7218acf1b1e222c3588b0c8007011c001817f000a002c17588a31caa0d24008824c80070024002800b05d6298c0018a730082228c123400b801e002400b800f0086002c00380050002297400f88431146299c01293e300563f5c5388809104a296c172917514d2298c31d844d0bd200644e3899f0f4e15e4542402b804a002c00b8c46804b005c4038005003e228c005800f000e113476888431cf6299c00b8043005605da00fc00f02fd005e023800f801600140008a5d002e003c4438ebd005a210c539888b003e2f4438e848328fe4e4c57a8a4d05a2296c0128949121100b6533802d003d00be0c18a4c805b0014005871d28fe296c0208a7317a2003c4438ebd002e001c0008a5d2726222c0128a4d1352060a00fc00f003e4f8403e401f94e21024007401b90824f72007c017001e002c002800114ba006c0208bd10e3a51fc6c6859c803729c400f801a805318ac661401f8b7616cc2c3800f000e11346368017000229745328a6b14d237cc51d850d003e210c4208a67130229bc299874d0d6608c466189ff140e27bc4e58cd900b1007e00b800f0002408200dc017001e001c2268005000229ac00d81cb2041006e007860914d6005c5328a59000e00045348df30a1a006c53388432041006e003858f000229742998029000a000452e88410722501c5378a3b2ab6296a00bc00f0016001c2268005000229742d08d7700c6006c539940714b6209400b80050b42002c6bb8c468037003c003844d000a002c2d08d7700c629a4005800f2552000452e8007089a00142d08d7700c64cec7eb882514b628b452c8a71000e14340008a5d004a27fc4e2844d18da213c51d8a6b1fc254d43d0887310ea1e7c6b287d904163ed2007c00b000a000452e800f110e228c4568a730036243c17280dc803700140078887114629cc4568001021d003e002800b0e3230ec14d8a5b29f2001c226800b000a046c38c8c4918762e542c3917505a20a6c52d800124261a3c0e3800f003600b473d801e805b001c226800b000a1c6461d917505a20a6c52d80010d1e071c8ee8a5c803f000452e8949129600945188a73008221044c08cf0803729fc22d87df147a20ac3f389a6801f001400587190536001c2268c3b0d1e071c52d917505a2046c0008a5d1086376c539837123ba37cc4a4894b004a28c49c9887e801700140008a5d0036210c0078a73003e002c9a1802f113a29a40168114805f007c00288ad005e00cc41a402f8036210c00f800b2686003c0008a5d006600bc30680308067006c007801f1086002c9a1800114ba)) (q (ReplayFast.packedGroup 5 0x1c2f686b4801b004c52d88250012001400180151082002c29793dd0032000452e837110fe28d44e58a73001e299c0088089003a001c2268af515fa00342c24013800a000c00a884114e600440078a6700160004044801d001214bc003844d0036004c00f801715fa292457b899d0a01005e0078a67000a000c00a884114e6007c2f6800b00020024297801b003229742998823002e26a44d58a1f135e28c417b85d5010e2e7a00bc00b000600040088089003a001c226801f001a005c3c98f03000a0bac00a852f0026284ca06800f0cc6299c0048e21216e106c03d85292759007e00b8003001600440008089003a3c0c00282eb0a5e001c2268013142650341e7800f14ce00245898a4d15ea2c343cf87a10b2600844d5801f216e1adc03f40218012001400580030a5e2c4c00a884114e60044003844d0002022400e8013161a1d7c00b879f04962bd400d800f14ce29745118a3110aa0c8442b8061215d007e00a80110006002c0008089003a3c0c002852f15ea208c0078a670a66001c5268593002e002458987a10f3e1134009884104960bac509940d079e29744d58913216e0a1403f40178006002c002852f14d20054008800300160004044801d000e1134002852f0026210453980171a1e008200bc00f14ce00140018015108229cc2f6800b00020044044801d000e113400680090a5e004c6368019004d005600f8023002a002c00180010022022400e8007089a005c00680091302003c533801918da009453993bf0bda009e0758a70804b002c00180010022022400480050a5e07d2011c015002e00244c0800f14ce00740028887114629cc9df8ddb038500560078001002a213200fc00f0016000c00080110112007c426400f8016000c002852f14d200240078a7080430024538400f800a210c5398003000e113400580010022022400e80090a5e00840078847124e26040d9801315ee31b4694400f8042001c005800300020044044801d089a00340048005108614bc9ee82eb14ba296c1b88a6b0e32138c337841b14ca003c51d4021908e00844218a730ebe001c38a801d001226046948afa804300144218a73102a1d7c00387150a1a002400580030a5e4f740008a5d0f2e1acc3e78de70052296c18881ab26f500460088a6c803b0024002800b00060bac003844d1796009400e80370e5500760088009004a2c84002800b000614bc58785a11caa29cc1758bcb0e1a2f244438019000e11340008a670bda149458f801d00463b142368a51022e3c444e289c3143e2e8469594c7162e1b9c0dd80bc803b0094002800b0006168472a82eb179600242978007089a) (q (ReplayFast.packedGroup 1 0x14bc0038a5d06e220949ee887f146226ac017800d0026296c4128009000a000c00a8841001614bc9ee8019000229741b8887f146a272c539800f14ce) (ReplayFast.packedGroup 0 0x98a5b000a000c00a8841001e299c00580010022022400e80190012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h20 h60 h63 h84 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2916 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1053 u69 69),Z3828,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1722,Z2343⟩,⟨⟨Z480,(R u63 (R Z3235 u61 61) 63),Z480,Z480⟩,⟨(R u57 Z1231 57),Z4054,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1850,Z2459⟩,⟨⟨Z613,Z3427,Z613,Z613⟩,⟨(R Z1450 u61 61),Z4132,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2016,Z2639⟩,⟨⟨Z777,Z3654,Z777,Z777⟩,Z1565,(R (R Z2220 u105 105) u123 123),Z2793⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 (R u57 Z3010 57) 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1091 70),Z3875,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,Z2369⟩,⟨⟨Z513,(R u124 Z3302 124),Z513,Z513⟩,⟨Z1309,Z4072,Z1309,Z1309⟩,(R Z1901 u69 69),Z2478⟩,⟨⟨Z656,Z3498,Z656,Z656⟩,⟨Z1490,Z4154,Z1490,Z1490⟩,(R Z2059 u72 72),(R u124 Z2681 124)⟩,⟨⟨(R u1 Z811 1),Z3712,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1613,(R u124 Z2252 124),(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z391,(R u125 (R u121 Z3136 121) 125),Z391,Z391⟩,⟨(R u7 Z1126 7),Z4018,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1789,(R u63 Z2388 63)⟩,⟨⟨Z543,Z3327,Z543,Z543⟩,⟨Z1354,Z4092,Z1354,Z1354⟩,(R u70 Z1940 70),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z695 7),Z3568,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2121,(R Z2724 u61 61)⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z3757,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,Z1632,(R u124 Z2268 124),(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z450,(R u125 Z3186 125),Z450,Z450⟩,⟨Z1172,(R (R Z4036 u20 20) u84 84),Z1172,Z1172⟩,Z1824,Z2421⟩,⟨⟨Z575,Z3382,Z575,Z575⟩,⟨(R u124 Z1405 124),Z4111,(R u124 Z1405 124),(R u124 Z1405 124)⟩,(R u7 Z1974 7),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3603,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1535,(R Z2169 u122 122),Z2765⟩,⟨⟨Z1004,Z3783,Z1004,Z1004⟩,(R u65 Z1670 65),(R u125 Z2316 125),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2921 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1057,Z3833,Z1057,Z1057⟩,Z1730,Z2351⟩,⟨⟨Z490,(R u63 Z3266 63),Z490,Z490⟩,⟨Z1269,Z4058,Z1269,Z1269⟩,Z1860,Z2465⟩,⟨⟨(R Z628 u69 69),Z3437,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1454 u61 61),Z4136,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2023,(R Z2645 u123 123)⟩,⟨⟨(R Z786 u72 72),Z3663,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1582 u127 127),Z2224,Z2800⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z3014 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1099 70),Z3879,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2376⟩,⟨⟨(R Z522 u67 67),Z3306,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4078,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2484⟩,⟨⟨(R u70 Z668 70),Z3517,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1494,Z4163,Z1494,Z1494⟩,(R Z2063 u72 72),(R u124 Z2690 124)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3718,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1617,Z2256,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R u125 (R u121 Z3149 121) 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1139 71),Z4022,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1797 u67 67),(R u63 Z2394 63)⟩,⟨⟨Z554,Z3335,Z554,Z554⟩,⟨(R (R Z1371 u89 89) u123 123),Z4096,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2548⟩,⟨⟨(R u7 Z703 7),Z3574,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1520,Z2140,(R Z2749 u113 113)⟩,⟨⟨Z913,Z3761,Z913,Z913⟩,Z1637,Z2278,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z457,(R u125 Z3194 125),Z457,Z457⟩,⟨Z1191,(R (R Z4040 u20 20) u84 84),Z1191,Z1191⟩,Z1829,(R Z2433 u127 127)⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨Z1413,Z4116,Z1413,Z1413⟩,(R u71 Z1988 71),Z2594⟩,⟨⟨Z745,Z3615,Z745,Z745⟩,(R u63 Z1543 63),Z2185,Z2770⟩,⟨⟨Z1015,Z3789,Z1015,Z1015⟩,Z1693,Z2330,Z2897⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R u57 Z2928 57),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u6 Z1069 6),Z3840,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1741 u66 66),Z2358⟩,⟨⟨(R Z500 u3 3),(R u63 Z3273 63),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1290,Z4064,Z1290,Z1290⟩,(R Z1875 u5 5),Z2469⟩,⟨⟨(R u6 Z641 6),Z3446,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1481,Z4142,Z1481,Z1481⟩,(R Z2034 u8 8),Z2650⟩,⟨⟨(R Z791 u72 72),Z3670,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1586 u127 127),Z2230,Z2804⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u124 Z3097 124),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1105,Z3883,Z1105,Z1105⟩,Z1774,Z2380⟩,⟨⟨Z527,Z3310,Z527,Z527⟩,⟨Z1334,Z4082,Z1334,Z1334⟩,(R u6 Z1920 6),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1500,(R u57 Z2074 57),Z2703⟩,⟨⟨Z863,Z3724,Z863,Z863⟩,Z1621,Z2260,Z2829⟩⟩,⟨⟨⟨Z428,Z3172,Z428,Z428⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1801,(R u63 Z2401 63)⟩,⟨⟨Z560,Z3351,Z560,Z560⟩,⟨Z1375,Z4102,Z1375,Z1375⟩,Z1952,Z2564⟩,⟨⟨(R u71 Z714 71),Z3579,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,Z2154,Z2756⟩,⟨⟨Z935,Z3769,Z935,Z935⟩,(R u1 Z1644 1),Z2285,Z2880⟩⟩,⟨⟨⟨Z466,(R u63 Z3219 63),Z466,Z466⟩,⟨(R (R Z1212 u72 72) u84 84),(R (R Z4044 u20 20) u84 84),(R (R Z1212 u72 72) u84 84),(R (R Z1212 u72 72) u84 84)⟩,Z1836,Z2437⟩,⟨⟨Z596,Z3412,Z596,Z596⟩,⟨(R Z1422 u84 84),Z4121,(R Z1422 u84 84),(R Z1422 u84 84)⟩,(R u71 Z1997 71),Z2615⟩,⟨⟨Z752,Z3629,Z752,Z752⟩,(R u63 Z1547 63),Z2195,Z2782⟩,⟨⟨(R Z1027 u5 5),Z3805,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2334,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u57 Z2953 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1076 6),Z3866,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1745 u66 66),Z2362⟩,⟨⟨Z506,Z3280,Z506,Z506⟩,⟨Z1294,Z4068,Z1294,Z1294⟩,Z1886,Z2473⟩,⟨⟨(R u6 Z648 6),Z3472,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1485,Z4148,Z1485,Z1485⟩,Z2045,(R u124 Z2675 124)⟩,⟨⟨(R u1 Z802 1),Z3696,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1609,Z2238,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z3888,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1780,Z2384⟩,⟨⟨Z533,Z3319,Z533,Z533⟩,⟨Z1346,Z4086,Z1346,Z1346⟩,(R u6 Z1925 6),(R u57 Z2499 57)⟩,⟨⟨Z686,Z3550,Z686,Z686⟩,Z1509,(R u57 Z2081 57),Z2710⟩,⟨⟨Z878,Z3739,Z878,Z878⟩,Z1625,Z2264,Z2838⟩⟩,⟨⟨⟨Z437,(R Z3181 u61 61),Z437,Z437⟩,⟨(R u71 Z1155 71),(R (R Z4032 u20 20) u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1811,Z2412⟩,⟨⟨Z567,Z3375,Z567,Z567⟩,⟨Z1387,Z4106,Z1387,Z1387⟩,(R u7 Z1967 7),Z2579⟩,⟨⟨(R u71 Z723 71),Z3593,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,(R (R Z2164 u105 105) u122 122),Z2760⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z3776,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,(R u1 Z1655 1),(R Z2300 u61 61),Z2885⟩⟩,⟨⟨⟨(R Z473 u66 66),(R u63 Z3231 63),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u57 Z1223 57),Z4050,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1846,Z2446⟩,⟨⟨Z607,Z3420,Z607,Z607⟩,⟨Z1433,Z4126,Z1433,Z1433⟩,(R u71 Z2003 71),Z2620⟩,⟨⟨(R Z761 u8 8),Z3642,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u63 Z1553 63),Z2205,Z2786⟩,⟨⟨Z1037,Z3824,Z1037,Z1037⟩,(R Z1715 u2 2),Z2339,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2917 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1054 u69 69),Z3829,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1724,Z2345⟩,⟨⟨Z481,(R u63 Z3236 63),Z481,Z481⟩,⟨(R u57 Z1232 57),Z4055,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1851,Z2460⟩,⟨⟨Z618,Z3432,Z618,Z618⟩,⟨(R Z1451 u61 61),Z4133,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2017,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z778,Z3656,Z778,Z778⟩,Z1566,(R Z2221 u123 123),Z2794⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u63 (R u57 Z3011 57) 63),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1093 70),Z3876,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,Z2371⟩,⟨⟨Z516,(R u124 Z3303 124),Z516,Z516⟩,⟨Z1312,Z4073,Z1312,Z1312⟩,(R Z1902 u69 69),Z2479⟩,⟨⟨(R u70 Z661 70),Z3500,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1491,Z4156,Z1491,Z1491⟩,(R Z2060 u72 72),(R u124 Z2684 124)⟩,⟨⟨(R u65 Z821 65),Z3713,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1614,Z2253,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4019,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1794 u67 67),Z2389⟩,⟨⟨Z549,Z3328,Z549,Z549⟩,⟨Z1356,Z4093,Z1356,Z1356⟩,(R u70 Z1941 70),Z2511⟩,⟨⟨(R u7 Z697 7),Z3569,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,Z2124,(R Z2725 u61 61)⟩,⟨⟨(R (R Z895 u66 66) u84 84),Z3758,(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,Z1634,(R u124 Z2269 124),(R Z2854 u127 127)⟩⟩,⟨⟨⟨Z451,(R u125 Z3187 125),Z451,Z451⟩,⟨Z1178,(R (R Z4037 u20 20) u84 84),Z1178,Z1178⟩,Z1826,(R Z2429 u127 127)⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨Z1407,Z4113,Z1407,Z1407⟩,(R u7 Z1976 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3610,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 Z1538 63),Z2170,Z2766⟩,⟨⟨Z1006,Z3784,Z1006,Z1006⟩,(R u65 Z1673 65),(R u125 Z2318 125),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2922 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1060 6),Z3835,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,Z2353⟩,⟨⟨Z493,(R u63 Z3267 63),Z493,Z493⟩,⟨Z1274,Z4059,Z1274,Z1274⟩,Z1866,Z2466⟩,⟨⟨Z633,Z3441,Z633,Z633⟩,⟨(R u125 Z1469 125),Z4138,(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2025,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z787 u72 72),Z3665,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1583 u127 127),Z2225,Z2801⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3015 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z3880,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1768 u3 3),Z2377⟩,⟨⟨(R Z524 u67 67),(R u124 Z3307 124),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4079,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1914 6),Z2485⟩,⟨⟨(R u70 Z670 70),Z3519,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1496,(R u57 Z2067 57),(R Z2696 u84 84)⟩,⟨⟨Z845,Z3719,Z845,Z845⟩,Z1618,(R u124 Z2257 124),(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z421,(R u125 (R u121 Z3150 121) 125),Z421,Z421⟩,⟨(R u71 Z1142 71),Z4023,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1798 u67 67),(R u63 Z2396 63)⟩,⟨⟨Z556,Z3337,Z556,Z556⟩,⟨(R (R Z1372 u89 89) u123 123),Z4097,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2551⟩,⟨⟨(R u7 Z704 7),Z3575,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1522,Z2141,Z2753⟩,⟨⟨Z916,Z3762,Z916,Z916⟩,Z1638,Z2280,Z2859⟩⟩,⟨⟨⟨Z459,Z3198,Z459,Z459⟩,⟨Z1198,(R (R Z4041 u20 20) u84 84),Z1198,Z1198⟩,Z1830,(R Z2434 u127 127)⟩,⟨⟨Z584,Z3390,Z584,Z584⟩,⟨(R u124 Z1414 124),Z4117,(R u124 Z1414 124),(R u124 Z1414 124)⟩,(R u71 Z1991 71),Z2600⟩,⟨⟨Z746,Z3616,Z746,Z746⟩,(R u63 Z1544 63),Z2191,Z2771⟩,⟨⟨Z1019,Z3791,Z1019,Z1019⟩,Z1695,Z2331,Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R u57 Z2929 57) u61 61),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u6 Z1071 6),Z3841,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1742 u66 66),Z2359⟩,⟨⟨Z501,(R u63 Z3274 63),Z501,Z501⟩,⟨Z1291,Z4065,Z1291,Z1291⟩,Z1879,Z2470⟩,⟨⟨(R u6 Z642 6),Z3456,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1482,Z4143,Z1482,Z1482⟩,Z2039,Z2653⟩,⟨⟨Z792,Z3672,Z792,Z792⟩,Z1587,Z2232,Z2806⟩⟩,⟨⟨⟨Z368,(R u124 Z3098 124),Z368,Z368⟩,⟨Z1110,Z3884,Z1110,Z1110⟩,Z1775,Z2381⟩,⟨⟨Z528,(R Z3314 u127 127),Z528,Z528⟩,⟨Z1343,Z4083,Z1343,Z1343⟩,(R u6 Z1921 6),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z677 70),Z3545,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1502,(R u57 Z2076 57),Z2704⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z3733,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,Z1622,(R u124 Z2261 124),Z2833⟩⟩,⟨⟨⟨Z431,Z3178,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1802,Z2404⟩,⟨⟨Z561,Z3353,Z561,Z561⟩,⟨Z1376,Z4103,Z1376,Z1376⟩,Z1958,Z2565⟩,⟨⟨(R u71 Z717 71),Z3581,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1528,Z2156,Z2757⟩,⟨⟨Z937,Z3773,Z937,Z937⟩,(R u1 Z1647 1),Z2287,Z2881⟩⟩,⟨⟨⟨(R Z468 u66 66),(R u63 Z3228 63),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R (R Z1214 u72 72) u84 84),(R (R Z4046 u20 20) u84 84),(R (R Z1214 u72 72) u84 84),(R (R Z1214 u72 72) u84 84)⟩,Z1837,Z2438⟩,⟨⟨Z599,Z3413,Z599,Z599⟩,⟨Z1428,Z4123,Z1428,Z1428⟩,(R u71 Z1999 71),Z2616⟩,⟨⟨Z755,Z3632,Z755,Z755⟩,(R u63 Z1549 63),Z2196,Z2783⟩,⟨⟨Z1032,Z3806,Z1032,Z1032⟩,Z1705,Z2335,Z2906⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2954 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1077 6),Z3868,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,Z2366⟩,⟨⟨Z507,Z3284,Z507,Z507⟩,⟨Z1295,Z4069,Z1295,Z1295⟩,Z1889,Z2474⟩,⟨⟨(R u6 Z650 6),Z3488,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1486,Z4149,Z1486,Z1486⟩,Z2048,Z2676⟩,⟨⟨(R u1 Z804 1),Z3707,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1610,Z2241,Z2812⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),(R (R Z4015 u20 20) u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1783,(R u63 Z2385 63)⟩,⟨⟨Z535,Z3320,Z535,Z535⟩,⟨Z1347,Z4088,Z1347,Z1347⟩,Z1926,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z688 7),Z3563,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1510,(R u57 Z2083 57),Z2712⟩,⟨⟨Z880,Z3746,Z880,Z880⟩,Z1627,(R u124 Z2265 124),Z2839⟩⟩,⟨⟨⟨Z440,(R Z3182 u61 61),Z440,Z440⟩,⟨(R u71 Z1156 71),(R (R Z4033 u20 20) u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1812,Z2413⟩,⟨⟨Z569,Z3376,Z569,Z569⟩,⟨(R (R Z1400 u20 20) u60 60),Z4107,(R (R Z1400 u20 20) u60 60),(R (R Z1400 u20 20) u60 60)⟩,(R u7 Z1968 7),Z2580⟩,⟨⟨(R u71 Z726 71),Z3595,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,(R (R Z2166 u105 105) u122 122),Z2761⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z3778,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,(R u1 Z1656 1),(R Z2301 u61 61),Z2887⟩⟩,⟨⟨⟨Z474,(R u63 (R Z3232 u61 61) 63),Z474,Z474⟩,⟨(R u57 Z1225 57),Z4051,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,Z2448⟩,⟨⟨Z609,Z3422,Z609,Z609⟩,⟨Z1434,Z4127,Z1434,Z1434⟩,(R u71 Z2004 71),Z2626⟩,⟨⟨Z766,Z3644,Z766,Z766⟩,Z1555,Z2214,Z2790⟩,⟨⟨Z1041,Z3825,Z1041,Z1041⟩,(R Z1716 u2 2),Z2340,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z2918 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1055 u69 69),Z3830,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1725,Z2346⟩,⟨⟨Z484,(R u63 (R Z3237 u61 61) 63),Z484,Z484⟩,⟨(R u57 Z1234 57),Z4056,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2461⟩,⟨⟨Z619,Z3433,Z619,Z619⟩,⟨(R Z1452 u61 61),Z4134,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2019,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z781,Z3658,Z781,Z781⟩,Z1571,(R (R Z2222 u105 105) u123 123),Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u63 (R u57 Z3012 57) 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z3877,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1757,Z2372⟩,⟨⟨Z519,Z3304,Z519,Z519⟩,⟨(R (R Z1317 u89 89) u122 122),Z4075,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1905,Z2482⟩,⟨⟨(R u70 Z664 70),Z3501,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1492,Z4158,Z1492,Z1492⟩,(R Z2061 u72 72),Z2685⟩,⟨⟨(R u65 Z824 65),Z3715,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1615,Z2254,Z2818⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4020,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u67 67),(R u63 Z2390 63)⟩,⟨⟨Z550,Z3331,Z550,Z550⟩,⟨Z1365,Z4094,Z1365,Z1365⟩,(R u70 Z1944 70),Z2541⟩,⟨⟨(R u7 Z700 7),Z3570,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1518,Z2138,(R Z2726 u61 61)⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z3759,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,Z1635,Z2271,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z453,(R u125 Z3188 125),Z453,Z453⟩,⟨(R (R Z1184 u8 8) u20 20),(R (R Z4038 u20 20) u84 84),(R (R Z1184 u8 8) u20 20),(R (R Z1184 u8 8) u20 20)⟩,Z1827,(R Z2431 u127 127)⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨(R u124 Z1408 124),Z4114,(R u124 Z1408 124),(R u124 Z1408 124)⟩,(R u7 Z1977 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,Z1540,Z2179,Z2767⟩,⟨⟨Z1008,Z3786,Z1008,Z1008⟩,(R u65 Z1679 65),(R Z2324 u105 105),Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2926 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1063 6),Z3837,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,Z2356⟩,⟨⟨(R Z495 u3 3),(R u63 Z3268 63),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1275,Z4061,Z1275,Z1275⟩,Z1869,Z2467⟩,⟨⟨(R u6 Z635 6),Z3443,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u125 Z1474 125),Z4140,(R u125 Z1474 125),(R u125 Z1474 125)⟩,Z2028,Z2647⟩,⟨⟨(R Z789 u72 72),Z3666,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1584 u127 127),Z2227,Z2802⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u124 Z3095 124),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z3881,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1769 u3 3),Z2378⟩,⟨⟨(R Z525 u67 67),(R u124 Z3308 124),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R Z1321 u122 122),Z4080,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1915 6),Z2486⟩,⟨⟨(R u70 Z673 70),Z3521,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1497,(R u57 Z2070 57),Z2700⟩,⟨⟨Z850,Z3721,Z850,Z850⟩,Z1619,Z2258,(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z424,(R (R u125 Z3155 125) u127 127),Z424,Z424⟩,⟨(R u71 Z1144 71),Z4024,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,(R u63 Z2398 63)⟩,⟨⟨Z557,Z3339,Z557,Z557⟩,⟨(R Z1373 u123 123),Z4098,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1950 70),Z2562⟩,⟨⟨(R u7 Z706 7),Z3577,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1523,Z2142,Z2754⟩,⟨⟨(R (R Z919 u3 3) u20 20),Z3763,(R (R Z919 u3 3) u20 20),(R (R Z919 u3 3) u20 20)⟩,Z1639,Z2281,Z2862⟩⟩,⟨⟨⟨Z460,Z3200,Z460,Z460⟩,⟨Z1204,(R (R Z4042 u20 20) u84 84),Z1204,Z1204⟩,Z1831,Z2435⟩,⟨⟨Z586,Z3408,Z586,Z586⟩,⟨(R u124 Z1417 124),Z4118,(R u124 Z1417 124),(R u124 Z1417 124)⟩,(R u71 Z1993 71),Z2607⟩,⟨⟨Z749,Z3619,Z749,Z749⟩,Z1545,Z2193,Z2776⟩,⟨⟨Z1022,Z3801,Z1022,Z1022⟩,Z1698,Z2332,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u57 Z2951 57),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u6 Z1073 6),Z3854,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1743 u66 66),Z2360⟩,⟨⟨Z503,Z3278,Z503,Z503⟩,⟨Z1292,Z4066,Z1292,Z1292⟩,Z1880,Z2471⟩,⟨⟨(R u6 Z644 6),Z3465,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1483,Z4145,Z1483,Z1483⟩,Z2040,Z2659⟩,⟨⟨(R u1 Z795 1),Z3689,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1589,Z2234,Z2807⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z3885,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1777,Z2382⟩,⟨⟨Z529,Z3317,Z529,Z529⟩,⟨Z1344,Z4084,Z1344,Z1344⟩,(R u6 Z1923 6),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z679 70),Z3546,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1507,(R u57 Z2078 57),Z2706⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z3735,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,Z1623,Z2262,Z2835⟩⟩,⟨⟨⟨Z433,(R Z3179 u61 61),Z433,Z433⟩,⟨(R u71 Z1152 71),Z4028,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1803,Z2409⟩,⟨⟨Z565,Z3372,Z565,Z565⟩,⟨Z1378,Z4104,Z1378,Z1378⟩,(R u7 Z1962 7),Z2566⟩,⟨⟨(R u71 Z720 71),Z3589,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1529,Z2158,Z2758⟩,⟨⟨Z939,Z3774,Z939,Z939⟩,(R u1 Z1650 1),(R Z2297 u61 61),Z2883⟩⟩,⟨⟨⟨(R Z469 u66 66),(R u63 Z3229 63),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R (R Z1215 u72 72) u84 84),Z4048,(R (R Z1215 u72 72) u84 84),(R (R Z1215 u72 72) u84 84)⟩,Z1839,Z2439⟩,⟨⟨(R Z601 u5 5),Z3415,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1430,Z4124,Z1430,Z1430⟩,(R u71 Z2000 71),Z2618⟩,⟨⟨Z758,Z3635,Z758,Z758⟩,(R u63 Z1550 63),Z2201,Z2784⟩,⟨⟨Z1034,Z3817,Z1034,Z1034⟩,Z1707,Z2336,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R u57 Z2955 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1086 70),Z3873,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,Z2367⟩,⟨⟨Z510,(R Z3290 u60 60),Z510,Z510⟩,⟨Z1306,Z4070,Z1306,Z1306⟩,Z1890,Z2475⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1487,Z4151,Z1487,Z1487⟩,Z2051,(R u124 Z2678 124)⟩,⟨⟨(R u1 Z806 1),Z3708,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1611,Z2250,Z2813⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u124 (R Z3103 u123 123) 124),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4016,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2386⟩,⟨⟨Z538,Z3321,Z538,Z538⟩,⟨Z1348,Z4090,Z1348,Z1348⟩,(R u70 Z1935 70),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z691 7),Z3564,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2117,(R Z2721 u61 61)⟩,⟨⟨Z889,Z3749,Z889,Z889⟩,Z1629,(R u124 Z2266 124),Z2844⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3183 u61 61),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1158,(R (R Z4034 u20 20) u84 84),Z1158,Z1158⟩,Z1820,Z2415⟩,⟨⟨Z570,Z3378,Z570,Z570⟩,⟨Z1402,Z4108,Z1402,Z1402⟩,(R u7 Z1971 7),Z2583⟩,⟨⟨(R u71 Z727 71),Z3596,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1533,(R (R Z2167 u105 105) u122 122),Z2762⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z3780,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,(R u1 Z1659 1),(R Z2302 u61 61),Z2888⟩⟩,⟨⟨⟨Z477,(R u63 (R Z3233 u61 61) 63),Z477,Z477⟩,⟨(R u57 Z1226 57),Z4052,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1848,Z2456⟩,⟨⟨Z610,Z3424,Z610,Z610⟩,⟨Z1439,Z4128,Z1439,Z1439⟩,Z2005,Z2627⟩,⟨⟨Z769,Z3645,Z769,Z769⟩,Z1561,(R (R Z2217 u105 105) u123 123),Z2791⟩,⟨⟨Z1043,Z3826,Z1043,Z1043⟩,(R Z1718 u2 2),Z2341,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2920 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1056 u69 69),Z3831,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,Z2348⟩,⟨⟨Z487,Z3264,Z487,Z487⟩,⟨(R u57 Z1235 57),Z4057,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1853,Z2464⟩,⟨⟨(R Z627 u69 69),Z3434,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1453 u61 61),Z4135,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2022,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z784,Z3661,Z784,Z784⟩,Z1572,Z2223,Z2797⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z3013 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1097 70),Z3878,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2374⟩,⟨⟨(R Z521 u67 67),Z3305,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4077,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2483⟩,⟨⟨(R u70 Z667 70),Z3505,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1493,Z4160,Z1493,Z1493⟩,(R Z2062 u72 72),(R u124 Z2687 124)⟩,⟨⟨(R u65 Z830 65),Z3716,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1616,(R u124 Z2255 124),Z2819⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1796 u67 67),(R u63 Z2392 63)⟩,⟨⟨Z551,Z3333,Z551,Z551⟩,⟨(R (R Z1370 u89 89) u123 123),Z4095,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2547⟩,⟨⟨(R u7 Z701 7),Z3572,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1519,Z2139,(R u125 Z2728 125)⟩,⟨⟨Z898,Z3760,Z898,Z898⟩,Z1636,Z2276,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z454,(R u125 Z3193 125),Z454,Z454⟩,⟨(R (R Z1186 u8 8) u20 20),(R (R Z4039 u20 20) u84 84),(R (R Z1186 u8 8) u20 20),(R (R Z1186 u8 8) u20 20)⟩,Z1828,(R Z2432 u127 127)⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨(R u124 Z1411 124),Z4115,(R u124 Z1411 124),(R u124 Z1411 124)⟩,(R u7 Z1978 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z739,Z3614,Z739,Z739⟩,(R u63 Z1541 63),Z2181,Z2768⟩,⟨⟨Z1013,Z3787,Z1013,Z1013⟩,(R (R Z1687 u105 105) u113 113),Z2329,Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R u57 Z2927 57),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u6 Z1067 6),Z3839,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1736,Z2357⟩,⟨⟨(R Z496 u3 3),(R u63 Z3272 63),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1277,Z4063,Z1277,Z1277⟩,(R Z1874 u5 5),Z2468⟩,⟨⟨(R u6 Z638 6),Z3445,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1475 u89 89),Z4141,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2033 u8 8),Z2648⟩,⟨⟨(R Z790 u72 72),Z3668,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1585 u127 127),Z2228,Z2803⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u124 Z3096 124),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z3882,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1772 u3 3),Z2379⟩,⟨⟨(R Z526 u67 67),(R u124 Z3309 124),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1322,Z4081,Z1322,Z1322⟩,(R u6 Z1918 6),Z2487⟩,⟨⟨(R u70 Z674 70),Z3522,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1499,(R u57 Z2072 57),Z2701⟩,⟨⟨Z854,Z3722,Z854,Z854⟩,Z1620,(R u124 Z2259 124),(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z425,Z3158,Z425,Z425⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,(R u63 Z2399 63)⟩,⟨⟨Z559,Z3341,Z559,Z559⟩,⟨(R (R Z1374 u89 89) u123 123),Z4100,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1951 70),Z2563⟩,⟨⟨Z709,Z3578,Z709,Z709⟩,Z1525,Z2143,Z2755⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z3764,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,Z1640,Z2283,Z2878⟩⟩,⟨⟨⟨Z463,(R Z3210 u122 122),Z463,Z463⟩,⟨(R (R Z1210 u72 72) u84 84),(R (R Z4043 u20 20) u84 84),(R (R Z1210 u72 72) u84 84),(R (R Z1210 u72 72) u84 84)⟩,Z1835,Z2436⟩,⟨⟨Z590,Z3410,Z590,Z590⟩,⟨(R u124 Z1420 124),Z4119,(R u124 Z1420 124),(R u124 Z1420 124)⟩,(R u71 Z1994 71),Z2610⟩,⟨⟨Z751,Z3620,Z751,Z751⟩,Z1546,Z2194,Z2780⟩,⟨⟨(R Z1025 u5 5),Z3803,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2333,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u57 Z2952 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1074 6),Z3861,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1744 u66 66),Z2361⟩,⟨⟨Z504,Z3279,Z504,Z504⟩,⟨Z1293,Z4067,Z1293,Z1293⟩,Z1883,Z2472⟩,⟨⟨(R u6 Z647 6),Z3469,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1484,Z4147,Z1484,Z1484⟩,Z2043,Z2674⟩,⟨⟨(R u1 Z798 1),Z3690,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1590,Z2236,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z3886,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1778,Z2383⟩,⟨⟨Z530,Z3318,Z530,Z530⟩,⟨Z1345,Z4085,Z1345,Z1345⟩,(R u6 Z1924 6),(R u57 Z2497 57)⟩,⟨⟨Z682,Z3548,Z682,Z682⟩,Z1508,(R u57 Z2080 57),Z2707⟩,⟨⟨Z876,Z3737,Z876,Z876⟩,Z1624,(R u124 Z2263 124),Z2836⟩⟩,⟨⟨⟨Z434,(R Z3180 u61 61),Z434,Z434⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1805,Z2410⟩,⟨⟨Z566,Z3373,Z566,Z566⟩,⟨Z1381,Z4105,Z1381,Z1381⟩,(R u7 Z1965 7),Z2567⟩,⟨⟨(R u71 Z721 71),Z3591,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1530,Z2161,Z2759⟩,⟨⟨Z942,Z3775,Z942,Z942⟩,(R u1 Z1653 1),(R Z2299 u61 61),Z2884⟩⟩,⟨⟨⟨(R Z472 u66 66),(R u63 Z3230 63),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u57 Z1220 57),Z4049,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1841,Z2444⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1431,Z4125,Z1431,Z1431⟩,(R u71 Z2002 71),Z2619⟩,⟨⟨(R Z760 u8 8),Z3641,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u63 Z1552 63),Z2203,Z2785⟩,⟨⟨Z1035,Z3823,Z1035,Z1035⟩,Z1710,Z2337,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R u57 Z2956 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z3874,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,Z2368⟩,⟨⟨Z512,(R u124 Z3301 124),Z512,Z512⟩,⟨Z1307,Z4071,Z1307,Z1307⟩,(R Z1900 u69 69),Z2477⟩,⟨⟨(R u6 Z653 6),Z3495,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1488,Z4153,Z1488,Z1488⟩,Z2054,Z2679⟩,⟨⟨(R u1 Z808 1),Z3710,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1612,Z2251,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u124 (R Z3104 u122 122) 124),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4017,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,Z2387⟩,⟨⟨Z539,Z3323,Z539,Z539⟩,⟨Z1353,Z4091,Z1353,Z1353⟩,(R u70 Z1938 70),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z694 7),Z3566,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,Z2118,(R Z2722 u61 61)⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z3756,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,Z1630,Z2267,Z2845⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3184,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1163,(R (R Z4035 u20 20) u84 84),Z1163,Z1163⟩,Z1821,Z2419⟩,⟨⟨Z574,Z3380,Z574,Z574⟩,⟨Z1404,Z4109,Z1404,Z1404⟩,(R u7 Z1973 7),Z2586⟩,⟨⟨(R u71 Z729 71),Z3602,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,(R (R Z2168 u105 105) u122 122),Z2764⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z3782,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,Z1661,(R u125 Z2305 125),Z2890⟩⟩,⟨⟨⟨Z478,(R u63 (R Z3234 u61 61) 63),Z478,Z478⟩,⟨(R u57 Z1229 57),Z4053,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1849,Z2458⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨Z1440,Z4130,Z1440,Z1440⟩,Z2011,Z2630⟩,⟨⟨Z775,Z3651,Z775,Z775⟩,Z1562,(R (R Z2219 u105 105) u123 123),Z2792⟩,⟨⟨(R Z1051 u69 69),Z3827,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1721,Z2342,(R u57 Z2914 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
