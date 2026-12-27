import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2273922 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 4228243495) (lf 131954818023496) (lf 4228243495) (lf 4228243495)) (lf 16040714439) (lf 130857723322538)) (node (node (lf 663569) (lf 3408255) (lf 663569) (lf 663569)) (lf 1564861) (lf 53332287348761) (lf 131407411994799)) (node (node (lf 6241361941) (lf 14630838362) (lf 6241361941) (lf 6241361941)) (lf 13624729795) (lf 1826911) (lf 17114579134)) (node (node (lf 125355869642884) (lf 136349643374616) (lf 125355869642884) (lf 125355869642884)) (lf 119310502125765) (lf 13208337187768711561254) (lf 3522841))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 62125695672361) (lf 125358687682646) (lf 62125695672361) (lf 62125695672361)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 83418980732527781374738436) (lf 442373) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11658900736126696652828) (lf 119311441764505) (lf 132507192107217)) (node (node (lf 2080595991) (lf 17046757502) (lf 2080595991) (lf 2080595991)) (lf 125907840311491) (lf 122610245099679) (lf 8389599297)) (node (node (lf 89464347826474012186542088) (lf 138549740404776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 58829979623499) (lf 66528037642343) (lf 3408169))) (node (node (node (lf 368657) (lf 3539303) (lf 368657) (lf 368657)) (node (lf 1387141674337476628) (lf 15435874400) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 121510599237829) (lf 139104127590605)) (node (node (lf 117657945956486) (lf 15435874309) (lf 117657945956486) (lf 117657945956486)) (lf 12953575599) (lf 104576584825608357357961242) (lf 136904835801273)) (node (node (lf 8191210140627843104918) (lf 14362484822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 47834057990211) (lf 106389051217826615441096736) (lf 3326211)) (node (node (lf 25841543503907) (lf 12885426230) (lf 25841543503907) (lf 25841543503907)) (lf 5167996997) (lf 132506789404901) (lf 3408183))) (node (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 66524279136297) (lf 139653412798566) (lf 66524279136297) (lf 66524279136297)) (lf 12617996333166656798742) (lf 61030076833839)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115691323553) (lf 53332555767885) (lf 8389500989)) (node (node (lf 2886000675) (lf 16912621692) (lf 2886000675) (lf 2886000675)) (lf 8486430125394151096454) (lf 13134568226422339960868) (lf 3326221)) (node (node (lf 11879686315) (lf 119859653066816) (lf 11879686315) (lf 11879686315)) (lf 5436465227) (lf 136905372803273) (lf 3211591)))) (node (node (node (node (lf 13020217476) (lf 3359063) (lf 13020217476) (lf 13020217476)) (node (lf 11879702695) (lf 117661971955796) (lf 11879702695) (lf 11879702695)) (lf 53331750412361) (lf 1941613)) (node (node (lf 1712273) (lf 1105925) (lf 1712273) (lf 1712273)) (lf 1548443) (lf 53332287332425) (lf 140203773452463)) (node (node (lf 14832345243) (lf 15301927012) (lf 14832345243) (lf 14832345243)) (lf 55530236715075) (lf 69825498701911) (lf 8523849849)) (node (node (lf 30239724216359) (lf 11274731560) (lf 30239724216359) (lf 30239724216359)) (lf 119310502125705) (lf 131407143297191) (lf 3277083))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 136353804124246) (lf 132503030849709) (lf 132503030849709)) (lf 5839151123) (lf 132507057873101)) (node (node (lf 954848893111279748) (lf 13422362629) (lf 954848893111279748) (lf 954848893111279748)) (lf 16980091053) (lf 136903762026697) (lf 1085498367919587536)) (node (node (lf 6375596055) (lf 11275477032) (lf 6375596055) (lf 6375596055)) (lf 125908377215173) (lf 140202699579551) (lf 8121098337)) (node (node (lf 101716168335525) (lf 13422362676) (lf 101716168335525) (lf 101716168335525)) (lf 12175328513094859710530) (lf 66527500754985) (lf 3522857))) (node (node (node (lf 1417361) (lf 3457387) (lf 1417361) (lf 1417361)) (node (lf 1396149973103861782) (lf 16912449632) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 120960776315076) (lf 8855504637150434525356)) (node (node (lf 13745439023113) (lf 16107044869) (lf 13745439023113) (lf 13745439023113)) (lf 140200686117023) (lf 121510733373595) (lf 136904768684216)) (node (node (lf 35736342732825) (lf 1187936) (lf 35736342732825) (lf 35736342732825)) (lf 98531217785703672605851654) (lf 6778806307) (lf 3482023)) (node (node (lf 11745468587) (lf 14630469686) (lf 11745468587) (lf 11745468587)) (lf 14027432139) (lf 136905372803303) (lf 3522871))) (node (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 66524816023605) (lf 139653681234026) (lf 66524816023605) (lf 66524816023605)) (lf 122060287959238) (lf 69826438291503)) (node (node (lf 7969822190145161560200) (lf 1105972) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 869299194305118368) (lf 121510733455565) (lf 16980476124)) (node (node (lf 29139809902627) (lf 10200973336) (lf 29139809902627) (lf 29139809902627)) (lf 1646665) (lf 129757943210180) (lf 3260687)) (node (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 7449731147) (lf 9150666052579048063144) (lf 3424585)))) (node (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (lf 101553901350691461298487312) (lf 59930565189709)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (lf 1400987) (lf 48933972287513) (lf 9372026984762365821102)) (node (node (lf 12684861589) (lf 15704580202) (lf 12684861589) (lf 12684861589)) (lf 55531042054213) (lf 52232909938719) (lf 8523817073)) (node (node (lf 56628540137507) (lf 117659019165736) (lf 56628540137507) (lf 56628540137507)) (lf 119310502109321) (lf 127558852591782) (lf 3277089))) (node (node (node (lf 40134926082057) (lf 3457381) (lf 40134926082057) (lf 40134926082057)) (node (lf 132503030833321) (lf 125358956118106) (lf 132503030833321) (lf 132503030833321)) (lf 48933972369429) (lf 130307900350637)) (node (node (lf 30238650343447) (lf 14362001413) (lf 30238650343447) (lf 30238650343447)) (lf 1135012671898615964) (lf 1117012018962530504) (lf 1085498367650955440)) (node (node (lf 12819112095) (lf 1187894) (lf 12819112095) (lf 12819112095)) (lf 8412670172895966150788) (lf 1144036915530023070) (lf 14167666970339759226944)) (node (node (lf 101716705222821) (lf 786484) (lf 101716705222821) (lf 101716705222821)) (lf 120410416439491) (lf 62129454227497) (lf 3309873))) (node (node (node (lf 1679493) (lf 3482023) (lf 1679493) (lf 1679493)) (node (lf 35737953558581) (lf 131956697071716) (lf 35737953558581) (lf 35737953558581)) (lf 1761367) (lf 1957999)) (node (node (lf 84628054252196339615170568) (lf 16912449541) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1581121) (lf 120960977551514) (lf 8389615723)) (node (node (lf 87046201075363972919820304) (lf 15436226662) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 118211393167559) (lf 7181459523) (lf 3178761)) (node (node (lf 3020251173) (lf 15704342582) (lf 3020251173) (lf 3020251173)) (lf 14027432133) (lf 136904835915945) (lf 3277119))) (node (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 35737953443865) (lf 138555109113976) (lf 35737953443865) (lf 35737953443865)) (lf 122060220711062) (lf 132507192090799)) (node (node (lf 14698127515) (lf 12886007872) (lf 14698127515) (lf 14698127515)) (lf 1597507) (lf 139103053766813) (lf 139104060407996)) (node (node (lf 55528357437477) (lf 116558433779736) (lf 55528357437477) (lf 55528357437477)) (lf 57729259970569) (lf 129757741613220) (lf 3195157)) (node (node (lf 15906218149) (lf 139650862661696) (lf 15906218149) (lf 15906218149)) (lf 14027448523) (lf 61030211084363) (lf 3162443)))) (node (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 16040583343) (lf 138552693194836) (lf 16040583343) (lf 16040583343)) (lf 1080978823360118928) (lf 68727060930661)) (node (node (lf 46731190542357) (lf 11274616837) (lf 46731190542357) (lf 46731190542357)) (lf 35738221977629) (lf 66526963769369) (lf 7584211025)) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (lf 112713432342723) (lf 69825364418591) (lf 8523751489)) (node (node (lf 95668787273862) (lf 126455112319016) (lf 95668787273862) (lf 95668787273862)) (lf 8560262138234951729288) (lf 62129454243941) (lf 3227941))) (node (node (node (lf 6198790635083801870468) (lf 3408231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8855234388183685070992) (lf 136354072559706) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12544200349672429731908) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 786437) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956087) (lf 1117012018828214424) (lf 811091)) (node (node (lf 14966579355) (lf 13422960712) (lf 14966579355) (lf 14966579355)) (lf 56629748359235) (lf 6510321745) (lf 3219847)) (node (node (lf 8560118005452542083208) (lf 16107044916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 981897982156300482) (lf 66528037642313) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 3424627) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 35737953558569) (lf 128658296356966) (lf 35737953558569) (lf 35737953558569)) (lf 12617996333166656897094) (lf 62129856897103)) (node (node (lf 119309428007063) (lf 1187847) (lf 119309428007063) (lf 119309428007063)) (lf 4362592305) (lf 68725987057755) (lf 8255266907)) (node (node (lf 725166411895472272) (lf 16107315312) (lf 725166411895472272) (lf 725166411895472272)) (lf 127007486173379) (lf 13134568226422340206660) (lf 3178765)) (node (node (lf 7315267629) (lf 17046683702) (lf 7315267629) (lf 7315267629)) (lf 15906480325) (lf 132506789388457) (lf 3178821))) (node (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 136902151184537) (lf 66526426882133) (lf 140203907735759)) (node (node (lf 2214830107) (lf 14228185172) (lf 2214830107) (lf 2214830107)) (lf 5033746499) (lf 995415378645057692) (lf 14093884496544365527102)) (node (node (lf 88255274378863047984037892) (lf 125354526933016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 99135754527523827993837576) (lf 57731273252903) (lf 3408153)) (node (node (lf 3288719399) (lf 13422559304) (lf 3288719399) (lf 3288719399)) (lf 13893198023) (lf 131407546245291) (lf 3244369))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473749) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449468967) (lf 136352864600136) (lf 7449468967) (lf 7449468967)) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 1187977) (lf 3441023) (lf 1187977) (lf 1187977)) (lf 12819341483) (lf 66526426882121) (lf 140203773485263)) (node (node (lf 10805813403) (lf 786439) (lf 10805813403) (lf 10805813403)) (lf 111063963566275) (lf 53332690034775) (lf 140203706269886)) (node (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (lf 128106595147973) (lf 13208364209916567142438) (lf 3162395))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 62126769446953) (lf 126458199326806) (lf 62126769446953) (lf 62126769446953)) (lf 5704933395) (lf 110016824881924623630434348)) (node (node (lf 117108525703317) (lf 1089590) (lf 117108525703317) (lf 117108525703317)) (lf 12953559213) (lf 136903762043081) (lf 132507192107185)) (node (node (lf 4228112411) (lf 10200743953) (lf 4228112411) (lf 4228112411)) (lf 125908377182403) (lf 140202699612367) (lf 8389533793)) (node (node (lf 89464347826477860678582280) (lf 139649252048936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 58829979639883) (lf 62129454243913) (lf 3424553))) (node (node (node (lf 630801) (lf 3359083) (lf 630801) (lf 630801)) (node (lf 1387139475112755220) (lf 15704342624) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 121510599237781) (lf 139104127590573)) (node (node (lf 963857191877664902) (lf 15436128358) (lf 963857191877664902) (lf 963857191877664902)) (lf 12953575583) (lf 104576584816600607743361050) (lf 16712007896)) (node (node (lf 1318945) (lf 14630469649) (lf 1318945) (lf 1318945)) (lf 56630687883331) (lf 6913040483) (lf 3350935)) (node (node (lf 58826892337187) (lf 13422362678) (lf 58826892337187) (lf 58826892337187)) (lf 6241755211) (lf 136904835916005) (lf 3424567))) (node (node (node (lf 9961593105864873607174) (lf 3375481) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 66524279136281) (lf 131957099724906) (lf 66524279136281) (lf 66524279136281)) (lf 12617996332616565440534) (lf 69826438324303)) (node (node (lf 7969714099905612644488) (lf 11274616839) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557171377) (lf 68725987057749) (lf 68726792364093)) (node (node (lf 6644097059) (lf 17046683665) (lf 6644097059) (lf 6644097059)) (lf 8486466154191170060422) (lf 130307766132933) (lf 3162383)) (node (node (lf 11611234469) (lf 12885688384) (lf 11611234469) (lf 11611234469)) (lf 5436465223) (lf 136905372803241) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 119860995244116) (lf 12819243183) (lf 12819243183)) (lf 62127843434569) (lf 62129722712165)) (node (node (lf 1543675923) (lf 1089543) (lf 1543675923) (lf 1543675923)) (lf 1564843) (lf 66526963769429) (lf 9372026984762366017742)) (node (node (lf 10805813397) (lf 15435874311) (lf 10805813397) (lf 10805813397)) (lf 55531042021443) (lf 53332690001951) (lf 8523849841)) (node (node (lf 56628003282983) (lf 105564391079976) (lf 56628003282983) (lf 56628003282983)) (lf 119311039013061) (lf 130857454854342) (lf 3326235))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 106114751783081) (lf 138552827412566) (lf 106114751783081) (lf 106114751783081)) (lf 6107586627) (lf 132507057873069)) (node (node (lf 1237015) (lf 13422862408) (lf 1237015) (lf 1237015)) (lf 16980091037) (lf 119311307448473) (lf 1085498367919587504)) (node (node (lf 6375858207) (lf 426001) (lf 6375858207) (lf 6375858207)) (lf 125908377247941) (lf 1144036915530088654) (lf 8121098305)) (node (node (lf 92919941079177) (lf 14227767348) (lf 92919941079177) (lf 92919941079177)) (lf 120410282221763) (lf 57731273269289) (lf 3195179))) (node (node (node (lf 1679505) (lf 3342701) (lf 1679505) (lf 1679505)) (node (lf 1396146674501730326) (lf 17046683744) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 120960776315028) (lf 9298240007368015970476)) (node (node (lf 31338296188951) (lf 16107217008) (lf 31338296188951) (lf 31338296188951)) (lf 17114325167) (lf 122610245001371) (lf 136904768684216)) (node (node (lf 53328528777241) (lf 15301640209) (lf 53328528777241) (lf 53328528777241)) (lf 113812943986883) (lf 7181492323) (lf 3514795)) (node (node (lf 15772000427) (lf 786486) (lf 15772000427) (lf 15772000427)) (lf 13758980293) (lf 132506789404873) (lf 3178813))) (node (node (node (lf 1302663) (lf 3473785) (lf 1302663) (lf 1302663)) (node (lf 31339638497305) (lf 136355548954736) (lf 31339638497305) (lf 31339638497305)) (lf 122060287959190) (lf 132507192090855)) (node (node (lf 1269787) (lf 442375) (lf 1269787) (lf 1269787)) (lf 869299194305052832) (lf 139103053766869) (lf 16980476092)) (node (node (lf 55528088969251) (lf 10200989720) (lf 55528088969251) (lf 55528088969251)) (lf 40136939708425) (lf 129757943210148) (lf 3293455)) (node (node (lf 12685025453) (lf 131954281152576) (lf 12685025453) (lf 12685025453)) (lf 6375989319) (lf 8855486620552901755048) (lf 3457353)))) (node (node (node (node (lf 565253) (lf 3539287) (lf 565253) (lf 565253)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (lf 132505178595529) (lf 59930565189677)) (node (node (lf 29138736029715) (lf 1187973) (lf 29138736029715) (lf 29138736029715)) (lf 104466222497946) (lf 66526426865689) (lf 9372026984762097385646)) (node (node (lf 14832345237) (lf 16107044871) (lf 14832345237) (lf 14832345237)) (lf 55531042086981) (lf 69825364451407) (lf 8523817057)) (node (node (lf 56628540203047) (lf 119858042454056) (lf 56628540203047) (lf 56628540203047)) (lf 8560262142083443769540) (lf 1071984270166769830) (lf 3424547))) (node (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 132504104607917) (lf 126458467762266) (lf 132504104607917) (lf 132504104607917)) (lf 46734814781461) (lf 139104127639757)) (node (node (lf 47830836387863) (lf 14362386518) (lf 47830836387863) (lf 47830836387863)) (lf 1564735) (lf 977398781112287384) (lf 1085497268139327664)) (node (node (lf 14966595743) (lf 12885426193) (lf 14966595743) (lf 14966595743)) (lf 8412670172896167501956) (lf 1144036915261587614) (lf 3162371)) (node (node (lf 128104984289445) (lf 15301640244) (lf 128104984289445) (lf 128104984289445)) (lf 129206509461699) (lf 66527500738633) (lf 3375413))) (node (node (node (lf 1417373) (lf 3506545) (lf 1417373) (lf 1417373)) (node (lf 31339772813353) (lf 136354743648356) (lf 31339772813353) (lf 31339772813353)) (lf 48934106488855) (lf 62129856929895)) (node (node (lf 84628054252200188107210760) (lf 16912523388) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738356260913) (lf 122060489179290) (lf 8389615707)) (node (node (lf 106113677910173) (lf 15704342545) (lf 106113677910173) (lf 106113677910173)) (lf 127007486189767) (lf 7181459491) (lf 3211529)) (node (node (lf 4094009387) (lf 16107044918) (lf 4094009387) (lf 4094009387)) (lf 14832771277) (lf 128108608430249) (lf 3309887))) (node (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 66524279021593) (lf 139654620758136) (lf 66524279021593) (lf 66524279021593)) (lf 1777753) (lf 140203907735783)) (node (node (lf 14698143899) (lf 13422362631) (lf 14698143899) (lf 14698143899)) (lf 4765294659) (lf 139103053717709) (lf 2089087)) (node (node (lf 55528894308389) (lf 117657945423896) (lf 55528894308389) (lf 55528894308389)) (lf 57729796874249) (lf 1062977070777794724) (lf 3277077)) (node (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 14027448519) (lf 109412288176133265261609034) (lf 3244363)))) (node (node (node (node (lf 1613957) (lf 3490139) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (lf 1080978823225868432) (lf 62129722662989)) (node (node (lf 46732801155093) (lf 11275378728) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311925) (lf 66526426767385) (lf 7584210993)) (node (node (lf 2214846487) (lf 16912449543) (lf 2214846487) (lf 2214846487)) (lf 117111478853827) (lf 105785658228184424664121374) (lf 8523620417)) (node (node (lf 126455515504774) (lf 128654135607336) (lf 126455515504774) (lf 126455515504774)) (lf 8560262142083443769480) (lf 66527500755045) (lf 3211559))) (node (node (node (lf 7379382255801213173892) (lf 3424615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8855301943827497287824) (lf 138553095848026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12544200349672429731860) (lf 132507057823917)) (node (node (lf 84023517438318590189256710) (lf 1089632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216672815) (lf 1794139) (lf 203417839222866)) (node (node (lf 12819095703) (lf 14227767313) (lf 12819095703) (lf 12819095703)) (lf 47834058006599) (lf 53332555735073) (lf 3227907)) (node (node (lf 8560118009301034123400) (lf 16643981364) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1053955576194228418) (lf 66528037642281) (lf 3506485))) (node (node (node (lf 253969) (lf 3473779) (lf 253969) (lf 253969)) (node (lf 35737953558553) (lf 131956831289446) (lf 35737953558553) (lf 35737953558553)) (lf 103366625961301253300994070) (lf 62129856897071)) (node (node (lf 119307817394325) (lf 1105937) (lf 119307817394325) (lf 119307817394325)) (lf 4362592289) (lf 51133398294605) (lf 2072701)) (node (node (lf 864779649745649808) (lf 16643981329) (lf 864779649745649808) (lf 864779649745649808)) (lf 127008023044291) (lf 13134568226422340206628) (lf 3195149)) (node (node (lf 4094009381) (lf 109964048269376) (lf 4094009381) (lf 4094009381)) (lf 15906611405) (lf 136904835899593) (lf 3195205))) (node (node (node (lf 139273) (lf 3473789) (lf 139273) (lf 139273)) (lf 136901614182553) (lf 48934106603545) (lf 140203907735727)) (node (node (lf 1946378261) (lf 14362001415) (lf 1946378261) (lf 1946378261)) (lf 6644392003) (lf 1135028616763703452) (lf 140203773386943)) (node (node (lf 125905692598437) (lf 126454038577176) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527527676485877768) (lf 13208364209916567371846) (lf 3424537)) (node (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 14966972619) (lf 130307900137643) (lf 3342673))))) (node (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 138551887888456) (lf 7449600047) (lf 7449600047)) (lf 8781650092566125297862) (lf 129758144315562)) (node (node (lf 1319057) (lf 3506559) (lf 1319057) (lf 1319057)) (lf 12819341467) (lf 48934106505241) (lf 140203773485231)) (node (node (lf 10537361557) (lf 1106016) (lf 10537361557) (lf 10537361557)) (lf 1613893) (lf 69825498701915) (lf 140203706269886)) (node (node (lf 30239321546787) (lf 139648178307096) (lf 30239321546787) (lf 30239321546787)) (lf 119311039013063) (lf 13208364209366475784230) (lf 3195163))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (node (lf 91882494649641645491191824) (lf 128657222615126) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6107619411) (lf 132507057873125)) (node (node (lf 85772108734596) (lf 12885426181) (lf 85772108734596) (lf 85772108734596)) (lf 12953559197) (lf 119311441666201) (lf 132507057856689)) (node (node (lf 6375596059) (lf 10201735192) (lf 6375596059) (lf 6375596059)) (lf 117111747322053) (lf 140202699612319) (lf 8389533761)) (node (node (lf 89464347826477860678565896) (lf 442420) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 58829979607107) (lf 62129454243881) (lf 3457321))) (node (node (node (lf 9887797121271134814212) (lf 3391851) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 34638307581975) (lf 16107044960) (lf 34638307581975) (lf 34638307581975)) (lf 119311307415701) (lf 9298240007368016167116)) (node (node (lf 117658348609670) (lf 15704342533) (lf 117658348609670) (lf 117658348609670)) (lf 17114341567) (lf 122610379350219) (lf 16712007864)) (node (node (lf 53328528793625) (lf 14630920282) (lf 53328528793625) (lf 53328528793625)) (lf 56630687948871) (lf 7181475939) (lf 3416479)) (node (node (lf 58827026554915) (lf 14227767350) (lf 58827026554915) (lf 58827026554915)) (lf 5436448837) (lf 128108608659657) (lf 3473719))) (node (node (node (lf 1302673) (lf 3408249) (lf 1302673) (lf 1302673)) (node (lf 35737953542185) (lf 136355146301546) (lf 35737953542185) (lf 35737953542185)) (lf 122610110881991) (lf 69826438324271)) (node (node (lf 7969822186296669536392) (lf 11275395112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7121298999747529801888) (lf 53332555767837) (lf 14020088513050138345532)) (node (node (lf 10699552938607316860963) (lf 17046839422) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 8486466157489772093574) (lf 128108474179749) (lf 3211535)) (node (node (lf 12684992683) (lf 125357211287616) (lf 12684992683) (lf 12684992683)) (lf 5302214727) (lf 132506789159081) (lf 3375433)))) (node (node (node (node (lf 73733) (lf 3424599) (lf 73733) (lf 73733)) (node (lf 16040468655) (lf 14227865684) (lf 16040468655) (lf 16040468655)) (lf 62128917192777) (lf 68727060930667)) (node (node (lf 1812111379) (lf 1106053) (lf 1812111379) (lf 1812111379)) (lf 1564827) (lf 53332287332377) (lf 9372026984762366017710)) (node (node (lf 12684894365) (lf 15436144742) (lf 12684894365) (lf 12684894365)) (lf 46734412161093) (lf 52232909938767) (lf 8523849825)) (node (node (lf 56628540153895) (lf 109962437656616) (lf 56628540153895) (lf 56628540153895)) (lf 128107132035269) (lf 130857454854310) (lf 3178785))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 132504104607919) (lf 139652339056726) (lf 132504104607919) (lf 132504104607919)) (lf 6107586579) (lf 139104127639781)) (node (node (lf 30238247673875) (lf 14227767301) (lf 30238247673875) (lf 30238247673875)) (lf 139101174472877) (lf 136903762026649) (lf 8892402629997261095088)) (node (node (lf 10805829787) (lf 1187892) (lf 10805829787) (lf 10805829787)) (lf 7822338331541218279556) (lf 1004422578034032798) (lf 8120967233)) (node (node (lf 101716705222823) (lf 14362001460) (lf 101716705222823) (lf 101716705222823)) (lf 129206375243971) (lf 66528037642341) (lf 3178801))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (node (lf 11437260579666835849238) (lf 126459138850916) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 118761551593620) (lf 9298226494919463764140)) (node (node (lf 48932092846103) (lf 16643981317) (lf 48932092846103) (lf 48932092846103)) (lf 17114325151) (lf 122060556427466) (lf 136904768684216)) (node (node (lf 53330676293657) (lf 15302008932) (lf 53330676293657) (lf 53330676293657)) (lf 118210990497987) (lf 6913024067) (lf 3547567)) (node (node (lf 15772016811) (lf 15301640246) (lf 15772016811) (lf 15772016811)) (lf 14832738507) (lf 132506789404841) (lf 3277117))) (node (node (node (lf 1433735) (lf 3506553) (lf 1433735) (lf 1433735)) (node (lf 66524279119913) (lf 138554572243056) (lf 66524279119913) (lf 66524279119913)) (lf 118761685827734) (lf 140203907735787)) (node (node (lf 1270031589472165906) (lf 1105974) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 869299194036617376) (lf 121510733455517) (lf 16980345020)) (node (node (lf 55528894275619) (lf 105563317338136) (lf 55528894275619) (lf 55528894275619)) (lf 44535120437257) (lf 1062977070777794724) (lf 3326223)) (node (node (lf 15906250925) (lf 136352327729216) (lf 15906250925) (lf 15906250925)) (lf 7449731143) (lf 1925227) (lf 3490121)))) (node (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 131955623329876) (lf 12819226791) (lf 12819226791)) (lf 132505178579145) (lf 68726792478797)) (node (node (lf 46732801122323) (lf 10200743941) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 66526963769417) (lf 9372022478413690945710)) (node (node (lf 14832607389) (lf 16107233392) (lf 14832607389) (lf 14832607389)) (lf 97926681079912863791333380) (lf 69825364451359) (lf 8523817025)) (node (node (lf 88859811084653856798556166) (lf 11275075624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7969930299079227113608) (lf 130857387475110) (lf 3522851))) (node (node (node (lf 79791760605864921497911300) (lf 3539301) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132504104607913) (lf 128657491050586) (lf 132504104607913) (lf 132504104607913)) (lf 48933972254741) (lf 139104127639725)) (node (node (lf 47832447000599) (lf 14630469637) (lf 47832447000599) (lf 47832447000599)) (lf 35738356211759) (lf 1117012018962530456) (lf 1007715)) (node (node (lf 10671579287) (lf 12886089792) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 6510338141) (lf 3187075)) (node (node (lf 6789194545579406164104) (lf 15435874356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 129207314800843) (lf 66527500738601) (lf 3391797))) (node (node (node (lf 1679517) (lf 3359091) (lf 1679517) (lf 1679517)) (node (lf 31339772813337) (lf 138553766936676) (lf 31339772813337) (lf 31339772813337)) (lf 47834326425623) (lf 69826572574827)) (node (node (lf 84628054252200188107194376) (lf 17046683653) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4362592317) (lf 1810525) (lf 8523833451)) (node (node (lf 106113677910169) (lf 15704662122) (lf 106113677910169) (lf 106113677910169)) (lf 127008023060679) (lf 1876069) (lf 3227913)) (node (node (lf 3288703013) (lf 16643981366) (lf 3288703013) (lf 3288703013)) (lf 15906513101) (lf 136905372803301) (lf 3350935))) (node (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (node (lf 106115288604825) (lf 139654889193596) (lf 106115288604825) (lf 106115288604825)) (lf 53332287348821) (lf 132507192058063)) (node (node (lf 119857371906203) (lf 13422878792) (lf 119857371906203) (lf 119857371906203)) (lf 5033730115) (lf 139103053717661) (lf 8523735135)) (node (node (lf 55528894341157) (lf 119856968712216) (lf 55528894341157) (lf 55528894341157)) (lf 99135754527527676485877828) (lf 1892455) (lf 3227927)) (node (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14966989007) (lf 109412288176133265261609002) (lf 3178833)))) (node (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (node (lf 62125695688745) (lf 119861129461846) (lf 62125695688745) (lf 62125695688745)) (lf 5839167571) (lf 62129722662957)) (node (node (lf 46732801187861) (lf 425989) (lf 46732801187861) (lf 46732801187861)) (lf 68723570810925) (lf 119311441764553) (lf 111225344864161882050265136)) (node (node (lf 4228128799) (lf 16912539772) (lf 4228128799) (lf 4228128799)) (lf 125907571876035) (lf 122610245099727) (lf 8389599345)) (node (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (lf 8560262142083443753096) (lf 57731273498697) (lf 3227943))) (node (node (node (lf 7379454313395251101828) (lf 3457383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11363464596172608667668) (lf 139652607492186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12544182333624451366932) (lf 139104396091597)) (node (node (lf 118208171548823) (lf 15301640197) (lf 118208171548823) (lf 118208171548823)) (lf 69823216672799) (lf 104576584825608357357961290) (lf 2039929)) (node (node (lf 14966579351) (lf 14228267092) (lf 14966579351) (lf 14966579351)) (lf 56630151028807) (lf 6510321697) (lf 3260675)) (node (node (lf 8560118009301034107016) (lf 16912449588) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1679437) (lf 62129453998121) (lf 3522869))) (node (node (node (lf 385041) (lf 3506547) (lf 385041) (lf 385041)) (node (lf 66524816023607) (lf 136354877866086) (lf 66524816023607) (lf 66524816023607)) (lf 12617996333166656897046) (lf 69826438324327)) (node (node (lf 101715094446217) (lf 1187975) (lf 101715094446217) (lf 101715094446217)) (lf 106115691421881) (lf 68725718605909) (lf 8389615725)) (node (node (lf 2617548835) (lf 16644186232) (lf 2617548835) (lf 2617548835)) (lf 127008023109831) (lf 13134550210374361710628) (lf 3244301)) (node (node (lf 7315234853) (lf 116561118134336) (lf 7315234853) (lf 7315234853)) (lf 8707854109071898132676) (lf 136904835899561) (lf 3342661))) (node (node (node (lf 270353) (lf 3359103) (lf 270353) (lf 270353)) (lf 105565532782744) (lf 53332287348809) (lf 140203773485287)) (node (node (lf 4093911069) (lf 14362402902) (lf 4093911069) (lf 4093911069)) (lf 13356277955) (lf 1135028616763637916) (lf 17114710238)) (node (node (lf 94569275629700) (lf 128653061865496) (lf 94569275629700) (lf 94569275629700)) (lf 99135754527527676485861384) (lf 13208364209916567371814) (lf 3473689)) (node (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 16040714443) (lf 131407411765419) (lf 3375445))))) (node (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 139651399532616) (lf 11879702699) (lf 11879702699)) (lf 1712209) (lf 130857655943338)) (node (node (lf 1450129) (lf 3211649) (lf 1450129) (lf 1450129)) (lf 1548459) (lf 66526426882073) (lf 140203773452495)) (node (node (lf 12684861595) (lf 15301640199) (lf 12684861595) (lf 12684861595)) (lf 46734143692867) (lf 53332690001999) (lf 140203706269886)) (node (node (lf 56627600613411) (lf 11274715176) (lf 56627600613411) (lf 56627600613411)) (lf 128107668906183) (lf 131407277777095) (lf 3244315))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 131955757547606) (lf 106114751783085) (lf 106114751783085)) (lf 5839151171) (lf 139104396091627)) (node (node (lf 116558702747780) (lf 12885991488) (lf 116558702747780) (lf 116558702747780)) (lf 16980123837) (lf 136903762043033) (lf 132507057660081)) (node (node (lf 4228112407) (lf 11274616849) (lf 4228112407) (lf 4228112407)) (lf 125907840344261) (lf 140202699579599) (lf 8389402689)) (node (node (lf 97318121824421) (lf 12885426228) (lf 97318121824421) (lf 97318121824421)) (lf 12175256455500821782594) (lf 66527500755017) (lf 3506473))) (node (node (node (lf 1286289) (lf 3441003) (lf 1286289) (lf 1286289)) (node (lf 1396149973103861798) (lf 16643981408) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 1253401) (lf 15704563818) (lf 1253401) (lf 1253401)) (lf 140200686117039) (lf 122610379350171) (lf 16711876792)) (node (node (lf 53330676293663) (lf 786449) (lf 53330676293663) (lf 53330676293663)) (lf 98530627489893313900199942) (lf 6778806339) (lf 3449251)) (node (node (lf 1342097980676988962) (lf 14362001462) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6241787981) (lf 128108608659625) (lf 3506487))) (node (node (node (lf 1433745) (lf 3424633) (lf 1433745) (lf 1433745)) (node (lf 35737953542169) (lf 138554169589866) (lf 35737953542169) (lf 35737953542169)) (lf 122609976533143) (lf 69826438291535)) (node (node (lf 7969822190145161576584) (lf 425991) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 869299194305118384) (lf 105181121531399715726917660) (lf 139104127525053)) (node (node (lf 1351717) (lf 92369177608216) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 130307497435301) (lf 3244303)) (node (node (lf 15906218155) (lf 126456722931776) (lf 15906218155) (lf 15906218155)) (lf 6375989323) (lf 136904835670185) (lf 3408201)))) (node (node (node (node (lf 172037) (lf 3473751) (lf 172037) (lf 172037)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (lf 101553901283135817486237712) (lf 68726792478821)) (node (node (lf 1812127763) (lf 1187845) (lf 1812127763) (lf 1812127763)) (lf 12819194011) (lf 66526426865737) (lf 8855513644349823500462)) (node (node (lf 14832378013) (lf 15704342535) (lf 14832378013) (lf 14832378013)) (lf 55530505183301) (lf 69825364451415) (lf 8523849793)) (node (node (lf 30239724199971) (lf 116559507521576) (lf 30239724199971) (lf 30239724199971)) (lf 128107668906181) (lf 1071984270166769830) (lf 3211553))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 106114751766697) (lf 14630518874) (lf 106114751766697) (lf 106114751766697)) (lf 1744981) (lf 130307900350669)) (node (node (lf 47830433718291) (lf 14228168788) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472861) (lf 136903761928345) (lf 1085498367919390896)) (node (node (lf 10805829783) (lf 442385) (lf 10805829783) (lf 10805829783)) (lf 8412634141899923931268) (lf 1144036915530088606) (lf 7584096321)) (node (node (lf 101716168335497) (lf 14630469684) (lf 101716168335497) (lf 101716168335497)) (lf 129207314784459) (lf 62129454227529) (lf 3260721))) (node (node (node (lf 1417349) (lf 3441009) (lf 1417349) (lf 1417349)) (node (lf 1515577) (lf 128658162139236) (lf 1515577) (lf 1515577)) (lf 120960574849172) (lf 9298240007367613317292)) (node (node (lf 84628054252200188107210772) (lf 16644087928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1144019871287591070) (lf 122060556427418) (lf 8523849851)) (node (node (lf 87045020344130017658339344) (lf 15435874321) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 127007083520195) (lf 6913024035) (lf 3383707)) (node (node (lf 128654538801323) (lf 15435874358) (lf 128654538801323) (lf 128654538801323)) (lf 15906480331) (lf 136904835915977) (lf 3244351))) (node (node (node (lf 1695879) (lf 3539321) (lf 1695879) (lf 1695879)) (node (lf 66524279119897) (lf 139654083887216) (lf 66524279119897) (lf 66524279119897)) (lf 999917878962077846) (lf 132507192090831)) (node (node (lf 10671595675) (lf 12885426183) (lf 10671595675) (lf 10671595675)) (lf 869298094524989600) (lf 139103053766861) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 109961363914776) (lf 29140078370853) (lf 29140078370853)) (lf 48933166948361) (lf 127558718357668) (lf 3178773)) (node (node (lf 12684992677) (lf 138551351017536) (lf 12684992677) (lf 12684992677)) (lf 7449862223) (lf 67627415085163) (lf 3539273)))) (node (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (lf 941365585509941392) (lf 68726792478765)) (node (node (lf 29139004497941) (lf 10201636888) (lf 29139004497941) (lf 29139004497941)) (lf 35738221977645) (lf 53332287234073) (lf 1974385)) (node (node (lf 8117414157133615939732) (lf 16643981319) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 97926681115943859833552900) (lf 69825364418639) (lf 8523751521)) (node (node (lf 127005338443943) (lf 125355600674856) (lf 127005338443943) (lf 127005338443943)) (lf 8560226109437932765320) (lf 1908841) (lf 3178789))) (node (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (node (lf 7084346957107568115856) (lf 131956025983066) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 51132995510293) (lf 139104396091621)) (node (node (lf 47832446984211) (lf 14630821978) (lf 47832446984211) (lf 47832446984211)) (lf 35738356211743) (lf 1117012018962432152) (lf 1007699)) (node (node (lf 12819095707) (lf 13422362641) (lf 12819095707) (lf 12819095707)) (lf 47833655337027) (lf 6510338081) (lf 3195139)) (node (node (lf 8560081976655523119240) (lf 15704342580) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 129207314768067) (lf 57731139051561) (lf 3424565))) (node (node (node (lf 1679533) (lf 3391859) (lf 1679533) (lf 1679533)) (node (lf 66524279136309) (lf 139653278580836) (lf 66524279136309) (lf 66524279136309)) (lf 52232641372183) (lf 69826572574823)) (node (node (lf 101715094462613) (lf 17046741118) (lf 101715094462613) (lf 101715094462613)) (lf 35738356162593) (lf 53332555817045) (lf 8523833435)) (node (node (lf 106113677893785) (lf 16107044881) (lf 106113677893785) (lf 106113677893785)) (lf 118211393151171) (lf 57731139018789) (lf 3260681)) (node (node (lf 4094042157) (lf 16912449590) (lf 4094042157) (lf 4094042157)) (lf 14832738501) (lf 132506789388489) (lf 3547567))) (node (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 136902151184553) (lf 48934106603593) (lf 132507192058031)) (node (node (lf 1286173) (lf 14227767303) (lf 1286173) (lf 1286173)) (lf 5570601027) (lf 1135028616763703500) (lf 8523604031)) (node (node (lf 88253503491431971867082756) (lf 10201333784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 99135164195684672269221896) (lf 57731273482311) (lf 3375385)) (node (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (lf 16040730831) (lf 131407546245323) (lf 3211601)))) (node (node (node (node (lf 73735) (lf 3162463) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 14362083414) (lf 35737416605737) (lf 35737416605737)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 83417800140907063963435012) (lf 1089588) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570810909) (lf 136903762043093) (lf 132507192107241)) (node (node (lf 6375612447) (lf 17046683655) (lf 6375612447) (lf 6375612447)) (lf 117111747289283) (lf 140202699612375) (lf 8389599329)) (node (node (lf 89464347826477860678582308) (lf 136350717116456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1663051) (lf 57731273498665) (lf 3375401))) (node (node (node (lf 237585) (lf 3506535) (lf 237585) (lf 237585)) (node (lf 1387141674337476644) (lf 15301640288) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 12544200349672429617172) (lf 139104396091565)) (node (node (lf 86871620378758) (lf 15301910628) (lf 86871620378758) (lf 86871620378758)) (lf 11732696719620923834398) (lf 104575551798932480008470554) (lf 1693419987324829752)) (node (node (lf 14966841503) (lf 14362001425) (lf 14966841503) (lf 14966841503)) (lf 56630687899719) (lf 6510223393) (lf 3293443)) (node (node (lf 1400875) (lf 17046683700) (lf 1400875) (lf 1400875)) (lf 5436448843) (lf 66527500509225) (lf 3359031))) (node (node (node (lf 647185) (lf 3539315) (lf 647185) (lf 647185)) (node (lf 31339772715033) (lf 138553901154406) (lf 31339772715033) (lf 31339772715033)) (lf 12617969311018801217558) (lf 61030076833871)) (node (node (lf 119309428007061) (lf 10200743943) (lf 119309428007061) (lf 119309428007061)) (lf 106115691389105) (lf 51133398294557) (lf 8389501021)) (node (node (lf 2885984291) (lf 16912449553) (lf 2885984291) (lf 2885984291)) (lf 7896134315035445444742) (lf 13134568224772871192612) (lf 3260685)) (node (node (lf 7315365933) (lf 117660629778496) (lf 7315365933) (lf 7315365933)) (lf 1695823) (lf 128108474212521) (lf 3162439))) (node (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (lf 136352328261784) (lf 66526963769431) (lf 131407411994831)) (node (node (lf 4093878293) (lf 14630469639) (lf 4093878293) (lf 4093878293)) (lf 13624713411) (lf 1135028616360984732) (lf 17114710206)) (node (node (lf 125355601207428) (lf 131951596797976) (lf 125355601207428) (lf 125355601207428)) (lf 114912455614661) (lf 108202919607636519910162470) (lf 3490073)) (node (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (lf 14966972615) (lf 130857723322570) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p2273922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc45288a116f2091457a4b7988e603345bc8b848f4721a43d14ba588e61b0a5d1c35508d92c46009801116212e861948568973f18f43594b9d8c6e1baa5cdc63d170d2e662a1857a972f150c2c04b9596d622b25c9cb890f412e462938b8f8d0e1bf25c6c3550b152d0637f8b410e012cfe10a8076966f22e444788890e52232438086ff0a52149c59f4af58022003c44e8af5166e1e823e5c7cb05412bd62398af50d862db6008800d0b2e179c5b64b7b90ee1ed257fc40d1191101e35f8aff0b4e16cc44c88c1080e22f2433c4a310cd2de65bc8b7b11992e2e3f38b8990ee20b25c3c63f00b12e16008800d0d8e1b0c13b8597113206841238b8395261e7a5c0c8290efd2dfe5bc88cd08e61b0c45c84971152178439788c896fb1784361486790ce1b0a5bdc4730d86219c57ac8a9092e22e2433c18315ea2dea3a3c74710cd1e0e438878296f723042f3818d11312de624c88b896ef0acc1234b7589aa0a543764b738572091a3c2c8730f092dc62cb8011001a06340d288c1044617244644b6f846a0bb25b6c1a111312dae009800f16d3107421e4b678f7206845b2c7490f492d8e35d87b310fe21525b0c64300b12d7e2e88b5d84ee1b125adc6730dfd2d6627986e896af127c3644b55893e1b1a5a9c49f0d852d4624f846c969f128c3614b4d95261eca5a5c82d0afa2d263a28838968f0edc26947bd8e9a1ef25a2c277046a06ea5a1c6730df92d062948b3f8cf601da203c59700260044007800d0b22163419a8355115216e446482350ce6235444e82430f6a1d143f3870906ee23442038b3d8c6e1aca29ec597111e004c008800f001616842cd88c9117a2ce445282351172227412187bb0e96201438f853d11a210fc31b88ad0dd21bac35984f507a62cee15680589673053445c4b3790ee1ed41214b358e962012599c33508d92cc621e8b2f906221444014b2d84862cae4028b2990521eea593c7e7164b21dc3ff4b2395761ee2590c32308912c7e19a8470963b21fc43e4b1b8a3e11c2588c5430ab92c063f5885110d51e76430879c8197060c57f88cd0b2e032c008800f048a06344608af5115216f4464858d0ca219ac33988c511aa1b54580887d0e9e1ecc5884aff8b522bfc4604b19816a228258bc35515f52c56194839c962700440078b1184862272587c5c30d852c363a587ec961718b43754b0989521b0a1f7c34508b20fbc2bd4b0788b22c1637c880d160721a44414b018df214dc45c4aff8b2e16fc45483550b212bf6212850d068a116257dc49d08d92be633986b095ef17243614af586aa173c2c84af384a60634121858115e31ecc577c87f106d2bb6188855c95d7150c2ad4ae98db2107c35d4ad1879a2b423f8c49f08d51f663f888710fb12b9e2b7856b07b218ec02c4ae58ade15ac1ec832c95bf100456f4ae38a8a182c2fa4ae18cd6181a421c87f10852b7e10c807695bb0b2c37f4ab38ca629023b2cab30eca290c3688a490db228bc4a488bb0dda0aac15480590dd20f3c56dc28909a12b660cf883715af21fc3cf4ad1879e1ba2559c76514861b5452586d114921b645178949120a22ec27784f100b20aa45688ad30e022acc2638ad583920a4a569c2cd059601da568c905117600243b28a430db228bc36a8a4b0a460ec4567c4d3159b0a343804acb88720cd41828302959319e437e4ac790ee2192562c0b9016e2a8a561c977013626c2560c7c5157b214441e4aa38322064c543ca8700051d9655e8a4b129224143b281cd158201dc1668aa30bfa1bfa560caa3120a22ec1d98008957f0b342948706957b2a8c48288bb0dae2aa45174abb8e9220c255cc0b504912ade0c6824695632aac4044aa38eca0a445588aa309a628bc36b86fd14952ac63b28ab11546134c51786d3156a2922551c76505161d940e581cd154628bc3698a4915621b5c52586ff156b17e43754aa39292241445d84d11566292c3678a49154613c402c4ab38a4a148c03b4ab1850e1d92557c43915571d3c3fe4aa78ae215a42ee817c952f000c0ba8a96954713bc2684aa189de01623b2caa11292241445d8aa714962abc3b2860715560a4c5518008955724144a48aa714962abc3b2860711762aac0044aaf954e292c5508949120a22ec166829300122aac3028aad14921b4c517852509a52ab61558a909557252445d83b7075a28bc3698a4905560aa402c4aa79542252448288bb0d9e1b5c5248a2f154e2aa61db8008954f181454884f109a12a861448aa0954b2a443754aa1917624141468009154228bc55286d702721c045254aa19292241445d80f301e22a6c1db8a910c0e29243678aa0954b28bc07a86d302121bb45244aa3929224141db83b3145e01dc36b82cb14952a8652587658d0a1a0c03b475b8eca1ce602287390eb52a7e329857c953b1ccc0014a9b876e181254cc003152f011439988710eb12a564388732952721fc3df4a918c6a18cc02c4a8f8a461332546c35508d12a2e18889f895130ec41814a8780c61cdc4398764950b1d940314a8390aa21fc4314a8185fe17fa134c269138129fe53f8a1f092a27d253fc47f090627e253ec25d138209a44d2425d84ae09744d34a7b94f6294c52e859914d529ee53d8a4d0b42294253dc59b0b5a296a53bca7714f2282423f8a0c94f3122c23c8a1e94ef285c5148475148d) (ReplayFast.packedGroup 6 0x5260a48097019d1cde43987368eb71d6c03146118c2225642e68af91837259460cc7131291305e05a824a8c23155402580490d2e1c743958649182d0476416816712aa15142aa806900ce012c0248575023a2564324868f0c1616642ac861112ba1c743958c1792c2305649a8c11854e1baa308c95900d201943088939062224f424f89490e462f144b086fd0dd21dfe275852c8eb3219c1ba4611810e020c03388dd0bce30520aec2b70172092208ec5750ffe059c4aa8089010e020c0348067182e0474304860f0c26184435786b312c2194434a85e30bca1bac374877f052a257449c87ff182e067442b87b50a8a11cc12786bf10c61d3c41b857d0af6057419f83391282304427584a1128a249436c86bb11b2223c03c842d00061ccc39a87590f2e01140bb80970481304649c833f12820cd4239893d182211c406c84b8982f11cc2cd859d0aae257449c84a9094612bc496893d128224945b4c09b16d104762ba882d02ce25542a280870106156408e824f0eff06d42bfc06711ba066a13fc93104ae24b208ec9550a8a059c60b8939062224f42bf895d08e6021c04186bf10c61d3c3df8837023a06d40c1857d0ca2197460c8964823b11cc4aa854502ce305c49c8311127a15fc4ae86bf10da1d2c3bf88630e9e20dc3df8309023a194432e896504fe306637f82b3048e24c213fc65f1262306c159827f04ea249460c824898371974609896484ff0acc49888d9111e01e413f824909422b144a0411d88e615ec2be833f06d60cf44a084a1124a24c460c811d1259306646c888f00f202b40588aa2823b236444780790492034c068811d01262a8a2bfc089010e020c24f84ad0bc6250449286b1036e06f419f86510306093c2bf8931107a02d43a487c50495305e2ba80870106019c46e85e5182b066c0db4c138ca21bfa57cc089010e2be2608c311067e250428f89451292107c26b8438981f1d640224c0d8112021c2cb85ad17e9302e2a28089010e182430589590d6619cc2cb857b12a1302623984a3095e25044928c07883a301604d843a980716cc600c3110ab12ffe598855897fb0cd41828396953b1cd454e4bfb85660a541754bf9867e11625fbc6bf04c624c25f8cbf110d92fd6359895897e716b44ac4bf1966a10ea5f7c6bf17db095c4984beb858a0baa5f4c09b04812f9e1888be58ab22cbc21c4be3813605cc135824297c30bfc1e5833097bf2f6c59d8bdd8c7a2d625edc6ed0dd613d45cd4b3b855e2cea5ecc3d507a215a25ebcad107712f5637e870105922b7a59cc35d16712f4e1eb832c97a3128c50f4bcf87ae0cc25d8cbb1179e26342d889fa979f16f42d78996979b19dc3584bcb805200b423888fc9793012402580890c9a1aca5e3ca070b6e295a5d8cbb114a12eee5db86410c862eea5e2c95917871c5c4b24bc1977e165c5de8087011224e435985b70c6e25325dfc5970032006c45585b70ade22fa5decbb70c7e18f45ddcaa100b22ee615786ec976f1ba437582ad15412ed6135803101a92ece516849f14352ec650085b713392ebe5d689fd0b6e26625d6c59d0b3e2632097c12f02760baa550c4f115412eae16387058cf61c125d4c67908261ac25d3c3530b152c4658887b4972b12842364ac7958e1afa5c3c5cb0b192de608783db170d2dc6008800f04852db62cb85908fd721443f54b398cea162a59bcb2510c922c60f78058913320142af874b10651f4646688990fa122b6592843e9133032c44a8b130f4a165c009800d08e612b425784a7115a22a445c88b111322daa58fc74f10121162589c24f0d892bfe25386c8913b21fc43a47d1919a032c44a889d162622c43e88013001a1b142cb86c708e612bc58f88a9117222663ff88030e8a1d243f3883115fe0df23e8c011001e09e413d88a1114a226412187b50f761d143a587a1100a1f443618b1f88e612b45ca4b198cda1bf2589c0cb112a129c36380cb112a129c44e8011001e09e413d88a1114a226412187b50e8a1e8436187d1802200342cb87d0962321dc3d04aff880e2bfa45ac87f10552036434880c91132ac422c481f90fe20223e8cb71034114f6577882a880f165c2e485d506ef0ddc46040cb9632032a1bbcb1111790d463b4884d0fa1033619f857a819722c444e88a106ee233413780cd0022003c00682430f661ed43a787450f7e1de443280d50d7e03341bb88cd0b2e223c4448b39114a207c46a8b3705660b1c164824700ee060c0658407113222a429e835111821a1c2c9481f8e2622e23b6c871103d1d0e03187430ed90dde58c837690cf20dc43f87e48efb109428184c086ef22c406683770efa22943d284a3115222e41278013001a1b142cb889d04d622645af85e30bba230446488bd081a2c445c5837c8f4b093c363477d84b622821bbc8b1019a02ac3d284a31152127c45688b906ee2294009800f16f2135427188d10a730a9c37643778026003c006814d01aa1c6c3bc877d11aa1d143a487ff0fd610fc26b8539116a0ddc28f8b1e8f4b22c406680ab0f4a1d243dc8b128f4b1b0c2cb846d066a004c00687a50fd60de44548b6d10ce22825c2c2fd06c12de621f88050e961eec58940cd963203344668493093622b45bc88a896ff18e402c4b79815622c457d834d0f53222400580088e9b1d343d44af58c4a1ab2066c8b1019a)) (q (ReplayFast.packedGroup 6 0x249449e8c0b813624b243ec9550a8a047430889650daa142438b89590e6a156c41887490f7220ac3a7887d0112021c04286b10ca21be4159871b0d8a24d412782eb125a193614a823e8c2304744aa85450c2225944a4871712b2178460589390ab614f461b46118c2225542a2811d12c2183c2ad882b0e9e20dc3268c4592b22d3639189488c9b178462689388c2304744aa8545169a156c30589590bc224e4576893d0c2219342128944969b11cc415874f169a17842e4893912a2316420e8425127a19344a24bef883a10e25a6c0490aaa012c32486e912b220ac3a7880908e62d3449e84ad09d624944a2842518c12d3626a88310e92200c239841d08720c4449c8c0912590bde08e89550a8a1554239804b00920bdc254893d12922d345f785e112b21924305855b10621d244018c4497df2fbc5a682f7095224f420e8949023a25542a2855508e6022404380830096012439a855b105620c43a78749106e200c628843d09aa138c1828961072e0cd4374864915f21ac44a88c658ca215ea5a6c59717de0bdc6328501095e249408e8931016a1b14380824f056624b41218b4d049131962cb82f7095224f420e84af124a047423986c5049e24c449680b504861174631c81f0f65311662884d509c62ff6374896097df25245e282f71292259428484a9127a107408e89550a8a11cc04480830e6a2fbc3fe88030e9e1d24404883108b22ff42af4bef88e612a449e894908a201a40328533083a0224043808300ce012c628843d09aa135c1828945072e1ac434a834f18890bde49c894905ee165c2d7859d0b6e25644a8892915f22594362827706e31c6c49a42f792720dc4212894512aa11cc08e8bef127a193417b89588c9b12b44928939088604742aa847312aa012c024889318c61934275844f0dda0cbc17f8ada98c7151404480870d661abc2f185c90ca224a44a88031067e15ec41b874f0fca20ac1bc855b060a183c22784eb12c10bde1b88425128a2554239811d17de24f44a485550096012434b864905ed0dc64aa8473023a2fbc49e85450aaa012c02483710c222564324860b0ab620ac3a78809095a24942398c6192920bdc4a2850318bf117405a89308c2304744aa85450c22259436a8c0b18bb156c62dc82b18831d3c6204c0b92aa0224043806900ce182439a85c90d2a1aba308c9490c22047423989550112021c36285c912a20cfc62c874f10562bac304860f0d5e258432886e9181613ac41e89450e92140c407845898b30cfc4aa8545101220dc22c857b0a02315e32886fc8c2304744aa85450112021c36087350d62156c328882b0e9e20dc42a861112ca2be462546118daa1aea1b8c95508e604745f7893d129212b449285450b2e16bc2ce85b712b225444948af912ca1b5439a8c410e9e1ddc415855f06e21b1412782770c220352620c8550d752fbe2a28c56888704744aa854508e602446208925088624f45f784a7095e250449c8c57883a0c4421e88030e9220c42af8aed0b2e1cd25f7c94912ba310449280df010e0214389872d12ca22665558934905b21fc3d94443812222644b0854508e612b4255844312ba24b449c85b317de21943a2882d0ab6315630486e8913315143078899127a12b462948999132314e4ae8c4f8e3e252244cc473189e12bc4a489411272138c188889918a3107421d4c4f929211cc24f8c25127a157c2718c46989b012c02485550c9a25542a28089010e2f2435785c90ca2312e06689509893166c541c6bb15061afa61bc5970b9230dc4a84c47965e10fa622c3bb0999310e36886e49883031c61fc0471126029261ec3bb09a130ee0c68930986f0cfc611c65d0af5303614a8091049e08f44964aab858a0bb208ec9550a8a059c08e8745107230344ae8c37184624d4606895d023a1d143e08955125a1b0412781670a8a11cc043808302e624a413d81b7126224940c1824b048e02d415982b91282259424f8c25127a1c0404d851f128a107c574843d15562152611cc0d12ba30ec13b8c22987730344ae811d0e8a20e40b389550a8a30de61b8c22987302d44924c37810e020c0da81bd0306165c2f185d112b22a7c4a84c0d88e604743a287c11072219460689350e5a2522618c33f0b0130360b38c0d184224a40438085010630c412786bf1262165c0db8183048e30d61598c33854e0baa618c087010606f42cb827f84fe1afa617c65d0af930360b389550a8a1554025804912c219346118c0d0112021c04186bf049e1c740da81bd12b2060c2e686af12a230b6328857c9857109c54e4c29831a1602613c42108462a6208ec11d184724a4610c17312592fd60698b698f7e21fc3bb47358112021c304860b17e918460a6893485ef1c8c4b084eb0dd1047642b816712aa15142aa847311b2223c043808300f2012c024811d12a218444ae85d1036e06f40c1824f04ee09ec4988935125a24940b6817518422564324860b16d20c146128941016a308c12582f7083a10a43df893d00061d3c25487330eee24e439a8149061e303a612c4a3093e24e4188893c9847249423980890106114405a824b0d761f1c36886d90e9625844a288110dd2117c2758335072e12ca5b4c82d0ffe11cc2ac85af127212a4251893d16d22502610caf912ca307e38d8948983b151430585ad0ab1184608e861112a1) (q (ReplayFast.packedGroup 6 0x1be407581bf05660a4a655c49f128212a449c84730dfa1c0459e89590e5e328a59ec6510112021c339889912a20cfc22c880f10a220f42bd85970b3a2cf2654c9490e9230644b2872d194f24d4652c2c50e0131ce04480870b2e31ca651c2c512693286256871312b9327e31b86ae904f20a44134c9d8cda1c1a61cc3b715360a442694ad78d6a1602565c24f04f230e41244aab8566317a44ec18d04951dfe4aa866d0d5d1d263a489610efe314a44cc6730cda25442a589548f7f021c0428aaa8eff1d244b087bf010e02143bf89490e4e22623bfc7bf0e92258456584d50112021c042824f15ae12a4360893912921c9c391893512b209dc35986b1126224a430486fb0ce619b4175895112aa0a542d5818d0da2152c372889d18751d263a48acb00d201943bf4ad78d86165c12787bf12921c9c391893512b209dc13c85c90bc217544988929125a24944a88939129a0634018854302e62b5c0d04c8790721d163a288570d752a560018a950f191d263a487bf92ca1efc633c96118cb1c344a44c29864600225e0c54318512cce04480870d86165c2e486af0baa25443048c9912991efe565806900ca13ac298474997822564023804b0a3e13f44a48acb0e921ed6394895c8e9f194c3a5c54b0af51d2603488dd008e224c24f86c70d861d24494827b0bce17443a5846d170a32723a5c06511ba02fa3a4c49f0d86165c363824f12b2252402388930f6a25443a4894d0bb624e4206872f126a09e44988925031a125c018874b0342059c3df874f0fca327a3dfc95100d223743df8c3b0496152c055895508da18b45c285708e971e7c3d3874f0e961efc3f6824b06f602ac5994c138566304c2c1474992a2067436185970d8e093c4ac85550a8617ac3a4892d02e6319c37f88b518ca24d245ac543049e0b7449886eb031a182461d88b51931319e4968951049e256404380850df6319c49a864d05d5319e1278c65844624c40c6819f15af2b5c61d4837852a182437547498b2e1d24496483185661bfa3a4c7b90e9220c43d9874f106e150c044808302e632642ae86090c160c144aa839518ce0cd463247b5893e1b0c2cb86c7049e25644a480471126323c2e18939129a1034397893504f224b44928173092e00c464387b50e8a1f9c64fc37d060a3276052844c990f021c042804b0092224c11f8243052a024437582eb089a192437d832f05fe321a64dc091193930ee3df8837048e30362be82b318252f06023804b0a3e13f46268955159625245e089350e5a257424f86c70d86165c2f185c90baa24a44a8894d0a96326c328869f0dd624b40b98c0d0e9e20dc61d857c981b1ecc415855d181a3276182844c9937255436185c912a2152c2ea894d0bc624a42cb86c7049e022404386af0dfe18241598931031a325c23680ab049a1efc3a7882b125a32660b98aea992f254419a858118bf20f43a487c5048d2f065e08c15858a1bfa5e1c8b50f7d2f0628f8047009613f404380850df630ca565c04b008e2b2c5e0851f09f12f0662f8acb127a012c0238965129213e45e1895910aa189c38d8c1490ab259426a8089010e1c4c38d895d126a325c36286c30d6609dc25186090c6e24a449c894d1782215264bc4d50112021c042806900ce165c2f085e30b92175449c89290d2a253435786090dce21541774c958112021c3584c938112021c2e486b097872f0c4a44c918b861a4a647c08901060d542e784a30735323625186c89917059c644c09b048532162a18c71831a15f25a4c18d0d7615f45a488568f8721a43e1483b90d220ea623c173047e2c8c5764855862209e4496892502e6026c2488c470ac110d635d88550e9e1ecc4158243086a1572637c6270d292cf659e894c97e3124c04d8bf10d7d317e025804709fd2b2e03480650a66012c02384ff00ca01a429684c5127a25044a48c6f0a02317c498892d12ba11d428084d511ba224c12b8c710012107443188650e9e1d1440487ff15961162638c72d18e224d262fc93d1292135458f86c5128211d420e84d511ba224c642894d0c22321c33e895118ea24e41c3838f18bd321e37f828b0c0d32162cb894100d2237444985c30bb617544a883651272256419f840d08b220243a787e506ea0c1462fc30300112c7e49e8941129211d403388dd0d82317c13c84af04f624d449c8c8103322c7c4a6856b0c6e320e3978958963f107463a831112a210e42c887fd066a2c7a640c049112605f262fc93d1282252423a8925096624b420e8c5f181131fe4088c7d90521f1a63dc80b10ee215a63cc2f70d8a026c13c89248c23165c3084c77831a24a263ac41d067e0c4422c8ab10871302e2cb85990b3e1b144ac8929189a09ec60582f698e71ac435986730c6e25442cd894c98e3022404380850d7e165c39489590d621acc37d86e705d531be6378941127a140426a80850106011c4498c7118e522264448c5098e324b420e847b18e131ce49280a701c531c604d8c5118bf1ff43a7880918bd31be03288dd018931b640f886298d702d422e4c698ffa02d43a7880908b9318e631824098cf1bfc37582830c01313604480870cda189c357473592aa151408e86110e6a156c415874f106e21f417b8089010e2be435889510ca215ec19f8939095212bc6264c0b98162492630c311087121f643e8948989b) (ReplayFast.packedGroup 6 0x312c4a68089010e324c35889510b2e178c498892904a232a2657c07715a614a43804ca982e631ec64c4ca7923201da64bc5430a8a296263ecb9303411d8e438876298f72c8c11f4c6f85fe0eea29ec57b0a7a1562633c01702222e6a619c6bb18f61162605c0170036113a3a4caa912c20b744ae874912a230cc4b2871d18153166339895898672aa44b082dd0e122572605cb4312b130260b78297047d2aa616e895d1552252257ac60918212abe21c8b2f0ab92aa604380850e2625943968935058a30ca46ec28d09a50e0641e845885bb1d241c0870105ba328a44cc59906220dd4593843885bb0b744ac872f12910e064a48bc505bb0b7444c84eb127a0e044a88855189625345548c4d11ba1cd6605873495530b7444c84eb127a312c4a68855129211d41c0895109aa259463785090bc231d449c48dd85ba2264275893d1896253442a841d129211d41c0895109aa1b0c2cb85e112720c445578c5891331d244b089490e1a1c9c65389649013178441646118b3215621c0c2dd15ea13ac55489490c220e0442a84510e92135440483b709a60a3466488990d85202649e847508a2224c46e806900960cc4498892d10120d7c2c5866b18f9202620e808901060e741cb84af18120cd449287fd016a21fc404845e95eb2aa41c082dd0e92224c46e80090092012c1db84d3052230e4570864e95530e043088af512920b7444988dd18ce25843168aa918fb19f45e24c67870218446228af58112021c3358af4962b12a458a480190d22002308c5c907021d244a48c9517890e0642a82dd09aa25541c085970b8617242e7894d12b224e42a2860b18f213ac4a4893d08fa10745f343818d862154308838118ce256463ccb4d12c120be434882e98cf022404386b10ce6319c4b24b1f8e1a25821c0c85508a20b7426a84eb129218441c08af911331b144b28509163d0e0626a874910aa0b744a484eb127a184444c894d0d8a093c4ac847308a2019c034892d18f22494259809b1812201441487bb18fa15bc1c0858b0d221c041598caf126131f60b3824298f309e4581489992b224b463c8b028c23170c308894c90ab1d2403288dd128232a44ae8899094e330c66782dd12821d24033889311ba01a463e84d3051a0a440048cc906b621543038a9b0c4e1a4a42ac94105ba333c275893d129221545e24c7d9126237418080088ef721a43bd48998e922504654895d113225223f6cc7d0fd92266235806511ba1b1c44c89650e36334449a48998d86165c363824f08d211ac03288dd0e021bf415985871262254466889350e5e25642f188991252063464b4ccf928232a44ae874900ca23744b08ccf08d6252439389350d8e334613c80be999f32a44ae8941008e012c24f84fe8fd321a43f447c98fae1f22554caa90bfd327e2cd85a7129a24e424e8c9e999b2524665c71f12c133263a48700998f0d6c661c0bf08e1325633e86fc9877150c30c8c00916b0cfc422c4590af620f655e880e905b022404188dd00d20e6c1ce831b06cd0b7616e8ca912b90dc604480870ca21974357862712a90b766638949107a2534422874906e2259436386c30dfa093c2cb82dd0ce622642f1869f12a224a43758295125a05cc498818d047e20b461d42dd8d86165c37e86c70e0225344ac82dd12a21cbc49a8277125a22d449442dd92b20124025867d0c921bac16e8b038e5e24d21b8c94916060dc2637c089010e019c0348c9518de1aca599c5970bc6330a581c845198e252438b895915ee33244a285050dae1bcc61a86f9160620bc6638845182224b4043808500ce01a4373862705de1a5413b8b331251332604480870ca21abc649862712a219744aa4c35810e021461a4cc7808e012c27e483d808e012c41e84fc993f165c2d38c9e998b224c46e8008962b176c58a4c9f962a24e241eccc512ba20f44a48c9f196d2c5604480831629327e0448087193d331641e87491896252437e8bc4998731dc2be4cbf867e32ee2068374907b21143a4806700d220f465d895d197e330c587869299871bac660c2810e0132fe03380690c5a2c3c3474cbd8e522522614c89311ba30a265dc83d1973252465bc72912b120f641e866d12ca312c60ccc1912b932d62eb8ba0989718dc04480870baa1aca41ec6370112021c41e85c10d6520f64aa86370ca221143a48089010e019c03489510d2a152c35989490b2e17542eb85d912ba24e44948495125a09b435f886b10a220f4625857b12820cd42344b2988762b1e4028b2904811ffe56387fe9967219435f4cb18c1632aa657c0b5013631441248a930ff932b614a86ea995715142ad4245848a160a650c249158a091a3b3c76700c5312e32886731132312a61bc33f08bd2cf607d80ec910b17042b4484588e625143a480470096252427c84fd108a128425584ad128224e44ae84250a0632844b2872912b22cf437e484592921d244928ca912ba12a424f8939128210942818cab12ca1b5c5e2884512ca11cc044808712a20cfc22c880f10222144414883d110a32b464a86af0baa189c4a689550a8630da656c9650112021c042806700d2194434a86f90c4e1c6c15986b3126a1b0417648458dae140c21284730112021c26a8c930b92194433586b312aa182431b86e7129a15144988c6b1016204443b8829102e211444284c10bea)))) (q (q (ReplayFast.packedGroup 6 0x225c4264829918620a2410c8bf1041206e44d881a902f22dc40b4077912601da3eac8910fa9009e00a8026803b222c00e403d802a00f201cc015007100ee00a803a806701ec019403580f600d2019c01f006500d600f803480ef223403b4007800e01da004c9150011238647e800891b723e4004487f91e2002243bc8ed001121ce48e800890d3241400448619232002242fc92100112176488800890b723d4004485991d20022426c8e1001120a6486800890432424004481b91ca002240bc90100111f5646d800880db01b4004406b80d60022016c02d001100ae0158008804f009c004401d803a0022037c06f001100a60148008808b1f5402240038faa000a3c5c7d50f15018e41080628e7f208439f475f909a1d7a3a0c84d0e811cf6426873c8f5f21343d74757909a1d5a39dc8610e751e6643087988eeb21843ba475590c21d523d5c8730f551dc643987708ed721a43b5416590d2059240ac877102d1f5e43f88148ec31f5c3b047818fae1e02408c82910351e5641488108d77217c35d479390ba1aea3b5c8590d751da642d86ba82cb1e4c0b247618f2a0592031c76b00c51d7e3b48062808b1d84022475d8eba01123a0c75f0089000e3a080028e7f1cfc001473d8e7a000a39dc73b00050d4632b8350988f16dc623453d8a8614f22c9c59d0b252b160108ac49547008c5514b79810a2de261dc5a318752fc61378bf097c3001c6634bd5805a2f52399c0110e65202625488088293099c0a44bc9810e2f221a4c59f193102ee01080ba844b01fc112414f80fa053a0a8c07d02a1028600780a082ef00440bb4179802205e20cac02303290d1e0128346862b00941a4401380260c5218bc013062d00ce006803288230204208440f8102103a01ac00d0069027e007809e90ab022442a4b85805a2e125e9c01b17a52f3e00d8bce86cf00b41b3435f805a0d7a1b1c02d06c50d96016836486c300b41b0403d804e00f220dc0890835105e04484168833022420c40a5802e0292053c017014d08e60438238846f021c11b423b810e08ea01cc027007100ee013803a82b302140ac4adf805a2b7a05fc029017d030e01480c2818300a4060419980560662062c02901890cb600d832c8153005c054415b810a056a0cdc02b03350cc600d8330865f006c197433380360cca0c0c019030105fe00c817e82fb00640be4103810a040a438c3cb18dd1e5e00d8be08e67150c2a6854f000605e439988710f2d33ce2438c6a8563045427f8057056133c601b80e695d333c41628a1b19e609dc6758a1690af21dc42b8ae899e7345c67882c5143628343898cf3142d348e13b8cf29a43189c3754d1f854e2de41774d1d82ae0bba68dc40307ea1ac268cc6ab07ee1aca68bccf1058a286c68aca150e2e2832689c1cb0c09344612a8ab890a30a9c5ce484990a22122687c1ab072d343601b80e89a1709dc66c47b790d21eda682c31d060533c66788a1719d63412684c42514112de63758b790dd9341e314862b00b11d8e3b180629a0b283450d8cf1142e24f4394871f142a286411a82a705ce0bac13a810305261bfc109866d0dd6079c0e74d038a021c02612c33f18491d2e19f874a9a0319b437f4205840a080c123429f812e0a7c1204cff991a15b267ec4d9141533ee35583d50d6133c66788b5c99f304cc1764cf184ee178c50a88af127a33c467bca190e46283267ac0b504aa092c63f846099e7178c3624cf1854e1bac37682e705d207b41ed810f00b133be25386c699db17743644ceb8e26283239bc737000533a60cb859099cf07ec0fc82468fb721cc3ed4ce58bce1b12671c60b142533863948a0c99bf02d44b84cdd8322153c2be43518cb2196c0318351057d192e1e7864a99b70d342364c8d82ce08fa096c5e71919040e096810302b13096612857a99b317743624cd78bce1b2a668c3b3060532be2128a0a984b1ae422f4b7f864e15a222bc4570495191e31d8b7e8c8b191402b86468fbf21c43ef4be780aa014c3244be5899a07cc0838ad100b12f2e09d813f0fe12eb605a848508bd2d4627a84f300b12d0623a8bee95d3152c35d4ae595ca2b4e00d856e90ab0f5420b45938a862f9a232c46511d2164a402c41f09122f922b9c18d18be15ea232ccd310aa1144232851f0e022f2c569446588ca332457488050b26001c44689090baa18dc36286c30dd21bac24f811517a60aa427c857307a605f40d886b28b27334c42a8b4119a62154569446599a621543398b4315ee172437f852908ca164c59fc02b167d2ba666988550c4e19b437586ff05062b4c301800717ad20166698cc910aa325c402849f0d8633442cb85e3052a0a9c66a8b51195d201664b8cd31992215461286090dd21bac26a8295054e3354657890d11ea240448888f9175a0c4420f85e30d8611cc21c880515d220a442e4c2599a6332442a8c2519ab19ec56e4c25984a32ba669c5271591309664b890d11ea240448888f90b3a3092668cbdb199f005c00d844c98c3122420f8c609993128c5be4bad975a2d46014802d11e223d45a888e48ae717542b94b5184ca311c5a888f89987127c2254c2586222ba42ac8abb10b5215622888550dda0a5437486091896253462689550a8a0a9c49a892d19861a7c36286c3049e127c2538c25023a24f4492855f013620d43de82409987) (ReplayFast.packedGroup 6 0x20ac14d8aef152615f41258247024e0d425a5c18d1695398e577857c9cc3151462d8cb09cbf316c2ac4a9782da2a5a72ec5490e89396e24f84689cb32a4c6208249048e153405680b11545395e09a80be84030924100824a866f109c19b845e9cab024c1204e538bbe394601b8398953f152c54f4e4f800e00a2726c66b0b19221623683ff17090cae19588849c97020403d837d126d365630486271b29392620f84c09c8f08cc3574b7188f236923e8c5ad132d003e007800d0fa22dc46f888949c8b1e044094e43887a390659a879297d3099c5f44e3f87060bf41974e3d8b6232c60b98cb096572cac21e4e3b803e008c4838e3982e606825b0c64116c138de6e4817312950dd618683749c6b0094010845e9c671d4401941f9834a06840fc82249c632cec3764e2f89b610e2716c54f030e15f2715c2ff07960cba714c7550eb9389e70b83749c4b107c21c449d893a1122711c1fb034523a625788e89c430f2c2684e1f8ad615c42ed832c9c3b09ac5f44e1b884e116270cc4611c2f207c3f24e15883a1162478c4af11e12a362518a8c9c270fcc20c4e11895237ba3c8c7910999383e31285689c1b15c4705c8e10c0938262e086370ad5381e532854514a5381601883788f2304e4268475f829e1d7c3c84e03820a0292700c105089d358e012801f1ac623ca6ffc5c5171937f631686ee9b1b36345424dfb866a0dea6fcc62d0ae10cee204833b06f537de09985328c43188446d4cfd925a001c42c43e989c633f217dc3e905f62a1a6fac5430b3e1572045c08b085211726f9c65d14b9032e007800d019603426f8c7bb170203426f7c329089137b60b48a98811f10a4047845c9bd71e0c6074de98846025421d4c478a86311a6f3c61f153137962a289b69bc726e432b89b49bc326dc32a89b89bbf1bb437586431541377618883789bb7172c5c64dd98a1236926ebca450caa290a6e3cd8d1096108421187368a771eec5c08b350f721fac55d809b091a00c41888dc7176a14ec1be4dd59ada0d6c5724dd38f42067a6e8c755030e00cc0d04dcf9b622a445db4dcd895e36d26e5c41d14592b1e5638c50974712945d14dc980f601fc0d24dc7862216dc21c86b915d937160fe8203033d370e5128cef12f937062518d609b7f22fc3168637118e19544654dbd94a219545274dbb93d219544f54db98a8a28926dbc311087d36d62ed86c29b67129c44b4db189e22ee26d7c09b1b5b22cc67788969b5725e45108cef84f233ba6d4c4af1ac1369e2ea86c49b4b107422e4da3883a1daa6d0c09d0481367e09982ea9b3b001c0154d9b80620df26ccc5c10ad5365e0b9856097cb1bb43748be5099d36566558a129b2715346c8c54f150d363e335858a9b1b139427087388867090c35c84330ab9309e0b4816f184d362e5918242980b2cac21f4b2d81362cb44254a95952a053a425c48d180910b6216873a8c47188c022884a9b13253c485875a9b0f05340694c9b97122dec2ae8c9b048515462a88d8588561d126c1c18b030e2a1a6c0c14305d535fe2b7856903e205f26bec6370d5135ee5ec841697af18b45eb8b510dd135e60c68c2e97af190c37581ef03ca15c4300860506460ff45eb4d778c5a1ba4375856907ae35d608a84f89ae735cc506847713f135ce23a847d13e535c62a588b49adf17542b546cd84f21b326b6c5c30b1535ae19183029ad317243624d678b2e156a6b2c4ad1ab1358e206837a9ac3173c3614d5f9aae13d42798a911abb2cec375411b902a046c25e4d5b947e28842818a30928b251400388168007004c00187dc9ab309e4363411b88b235643a240f98236023c07c80ec9ab3150c2a48d529aaf1ba437682af15211dd63ba87669aab2b4418183d907ae1ba26a8c5490a8e150c012843918a20c4404a8d509aa700941f28d51862a000c3f14d4f89c20c4c21c4d4d935e140c4d64d4b9a96098413689a49a97261c12b89889a9335246a58a2f0a1e287a6a5c5050a1228726a4ca4b145a140c51e4d47889a0bf42364d45948e136451c4d438a4e14a40034d4187ea0ffc1cd4d3f8ca617d269ec0b508c134ee4e8860f139934e652b85b5134534de09981589a6b172c2c54d3380a2013427e8c0a9a6301ac037852c9a5f00b4014846c9a5b1b4c3688a34985f152c6174d2b9a4e34a6534860f14ad349e5348d1714ad110e221894c9a4b325c30785589a2f15142ac49119222298c3078a5095a700645694cc7881a00c41bd4bc194ae268c5308bc113b114be03885328a5714bc039852a995301bc0358532818704f40614c998d6e1174482cc7f0495121e243890498eb04f40624ab39566290a637c5b10b76294a01ec083007924463068619149d121e4888a1f090e25da490c919123b13f42244919889a044c224491583c21802488c47f093225ca486c86908fe224a484c2ff063e2392482ca47145212044c04901936226b423f89ba91fb00b4015859488ab115412548e58bfe239432748f98b32266247ac4a911e3173c36448ed82e608fa474c5db0d9123962ff81e70c0d23860f1817c91b705c457548d38b3e32a2467c47718e922de16e86e88013232c004489391662382446c8af11b521fe453887e90ef228c43b487391a621ca434c8bb10d12186467886090bf235c42f485d918e217242dc8ab10b5216644f8858909b)) (q (ReplayFast.packedGroup 6 0xc441b48897105217ac61d827b1066213459a809b1d1d3a2645d80051d12225a6f8c8c3112e013c73e88af000a11cc25184a71156213445d809b09c62d3c74488be969f0014188843f1006201c55d87bd048605cc44d85e30ba2002461d882891871e9402780051185225e0278005112e093c36488c3894e318c4264897809e2d3c56988bf009e39f445788ab062237c43dc87bb15762cd444b88c311363a3c36484731d153a3e0278e7d115e001413d884d09223a2e21f84e31175230e56988bf009e39f445788ab062200140ce8173177e365c6fa86090c32183c46188cb10ba19ac300858d041e066244bc04f1cfa22bc04d8897094e1b0a743c5470a922a626f8cad3117e013c73e88af000a37c404d8897094e1b2413c827b114e206c14d88ec9be32b4c45f8015000a00641208243053605cc43f889b04ee06f445d8235198135c66f8824298eb175474288be95af063456b4c6384aa21da611c33f0e9d302e20e847b0136318c635404f98ea1b1c63a88b3009e235c45d80051d0e21cc60584d508e6308c6df88af1d161b146b885e1117e3a444554c2388e631d402788d7116622ec0028e8710e63a2c60584d509d612a440b88ab0dae10947478829067e2fe4405880f102a2af425e839f0e2e232c36280050b2e175445f8543108a308c328885d0c4e17fa747c0051d1e1b1263ac8b3009e235c45d80051d0e21cc7458c0b18ea13ac66784a9095a205c23986c1109a1b5c2128ad3117e216474b880b10261d143e485430a8a230c42e8e99066a0d7c33f858d03063a5274cc6c1049e16440c18c1711453a5e239800518d621da709c3991c260e7263ac8bb115e3a2c26a800518ea213400288591d02228a748c005119e230c747c5c91b7f1c5c0044d71915e107400280510032155470f85db1ae222aa63ac2791b7d30f61888173155d013e45988bb000a3a1c4398e8b181613540268017002a01440278859114631d461e8e8f115e13e474085230a4a225c03b8279059639ec37f80e30d121b04257882915a622ac46788be9d1f30f412788b31146302c0028e8710e6013c45d8e8b09d6333c25484ad102e11cc36088ab109a109456980b518d622fc40987c9049609240c182b30dfe1944201835f0b2220a419f85430b3a211261ec8b31146302c0028e8710e6013c63a885911763a2c36286c70b2e11cc61e88291d1e13ac25484ad102e22ac4268425067e2fe412a80b519ea204c0c687c91136092466c82b3117e1bfc2a1865110893a3e451800510b2135445d804d002e005402888af09f23a042918525098e225c03b80e10596056c37f82a71d1b084c1494c3d800a3a1c43986c708e61b142cb88b31816013c63a88a310b222ec74584d5002e00542e185c90b9e174445f80091156206c2068e8d115e12cc61e80e1104a050c2a04e8d84a611cc00284eb095a205c4268425016a31ac405881317121f24658824910ba0acc2b9c67d0dfd013e38082c5114e1bf410c82b30ca2013c00d800500a20064166828110b2228c03b86eb04a21a1c33c86831052231c324854b0ade176c2ee85971156206c19f85729d17001428085090a06235c40b86fd0e020864166828d00ee0ff42694e87981622ec459804d000a014436d84fd1d0e140428488d71d1a3302743c8b31176302c02680510db613f427f8ccf09520014256884d1d1e22ac74588bf08e63a44414833f0b3a3a1a749c83104913a1e2a180150032228c69e880f157a16040c1818d113606e413b8e869d233a4c7484e9599ea228a749c0051d26162c1af852307f223743834e93800a19cc6604e8f9d16001474785c919813a3e0028e8f0bc63302747c5eb1d1e3a4638688d69d1f3a34291852519aa01da746c00500a21bf458c87010cf619e41dd8077026e134a745c01b000a00642b78e898baa330639180089817001466088731176302c743c727114d3a1600285c90bc61784414881b188e22aa741c31306162a62605cc0b113d30f62cb841d000a2004406883b08720c4445f85c30bba20a440d833f17f206342808c570b05302e45d8c0b115e001466088731d06228c27188b305120a0438688d70e0230f428082791d02213261ec8a3181622bc45d88b3002e005400280510e021bfc2808c7508063a0444b80e102aa01dc296868518793a0e45184e31166005c00a800510b21c3446b82c50e021bfc2808c7508063a0444b827901c20b9c0aa820d00ed3a0623a841d18d62ac44254cc18a72330446b88bb1b7f1c6c4534d718b2e001445f8dbf0b8618b44148d71118d39fe1fd84d099831bb414a86e90c1222cc45d8c0b115e11d420e804d000a228c15388a719820a0442c870104a231d473d8e81109a02d40a68c6b1cfe204a740c017002a001407180e10d8212bc13d8ad31156206c45f8173177e0c4411f8b230ac133063768501198139fe12d8781019e026c44f4e7d893e333a73dc13302b539e6329857a995705d46554e778c6218bc02c4e75831a153412580b70e7539ce22f8e71907a160216bc18d016a0cfc2d58031175a203c4098b650f021f240d180d305ae0932737c343068a2a1a458c6eb0dd215ac08a88b09cd70aa41558e6a9cdb1f2435d4e6b96a201641ec86e89cd313ac37686e905520aac1ec80589ccf0bf41b34e658902141c69e43518b32150c1a488d3031a) (q (ReplayFast.packedGroup 6 0x57263ac16f1bd90a6614c8da098d317443644c638db231262a5879297f7140c6794bbf892236da595c41f08f6301c2878c6880a3026c02848d781a22da412548cb831a0cfc67a48c78286086c5fd48c38bc21b2a45fc1730b6e232a45dc1990b2922ce04680ec915f0af405882488aaf1e4c35d8745166a1ef4432843d0486155c35f48ab85421d043e642fb815a0bea451c5431865227e3e4824a913702e422e48979526092a448c5b11cc1013e62088628017128405f4005800a013c430800b00121ca445d488b8ca61b8e2a58b488863083411c43c788f2314203bc3c5078e2fba026c16d0485006e13a8d3680331c744394017839a180200ac4eb089d002e44f8015049e001402788610036005c00c86e30862235c005888d089e3054339867b0cf219b44148077118e152c1648701026614a429288b3102e34cc21286d9009a1b9c2b88c49117d013617586a30dd5002e21888d70dc600541278005009e218400d8019009a206c00588bf0ade15c42cb85c10d3e1afc41486ff10c60acc5498ab71145002e00a824f0862235c002804f10c21b8c026881b0b6a1afc4358abd10ca2dec448888b0016216416281730dfe1c0412186510ce619ec33c866d012a20a464b80770afa15ec71681190a52062c73788b2809b10c446b8015049e01340028275046a216416288a3109a1bfc3808cd50cf2140469b807705d614a414a8c0b116510c600284308eeb189c60846e3800a013c430801b002e11cc2268775115d14ee3358dda802b001400a88d70863013c43087131175005600a82c5113d005600b8005086222346678473009e218442c80150dfe1c04339867b0cf219b445d882900ee231c2a581330a52149409e88b3102e038421286d9109a3104137872d10c621fc37186be8863227c21888d70a760b1437f87010cf619e43518cf900ed14ee44f8c111656006c00c8571117e225c44f800510b2013c430887311861b8c002804f10c2224444580150016006435f886510d62e245bd8abd047e09040b9816d02ea025404e889b046a14ec2f285cd036a22ac41481830622150c2c085590672379a595c43111ae227c14a82c519aa1bfc38082e90cf204cc03b4431913e1b8c002804f10c2216438488731656206c6088005009e21843048627118e1b542188637117d10c613681730a8a156c4158835157631043de886b048610c435f4b2b800a013c430870910e6227c37188590a7617942e685d9115620a445f848f0622150c5df86bf10ca2e245954ad3841e066a29dc015003214ea371c005009e218400a80190b2e2b4c45f85b50dc52efe002804f10c2230e12b8876914f04fc09c8292913f00140278861114e1cb445d4897800a013c4308775891622ea371c89b0a7708d40de404f809e227a07ec58b0b2219dc0cc40bb8a8e152454e405182e614ec121404f809e014436188bb000a129c42686c51cfa22bc56988bf08e6128c127809b0dc621cc455831118f602ec44d8277114e03f4205c72f001103f602886c5009e39f44578ad3117e1b0c23984a3049e0014253884d01361b8c43988ab062231ec05d889b04ee229c45d84650e36235a05dc8ab02e62efc465405198ea001446188bf0bba206c2ea800901fa229c111804f08a2318c2e188290dc621cc00c80511cfa387c31688c70ca6152c30488971156165c45788911116026c04a88a3031a15f4420883b0f92213c12582470d3a049c05d82b508161dd263ac005118622fc2ee881b0baa002407e88a7009e114463185c310521b8c439801900a239f470f862d118e194c2a5859710ee06342be883910822dec3e4824105aa091a07ec04f08a2001446188bf0bba206c63185d50012170c41486e310e600640288e7d1c3e18b446386530a96225c4558597115e36b463a830d0922026c448888b0016228c153818d0dda15f426a8839107e2c945bd8b81087609041218bb501fa309a63ac8971156013c73e88af08a236b4248809b000a230c45f85d50012170c41486e310e600640288e1f0c5a231c329854b0bba206c2cb88a3054e0634376857d09aa22b441c4c63800a09941358dad10fd230e002804f08a2230c6d68c63112e22ac0278e7d115e11444618dad0922026c1888597000a1b8c4398c7b119605cc44d85d11052150c595caf50ab1232e1888aed04861ae459548c3912e22ac0278e7d115e0c442cb80050dc621cc4538daf1186232c2328c750b92178c46b82951052206c375854302e6189c6fa88c7114620ac32e818d1cc536be027824f04ce36cc3634c7b906620d459a87bd04822dd421f4c3b894e2d3e13d86c69187229c39788ba912f165c00286e310e6013c25185db0bce173c2f086c7117e206c4148009049e05cc44b8835069218243758295047e228c15387b9031a229c5b28223033d225e127804f1cfa22bc228874d0f7a090c04d8dad114e228c111818d033d1b8e0278e7d115e114400288970b2e230c371885b0bb6179c2e785e1117e206c414800902e6186457588d3106a0a6c3de887f1b5e090a371c04f1cfa22bc74488bf062237c446188970b2e114400286c718760a6c43f8dad04ee026c248881b169e05cc3718d8b0ac130ee0278e7d115e3a2445f83111186225c2cb80051d0a002430c8c3b0ba2206c0b98c7b1b2d30ee0028009009e39f44578e89117e) (ReplayFast.packedGroup 6 0x2e1e58b8acb12b92c5e1b88965197221f63398b86901302ac05a8b1712810dc660c8371127a0b7460f8935008e30d41b8893d093e25042568925178a202449c8c1f126a021c042806700ca01a467e887d066a2d7c49481730b6e09ac0188931016a2e0c0c185910d820bb417782b3052a3bb43d9823e9707092c5c181a090fb0dc449e849f1282252428484ad124a11cc5e288091272307c49a86f316be24a42db803110fa317c4ac840d12620dec70b8d3c98bf022404385c90cd61ac25e2c80906e224f460f89350aaa317c2568bc500ca25444a089490a1224e423e833f124a01a4033804919fa06044a880671262066c67a8c7318ed317e60f893506e224f416e8047186b34c42254bc585ba011c6618cef01492c7e67780be90130dc449e86f312922c7c5e28cc910112c7e1b8893d159712a46b0437192922c7c1b88951183e24d4033806500d230d45af8cfd1252317c2e48c9315ee1b143358279159624942db809b12720bdc7824c5f86e2254460f893516be24a4034806700ca33f461a8087010a25642d88f11159705cc4a4824f04f224c44928051191224e43d98c8f15262b2c4a04371983e24d4033806500d20dc467e8c5f12b21664632824f04ee09e44988929124a06340b98f0e98cb307c49a8c6512c2021c0428f1098bf307c49a8c6512c230d41b88087010a317c788c2a705dd317e1278277126224a476f859f18be3c2a787cc8915e23c2a1b8c94906e22c7a786c39b05fa0cc2785c5430af9376623a8dd89e1309642a1859f031a15f4783c8410f922dca782cc8f12810dc632b837112b13c0e0c081bc86c30c041b04f018c4e1ba277fc5d1033606d2484c32312113bf634986009df7049c22e4ef984ae33f277bc0850106011c074c0a701d13bd62e186c49de7176c49c4ef1876e1332777c5a30a963b42776ca931571127624e83669dd702240418329072d3ba6307855a9dcf0c4449c48b5883a22d2600c5af18011dfe04480870c12183c3bf4beb810e02145f54ee58b463b4239acee312a211944a08c4b0e6a2532771c67319253b863a287c115713b7e04380830306063449482770bc606ea76ec3351b1d3b6e18285689db30c6c6624e678736399c1ce4ed7846a1aaa76ac60b0be53b4e15280f1022d301e23d8c069da3121445a4c018c163002767c49f089110b61ed811500b110ae215842c9d9b0aa43754ecb8dda1ba41558b9a9d93107c2478a829d8f1734762c1970b193b0e2948ec185921c0275fc6891d7b0b1c37f4b8b8b5e00c46588b8b06f53aee498800710ed3ae609e80be9d6f08d43594eb59d6627bc38a8a749d671c2439089f09b5f123c6d74e7f9cfe133a758c925000e2132754c251048d3a9632989b6871f0e3c5e94e77854e24d2639c087010606dc36081b497e731cc5f94e1b85e6386a734c67d0b1500160028e689cd700147354e4f800a393a5b0c00516c1377e0028e76954b00145524d5f800a357a458c00511612f960028be49b9f00146ef4dc7800a373a5dbc005176d36760028d9c9aaf00146ab4bd7800a2f5a036c00500d932a60028ca880d700140354029800a00a2037c00500dd00ae002802a9a5f0014697402d800a00b247ec00511f92de60028b789a3f001468f4b51800a2d42323c0050c8d341e0028d0697b700145ed4b9b800a2e6a5efc00517bd2eee0028bba9677001459d4bbd800a2ef2550c00515412b9e0028ae6954f00145534059800a0162548c00515212ab60028aac847b026c0a6804d047a03546e38753006938c635f872918e625626aec11502120a4a698cd6501490d4612983508eb300146628e310eb212a443488611a6200245ef872d10fd34c6718875909523a923accd310dda34c46ae87591d56113c7188cc51d52044400480a5095a3a9675288689d5f113c756c11101493aae1ec832e9d5318f4633832f089d3a9e4308e798e520022718c0050eb234c46ae8cc508920f641978eab17362a4475386ec8eb33ab40028d311c622184708885b1d42224c6ae862d10ba18dc0048cc516c200ac016847310d21034754844f060a158c2c888290b46152c19f87591cf13ab60028d5d198a2d84755cd3108963aa608886ec9c6334c46ae86410c6e38c40044ea783e619245f383250892113c25580a49a6300146ae8cc50dce2f6c004886909d63a9c698872f0e2e21fc652885e9d4f3a84752c72910c13a7e25580e29abb1ba443484f31d3e00246628d5d0e5e21fa750c0051d4135760028d5c9d470f2c1dc4ea1893e34ba74fc6e9000a33145ed8005198a0aa45a84a9982160baa54bc10f02b1236e33e859483b30c4c1858a9682e3150c0b888db1b8a07621f5c45f07d6117246dcaeb11b62a620eccd83150a067c0ec87389b8b062c6e2857c82e305c454cc16b153138c60028cc50e3a1cac4398e3110fd3a7605a80ce966f2cdc21e4e9b81362cc274cc5e30d953a5e34080169d2b1ad42ad4b3186222cc445f423d852e05d411e4e91884a140c22c4e8f86c211c210fc21f02e2067a745c2b30e013a2638580089d0b05340674e7d884a140c22e4e6389c62fba6f8c41d08bd37b626684030bfd379e34185230e0d36de2c484709b67108c3a24daf8622300c35c843c9b5b1b4442b4da188f631aa699c41f09ba10ea679c5cd0b19333e0e6860698f70864167415d84a2))))) (q (q (q (ReplayFast.packedGroup 6 0x212c21f8c27060a0c34779856e808f021c4a4804704f21c9c49a4047808e029c042808300ca012a221c049129a1d2468589348673322412a893080973bdc02580e0810f01244a68c4f12ba0b7419c8c4f12ba021c61f8049129a0dc62ee816a867330a4227427f895a02920b5c4ad011309ec36440878092253449480870b2e05ac4a8808912ba16fc49c8eeb069e3312044c9491252021c0b589510092253458a89390b7a0222139c2b91d5105ae024894d0b5216ac4ae8b151271021e4a4808705ed047622a8c6a810f24a408e808712a225245a6808992b23b8c3868964810f3114024894d162a24e424f8941067e05ac4928089010e175436286b11262093c328818d016a160c0fec89f108106262e186c8823b012408e894c82d701244a684ad023b2d344ac80638baa1b0a025c4a70189012608e82dd00c61bb473b8063023a0b741b889650dda0a54374860900d2019c0328cfd12621554024804b04a20a040c0816b1252234c4a88ee30ae61922031c961023a018c492837112ca1d2449a82790f7d05ae08e8063124a021c041806704f63bfc0de411d92ba0dc44b2811d0b2e16b45f981fc823b2574666895d197225240b5895106e2259457c85cb1272125404380890ce61abc3048c4d12aa1514554827f10ca2e242ac8c030ab60c1449e811d089105ae554894900ce0194034857502d611cc2458495127a24e424e86ed089620d414a80910f7a33f45f6824082d70dc44b28c4d12aa15145548089010609fc4328b8910120dc44b28c4d04fe21945c489550a8a155455486e90c1215646018305088624f2031c06312a206240b585970b3207f625a895882d70dc44b2894900c62544139818912c21c7c4ae88350e9a20ac5498aef0a861c8c3938959126a12d42f185e1126224a449c825f1dbe2ccc01885810ca20fb40d181a1067207f40b587d3106209321a8c61906a106261398abb10d6018c4a889490312257424c859b17ed06261b88965155209cc41a87bd00c625444a4806700ca01a42bf86e90dda24d4304829503121cbc4ac8c4d19fa08fc469811d12521dfe2f186c28aff2aa429c427380c625442a1827312b215fc3da896106e225943bf8d6709691ed62bf896104e625644a4806700ca01a425a8cfd02e624a42f182f68e931c9c4a447358cda30522bfc57f04e6256403189510a860dc44b28555155231343748609093a24e42ce8559060a110a24ec37112ca2aa43748609189a254424e811d095225742cd8aea893b127455486e90c1225442a1808901061b0c1ce882d12ba0c1464f8558893b1554554837112ca31343a486e90c1225442a18089010601a42cb8aeb0ab20474182849d072915fe3da8aa9127a09cc4ac837112ca1ed403189510a8615fc4ae859b189a02240418735101324e462a8aeb0ab20474182839d0bca24a41a4892c8e6b24f413989590f6a018c4a885430afe257462a8c028aff0dc44b28c4d116e1cd4304857f0d851ed649e827312b2018c4a8854306e225944b08c530efe12d42bfc5970bc23b9c2ac44b586e225942aa8089010e1ac43368bc885ef1c7c4ae427398f2018c4a88599155232f44ae86e90c12018c4a88543018e019c032806919fa0d2457585591252059c13980870106011c0db8c730bce24e4188893d014a112a139c0630afd0626033806500d224c412a8cfc80c724b44a48273127a12340c4893900c60dc44b282f70cfa12d44ae8c8f0b9e25042c5841d12622e1c05a824b18fe2f1225ac37112ca0bdc33e82731292062449c80c70aaa1af425a85cb196d12d604480830096162c5c6834f096a0cc41ce42f784e624f404d818912720dc44b2894912aa0bdc4ae87b51252174c57c8cb685ef155404480830096323c2e7894105ee3c341ce47b584e624f40c489390b6a1ed441a87bd17c51ed60b9854506e2259404480871962156c4ac86090ce6172c35647498636110a139c37112ca09cc4ae81891272018c4a4849912622e1c404824b0f9221bc7188cca84e7062449c85cf095202240418ed9073906264a4827312b2062458144438892110c22741898e92257413989590312018c1b8896512622e1c5af892900620b145af892906e22594033806500d215cc4aa8cfd02e631f46584749929209cc65b4309854e1bc2139c37112ca3b8c4ae86730112021c35885cd125200c413981891292125c03186bf10d62d9461081a083130dc44b285b30b5e2574771895880c70dc44b2818310fa24e403185970b5e31642c6406392622e1c4a4887d1272125c0c187490b2a163419a87b50b9a1724494895d030a062401886bf10d621b43f58b8106f60de420483090fa6018c06947d391b201e444780b1015a2a1a031c949092e1afc4318a9306e2236403c888f029a051454280630e6e1f4c05682bf04911ed64a489590f6a25644a4887d1272060c1b889650e92165419a858d0ba224a458b872f194615ca58bc94912b2103424b8955171624b23a4c37112ca15542ba87490092012c339867d12b219244a4872317f921f64988b1706e225940c1887d12b2252405a8941191e1ed25e2c33506aa117c4a04b8784aa24b258bc18312922e1c49e848d178a2c5c4ae4bc5927a0dc44b2887d0aaa15d43a480490096323c2e789410b1a164420e867d066a2554324845f0a8a202c3a286d117f9) (ReplayFast.packedGroup 6 0x15f24a4c54b12913bae11a85cd0375047640587c102393ba673f887109a13b9e2758ca70dd218b45b0810702223b8e73f84d110e2113a759ceb313da1c3c5394edf97de10e420f8a1c9db31094281847f08b1002e1ae8471001611a276ac5950b16171c0cc4ecb842a066275ac5291d693b1e59284389d6b149c4454ea58b8a30122ddc9950b76291274cc6e90dda0abc5b04e8589ae212a73bc67b0dfd39be0ac82ec9cd7113448c80a498f3174c3438c7899e719cc6794e55911e1642727c71d14dd38c61cf84bc9c4f001c42f4e1d8cea19dc4ae4e178d621aa40f682369bff1e643ae4ddf8ce61c0a6eac35b0059373e00388929b8f1cb422a4dc593be1cb450f4d9d8d0e1a244ae4d8d9d0202d464487d309c61394270894102ea22aa6c4c59b04ae1afa6c1c41d1865359e1ed8d6705d60b9c087827900b2079c08182929acf0f6c0f680591aba081c11c8627039d357e13b82e705d208bc08780589aaf16fc35f437580ee0dd26a9c5cd1d6d354616486fe898713742614ca199863b3c08883d900b11f0e3e1876b0a9a32826a1c4a916f934962e786c49a3f1a2437f4d07854a0a8c02c4ccd85560aa402c4ccb8dda1ba41558b60998b0e843ad4cbd99722f6c1548b50997732ec4cb85a9149932ee2cd85b5133110b652384d71471011e023842c9973011c7654005808e001265bc0471cd52d860238b609963011c6ef4aa5808e2a92655c0471abd22c602388b097cb011c5f24ca7808e373a651c0471b8d2ede0238bb6993f011c6ab4bd7808e2f5a003c047000d324e0238d42991f011c68f4b51808e2d42323c0470c8d320e0238d0698cf011c6334bdb808e2f6a5cdc04717352f7e0238bde9777011c5dd4bd5808e2f5259dc04716752ef60238bbc9543011c5504ae7808e2b9a01cc047007100ee023803a95bf011c56f4059808e0162548c04715212ab60238aac9903166c0ba8aeb03be08fa63cc3530b1d31de023888b000e00b42c74c73808e13b4274805898cb10942818bf8894312842264c37890630da62fc5451dd131660f7818098a7099c72a4c4f808e329a626c0470a4614946534c4b8e921ce2622c0471a86218261fc9cb031a290261ac04715221802614c047000e206a3e5c7cb0e3a1c7c52247cb948e1c8c53543ed8e3a1c844f542d3867a10241bd41d784a606342cf854302e61574415883515de2a4c3a687bd1e161604123824b1b8a067c11f824307da049c0eb82d301fe1d8c3e54c278b22162c611c2170331308623e8bf8983f13a42684c1b983629d43698a3c98371b3c36b8a3a983329b43678a6e98173ad45384c09808e18dc5bf88b0980b011c1948def0ad215bc48c83db03e20162601c2770d8d30060c685ab0b012ff613b8e9897ef0cfc242873f107b20f42304bf38ba216325f6c6890e0d2f8e09f8be297d717042c64be3826e133a5e4c59b1369227e2f2889e9167098c4d24125898612f409288b2845308a43574bc58a8a2a0a5d3c2c9058e33f25c5c4a306c12c5e1888b16970f1d1444086f896ef197429e4b698cba3c225b3c31108ee10742a18bf9167e202a5a6c3b706bd2cfe5c48b250ab21b7c21c4b3386220cfc58bc59d0a792c5620e84770b252c0e1e683ba95f3094413289889553014c27f4925808e1c0449286fc92cb16bc1888489197525862ce8599140125760238e4e92b3150c308495593723a944da43e987d2283426e8a2e92a31e5c26984cd02120f5c27f494d8db22526643874e9283026c1338e84927b107423a8c330d760d141a187c9194124e629386830df924d634286fe926311d420e8599067e0c442068e2717f124b610c868e819f094423a80b50136053455c8b69019d24a6023800710e5249609d8ade91b305cc59648c184ca234a45bc0370379227e01b81ba911f085c445c0471b3921fe20e8d508f7f1694445405184d6014216bc48505ad1a362e187be8d1717b469246138c2632aa27dc047020a016227bc68b00ea1a320ecc4f700aa13ea08dc425023501462db8050802300440ec42d784b20b5a43ec0251cdd20b60118d829013194c77747d384aa302a3afc07d0ebd1efe6ff8dd48f6b23046c447b18a8a3b523a4c26518110cae31c832a867711f419d42f985f2354a2a8c6d90aa118862cf86208e7f168c61146c98a8a30022bfc6771d8d0d861fc8360896b0e641f9839c893b011c003882888ab011c003887e88872e9c16ec047000e23f2042c047167d019650c8a751bb228aa024c17d0ae1011e0328949010a011c4b08065009225344a48c4b1905019e3c0880680cb019c032895d126a0b7429c443f89c62cb219cc19b03750196033893500ca306a17bc4e3168107ee14d808784a208fa042c72d12b9020e3e48b770dfd01e60188b67191101a632d8d8c80cf011c4b04065854e2faa023c949008e0bda025c09b04aa0902023c4431292021c49e84e300922534033806500d233f46408047124a123404d80790ade0c146028443190201244a68929008e2494043893d00d2019c0328cfd00f215bc4a4826b0e4e026c24684e311b2223c70e8339053e0a740b48cc5033224c4178804b0ffa200c4038a9316ca1e0418e82fd12721644018895101a216ac0c680ad169a091c0d1873f03f61ec41124079809225342ea8c448097026c4a4848d0092253446c8079111e)) (q (ReplayFast.packedGroup 6 0x3e365158a5f17f22812744ca471302123450b42cf82e626f2142c4eb179d0a0e11686ae8503148c292887084770a0c1eb8f8d04760bfc74482851f42159419185d51f5a3e640298281059e304427f4faf9f5e195c32a8a589f5f296c32e8a628503082c1404fa184763a2414282ff05063ebc2758fa11f5a3d527d0cf8d0bc605fc1418faf18e63e3411d8e89050a0bfc17e8fa11f660b3c11982809f67178c1058fb29f430b2c7d08fa30dfa0fdc0034faf84763a2414282ff1f1a0a0c1eb83330bc2179c7d68f9900a613fc60882a9059e05fc7d74f9995423d52205c8690816115211dc28307ae3e347d8823b0aca177470f84eb18e63e647ba4f9f9cb63e7c236423b85060f5c7c68fb106620cbc2758c730bce3d5416582c504763ece0bf82809f6317542f0832e9f5f084410581f49f5b3e8c46e4fa589a6042427f4f8d9f1a3a247d24fab89d6364a744c2ff0c0a3d14540828f09a604fc7444fa585063e947d4cecd15413e9e5db8f8a9f4b3e3414282ff11ba3cdc7d1c2cb0a46001a7d0c2cb059a001c291867908093e762758f369f1b0a0c7c684eb1f3a3cda7cfc51d12b90a1609f82849b7336e45104f9d85063e3427582c51f2f3e5c5248a710e5a27ba7cdca2b137a275c68889829f330b14165823b05013e5e7cb89ed0e4e291a7cbc71f0e42278a7c7c51f08d13e361418bcf17a6175c7c78f8d179d3e5609d895c9f272a847c8c2a9194d3e3e1418bcf17a6175c2ef85651f1d0a06145828103e93e3e16582c50476364c55082a9051607d21c7c441071d3e3679b8bbb1f173e1c7c48a450e32278a7c4c7170e3627aa7c3ca4b1f0b29bc39789f09f0329ac38b8a469ea3286420e8a2a9e373c6c7a84f7f94ce28145158a5f0e7e29b27beca4714d61cbc4f64f79942a3da6506872f13b93bc63ff8bee87db3bc41f68a6b0e4a27b2778c9ef14e21cac5364e898806001a5f1cbe31c432924648c71b13dd2f8e387870d13c521c64948f7918991e5e2ca8f248707292423f8a2a850b01cc09b887109a50a0e7b482851e8a0a0c1c1832317c601bc79b85d50b861a4c3cb4be397c63dfa141cdfd05520aac1418059079618121c1c285070632442ed8f36992338847b482851e8a0e0c7a385ff0806324479b4e2187063da414285651de213341d78f471c3e175c72743839ed20e0c5f1c6fb0f2f0a2c3004383859a0b147b482851e8a159477884cd00de21cc1d78f471c3e175c1f68c4e850b0e0c37782a905560a14710805887070e0c3cb8f6917c60c6c42f88731e6e17847444be39c563df21c1cbe31efe3e047b486fb0a3e148c75d8a810bfe0e0c0428e2b11b612743748821003a1f544948f8310c217842f3800910360d4467e4f839ef224a27c0cf451ed13dfe14684ce8f2f3da43cb8f7d8c0a0a3c2684f7b8bc2173c3494c918baa32427bcc0071eef1c7c4344f7590e63a2442f4f7388e211a42538e569ee31a4416e4f0f9ee2286a727ce4f1e1d37866f089be9e8f0f2c17f832c9e373c6c7a3872513e13dc6503847714593dbe5348a0714de28b4530833f083a152c32988448197032c44a4f6d93be276c4f3873f13d53dae7b384cc9ed30a347744f6790e20bfc0374f6593b2095c4df4f63867e14f21c1c3831ec30bf41af4f0d9e1a27ac3938a449e9327ec4e68a4f149a28847a48978871b0e341e884169ebf174445d4f538912287a54fc70d1ea62832134c18d153d097612e89d504a227b212ec25d04d13d763898a449eb729bc525872914e53c7653a8f1d14dd360e19f8d829ea71c344fc8a41147e2d9c50f4e4f9c9e3d4c5394f5994da27bc3978a489eaf10743df4f559e463ca27a9c70b14d53d4653a8a6d0e3227ba7a7c9e5053626ca469ca57137e27644d18a6113e234a4129829b11a53d365028a6714be28ac53689831e92275a7a5ca5b133a28044e9897f1196289a727c7091c9d3d2605a8bf69e6724447998a549e8f1c2c78d4f3394ce182c5364f199e323cca7a2c21904221802799cf3314e93d0e3df89d89e7729fc5018a2908fa291a79bceb31e6d30c65168a611862281a695cd2b1e761c3451f40e793621c344df40a781ca039c08580a69e83152c2be4f3f942a10745134f3d9426152c5084c3f987e2652788cf11141d1a2e4d18a6914ea295c5168a6113b22614345818d016a097c44b882a9e773c942ae868b1e7326dc0b9899a9e671b3c36a8a669d673acc7998a709d671c243898a4898173acc6054f3794e629d438f8a4a9be737cc5324f35949e19745264f338e1a291a794cf2914d92dde78f891114de296c5318a51144e3c9c5bb4f3194aa246c4af8a5f1342275c0eb89bc9e5f29d4515850914913c4e7898a209e5b258c48f89a314ae29844df835113b13cae5378a270a122912794ca750e2e2922793ca5b067e2802792cc97149e152c5264f239e3e29bc790c70d14893c7e3858f1d8e46292a78dca6f0e1e27aa78bcf1714593c6636786d114d13c5e52582f714353c565148509148d3c4e2848a3e9e23138c51f4f0f94da29d43888a709e1b1c9439189e288f73c3423d89710902283223dc47508f625da786ca1f141212344b94f0593a6396639189ca9b271f2c5368a710e52292215dce5918820aec6c94eff9546091a77bca5f09ba28ca779c17304ca0682777c26f0b4e1afa776c18b0cc2) (q (ReplayFast.packedGroup 6 0x3d021c6c01b04761c041c686ae879728344ca8a431eae272a1c6c2830036089c1eb85d71e8e134c08480591f220a0c11383d70bae3d1c00d8fa486c7263c0c689c48507006c141823b0e010a0e1e5801b044e0f5c1b18e3f1cb62c7c275823b060a165c1418b7706363dd2141cc730506234a1b1c3cb044e2c7c639844100360f5c11d85db0646106c2b2838d099203cc237806d09ee0d8c2028e271b7e21a258fc3cb0036089c1eb85d50bc238ac2758c730476134c5b382331a0e0bac1738279020503362a180cc879708ec1e5801b0e01234e63985659a26072c26483b51dfa0a4a237c02d005211ba297c2ff1a250e367b384d28663170c2e783328037089c1eb801b071a14bc263823b11a6148c292856506660cc42f38b1e8acb234c29185250476089c00d83d7071a14bc26385650bba387c58fc0071bfe2c7a621ca430e5e27a258fc4ff1ea6014c08781151885234e11383d700360e3429786af9f4e3d52297c5d50bc20cca1c6c01b044e0f5c11d8441088e13ac297838d0a3e14845b38f551f622c7c6a3452f8b86173c2e4832f0bd23d521c6c22709d631cc276801b098e0f5c11d838d0a5e3d4c6b28d371bee341c0f082ea8a5f234c7d8438d844e13ac63984c504762d9c7aa852f04661abc1c685331c8e04cc34a82eb1cc707943024dff95aa2a826fbcd07052532a66548a4e907b267450a8a51148a3ef44dc474b8e960cfc41e4ca99e722aba142c1cf1ab90a0e0e58a9a8453084c1078594803708a4113828309e22a8414284c707ae08ec654801b0bd22edc7e645e98a46149468f8006803717a46fb8a4714d61cbc4f6822f003537de6988f5b0a46149456a800680372cec175801b05cd34c63888f5c99533e4c1134adb8e5227aa114c23b044e131c1418aa1050a08a454f8ad585522b52114c229044e0a0c55083d704763f3459d823305d61abc6fb4229844e0a0c55082850a4614941c680070cf608a2141c2851e6e149414143cb9f3a089a1c7c1cb18e50a16113838f1f260a121c7c38f00da0a04654422787960bfc56d822709992b6e56d86ee98870bac21886fe953f1474290800690f7127c7cf468b88061a42113c68b07960bfc29e8f6b04760c142cb84d10f2203c47aa8f530dfe148c28f8651000e2a7c68f820d1e663c9469882271bfe179c57482951ae63f0c7b68559105620cc55d8aef166a21ec7318c431f5a138c7dc4f6d947e1c8c52843199eda27a2113ca9f02fe17ac18c82269a630c6c18f8d650bd6341c0818fd49a57285451389d30fa625fa430c1c90bd60a240bf81f5041a218254fc5650642089e683822700b1234e29185250dfe19ec003468b8dd23dac2e485e30baa0f2c17f823b060a165c26887910a7a3c947ed8f190d162a7c36082891e6234ac4158aef18823ddc6e588d3094e040c1744a9f87960bfc3c88fdb153e2d9e5f18a7514961c9c4f84a9f9ed6175434583cb05fe1e447ed85c90bc2140417e8597153e286c53a8a0714ae29845b38d3114592a7e7b585e30baa0f2c2f0868b05fe1e442e482fd060a165c6988501153e3cc2698cb1f08d91a2e1e58f6b05fe1e447ed84d101e214f42e485e30baa0c142cb831f00b234c4256849f0d1614cc357823317c534c61e582ff09a203c47b587911fb614f42e485e30baa112c6988be31fb13f6e2918cd5000d3f664698a749b0727ec5078a211b0629327b5c3cb05fe3dac2664fd793e612545064fd584560baa7e9cc6b12ed3f464e28c1712e13f3e175822d000d3f367e58a7313da1c6c5234fcb9f961c5438989e29f97292c39689f09edf26ac0b9898e9ed70f2c17f84d105121bbc1e582ff0f223cdc141cd930a46001c7cb838d0505089e0e482269d4f123c4fc4ded883a2fe2430c2090b29217e0cc8fc68d5f0fd420186ae8a7b1e446f68fa1000d0f2e11d88610a7a133475387011ed6072c1e5453d90c21ba411d830510be3dbc28f853c9ef726e45228a27142a3eec4e98e8112fd14f642e887310d2224c391853d00113dbe37488289e1f3c3c7b74f778e1a290c61f8c2f1481217e11d88290dfe21a4439866d198120a6439885f0e1a21a229ec5970baa17842e4882110b620a437f860f067e194429e43cb87963ec41da806d1eee1802654cd2f19513dde3498f7b0b8638aa77ec28700da3bf2141c67b05053a9e26684cf079603c402c48619d4e218465c8f7710e53f2614886049f8f0ffc20185948033218400c80089d4f3a9c4344fc592c6247c52b89a3137e075c4ec4f4394de3d0c4d14fc3997e219c7bf42cf859e26827e0c06d00de01ac7b84fbb9f7628527dfcfb5138d3d267a48a509e53279430789e896d328444c789dd14262da44e2452f80ea14ba5bbcb771e513dbe7b78a1a9e97280451389b912fe12147a54fbd82e6107423a8aae9ea73c347ac4d739ae627d47a98a089f5b3eb45154fbb94da138c5224cbf94be28ac5368a49197e2812731ca67144a290c7318a1290a72c344294f159e2a29ca6e5cdcb143537b61da8dec844f089c0fa4fb9948203344fc4fb7944631ac4bd4fb593862fe44e74fb38e3e24a2610ca111412283461089f29533044454c4fad943e138c5044dff85ce0bac13a810282ef37fc0bb4c1d983a290a7d0c5ff0426181274fc25704de25aa0adce9f01ca09d40ad4f9984560b9a784cf091d75) (ReplayFast.packedGroup 6 0x2e7a830c09d09ca10ea82fc09d0875417630e817515d5363623a8d8c9ceb153c73a42458b4e09120adc03702b522b624788ac8dcf1b9c6084c098bae3022066c59d019909a62d282688987107c2614cbf8d2e32fa650c04719412f5e7738bd69dff179c25780889de3092405c80b71dfd05c62cf8170847b099c11e4d8d84aa3632080c5af0201056e255815a929b152c4a6437588ee0dd203cc26b00f11fee27587fa8edb011c3b6422580fe08924a8c26512a1359e23c8ef08dcf1b9c6b346698b3e19a274dc4911d35355e2478d569ddb152c7764eef89363bba261c6d30985250624689409aef2f5c6bb4ded88ee37b265fc575197d3e8e09f8fa2994307cc650505b883e3a12820c59b0d7d319623e8c649fe70b448204adb9fe62b6a751c2ff1d45011e0f98046916f09d445b5059813a13941e350578c5a15aa82ac54b0b36353c64083ef181e1d8c33081931e8115963128564971711ac5c584709f6f3edc4e74899943629bc52b8a2d14c2292c6e58899140d405680a8a56a05f40bc52050538d66346420b505193be1c6c50f504f9362269c38d89bea037406c4dc504d8ea618dc4584cdf99be2822825ca0d0e1a286a3d6c6fd0e022ddc33d87ac8c9715a43258302a09341242d585a31339412650085a5131930ae2148c2a87172ff411a838b0d65411e25786cca08b059c04350438c4a15a42b58f471c15410681c825b12d140fe13d86c4a07b043c0a0503b84f623a274dc26b1d3540e6128825512d901a652f8a6d0b32129c257806890c327f4257897a8f5b128c3d681370276218426950379492207452550358b3e317a7b1ca57134626144ec85430b3e3d8a819c54320630c448084ffb93b2270c4e38ffb139940be51f8a0d149626c44ca8a43139640b62cf8ee2a0570f6c1e986b2a05316ac4cb50279e5e3e32812c9e50e5e28fa44cc33f081a2262811d00714b540861298b2c95e32bc4043501f9482407639789e6a037269c39789b0a0331b1c17784af02b1405e36380e1096540564df8a07134601444c250139172251c4fc8101143d40467208438a01f26fc50389a31b9630f2806ca1b141a1c6c4ee500b93721c8c4d8500984a609ac4b54361899e13341b08f72a00f289c50a8a51162a2802802ca510cae295a7eacfd51305400e1ed864ea00328544ce8a5113a625fc4dc8f6382e6026c5794cbf9f5e194c534461b8622281a080c41d062211dc0668f631072187430d810080d329245158475083a150c536895f123623445028311067e10344988cbf1132141c28587e70fca2e245778aed0ab203340ee80689fff28343918a149ffb1e543c94ffb8a12233a080cb2517de040421e4ff993fe19745034f359e6a295a7fbcb191fee29ac523872f194627b27fbcb191fe6328c56d4ff588f21ffc1e34be589d62f927f9c72b0e5a291256dcadb13c51d4e32087529fe31cb44f34fef94561c7c50f4fed93ae1c7c4e544e794821c7c52f41018202139a7e1cfdd1f853fae12989ba990f321c6004fe9816a3f9e12f824a9f5302747d44fe5858e0b246274da39b4628a27f1ca25157225f27f0c9cb138a2694425896a9fbf26cc2a189b49fbb01cc038868e9fb70b1c16489289fab28645158c0713792a8e214850b15453af633d8ebc9d4f253c75389369f1f001c41043798a3e0de47c74f959fb627ea1bccfd506f22ddc380867b1f293f6e5268a0f1bda28827ecc6510cf612740038dcf10b603344104f8f8a3e3f545bb87010cf63f643d6492588e629dc7c7851f124a11aa7ecc51f027604dc269837910c13f5e13a82ec8a7b0edc29e4fd58a3e1bf27e1c2c90a4a1c0a7dec2cd1f73001c4464f5d9eba3e967d28f5a9f6300dc13a84a5014d3eb67cf8fa69f5302540084fa79f521ba27d2cf5d1a623e027c9c5431f253e7e54884f11f3b2ab43764f9395d600442ac44998932124c506476d954208bc173475389de1ba228dca910ddd047e60787390eda1d4c28d8035023d20763858a4489cf011440e84e69f23095c4e94f7793a63dd612b89b89ed70ae44eb4f5d9e6e2ef47e64f578aba2c8c0434d9f827e367a771c6d50a8605cc1298d79086620e2633cb2f0691041e2758bdb1e021ba45cd8c67020e3b8a79cc00710d13c1e68382c105d510ce5c48b7b08661d12456ceef013622b44324efd89d61122753c08100f624fc19f837a9d1f0c444ee4e47876e159400b84f68ccf199c1a2857a9c471fd42074dff831a275a334c18b0cd23c2a612c025004616023fdc449089e12ac701456382e6317a208c99718e227321c3c54d0af50de6238838708d50916241833f048a3092094c7430ff60de208fc129023d0f160c58e22823f047c069437986f20dec1e284108507158c1414dbf98e6133a6a3ca0513e6138c4fc4b778a462b2258fca05067e28aa554c00707630a341d884d292a306347838d7891a7001c6e7848310b5005e338801690c30d8423847ad800e25747474565876a19bc2ff42258ec61eb4112438d8762001a198c05715510cbe7eb848b1d4d08ee4ca8a431af2272a113c7091379006e141823b044e0f5c19885c30b9e38ac00d84d3065e13ac6398e3f0ba217244308f5f09ee1a1c7aa423b8476006c380838c89ef001c07984d2871b089c7d48f368507089c7d48283071a006c4a8441b9322288c51289c7031a)))) (q (q (ReplayFast.packedGroup 6 0x27e417782c31dfe05621f7c3ef1133285438b8a1a87df033c29c8bb7154207b426a8db1051e0e2c20e847507de26fc52b8899126a093c13b827912c3268c46c8984926b14e45db8aa103da0a9c6d882e7058640621f7c50907de09e438b89b913a62dd44bf43ef854e3c9417382ef05660b0c0ac871714b6298c36a88c91226255c4dc850907de315477f899d04a624f21f7c71713a50a3e1c580cf194633dc1628701051e2a3c855883d215225842808935000e3ce47dc895d1d76138c4678e81004e41d4758827907dd33de067856599463d521e5c41d1b42202c4098b7b0f0236321c5c0cf17760f2c34b85d507160b143bb8ebd11821b145bb8701107a09e42808ebb12523ce475884e31d010e2e06783cb17760e2c67b85651863412c50c45658baa10742b28a411362292c5218a49132a30fc4e58dad04a61f0441c824b047602d42d58977208e27e22b2c4750aca30c43868a60986311d42b2841d0baa329c073870d14d2268c2a58dad04a606343e08839049602d44c29047140e16ac6184e458d86379e13c84b299ef342c0674565883a3c6452f8f2f14ce275c2a587930f2a409c6d09096871717545dd8565129218941c5904311860c744398869111a1074312856b02ce33dc271870d137e268c81089848717175411a838b1af61aca67bc9d7194f1c344ec43cb819e2eec65380cf17760f2c5208c9994b61c8c52f43cb819e33dc6f38fc3058a1c042918d0b19321d941e54c99883a033c67b8de7058a1bfc38086510a022eec23a8c990e463dec53188e90a961b447938c329933107468589bd14da299c4d0854b0b4a22d450288e9130640244eb80b5031a32643df4de7819e2eec67b82c5151e20f46f38cc19252001c6608f3899ef033c5dd8f5491d309e44744889883a2222034c06914a9329e67b8a1498af0cfc6004c5399aa2ddc41e8dce92c32a3c6f390a70939033e067896113c61d4c4f7870d13e23d4c308ccd516ee4294308845492c3033c6298c570ea625847a94c53819e329c3a987271ea62ddc66a8c52998f09f43624ca7819e315e5b3904d1f15314e41e8928870f0d0c1c34c4b867e331a5b5c6db16cd258666a8b77107a3ce24a7c97f19aa2ddc41e8eb09293175470748c1937233545bb8cfd107b14943f4c2cd0e011ede4c78265138a0d8c5b94753994e1d4c666477799aa2ddc7de8fb90c23149438040cfa13a033c7c543ef895e029a11ec475128239146d240cfa13a033c4f28a3f023f1cbc52840cfa13a406c8568fa71f3e3c94304909d09763de406789e713be278c4f589e9023e262c71e882b15de424208fc9e713d627a43298b3313b611d420e85990bce3bfc36289c112da093c05a809b16ea2ffc28083050dfa1c047ee8adf056624b412483f70f8e0e5c5c0802f01a1033e7bc8f250de61b6c0678a41143e1d9445c8947148a2acc5218599083a0404809811f1122265208fca1f083a16644a388b9033a179c77f86c5139625dc23d824f016a31043a28e5f129220ac3d9877710160c4c1a2905d0532047c6d240cf819e1cbc51340cf9ef208f4412872f019d051e0128021004639ca067cf2514b6298c0a384d50dda0a541f780cf118226721f7cc551402140462b8b32819f3bfc4e9897f1a56033c2808e8a828f11d420e8b150c2226741a4882b106620d4577881f166a1ef4830859f133a255c48988c908ea107441e831307de3bb46258a850fee051c285840f0a81184680390b11dfe201c4e9897f0f0202d44a0423d88ea3c9441788010ef61edc3f4880d16d62584308890b129e296471e86c9133227f411e8eff12f5184623a841d20c20d2430885991c6a0c442ad8c5309aa10dc37682951f26090412889c29f273e4c57c82409f27179c362824f0481314e6038de900223a9c4938eff1245258623a841d100241845b587b70ef620bc52d891312ae0d244ce90b109aa1bb414a8c530b3a258411e90ae98a70d244ce8957122615647c9831118a642bc50050b1980e401c857ceff12fd42b684e8f52a1570a3c54790a7125142a614790a7151e3e3a853c0710a4a428c03550a585960b3422a50a3876e13da547c685039a01b41dac3b70c0d0a3e2918de7076a1a0c54784d30662400c14786029f7b0b2c7de509da13a428665c84ef09e233345cd86eaa13b42745b3509f9f5208fa84eccd516ee41fe84e852520fd427666a8701059a24a466a8701059a426e22a87271e71426684c8b77189a3f9473b50998e022ddc7f24ba793b2268c4c29077031a097c05a8904879729141e5907b1e7124d62918525174e24d467e50979186260a84ac8391801424e2578978a123262c13489c0a11f1824355508d84ee335a845ca570c5a29a2044c5e30111422613c86c4a10f31fc688508584ee08d468d8533027e33e2841cbbb19463c92840c6b110ab2154355507f88aa41f679c8727125141ee1638934918709e425788c2a0f3301c4c25077930a31ac4ec4c5594a2258462a5075800e216a62aca5114020c446f688cf18aa202a5bac7d316ea3a02839c26712d541c613d8cd898ab2e242ac84d518a941468288a2ca0df25dc38d8984a09b1754826503f8bc640fa836c5e1095e1b0a835cde91f250f561ea8418a0d325dc393896c884f109c1a18c32a0cf27743938a0ca0cb08bc0bd88b6a0c721243b44b9f882a) (ReplayFast.packedGroup 6 0xc0c26583ab1bed3d8e00b8c3998720a327a1cf6b13dd30e661c8c7b87fe100c2c54c398a6637547764209841a08242c6420f841e084c2c64bb7936628844e68d1112f12d1e528897f133a3a6c50048f19e8628522c4cfd1141113fe50d9079145913de0e5862b0c010ec6500865513fd0cc66de8a5685631624356428d802e0a342e48331051a428415880170b9202141618b6686f309e4478428d85620a341d8806e851b0a347aa40859dda021456f858c851b0ac400b8379051a133c26984f109ee3f041808f63043208542ca44f78516328c61c8c3500d631ea1bcc02b168e0a3427884d318720c047b942b19f7a005c2e482b1066319d47c9858a85630ac485080170b920de40158b4706622edc7768007069e08b433b90808563428400b85c906f200ac5a382b1060213dc269867701e2163427f820907b60f4c356402b805600b42c84b47899a133c0798eed11fb0c04016437986f219ac64188fd01e22d1a158d0a10662005c2e485910b1619dc44781cf01e60ac41494fc388d211c425380be95130d645444fbd802e3e2c7d3cf551f3f2d7c3734f99800e00a27c9c35900593a5e50d8a07137e268c4c28e9b14ad0de61bc8e971cab001c72a4f738b22162c10b869099d317446744e55805a395447e4f638d223d7a7a1c6551425375e6eb8a4a9e6315148074c39952230e2776c591111e162a771c3fd07f2162a72fc58d08021642723c35f005616426d8cff320e523761fe88dc9a8f0b3416590a5000e24a43928008999f3fe44fe4c578a9617d262ac9df138225b45d7c41d1b412e2e5d78b8b13f52e9e51089fb149a273462b8996971740a45264aa98f6e26aa54fc9e71316269c4f48ee31381254e38789e4918b07c40c0489984ee3e62434c7b3010d216e01d81bc909b2984414cf4314d11eb602b83cf154d0ebe2b781f10ad10b5e5158a5f140a260c4d082d713ad0de6035836180e201cc851406984f633b200bc069002e147c652836106f21eb4361436180d2005c7a9851f0dfa3eb4380883d125a2b7c1fe8ba6857b0b2c380401780d20ebc0348c99057a226400b8cef06c23154817904b0e1a40521b0c06919320af444c83611eaa33bc28e85d510522a7c160822d1afe35ec358832104263c1c0818df69037231448789530eb51db645e890712961d6a1b0cc991a8e226403483610662005c67780290eda0b0c1608aa88edb00a45db8a97017e2e2c23884d306ae0a247e74029805a00a4238401780d2005c1d7ccc91a8d005e44c82bd193201a400b8d47075e333c6778051911a206c42d882110d221340288858875f01a43b683af0c522e9c723802c9a8f22647aa4017913201a400b8f548edb01a43b6836091330af464c80690dce33bc1618899094630c244cc069193233bc15e86e705862eec65180bf05822ef44608899066a11c428e8a9f1f723aec7138c291f1e33f424e8ee310b9226664c8bbd057a2eec651902f113232645de82bd11822eec651902f00d233bc8418d471b1b296c38b8a609a8f400438b8f63137d0af60348c99057a348c7aa4cf784aa32225dbc07300e203cc03584f7039e0f346fb476d89fe03c42698b8b076e00a215ec277176e0a9c29c8cef15421db411782bc8dcf1b9c29c4b6996d2283a667c3b7153e19c46674cdb8d661aa41068236847729044ca85ab047532667c590a116cd315650c8a55140a0c447984c538c1e26da618cd2f017e336a5d3cf7309a52cce59989f3091a25ba599c489092e25c200bc9490c4a3d1c00b8fc909a6134454f8bd287a30e6c1cc83d108312c0e2f3894f84f62bfa46bca3f148a27e43648a429183412452d89990b7a27f245ac4d31606133a3bbc25104b2261a334c2510491199e4e689d10c16274a310c09b11ad05ee0bd856a86670f6419941018946033e2f386c280d3033c0348a1f0202314c49a8a270e4628aa080c069143e28b40678621177a0402310c069145a287c1c5c717144d0af617782c3152d0a3e720884a82031c345154069819e01a45de86970716040416287771d7a2ddc38088c1107a127449485011d763e3c79c84e3119e3a0483a88c3129d04060678069177a04045208a610e1a297a080c069019e2ef461880690716033c5de869705a2107408089b10eca240c51f8a4b1492272c2a1874518821e843e088391056348c4ca8c3f02e6167c12986690c42067c1238667057a0892080c41d00d20e2c0678bbd08ea04042718d23051e150c45a8509137e268c4ec81730b3e094c8078b2d1186261245acd2309c611d420e88cf0e1a281c4618ba6851f1c3452b410188ea10744de8a5511a23cbc2a18c551186281481383110b3a202c79888b5171208d42f18651211e1562034c38b019e0a3c08082c50e023f0c37f85010a461944347820d126a3ccc64c841d00d229044d88903128e28fc5228a431492272c599835113f226546d68eff101611ec7e94c99942224ec47b8ae91356283c50a8a19131e0d444e24069858a1c042808c9900d209e47bd8723137a29544688c5592be275c1e5898280d311d479982c50dfe194479286c50d8e0b9c1768597054a056445a8069095e351c3919022926b0b14153853909de0fbe6af86e682033d54147838b019e12ec36d8bb7054e14e46d88aa103da0fbc5208a0d1172251c51f8a45156640bc08082770eda)) (q (ReplayFast.packedGroup 6 0x19cc56d8c4e9b03277c4f48ab90a8a39b26b5c79508bd18ee31d86ac963717042c54499893225c42458976916b04ec09b88b51635351e5928b7b213e10e20c9c65b032534de0c681a28fa31d74607873b0fa202dc1004507868a141a637cf250e89064e0c98f0a94fb00940108df111f51f463b18a9d016e0faa283c5071c2916e62dc8a6b14fa29422dccc6f0fa2267a0fac1f514d629442d98a0083eb16e40fa8a0299e3280c1888a52951728345458a3e99832af45cb45b98b5a16e244dca410b422912285c50b113532de3b28744969b170c77646818ba21a02108c00b002e1a1429285230a3e0854108808511b6181c2e78b4c98ef341c1734c59852a360246bc2c7054e235c3764c4d95ee163c8408385179900a601489fd0b662932347c5d30d1d2b565218a3f136238f44ca48d79542131c56a4871948228344fc8ded143d041e46b8a0c803728fc38f8a54801721c4005810700363e5c2918525213233547c14c4b952e0baa45ac8b509a5305e2558e5097ef19cc2e5858e97cb24ac71b89268017002c00d8d931956005253ec5b5133922ce5158983137a275c1378c1684bb097453e89ba879f3a7c45989688017002c00d8d931dce0f3a45ac3f9060222d2383cfdd026e1c1a567c27519e12b360a6825b1d392aae7018aaa879f13ac37486ed079e07cc32448dd94ce151452a47fb869e0c0a1e7c325079e1fec26848bb868a3992066ca1f019a28fa213c54d084d002e005887197ca006c382cca51f2d132e2d085a7140112de1658704871b00f407040298b36169c4fd400b8016041c2928523003621c466a800a80332c041be400b80363eac005401595b63df2005c01b0016364c65b86ec8017006c00a800b1b25005616582c511b9002e005851f0a460d9400d80151dfa12dc3ac80a30c220c0c26583ab15aa0162005c029003219cc28f8bed157e002c16e402980363eac00c851f099e13345f680f3071a00a22dcc5b913f507d62d78a52839308bc17281a903e90436291852505b9006600c86730392043438082cd17da173416e8acd07f222ea566c1c9159d2a2654480068393149429180190ce6072403682dc839300647d18b5a8033006c0e48bed159a13ac37e868717ee0062566cacd099d2fde41e80068393006c29285231ec631343088e791e7104360868bed039219cc38382cd18ee0a340378c76839304345f28bf6821b148c29281c90ce6043256eca6514a6183c53841c995ba072429c8bf78036364a0e4c2c50a4631cc27484c71bee07243088e4695bb148c292801b021a1a2446ecadb18990a5e14b87408d1f065c2c7410d95ba31da015c3230055006e00d868f0a4614940868cd519310436347801b021a3d8c29285230c22102a347c01b168604345f28f528c97174436246118a4614940034213800e002200dc213003604347d68f528abf12b413e421380362c642928b77020e043466a8212898b38ac303401b8036148c38088dd0df90ebe2568b4e8037043400d83af0d1e1bfc26284ad000a351a262c10d10f6351a1d7c1070036043483f4213a0fa184200dccd500350836520872713cd006e56e810d003612b47a98005800a3bf200dc87b041a12a444c86c30c8a006c735420d80e2194410c888f041a084c380851f06ca00ec43d87010a3e14040868f4d098a402c03683af0c8a3d242af801b1cd60c0c36084cb036a3164149455f90f63ccc792803b0d8a06dc1278167030231640298293014a131c22783050abe20ac41a8aef0f7a0c6414d823e875f177419183af0c9513162808e6f00da35ac19184cb098a113c555cead052521ee27586ed000a3aba067c4a9019d0436086887b126b148c5c7487b821a3afc49a887b1d8a330244cc5db1611043608685231949043643d8ec5021a32ac83d8cc0912707f419f86b917590a0e24085a51895043643d8ec51aca0a0c13b86c7093e12a408680071d6212743478ebb1b9e41d4004885d0dfa02d42808bf6821b09dc163889904561c04176810d1a6d0a0e43d8ec51aca224c163806d0e021bfc280851f0ca208345558365050624d473783231afd39be7a68f4b11823c947a48f331cde1c8c4ca4e6f9cde3c14638900b10722e241a44e6f8e462902141c5eb1ad60a0c262844f08922a643608e6e9557359418d84a91cd5224e61480071d6212743478ebb0012217413486ff031a097c555487b9d8a35945bb8d431d7a348c614800720ea3ac4016887b1126121464c849d067e3dc20fec33f031a097c05a81fd18013dc643b8859031a32942808cf49933172464c4ec58a4a3b02340c6811d890d7e1af8eec865b2b946bf817d00ae0cb262acc5513b917a6114883d0452005c2f485c919aa2ddc64cc67318ed17a664c8229002e0b1449a8ca51a3e17a42918f391bcf00243918928993308a464c80170a46379c7b1c68915b9326600b822917da32646f3c007081532661148b8f002d2fb61658bec8acb0f4c20c428d8d0e0d642c54229802e3264114856500e20a3429085c9210a379c03547d38fa625da6f3c5c9033216441a78af71873379c3624565802e08a42e48c3884530a341148017027e3e9c64c42299932159464c828d002e08a47cf82c11ee21a2c1ff8f5f18f508a600b8f630b86191400d8c99051a3f045448007045237542994f6b9b963a5a114c2c10452) (q (ReplayFast.packedGroup 6 0x152c2b4810d17a63c0207ed09b014f0dbc0038027111603f4053800b1932251424e822908de373c5a98465111a24a420f84dd0da6332483a9033065a3e3a237c0a719fa002c4a28ebb000e11bc83a8d4311863ce44468eb11127135c2818e8088df029c1148cfd1d76326424e888b000e009c07e8c290936422475842299116001c01380fd18523aec0538c99093a063400589450b2e17842ea9075104208a46e7833f172e20fc3ca8c651e7108a60538c99093a001c2ea88210a86178483a800b128a0dbc2328ea112522234369841f09ba40c2053c88b000e009c07e80a719f903f62f18b44814f389c00380fd0452251436b846f014e373c28788cb11263e3a465cdcf20ea001c446841f06de00b41888f3909ae40444678545093a04342e48d8e814f11bc83a80071c4e03f44468229128a107c614802712ba232c4108e9b1d6209e425380a69197001c449c5d5065911be71380fd04522514003888d1d76230c79c85311d62135c5958dcf094611ba24dc18d04a602d4482889281fb3ce46a190751aca3ac40038ea11b9e30a475d836f005a1424465849d0b9203f21b7cf931d623584109800708e6126c7b88d2f1b9e2db475d8f7d08aa3e647138c991a861b0c5a7849d20ea17546148cfd031a0cfc4108b9702e6150c41c884117121d342ae836f1de53df67c98eb11ac2084c0038473093634bc6e788c31efa41d27ccc4550e363ce27c9c00708e634bc6e784811e7135866b0907508e6001c6978dcf1efb11f479c4f098db222426b0cf0908e6126c7b88d61093a001c44c88210a86033c614895d005a2bec6e78b6d1e7214b424086fd1d6219446b284551d7633f4111875b82e61d6a784c4731ee2126c6b0849d019e30a40038899104225740168afb1b9e389c32b8f3909023ac46b28f0908a93dce21288909ee3001c4468f711b9e11d479c4f7188e63d72486cc4f0e523ce243bc00704c221da469ccb910e5126e6278007005a2574486907511a6123c24d888d172a3ac2486cc4f000e00b44ae8f39121a122c57d888c96db11cc003802d004e165c5b6849d1ee6313c2cd85a71ee13dce23985970d852db64458007005a2db27b8cf8f20ea0e64194888d09163ce27b1c6370dd13d76003802d12ba11b2775ca490e5e29b2731c44d07ae330a32dc0b7158a196a6c8c54f0e89196e2c185810cb63642712ca1b09c629d270ece9d1c4a28ea5e6d0811dd6385a42acbcd041219dc42a446788ce04f47764ddb98f63bb409e846c984735b4611859097472e8c6ed80bd1c39197e1d1865f0be5130e02381150ae20f5c17f8e6300b10f9e4a1800b12c500063698001011a130c72483e707513d2e3698f4a9e9b14242818f4b93b2002c4e44f498e2e27625fdcb3b0dd50a0e5fd82829dd7105c02b82369dcf014c27e4ee3994625e2764c2fd01f93b162a289e89d5f287c20e8a0c9b97372c005822a995f06642c7422b995e08ac5044d3b9a76275a694cd2914e93ab65188a3b0c1e28d274eca05062229525ffc31117fd32be1158cae979b08245e64e87963619d45a64e6f80ce0352736c20f033139964e58505139139462368eb908d134c624f8d309be326c44f189cb057219a26f3c6d50dae28d2678ccf1110b127c4424d4f893e033c5a983af0ba234c67358cf1110b22143f84cf1817e2e16039813d170a396a651c0b5090239f2634cc65147931364ec889d14c12fee3f2881f18c90d1e31b8cb4819320ac41a8a930e9a1ef412581a10192090a179c2f3068d10b62168a1696ff0fa451d8a4909ae28625bbcb3313f212444bb4b3184ae16cc7644b198aa61d1256cc42b0ecd2a3e25d8473095e12b45008a150622135c76f43bb9dc60eea49ac13d0a5924961a7802c85630d3c18e8396839301645b08b7e827700dc13a8197046a3bac45b888b02aa04ec0f881e303de0b0c0e4413b806e08d413a8eeb116e0ac40aa805911ae0bbc09d811101c10ac602a8057082a0604193864705620e5a299c275006e0ce21a5c34d069614b6296800b0a6524561ed84f8916b002c7ae422b883e107450e4197832e08ac0dd485d946e291473e8a2690b3002c29687028eb709640c68ad918e11c1620f8a3c8c5705cc5578b31012a0274743461b84f631a230bc42517f518560058fa48c2334c47ad45259436186c52b452399e2285a140c62b122a1aaa10ac1ed03e60baa108c6150c2e1d72086c00710b9002e00582150502005c2b9867d0dfa084408642818c2208542918d9305022c62291c2151fee148c2928ca31b8d184654782148a3f107412b8d8910ca218c5c48b2516f6207c64090591a9e141c285875a842b002c10a851f0dfa1c0410c88b51f322ddc2f482c50029085600586110e0a005c49a821510b214947628b431ea521660038f391932379a10acebf1a3e1a2410a820b1ea6172462647058c22216438248d782aa3f5a382c2810e0921663088f971d7a364a41ecfef14511d4e2398d611ae5184600585e90ea6249441e8df1194a148c29288d70c223e3c6278ebb1f723ce46e7849d0faa1ea400e885d10b2107412b8d8910ca21ac4318b89164a2dec55e881f20b2142c82a4df1801617a485080149b8f313c6e38f38907b002c2f48935107a37c475f8ca5058a18446278f3916b639e26f8cdf10dfe0b2c8528e47989e1cb479c4df18d12) (ReplayFast.packedGroup 6 0x119c23448cb930a19544be449989323a2242fc85f000d22ae63d8eec9127295c51f850514612236161800688d7272426b89ca80df11c42358355097101b6035806f00da001a445c5251e2d21de43b8f3690fb341c16182ea90ef29cc7ad866b0b9a189c76b8fca90af286c4d18985137e09ac6444851813612440b9825319122c8c45f482184f22bfa19cc5e3095a00ec19c48178c1218646088a748fab150c2aa8a3d09ae107c2178a070a4a12242c990110c12304460d47a98b9242223accdcb145a13fc55890768cef19dc33a80068e6728c42d889928d37078411c46179d8a27922bec9df084a360228fc9f10016278227dc5290a4e007224ec0210046092c475445584ea2dba1ecc2c50dcd0f4631683c58dd215a41c0c3d711610dbe500897f1dfe2672170cbe90096270216ec3d908910916188896e8427112422583d909f5077e6a083d0804f27ec30589fe8013338c5074007800e009c00480a71219009e0138e27003a127433982dc804f029c0138c4e83b716d42b14129848608fc07f81df1155036e0188128803b029c627801d1c4e009e3898f38803b007461480a7189e16a41b780070016251406d86bf10ca009c20f888d1e721d647d940db803a30a40538877189d009e00380db1042150c005894503b6009c49441db96f62e2400380db1042029c627801d185233f413681730d3506d636c885682b718b4706412790c62a4c0c6826110d62af42d4857d0496091c093854d0b0638b440f8b65048a02d405b887d153a38cc1e240db814e313c7c180a7189e036c22a8f390e52214410940db814e391a013c6d30e8900760538dc71e72029c627801d0e26389a00ecf39014e313c00380271116002c4a2801d0b2e205c1098235037606dc127827502ce33f4758802d11262232016c4d7083e2cb200ecebb014e313c1b7801d1df21afa00ec88b1e72029c6278007005a007424e8e79046a2fdc2e686732101007600e838120ea218c40f8865164a257475d800b128a3ce40538c4f000e00b4469895d1d76002c4a28f39014e313c0038027159e09d40708cfd094a12ac04882571b9e223426b8ff4803b0e0483a8863103e21ac55e886516f6222c75d800b128a3ce40ce80a7189e0dbc00387d5004e1ea400e86171d6209d467e825702b6024406d8243048234bc0b381db1b9e14b40da8ed91cfa2bf41708343016e2b1438187331859056e003838120ea33f40ab886b157a257475d8f39014e313c1b787d50f520074578882102b6232c7d8888d0bca373c28f81930011185e431881f10ca2c9475d800b128a3ce40538c4f000e00b44ae861695e3218c40f8865164a257475d800b128a3ce40538c4f000e00b42ef88cb11a73ac430bc6171b9e33f457d905b1119232e2ba8f39014e313c0038533046a39e21c0c863103e21945bd8b250016251479c80a7189e0dbc003802d12ba31946e788cb1d622e5444684d7083e10e41888f8f0e52084c11a85d90701232e431881f0016251479c8c651b9e0da40538007018e232c25c8d2e91973ce40538c4f000e39e40538c4f11272f7c7c148739dde026c59b4817814e313c003802d1116165c2d085910939196e57e85a1084a2fe419f8c370a22196a205c5c70b210e060038027111606ec0db824f04ea059c67e8c891d61029e00380a70012102c1c08e268d370d2441b823e88df1e8441c819f0d363c2a205c40b00a214b4652440b800e029c20543818e2e3ce2114c3810b0504360b98c9a81fb140465240519d763d7479c84a71d62128c0038ea1111a029c004872f0e2e1c8c22a8e2710e6002c4a28cfd20b6201c3de804b052a1bb45e980fd04ee1b046bf805081fb001c05380091eba3ce439188730e2e389c2538eb11d42223475d872f08aa33f4005894520b6201c3de804b052a1bb437583db09f2014c3048a9709ae107c251907506de1b1417782390bba174441085930939029e1148ebb1b9e03f483a852d014e11540868c2904b23ce423784af1d6202d438d8e27001632644a2849d1946063440987c91d160932237c0fd16fa41d2086c0fd20ea08a46e7810d1dfe3ac2114c0fd199241d2086c007021a223479c80a708aa3aec38d8e27001625144498cfc821b03f46a1907481fb03f471380a71f3103f60868369014e115475d8007001632644a28ea1093a373c212833f01fa21cc5ed829519fa094411488210b3a150c2378eb1075e30a4600817315e111be1b48bad016a203c4098abd0f923f6474942298baa18dc36186c50dd212b45a884f304fa08c4829410d86de001c446810d104208a42e4849d002e251420f88170da611ba40bc007021a208411485c9093a178c614888d06223aec3ea801d03ae33f2237c4dd206508a6003888d021a2084188836f045217a44a2841f1caa12742a1846f1c4e205c6e7846512521b4c26e9010902f0da4228903f09661b0a237c5e9128a1b5c003810d104222341888e55093a150c20f836f2022135c79c4229800e08a42f488168453001c0868821185216dc446831106d2029c22a8ebb06de107c79c8bcd09ae194421c87fd15de1c6c7138c99190a1272086c369000e00b47438017128a223408684d509ba234a086c007111a00b47438017128a107c24e85d506de03f44398637045211bc36c86e9021a2f4c4a4446f9db64042114c637000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2742058c4d50bd20764146847b1fe60a5c50e89ad12e6416c04d814d0ffa201c82887d70f021ef4361894101aa0a6425980ad01620da41708035144a1d4436c878301da392214bc5e903b23fcc23d822b0d2e135414b8969135e1c6c05a8ca3029a26fc4058813101a1b0c40a8781104a12cc069854106d20b8401a89b705f71d5436c87f9097a0efc1d1840e852f17a40ec8ff308f608ac26a86bd1d02003c4ba892311be1c6c3ac86c309660b844be86d9181225e42a28793166a1e546f4850b0db215143c9901118822cd440883130f6610ec8308e491f5203b411f82970f110b86313866d0dd61aa420a8ccc851b277c4d389c11d0225b20aed03f023d05262f484d503b20e2c15d811f040a08ac2f1819d1356277450589c5207e28241288a0d127623dc23d897119be31ac0a6880b1026203436188150f021f2441284b3159a034c0a4815d040215041b48093006a1d443c1876301da0f8425f420588ca40342f186c308e61b1412784651876040414689031172251c51789e30eca26c44e589771496107c15c89450ffa2c7454987d718821be46f88b73115e12f40b1820505f50a3614689a713c227044b689f1083e416c36b87fd100e31043de804b052a1bac31386370c2d0a360d7904f20de1c6c04d814d147a281c82d8803100e2c9455d87810f7a208c06a804b0a820db41b982950dd6182431386371a4d06be38d89d8823f047c4e5811f0716274c39789c0823f2cb415d838b0bd2076426a81af051a3bfc61d8d7304563bfc61d82e104f6047c500872f13b525365928681156a314208fccd9023e0c4476f87fd103e0e5c5fc901d14b5047e08f89e485c328bc5208a45143e27e419f88cf0b46253451f8b6d14850a360d78b2d071617a40ec84d5051a040449482e1145e1d944d88a4113f2107c8198945147e1ff42ee8c4107a22f3e2a58a4285c3144c80d82e1083e2dbe4ae89e085c3212c4038b350f7a0b8414a86eb0c122dbc5008a5b0cd2164c5858a5096df407c39789db0faa164c58589e48a27144c4bb4b6d8bba35da146cb2d05760e2c2f481d909aa08ac558828d0a252ad63048cad1a8d1a065c48b2520d5106655a88a6851b0a341cbca270e5e277a146cb75203506be1c585e90ba2192c361827b16da12cc7c58681051a1bfc38086870a5a0764035834f0b2235540d784f9199a10641588be70dd50a3616682cb000e1a1c63c8b8f07fe0fd41468ed5035e2f3c1cb46818ba219f464a86810ae604fc2214ab19362287c4bb8c07156236825b6c38b1f162d165c88b23166f0b34165800696472e445914b2d87163de2591c7011a3e1456294800685770e2c2f481d90576283450585050a06286c50484651ef10aee280838b0bd2135415d86fd0e02086415982cd000e1a1c56486830a2a08ac59187651362272c5208a451486287c2a586bb0ed21f2455e8d110e7e25dc77f89f8964708ac6a68b23165a2cdc4ba850312e52cde1158eff20e235cc6ad8439062227dc28189f4965b08ac3fe8b3515de19a45678eff0e5e0c62591c84b0faa2cd457dc72f0cd11456080892918761454578c41f13c228bc4aec72f146d145628a8b35203619a4567895d0eca29046248a42959f25d44bd8c6312f9257639787d593ce27844f4854b0db20a3a334ca3714b6318c5314515a0362514425851392da1cbc4bf42bb8a020e2c2f481d91a9224a415d8a3d149626fc20f8c3b130a416c40387bd0f02292c4f8810109aa261401d894101563e2c4ec8cf70096059c14a86eb0c12040450385e30c6e1b1452b859314c22ce428981ad1b6e4202289c1b70d46163215dc5e903b235244948101071613543ea841f0a0a145428986d7120622e44a389e31362399415c8251128a1ff44038a930e321ef43348ea9148a060c81f85e312ee00ec67b804b015a059c14a82bb036e1bac52086a317e5251621d843901362a2c8388976925304042398b4f16ed1f56517871b13c10e2e2f481d904ee0a9c60883db1abe13e4162810f05de08d41c58a3d145e1c5c51b438b8bd207645748b5f18220f6c1538d5f05660b1413b84f9021e0bbc11a89290c12107c1c58a4b148a1d9432b87d50df2220c440876b036a150c5218b0b147d1f5620f827709aa35240968cef13f22ddc66c8593147d0e2e2f481d915d22d7c60883db054e357c162827709f2043c177823512520e2c2828d49025a1f5466c889287172ba41c5848d018e17a426a81d916be30441ed82a71abe0acc162827709f2043c177823512522514441895d137e1d6409687d519b2295a4aec41f0dae2bc437c8543051e378a4a2c80120b626fc38b89b8871717a40ec8c1107b60a9c6af82c504ee13e408782ef046a0e2c4bf871713090e2e574841f0bd213540ec8b5f18220f6c1538d5f05660b1413b84f9021e0bbc11a89291dfe33bc6b98d49128a220c1c5895d101e2af456788cf15e2422c39f8a6e95e31b5c37c900516163eba567ca070e2e28024aec45918ca3c9c38b8a0687170e2c51649458bd220344a2895c958b26a46f689ac92bb107c608876b0dae1b643ea908a928b150c2a58f951616370c63289fe9253363452043ef9a0e0fba486c2a70a72304437386331abd234e00b8a1114662cac26a85391ded15364c78a0f1422150c2cf855a858f15346c2401d85920b1c00e446788da) (ReplayFast.packedGroup 6 0x1ad43e28abd16ca1f045c48543131627040c68c0102e6094c1b581a08d6b1f045bd8b89185a03642f185c90bc2101c23281d915f21ad44c488ed106e0d2235ac46501b2178c2cb85ef1346193638d89948bdf1f1455e8b650f822e242a1818d180205cc779836b86d637d20ecc9fb135226344ed89c313fa281c0b98253031a0ae45b981d90f8218245bd864d0dd5101e65e80d90b9242842f085e30b2e30b411584071412283c4f9898f14222714610818d067e330440744079972135406c85e11ae6428411586b5018e17242f18597185a1a5c36d840711e622a44fd89a913ea263449b89db138627f44fc8253031a075c2a1831307161ee43d987bb15762d9455e8c41166a0d2410f8f0b0bde18ae830862287170c4c0b987490532090c4a680950f420e2a203ccb909aa03642f08d730b92178c2cb8c2d080e22f4483894b1366265c51089cd13ca29347ca8253067e202c407881311122c945bd87eb157a1f2404e83750e922e9c73a875c880f32e426a80d90bc235cc850822b0b92178c2cb86db06223b7c3fe8803100e207c55d87eb0f7a29f47df8ea7080e2fe456281d71321101e06c8407062242842e485e30b2e26d44f389991b2e1d243bb86090c560ef45e146b581b2178c13e86c701b2178465e84b289ff13fc4e4454d90a205cc01689f889ff28c44fb8993135e25d44288a0a85c726bc20f89aa81b3036465c420b80e601c434a420982e600b206cc2e30c7e2d4406c86a304121bfc36282df041602c411b420985c618fc5a880b1185a0b8c313863f154213fc5a886090412135436186b51e4a35241158861137e28f453486d90a992186792822b1bce1d1441c854d136626dc4c389b5134a167c6bc454d8e8a202c239854d147e283c7ca828f212515363b48abb10c23dbc2a648618f262cd43b48abb08e6301c8088311153e0d244304a9f92ce12bc4c646b5945a26b450489911442288c4e3902d14490826171863f01b235a435a8209046d25866f289b289ff036436284ff1a461ad616f86e689ff0b8c31f8b5101621b0c2538cc681b30b8c31f8b5101620362238c41f20210a1637f813f0df9036636282e301b21194238828520da13fc25bc0070a5a12da27fcb9b021e011c13e82c905d50a1606c847105c618fc3138b9b210219ec00387e9027e0a12238cd1b159103661718627185a036479286c308e61b1431f8b511736043c550804709aa18f427f8b8b08e209e4253822b1a9231245b48de712c2360c35a82b9153d25864e78ffb13951ad67928b871b0640441888cce88e31b1413e86c309660bac783887d000e346c05f847107e62b7c35844ff8c4e30b479286c30d8a18fc5a88b9b021e2a8402384d50c7a182425184af0456352427f827d1bce0bac783887d0566001c20986b10ca22e1a27fc9bf1346295c5308c6709fd0e164b089be81b31b1436182e31736043c084863f16a22a846168627008e135406c827d05d60e1425186b5160d313e525901514352c1e59c9080870b12cc35a86b1070a34d235ac2c30ced036636184730d8a129c6d480d90456309c036833506b2420432886730cee352429581410566312435a8de7170d1ad635a8b071b7131264d18a57143629a45e38f308e0b1c1450d48d391a625ea61bc9e90e36290a1c6c38d096523b64d289cd11da2622171c6e90dd633343628057205613cc1e982e30162336a616c6370baa0f121c0c3810dd130a625185cf06aa2a34201846698171c041648006922b266c3078996848b09144b847838dda2454375415b82b61e0a5f9c13f0a592fa66a48f0e97bb02d44828ca297871ba46ba86ea872b00bc1ca4bbb83320efa196cd7f0d8a09f46d48c23065a0d647b04b6d83060efa596c4a31b692c763808b058dfe3f7455ac4030a59251663f8ca2928318946b747f985d20bbc10582388f0718b458586e9022a01640f784c31c3d1d4630288e1199a02c46fe46338b86415c3168ccd0ad21bbc7a380b11c15056e31986e915a20f5c0ad4629864201b230bc3ff027a001a2b2cd6b0f2512fe75183fd0c0110566bf83e1864601b21dfce5f0b223d846bf43918cde19c4003438b8b3e1d746e88e8286e7292c1538bbb147a11442178b0b14d20dcc5038d0b13460e24530854b18ca0cfc4078abd180227621c4c5c318722c3a1b9cbbb147a140c23a84d708a210bc4748759137d0db652b8a6113b2268c12981d986922f0c55b41378cda19ac3138c830c4a17dc338866f000e18a41b68131027e04dc351869f0586066c26988c500da07643628c0a83b3302c36181b704fa12b406f81d9022d06de13d81b700760e241c8830286db341c5b342fb945e1c3451e42e18c020ff430242bb8dfa1bfc66a813f000d0a5e5bb8cc908f508f65ee8ccc840b12b436641af89ae28f2067c1af019e286a0d7c5e7137e292c2178ce504f609dc36189d9130a27c42518a2d016a08f40aec5e91a9105262288f0f08ba3ebc582411f9402318452840d58aca399a058c38b0bd2076426a82bb023e178c102822b029202c451789cb143e2ac413d8eff0c9627e45208871119e202c51f81b507a2290a058c1490bd213540ec838b0576047c102822b0bc61a5c0ce815d08f60a3405889c9134a25ac0d78fe1013636c40a686c30ffa201c59284b30fae1e04411836905c203542a0803505f6)) (q (ReplayFast.packedGroup 6 0x8d4254833900ea4202564c6770b1d2316462818100ae414a1eec3dd12d6269413389c0958b272c7a689c6955f134c7b38e6a955312b430d4aa198522e3254bc58d035a1ac2177c075195d04c617782e702622a5a4a8ca69137e29bc52b8891134525361ad858a8f331e640058f1910f717a400284ad10f5192e13d864a912728944be89451fc51e663cc84fe90af1c045c78bed059a001a3d6c3ef0b2113fe69684ff14cd1e663d6879907de020c62185128f5b1e641f786d913c2020c3d6851287df14e460882c507b60fba3eacccb16a2190c76647b78162332a3d6c72f0ec91e666f38a690db228f23bbc08313d626e451b899d14c61ddc0da818d12a2152c3e0883914de303455b477b93161efc4f447518d86056c2f54691930a2d7c4d18e9704d6170c57281670d17292c50d8a3d005a2612319c9951d3628fa289ca370db2298a27fc6d9147507460e88a4286d7272c4ca8a430f7e29121b1c72312fd0c863418685000d0ae651f8a430c1629120e8c363142506be0d78a1a82f3127c73583231d41057e6a785dd129e01b40bc815f0c5a415c2b4832105fe1d420bcc4a3069a11a4236813d1861057e6a780831a163de40418d4f1a160ae400b8af10bba253c6a78d0b01060ae400b815f02f2406c289905b13c2416c4ae417982be020c6a785dd129e342c15c806d08ca0dac2a58b77148a25dc4f18ab313f226c404d82670eca168c21e83050ade15a40b386090c661ee455e88490be60e7c18183350e9d057e0418d4f0bba253c68582b9002e11941b5854b033a15543fe880710861ef427f8a4512ee278c45c8947145e2acc4d882670eca18cc0b3856b0c122d8462b85f303a2057c0bc879901ee0e843ae4633991226c227fcd4f1a16020c15c801709fe2dba2c8c72f13c113fe59a82b90bba253c6a78017159e342c04182b909ae406c59a8d4f002e2bec3ea446593ce296c3978a4087bb3fcc81c89a686d7020c6218a6286c725f451a905b136d0b8e4bd8a3314823a144da42b980da2d146a785dd0162253c041835b0b1630a42c88ce9057218cc316832117b21eb41ee42b985721a440398be085733ad434542978746331212cca270e5e287a0ecc77b01a5036619f8e7117f1020e65e81d904b2020c85080d90bc2178c2cb8c2d141e27cc505898f138a27742a182971412119450d89ab0bde1eda0ecc25903b2020c85080d90bc2178c6168cef17be283c4f98a0b131e27145048543052f0cfc600883f0f2a31945064259810603642e48cbd1421076604182e3214203642f085c90bc6165c0ec8cbd13e6282c4c78a11138a25c44d58f6f06c6150c135803103422e0c3d08cdf16f61d1423286d710ad09160fe89ac83b3020c06c85e10b92178c61689b3132e27ec5268a0f139a25e4698849b1441020e06c81d9010609e415c8c10810730b406c85e30b921784171836b0106150c12c842f1d2e428427f86d703b21d14122883909aa135c64f823b13f1020e12c90a1185a224c0414245985a03642f082e304b2178c2178e97214213fc36b82970f26404459a8a8b048a1414041436b949a0dac4fe4245885e0c4412289f720b626a215cc63d0d4a2cec5bc82ee84b303642f183d903b3076423282b90a021c0456482cd096d076606c85e104b2172461685e303b10dae4da89991d3625ea12cc0d90b920dac06c85e3185a1b6c12c89e511de24cc4c589c1134e0c440eb4259985a03642cb85e30b92428412c82b9112642844a68e6513b125364a689bf0a0a26c24a6c0d90bc60c442cb8c2d0db625344d18505132925363bb818d0bde2dcc7e242599462264c4e48a33147a27844d7818d04b10b8e85080d90bc217242f18597185a32f411584650e0a253454f8aa1155e2aa420f89c9031a2b1467789e105c6096612c85ef16e52b16554841f01b217848508cbd0bc630b427f4aa981b217248508cbd155e17845508c2d153e08ac23285e30b2e2aa44ee8f6f15892aa64e2894d0e0a2aa42f782e2958b32f406c85e30b9242845578363138a1784550894d0456165c67788ed04be00c40d087a105c6428465e80d90bc625346168a9f02e6165c5c48d9518212abe519841f14212a864fb841f13e52a7e518841f141d25364c9841f131d23b64b8841f12e9218675c846c906f1ae421289f7132625d44e481fd14651ad64e384251391101e51684251479020e15c90a101b217842e485e30b2e30b44d98997139a27ec526818d04a6101c52b846517be28841158a0f08ee0cfc6f68229102619440414407985a03642e48a4d0bc6265c129818d080e091c326c2b30dcd101e61680d90b2e172452685e3132e28fc8508a310bc227ec3e087c50f8e2c9455e87951af231945278dab1956416c50742b9985a101c23282b913ca295c38d8a3e857303642e4840708ca0ae41b5c9e714c203642e4871b14810ae661680d90bc617242f0840708ca076436d836b0d6a0ae44778933131627040eb8cbd1d1d0ae6203846506d61ad461680d90bc617242f081d90572276406c85e3131205cc85089c90a86165c65c8cbd139613543db841f0622122455742b981b2178c57c840708ca178461686db057232f42928fc485730ae455b80d90bc6193235ac0d90bc626fc4c389a5134e0ae43bb8ab686d7101c232904f185a03642cb85e30b921784203846503b2) (q (ReplayFast.packedGroup 6 0x18b43128f5320f608e416c42f9a0f61bf438086830592029a16ccca5182a341c6cf8ab485af176c6bf81c1863a01b20c7c2d713dd05967db8fb508ba2fe405a896e829f3894525414989c6212a090c3051ca5047e1ed82e905ce043c0f68058816f114428182d91e55027e2da8bc480ef274c08f84ab142a00145358611001628dc26b850308a23cfc23f82d1018e244c464809f06de3b642858077016e0f7c57e83e507c60d0452d8ebf000e354433e8a630a2626e425e8819102a1dac40088230aa6418454a8540813f047c09084ab142a00145358611001628dc26b85031b26114479f836908fe244c464880b0f2a2c9440a886d16821afc2cb89b91bd2052475f809f14c6144c2a884bd0f260e842a985450005027e33e8285088501de08f8121095628540028a6b0c22002c51b84d70a06364c2288f3f06d211fc1b78ed9016e0cd403b87fd164a2cd443286bf0b2e05242ba8e690fae28dc4648a630a2612f4620855305f101de0028a6b023e12ac50a807720b226e203bc00514d611fc308800b146e140c08f84ab142a135c5a08e1b06de02dc2288f3f0a163b646c9836905a2031c48988c9013e0ef4189807707822cec5288b0b0a2612f440c8815104615040a7878d0fbe2a7418a854f0ed5027e0028a6b08fe18440058a370a06047c2558a1509ae2d0470d83c706de02dc2288f3f0a163b640908d9306d20b440638957122623241c5809f081e150441288270e8e1afc4dc8a6b08fe28dc28184d71682386c1b780b70a163b644ab8913119205242ba83150fc21f8c3ed87390e6e1d0c00981750382063c43f81648293165c0a48a7a813f1fd43fb87df013e1d8a1c5c14f0ebe1e343c787df013f2a743b887db0e720c542a781910382027c009817520821d84437436f88a2376442e800b14dd04860028f7514d5047e0028451096229ac23f8d930c2232ac0058a630a2626e44e98257023e1afc3ea81f4823f28dc21288650e8a15141c54005818e047c00287550ea211cc2538a270ece280400b8a37148a140c50a8a5b09ae233c5288d0b024105266bb86688243280400b8a370a06285452d84d7119e2944090875d06dd04864ce8a5b20920b4450a8a01002e28dc26b833f1d22202c5928b41061a0c1c4068825101e2af440a85031112107c4ab89131192392425e8d9101f6023454e873b0f1a1fcc20486610752048c09085ed0e9605243bbc651182910260308409029e15023b3c755142a00145008751148a129c513811f002e28dc26b8a5b067e11cc748880b164a2d041838503119e294440987c9101e2af440a8889083e031c48988c91f1229bc83890491ea61d747248d9101f6023454e876f0f76027a3aec15b0f31198640a841f1c9212f46c8808d0e7620b43f987670b0619841d447518eba1d5450a811f002e28dc20f800514b61b0c3638b4f0b2e274c13c87510eed1eee4e989eb133a296c0c68c131d511d765368d591e191d563aa875b895a1b0a3aacd65023e00141d785eb0faa3d4a315c33f084a13b62a581b521290e5605184ed08950e2e3ea8a5086df29b43698c1905b3002c51b42999c56242475585fe821b150c129859f0219087e5488c1083af0634129859f1c710016002808784f212bc36340059dfe27ac4ce89d303ae00146e68a51023e296c2cf854305660b6437f89b90ca21d6a002c005133a047c52d89d3031a27ac4dc829b1d521f045bd808702e6373452841d793d62bec002c9b914da00145138b03133a27ac13284af023e296c063895712261b1c3618dcd13a6165c528818d0a8605cc0eb887b060a28dc10f8777083e285464d84a11072035c5cb83351729087e0c6821f12ae244c0eb830514da05cc2a1826506d217b45b78a1506260dbc07b8299013a2a9454887b915e633343748b65066a0f4c1ca8ef286df255c464875d0c461d54575803318f9087e13287491622087a002ca6d13d612bc1b4811f14b6031c4ab8913119211445bc89b9000a285479f8017146e3bfc1b78af913a606343618dcd0b2e29443bb85ed148a075c26b831307161ee43dd8abb16ca2cd41a4821f0c552de60028a1508ea2912002cdcd14a212bc1b4811f14b6031c4e98eff06de00142cf8a37084a1ddc5b7cb6f05522ab45a886e896df1bb427a8aa4965f170c20a46cb884a15145b4411f823e27ac3658a6f0e36291257dc70f14dd047e3658a6f023e3c84536411f84f22914325899d0d8a165c6928d65142a3bd45288a010622304429c887b0c1213544dc8a37023e2cbc6cb46cb8d9629b432583d90c962bec547879895f72bec3658a6d0c960cb452889eb133a289c0058a37084a2dbc30486eb052a274c5478a630a8a26e4434c173188221a25b7cafb0c9636a41968bb114a22674513800b146e10945478a630a8a26e45b4c17318b92a3e33e8573192a0a14165885e8d973c344e9800b146e1b6c13c8d651dea28545228f6d1f762a3c36589b90b2e173c2e88a01023e26741888803100e094c0b98abb0f7a08fc3708560951f359450a8afb144e291423a800b146e140c13c8ef51eda1b4c2128a8f0ffa207c22c833516de2da45314b6f8cfa41ec7af858a96d31514620432d961e41c42e184ad06592c1e25686c695f72d14578c4a71ab23e2a56fc35b1845021609f8084900b135c18885b710092b3e2f1827717fa) (ReplayFast.packedGroup 6 0x1bcc7d786c504f2093c5af887b160e2d4c6eb864d11250ec64aa8faf07622b3454f86651b76170c2e885970ee219543318a251aca21ec3cc8f9f128a0acc383466392aa19946dd83b1159a198c7d7477192aa3ebc1d88a9f0cca36ec37985c3066217442cb879914c626742a28de115ea2da2332c9550de60b447c543b1953e21ec4aa8b071f5e107c21288f10762289461b8663893e33bc3b88e508763255454f887b160e107c47884250d723ebc2e783b10de6170c19885d10b2e19543328663122623244ab840f133a289c018849f1bc205cc1358c9b0f421f040d089d3115e061456c4b07946e195451a4acd92aa1bcc6f089551f5e170c54f887b159a2bee60882a70f072f9c3c14acd92aa3ebc2e885c30b9e23c456687198e3236ea566c005168d25565668a9f15f625541f78b0292ab2bec54f8651159a1bfc583895510f60acc5008b118e5e2aca500c40f146e29145008a26960f19443ef8acc960727ac4f4865313cd2bee3288acd0fbe2bea57ec40f146e291451389b91403274c8438ca2804f28044fb89ff131a27ec4fa80270d9626a257dcacd0ca20a1437e852d00ea0ffc7af4945945e26545218a3f13621094730457d8ca21bfc159887b0e0e15f45188979139a25145db4707936e266c51a89d104a6224a2bec6510dfe0acc43d87990a8a15f44c3899312ce262436ec4250db915f632886ff05661e643688c150e0e1cbc4b6857d13812b7e5a8804715bd096612c83ef13bd2b7e0f68130959b29a453789530b860cc42a2860b0b9e281c2e889a3153e21ec51e85970f32375c4028a1b159a101c5b48de0959b281c20689a3093e26fc71e872f106627c45868cef130a394401884971bf52b06533872314852afe71e89bc953f19447a98c151ea92a565b489be92a732fc530494d8016245643d8f5487f70fec30349118b862b7a45ec5c30ad11f663ec83a8915716a40da8cb290ff127c735482787c239aa28fc5030a12147a076c3290bb612a41ce839907e603b20a2c0d101a6025c0a282968c830cfc2428d3c8093015c32080489043170c56f806c8fbf1bf437f82cb0a291eb639489b88f1f1cb44d8477186b634ba3afc72713611d565608ab6848b26944d48969048a261a36fc8dd13061b7612a8ee08353170c3398cf31ada06a47b0856e8da340244b4825f13490d7e5dd807500e20d7c5a682fd1afd161652785271629115e0c684570b0915ee29389cd0af6272c3688753194d1b463688d2313111b464e789cb1a86270c368880b194e002c4e48c6506de271a368c9cf17120d244d2460f9712158a2bdc9c10e4e272a101c581040615ea1b7ccd519a60dba293c7bb01121c9c79445158a4e1452044c6db01121f7c56e442b884a120c54140898f761d7c36d8d3b122202243868d291a4624546a1877100163ab43078755104e01443d6849b0da210aa307cd6501131b7c4138f2512221b6c3c780171d5a107c36e88c301121dc4307831114b216743dd8489167e202c6328ca90f5a178c41046dd8dba1d52028cebd19a63b0c02846dd8ebe209c3c786db002e3ab420f86e10dba3c9469d887396c6012a413c9110db6209c3398872904f1b6c41388739a521c343dd485d895a2bda413c9110db6209c56e85c90c121aa4425c85707ea0aea413c8270e423ca23b3c673157d13364a6806c87f30ffc1fc84cc8d2b1aac68c86948da3183c52c442b884a293c5268c65082306d4405421181361d0a044c6bd12221b4404489150db62b7452689111a76063483686db15ba1b44526894b117a241c527841116f61d9c127827904f627344f28f4f122a1d7c0fd824112a636b40b480911a52002c7568a9f08560844226844b01ee0f5c27e476788221b6c56e8a4d149e2c1c00b8ead153e06d2208c6db15ba104436d8add0da22444044884a882320e43e08a4d1e4a09e413d89cd13ca2e2c208875f0ca23cd44188ea88da33c9452786d1094e12b42578f110f1e005c3b3877090971b6c56e8b07002e2a7c5268f25122a34ec0c686c708e6129c2578d5b0f5a1dc45c580d8904f244436d87530e1234a23fbc46d08d202f4455441787a6105a3fac6770d591eee3dd8a3e8fbf006c38f87bb8c1e290a3d6ca250c1e28823b3cd73045640443c983110f2a1d9a3c7ca130c1e283a3b8c9ff0c1e27ea3b3cd5b1f291d7e62989b28eab25f430789788ea719cc60a4135826a03d23a8c5cd1dad1d2e00e84fb0e0110ce1fd8bf282db10f403380d081db0f545d040c981920d22030c16d08663972000c41f0da6130425e800101da01841d446b7812a090a219c6b70d7210ca3a3c54301b11d0e737843a8e7329242068a6c8cb7120c32d470780161eb2237c59908dd032612f80c882cb11440b246af81062c72249c49310e517be2db85ee827304e438345138a26364a32fc54b0cbd141e23a85068cc3120456646318ea629da317c59920b9064e2cc81928c23002c35745538cfa17fa288c6bd0c210d8e1b189768173144405c8b708a9f28ec52485031455144e6858f52896318b43128f531a160b62221c723146d103e002897e85b30b6431686251ea90b8e1718a1088133d0c53a43e593c2107c4ee43e396662ddc50643c7944616944c8438b992611a216cc62d0c4a0b641a08f5286df13ec3f480a6868341ec17c89390a52029a16cc6310c5e)))) (q (q (ReplayFast.packedGroup 6 0x268c4df817301f2292c50d80170e0a15f40d78a7502963d520d7c57d0106021c5378149137e295c486881705660db20a5c8c3130a09ac21f40018fe600020a4c0f90b9e249461340f9937e268c50381af130a00c452580f9145a11f413583851436372c7b5809b029227c40a6814b0e8505266e58a1b145a281c525837314ea05243fe881f0712168a1c2c9a3035e26141358a070062292c07c8a2d08fa0f940438a69010629d41c28a57178e05cc2b1882b106620d45498b810e9a1ef40d2821b16ce15ec05a8ab901a608fc1598c58870b0f940438083134606bc4c2826b140e00c452580f9145a11f42ea83850c8e2d9c36189d9081a02d43e38b810f2a034c0688ca31afe050c0488a3d08823b4a1c2c3e5010e17544d181af130a281c07c838514c20cac6cc817d03d2414a206c9a3035e261413580f9145a281c4ec849b016a29845b6824a87cb0f9453a808319563e2a1f2c6db1eaa10344d181af130a03e4503862512822384300866b07c9103650389a3178e06bc4c280f914ae10347aa83e5134605cc0d7898504d6281c01880f90b9239340c181a10cca1e7a206ca4b010632ac7c241af881a06ba250c3e10ad110362508083043f35945b341af81f227645258a07145a11f401e89a31436372c0d78083029e2d9c10f85d50712298400b85ab031a0cfc6a480d90fda152c1828e0f14d1087e0418a75145a281c525888b0ffa207c3d485a2835f286c5258a07145a11f453780871f163d54206827906e621ec64f8a57147a35240d78c610ffa2c9440f88231b4a15040558143202e044c10f45a394c2005c634457d8a6e2d9a07cc0f902df05bc677853781063e2a203c18d04a605cc0868dd282df33bc5b3414b8bd206ba07cca071496268c4c28497080e286c07c808310f629bc0438a3d035e056c2de840d14ae14946308b271b3503e620389a3140e26140188a4b092e26fc6278a751e46286c4c2809b13b2097c0a78a4b12c623542f48a3d0e0a306c345905b0e86059c0b787fd100e052c29b89410fae1e0472484bd14d2034407c83a11bd5101e24f8e6b07c2101a20dc41b010d101e203854d893e218472d4407880e12860438f8b083732ac7aa4407866a268c5e38a5713b2127c4df8af714c22f041fec10d10710f961c28a60878f14f4036438593b228b41c286b903f90ee613e8ef4870b28b44ec833f031a2eb440987c90af90dae300860507fa0ee2110c9e707ca1dea10ec5e9183505162f48a3a819f0dac52040b3878e106a043c3851eaa292c50d8a6914de096443d80b314c2152c0a280871346033c6a78a07145a101c6a485a30439021e5348a610a9621ec5258a6f04b216945788a2d080e35240438a07043b0cfc23e8844810f021c7c540dd8bb60ca45ab80dd0941051650d80b314c20964537887b14d2152c4c2821d1346051412c8a6f10f629a42a58985043a28f4212854c843b033c6a78a07145a101c6a48ee4828b26144df826b14c2286c5168bb313b209a441c8841021a1f2452b8c4d113221fc0558884816721ec51e8a4b1436258c46a891f14d229bc12c87990caa165c2e885cf0b86268c5038a57081a182c7c38d65130a125c0188663108e213c57187b10d3a0e941d1821d044226fc1358e3d02e620cc41a8b81161a1d340a2837b034202ac19a8161015e28b45d9846c815f02cc0578a868cc7268c537882f1c7a26fa32acf8b10f61e641028b5f15962d4c3618985134628b42038d4908e641dc4a888130f920efc0c1857c870b10bc5258655122a1c140d78f551f161b745af86c5137e093c13c838514ae198c34883888dbb1c145308b5d0a991a4648886908cc70dcc6e08a2c8cab195443d8f1c8cab29a432a8a570a8a29bc3058a4b085e1e6451e87050cc6268c4028a070b9e2132331c42f149606bc3828a6914de195452b860b0b2e17442f38a6117d2281c49485928cab10bc3cc85c30bba298400b87051051193624886628a9b1e6441444cd9afe2eec03a8f6087631f6c009433180ea01c42968bec84b30964266854d07620cc45848dca866319441d88655099a1b7444982590c9a15343cc8a69019e0cc44d185450c1616c454a489384b2195432889251ad91fb670a880b164a2fba3b8c6fd010a1bfa383c4a91d49096632883b10caa133412c86dd8dfa1bfc09f8c7b0a591a3650f89cb145e26c436e897684b33e2c1d884cd04b2391436242598caa2d7c1d88655040a1334326854d0ca209646b6858d066a060c346824f0eee1c1a38cc3ff0df91c1e5038dd7130a268c51689d9081a125c2de8031016a092c3f6837a8d1b0ec43624665952615f65168fe913b109665d884cd0c9a15343cc868d0cca21ec12c840712a10966266864d0afa0962346cdd7143e002c4a246658c9a15343918651182a29d2331c09b17fd133626686558c9a15344a98651182a2c0c588864c899b0ec4266464d8a9a29bc32886ff0566002c4dc87df140115363798faf0a9a103c3268a6d10f62c1c4e986550cc6289c05a850f084a117440987c91bae1c6c6dd8de11a220acc7cf466387623ebc266c651099919561d88ba48c9b1bcc791454d8caa2b0438c887b160e19547d786f3076219443628b5f049e09e46f089d11336232c32688f10cc628946e08dd70a9a00b46de81670d19198e4e88b2b09aa14e2326c3b113a2) (ReplayFast.packedGroup 6 0x10402f803f008605243da85a900fe01ec35f886b16ca07640d1420980ce205c4ad41d9831a24ba0bfc68b00cf019c4af808312ae1b740ec817f12c5076603383ef12bd035e23680d70d8d01f603d807d1276107c26b848d042105fe4a3806712be020c38b895680cf0db41e4893300b60174020805f007e010c0a487b500fa24ac0bf81d9126e16ac1048e4b1d4e0c14677887f124624ec00b809b12862ed40338d328413016c02e804100be00fc02181490f6a0f24499892b02fe076449b85ab0fde1d34497805b00ba010402f803f008605243da807f00f6094c69b41d980b60174020805f007e010c0a487b500f601f44618cc91246402449f892f016a06341cc417f88e62df402d805d0082017c01f804302921ed4239892f031a24ac129807f00f624dc2d581a30f3e2bbc549824b015605fc49f846d0d860cd42ea8b970ed905fe497805b00ba010402f803f008605243da849b08ee248c6b2893a829305244ad870503b224cc35489568293076449981490e56255a0a4c92b03b224cc0a487b902fd05260ec8933029205fe390895e829306740a485c11afe159c1c041499256010402f804300ba00fc02d8149103606740bf41d99256010402f804300ba00fc02d8149103606740ec895b0412255c21f817f8eda1f6c4af817f0f6110fe104895703b2256c21f8637102e257a21fc20912ae17040ec895b033a36640be8057102e22c44af42098d160766495843f0082017c021805d007e016c0a4881b00fe02044148923105e1c144ab82590e86170c0ec893f1542251c49b8209092e37240b3856f0ad60c143048e4b10a61a720ecc07f00f601f40408b0f0f4611cc34e892f109e02d40ec482f905e1c16041870512bd20be0ce89570b7a16c449b82d7129520a60a4827906f224dc6b4895704b216f4495843f0082017c021805d007e016c0a4881b033a01fc03d87430312170c10484a716da068a40bc71f128d1e9e18d84488f471824305860d1296257c2e183c48413170c03f80810f4e1e8c586884f0d3a1824587856908e608223edc26d02e616d40ed8b931b911ee61c289570f6309b4020805f0086017401f805b0292206c704876d02e616d42a28dc90f422e242ad86090dd6251c153872d12651d0e02f805d00b6010c01f80410eda38dc5c98e3c8e0b0f24499840d12ae251c386875312c50f26393894686fb16d435f4209860a392a0a4c14912be08241b6c40d12ad0826104837d033a39b4726420986fa363c47e8ae0829306741be8209129618b482b814911c20db2104c3c912ae082436ec9330d531cbc4a342098792255c104868b870a256a104c37d0d8a32ac43d824f04f224ec4a389431256082449143c986fa067411b42818306393211bc66b0c4e18042ff86ab0d520a0410383c9046e128659d8d2089071c5c017437d86fa10fe4958253125d106e130892e86fb0df420d895b0b9e24dc2e48957081a257c4a3848916de24ea1bec41b12b6173c49b85c912ae0104021805b00ba017c01f837d0eda165c0ce8be50f4e2c347258311127610345b7895e88370df42cb819d083621ac5b28be48837165c35f838512ae172c20d8936870b1ca44a3437d870a171449b85c10b86256c2cb892b04da0df449b895b083712544a3437d92b601fc03d80810d7e21ac5b287eb034637241be818302ce0c1446d8df91c9d0e162e289370b86165c495833512b609b41c284831baa24fa1c2c07b01020dec58086be86d7292c2458a1a83f700bc7b28a72810f12c4250402f870a021c0178c031f15021e2be836b010e12b40fd89be810f15f4017841b0106021c0588c9e883700bc36e8a74867309dc11a85e3118a06f20fdca61130a27642398a4b11aa258c21784a91766281c38287b308360ce44f881fb0a6e29d220dc1670afa00bc21f841a86732764345842f09522ecc19c8a068d1727644c28255002e1a2a19cc45114c2261412a802f04ee11cc52588d512c60da425987050f6608fc14a841b046a2b3c19c82e68e0b0cfc05a82551526207c1258bad066e190445d8aa28673086419c46dd8db60dcc791469184ae272a332c5431441198e2ec8ed68cab28e438f8a2e8887110c51745a38ae60be4042cc7b010908e61758239086201d40388858898709dc67644bf8da2262412a8966887f2ff42f18277046a12b4254885a881b1c8c4a34407801623fa06ac0370a6601d406a43e58952335a1cccbf504950e16017808306e7348c5b3436d953601b21b5cb5f005d0c7621785e885b318b458583d11bf21ba426185df17a5088e7ce86e8835f07bc0aec11100b1053e20f89a114da299c3df89d68297176c16c856b0ad22384193831d06d5052682b862d11c215a425f860481f32ac4506402f805e03e42ed8149010e052c2b58569063a0c9c44c88e10bd20daa0a5c02f0292021c5378a4b0c5a1c8c53a4149937e020c07c8a4b029227c45be88c3199212a44ec8985145a286c0a7815d1d0105260418a750e4e292a017c0f9137e05240a584a9035e27c411180830bc229d414d8a5714c2150c4d1859f02e627640fd8f570f720c145b28abd03ae2f0401783350731088e0d789f101f2052c2548a57029229844d1859f137e29bc111840713b106be07c814b09522df404381af195629d20d7c0f9029612a45be8a6f02923cb20a5ca570292)) (q (ReplayFast.packedGroup 6 0x361a0a6c147031223ec096890b003e00840128913120611f40ec891f001635a447f885d049e10941c088df08b6204c3c080d3029a1d4c47741d9831223ec0a3812d1216244c481847d0b9214240ec88df0363062410488fa828f240c47b8147120e0c440c488fb08ee107401080250362244c041891b05ee1ff440f81d788b637641c0816c83630c4423b841d004200944b287e70fca2c9440f84390a6a116a0a3c14711be04b448585c30362422447741b1828e237c0c4812d12160b44196416d880e247a0a3c16d028e239a0b6c18911f623dc23b812d121606c448385c311ce107400f8021013603440b68779060a2dec645856e8363062447d88f708ee107400f80210622075c0b6418984d623bc0d888df0726238c138812d121637044798189120e16dc011801f11ce3bcc3d08b8906da23dc24f8af712261cbc481439384d606c446f812d121637044798023003e00842e888e716a623ac1ee88f709221882135c12d12162d7c47188e704d623aa1b6c491013622fa135c189025a242c6e088f3120e16dc0d888df04d638ec3cf8a93073106c6096890b1b8223cc0c489070046007c01084a711d6239c30d88e304a616dc0b98b82831323ac096890b0b861b0c0c4824f0046007c0108473093e129c47b81b111bd075e04d88e6831304b448585c316ae06242f488fe831304b448581891206170c57f88df16ae23dc239801f00420e4c403878111ce026c068814784aa23aa096c14711f61034096859716a623dc011801f00421b14361824f08e6129c46f88eb03631884473412d828e23ec2068023004a04b42a58543121e241c258841b0b0619441b6891f0cae244c2ea89410d561b140d881d686db1bfc37e8f450a29075e5968b530ad215ac7a388e10c0504b661288410e9a106c47381d7184a106c48388410f9220fc586840d028e23ec1b6812d11e6051c47d840d003e00945aa86c711ee11cc6ee441b91ce21043e4840d11d61274127825319b2238a206c917081a23bc208c72d120510360a388fb0792247c20684110836335428a441b87921c0448f4411881a051c47d83c9123e334c00e440d92261ca448143e78f920e621e4c71312050e6601080230495084612b88e682ff05244314147842223fc2128021004a051c1c0846310261f240bf83848727416c47343858d8a0db6127849c828f084447f8025122e051c76c8902828f051c48b859b120e1684489821111fe0db4312890f084a10421b6c3851236051c2cd89070b52238c2d388f30b42244c1b6891f042223fc0bf8393174223da1c9c45108f229f426e880b164a239c3908c0711de237c76b8235058a020433c88d7111d0e160a3859b120e169c47985a11812244a1b6c14706da245c2d085a70b36244c47989070e12302448d436d804a008c10888ff084a0084287846310261f240bf88eb1626092a0a3c21111fe10940118021004a051c48b836d12360e04231880b101e205455e8b970b02160c483854b0ca2243c25886d3120617fc26c8e308703140c481436d828e245c10888ff084a05fc0118021004a0e04487854b06d90e060a38917042223fc212817f0046008401283d1120e150c1b6cba51ce5051e10888ff084a05fc228838111ee11e453e81471016152c2a18b25121e241c1b683d112350db623c871d09ba244c1b68bee8703240c38f87290e5a246c4898bdf11dd0db61828e0e8423084448b800b123e0db448d87110e2a244c5de88ee86db084448b800b0e12247a108c575002e002c48f817f120614240ec88df090208264758023004a33d447341d9895a1b3438d88ee82ff05fc0ec88e682ff05fc48b8597004600942ea85db122623cc481847d04121f94577881f0b021ae471a41d982fe245c2cb8023004a241c5cb883f10822c343a681d91226075c2f38903041323cc23e8d6283af241c00f81d683b3241c00f85e303af238c0eb88ea82ff05fc23f890282ff239c35e88b511fe10942cb8023003e00840128e351ce605fc407854304da1fac55e890711c6160c2ec85df122623cc34c837a82ff1afc6368e3482932a4c24e407f8b8a0d545c6839307ee119a03ec5e51dad01ee51b80831471019e84083f30d61017e2b782fd15c901766b98b7f1456153c50c8e9d0fd9016e2e8867d0087162c38c87708083120467a403f93c6348c5224035994a1c0437e8f0d059a19e425b400d803200347148034803300644ad803f12be020c4ab804112c61c5c4a340418032256c01f895f0106255c35483ef126500fe00c895b00ce249c1e4840d1266348c4ab401982fe052400c807f12c5006600c875315a60b1400589470e3e07644af8cb9054e1bac1ed8d5d09f10066033892700fa24dc01f8041127600644a5838512ae251c396871f1266257c03d82350c6e40ac8294041841205fa01fc07d126e019c493805f00ba016c021803f008205fc2ec876d003224ec104c94703b31cb438f893317be257a00cc48f003105fe1c2895680fb251c03f83e702fe019c493872d0e521c7c499895712be2f7c040807d1255020611a8275113d01f603e892280f71ca438f89571ec6257a00cc17f00f6020418885b300321afa0bfc92b04ae24ba03fc713128d019e033895b00fe0526499872d128d01fe033895b083608244af817f12ae2f7c49d894700ce256c245805b00ba) (q (ReplayFast.packedGroup 6 0x28ea0f3c3d91471056e5eb815a82b30c0c036407180ea01c429641398dd61bb409c8ebf148e079c2848a2902b208545b0864309ea043c50b89d50b621bec08f823904ea26ec5ba89808b63354429683ff1da9085609c81591d7e079c30a86ed0dd60f6c32481ed1b3e2ad460a4159971e05620f3cb91188a05667f287008273185437686eb058a04e207ac1e701e904e64dd8a47023e002c51c8a650db213541ed8a6b0272294c5b084f5142e107c52e854b13aa1efc2d8413994ca29ac52e86530a9618242aa859917ce19240f6821513aa04e40ac8275133e2d2c1a441399fba367c38140f5801637dc09c80f48c2b1bb43758aa5058a35742fc86fe8b630a3c4cf8275130115ce16285728a233d6c2888f80868f05b480f808314b500861a380208b43097c55b432b902a202a010c6370656170459d802085eb25d4281897682bb0bd41e087d902b9011602287dc8b072e14442458187ae38fc2a645678dfa2f341fa8e168a7b063455b8b730566340401745358eaa09a215ec8a70a6103766988d4f010603b406e8038850b1abc04182bd125a0a1228fc0571dcd143e4bb896d0e5e103a05bc0b7144d13a603a81991cbd12565188ee313990af629682bd000d037606e80ec87570eac2d888f8875726742cf8a5a86c30f84226431793ea16ac51141a99ad219cc0d48b1b07e62a5a172c0530c7607a457342c3865235fa151ca051492125425d8a2b0a9e3e3476c8673066a2c6a0f0c6e90dd613cc59d415d87820c5a079c1e100da03cc15184eb10f61e442678ee9075618540ae8ccd0c7e1bba151c00b01be2d9a0f0c06d06c20edc3c88c730396344c0f988a681bf03cc00582c30a1e037c2678dbf09d613a41518df703ce07841728155155e0b9c79b84a90d82414c7aa42e5858603cc06f84cf09d237dc28f8dbe81bf143c161806d01e604cc29a87911dd20eac227844902ba341c6fb805303c2029406f82e48a6b04cc16180f318e613a46fb851f83c221f2287c2c300da03cc1db8791183e31cc0e58df6871f2a6c1c7853c82bb01c463981cf0f22113c45383ab02b914265238a291e2a140c0058a38896f352c4cf8feb13a91276517848f8e4e278223cc4ad0e1a25da086c10d0f8111de1c0878882b735dc2ee815a844b199451141d583aa0892233c2f7041111864c78971141211844f941dd94a2020c52a417786222bb42ac81dd02ed114e22989a088c720dc19f84630936321c2a5897c88c70cfc4b3899b016a12142a5856488c30cfc0c680b504be24145d6445b897e116c4b7897912ce0cfc2a18c8688b702d422d85430d761d143e4880b049619040c6898c88b7265c24d89fa88a728ac5028983093626f2126c18d067e05944b784531fcd02be4d0870d1329007e05a825f0499006600f8019015d0a5e00c801f052d10fe00f80190d01106e00c801f18e9049e00f8019024d104600c801f0cb504a600c812881b7007c00c80da82ef00640bb440d803e00643e844078032007c6a343cb80320f2a1f3c0191de10f2600f8c2a8007007c00143998032188a112c01f044902ee00f80ba8727007c00c87c2870b006400f893c8023007c00c801082e3006400f817086a3007c00c83508703007c39e4379803e1cda1b6c01f0e750bde00f8a9c84e3007c00c8a8484d7006400f8762842300643a0404580320112104c019181d081e00c882c83b3278c28f89de83af0cfc23b8888836305cc579418998be295450c88dd1d3a15720bfc9cb13821cbc39389d30106275a0b6ca411fe229720a6c6c50d8e128c2f5414793ce27944c5903513d1008e6698022826b04d4236412d840e1a6a03fc9a10e3e2652012c6cf1e95007e00f891b004a245c38f890280472eac0034021a0a61bc41198b50803f240c01088ef003e009448b872917be244a010c0250822245a00fc025122e007c1e4891e803f239c00f88e3004a245c136849d1206007c4718025122e09b447b87c910de355c47987c1164a051c47d800b11fe107c096890b0916135c82d837d0872237c4838305094a01fa00fc14711f623dc0128917025a242c011801f0042239c481848b029a23cc0a488eb11be3a7c310414d82da240c0a388fb025a242c0128917029a244c33985b3120e375458d416d920623dc01289170916239c475825702fe1afa0a6c0250e52245a0a4c5d306aa12943fb414791ee009448b88eb04221144012891708f229f41f38812804b0084012818911f6053440f8903028e23dc20e847503ad051e0a388f3025a242c47a824f029205360a688ef0ffa04b4485814711e6240c0b6800b11fe239c56588f720b60de446f416d91ce062447d8903123e14240a688ef025a242c0a388f30b9e00940b688f708ea385440987c9070905b60c488fb1206247c284812d1216051c47985cf0046009410288df008223aa0a6c14711e6062447d812d1216008c01088eb1206239c128824b0f8e1e540a68475159623da0a6c021004a118473e850902d9051e0c488fb028e11f44814147831223ec0ec891f029a051c1b4812d1216008401281b111be2aa447185bd1206142470c8d628363076448f818911f606c4284890283b305340a38369031223ec096890b003e0084012800b11fe240c212838108fa116c40788130fd61e046b185af0b7a241c471837116be239c46f88ef04ce) (ReplayFast.packedGroup 6 0x144a066cd0b0bba033406d81a91eb1036e00580fd019a28ac212854f149228142ee816b1306125c7c68a5f1016021c0da8a66819b177424f816b104d02be1ac8ed4813b1eac1384095816e291203fc095013a119a015c02b151201b201fc8571a91007e36d8501003e00d45b3401f80fe0b440d78f1f005e1c3401f86db00fe06bc6a48f55005e1c3400f80e7019a02bc56585e8815f2b1403f81af005e1c344fc8d490bd21b6c03f81af005e02bc00f80e704a635247aa870d019a287c28c851711721bdc16882050d8625dc2398031016a34443e087c50f8e2dec5b28b810f2a0a7c06980d1066e03cc0a880930cee1e3417b826b030a05a40fb81a1033216dc5f58f12819b287c5208017040a350c691897713f202bc24d8ac4803f01fc0d7802f0e1a287c28c85170dea1bdc78f86db1eaa35242cb85c90bc2178c2ea8a41002e27e405780cd1aca0cfc41f884112ee2c343e4848501b6062c00f8ac4835f140401a40d58e021bf433c801c80ff1b6c28085090f9620f47cb8f3700661c7c0058a2f0eca035403f82f480cf08d42e680670b1501fe0058a2f084a0b1403f40ff8592235a03fc5011fda2eac6ef870301fe139c32886790e8a001c3e0883902aa115403f826108ad0356212871f0eca1b6c06a8fec824f16a409386be81ab02d41318bab01aa03fc15982c91572001c3e387c90cf21e54437845f0d7e0cd42cb85770b16290207fcddf193a2f3c27340d5816a098c77087450aca0acc3e088651bbe092c35f857909cd02ee187820881430d5c668403388e61af453f8a77090e06ec23f80a1147e0ca4019844d01462d846f784f30ae206bc37540338d7a00cc6c940a180661af46c981bb08fe00cc52280d5033a155435e8a7701422b546558ada81431af44158d9315b61444655800b148628bc2a281e280671af448080d504da06ec23f8a7f14ee11cc036831b006632d451f8173089a02446c58a7f037611fc35e890101aa01b42398a77006632d451f831b014211340488efd145e1d94212844902e609b40ce82430f6631040f48543148629042e58236814302ec06a86bd120206ec23f847314fe29dc2438033196a01b41b48a790706028418d8f37001619b42ff83ad123902863b28a3f0d2e22e406380a0817711cc53f86bd14ee01b418d891880671af453b806d14fe0c6c23989190d2e035435e8901037611fc45c8487018e29fc1b48a790c8e320c5cd8a3f14860e0c3b280328143290c019c54503b620ac41a8c410f7a10a40b985b504da090c11f80ff053a0a6c050876f0ee602ec3d78757042200cc30f81f91726156a0f4c0d50b6a1af448081bb08fe29dc2b18545070613ac51781e3884a1d9462040e597b63e5a06ac1bb08fe26542398a7f0d7a29dc06a87a700d9035635e848714ee035413a80e500ae078c00a8ccd17b5078e35e8f9681cb1af424380d504ea127206ac6bd090e29fc01b8a7708e6123c06a8b5100b20c941e9839d0bca364a06ac59108e629fc35e8a77090e24040dd847f045e07a452280e51482226c06a85df116a28fc517851f0a8610943b282ad1396078c3b483450cb22af45cc41e39482150c45c82570d761da43e48abd19560b9c55982b303730e1c1f340e5948a08bc02b80370ba63a940cb88b70372384c51f89cb03c607c40c183050636111c12b806b01ca001c055835304960e6c3e083f107ee2e243018c1c83d3164435e848714fe00dc23985e5046207a409d4231837611fc2c88a7f0d7a121c2f29065147e00dc11881f103c6059c040818308e629dc4808a410a86166c5ef83830a3e0d9c18284470aba039441589cb0d2202ac44b4367948228fc01b8c17096a0cd41b38b9710722e245758a9b0f75164635e848714fe00dc2c881bb08fe278c30a823115b518ee2128cb68463179411881bc8c2b07c40f787210dd60e0a2c8c6bd093b29dc5a88f96891f028c0878d0c83771af40dd8a7683d30d4c209839a8377287c35e883d0e5237145ef8a26837306e40f481ba81fb28bc03d8a370b22085407e861488871e0c37540fd888601ee51780831476123c10a807b0e6a28d203dc9af093a264c07e8a31010628ec10a807b0a8a158c4158aef0ea63054519865118e2272203dc9af01fa12743998a37132628c42db89f70b3e28cc83689751ad2093c6a18dc104561af403d8b7f1416236451746258b9219ac35546238e1600ba310c489187908e601786bd04721c5c03d4239847200ba2d8ccf11d9d1276517849d146e16c44f08717088600bc30ac3ef147516c64ae849d8106348c24e8a3a88670f342ff42fb893e3b3c48c84fc84731c3451d40878bba021a07ec2fb145e03f44f0808304710bee51b8a2f01fa164211cc7271475079e37f84330bfd03f64e480fd03ce26ba07ec0fd042a08a665285c3010a170c6858ebf16462eea0f3c0fd13ee08545178d0b132628cc0c685ab03ce0be41a08501143a11f424d833f12ea359411587770451079e0f384ff146628ec07e89f71a1608e46b284631a62287211cc0fd042a28bc3918a370baa1b0c0288c3883cf085468586bd03cd03f610a8a2f1a16264c35e88991b9a2cb42ed8a0b045625d450e89af139203f403d83d10eba28d45ba87bf0a0228cc5c7870117aa0b245a640fd941628bc5bf80fd1d01085635e8a39005e28bc17d871700f6))))) (q (q (q (ReplayFast.packedGroup 6 0x286400b805b16fe085420f802b14aa297c2a1805d00ca087453a807f11862f8a03fca4914320a3c4c1405d80f217a404c809700b6129c79780791ea228ac0158a55140a01fc4d085b7043a28645bf805d119e0cd452f8f550b920b3c6c7816a812f00ac52a8a0500fe26844eb80791432025c4c14099813202ec0a2861b1341051605d805b13ae00ac03c8a191d3a281410e8a550b6e26f40b98145029e27bc0b58f530b9239340c1816882d7295453388dd18b606220b4c02b14aa05cc129805b14ea01e410e8b730f821f145c4874516ca365c46e819f0c12086c312414f9ab202620a2c0791432107c0a240bb940a01e450c80bb0912292205dc0791432016c00b8215083e00ac52a8a5f140a08745bf90328133275c02d8983017627bc2048169005601e450c8e9d140a12440b5805b002e085420f8a5514be16742a1825b14ea0874468814f0e8a40cc62080990f82136c4158b730b4206440bb416b80f2286404d814e82d326f403c85e90056295450280791432275c4c188511342174404d80bb13de096c02d849114ea3a7410e8215083e10f43fe8a9318822dcc46e82811e3502ee60180ba829f016c03c821d143200ac52a8a5f002e150c10a841f1c8502ee502802b14aa01e450c89a1012f21444de407980f2350c03240798056281405d8079012e04362d8849f10fe160436140bb93ae00ac52a809714be150c03c8983145601fc0fe89a0812f01940158a550b9201fc4d080970b6e2c24502409793ae03344de802b14aa05cc03c898304be01942e488d115ee350c5a98473140a28ac01880b5170635c40c18185012e39343cc8a6711ba043441a86bb0aba184c1e480ba821b260c51580b504be1e043a687bd0f92034c0d2823f118e3e6a06fc54307fa31c203cc3af1aca01e43ad89ef1342275c52f818d00b629d40158a55137a3c6c13985e10bde281203ccd650eb617247a9405f821a2ada015c05b16ce01e402f805b0056297c0a78f551a46062a015cd0b1342275c2e1805b0056085403c8a2b00be29241c48205077e1b444c1818317b900ae2f4816914be053c102805f007605ac13b819701be00aa0b5c5e9029e10520b4c5e9029e081403c805f00b63d54691816a829f016c2ea8f5480f301e403f882080f301942ea8a4900b629d403c84a70d9a324203cc05f140a01fc4d08a5f0b56016c03285d51492260c4eb8b53137a063450c821d002e2dfc03c8239083e059c14789410a96299a03fc05b06e6019602d8f5480bf2cb402d805f13ae28ac16b903b130602d4524806510162c942f48b7f1fa9017e383805b14ea017c4748e2080bf275c515805b130603345248f2f029e12a400b8a1900fe017a0a7c4c305ad033602d8b6680ff13547088b7e80b7275c00580cd00b6292436184a3095212bc2a7807f1455033602d85cf0bb6179c2f08a5f14aa268453689d7019a299c134883917122afa066c05b0bc23d4c02d85e71342173c52f89d7031a292400580fd0682153c51580cd0d8e1e9413c8bdd13050336005805b13ae292425484af00ff2dfc50c898300bf3a044de405b949228140a78a2b08fa002c07e84250a9e05a403f805f14aa016c52f8f8d163e16742a186c51026211413d87c90ca220c47cd405b819a01fc4de805f001603f40a78a2b084a2d6c02d82b30f32192c36f89d680ff05a4066807f031e2d0c5ad8d691fb60b7c68d418f829e297c0c5c6c504f205ae22989d680ff05a45248a05029e28ac23e800b01fa10942a780cd13de01c452f8f8d1016203c3f58abd031e2dec592814f14561b0c50289a10b562c7c00580fd084a153c46889bd095a275c5bf8a1915ae36443a482c703ae0dd403f40718ce62d0c038856682d32924502814f145611f400580fd084a153c06685970bc617542e489a114aa297c6ff8746829f03340a1c7df0cf219ec00385150fd1039e2e486731ad22ce42c68855210206b45e640cd940a292400580fd01ce260c066849714aa050c2ba8f53029e0d04799815116fe286420f859282a32d545a982770bd5053e7a980e7019a29540a1854314da28142d78983001603f42a78a2b084a1ddc768414394be29b450280e7019a053c79988dd02862aec7a98b5f14aa16bc167855a8287297c0a18a4901ce260c00580fd101e3d6460a81510d122d4c28a85871cb505464eb8ca31455053e33e8c151eb1050e5368a0501ce033452a85af1492260c24b873900162dfc50c8e1d1d3a200c55d87eb0d92366c533805b1341039e5368a051492002c77589ef1aca09e45bf8a190912039c52f8ef514aa38744018abb0d9215cc53340e7801603f477589ef1aca286420f8a05149212245bf82790e7229b42ba8cef0d8e153c5158f8d1262203c4068a5503ae144c55e882501223dfc2a082f90962050c0f38403126a0e3206dc0db0532160c19040db80160bec7678057079a400c2ff8fa10d06145400380bd0fe103367ac8a49140a260c24b805f134229b42de8739001603f41148a5f050628ac1a08a67019a21fc18289d71b36219c13440cd8f32002c07e814f1431017e4de85dd01b6253c4c18d0b13de039c4eb825b001603f40668a19149200b40b38f5900be1d9c74340e781b6342c52f836f1eb1036e00580fd019a286420f8a05149212245bf854f01b63e344058b2520e23f5206dc5dd0352) (ReplayFast.packedGroup 6 0x3f44ef8425067e11f4619408f8efe3c32038c9b7013625f2035c36d0fe5012e1d4812480070be425881e7156a1bec0aa81068003025c00181430096000439189b88097000c0388097001603f420f800100d633bc1a0804b06c6416c59a87230cd101ae001809702863c32025c0970286000e00087230096000c0388097001603f4369841f0002138c002806b011e288411289df1882230c3fe8c6113e9023e0358003000a012c038801f012e002c07e86d3083e00042718475011e026405d8c65119e202c4f281b50e6a161205dc6d3083e138c52689e70622404439a8c96813302644fe88c313cd026623a800b01fa107c05d8eff1186262c4f289c1114a026205dc00b01fa107c4fd89c31152276c05d8d23131902ee23a809984a60262047c9b5136641b446789a880d71c9c000404b800600040258145000a1754844872713bd012e001800100961c8c03880050baa4224106404b800211d4001801f012e002c07e84e300960cfc3f68727060a1c8c83880050baa252484489e9018e18ac4c5404b80020514002906d0baa422439389da800701c400f800109c6000c02589a5136a26b43938baf016a0a3440987c900d6342c4c3825f113901ae04b800b01fa1b4c00f841f0006012c4d289ad175e202c0388fdf0e89012e001842f08f601c400f8097001603f4369841f0002138c04d905b0ffa201c577881f0fae1e043de8fb7097a1304393839f18aa02ec25f80cb182a32943288ab50232012c5d788890a0e023c4c48343040e01ac4e6859f1e15012e4e3804b051e0a542a58d9f114e2894336812c80d7002c07e841f175e22247da83351a0a01aa05dc097001603f4001800120b61ff440f801f085e1c9c62a8d0b0176125451040bb812e002c07e80030002416c3fe881f003e10bc27186d3083e01c423d8fb70a860a3a001c071003e025c00580fd0da6107c000842f0db625ec00180bb12f201e42a185e70e8a202c39187271ef6315411a82771752035400e8cf90a5902ee0018d0b20d1000e4b4889512e601c44bd896b085e11ec00f8097001603f4369841f0002138c36d8967097e02644bc80030a9625f401d84b300c602ea001c00b01fa107c4b5897b112a25a44b384bf013225e40c684270e8a1aec3b58c41186640443e0880b10321ff419f824d0a1612f46f4906100760f04001841b12fa1d840e281c3052d02662138543114605cc3a287690d76310480883450f42202c41c8abb0f7a1ff4189850b0d6e41840b840718002138c038814b003e0264038842f0296007c04b86db028a1d4c7bd414b968a025a0a2c7230001041e13c82ed05d207ac21840718c9636a404b81070b921b0c6b484a704f201c2083c0010e46001207cc5b70c41039e4d4809b12dd02360468b3c819b1e1413840c78e4e270205dc7231ef50266393828c812f0004028c70d005d000636d805100023d5201dc00b0295000602880990db600ec0008f528077002c07e841f085e0fa404c8097007502660288a45147e186401d8765085e026400b8a4101fa0fa42a18599083e031c4d88b690176265477f908d12ee301c5e840c780a23c3205dc5431c81026618e80fd083e10bc1f4803b0132007c4e58da9156102666e0803a80a300ec664842f00a2005c1f4801f007641b42178eaf1562272a03fc01f00f73abc03f4051885e0c741f48eaf003e00ec6d4807e807710bc2f48099085e00ec1f48cef018e10bc03d8a8b147e01444fc8d73143e007c05d85c91dba1fb2063c051013229143858a4b20f60be403d8a3f13f200ec13c8cef0d8a02ec2e8867d1aa2217a03dc099007609e4000802f1b4e2072028c099007609e40288da7007602640288001019901460288a1f085e35cc4fc86db147e2a2c05d807b020e19144198b3517de18445bf40bb885e005c52083e9018d01ee04c87a90075014601d84a71ab2026201dc9b1085e02ec01d85e900f500ee028802f013202ec4bb809b085e0f8c4fc841f1a6600ec3fe88070baa342c57787bd139633dc0b389410ade2b94764823a80a3026405d842f001603f420f803b00c6014425940bb92ee026c21783e301321d9405d80cd001603f41f48d330ffa201c3eb87bd182a0b1465289cb0a02012c55884c1052a14540758e8c819b188c52240bb885e107c2f480fc807700ec4bb89f9067218ca04cc42f0db6278c4d8809912ee0f8c5618b6704ce0a6c217800b01fa0fa420f8b28813302ec52289b113c627e42178b6b001603f420f80e7143e03e4066907115f2290404c899513960cfc40984ed0f9214f452140f9885e26c405d8a4516d6039c00583e913c60a6c4fc8a3f018e29043258a3f1362278c4ca826513f2311c52085c900e1039e073836f1481033605d8a450db603345b380e70659033605d8a45085e2dac07384b300c5031e50f801f119d02ee39289e28133007c438400191d227e413c80c70eca22e4217800b19de1b1407e83e91dea35cc1158a1f003e17545208bf9067e075c207880b101e1fb440a8abd060e0c34260873f1b22023407d838106da1e240004097965a007c03fc0f9139501e61f1896f12e225e4476897709ae40ca032c9d112d6270c40489ce80bb170c1af405b883e1932015c0cd00b6019403c807f137a017450c802b14aa234446189831b8228ac5248f2f0796275a03fc9bd00f2)) (q (ReplayFast.packedGroup 6 0x36e0e5829300da344c54d83010269035e24f8055026e05c42fc85f7194201b4149815d00b22a446418cb101ae05940ac844d069a0d6c70180db02dd059624f82fd08d2131c28f40d7893e112466182fd01ae380a0aec0531aba084a02ac15d039607340368055093e05940b8805912320bf41c5816f0a9905c61ed82dc82cb17fc54083ad12320162064c52b0281015602a81370dfe15f202ac15d05220a1c036813702d2034c0e681cb002e32ac60a802b005e306c00f852b02ee11cc25484ad018203240488445014a01540858141000e0ecc2ff8159066a0d6425888e51a462e2c0b889ad144628844c882250361032609b815d039605a4036828702ee12b40608c150a560a440e68165089e03242ff83ad0766016481e80a6819304dc0b2844f02ba072c0b4806d050e05dc25680c1095211cc60a852b195600ac00f8c1b005e0a4406981cd002e18242fd83db02b2016419a810f0282001c1ac84b12006348c5c58171135a288c5108973132206340b980c882e310946198fdf08b61c345204165826e05740e5816900da0a1c0bb84ad095211cc60a852b195600ac00f802f0522034c0e68017063e110448482ff05fa2a0402c8d23022e06640a98595000e101435382e7049e05fc212816502e2204c3e4824b0e1a30fa0bfc70d143d05de655817f063e2424540817700b2112c08786c30d4a0baa0bfc44912420f6c219417799560c7c4848a8100b22a6435286c282e302d423c416b884a3ff422e4169839a072c0798c73000e0a4473f415d82ba0ed4036415d82d2057409b806d0c0e0bfc22484ad155505a609b8d5d02d6180454884fc82bb05a40ae816b87b60f34301415d826e05a46ae815c82d3112c22784a907c213120aec05900da30d427b890909fa113a09bcb6f051605740b486070c0a04dc7a9416980da05741d98b6702cf0b3416580a682bb01b4162802f195600ac03283b30516181c337870d206d055624f8e62829f00ac04183ab03ba29342d289968297112413f844e828f3c943cc8a3f14821a3450f8599075e25120a2c02f14e503f60b38df881972d0c0658b5a80d701ac1d340d381fa28e451780d30e5a2782096cebf0a29036675f8b8f1815034e06c80d281eb177c0e440d381fa28e451780d3147603d409287131479049615382c50e021bfc55a8d9f0d463042083c2c5160a329207aca2f01fa28e43948a3681db0a9c1628ca50dfe106455a40e597be0a9c65582c50a721bac5a884f309ea03d206ec93920f61d2a06cca2f01fa28e43898729146e008c51e40d381fa1952011c0231d7a1452011cec100450196160888c804b0004015401980da1714194801900ca15bc1a780250356102a032c92500321714194856f17422c6c20586a11a1d00e610781ce804b0ca42e28ba105621fec1f883d4803317141614017820e275c00b801913b2272c092817f0e46274c39a857a803300640724017802e276401c89d700331c344e54017824a005c44c89c2802f00e44eb89cb0016272426c80250aaa04942178065139e005c4c4812d12d6228401885ab092e03742ea86c516a6093c4e386b5158a0cfc632880b101e20543f584bd067638140ae85ab00620cfc24b8c65101e1fac1bd833b10261e0455e854b01b2080c0c383a5003214fc06940dd9e0a275a01cc12500ca273c0968017007226244b5808313a6272c07689c3028a002c4e4828301ba271a076c08301d905164e58083028901964e5814b13a6020c2e489d700021c340a389c513b215ec33980648297272c38b89d91cb2275c1f7817e828f272c0bf870d0b462762032c08313ae00044e285c9002e2bdc3838d6d093e133200bc01716be05fa00bc9cb002e275c0bf8d230e46274a00bc0171a9e019443d86b480cb005c6a78ac502fe005c6a789c70106274c096827719560f94032401782fe2714096896b0002272c246801708d6275c04189c9083e273c13b8d0b0d8e1b144e685e7028e270c25985930682199a0a3c5e3028b3d244e9412d824a35940bf4125938a00044eb81078106272c4e9871702fe0fbc4ec40e593ae020c4e987171395035616280c68197170404240c79f2e0054043823d01c9021e7e6800b002a3e5c523842d0286142453b80cb05660b3416580070176002c51c8a650db2275450b841f13da09740438b4307ea0ffc0638e070e8a40443e08523048e060c5fb40bb82860352043ca5d1452285c20f872f119a1b642a580bb070a368c619882305b60ad415b8819067e0d142a0826b010e388a065c0151f9a2d6c0a18a770a12002c2168a470dfe1c0455a81191376297437f866d14ca152c0058a390db228a450b841f13da275412e80cb1b4630cc16a82b510320d1456382711c921e1404640d58c4e19b40f386fc81972d6c52e8d0313aa285c46687010dfe39dc27d866d145229942a58384818f19cc2e08d7c8177285c20f81b481330b44041820d14bd023e3428514810f0e8426d84bc80c709d468e405f8002277402f8d431e19017e5b5800113ba017c24f89df003e12b44ed8f0d13ce278c00580fd0da610946328099101627942ea86c504fa021c6d689e880bf276c786800113ba279c4f1808f13162dac005806301fa27940b9805f028e20ac40f8c650286277a02fc6c7049e018c4f289e70cda1bfc159805f138102664f385430016) (q (ReplayFast.packedGroup 6 0x152013c05702e22a9a007c0350c12003c01383e11179003e00780350c12000c29386eb0055003e01a8609004e000c007852700562d64666400f806a182400785c30ad607bc0be4035801e009c597802700061e6400b803501061724015803d005e15f4386820515ee010c5a9803b148628fc4bb8a1f08e6034c2a2805d816a05aa021c02701e619dc2e4800f1a86010c358908107e60bba021c02701e61724007822d046606640538c7307f22b2201ec75300b900d60078027129a00d424f8b4502de3e2c7aa86e71ca20d740324035801e009c5658bb100061e6435e80d3006a051401e83d9005600fc39180a8807f00fc4dc403d81a6406c01f803d015100fe5318a2714a21b2c4ce403d8e5e310c812898b1ee6277a01ac00f004e2b2c5d880030f321bcc7c58f551f3e0acc57e87170151003e5af800f006a01745b340359ea6003e43d8083004e353c55483dd0ba21f543618473006a00ec29b8857072e406c0138aa90d7a005c00786f31a9e1744001887b01a6020c0ce85750f32143c05a8ca302d6204c3c087c9008601b4124820104962ad41788163023206543cd879d06f21f3c0498661057d00ee280803e806b034c0018799002e290c51f8a1f12ee151405a868d02d60acc28087011a91009e00b8035000200ac01d83ef168a215c28080270162192c3768295007a26c43e98a1e807b000401580830bd2034c26b828d20361cbc0524027807600d4000802b10ae14045a2863106620fbc00180830bd2034c20f87990332022422182ab1cf6023c0028da9176200f401380a909ae028c04880ab01c6038436080c101860cd461340c389ae1fb418880d6818326b451089911b7203e2055c4d70a02107c0558617027a36743cb816b135a288407c89908153251450f40a3883e135c21d88031576035c3648c42811f39ec13e80c301521b1436385cf071900ee01a80010056020c2f480030076023c7cf82a700ca110c2e184e8811f00d40008537005500ee01a80010056020c5af8f8a806b00d401d802b01063de2044c32d077101762e486731686335415d884b1c2e35a435883ff035a163a01dd067006b00d45a2805d010600ea02ec035168a014e68a802e806b00d40418753007700ac062802e806b2ba401a89ab0bd208ac4c7800314261e6450a889105ae283a01ac9f30bd208ac574898f0006284c3cc89ab00ba283c2a285b711222da450a8089010600aa001c035002e014c0158001011e2ba44c780c10006283c4d58351142a1cd482540038146005c06080530056000401a808f15d217a41a08735007608ac0018460818b1c3450640c1806a014c01580011422023c2b980a3806a014c050c02b0002412a047c0530056000401a906680a7014c60880a10afa1f7c051808f0e01028605084d5044502f64ee84d713c5028601a85e90456014c6088083002e3de47c5901b02b6088c37580b1052a2a3c1a380a1014b025405240a181424092052c0051a5502862a180a113be278c4c58475031a094c0b98b29080e11ba050c72f0eca21a44ca40539522088c084862d155a020c05085f90526086405180a500a601cc20184011f85014e2fc85f700da00d42f48693057a014a052c03501422a441118109155a17e414980a304320acc08780b10c6a18b4052867f00ca15f2052c5e91a9208ac069802f0dae194404180170d7a15f434987f904f20f7c5c386f9049e11ec1128fdf1106003c1c988d281471a0c0b340a1844600d405880a10afa1bfc37e828b07f6059a050c06d0dce0a2c03283b30c0d014e1ad8a8d06660c0a01ac06d006a04dc14880530c0a0bfc0508d5d1c01028601a829100a6181417f83ad071e052c5b784fc80a700d4148813700a635741ed8a911906015601584fd00163c8a029c03500a6113c224810504fd014e18f832300a62a44641805903da015422580a30149015601a8289026e12b408182eb1ea5014e02a803500a603bc1c88b6f0c9d00d602a813700da00d42fc85f7052607cc0238aad01420c7c19180591bee193c0c0811115c219c4351869f0896066c36281b70abd02862278449022209fa01ac06d006a02f4060844d089e2dbc05040c1863e04d402c40a189520e3c01580a100aa110427e83ad02b210041b2867d0cd63c8a05ec055006a02945b7821f0cda028e6b28f52806b04dc02a806d014200d408881130146042c14983c70dde03040e685fd018a0c6c1918445017a036c01540c5826e01540508159123210042548365000e19f40644035826e0154036803505fe17f46ae844e806b04dc02a806d014218141438035095203142a983210d060d941818441022e04cc38040c5814204dc02a8035095a03043028169050e3e84017852b02821bbc08b80c502a62f8a062c0c500550506220810f02b2050420080a6806b04dc02a806d0c0a05a402980a11232112c1b0831b16a2043c0158035017a036e2958141018b0e4479140bd8aa619b436386c30bd609dc7a940358056028406280c1027a00d405e40d78e5e279205ec6c7005e09e45f140a180aa035c050806d093e246417f82fd0a9a3e842368469072a0e2c05e84030a61028603680d701b601640aa8055063e0eb40508fa1014a001c05e87f1011e05ba06dc0d7093e036c22481358a5e01b206dc137093e035c06d82a90396015c0368a9b09f9) (ReplayFast.packedGroup 6 0x425b40cd800216e2064c0010a110316000813880df000403740c3800205b2060c0011c0d02fe0008876817b00040fa40bb80021262059c0010a45005600080148163000456e40ab8002368a054c0011f99029e0008f36814b000428840a380023e5a050c0011d6502760008f3a813300044cf40978002291a049c0011199023e0008a64811300044ea4083800229aa03cc00114e101a60008a0280bf0004514405d800229da02bc001097101560008a1680a700044dd405180022602027c00114b9010e0008a528083000453d403d8dfe04fc42f402f817600ba00dc03300563fbc2738fed003610942a1804f1b1100c62a385490819002e000800b01a628a42128509005629c46a284bc805700ac27f800b1e3100ae000802b183600c43368d92806b00046c94031805600c401a86ff183500d6000802b18360b141f640318056306c017c0010e6a3e5a015c00100163cda013c67b000d00962558c04802f04c4378400f825a0362002c33f084a30ca001c00b01a5000635e80170006003c0028027007a009401a802f00560004021869700a601045048a23144a26446a18d65031a0c5c12989f512e6125c018870d028a329460a8651156a3d0408c883f10822c343a687c905a6068c0d08ce703a901060298035008600bc015803d0002009400b800f00061e640208999131e350c6b2805513190106029803500860014017802b003e0004012803d001e000c3cc801704a6010452c8a111a8635944fe897b08fa00c402880b501a620dc26c8ca31016204c40a87810f92130425e80d11a220804091808d07460332020c03d002e094c021802f0056000401a800f000a000c3cc818d008217a411580d314263cf43a2862b0f8227cc46185888083014c01a8043007a00bc0158025002e003c00187991a863594020896f00ab01442314041806a010c6b28d43002e063401e825300a60014017802b003e009400780030902010424d811d13fe36b441b805180160142029c035008600bc0158001004a005c002800f0006287c5208a43141a26542a58d431aca27e40fe8976808700bc015803500a63c8a017c035004a00f4007800500061e64041887b07de1b9c12c80d3005e35241598a010df2220c41d80b3084a1c5c0674035804a005c01e8027000a003c00189e913ce017c4f1898b0056094c04189eb0a6a0acc3578482804b00f4013800f000a000c01a85e90456034c01281d913d2279c02f89e313ba02f40da802b051a20e40418eff0631009601a80b115d214e40124035807a009c00780350056017c69180531ea900d601a84a9095a009c002800f0006020c43d80d3008609dc29c8adf1821010e4ef81d913d2279c4f5896d13b610944044035802e009c007800500061e64021802b10f6034c60189df03b227a44f389e30a961b1c13d803512d9010e01e8027001e300c02f403d8086020c0158001001e0014001803d1a4626dc4da89ab0a96350c6b2824480a700140078003020d010e002800f000600f402181071ea9010e01e83ef1362120c4dc403d934e009e16880272036009c041875f0055009e168857d0016034c00780050006005c0138083013200ac000872720ce287c5218d43084a27e46d6833f0c56202c4ca8bad075e41a2013c2d10afa002c002800f00063d4c58e82b314021cbc0138f790faa051a013c2d10afa002c002800f00062c741598a010e5e22e450f8f53068e310c2a5828507be096400b825101a610bc013863b147e1f0441c8599037100ee04e81c6806b120402e4027800200ac002800b0006003c35782b315fa034c16887990f6e010a002c005010600ac0008035004e003c01d8a11131e283c2cf8005010600ac0a1802f000200d40078003002e00ec5098a11131e35e441c860f135500ee00280830056050c017870f001e00ec02f89a6807700146648027001e33bc0864005806a009c0078003002e096401d8053093e3d4c7868b55068e053c13e901b000a409406f803c80a700ec01a8027001e014c13e814c80a700ec7a9803b1ef200142f480d3007600d400780030f32005c20f80cf068e1cbc3bd403b804e00ec24f8053005600047ff40538bd2000c57d403b806a009c001803b10f633bc15386e708862f2c029403b806a009c00780170056000401d8a151422263c5078351135500ee01d8f5480a701b405f846d05fa39aa01dc027001e32946b281510a5201b405f834b08d900d66a7803515d227745068f7902861c6c0174035800200ac0588539001e0d1c000802b016214e404185e9001e000c0138f250f32005c0808c3b0dda0a5480d80d3083e21cc03c4027804e00d401d8ae902be009201dc0270076020c0a180a0807700d401d80270bd2034c00780030f320964029841f000200ac1ec86e7019e00bc15985050df2220c440880105c606d40e84053806a009c7ff802b07b2014a01ac035165a009c02a8083028600ac04b900c80ab17a4069800f00061e6400b82591182119402a8a1514c6267420f86e280ab3da420f80430ef500d6013815f006a00aa01dc03b094e01a401385e9001e000c3cc8017010633bc0028221001e020c00280030bd2034c3cc80438086107c7b440438e5e033a01ec98b0e5e265201dc02b004e33bc01ac00120cd009e24f806d06462c8448c817906e235fc2ea80270faa)))) (q (q (ReplayFast.packedGroup 6 0x27744f389e9083e1b642a588ab20221aec4c583050f7a176467f41138e5a272c00a8113027a030c0548f6309aa2e7414a8637005e04dc06b800302b6219435f85971486107c36c854b20221aec18287bd208a15b20adc015022604f40548003083e00bc0a6c1b5148504f60658a40822704b450640cb818602a406580148187031c05480c3005e0052061c0a9025a030c0af805c818702a4001813d0152000c0ae815b083e035c08980c30299057e0a1801482b704b40ad413d8db204f20aec0a9002a2d6c5a18b37010a3f1c2e68eca81874104061415b941a1cb44ee4159964a37a4592841f08720c2c72e847702af107c59288150876023472441158c5a1ba458581150c0217fc0f28ad100b1027e36c841f013d055620f84df20bd054e3048b9b0ab6156407b801082a32f244d9414f883e0c4c717414d818e27943968a3e825b32f400a412b884a2a0a08ecc3300bd044e6378864821728fc2d989f881e3290c3b28a411a7e2912070c5030a0a28b2069c5b3140d033e0958efa809325f4038826f0ffe10f2016c051009200b402940a19bb611a204ec0e1013a000c0a780d6813b027406b80cf01a6028407880788143027405086d301ae033c02480e101a6042c36d80a6821708d401780ff004e17642f285cd01820472050c0d701a6008c04e80d301ae033c11a824f0142323c03c40a183f61b6c05040e9822603a2032c2e100c903a6252803701d101960e58d1300ca04b46fb407589ca138415082110f9901ce085807300e903c612780f08273020403e409d813a095c09b89bf02671c4c4d840f1846a323a070c049013a033c06b80d300c6038412b8137044e26fa070c0d7019e0124069824f01c203c4099805481e3038402480d3029a00bc060809701ae033c03180790006136409c824f046a03c4034802b091211c20a6c0d7019e01240698063014d04e6070824f019e012406980d7046a03c409980b280c708d40314133846a03c40998063014d04ce001802f17be030401580230ea60476002804e81e300dc2f28f0303e206f2024c09d079e012402940d3814a034c07880d30072035a078c08300f21c8c04b40d3813a095c7bb81370e2226fa036c0f100da047406941078c8e055c15282e881c3027406b80e1020e04dc12b803516c20abc062410781c2029207dc4a51a19038606780d7046a18dc31c80e1014207ea070c24f058a31da013c2351dae3464013409d8112027407080cf01ae093c11a80fb13b20b1417340fb811203d638989ca81c3272c06b82a713ae1c7c04440b199f631da057c2af0391020604085e5046a085c2998675021501d62f2823500ea104c3fa8532813b02744e540ab82ae041c07a40638c7a2e6c59d8062813b029409b87291f21021e13680e080930954028404580ca0baa00ec01d027201e40588145018e00e615380c48027025c02a84d7083e013c049805f019202ac02e8049084e206462080051c921ff41b4843b002603ec022401d811e00e4027854b0162051400186d9010e010c04b8697018e0b440578055083e135c00e86db173a008c59d805f0192017402483bd084e001439883690762221a00ec0970162051400180af00aa135c20f80c7011e021c01c804f0a961b640218609013a175c09982351dae3464029867b003a001c46b828f00a104ce02185d700f2025c001805509ae107c027854b0db2182402980230092310437083050f6615b40678c8c813b023c0588145000602bc02a841f018e021c01c804f0a961b64021860900d202742f88133013216ac5a480888267176411a86b3020b34646bd409d80d2013c0118003012e017c005832b18c90016064806900be027400240af8162051400180c7015e1094011805e815f02c40a280c7010e010c04780390c12008c0018097009e152c36c805f0f261e54632814c809301748084039810e010c05881450c1200e42e08d99020a19cc2b48b1b00920fcc099404985ca1ab40d3817c807302c40a2813900f2021c02186090092171c0a580390b8e15a40a581c102a21bbc5a88bd307ae02bc02c8b371ab905463148ccc809302c40a2813900f2021c02180c71d32031459d83d7009104ce1bf8d7a81bf037c09983cd0775053e0a080a681631bcc30480b1014d053665a8068807707fc01d414b8b8e05ea09dc131024e0162058cc11018d021e2aa813b016210bc3048c11010d051e15387511aa61bc433a8416824710bc04b80bb09122e8c034411f8246047c00341418dd61ba40938b3a8277155409d80b100aa2f7c063413f8286017209ec9e90e5a290a09dc08f0106182c02140098012285209cc08f0c1a020a09bc137134e1e3c02941379362014c3d68137024a26f209bc9b10e3e014a018c6b9006102be34380ae824b008c0924135897613e2069c4d101a504ce26780d2826313c4069412d8992034a078c0f101a5049e27780d282471484069411f8a3a034a08ec3b701a5045e1308126822311ec3ac410d916601e2057c075015d042e2e9813a808f011c08f41098db2197a083c5df20c904163398bea817f00bc05f41039136025a080cfed011103e6273804e81e73fbc02f40ef8b76025a071cd39028903866a5809881bf134c06940db996a0ca425589190c8d00060008df281ab000406a40878002021a063c001018d035e000825c819f) (q (ReplayFast.packedGroup 6 0x18245cd80f7001a29a4525814511aa26fc52b8a1b130a2984137809b0b3641044328b8916f610fc30980750481003601c8143000e000400780110c7e005411a85e5173e2cec006813b0dd9004600a82350bca2e7c59d807d0d2a1bc410582191895003601c8001001e0da405d801119d6001c20f86d71e4a067404e802902a2003451f803f12f100362cd8a41139e00344bd4029813a107c36b8f251505004601c8001001e050c008400f802a08d42f28b9f094100060038039028600540008145137e295c5038a1b0a4a261453080291dde124c456854310ca108c26a8048800302ec0038015001e00c40008ae9026601dc0038029013a1afc4328b89164a3c9400a8039028218240a980590daa36ca000cf250126010c029806900aa02cc00e808f00a2013c000859d1a2e193436a809b162e20ac419842308420cf45778843166a30bc2fa85f3177e05841e1806a8063003c003801500623c94021805300d2015400e8051009e167402d403195d200a405d809d0d7e219436b841f0e8a3f7c01b8543006101265c481530611003e01c87750029001e00a803917be00e42e68015046a003c0a48355173e2cec02386770d621a3c2098006808f04bc6cf806e8023014c0a280550182025c02886d7007d003604d87930d760a3c59a8b810f7a1384272843d19ee05d4008800d015a0342007c01515d201b400a803900e20cbc00a8041001e015c030841f009226fc52b8a0714d2276402386d91661018602080608093012403bc713147d012620f804702661b5c04e80f5083e2cc4024406d802a00e40208053018201b4038c063028d01b600a800f028a00e4020808f0daa025c02a805700a200fc0304065828218fc5cd813b177101862e6857f0142047c1ad806f1cae037a022c015054e0112024c0e70aad011e4b0854513fe16cc18880488083005433586270ea100e600480150072029201fc41f09ae0a3a004c0a500061bcc09b80090faa00fc023808700ca00cc6e580411192267452d8a2713a622ac08b8a630ca20452020c0a5026e002401f8047010e0194019806110c6207c4358abd10ca1f543798dcb0082000a032c0a5026e011c043803f002a00243ea800301ba01944ce8a4514b62854531848b083e22aa032c015014a0374023803f00121f540018729139626545208765141a290c20f87be808f00fc052801500123a6426a87d5026e000c37980470066372c03289d3148a296c5138a15012a3a044bf807700da298c36c854b1866404419a81211e4d01b600a87d507a2045419082d9036603fa032c0a500121f5437980471b9600cc04e803f026e000c030886510d6218c55e881f00831ca45bd89cb117229043b28a1f058e01042088b0b00ca27e2023c0a5002a002404e803f1d3213543ea8137000603740368047148a298c52d8a150db2152c20f8793051e1d1459a897f10ca10ec13a86bf0122132c05580fa80db005474c87d508e602ec1978275015603a46864047813a00fc02380618d7e1ca40814047802a029400480dd007e1f540018047083e3382023c8650e5201060a68a40807f0294004803f002a036428087d50de6003c6e580331d7e3a6426a813700060274020885f0232011c4648a63144e2854030880b10ca116435f83350b2e309a030c6d900c1011e00a80a5001e010404e8033008e1afc39480ee808f02940018137002a00243ea8e9909aa003c3798dcb01b2140401f872910c6207c4328033139622e43b28a43143e283458c85510172032a020c015014a036428080090faa003c74c84d5026e171c04283c5008e09d403d872913a6289c4bf8e81142900fe33e8114806328fc507803112f100de5208a1112f600c626b8bf08013029409b8037010e000c004806d006229444ce8a4514c600f405b8a14807b122c04f4009814a04dc01b8087002a000c0078033007a00fc30482b903c200243948a51133a027c531403f819a010453186d9007d01060438070807b005406c8ebf0cfa00f201bc0a5000600c404e80370082294452d854300da298c36c8a45017a2854245841f150502f60528037016f039400a406d81e2029201bc0a50062274c528809d002a000c00780d900da291401980b7144e298c21286d90a8a1d14619816b10ca0cd405a86bf12fe165c05e803700ee077a018c0c3018e1ca401840f1802a03b607680dd927241ec28a8c0a8063010404e80a5002a04dc0018a3f139628345208765083e150c0188b310e8a31043b5845101ba20e441588470572290c559819312b218bc08480f10e9e337417987e10f56071a063c0c3013a029400a813700061bcc0078dcb0e5200c2036c573002900c60198a3f139622e4506876500da287c2d685ed0061030e052801501ca02740528015001e000c65580718e5201b60198a3f1486287c3b285ad0a8a04aa032c015052a2cec11f832701f9018658c85510195016652789ff00e236ba025c04b002a04c40938a9100b2072c032404b802a0a9c036851a80631afc431881f017221945928155029e2a4c40a8b7b17121d140308547006205d430e82430d6e158421b836d02b21e1c3f9850d009502a620f8d08802b02a400a80c3025a04fa061c0c3018d035e83185f481972c940ab8de908ed030e06180a9026e000c09680d7019600540178b9d1ec618dc14a84d50226) (ReplayFast.packedGroup 5 0x2402e805300020264044808f014a40b4091804e8013001c0048011802a0a9c09280c48013002400680a48013001c02a80150012000c20f80ed0006001c02180530002026400a808f0db22244092808280130054004800f8eea0292004c007028a02940038043011e030400e80970022022402a805300020264816804f0daa05cc26b841f005a141440290110f2601a41858b350f2a204421d84bd09820e8c5d1805f023a142c18a808d0f161f8a003c009000e003631b800c800f002400a8bdf001200440048015024a001c0078033002a027400082d10db603840108a57145a23544df89a301c6286c1be817309ae21944318d671fea2e245bd881f0626386c188808b02523a5408d400f8012005c00780bb17460cba007c017000e00240a1809d0002008452b89a31436003c1be84d7083e14ec43285251d8d005e00380090286005c389836a802f02740048143000e005c2f6800119761a5c36d86bf10ca2e245928b7b06ee008452b89bf1346286c5308155029e0d24640839880431c4c003401780021c4c007ca5714d2268c01e8a1a800f002400a809d000228fc4ca87651362283400387751485001e20f81730b6a151421a809e8003005401c80010c6e176475b823500422e7c5fd4001800e005401c8001001e0494516400f807200540928001002e00cc04e8039000e00a40078425002a295c5258a6901c21b642a287930e8a1e5443290770d7e018c09c80d2802f00e40038015024a0512007c01500022f7c01780bf0c4e286c4df8a571496298426b80e10222233c09c8a06800f003c389801500722f7c5748001005202a436b8007147e290c2a28039136228fc04e800f000200cc00a87450aae219456186bf00c609d400b810a8053004401c4007802a00e45ef80410c4e003c11a804b15d20c2400385e5173e346409a810f0089005e00a82350bca2e7c09c8b3b002d00460328014801f005401c8775008603040088029009e0224000805f00aa00e400a8093012e032400786510ea2018c02883cb00a5003e0008029009e00e400a8775011e0074007806300e6051a014c001007200543ba808f003a19746088063001d004665e8038801f0224029809d0daa017c02880b500aa11ec04d841d0e8a1aec77080d710161ef406783eb009a09040e9803a8003005401c82350286000431b85d907a23adc0108139001e0042010c6370209003e01c80010bb218dc00a8eb7046a346433180210cee052c6bd80af008d000601c801517be005401c800100c600366088014800f1b5c3898a3f136229044fc89cb0a862cc2000c0070072050c00a82d10db602ec000800f0022))) (q (ReplayFast.packedGroup 4 0x1c0078003005e004400d80290016009c00f8062801701542a5800b0e3e287c02d89f8804f0b142ec823504ea03fc0838026805300a402a800f000600bc008801b003f152c019871f00a6015c00f8977016a0192014c0db000d006e38f8a42801716a42d3898c800f006c007802101aa00bc060808f003a025c01f800309b2050c02f8425009601240148849102221d4005802b01d60a5414986ff037e19440164005800e0012009c0070025002e003877c800300040054065800e05aa031c00109cd018600082a280bb000458f405b800e10aa02cc0010219015e000810080ab000407c4053800203ca026c0070709012e00387688093001c3c94047800e1daa022c0071865010e00088d080830004533403f800201e201ec001130500ee0008a188073000452f40378002292201ac001140900c60008a2a805b001c2fa402b800e1b92011c0011341006e0008035001e04dc01580010146000c011801a8057000400780350ea6028a014c00701823102010c0010069005e00080a2802b19cc033400980122192008c023001f0004053400d8002275a004c745000f00ac000c0070022000465e80a48003001c00880a5001a002402e800700aa014c0008099002a010c00780030286037420f80831e12023a007c015001e001c0a2804300aa) (q (ReplayFast.packedGroup 3 0x2242aa804f0a9606d400280471016175c40c887919460004015805107420a740128012801300440078137005e000c0038033001202a4005803100760034020803709ae140c740803d002a1d4c01c40158062140c00680430a9622ac022804d0046017415985d9046a09d404080b08017003c3a9800f000600bc008801b0012002c02a80a900661c7c45589948017001c0078003004e2ba426e871f00fd00260088033001e000c003800b006200dc2128503001200e400c801500c200d401187950b7e21b435f4009801e000c0088031084a00bc02080070a9606d400480450f821afc02e857901b60162005c00f0ea6) (ReplayFast.packedGroup 1 0x21013a005c0078137000e00440048753000600fc04b84d900be1094017801d011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2273922 : (runProg 6 (evenMask 217) (s2273922,get4 s2273922 0) p2273922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h58 h59 h64 h89 h93 h112
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2273922 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1127 7),Z4109,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z2003 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3882,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u93 (R u89 Z1455 89) 93),Z2230,Z2845⟩,⟨⟨(R u6 Z651 6),Z3962,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u65 Z1679 65),Z2382,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z4029,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1827,(R Z2618 u59 59),Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1176,Z4125,Z1176,Z1176⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨Z443,(R Z3909 u91 91),Z443,Z443⟩,(R Z1505 u29 29),Z2253,Z2888⟩,⟨⟨(R u7 Z697 7),Z3978,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1725,Z2421,(R u64 Z3277 64)⟩,⟨⟨Z975,Z4046,Z975,Z975⟩,Z1860,Z2652,Z3509⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3792,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4141 u112 112),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2154,Z2796⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3927,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,(R u93 Z1562 93),Z2299,Z3098⟩,⟨⟨Z735,Z3996,Z735,Z735⟩,Z1757,Z2457,Z3327⟩,⟨⟨Z1005,(R Z4064 u91 91),Z1005,Z1005⟩,(R u6 Z1912 6),Z2674,Z3574⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3854,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1384,Z4157,Z1384,Z1384⟩,(R Z2195 u59 59),Z2819⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,Z1621,Z2340,(R u64 Z3173 64)⟩,⟨⟨(R u1 Z804 1),Z4012,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1795,(R Z2567 u58 58),Z3380⟩,⟨⟨(R u70 Z1086 70),Z4093,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1962 7),Z2690,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3716,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u71 Z1142 71),Z4113,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2016,Z2753⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3896,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u93 (R u89 Z1460 89) 93),Z2234,Z2850⟩,⟨⟨(R u70 Z668 70),Z3966,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1696,Z2388,(R u64 Z3265 64)⟩,⟨⟨Z903,(R Z4033 u91 91),Z903,Z903⟩,Z1834,Z2639,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,Z4129,Z1193,Z1193⟩,(R u57 Z2080 57),Z2782⟩,⟨⟨(R Z473 u90 90),Z3915,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u93 Z1516 93),Z2263,(R Z2906 u128 128)⟩,⟨⟨(R u7 Z704 7),Z3982,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1733,Z2427,(R u64 Z3281 64)⟩,⟨⟨Z979,(R Z4051 u90 90),Z979,Z979⟩,(R Z1875 u5 5),Z2656,Z3515⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3806,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4145 u112 112),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R (R Z2164 u105 105) u122 122),Z2802⟩,⟨⟨Z529,Z3931,Z529,Z529⟩,Z1570,Z2311,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z751,(R Z4000 u112 112),Z751,Z751⟩,Z1769,(R u57 Z2497 57),Z3335⟩,⟨⟨(R u93 Z1032 93),(R Z4068 u91 91),(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R u70 Z1935 70),Z2678,Z3579⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3861,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1388,Z4161,Z1388,Z1388⟩,(R (R Z2217 u105 105) u123 123),Z2824⟩,⟨⟨Z579,(R Z3948 u90 90),Z579,Z579⟩,(R Z1636 u128 128),Z2360,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z847,(R Z4016 u90 90),Z847,Z847⟩,Z1799,(R (R Z2588 u113 113) u122 122),Z3386⟩,⟨⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1974 7),Z2695,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3722,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1150 71),Z4117,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2035,Z2759⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,(R u93 (R u89 Z1471 89) 93),Z2238,Z2856⟩,⟨⟨(R u70 Z676 70),Z3970,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1707,Z2395,(R u64 Z3269 64)⟩,⟨⟨Z913,Z4038,Z913,Z913⟩,Z1840,(R (R Z2644 u113 113) u123 123),Z3472⟩⟩,⟨⟨⟨Z161,Z3780,Z161,Z161⟩,⟨Z1202,Z4133,Z1202,Z1202⟩,Z2121,Z2786⟩,⟨⟨Z480,Z3919,Z480,Z480⟩,(R Z1533 u90 90),(R Z2270 u112 112),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z720 71),(R Z3986 u91 91),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1744,(R Z2432 u112 112),(R u64 Z3286 64)⟩,⟨⟨Z988,(R (R Z4055 u90 90) u112 112),Z988,Z988⟩,Z1889,Z2660,Z3550⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3830,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1376,Z4149,Z1376,Z1376⟩,Z2170,Z2806⟩,⟨⟨Z551,Z3935,Z551,Z551⟩,Z1587,(R (R Z2327 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨⟨Z763,Z4004,Z763,Z763⟩,Z1777,(R u57 Z2505 57),Z3351⟩,⟨⟨(R u6 Z1063 6),(R Z4072 u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1944 70),Z2682,Z3610⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3866,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1392,Z4165,Z1392,Z1392⟩,(R (R Z2222 u105 105) u123 123),Z2836⟩,⟨⟨(R u93 Z616 93),Z3954,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1640,Z2365,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z858,Z4021,Z858,Z858⟩,Z1815,(R (R Z2592 u113 113) u122 122),Z3413⟩,⟨⟨(R u70 Z1102 70),Z4101,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1988 71),Z2703,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3737,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1156 71),Z4121,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z2061 u112 112),Z2764⟩,⟨⟨Z434,Z3905,Z434,Z434⟩,Z1493,Z2242,(R u64 Z2867 64)⟩,⟨⟨Z686,Z3974,Z686,Z686⟩,Z1720,Z2401,(R u64 Z3273 64)⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4042,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1849,Z2648,Z3491⟩⟩,⟨⟨⟨Z188,Z3786,Z188,Z188⟩,⟨Z1212,Z4137,Z1212,Z1212⟩,(R Z2138 u58 58),Z2791⟩,⟨⟨Z493,(R Z3923 u112 112),Z493,Z493⟩,Z1541,(R Z2275 u112 112),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z727 71),Z3992,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1749,(R u64 Z2449 64),Z3320⟩,⟨⟨Z1001,(R Z4059 u90 90),Z1001,Z1001⟩,(R Z1900 u69 69),Z2664,Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3837,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1380,Z4153,Z1380,Z1380⟩,(R Z2191 u59 59),Z2812⟩,⟨⟨Z563,Z3940,Z563,Z563⟩,(R u64 Z1596 64),Z2332,(R u57 Z3122 57)⟩,⟨⟨(R Z787 u112 112),Z4008,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1784,(R Z2562 u58 58),Z3372⟩,⟨⟨(R u6 Z1073 6),(R Z4076 u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1950 70),Z2686,Z3632⟩⟩,⟨⟨⟨Z315,Z3876,Z315,Z315⟩,Z1420,Z2226,Z2840⟩,⟨⟨(R u6 Z635 6),Z3958,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u1 Z1653 1),(R Z2377 u112 112),(R Z3237 u59 59)⟩,⟨⟨Z868,Z4025,Z868,Z868⟩,Z1823,Z2604,Z3433⟩,⟨⟨(R u7 Z1116 7),(R Z4105 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z1997 71),Z2730,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z1129 7),Z4110,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3883,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u93 Z1456 93),Z2231,Z2846⟩,⟨⟨(R u70 Z661 70),(R Z3963 u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1687 u105 105) u113 113),Z2383,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z898,Z4030,Z898,Z898⟩,Z1828,(R Z2619 u59 59),Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1181,Z4126,Z1181,Z1181⟩,(R u57 Z2074 57),Z2777⟩,⟨⟨Z460,(R Z3910 u91 91),Z460,Z460⟩,(R u93 Z1509 93),Z2257,Z2889⟩,⟨⟨(R u7 Z700 7),Z3979,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1727,Z2422,(R u64 Z3278 64)⟩,⟨⟨Z976,Z4047,Z976,Z976⟩,Z1866,Z2653,Z3510⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3801,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4142 u112 112),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2156,Z2797⟩,⟨⟨(R Z525 u91 91),Z3928,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u93 Z1563 93),Z2301,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z739,Z3997,Z739,Z739⟩,Z1760,(R u57 Z2490 57),Z3328⟩,⟨⟨Z1011,(R Z4065 u91 91),Z1011,Z1011⟩,(R u6 Z1914 6),Z2675,Z3575⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3858,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1385,Z4158,Z1385,Z1385⟩,(R Z2196 u59 59),Z2820⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,Z1624,Z2341,Z3178⟩,⟨⟨(R u1 Z808 1),Z4013,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1796,Z2579,Z3382⟩,⟨⟨(R u70 Z1089 70),(R Z4094 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1965 7),Z2691,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u71 Z1144 71),Z4114,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2017,Z2754⟩,⟨⟨(R u1 Z370 1),Z3897,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u93 (R u89 Z1465 89) 93),Z2235,Z2853⟩,⟨⟨(R u70 Z670 70),Z3967,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1701,Z2389,(R u64 Z3266 64)⟩,⟨⟨Z905,Z4035,Z905,Z905⟩,Z1836,(R (R Z2641 u113 113) u123 123),Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1194,Z4130,Z1194,Z1194⟩,(R u57 Z2081 57),Z2783⟩,⟨⟨Z474,Z3916,Z474,Z474⟩,(R u93 Z1517 93),Z2264,(R Z2907 u128 128)⟩,⟨⟨(R u7 Z706 7),(R Z3983 u90 90),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1736,(R Z2429 u112 112),(R u64 Z3282 64)⟩,⟨⟨Z980,(R Z4052 u90 90),Z980,Z980⟩,Z1883,Z2657,Z3519⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3817,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4146 u112 112),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R (R Z2166 u105 105) u122 122),Z2803⟩,⟨⟨Z533,Z3932,Z533,Z533⟩,(R u93 Z1575 93),Z2317,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z752,Z4001,Z752,Z752⟩,Z1773,(R u57 Z2499 57),Z3337⟩,⟨⟨(R u93 Z1039 93),(R (R Z4069 u91 91) u112 112),(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R u70 Z1938 70),Z2679,Z3598⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3862,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1389,Z4162,Z1389,Z1389⟩,(R (R Z2219 u105 105) u123 123),Z2833⟩,⟨⟨Z580,(R Z3949 u91 91),Z580,Z580⟩,(R Z1637 u128 128),Z2361,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z849,(R Z4017 u91 91),Z849,Z849⟩,Z1803,(R (R Z2589 u113 113) u122 122),Z3388⟩,⟨⟨(R u70 Z1097 70),Z4098,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1976 7),Z2696,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3724,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1152 71),Z4118,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2043,Z2760⟩,⟨⟨Z424,Z3902,Z424,Z424⟩,(R (R u93 Z1478 93) u125 125),Z2239,Z2857⟩,⟨⟨(R u70 Z677 70),Z3971,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1710,Z2396,(R u64 Z3270 64)⟩,⟨⟨Z916,Z4039,Z916,Z916⟩,Z1846,(R Z2645 u123 123),Z3481⟩⟩,⟨⟨⟨Z163,Z3782,Z163,Z163⟩,⟨Z1204,Z4134,Z1204,Z1204⟩,Z2126,Z2787⟩,⟨⟨Z481,Z3920,Z481,Z481⟩,Z1534,(R Z2271 u112 112),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z721 71),Z3989,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1745,(R Z2433 u112 112),Z3317⟩,⟨⟨Z990,(R Z4056 u90 90),Z990,Z990⟩,Z1890,Z2661,Z3563⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3831,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1377,Z4150,Z1377,Z1377⟩,Z2179,Z2807⟩,⟨⟨Z552,Z3936,Z552,Z552⟩,Z1589,(R (R Z2328 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨⟨Z768,Z4005,Z768,Z768⟩,Z1778,(R u57 Z2506 57),Z3352⟩,⟨⟨(R u6 Z1065 6),(R Z4073 u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1946 70),Z2683,Z3611⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3868,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1395,Z4166,Z1395,Z1395⟩,Z2223,Z2837⟩,⟨⟨(R u93 Z622 93),Z3955,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u1 Z1644 1),Z2372,Z3211⟩,⟨⟨Z860,Z4022,Z860,Z860⟩,Z1818,(R Z2593 u122 122),Z3417⟩,⟨⟨(R u70 Z1103 70),Z4102,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1991 71),Z2721,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3739,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,Z4122,Z1163,Z1163⟩,(R Z2063 u112 112),Z2765⟩,⟨⟨Z437,Z3906,Z437,Z437⟩,Z1494,Z2243,(R u64 Z2868 64)⟩,⟨⟨(R u7 Z691 7),Z3975,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1721,Z2406,(R u64 Z3274 64)⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z4043,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1850,Z2649,Z3500⟩⟩,⟨⟨⟨Z189,Z3787,Z189,Z189⟩,⟨Z1214,Z4138,Z1214,Z1214⟩,(R Z2140 u58 58),Z2792⟩,⟨⟨Z496,(R Z3924 u112 112),Z496,Z496⟩,Z1552,Z2276,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3993,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1751,Z2450,Z3321⟩,⟨⟨Z1002,(R Z4060 u90 90),Z1002,Z1002⟩,(R Z1901 u69 69),Z2665,Z3569⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3839,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1381,Z4154,Z1381,Z1381⟩,Z2192,Z2813⟩,⟨⟨Z566,Z3941,Z566,Z566⟩,(R u64 Z1597 64),Z2334,Z3158⟩,⟨⟨(R Z789 u112 112),Z4009,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1786,(R Z2563 u58 58),Z3373⟩,⟨⟨(R u6 Z1074 6),Z4090,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1951 70),Z2687,Z3633⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3877,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1421,Z2227,Z2841⟩,⟨⟨(R u6 Z638 6),Z3959,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u1 Z1659 1),(R Z2378 u112 112),Z3257⟩,⟨⟨Z884,Z4026,Z884,Z884⟩,Z1824,(R Z2615 u59 59),Z3434⟩,⟨⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z1999 71),Z2736,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1130 7),Z4111,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2005,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3885,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u93 Z1457 93),Z2232,Z2847⟩,⟨⟨(R u70 Z664 70),(R Z3964 u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1693,Z2385,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z900,Z4031,Z900,Z900⟩,Z1830,(R Z2620 u59 59),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1187,Z4127,Z1187,Z1187⟩,(R u57 Z2076 57),Z2780⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3913,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R u93 Z1510 93),Z2258,Z2898⟩,⟨⟨(R u7 Z701 7),Z3980,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1730,Z2424,(R u64 Z3279 64)⟩,⟨⟨Z977,(R (R Z4048 u90 90) u91 91),Z977,Z977⟩,Z1869,Z2654,Z3512⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3803,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1339,(R Z4143 u112 112),Z1339,Z1339⟩,Z2158,Z2800⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3929,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,(R u93 Z1564 93),Z2304,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z746,Z3998,Z746,Z746⟩,Z1763,(R u57 Z2493 57),Z3331⟩,⟨⟨Z1017,(R Z4066 u91 91),Z1017,Z1017⟩,(R u6 Z1918 6),Z2676,Z3577⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3859,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1386,Z4159,Z1386,Z1386⟩,Z2201,Z2821⟩,⟨⟨Z577,Z3946,Z577,Z577⟩,Z1634,Z2342,(R Z3183 u58 58)⟩,⟨⟨(R Z814 u25 25),Z4014,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1797,Z2583,Z3384⟩,⟨⟨(R u70 Z1091 70),Z4095,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1971 7),Z2692,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3719,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1146 71),(R Z4115 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2028,Z2755⟩,⟨⟨(R u1 Z373 1),Z3898,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u93 (R u89 Z1466 89) 93),Z2236,Z2854⟩,⟨⟨(R u70 Z673 70),Z3968,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1704,Z2393,(R u64 Z3267 64)⟩,⟨⟨Z907,Z4036,Z907,Z907⟩,Z1837,(R (R Z2642 u113 113) u123 123),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1198,Z4131,Z1198,Z1198⟩,(R u57 Z2083 57),Z2784⟩,⟨⟨Z477,Z3917,Z477,Z477⟩,Z1522,Z2265,Z2908⟩,⟨⟨(R u71 Z714 71),(R Z3984 u90 90),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1741,(R Z2430 u112 112),(R u64 Z3283 64)⟩,⟨⟨Z982,(R Z4053 u90 90),Z982,Z982⟩,Z1884,Z2658,Z3545⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3823,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1347 u59 59),Z4147,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R (R Z2167 u105 105) u122 122),Z2804⟩,⟨⟨Z537,Z3933,Z537,Z537⟩,(R u93 Z1576 93),(R (R Z2323 u105 105) u125 125),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z758,Z4002,Z758,Z758⟩,Z1774,(R u57 Z2502 57),Z3339⟩,⟨⟨(R u93 Z1045 93),(R Z4070 u91 91),(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u70 Z1940 70),Z2680,Z3602⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3863,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1390,Z4163,Z1390,Z1390⟩,(R (R Z2220 u105 105) u123 123),Z2834⟩,⟨⟨(R (R Z601 u5 5) u29 29),(R Z3950 u91 91),(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R Z1638 u128 128),Z2362,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z854,Z4019,Z854,Z854⟩,Z1812,(R Z2590 u113 113),Z3390⟩,⟨⟨(R u70 Z1099 70),Z4099,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1977 7),Z2700,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3733,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1153 71),Z4119,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2049,Z2761⟩,⟨⟨Z431,Z3903,Z431,Z431⟩,Z1481,Z2240,Z2858⟩,⟨⟨(R u70 Z679 70),Z3972,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1716,Z2398,(R u64 Z3271 64)⟩,⟨⟨Z921,(R Z4040 u112 112),Z921,Z921⟩,Z1847,(R (R Z2646 u113 113) u123 123),Z3486⟩⟩,⟨⟨⟨Z164,Z3783,Z164,Z164⟩,⟨Z1207,Z4135,Z1207,Z1207⟩,Z2132,Z2788⟩,⟨⟨Z484,Z3921,Z484,Z484⟩,Z1539,(R Z2272 u112 112),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z723 71),Z3990,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1746,(R u64 Z2438 64),Z3318⟩,⟨⟨Z998,(R Z4057 u90 90),Z998,Z998⟩,Z1892,Z2662,Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3833,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1378,Z4151,Z1378,Z1378⟩,Z2185,Z2808⟩,⟨⟨Z553,Z3937,Z553,Z553⟩,(R u64 Z1591 64),Z2329,(R u57 Z3116 57)⟩,⟨⟨Z771,Z4006,Z771,Z771⟩,Z1780,Z2541,Z3353⟩,⟨⟨(R u6 Z1069 6),(R Z4074 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1947 70),Z2684,Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3873,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1418,Z4167,Z1418,Z1418⟩,Z2224,Z2838⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3956,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u1 Z1647 1),Z2374,(R u64 Z3219 64)⟩,⟨⟨Z863,Z4023,Z863,Z863⟩,Z1820,Z2594,Z3425⟩,⟨⟨Z1105,Z4103,Z1105,Z1105⟩,(R u71 Z1993 71),Z2722,Z3689⟩⟩⟩,⟨⟨⟨⟨Z88,Z3749,Z88,Z88⟩,⟨Z1170,Z4123,Z1170,Z1170⟩,(R u57 Z2067 57),Z2766⟩,⟨⟨Z440,(R Z3907 u90 90),Z440,Z440⟩,Z1499,Z2251,Z2882⟩,⟨⟨(R u7 Z694 7),Z3976,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1722,Z2419,(R u64 Z3275 64)⟩,⟨⟨Z951,Z4044,Z951,Z951⟩,Z1851,Z2650,Z3501⟩⟩,⟨⟨⟨Z190,Z3789,Z190,Z190⟩,⟨(R Z1290 u25 25),Z4139,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R Z2141 u58 58),Z2793⟩,⟨⟨Z507,Z3925,Z507,Z507⟩,Z1553,Z2297,Z3052⟩,⟨⟨(R u71 Z730 71),Z3994,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1752,(R u64 Z2451 64),Z3323⟩,⟨⟨Z1003,(R Z4061 u90 90),Z1003,Z1003⟩,Z1905,Z2666,Z3570⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3840,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1382,Z4155,Z1382,Z1382⟩,(R Z2193 u59 59),Z2817⟩,⟨⟨Z567,Z3942,Z567,Z567⟩,Z1614,Z2335,(R u64 Z3160 64)⟩,⟨⟨(R u1 Z795 1),Z4010,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1789,(R Z2565 u58 58),Z3375⟩,⟨⟨(R u6 Z1076 6),Z4091,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1952,Z2688,Z3641⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3880,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1422 u90 90) u91 91),Z2228,Z2843⟩,⟨⟨(R u6 Z647 6),Z3960,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u65 Z1670 65),(R Z2379 u112 112),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z4027,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1825,(R Z2616 u59 59),Z3436⟩,⟨⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z2000 71),Z2742,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1139 71),Z4112,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2011,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3888,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u93 (R u89 Z1459 89) 93),Z2233,Z2849⟩,⟨⟨(R u70 Z667 70),Z3965,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1695,Z2387,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z902,(R Z4032 u90 90),Z902,Z902⟩,Z1833,Z2626,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1191,Z4128,Z1191,Z1191⟩,(R u57 Z2078 57),Z2781⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3914,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,(R u93 Z1511 93),Z2259,Z2901⟩,⟨⟨(R u7 Z703 7),Z3981,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1731,Z2425,(R u64 Z3280 64)⟩,⟨⟨Z978,(R Z4050 u90 90),Z978,Z978⟩,(R Z1874 u5 5),Z2655,Z3514⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3805,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4144 u112 112),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2161,Z2801⟩,⟨⟨Z527,Z3930,Z527,Z527⟩,Z1569,Z2306,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z749,(R Z3999 u112 112),Z749,Z749⟩,Z1768,(R u57 Z2496 57),Z3333⟩,⟨⟨(R (R Z1025 u5 5) u29 29),(R Z4067 u91 91),(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u6 Z1920 6),Z2677,Z3578⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3860,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1387,Z4160,Z1387,Z1387⟩,Z2214,Z2823⟩,⟨⟨Z578,(R Z3947 u90 90),Z578,Z578⟩,(R Z1635 u128 128),Z2353,Z3204⟩,⟨⟨Z845,Z4015,Z845,Z845⟩,Z1798,Z2586,Z3385⟩,⟨⟨(R u70 Z1093 70),Z4096,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1973 7),Z2693,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3721,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1148 71),Z4116,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2034,Z2758⟩,⟨⟨(R u1 Z379 1),Z3900,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u93 Z1468 93),Z2237,Z2855⟩,⟨⟨(R u70 Z674 70),Z3969,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1705,Z2394,(R u64 Z3268 64)⟩,⟨⟨Z909,Z4037,Z909,Z909⟩,Z1839,(R Z2643 u113 113),Z3470⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨Z1200,(R Z4132 u112 112),Z1200,Z1200⟩,Z2117,Z2785⟩,⟨⟨Z478,Z3918,Z478,Z478⟩,Z1523,Z2269,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z717 71),(R Z3985 u91 91),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1742,(R Z2431 u112 112),(R u64 Z3284 64)⟩,⟨⟨Z985,(R Z4054 u90 90),Z985,Z985⟩,Z1886,Z2659,Z3548⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3828,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1375,Z4148,Z1375,Z1375⟩,(R (R Z2168 u105 105) u122 122),Z2805⟩,⟨⟨Z550,Z3934,Z550,Z550⟩,(R Z1585 u91 91),(R (R Z2325 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨⟨Z760,Z4003,Z760,Z760⟩,Z1775,(R u57 Z2503 57),Z3341⟩,⟨⟨(R (R Z1053 u69 69) u81 81),(R Z4071 u91 91),(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u70 Z1941 70),Z2681,Z3609⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3864,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1391,Z4164,Z1391,Z1391⟩,(R Z2221 u123 123),Z2835⟩,⟨⟨(R u93 Z609 93),Z3953,(R u93 Z609 93),(R u93 Z609 93)⟩,(R Z1639 u128 128),Z2363,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z856,Z4020,Z856,Z856⟩,Z1814,(R (R Z2591 u113 113) u122 122),Z3412⟩,⟨⟨(R u70 Z1100 70),Z4100,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1978 7),Z2702,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3735,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1155 71),Z4120,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z2059 u112 112),Z2762⟩,⟨⟨Z433,Z3904,Z433,Z433⟩,Z1492,Z2241,Z2859⟩,⟨⟨Z682,Z3973,Z682,Z682⟩,Z1718,Z2399,(R u64 Z3272 64)⟩,⟨⟨Z931,Z4041,Z931,Z931⟩,Z1848,Z2647,Z3488⟩⟩,⟨⟨⟨Z187,Z3784,Z187,Z187⟩,⟨Z1210,Z4136,Z1210,Z1210⟩,Z2135,Z2790⟩,⟨⟨Z490,Z3922,Z490,Z490⟩,Z1540,(R Z2274 u112 112),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z726 71),Z3991,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1748,(R u64 Z2445 64),Z3319⟩,⟨⟨Z1000,(R Z4058 u90 90),Z1000,Z1000⟩,Z1895,Z2663,Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3835,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1379,Z4152,Z1379,Z1379⟩,Z2188,Z2811⟩,⟨⟨Z556,Z3938,Z556,Z556⟩,Z1595,Z2330,(R u57 Z3117 57)⟩,⟨⟨Z777,Z4007,Z777,Z777⟩,Z1783,Z2557,Z3355⟩,⟨⟨(R u6 Z1071 6),(R Z4075 u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1949 70),Z2685,Z3620⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1419,Z2225,Z2839⟩,⟨⟨Z633,Z3957,Z633,Z633⟩,(R u1 Z1649 1),(R Z2376 u112 112),(R u64 Z3221 64)⟩,⟨⟨Z866,(R Z4024 u112 112),Z866,Z866⟩,Z1821,Z2597,Z3432⟩,⟨⟨Z1110,Z4104,Z1110,Z1110⟩,(R u71 Z1994 71),Z2729,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1174,(R Z4124 u112 112),Z1174,Z1174⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨Z442,(R Z3908 u90 90),Z442,Z442⟩,Z1500,Z2252,Z2886⟩,⟨⟨(R u7 Z695 7),Z3977,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1724,Z2420,(R u64 Z3276 64)⟩,⟨⟨Z973,Z4045,Z973,Z973⟩,Z1852,Z2651,Z3508⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3791,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4140 u112 112),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z2143 u58 58),Z2794⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3926,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,(R Z1558 u29 29),Z2298,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3995,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1754,(R u64 Z2455 64),Z3325⟩,⟨⟨Z1004,(R Z4062 u90 90),Z1004,Z1004⟩,(R u6 Z1909 6),Z2667,Z3572⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3841,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1383,Z4156,Z1383,Z1383⟩,(R Z2194 u59 59),Z2818⟩,⟨⟨Z569,Z3943,Z569,Z569⟩,Z1618,Z2336,(R u64 Z3172 64)⟩,⟨⟨(R u1 Z798 1),Z4011,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1794,(R Z2566 u58 58),Z3376⟩,⟨⟨(R u6 Z1077 6),Z4092,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1958,Z2689,Z3642⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3881,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1424 u90 90) u91 91),Z2229,Z2844⟩,⟨⟨(R u6 Z650 6),Z3961,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u65 Z1673 65),(R Z2381 u112 112),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z4028,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1826,Z2617,Z3437⟩,⟨⟨(R u7 Z1124 7),Z4108,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z2002 71),(R (R Z2747 u113 113) u125 125),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2273922 ok2273922)
