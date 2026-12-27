import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1499982 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 4228243495) (lf 13422362678) (lf 4228243495) (lf 4228243495)) (lf 16040714439) (lf 9150666052579048063176)) (node (node (lf 3422773267) (lf 3514795) (lf 3422773267) (lf 3422773267)) (node (lf 8120606745) (lf 136353804124246) (lf 8120606745) (lf 8120606745)) (lf 48934106603545) (lf 69826572574799)) (node (node (lf 4093878293) (lf 1089600) (lf 4093878293) (lf 4093878293)) (lf 35738356260913) (lf 123709890977949) (lf 7852433461)) (node (node (lf 125906229436579) (lf 1187904) (lf 125906229436579) (lf 125906229436579)) (lf 8560262142083443769540) (lf 9445746397716005126304) (lf 70927023841345))) (node (node (node (lf 565253) (lf 3277117) (lf 565253) (lf 565253)) (node (lf 62126769446959) (lf 119859250413626) (lf 62126769446959) (lf 62126769446959)) (lf 132505178579145) (lf 130857723322570)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (lf 136904298930391) (lf 140203773452495)) (node (node (lf 4228128799) (lf 16107044869) (lf 4228128799) (lf 4228128799)) (lf 55531042021443) (lf 9298167940976811278492) (lf 8389615723)) (node (node (lf 126455045701766) (lf 10200989720) (lf 126455045701766) (lf 126455045701766)) (lf 129206375243971) (lf 107598382910851810972958756) (lf 70926084087873))) (node (node (node (lf 79790579942186610048679940) (lf 3424585) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959840803) (lf 15704342592) (lf 3959840803) (lf 3959840803)) (lf 1744981) (lf 68726792429645)) (node (node (lf 963857191877664902) (lf 3473785) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 95507501207548606221221916) (lf 139653681234026) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 52233044189259) (lf 132507192074417)) (node (node (lf 8191210140627843104918) (lf 1105974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377247941) (lf 105784551419033653416149022) (lf 114852565098911132447113276)) (node (node (lf 129204361715875) (lf 442408) (lf 129204361715875) (lf 129204361715875)) (lf 6241755205) (lf 13208364209916567371814) (lf 3219847))) (node (node (node (lf 927837191354318982) (lf 3408215) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (lf 1761367) (lf 139104396091565)) (node (node (lf 10404368998033204142098) (lf 3473791) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823350956087) (lf 53332555816989) (lf 1007715)) (node (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (lf 8486466157489772093574) (lf 106390194929471084095471648) (lf 14093889002892771967038)) (node (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 5436465223) (lf 66528037642341) (lf 3326221)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 15033172022) (lf 11879702699) (lf 11879702699)) (lf 53331750412361) (lf 1117024664621465800)) (node (node (lf 84672462880915) (lf 3457381) (lf 84672462880915) (lf 84672462880915)) (node (lf 8120508441) (lf 125358956118106) (lf 8120508441) (lf 8120508441)) (lf 66526426882121) (lf 61030076833839)) (node (node (lf 10537361557) (lf 14228168788) (lf 10537361557) (lf 10537361557)) (lf 5033730115) (lf 139103053766861) (lf 2089191)) (node (node (lf 1026919682161262724) (lf 14630469649) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8560262142083443769480) (lf 7181475939) (lf 70927023743073))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 91880723694654925561987088) (lf 128655343566906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8855378520966094717072) (lf 130857655943338)) (node (node (lf 7822122132367603810436) (lf 3457393) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104466155389082) (lf 131956697071716) (lf 104466155389082) (lf 104466155389082)) (lf 136903762026697) (lf 9372022478413690945710)) (node (node (lf 4228112407) (lf 16912523388) (lf 4228112407) (lf 4228112407)) (lf 55531042086981) (lf 53332690034767) (lf 8523833435)) (node (node (lf 3288670245) (lf 116558433779736) (lf 3288670245) (lf 3288670245)) (lf 129207314800843) (lf 130307766132901) (lf 141304358904033))) (node (node (node (lf 1417373) (lf 3244363) (lf 1417373) (lf 1417373)) (node (lf 3557187621) (lf 17046683712) (lf 3557187621) (lf 3557187621)) (lf 102762974726248130400632852) (lf 139104396091627)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (lf 122610379350219) (lf 141303419314353)) (node (node (lf 53330676293661) (lf 14227767303) (lf 53330676293661) (lf 53330676293661)) (lf 8412670172895966150788) (lf 123710025195679) (lf 139104127525053)) (node (node (lf 1053937981860438178) (lf 14227767336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13758980293) (lf 16040927463) (lf 3416479))) (node (node (node (lf 663569) (lf 3359067) (lf 663569) (lf 663569)) (node (lf 3691421721) (lf 126458065109076) (lf 3691421721) (lf 3691421721)) (lf 12617996333166656897094) (lf 9298240007368016167084)) (node (node (lf 102814874558611) (lf 1089543) (lf 102814874558611) (lf 102814874558611)) (lf 69823216705583) (lf 53332555767885) (lf 811059)) (node (node (lf 11476967587) (lf 17046683655) (lf 11476967587) (lf 11476967587)) (lf 48933166964805) (lf 141302345490653) (lf 17249067199)) (node (node (lf 15906218155) (lf 117659824472116) (lf 15906218155) (lf 15906218155)) (lf 6375989323) (lf 66528037642313) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 16107044918) (lf 12819226795) (lf 12819226795)) (lf 62128917192781) (lf 59930565173291)) (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115739) (lf 136354072559706) (lf 34638576115739) (lf 34638576115739)) (lf 66526963769429) (lf 140203907735787)) (node (node (lf 12684894365) (lf 15033171973) (lf 12684894365) (lf 12684894365)) (lf 6644392003) (lf 123709890928797) (lf 2039929)) (node (node (lf 30239724216359) (lf 15435874321) (lf 30239724216359) (lf 30239724216359)) (lf 58829979607107) (lf 6913024067) (lf 70926889590881))) (node (node (node (lf 319495) (lf 3195205) (lf 319495) (lf 319495)) (node (lf 131953275011216) (lf 139650460008506) (lf 131953275011216) (lf 131953275011216)) (lf 6107603027) (lf 68726792478821)) (node (node (lf 47830836387863) (lf 3424627) (lf 47830836387863) (lf 47830836387863)) (node (lf 68723570860085) (lf 128658296356966) (lf 68723570860085) (lf 68723570860085)) (lf 123709622395033) (lf 111225898279995991998988336)) (node (node (lf 12819112095) (lf 1105937) (lf 12819112095) (lf 12819112095)) (lf 117111478853827) (lf 53332690001951) (lf 8255135803)) (node (node (lf 58827831861283) (lf 125354526933016) (lf 58827831861283) (lf 58827831861283)) (lf 1679437) (lf 129757943210148) (lf 141303956250849))) (node (node (node (lf 253969) (lf 3211601) (lf 253969) (lf 253969)) (node (lf 12617949332) (lf 123158724870216) (lf 12617949332) (lf 12617949332)) (lf 121510599237829) (lf 130307900350669)) (node (node (lf 972861642219094152) (lf 3441021) (lf 972861642219094152) (lf 972861642219094152)) (lf 851282596235411612) (lf 122060556427466) (lf 8892402629997261095088)) (node (node (lf 123705863954585) (lf 15033171975) (lf 123705863954585) (lf 123705863954585)) (lf 56630687899719) (lf 140202699612367) (lf 139104060407996)) (node (node (lf 3288703019) (lf 15301640232) (lf 3288703019) (lf 3288703019)) (lf 14832771277) (lf 62129454243941) (lf 3547567))) (node (node (node (lf 1712273) (lf 3277149) (lf 1712273) (lf 1712273)) (node (lf 8120705079) (lf 138552693194836) (lf 8120705079) (lf 8120705079)) (lf 12617996332616565440534) (lf 9298240007367613317292)) (node (node (lf 120409073901723) (lf 327685) (lf 120409073901723) (lf 120409073901723)) (lf 96111964126363120197550110) (lf 68725987057693) (lf 8121131109)) (node (node (lf 55528088969251) (lf 327697) (lf 55528088969251) (lf 55528088969251)) (lf 99135754527527676485861384) (lf 123710025113761) (lf 17114718399)) (node (node (lf 12684992677) (lf 126455917625396) (lf 12684992677) (lf 12684992677)) (lf 7449862223) (lf 128108608659657) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 12482773050) (lf 16040583343) (lf 16040583343)) (lf 101553901350691461298487312) (lf 131407546245323)) (node (node (lf 99516339626131) (lf 3391851) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124557991190806554) (lf 126458870415456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 66526963769417) (lf 140203907735727)) (node (node (lf 14832607389) (lf 15435874309) (lf 14832607389) (lf 14832607389)) (lf 13624729795) (lf 139103053717661) (lf 16712016089)) (node (node (lf 56628540203047) (lf 16912449553) (lf 56628540203047) (lf 56628540203047)) (lf 113813212455107) (lf 1876069) (lf 70926889394241))) (node (node (node (lf 1368199) (lf 3227975) (lf 1368199) (lf 1368199)) (node (lf 3557187603) (lf 14630469696) (lf 3557187603) (lf 3557187603)) (lf 5839151171) (lf 62129722662989)) (node (node (lf 84022336846697872777953286) (lf 3375481) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723839311917) (lf 139653412798566) (lf 68723839311917) (lf 68723839311917)) (lf 8265118743802991411352) (lf 141303419363565)) (node (node (lf 14966579355) (lf 1105960) (lf 14966579355) (lf 14966579355)) (lf 125908377182403) (lf 69825364451407) (lf 114852675792889672658419804)) (node (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (lf 7315497035) (lf 61029942616135) (lf 1157564758855909600))) (node (node (node (lf 1695879) (lf 3424597) (lf 1695879) (lf 1695879)) (node (lf 3691307031) (lf 131954818023496) (lf 3691307031) (lf 3691307031)) (lf 120960776315028) (lf 139104396091621)) (node (node (lf 50029859676187) (lf 3359103) (lf 50029859676187) (lf 50029859676187)) (lf 1135011022027194524) (lf 122060489179290) (lf 1007733)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 98530627489893313900199942) (lf 53332690051153) (lf 14093889002893577404510)) (node (node (lf 3288703013) (lf 16643981352) (lf 3288703013) (lf 3288703013)) (lf 15906611405) (lf 66528037642343) (lf 3195149))) (node (node (node (lf 3422724115) (lf 3375457) (lf 3422724115) (lf 3422724115)) (node (lf 4362510377) (lf 125358687682646) (lf 4362510377) (lf 4362510377)) (lf 1777753) (lf 62129856929871)) (node (node (lf 1286173) (lf 442373) (lf 1286173) (lf 1286173)) (lf 139650796044462) (lf 105181121531399715726917660) (lf 8389566549)) (node (node (lf 55528894341157) (lf 442385) (lf 55528894341157) (lf 55528894341157)) (lf 119311039013061) (lf 123709890896033) (lf 2105473)) (node (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 13893198023) (lf 136905372803301) (lf 3277083))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449468967) (lf 14227767350) (lf 7449468967) (lf 7449468967)) (lf 16040845519) (lf 1117024664621465828)) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (node (lf 4362412057) (lf 138552827412566) (lf 4362412057) (lf 4362412057)) (lf 53332287348809) (lf 69826572574767)) (node (node (lf 6241361941) (lf 13422362629) (lf 6241361941) (lf 6241361941)) (lf 4362575921) (lf 121510733455565) (lf 2089209)) (node (node (lf 125906229502117) (lf 13422362641) (lf 125906229502117) (lf 125906229502117)) (lf 7969930299079227113608) (lf 9445746397715736690848) (lf 70927023808625))) (node (node (node (lf 1122437) (lf 3277119) (lf 1122437) (lf 1122437)) (node (lf 62125695672361) (lf 123157785346106) (lf 62125695672361) (lf 62125695672361)) (lf 132506252353741) (lf 130857723322538)) (node (node (lf 117110136316053) (lf 3375473) (lf 117110136316053) (lf 117110136316053)) (node (lf 104466222637226) (lf 139653010145376) (lf 104466222637226) (lf 104466222637226)) (lf 123709622509721) (lf 9372026984762366017742)) (node (node (lf 2080595991) (lf 16107217008) (lf 2080595991) (lf 2080595991)) (lf 46734412161093) (lf 9298167940976408625308) (lf 8389615707)) (node (node (lf 126455515504774) (lf 102264782405656) (lf 126455515504774) (lf 126455515504774)) (lf 129207314784459) (lf 107598678058756990325784612) (lf 141304359002361))) (node (node (node (lf 684626317392527492) (lf 3490121) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3959840787) (lf 16107044928) (lf 3959840787) (lf 3959840787)) (lf 51132995624981) (lf 68726792429613)) (node (node (lf 963857191810515078) (lf 3506553) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399665325) (lf 136355548954736) (lf 103916399665325) (lf 103916399665325)) (lf 104576584825608357357961290) (lf 141303419347177)) (node (node (lf 1318945) (lf 524295) (lf 1318945) (lf 1318945)) (lf 7822338331541218279556) (lf 123710025195735) (lf 114852675792886373586534460)) (node (node (lf 129205167055019) (lf 12482723880) (lf 129205167055019) (lf 129205167055019)) (lf 7315497029) (lf 13208337187768711561254) (lf 3227907))) (node (node (node (lf 139273) (lf 3424599) (lf 139273) (lf 139273)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 48934106488855) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 3506559) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956079) (lf 51133398294605) (lf 1007699)) (node (node (lf 3422904355) (lf 16644104312) (lf 3422904355) (lf 3422904355)) (lf 8486466157489704943750) (lf 106390194929471083827036192) (lf 14093884496544365527102)) (node (node (lf 11879686315) (lf 12080119860) (lf 11879686315) (lf 11879686315)) (lf 6376005711) (lf 62129454227529) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 15301640246) (lf 11879702695) (lf 11879702695)) (lf 62128917192783) (lf 1117024664621449416)) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 48934106505241) (lf 69826438291535)) (node (node (lf 12684861595) (lf 14362001413) (lf 12684861595) (lf 12684861595)) (lf 6644342851) (lf 139103053766813) (lf 2089175)) (node (node (lf 1026919682631049348) (lf 15033171985) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8560262142083443753096) (lf 6778806339) (lf 70927023743041))) (node (node (node (lf 1105927) (lf 3391811) (lf 1105927) (lf 1105927)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 136354743648356) (lf 1548349) (lf 1548349)) (lf 119311307448473) (lf 1974385)) (node (node (lf 6375858207) (lf 17046683653) (lf 6375858207) (lf 6375858207)) (lf 97926090784102505085681668) (lf 69825498701915) (lf 8523833403)) (node (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (lf 129207314768067) (lf 128108474179749) (lf 141304224751857))) (node (node (node (lf 1679517) (lf 3260747) (lf 1679517) (lf 1679517)) (node (lf 33538661834789) (lf 116561655005256) (lf 33538661834789) (lf 33538661834789)) (lf 102762974708232082422267924) (lf 132507057873101)) (node (node (lf 720660063086346376) (lf 3375485) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139100906021021) (lf 139654620758136) (lf 139100906021021) (lf 139100906021021)) (lf 122610379350171) (lf 132506789224625)) (node (node (lf 53330676293657) (lf 14228185172) (lf 53330676293657) (lf 53330676293657)) (lf 8412670172896167501956) (lf 122610245099727) (lf 140754468831452)) (node (node (lf 1053944578930204834) (lf 14362001448) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14832738507) (lf 15638257831) (lf 3449251))) (node (node (node (lf 1187977) (lf 3391835) (lf 1187977) (lf 1187977)) (node (lf 8120623157) (lf 128657088397396) (lf 8120623157) (lf 8120623157)) (lf 12617996333166656897046) (lf 8855504637150434525356)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705567) (lf 68725987057749) (lf 679987)) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 99135754527527676485877828) (lf 123710025212065) (lf 141304358887615)) (node (node (lf 11879686309) (lf 119858847760436) (lf 11879686309) (lf 11879686309)) (lf 7449731147) (lf 62129453998121) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 16643981366) (lf 16040452267) (lf 16040452267)) (lf 62128917192777) (lf 109412288176133265261609034)) (node (node (lf 83417800140907063963435012) (lf 3457383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 138553095848026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53332287332377) (lf 132507192090831)) (node (node (lf 14832378013) (lf 15033475168) (lf 14832378013) (lf 14832378013)) (lf 97322144410151951708749891) (lf 139103322218701) (lf 13872528070710125199448)) (node (node (lf 56628003282983) (lf 15704342545) (lf 56628003282983) (lf 56628003282983)) (lf 12175256455500821782594) (lf 6913024035) (lf 70926889590849))) (node (node (node (lf 581639) (lf 3342661) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 13422362688) (lf 3691421747) (lf 3691421747)) (lf 5704933443) (lf 59930565189709)) (node (node (lf 47832447000599) (lf 3473779) (lf 47832447000599) (lf 47832447000599)) (node (lf 68723570860077) (lf 131956831289446) (lf 68723570860077) (lf 68723570860077)) (lf 136904298930329) (lf 111225898279995991730552880)) (node (node (lf 14966595743) (lf 10200743943) (lf 14966595743) (lf 14966595743)) (lf 125907571876035) (lf 69825498701903) (lf 2072701)) (node (node (lf 10994520702001000833058) (lf 126454038577176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436448843) (lf 127558718357668) (lf 1157564759124410608))) (node (node (node (lf 9961593105864873607174) (lf 3342673) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12148048020) (lf 125357748158536) (lf 12148048020) (lf 12148048020)) (lf 119311307415701) (lf 130307900350637)) (node (node (lf 972865490711134344) (lf 3473789) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135011022429913260) (lf 122060556427418) (lf 9445818464107209818288)) (node (node (lf 123705863938201) (lf 15033491552) (lf 123705863938201) (lf 123705863938201)) (lf 47834057990211) (lf 140202699612319) (lf 2089087)) (node (node (lf 3020251173) (lf 15435874344) (lf 3020251173) (lf 3020251173)) (lf 15906513101) (lf 66527500755045) (lf 3383707))) (node (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 3691323417) (lf 139652204838996) (lf 3691323417) (lf 3691323417)) (lf 14967054551) (lf 1957999)) (node (node (lf 120409073868947) (lf 1089576) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866543) (lf 68725718556749) (lf 8121131093)) (node (node (lf 55528894275619) (lf 1187880) (lf 55528894275619) (lf 55528894275619)) (lf 128106595147973) (lf 141302345490593) (lf 17114587327)) (node (node (lf 15906218149) (lf 128654940913716) (lf 15906218149) (lf 15906218149)) (lf 14027448523) (lf 136905372803303) (lf 3162395)))) (node (node (node (node (lf 73733) (lf 3359035) (lf 73733) (lf 73733)) (node (lf 8781505959783715651750) (lf 109963645616186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123709085573321) (lf 131407546245291)) (node (node (lf 117108525670547) (lf 3441003) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559979) (lf 128657893703776) (lf 105016045559979) (lf 105016045559979)) (lf 66526963769369) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 15436128358) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 111063963566275) (lf 9298167940976811344076) (lf 141303956185305)) (node (node (lf 88858040197222780681601030) (lf 17046683665) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 120410416455883) (lf 59930162520133) (lf 70926621089889))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 15033172032) (lf 3959873587) (lf 3959873587)) (lf 5839151123) (lf 62129722662957)) (node (node (lf 87421443301523) (lf 3408249) (lf 87421443301523) (lf 87421443301523)) (node (lf 68723839311901) (lf 131957099724906) (lf 68723839311901) (lf 68723839311901)) (lf 9150562459341049888920) (lf 132507192107217)) (node (node (lf 12819095703) (lf 12080021511) (lf 12819095703) (lf 12819095703)) (lf 117111747322053) (lf 69825364451359) (lf 114852675792889672658419772)) (node (node (lf 129204227498147) (lf 138548666662936) (lf 129204227498147) (lf 129204227498147)) (lf 5436448837) (lf 61029808365639) (lf 3162371))) (node (node (node (lf 1433759) (lf 3473749) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 136352864600136) (lf 34638307680295) (lf 34638307680295)) (lf 118761551593620) (lf 132507057823949)) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (lf 1564735) (lf 1810525) (lf 958563)) (node (node (lf 2617548835) (lf 15704342535) (lf 2617548835) (lf 2617548835)) (lf 98531217785703672605851654) (lf 53332689952801) (lf 14093889002893577404478)) (node (node (lf 4094042157) (lf 16912449576) (lf 4094042157) (lf 4094042157)) (lf 8707854109071898132676) (lf 62129454243913) (lf 3244301))) (node (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (node (lf 4362510361) (lf 126458199326806) (lf 4362510361) (lf 4362510361)) (lf 53332287348821) (lf 62129856929839)) (node (node (lf 1946378261) (lf 1089590) (lf 1946378261) (lf 1946378261)) (lf 139650796044446) (lf 123709890978005) (lf 8389566517)) (node (node (lf 88253503491431971867082756) (lf 1187894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 128107132035269) (lf 9445746397716005191888) (lf 70927023841401)) (node (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (lf 14966972619) (lf 132506789388489) (lf 3293467))))) (node (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 14362001462) (lf 7449600047) (lf 7449600047)) (lf 8781650092566125297862) (lf 1080992019110461640)) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (node (lf 8120705065) (lf 139652339056726) (lf 8120705065) (lf 8120705065)) (lf 66526963769431) (lf 69826438324327)) (node (node (lf 6241624093) (lf 13422862408) (lf 6241624093) (lf 6241624093)) (lf 96718788228421268288176160) (lf 139103053766869) (lf 2040039)) (node (node (lf 810742502000967812) (lf 14227767313) (lf 810742502000967812) (lf 810742502000967812)) (lf 8560226109437932765320) (lf 9445746396616225063072) (lf 70927023808609))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 62126769446957) (lf 125356808634426) (lf 62126769446957) (lf 62126769446957)) (lf 132506252353737) (lf 1071986469458493610)) (node (node (lf 117110136348821) (lf 3408241) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466222637210) (lf 126459138850916) (lf 104466222637210) (lf 104466222637210)) (lf 136904298930389) (lf 9372026984762366017710)) (node (node (lf 4228112411) (lf 16644087928) (lf 4228112411) (lf 4228112411)) (lf 55530505183301) (lf 1826911) (lf 8389615675)) (node (node (lf 26940786663461) (lf 10201071640) (lf 26940786663461) (lf 26940786663461)) (lf 120410416439491) (lf 107598678076773038304034852) (lf 141304359002353))) (node (node (node (lf 900799099506311300) (lf 3162443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92484965266054652776169490) (lf 16643981376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 102762974726248130400632900) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (node (lf 103916399665309) (lf 138554572243056) (lf 103916399665309) (lf 103916399665309)) (lf 104576584825608357357961242) (lf 132507057856721)) (node (node (lf 53330676293663) (lf 1105984) (lf 53330676293663) (lf 53330676293663)) (lf 8412634141899923931268) (lf 123710025195727) (lf 141304224653533)) (node (node (lf 129205167022243) (lf 524328) (lf 129205167022243) (lf 129205167022243)) (lf 7315628109) (lf 13208364209916567142438) (lf 3326211))) (node (node (node (lf 270353) (lf 3473751) (lf 270353) (lf 270353)) (node (lf 4362526773) (lf 123159530176596) (lf 4362526773) (lf 4362526773)) (lf 52232641470535) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956063) (lf 68725718605909) (lf 1007667)) (node (node (lf 6644129827) (lf 16912449543) (lf 6644129827) (lf 6644129827)) (lf 1646665) (lf 106390194929469984315408416) (lf 17249067247)) (node (node (lf 11611234469) (lf 109963242962996) (lf 11611234469) (lf 11611234469)) (lf 7449747535) (lf 62129454227497) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 15435874358) (lf 12819243183) (lf 12819243183)) (lf 53331750395977) (lf 1925227)) (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638710399027) (lf 128657491050586) (lf 34638710399027) (lf 34638710399027)) (lf 66526426882073) (lf 69826438291503)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 5033746499) (lf 123709890928845) (lf 1892567)) (node (node (lf 1368103) (lf 15033573472) (lf 1368103) (lf 1368103)) (lf 1663051) (lf 6778806307) (lf 70927023611969))) (node (node (node (lf 73735) (lf 3490115) (lf 73735) (lf 73735)) (node (lf 97318457409680) (lf 136351925076026) (lf 97318457409680) (lf 97318457409680)) (lf 8855446076609772716176) (lf 62129722712165)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 138553766936676) (lf 35738222026797) (lf 35738222026797)) (lf 136903762026649) (lf 111225898279995991999184976)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 97926681079912863791333380) (lf 53332690001999) (lf 8255266907)) (node (node (lf 58827831877675) (lf 119856968712216) (lf 58827831877675) (lf 58827831877675)) (lf 981897982156300482) (lf 130307497435301) (lf 141304224751841))) (node (node (node (lf 1679533) (lf 3342667) (lf 1679533) (lf 1679533)) (node (lf 33538661834773) (lf 117661166649416) (lf 33538661834773) (lf 33538661834773)) (lf 102762974726246480931749908) (lf 132507057873069)) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139100905971885) (lf 139654889193596) (lf 139100905971885) (lf 139100905971885)) (lf 121510733373595) (lf 9445818464107210014928)) (node (node (lf 87045020344130017658339344) (lf 14362001415) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1630279) (lf 140202699612375) (lf 140754468831420)) (node (node (lf 1053944579064422562) (lf 14630469672) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15906480331) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 1319057) (lf 3440987) (lf 1319057) (lf 1319057)) (node (lf 4362526761) (lf 131955623329876) (lf 4362526761) (lf 4362526761)) (lf 12617969311018801217558) (lf 9298240007368015970476)) (node (node (lf 120409073885339) (lf 10200743941) (lf 120409073885339) (lf 120409073885339)) (lf 69823216672815) (lf 53332555767837) (lf 13651140117477859147826)) (node (node (lf 93469629776035) (lf 10200743953) (lf 93469629776035) (lf 93469629776035)) (lf 99135754527523827993837576) (lf 123710025179345) (lf 141304358756543)) (node (node (lf 12685025453) (lf 123157382692916) (lf 12685025453) (lf 12685025453)) (lf 6375989319) (lf 132506789404901) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3227955) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 16912449590) (lf 12819226791) (lf 12819226791)) (lf 101553310987325458780586000) (lf 109412288176133265261609002)) (node (node (lf 99516071190675) (lf 3506535) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 139652607492186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66526426865737) (lf 132507192090799)) (node (node (lf 12684861589) (lf 15301640197) (lf 12684861589) (lf 12684861589)) (lf 13356277955) (lf 139103322218653) (lf 17249018089)) (node (node (lf 56628540153895) (lf 16107044881) (lf 56628540153895) (lf 56628540153895)) (lf 12175328513094859710530) (lf 7181459523) (lf 70926889525345))) (node (node (node (lf 1122439) (lf 3162439) (lf 1122439) (lf 1122439)) (node (lf 3959857203) (lf 14227767360) (lf 3959857203) (lf 3959857203)) (lf 5704933395) (lf 59930565189677)) (node (node (lf 47832446984211) (lf 3506547) (lf 47832446984211) (lf 47832446984211)) (node (lf 68723570860061) (lf 136354877866086) (lf 68723570860061) (lf 68723570860061)) (lf 136903761928345) (lf 111225898279994892218925104)) (node (node (lf 10671579287) (lf 10201653272) (lf 10671579287) (lf 10671579287)) (lf 117111747289283) (lf 69825498701855) (lf 70926889492573)) (node (node (lf 10994736874783114616866) (lf 128653061865496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167996997) (lf 129757741613220) (lf 1157564759124410592))) (node (node (node (lf 1302663) (lf 3375445) (lf 1302663) (lf 1302663)) (node (lf 103366241058964) (lf 126457259802696) (lf 103366241058964) (lf 103366241058964)) (lf 121510330671253) (lf 139104127639757)) (node (node (lf 972865490711117960) (lf 3506557) (lf 972865490711117960) (lf 972865490711117960)) (lf 1135011022429913244) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 725166411895472272) (lf 15301927012) (lf 725166411895472272) (lf 725166411895472272)) (lf 56630687883331) (lf 9371954918370892693662) (lf 70927023726687)) (node (node (lf 4094009387) (lf 15704342568) (lf 4094009387) (lf 4094009387)) (lf 14832738501) (lf 57731273498697) (lf 3227913))) (node (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 8120623145) (lf 119861129461846) (lf 8120623145) (lf 8120623145)) (lf 14967038103) (lf 62129856929895)) (node (node (lf 837756402579759250) (lf 12080021509) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866527) (lf 68725718556701) (lf 8121131061)) (node (node (lf 55528357437477) (lf 12080021521) (lf 55528357437477) (lf 55528357437477)) (lf 110514274869385) (lf 123709890961617) (lf 140203773386943)) (node (node (lf 15906349229) (lf 131953475846196) (lf 15906349229) (lf 15906349229)) (lf 14966989007) (lf 132506789404873) (lf 3195163)))) (node (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 132506252353743) (lf 130307900137643)) (node (node (lf 117110136283283) (lf 3457387) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559963) (lf 131956428636256) (lf 105016045559963) (lf 105016045559963)) (lf 136903762043093) (lf 131407411994799)) (node (node (lf 1302559) (lf 15704342533) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 8265136760400524181660) (lf 140754200363224)) (node (node (lf 127005338427555) (lf 10200875032) (lf 127005338427555) (lf 127005338427555)) (lf 129206509478091) (lf 107598678076773038304280644) (lf 70926621089857))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (node (lf 3691405347) (lf 15301640256) (lf 3691405347) (lf 3691405347)) (lf 6107586627) (lf 68727060930637)) (node (node (lf 711652314142883974) (lf 3424633) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570810925) (lf 136355146301546) (lf 68723570810925) (lf 68723570810925)) (lf 9150593986187708924056) (lf 141303419363561)) (node (node (lf 14966579351) (lf 12080701492) (lf 14966579351) (lf 14966579351)) (lf 125907840344261) (lf 69825364418639) (lf 114852675792889672658288700)) (node (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (lf 6241787981) (lf 56631493189671) (lf 3187075))) (node (node (node (lf 1695903) (lf 3490133) (lf 1695903) (lf 1695903)) (node (lf 34638307680279) (lf 138551887888456) (lf 34638307680279) (lf 34638307680279)) (lf 120960574849172) (lf 132507057823917)) (node (node (lf 50031738707987) (lf 3408255) (lf 50031738707987) (lf 50031738707987)) (lf 35738356244535) (lf 53332555817045) (lf 958547)) (node (node (lf 2885984291) (lf 15704580202) (lf 2885984291) (lf 2885984291)) (lf 113812943986883) (lf 106390194929471084095537232) (lf 14093889002893577273406)) (node (node (lf 4094009381) (lf 17046683688) (lf 4094009381) (lf 4094009381)) (lf 1695823) (lf 62129454243881) (lf 3260685))) (node (node (node (lf 3422740499) (lf 3440993) (lf 3422740499) (lf 3422740499)) (node (lf 8120705077) (lf 128657222615126) (lf 8120705077) (lf 8120705077)) (lf 48934106603593) (lf 69826572574823)) (node (node (lf 4093878299) (lf 12482723845) (lf 4093878299) (lf 4093878299)) (lf 1144019321196232862) (lf 123709890977997) (lf 7852564565)) (node (node (lf 99517413499043) (lf 12482723857) (lf 99517413499043) (lf 99517413499043)) (lf 128107668906181) (lf 8302034753247350751392) (lf 70927023841393)) (node (node (lf 3288719399) (lf 12482723894) (lf 3288719399) (lf 3288719399)) (lf 16040714443) (lf 136904835899593) (lf 3277089))))) (node (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 14630469686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1712209) (lf 1117020816129425608)) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (node (lf 8120705049) (lf 123159932829786) (lf 8120705049) (lf 8120705049)) (lf 53332287348761) (lf 61030076833871)) (node (node (lf 10805813403) (lf 14227767301) (lf 10805813403) (lf 10805813403)) (lf 4765294659) (lf 121510733455517) (lf 2040023)) (node (node (lf 1026915284114751620) (lf 14362001425) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8560262138234951729288) (lf 6913040483) (lf 70927023808577))) (node (node (node (lf 1351813) (lf 3522881) (lf 1351813) (lf 1351813)) (node (lf 62126769446953) (lf 126456320278586) (lf 62126769446953) (lf 62126769446953)) (lf 8265082710607389065360) (lf 129758144315562)) (node (node (lf 6641530511650192507012) (lf 3441009) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103366643761306) (lf 128658162139236) (lf 103366643761306) (lf 103366643761306)) (lf 123709622493337) (lf 9372026984762097385646)) (node (node (lf 6375596059) (lf 16912449541) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 53332690034775) (lf 8523833451)) (node (node (lf 2751782949) (lf 109961363914776) (lf 2751782949) (lf 2751782949)) (lf 129206509461699) (lf 130307766132933) (lf 141304358969569))) (node (node (node (lf 9887797121271134814212) (lf 3195211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1482805) (lf 16912449600) (lf 1482805) (lf 1482805)) (lf 102762089264516544363790356) (lf 132507057873125)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (lf 104576584816600607743361050) (lf 141303419314385)) (node (node (lf 53328528777241) (lf 13422878792) (lf 53328528777241) (lf 53328528777241)) (lf 8412670170696942895236) (lf 140202833862875) (lf 141304224522429)) (node (node (lf 837765199746654370) (lf 13422362664) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027432139) (lf 13208364209366475784230) (lf 3350935))) (node (node (node (lf 401425) (lf 3490135) (lf 401425) (lf 401425)) (node (lf 3691421737) (lf 125358553464916) (lf 3691421737) (lf 3691421737)) (lf 52232641470487) (lf 9298240007368016167116)) (node (node (lf 120407194837147) (lf 1105925) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705591) (lf 51133398294557) (lf 811091)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 44535120453701) (lf 123710025212113) (lf 17249067231)) (node (node (lf 12684992683) (lf 116560312827956) (lf 12684992683) (lf 12684992683)) (lf 5302214727) (lf 57731139051561) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 15704342582) (lf 16040468655) (lf 16040468655)) (lf 62127843418185) (lf 59930565173323)) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638710399019) (lf 131956025983066) (lf 34638710399019) (lf 34638710399019)) (lf 53332287332425) (lf 132507192090855)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 6644359235) (lf 139103322218709) (lf 139654621610198)) (node (node (lf 56627600613411) (lf 15301640209) (lf 56627600613411) (lf 56627600613411)) (lf 58829979623499) (lf 7181492323) (lf 70926889590897))) (node (node (node (lf 188423) (lf 3178821) (lf 188423) (lf 188423)) (node (lf 131953275027600) (lf 138550948364346) (lf 131953275027600) (lf 131953275027600)) (lf 5839167571) (lf 68727060930667)) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (node (lf 68723839311931) (lf 139653278580836) (lf 68723839311931) (lf 68723839311931)) (lf 136904298930377) (lf 111225898279995991999184944)) (node (node (lf 10805829783) (lf 139271) (lf 10805829783) (lf 10805829783)) (lf 112713432342723) (lf 69825498701911) (lf 8255266875)) (node (node (lf 58827831894059) (lf 123155503644696) (lf 58827831894059) (lf 58827831894059)) (lf 1053955576194228418) (lf 129757943210180) (lf 141304224686305))) (node (node (node (lf 918828892453732484) (lf 3178833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12617949348) (lf 119860189937736) (lf 12617949348) (lf 12617949348)) (lf 102762974726248130400518164) (lf 139104127639781)) (node (node (lf 972865490711134356) (lf 3416479) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100905971869) (lf 122610245001371) (lf 9445818464107210014896)) (node (node (lf 123705863954589) (lf 14362402902) (lf 123705863954589) (lf 123705863954589)) (lf 56630151028807) (lf 122610245099679) (lf 140754468700348)) (node (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (lf 14027432133) (lf 1908841) (lf 3514795))) (node (node (node (lf 1450129) (lf 3490139) (lf 1450129) (lf 1450129)) (node (lf 4362526745) (lf 136353669906516) (lf 4362526745) (lf 4362526745)) (lf 12617996333166656798742) (lf 9298226494919463764140)) (node (node (lf 120407194820755) (lf 10201636888) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672799) (lf 68725987057741) (lf 8389599349)) (node (node (lf 1351717) (lf 10201735192) (lf 1351717) (lf 1351717)) (lf 99135754527527676485877768) (lf 141302345490649) (lf 17114718431)) (node (node (lf 15906250925) (lf 125356405981236) (lf 15906250925) (lf 15906250925)) (lf 7449731143) (lf 136904835916005) (lf 3277077)))) (node (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16040452263) (lf 17046683702) (lf 16040452263) (lf 16040452263)) (lf 101553901283135817486237712) (lf 109412288176132714901618730)) (node (node (lf 117108257235091) (lf 3539303) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550600218) (lf 125359358771296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 66526426865689) (lf 140203907735759)) (node (node (lf 14832345237) (lf 15301910628) (lf 14832345237) (lf 14832345237)) (lf 13624713411) (lf 139103053717709) (lf 17249018073)) (node (node (lf 56628540137507) (lf 16643981329) (lf 56628540137507) (lf 56628540137507)) (lf 12175328519692063703115) (lf 7181459491) (lf 70926889525313))) (node (node (node (lf 1237127) (lf 3211591) (lf 1237127) (lf 1237127)) (node (lf 3557187619) (lf 14362001472) (lf 3557187619) (lf 3557187619)) (lf 6107619411) (lf 68727060930661)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (node (lf 68723839311925) (lf 138553901154406) (lf 68723839311925) (lf 68723839311925)) (lf 9150593986187843240136) (lf 132507192107241)) (node (node (lf 12819095707) (lf 327687) (lf 12819095707) (lf 12819095707)) (lf 125907840311491) (lf 69825364451415) (lf 68726792364093)) (node (node (lf 102816082665643) (lf 131951596797976) (lf 102816082665643) (lf 102816082665643)) (lf 6241755211) (lf 1892455) (lf 1157564759124345056))) (node (node (node (lf 1433735) (lf 3391829) (lf 1433735) (lf 1433735)) (node (lf 103366241058964) (lf 128656283091016) (lf 103366241058964) (lf 103366241058964)) (lf 120960776315076) (lf 139104127639725)) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 1135011022429847708) (lf 120960977551514) (lf 9445818463007429755056)) (node (node (lf 1008894837821505680) (lf 15435874311) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 56630687948871) (lf 1843297) (lf 69826438225983)) (node (node (lf 7315234859) (lf 16107044904) (lf 7315234859) (lf 7315234859)) (lf 15906480325) (lf 57731273498665) (lf 3178765))) (node (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (node (lf 8120623129) (lf 123159664394326) (lf 8120623129) (lf 8120623129)) (lf 999917878962077846) (lf 69826572574827)) (node (node (lf 981871590655615122) (lf 12080685108) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015844126878) (lf 105180088500219139439820828) (lf 8389566565)) (node (node (lf 55528894308389) (lf 12080783412) (lf 55528894308389) (lf 55528894308389)) (lf 114912455614601) (lf 141302345474265) (lf 1153061708313116862)) (node (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16040730831) (lf 136904835915977) (lf 3244315)))) (node (node (node (node (lf 303109) (lf 3522875) (lf 303109) (lf 303109)) (node (lf 62125695688745) (lf 117660227125306) (lf 62125695688745) (lf 62125695688745)) (lf 123709085556937) (lf 131407411765419)) (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916399583387) (lf 136354475212896) (lf 103916399583387) (lf 103916399583387)) (lf 119311441764505) (lf 140203773485263)) (node (node (lf 2214846487) (lf 15704563818) (lf 2214846487) (lf 2214846487)) (lf 46734143692867) (lf 9298167940976811344028) (lf 8523849851)) (node (node (lf 95668720124038) (lf 98966247473176) (lf 95668720124038) (lf 95668720124038)) (lf 120410282221763) (lf 107598678076773038304280612) (lf 70926620958785))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691405331) (lf 15435874368) (lf 3691405331) (lf 3691405331)) (lf 6107586579) (lf 68727060930605)) (node (node (lf 963853893275631750) (lf 3449251) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810909) (lf 138554169589866) (lf 68723570810909) (lf 68723570810909)) (lf 1794139) (lf 132507192074449)) (node (node (lf 14966841503) (lf 442375) (lf 14966841503) (lf 14966841503)) (lf 125908377215173) (lf 69825364418591) (lf 114852675792889672121417788)) (node (node (lf 102816082649251) (lf 12080021544) (lf 102816082649251) (lf 102816082649251)) (lf 7315529805) (lf 13208364209916567371846) (lf 3195139))) (node (node (node (lf 1695919) (lf 3359063) (lf 1695919) (lf 1695919)) (node (lf 30239992635415) (lf 139651399532616) (lf 30239992635415) (lf 30239992635415)) (lf 990910679573102740) (lf 139104396091597)) (node (node (lf 10404224882845128286226) (lf 3441023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956091) (lf 68725987057755) (lf 958515)) (node (node (lf 3422855203) (lf 16107044871) (lf 3422855203) (lf 3422855203)) (lf 8486466154191170060422) (lf 106390194929471084095537184) (lf 115457138711704186097745982)) (node (node (lf 7315234853) (lf 12080037940) (lf 7315234853) (lf 7315234853)) (lf 5436465227) (lf 57731273269289) (lf 3293453))) (node (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (node (lf 8120606761) (lf 131955757547606) (lf 8120606761) (lf 8120606761)) (lf 66526426882133) (lf 62129856897071)) (node (node (lf 4093911069) (lf 524293) (lf 4093911069) (lf 4093911069)) (lf 139650795946142) (lf 139103322218715) (lf 7852564533)) (node (node (lf 125905692565667) (lf 524305) (lf 125905692565667) (lf 125905692565667)) (lf 128106595131529) (lf 9445746397716005191840) (lf 70927023841377)) (node (node (lf 4228259887) (lf 524342) (lf 4228259887) (lf 4228259887)) (lf 14966972615) (lf 136905372803273) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p1499982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c2c48ab09883042c26b47e3918e1f8a61fc317075d30f62df8b7f0b3930ee012811516c52c1e3768b0708d130e6012802908b930de22288890b4530d6432846896971744193836b16961112619c7210c621ce2618c71f130130be38f8738985b089c35a4c2b8ba21672614c6f90c6e0c9c613c73916de111242cc8bf10b13096444859c910f22fc4434c1f983e2382611c71f0c6e2db45fd8738908322fc4204c21813a094240cc8291031307e44985be983b1c9c3ad47bd8b0e18dc3de4c1b88d216fc432c89310c92f662418bd898332f5c3ac4c17856e1bec39e48a9915622a260ac41306d5304e5948b950889304616f875a981f18b46054c0d8cfa0d445c28758981716242cf47e78fce014a571cae30e2517a62f48c09119a1c4a43fc88110fd3026390862f0e712f1600980f31789301e0458250980b052c5e98bff0abd300e155873c98031c94158873c96a31c945a84bff90be21e25fec67d0eb12fee59b88ca97f31ab446cc8d917ef236c4514bf58d4e18825f9c0a301a92fc65c6873c97df2e343ac4bed8cea2fae2c785be8f971e6c24c85e917d61f2c3894beb8f36104c24c855c97d31bfc0bb8b3097cf12445944bcb8e4e2f2a5f2c1a50d5d2f8e59b88548bb31bcc24885d897c3124c5efc14b0abd2f760ca85c097b7123c5ecc4130ab91f260ca86ed0b821f244574817917e205a5ebc8df112322fc4484bd591c61f3c2224b0790c2233c45748bd885e0d441938469160e11123e5c7cb11792e0e5c18bc897a702cc2354bd1844e1aba5e7c32708892f362178444979719dc3ac4b8b8f1a2e2a5e4c42f08912f1e27f874e978b0ebc26c48278f4a1d323e8c7d1104d2f0e34285be930314bc3ac4741885e13ac2248b6f0e8125ce4c0897304da25ea570cae1110d2f061a885c2977f1a142e04bbd864a16725ddc6310e752ee60ca85c2976f1bc42c4862d0bc216725dac003100a1efe46487be8fb31f6402946178c2e18541dc839297671c9c3428b9096a7023c5a947d78fae011a571cae311791ef6193859c8f771ef43dd438f86a211a20d6c3270b3a222422240dd835a06c426284c301b603741c8838f15e51d7e3c582df0ebd2116463884485ab0c5c1e4834885a70b5402482d297631d3c3a6851916c52dc62118b70975f0f4c1e785ae975b2c641d64bab87b2013c28a866e97530f541a14ba787aa0d222f3c5e7174e271c2f28a52974f17ac2f189d08bcf2aa452c85e713ad2e965d28a550bce274a5d2c5d50bae271a57ec50b15f912c6258858297472c5c3894ba18e522e225cfc6d7173b083c3664b9b8c5616ba5ccc5270abd2e5e1738b6a972b2d2445d4b9383e2013a5c8c2e10eb52e3e39c8b8d968a232a478c8ff11f209b44784b8b8a5e2e26170875c970f14bc5b58b85967a11a2431c8bf10c52e0e583846890bf236c42f4b8183e2094a5bfcb371105208e2e785f30bf2246440d891485e3014c17887e91142208a5bdc3510b7d0f961f183e490ef008400e8b7a8fd721dc3e3c0530f8e1faa5bec88d11b620f242bc857119e21ea5bdc4eb088d2de6345875896ef03cc1544b758cb6013a5b9cb4511052d365a68b329037008400f881a96e3196c36b4b638cbe2d8a5b7cae110b12db633e85a58b0e16fa2d0c5a10db616925b5c52f0eb92da65a2887896cf085403047cb8f9621f2580cb0111b12d96226890687cb0f943ac4885919e22125b1c661009d2d8633e875a96bf1a142e34b5d8676115a5adc7cb11791fce46387f2889f1d741f8875a888f111c36e844e8feb23243fa43ef88d20fbc3ac4b59858e0a925abc021003a2d4a5aac341009d2d4e217844a96a30abc39e4b4f8cca013a466c8bb10bb233c46647c98f92223a3e7c7cf10b92d362258889911222ac42d4b4b907e2d264678856968f22e45a2c8db11b12d0e59b88b89037161c2d147d38fa6206a421c7cf10852d06327874c967f0d5c23483f10b7d2cf643188bf11bd20e645b883896770d5c2344b3989b6130a59bc8db11192cd61ea804e96671bf419385a29663161c2cf4b1987962c620fdc1fb03652cbe2d985b107ae19740274b2d8b6616c41eb8342965707143144b298de61c4a593c5890c5a1852592c77b0eb52c8e2c486310c252c8637d82b70f021cea58fc3cd03d2013a58ec67515312c6e1e684d696330f343a54b17910a233c45d4b15816e02d458a48939156224a58ac19703322b9e57380029627022c2244b11854a2c3e09f84d2961b03cc2694b0b94122c2451d47cd8f9a2222584c26d139d2c1e580885e8ecb1d943a64b0584ca27b2581ca3b13da09945044b018fa6215257fc1850b692bf6284804e95f70b2c5784af98c4618a40fa83cd009d1f9610a816c8fb31f943e0c0470f821f6257bc6750b811eee3dd800295eb0eac3134af38006011c3dd88c70fad2bc632b8655009d2bbe2a884d08bb317643894aed85ce1d6a575c63715d30adc39d4ae780a61efc46487e495cb1f940294ae38e722b863e588d095bf0c5c3104add8146116a56dc9ff04ea271256ccad913fe0a144e04ad984ea09c44e24ad795ae29dc24c8a4c95af12142448a5095ab28042448a0484fb2b544ff827d13bd2b56135827113c52b4e53c8485152d2b465688ad314c212145324ad3892211fc53b4ad194de2a0423d8a9e959f1c4c37886f314cd) (ReplayFast.packedGroup 6 0x1672498c931157618c4554495385ce1d724a7caaf13ba2ae450b85871771252e20186a7128f016c2aa494580b201542aa49418d7a1b0c31049258e4a1c7c518491b924a246a49ec13d018501ae58e8a9a808701ac0214939926a2704137899c926b0a0c13689a0926318bc31b8aa6925b26b40598a06924b249453b848d135d24a622d811708ad24364b9850312192496242849b1355248e4568485116d247e18b833512252426008890892372a7c54084871371245e02580f492271884477867091d705a4475490d8992141c477804e92130274482c25304a207c40c3490187560e8c264834508ad23de1d5831a91df18840f4862891d707940c248e995be0d041d6862091cf05d459848db8efa2eea2f4c78f0bd106b637e81ac8e8311ec3a047bd8df21ef245ec47d1179233e3cb8aea91931dfc61848c78ba22db245fc72116bd005e4918016916f243446748b592122322459c901118d22c647d88be915f24a445b48ad922622d2450c9251165220649688b090eb247c457486f920a22b2435c8f7114121a64778880904b246c43a4061922e21ba022c8f310d500d647588688047008c01a402b91d200aa00cc0191049010e0118044805b008c021401b80c600b400d400f801e0182006c00d00c1002e0058060802f258400b48cf929e005a464c94b002d231e4a28016917f250400b48b792ce005a45ac953002d22ce4b18016916325ac00b48af92ba005a456c947002d228649e8016910324d400b487592b2005a437c955002d21ae49c801690d324c400b405780ae005a02ac055002d00ee01d8016807300e400b4035806a005a015c02b002d2096473801680b3016400b4037806e005a023c825008d000e41280028ff721d43fd40539142014a3e2c8a10f89212e450884a8fbb22dc3ee47c3916e1f0a400c8b710011fb645b87ec8fab22dc3ea48479192211a122c8c70489201e4638806902722fc4094867919e22ba189c8cf062520b6467886a903b233c40e480d91b62032414c8db10d1081e4148206903f20a440f47e191021f82415c88110dd205644088668ddb22d4376481391621bb2406c8ad0dd91fa645986ec862720ac18947e1905a0c4a122c81304891f7640a8244840f203410340538fd2014a023c7e1008d1f6e3ed80468f8b1f7402340038f8a000a3e1c7c30005037639780dc96971bf45a54bbb8ba2308a2f4c6ef0bd12ece3798c1297531bf461b4ba78b0e30f20d6c5d503591d0637c8740962b00bc58a47bd8bb61ef245ec6fd11792bae37b8aea972f1e5463545d98f3617623afc72b0ebd2d7e37b8bba964b1e1c5d94b238e562e5a590c58f16bd2bb62e88c8a885b1bec600442b8bae2fa20a6c065029910563958aec8453019c114417b803e05ea05cc02f0171066e018819a86b300cc1ac435b80660d6a196c02106590cae010832a808301a420a401b8036010220cc0690831105e03484168127007404944298e3e2c82213c71f16490d8e3908b22805300a45d4436180522e9a1afc03b06c50d1e01d835e868700ec1b0423180520d1a022c035008901c6038842c845f01c4213422d80e210aa053c0710851009601280a68153009405440ab804a02aa037c06f045907ee037822e82ab01bc118406d80da0552021c035008507460e881fa817b00dc05e40c1806e030205fc037017d068e01c81a2833f00e40cf40c3806e030a0c5c0290685009e013818a82af01b40ab41a1807206821a4c02906910d160148344869700a41a54187804e061a0c4c027031106160138184994b00946524c3f879230fa16ac02905a9334608c8523199f013416c4ccd87521342665c8d90eb5332636783f70dad331e1b386ac8d370ea434d862091570ea4202489d91562272662c61d09ad22664678898998706dc10d4cc182720a9265fc64b0c9a013a65ec1bd05451f8e3f18052997707a40e44cb987aa16d25f5c35117d532de29a875c8fbf011c43a87de996b1c84659c62f0e7532c626f8a62995f1b3c1e986d497f31df42098bf9186132b642e886099571c7c39d47bf8f7e000a654c1c30545329e15582a2906323244184ca5810a0424055416b82d60a8a651c8d90d5d328639184df0e71327e05989a8993b2cf45e94c9b83ca0a8a0cbc1970b26170264cc6850eb1325e0e282a2992b0ccc2d74c938c5e29aa5fbc6ad111b2fdc4464c91886e298a647c6af0e7621744524c8d867a16ba5bac2a90546042c57c46698cba2dd2333c667009a19a241ac8c71069322e2c3867d0b8132262f28bd0990f08ec1738294990b2bb43ad8c8385be27fa640c04b009219aa63fc5050e9e0bee26984d103ea042c58c804e85f30bec02d82f898fb234443e84f10e7a03fc2af4c7b85de14fc3ae4c798166122c2364c778dca1ba463acc1f0eb531ce28c8517009d31c62898515009d31be296856307c211a2636c04b009a0b42635c4130cea176c31786ac98d311ec5e64c6784a6093c08a80a898cb28a41578a40965b2cb401485b298c71e6460b41ad8b0e06b2630c26d148122be45786ec98bf17e462eca3d141609b44e84c5b946a26a414189c898b328f44d8828313a1315e4d08c5584da26925b3c03916cd314e2478431179d314611a823313f9313e38086ff14cd313613c8c4b84ce27fa624c49d08b1311e4b18060988b1c0c3858a809887)) (q (ReplayFast.packedGroup 6 0x206c5768be50e721cec03386af03ba056c1e081fd020a1f043ef880f100608a4214817a86cf19f42e885870efa1c7c31b86f706ce1d6446f88e1110e22a4663859c86cf0d4433e85d10b0e1df431b86f706ce019c4c388a7110e2d6c2ce83690e261c1c4cb43678cfa17443be871f0c6e1bdc45186af06ce206c44187cd168a234c3ad873b060223fa451c0330cfa17442c3877d0e3e18dc37b88a7114a228c443885d168a2cc42ce881b0e721cec3ad81dd064a04140ff8db78f8236da1b3c0330cfa17442c3877d0e3e18dc37b86ad0d5e103c1b3859d11061f345a288d30eb61ce439d81ff1b6e04140ed87c083ff19f42e8877d0c6e08040ff8aed1b73223435740bd826a02f26dbc3ed02562b925aac45908b604645aa4af78b1e2bda6dac00d001e00da6d9c431098936c646588290985235e40f88d69b5f1f3c3764dad885e2722168c1f505a136ae1b983150689303e27d84588fd7179460745418fd61502607c177181d36a63ac8bcb0cfa2ac26d3cbb716e62f2a147c28f0eb5019e03480670d650ba639582e90d061d6a5a7c663169d36960878584805f00cc017846c9b47163c4334da18082367e02388529b3b16246cdc62d0b39023e047844a9b33120c1a88d978b7e1b9c2344d9589e20ad439e4d93856618fc39d4be595da18dc5f28b309b230c5c6c7c3c9068936360da82929b170d441b547d58faa1f6a6c4cd8306d532e665c85b50b621af42fd8adf03151846282845882cb05943084d8792fe09b44bc4c1f8b6216d42fe818a96f31a2c1a78c1f16f1361621c84688447088c31f86ae9b07217c41e4d818e0a28326bfc42f08d12d7e3958b5e9afb0b7c3ae4d7b92d6135a642c72b190935c66b884d09af3191c2d74d778b6a1386475862681b7138406d4d75957a162455540db81b613126b9c03f06d935c609c84d69adf053402987fc9adb042404280249ad709ec5224d698c9e1d426b3c1ab0c453596159873b03ae0a4a473c64311cd0efe3ae82e905d61cf439c855d1a820acc1df87d89ac709b44f14cb1878e08ba4bbc9770016003c006886a925f1214542487189d632c2091cb8d0eb9000e1ca884d008e24bc001407b824601ec07044f789ee1f1443844ef801a0112206c00d114102e6277840c80ff11bc234807f01710f963e083e515c935861738a1299d31a1455a43e58a6635041f284ef19d2158a308c6110369357e19f84569abb0ce422b41218242157a046c435011a112229ec8930fd10fbe29e83ee970b14f45c28b789a8314cc6a04d5b989a346a6acc9f50cfa27c26abc74f0e9a199457e4d558b1a162c3df4d538a5e35126a8c6851535353e2178a849a9b0a5406b84d29a830f942ae4c4d989a35026a5c3270b41343651e8d330bf234326a4caa90cee2a9a6a3c1bb0c453516217846a9a8710bc4094d41938a34fe13289c08073003c00580389a7b17b42d84c7f8c72104435642fb8e9e0bec3a54c4195e21d3261cc5050e9e1d2c0fa8c3918fe31043278663009e042c08a84d708ba34ee1fd8c3e9a6f34dc14a4c418a0a1d3c3a581f5187231fc6208115009e2c6426b808512d531060fa85051872116422e84a907ae0d140278317188134e633b84149a6f207c4724d35886610d43dd4d33947a17bc51f443f887e1f0a698c4130cee1ab2697c99112ae1f625d7c193031e2b9a206c40d0ab906162d985af03e6061241acbaf045d20be41a882e975b193c5d68c730e9534b60ca8bb89a572aec2098a56975b19943a681f103ce16d4311862706720ff45d64d29908a1f5a693c75d0eb20b7c687430f88f610bc46f88e310b2218c18788129a4b21fc2ae4d2384ce283a690cd2114ca11f45284d2188f6120c5254d1f885e303268ecb3d0eb133fe4ee8cff13f5346e4df89e304da277a68cc3511835345e2fc85b09897312c4e24d158bde17f452a4d138b1e1a1443388dd0eb134465e98a109a1f28fc686c67d1485342e4e889ef04f228f2684c2df147909fe4fc8ac904fe276a683c2eb05d21f62682c23b19d534064fc8d0113b5340e3ae8cff13b9340613c8a4699ff09e45244cfd942e0b745244cfb80d201942b14cf98e62273467bca3904da281a187c87f08d20c3c2ae4cef865a000c419430f861e0f842248445011a0d9c1dd8cee99eb08ec4ef4cf3846a219a678c9c919e2279a66fc9cb19be27a23fac7f501bd33962c3858d19c933c613c8a3499df0cb441788350f76164c1ad4ced92a633ae43388dc99c716342c58587006611145e48327011a338a674c14d19cf1f143fe4ce580660f9c671c35b19c3000c41d4cdf84f228da66ec4e90652111266dc27d19b327644fb82791489335e56589dd04fe27ea66ac85910d91fd63fa8ae499a71cac3948a2099171cac4ae4c839906322c543853714ed322e295852f14e9320e5518a850a4e2a52635c1c516e930f645088b304e222c261bc0b308dd0a2661b89c10512268261bc27704ea2672618ca0f0c62282a611c213042e05b2609ccbf0c41300602f83fb0c5223bc0e34be98e4a1c8451443ff87fe0fec18d4bbf827a03025ddc3ff06bd2ee62c78bbe92bb2d7c4ae4b6d85be0b9c4ff4b5f8eba254c641496792ce2c765608631155d2bae33a861292d704e407a496795822554557496398862586318859c92bb28645c489fc92b321d403089558b12) (ReplayFast.packedGroup 6 0x1ab2733c16f166139961d584d09cc71bc43898b170b45398607982a69cbf18c42cf4d9f9b3e105a72ec851082d393e31b8e4f0b39309e31786f9184d396e44988e1119134662178d189cb303cc26b4e578df22e5c2758e55914a394e42e8c089ca32f5c3ad41ad89d6123c19386f7035a16743718e4f8f9a234c39c4e4d910a2182675c23b0a790bb621b8ceb1bfd067e0b5819e840f1b8c3ac419185da1a0c10f8191040d020e06980d50106030a725c0a308b139261c4883b0715391e32883370c42100418d4e45855e27f2721c2c70545363e56f8d8e9c8327f45188d2d145138fe08b8029002602a271ec1c50c4d38d6129824f022a38d271dc24f1c730b0c162804e9c6f094c12785b10b6604541eb8e3583ea013a719c5e10e251f9630c81f30fca2dd2718c2a7099e189a6cbc7390e7a18f415a87d6975f0a94154811903ce013a25ccb3710be12e4234846f0d161b9c21c843b175d12e659b885f1b2d0e1625c802d070938be41588e29c5b1bdc3cb8c8e9c57122c68c4e29893a115a21fc3d90232013a21ec43d087d0fae41686fd0e52130c6d9875d07d6049403b80fb040a014c3f38ae50ff21f0c6aa80df0482219a713ce250a2a31c45b182c90e9938963a7874b05962d8a711caf1059e1d3a5dec45d0b5a0952473c6f70c822ef2204c6f711cd03fe05c855d0abe102407f87d892f725ec006800b001e22c2710ce1f148e1e1c5664e1f8ef61e4c5244e1d9be208f43e14e1b808e227c3224dbf813a029407b48579b7e134a048c47b0e02024470c88571791212e1ca884b0ff125be4b7800d001e002c4344411882213a459f4e19829213b42af4025822a00926c2c97318e5265e1be8028860f0c1c6c24005800a265a46cc00511b1236e00288da966b001459a4db5800a36d25a7c005169d36ee0028dba98830014620498d800a26325aac00516a90bee00282fa9aaf00146ab4039800a00e25d6c005175931ae0028c6a80af001402b4945800a2512609c00518252436002890c80ab001402a4037800a00da02cc00500b100ee002803a98e700146394669800a19a2638c00518e12dd60028b74997f001465f4c67800a319a5d8c00517612eae0028baa96c700145b14afd800a2bf258fc005163d2cbe0028b2e95ff001457f404f800a013a57cc00515f12bc60028af095f7001457d4e1787ae0d1270ac7290a6e1d62709c4ab0199384614188689c1f0f241d64e0d85c222c2705c637166138260f281c68cf319e43f34e07821a03da702c11704a12cfe297855c8fc301b42c04397967e0d541cb87e082e305d40b88af2972b2e54225469d8d3a23ea35dc6bb0b01380e2eb8351064e35ca221c12b002d091621b853708d5057e221880d00f2057c1224e0185ca1f626ffc7290a6e1d726fec4370a4e11aa6fdc4eb179937e621788669bef13446fac4030c4137ce37d8227056e323a6f8c23f086a219a6f7c4db0af537b63908da29bd712045e94de98df21394391873c9bcf10c427284488fab089c20986b283a7074c579401b8faa006a6f2c21905fd378e0e182f30551378633b8c1c9bbf04bc0614ddd86421f0a408c1951021376e2ff871c9bb314ac394875d098a0b6c06b82a4904313cc39c430986120e4a090c53102410b063e288210581375e2a984d09bab12642f447c98cea163c3e44cb78e560bac65b4dbd8a4e2f621dec3bb077a2f32608c5271b79080e10181df0fb123ee0e1862291e71cac608459b90ba1ce45a488670b361112004c71f182d001e0568143019500160048007000a22cc47d88f28fff34d43ff817a91f709b447d4dd38b1616343dd4dd18e3e19f46474dcf8b021c6c2be4dcd8dda205463c4dcb86a22fb26e4c42f071e2ffc5ed4dc780be0bda5d7c5c301622eba6e2c32906422bca6e1c80d119537062c78c1a9b7f0fec26b41338266055a645c78d0a5e322a6dec7a117b1302e0bc8c0a9b77194c328804e9b6f028c1284d83809601243374ae98df62ba2663c8650b852f961a885df007e170c5becb7d06dd2e4e1a8848b007e31e46c1836e95cf0d541ab8ae6966b0b34167804e932f1d343a582cd059e2cd24c6c74d0e9616c408c8b9291b70b241658c73009e0f5c3a548d9987214143a7874b05920b2c1eb804e914710941c4483b862a0d7a41bc4250b0920c621b88129023223c2e0480f854a0aa40f382d890070a940f382a88ab30a941538211197511962f285890cee16741b4cc8906cf2214452432b981e13ec6b684d31202135a180c78b0ebe2364644425b826601b2114c98d001a002c45641ff8b1a08dc40941a98b1a08dc433412b8efa1c7c31b86f70b0e174433e83690eb607fc09585bf174e236c447889100420f04442885d114e2cc439d80670d5e04140ee87df060220440d4822882571df433e871f06d21d6c0ff87590ba2161c31b86f700660d9c1f6812b114e2294443889110ba2cc42ce881b15da1ce439d8307078204140ee8559065620dc1ac846504b50cae1e0815b10621efc195843504b7204c12d89788ab300cc6db412b8e3e1df433e83690eb20fb41b380330eb607fc09585d10b0e18dc37b80670d5a1f8c3e3884f1076200c2ce87cd11a61ce41de85590081200e1f6830707760d64297804086d319f42e885870efa1c7c31b86f711be23744708887112221744548b310b3a))) (q (q (ReplayFast.packedGroup 6 0x2e4b9800a801f25cc007466992e619a2638c97318e12dd64b98b74997f25cc65f4c3b92e630ea5d8c97317612eae4b98baa96c725cc5b14afd92e62bf258fc973163d2cbe4b98b2e809f25cc0274af992e62be2578c97315e12bee4b98afa858307841604e07854e0a8c09b8e069e7f25cc2838503009d3cf621b8527071d127e24f845a9e7704446db4f3988fe2ca2797c0a31e5d397e2c48e5e9e6f25cc59a874d03e60952206c973001e1032623c9730aa2154c6234f35958e0b845214f339412065454c4c758db61b6433e85db18e93cc62bf858307a2029a71cc9731c713cbe6db825303e23cb608c82d69e5713ac61946bb92e60b2c164829d009e2bf41d184d48d731ae435d4e8b8df21dfc74544ef92e6003c2774f299e521e3c3c88a9c9e532a7c3ca8ac29e4f1e3c3c98a42998304fc6604f2585c2291a6c4cd8908d914364b9850d0a22013a372c6e51c393c8e241838e9e431d845eb8e889d1f19f47478aec9e331e2c67cc2e10ec131ce6228acd0e462a52622c71f0e522a4a3a4cac50e3e2b1a2ecc9731c46176457881170e9209420e3c6270c42084c0e345d992e633e43a682c71c460b346388a231e2e334c5188b35079618843488f190c4e084c7048c73143a31143848a2709b61b8c36c8253011611245a488bb0bb21c0c5164c45892211ec6224f1f8ee2188267cce231e2e33e278ec26d13993c6e10881c69e3328ac3988a8e9e2f25cc284850b166a3102711c9731c461d2a710ce211591357e4b9833f1abe16bc2d9892907b207cc02742079126238444a88150cfa120c3c4852f040e0e3a78ac52f18193c4e0ca85df0b853c461a8848b1b962196432846e9e1f25cc1d1804f0a02039c2694ec5826a3b12786c13f1e0d3c2e2728c2e9e130abc4f14f07826e134a782c0ed054d3c0e02e805f05fd3c0634289f29dff11f4468885917993bf609d80889df718ac20386cc9b3f13ac29788bd08f610bc38f88df11ba238c42c886310ba21fc5e68bc908d230bc39e8b3f065204041ab86431b3d32c61f98cb09df30b9c11d8262985310bc23e8c2897df1c7c5f78c2e9def1c7c6178b8d17113bd609589f49de71b3c778c1e300dd3bbe4798b8d1cd13bb643388dd0ec53bae3908bef18653ba64f18c89137d3b9e16c82a2836b058c0da4ee586a21a145d34ee392e60eac1d180ed01e6013c3f280569dc312bc38e4edf9cd23b765c68d7c9db727846be89e28e6b0c9c23e842f0b0e0e3c39a886092c316244b04ed9864e11f4217858706a2175439a8861111e0e3c3aa85be8e6b22145a4859d0e6a111276bc3510c622e9a76ac3271da70d442ea8ba699eb33d44f04ed188f6149c2ae4ecf885e3b366e187389d97099c4fe4ea784ca3a9a764c13b05ed00b64b9802c9d8f01242914ec5810e03d2761c9e313be09bc4cf4ec18baa174452c4ebf93ea279c4f887bd13c936d64b9800b1b6930ae1328a0e90e3161c615427b84f627c21bbc87114ca1394543437586ea0ddc1ed4ebd87e60f1c1164ebb85aa1364268810d07aa148a75cc53d17d93ade5238eb584da276a759c47b085e17441a88327082636241c74eb192e60034007800b115d3abe75389de8073085c4b980389d3727c4727ca3f1c8f09e44e9427b936609ec51f43e58efe0f92671c42f19c51f262ee87c88bc31bdc2f041ad8baa06b2232c62d08c9258e30689629b2b1e2474d4c0b8ba236523f5c63518151a9637f87ea8d4725cc084804e8a3f1a8c02f86a48a37146c025851e87cb1c7c1f24ce38db6338a70ec6e91c39166e37e859a9c5b18dc7164c278e42309a705c6f71c9d17863c785e082e3007c0b84df38f2e37ca573c03315cd37463be8dd088cb1e2c2324d658e4a359265cc6471971344e3938d1287330e647234e038902380a5f2c48b17c935be0328d6e92c71bdc4b14d2f923234ba6d3c7831b4d35f63958d7c9b2b1bdc70541ff8dfe07fa6c9c7251b2933963928d9298171bfc60541a98dfe06a206dc73101b50c461888ce49803100c6004bc38b1e2f0a204c5d7081130ce37b8c329b97176c6e54de78d0a3072643c6f91bcd00263c08008811b1c0404649538e56254a0ebc72b190d05960eb81649c1305a470440bd810e02f2756c973001a002c00788249d533aa44ef4eab8116033a754c9ff1d4f09e44e04ea592e60034005800f11652d9e4b98b668073003401c4ea394e22b346a98a82980f0aac6034ea189d631a274fc0110302319a74ec8eb05453a6e2978bca9a6317ac6984e998e3e2e2a74bc77f185d16ee2dd88c8835b161c0d64e9582d2061a2e9c2c70ea1126e24d85d30f221c4a749c82d09853a462c6815b0b3d0806346842704023a22747cbd70ec13a365f8875a9d1713ac6174cad8a5e10bc2758469195a30ba744c5870b813a1e013816c9aa711ec6a94e858dee18c42c488bf0b3e0aac0b7824e999719dc6658c889d071c6422b4e818f1a137c5d08b8d185d2e863c6852b174139fe324874a9cfb10dc29b838e923f0ce448f41298eba04a42354e7b885e2eca73cc6f9057613d439e4e778df213cc19184449ceb0d4425c883c9ce702a41284ae3816214fc23543ef90be2d141f745e18c6e17845714e71863a16ba736c6f91cd939be46f87589cdb237c46e885910ba1114735c739063a2e6a734c725055e1cea1f8c3e307e2) (ReplayFast.packedGroup 6 0x3d0c4b3900f0efe2a5a813cacd157e306455b5025955a2b145db8abe972f372c4468b96972b27c44f489f31b9627921cdc39b00be017417b4b2996521bcc5ca50238b1e1702810ca6d085e29fa80fca6b0b1e29a280ecac92037276c13a8a149f5b13ac7d64f339e66273a80cca1f085e28727dac79115453ca62ce873910af3ed4533439b80be3ca442b82a1073616ac2f68fc4a02f276c50a82731375405662188871122403437b85a2a027277450b8273137940464438891201a403e6218f43201540365538a79154a294c1a88bc2a017168c4b189f302ee2752804ca5f159a2a1455c8aa306a23d0c4b384831c9a11ba803c713200b1bbc3788aac9ff31c7c3938abe8b9b17347fc8ac88b9b1dec3c28aa087373ca42e6839b1e05388666b827d1ff9387e70f8e209ffb2af45558ab51592379c5b98962925f2b2c566892f15461e443778713162e259a674cc431ffa3fec7318ce915793fee553868515490e6e42b80ed00ba00542a88aef07360fcc1a2837d06fe1c2c7fd90038f5215ea7fdc04f02ae11640418d6d02fa38ea2e6cf29002a17342ff85f904611736794805f00ba3fec2e682fea003017c7fb4fff95962b345398aa30f223f227e3cab5165229a22e6c5fb0aa21a5c7e385cc9ff73ca400a834905aa01341e78ffa9ffb1d6c46f888716b6168c3898aaa9ff7135c268829d0a8a1544201805f0ea23fda7fcc77f153d3fde0378ff58f6a1b4a7f9c19518313f7e52e8fdf15893f4662189311f963fc47e883671b52237c44388911e8616745538a79154a372c5294367955e1bdc5518a5f15822ae44b38367172d3fc64988ac715662aec5548a7f1fb21a1437b8ba69fdb3f9c7f68fef959a2a0c2978aa09fdb33fc7f5cfe902563ede7db8a789fd32a642978a7a9fcf2b1c53f852f15393f961a88a7c9fc728fc7f0c9d3050626ca7efcacd15062afc5508ab7040e372a7eeca7f1b832b1c5598abb1fb21a146e04fdb958e2acc60c8aba9fb32acc1a88a589e533ca47814fd7958a2b345418abf155a29c4550862d0dfa16745b98d949887310c553858f15493f567e88ac70efe2a727e8c77d1fa13f4e5518a7308f62a127e8c79515453f3e563878114853f366d48ea19d422a127e5c71f0e422b027d1cfa315853a865518ea114e53e8e55e8a6f1f462a7a7e4c4eb17653f1e2d5805f09a61c341508fc5834605b27ddc79b158e29fc54e852f1f753f0e540852f153d3f0645d88b9110a2d144b3871f1b5124be551892f15953efe0fd81f69f7b05f42e5816c9f772b1c55d8aa90e922b0c2c486f10eba3ee65b9859c9bc3220c3e68b4511821c4c55e8de115953ede2978a969f6b13ac54b4fb38b12398a09ac13502d93ec65628acd15922afc6d38aac9f5f299c5398a6b14da369c5374fad9766309c55e4fab950229e453f8bb714f93ca63818f289f531e5c3ca8a3a9f4f1bdc37c8a669f4b3e947d389a9090e29927d3c47b090226ba7d2ca7714c2124c4d54fa389d6309a7d0cf4d0ea13e7e26a829d0ea13ca679485ab0aa2017c38481a302da0a842694f9d940228445078a0d172e28227cdc9ed13f227dc4fa89f313ce27946eac4eb1ba917362d5801503160f241e784d5080a0a841a385cd02d93ca638486028f373ca45628ac90f362a827ccc8bb0e26284c13489b8881f13ac51d437986f20f3c0c541db8e3e1abc356873b185e103c08281db09ed3e5e0768115054d3e4e076870709a6153c23a8473001610347c98f9585fe0a927c9c00b004638e4088811512ee0334140896e8887110c0304f91809e0e8c6094f8f8c46192c65f8f059c723c1209ac21505fd021e09a808701853e3655b84e515153e2e1a8842f06d6210c3764f89892211fc551854315093e1e0c986890b813dd60068f749d73163c75c4f85859a19843a64f8390ae30fc26b4f818a0a355c3a5864f169e042c08a8f7f90ae135c61f845c9de31b4c1048ef09b1f304c65f8d8e9c3f387c5228781159512c621284b08293090c406401b8292052c00d449f8146127a352c6a50c5a0da27bec8d705293dee3eb87f301bd3dde7b98f768f1f1e3c5634f79841a1b4a7bbc13f080608647bac00b001e22027b9c403027e086400641ef8daa1b340f7806e900320043ed4f71801e002c00688b69edf013c1a084569edb06041294f6b919a2d427b4c1831c6a16d2787c5491e1d3d9e2178b069ecb027c1284f6393a209d450544c789ca131a7b0c6c90d8607da7afc4d309a203b41d1804e9ebb0b2465e4277850e09dc4ff425b8b0a096c2bd4f5b8e5e1cb45104f598e9a1d2c28b8b3498331a1460c8bb88cbf1d3c3a5865f166907060e0800c9eaf0a0c4d54f558d8e15fa7a9c2a7026e03da7a8c265146d3d3e13289e89e9b0b2c164804e9e9728141708a369e930b246c24e278f5e389a7a3ca0504e228da7a2c1b9054530561938c149e871bdc37d89ee9e831a4c34a800a92e7188431382130d2613ba3f2c9730fc910fe4b9843e975f25cc5d74e3592e638d271dc9731c750e164b983849c4f25cc7134e2592e6389271bc9731c6d00164b9800491b325cc46c48db92e6236a59ac97316692d3e4b98b4e9b7725cc6dd4c4192e631024c6c97313192d564b98b5485f725cc17d4d5792e6355a61cc97318712eb64b98bac98d725cc6354c1392e6304a006c9730019)) (q (ReplayFast.packedGroup 6 0x3ea452187991539422e1bd83cf045d42167c1813709a233a66e38c3e8ae7421416a8ce91f3e1d2c3b6857320660bfa844c42f183533a62b982d52066009c67482fea10f123c53b4f29881a25ec13a84ee9c671dec4504b17962e258a674cfa705aa40cc18e85cf15de25ec752800f00163ac411888b510ea018438586311ee2256444187cd166e2304674840d0bfe17dc00b84ef1d5a35d60ca8af699d31e4c79c4573a10a0b54819802705b608641798211041a135c26880f3053a03b402b875120da0c742e78573065e013c0fb816f19d235d42fb90589aeb3f2c7d385251f5e38cc6ba4ce99f9617fc2fa8ce88ae714942e785731e5235d482ec7050c09366e5608ac720e62a1455c8a5f11062cdc6e54d759f96387c7d790371b361d7446f888716b63eac79c8d749e533f2c29285431faa1c3479445738da61c543da85430ade15cc82e44959e721254526505d8086020c49c828914893d9e1a88f668b9b14947d3854b0a8a24bc56885cd0eba237c46e8b5b10ba1c4c5378aab157a2b247958a9e9b3740bc7e0875d11be221c5ad8fab1e722aac55e8d9b15853f065428acb1f822c5c79c502f8dfa1bcc555472f8e5e1cac3938a288e5f28c43978ac09f832abc5608ac7176e2b2a3c7c78f15961df45614f89810a40ba719c5251f6224c42a18fd50e1a310c81c8e330eba237c4438b5b0b3a4172719c525155e2b1c7c48fc11c65421616a84d121071dcc17c5081958a291c3d08aa097d32fa4517872f157d3e8e568879b14de2b24540842f1f4541fe5578a7314be2ae439a8a849fab3f545668ac50f122a82794cc431f4e41e43ae88df11ba221c42e907d12623ca283ecaad157e366c562507b92621cea83ccaaf14e6297c5668ab9163a06b4551507794e22f9c550507594ae1254535507392ce2b3248bc2310696004c48b506d86f60f3c1a5505d97ce2a5a818c3cf0da52d9e025804d05ad0e6e1b983150461009e1cd8f0d001a2d9c7439041004d3a1e2d5905a804f2d9c1cd8e871e1a00341798f83053a1d447e58c3f09a21494076820d0422086400a82db063a173c0138705206241743bc8e2120da41c65668ac50f16291a836d05720d941762e7905ca0df28f415b89eea0db3d0c55789fb158e29244b38ae1119d41767e58d0119fe1d7482888df110e403a818c705002a1c5471086050676013c0be81f69c4317fc36983cf0689009e5b38e871f060a743a8839b1e1a003417982db063a173c70f802720720a246db8e209f7b09c450a4e218b9e0c7470f8e20804f2d9c1cd8e871e1a00341798f83053a1d4470f8fcb187e134429280ed04220b6c18e85cf20b605bc013833b0bea013c81b8fbd20ba09f45b9402796ce0e6c7438f0d001a416c1798f83053a1d4461f84d1041a086400a8345009a0f3c30586d3206215bc0b7852505b6173c013905f88b2028c82f906b85122b2282fce1f1f960a245b9caab15962af43ae8b731cbd2d9e1cd8f0d001a08445b3905f0b5605b2788ca5d157e2adc5418ac513763c4450a4c6198c22752834c62f191d1e3e3bd878ea0cf1de411786d30f353c460598f10a0cb419437786fb13ed419656486f513f1417e820905ea0c7089c51e505f9d0e016c82f837d00223e0c8178458a0c31bc42d1505f80b600540088345009603d47c150539262414c556505d95922ab455f8da7158940c610682191fe9397e37b8e5e9d0f0e6c00a90311d0e16ac7b9905b001a03c409f84d5187e0e8c0e2818b0c4617c42fd86a6a0b70854826c1bf02d93dce17982f500193a1e818839b002a0b6c18e85cf06920b54118804d079e38f4268813f001a2d9c0df82f3209a3dcc2ff8e8720b314947d3904920aa415c5568abf13b62b142328a46a0af1df47e750559f96310c82490510eba237c443859d1262414e55f862d15893dce09f800d041a0bcc0df8b671ee63a1e2e98e869ee70b6c71e8fcb1ee633a40b7816ca09b06fc29285cf0bea17dc7d7870d02da009c0b785d31f4e3f2c70f904d0eba237c4438b5b1f563ce45618aab13b22af42328a44a09b2abc5608acb0b1240ea815cc4320a2168c8268883157e40ac55b505193a22a945538a0b1bce413e5eb8d2ca09b168c4418b45209a412c4e9504d8256379c55d504b95662ac42328a3ea09327745668ab915822b1c50b8967032a220c59b8af6a07b280c51a826d13913f2e7e5903ca07f27741428a48a0630e6c81f85ab206230fc820800d027e4104783800ca08f24943958a2ea0871d743ad8fe70cfa3fa2047c08f0dea1c04537408f95a23e645a4827d14de023c4dc4281945a0a044d15041843208443115031a062410c09f9040a08b1bbc37c8a6ea08713540739041801a2d9c108816ca07f00541a482d5009640c2716d03f13ba2b345578ab914622b045248ac7044e19d41578e2ca07f249481ecff9159940ee29285a31cc6220c5a2875d1f1229ca81ccffd159533a66218fa70a4a173c30186d30ef21ed42a18ce90b46220c5a2875d206f27745248285159533a67d38a6714f22abc674847f1ff93e9e7d38aad0dfa29c281ac9ff13820a0c4d05031a06240ce09f813709a940c600880f509ad40be08480f4a05b27c44f489ed13f627d44f2820717292b5e56b8a5b1502120c54f4fb58b9a2b2c7da8acca0572d146f34bc1950a2ae45e08a5ea053) (ReplayFast.packedGroup 6 0x1e345234f938f021dfc51d47738ee60be2569c4771d8a13623b9c77315a5369675b8a149747414c5f48fa90e722344443859d18b9248e007800d001608a443a806112461e443188ba312a92b4e0138ad300260c5c17e4ad39cf6009c1ea83451b4a0bda242c79b20a63ddc666842711761c4c569859d0f9a234c39c8aa1090a2a0a213d053084d3dde8028aab0dee2b22783c7131176217439e8a47050e26ea17ec2fd09b139ee02e8137187e13626d2c37b043208343b487090e061b4c3014ccd95562b247058ac2968f299c73d8aaa9263222c3e687cf11822b3c5378bcd1501069e4e9904b1549048e10682190a4a3e9c16d85cf02462ab455f8acd15923ec42c485f50da62adc4ed87791832069c81d4123841a086402f813f0a4a3e9c26d82db0b9e24c42aa85690da6414c3c18faf0e72048c7e04931841a08647d384db05b6173c2a1870d1f6a15cc7fa89308ae7310c39c88d11196221c5a290730b3a3fec3ad4427910a217439c907c85fb043414dc13701e9009e16d85cf004e15cc17e8ccd0b56410414d842706723c3419f8341168e3c1c85e8059115e21bc440871f1b7217e42f780a70d4e188c0de804f0e2a3e4c38c85551b4a1162783cb4720822c347af84d300b206f414e862303ee1b042e486a6968f1dcc7bb429b9ad20b24165829b009e0f2431344278ae641047cf8427027e0bfa213cf9f0ae6333482085ab05fa009c16d85cf1cca2c342688f07116a016401b803b110222bc1d190b3183e0df42f885fb081a11dc75680170f0622dc33e8f39168e109a7cfc77305fa0bd42b98ccd208216ac0138e65161a134402c88b311620e8c60f90ba9c2338e412a4ccd999a3c3484682fe999b333478682fd1f3e423485e8573004e1dd42a8897b1d4a2b7c3108d9106fa011413389771c963842846d0410ae5421651e826513dd415e5088a43202b09944fa4f9f9e1a0bf42b980271cca2c347af84d309a206f414e8d910ea20df41bd8f9f0c4600ec01b84771102015c02c8eb105b6173c3398f1b081a1dec21388df16b642842bd86bd0f653e7e2b982fd1eef3d7c719c1bd0ee2188a666c2fd0ae6009c16d82d5206639642688ccd0c421dd47bb8403001e38cc313829b0ea138ce33985250b9e08c445a8059115e1c7c78d840d1c66109c86188df0a862d6c5f382289e3717fc2fb86a6999b086456f805685fb3c342b99041199a0bf26dcc00b1b7133367868573004e1dcc82084d3199a03d40248f1b0c461dc417e454d8016103400788b50a9a151c45b90b5217e08a2666cccd0015311e26884d31b223e24846476d843218822b9c0270ae616ac80a908520ae311c3a5875105920b2c02783c91f3e1db417f4c47804e15cc2d5908520ae405416d85cf188e0ce419f8f83218203cc457887510de1c843b98db90bf217bc8644db9910201644578525114238cc377875d11be2d6c389848909323dc42a18228988f009c2b985ab210a415c80a85cf188e17e42f785fd216636e417f50c9916222bc4408875002e0114412877d218f35d4862cbd71bcd36e672c8aef1d4a25ec0078eb11d5a13bc43a80171aea089c3cb86750c5e36e2623c0270ae616ac8429057188d430e4508881116a22dc3ae8b471e714306586909d09a1311e2e78c47202a0bfa82bc05f0422083461f8e5909ae015c14e80ed066e415a85ec00b07f63962623d015063a0bcc85e85510a8e15346238ea5001e002c7588f7115a208a43c988b5217f10bc7e450bd85e64054586909d15de3ca285dc271081935ce52b89d5156229f46b989b4a1732afc50a8ab71a5a276a83bcfd515822b345398a5f158e2ae472b8aa29f3b3e74538870113f13e7637d86f913cd09ae83b826b1f3937565668ac114e62b2c52f8ac71baa2a8a85bca271c82270a719cfb50a8a3dd4007800b1c663ac285acad10a8a003c0058f7108fe22d23c7d0af14e51e0e3c78acd15921e0c56250b387920c5c0c550b1953a2a6454d8a091aea273a82bc1f7009d125624a8a349f9f3f3c82b8797149142be52f847d150942b65608a5f158e2a1455c8351085e163c33a8c1aa1571bcc3778a70a15302640444d7386a235ca853cacb157a296c5408ab5214b379c1a890a397ae2f0a84ccac10c5e2b1a849ca1913fa09b44e1505f946e28cc51f8dcb1485405602e8c3f206535ae13e89b91ad627da5f2ca411bce28fa574ca49137a0a1c56545738ae642140138f8301e642742688525053a1d4407682a11e1a0b6c18e8ae905fe379402f820d00ae0cc419a804f03ee428c2aa905f0e0a1c543028c4302de3f2c2e786d30312101c6db9013212640545418a1514ba2adc4ed89bb032a2f9280ad0150f02237c84c50938eba237c80a9016a0bf182c29285cf212605bc82f8188a147150c386908b0e0e1ed4369860095d313442e782f315de151c0078eb11d4a22b443a80610f321c842c486310dee16743e688d315d225dc6db896f050613ba850c923200d427661f831700b10d9e5668367158d3d0e7a1909c9e033c044f84ee58c623b9284fcaaf159a2a1452f8b1d15722e9e1a88ba6a13b2ab437f89f8a1373ed4497875d11be221c5ad900715562af456486f712c1421684282f8a1331d8c84bca410d0a28fa84ac27913b9424e2b6856f0da5424655f908f8d0a2ada842c773210942361be84589f53)))) (q (q (q (ReplayFast.packedGroup 6 0x173c7bb905302463aec280804f21163f2c3c185a1188615cc2138ab7158a2b3446e8b608b43173c84584d9053a0a843868fcb0f06333416d903705fe08340fb816f0b4133365558abd0b1233322d0c78320a640fc6a48f770b421f3449888d31e8e30bc23f8a70a07f3f2c81f875b11be221c2d08f62a1170bcc00784050d42180a841c59d0f9a221446988a50d5e2b146198aba8247048c35dc2f30aa2003a2e6c113062e023c01385cd1e7e41ac01385cd0a0a044c27d83311cf61aec838c7b51fea0bfa35dc7090c0d17360898317011e009c2e68afd0d7641ae0de86268d771734047802715fa13fc1ea834b0bea41b40898315062e0c7473d82c91d0e173c17f82db042208347bc81f70ef205bc35d906193b2284c1368a448d77310c35d90511cc641844418b451b8e2f941428491139d1aee5578aa314e6124473145cd804e0f541a585f5011e044c18b831520da3a1c1be84db063a173c2e68ebb09b21404150804f15ea1aea833cf6103ee3de43609065880a003a35dc29d05423ddc16d8e1f20721c3c81f8c4305b61aec828820d03ee05bc2d188830f9a2d1459b88d317ca42e41428c3313a917360478113062e0c548368e87004e0f541a5831d027e048c8208adf0d26003a091c13f05b6173c7e585cd0246003a743c2f305ea003c2a88697080911d6047802707aa017c743805701e6022423a8bc48bc31c7c2f04e7b827e39ea17bc05f00b63a1c2aa8bc500ad044e01383d5011e044c22a8f3f05ee419466d4faf9f963eba832ce391c2207940be82a701e203cc02b82fe9feb017c8458f788d770bfc09d813f08ed0cfe71c8250850f0a1c5508ac90f3e291a17bc08f004e0bdc08982f50d760cfc02184fb0a0e055c22a83d50b563fd235dc027022613ec047850705ea055c79f845505ee0f541a2837f1fea1aec825c1f104a13fd670886ba8d3f154434f88aa8d7703546b54287850e29143cc8a9e850f1e443c98a3a8227009c17b808f07aa173c1b080290b560dcc2f885fb02260a1c280804f0d761da682081bd0c46189c1d486a68d7713fc3c182db1c761aea143c2870ed13b2602c86a69c671dc445a47698ed2410417e8e330752189c15084d89c6741043878477027636d23b4c7cb0ed1265e57e82c90f72355a3b4c2db0d7709f45658abd13b22ad456190c714250a6e507862f14210a1e1ea8e3a8227009c1b080290bf617c41bf85ab05ee023c1ea831d0b9e1c2c3b481130a0238cc027411385e607ec14d811315fa1aec0de81f682272b4417a82f309b6148c3cd80ed0226136404183a91ee6002c2068f71116a10bc143476987aa1da427f8e3b203a246e13e8abd13b22ad45618a4513ee1c8431786751be51da63b483608eeb06e461e476985ea0f543ba891b15fa0b243b48d569237148c6b5811301051dd61ea879d0a461da40024771885e1dc217ec4c90c42100c35342f788a2265a047c08f05f1095e4648a1e811f023c013829b0e06095a14dc4c90eea188212bc08f004e0bf412b84fb0052265c1bd904105ee04c43b4858284af009c04782fd0e160a6c7fa833f08aa11442828f3f04ae1c24832808f2082009c1ea84db0b9e182402186910c42188c1d481e320ce246c76480d084af009c04782fd1fea3cfc22a829b067e1c24304829b011e16ac348862303ce095a7fac08f053616ac01383d50052265c1bf8ff520820bdc76481312077034c6b54ff58ed21e7478b852285fb004c1d582fc8f971f2c7fa8a9d0f1628ea7fac7890f1a290a3e5caa3158e1e84524456984ae356a2b3c5450ad2159c7bc800e8deb3f3c37a87ca9f9f29bc5658a5b15862a7c3ae8b6917b51f2e38988b9168a1d7452f8aa30f962b1a7e0c501009d023e841808e8a9b407402b854c9f333f3c8384f27989a279278fc42f184d31d65258a6d14c229cc534835118e9371e5358dc714e53c264fa8c0913e53c1e23e8bcc811f023c18b8fc1004d371e6f38a688f3b045c08c8254811f0be4047879d0e061c2414d833f0c112e565ca89f499d32afc52e8a83156e372c562479d804e023c73d84fb0f3a371c845479d9cf60bdc10c820d0ed21b4a047c29b0b56009c2e78029132e0dfc2f885fb011e0be237ac6f50de6279a24bc7b9000a336a169c16d00ad0a0624b847f1355023e1ea8c1f09b60c7438582d315fa13fc2858ad1011e022c56c8a6f157a276455a8a131586111c5f18d74811f1e7473d8ad105b60c740ab82f700be08441068c3f03ee13641558b3501ae3b1468d80cd18a20a0404786e30dba0a5440e8f988f3b1de4002827d153e2b0c3d08a44850f2ecc4d4828714690b4e1ea8c1f05a639ec7c48ce909b11dce3b98f2715861e5c522477188fe2eca169c3d50e161dc428082d3009d1dce5238ac90f3a2b12169ce7b05ee084410681f704a60b4a3b8c3d5063a148c7d181170232095413e476d8806003a14dc773004e0a6c264876d027e0bda14dc2f9004e1dcc14d8ff50662115479f87711e3d246e835891b1432268c1438a2c9237246c39282b10e7a3c1c42e8f9913ed0ac61588f089e3f351c78f9041099a0bdc764808900a9401639285871c153fd616a83611f83004c17e4fb1944a2d4451e429b87aa0d2c6c883450a0e1364009829a9f5f3ddc8298fb10e7223444658887168a1d748394f7984323de27cfcf931542) (ReplayFast.packedGroup 6 0x13ac50e4fff9a9e3ffa855ca2705be28fa853ca31159a292484c8e689fcb23245114d61945a35848534d4f9a9e29ca6fbc5491bee13524c0cff50eb1095e4c088f3145e095c511422384461f626fbc12d0b0107061d48df68073070401c4f29a00a3ca26fac3a91be9377e2978a1e9baf377c7c44dd592961342695cc4d10d50b4e1d4854509a100e6311803905a61a9a1b5cab114ae34ac7f2836a98ab2a645bd8a50937331544ce448d94f62f4c4d9428185022a04537848113710a061408a61091a26a2073c0e7009d362e2a9805d1bae134c1e48c3f0d22375255aca01141228142098d8a903f28b455e8a5b13b22ad45408a45142608ec2c7835105ba3c4c14a881f112d42861a88f12a11b28041c78a0c9b1728046c58a0c9f93103400682291d623f2445a508b94d229845328f231495411682290ab159141ce56c9060a0e329dc2758a608a9b15442a6506795b23e8a400c0cd1ad505ee400817aa07f40fc50150639652040c5d95055a0c62742378c6f114cd40fe16e8a34a07315247d7502589d62a62802c6210426189a7facfcf0cfa28444a98a2a9f9f289c4a98a0c8887002c7588ead001a110c7ba4fbf950629c44fc8b5313753eee5178c851599377e02d86a71ba9311e26883a908b2311c6ef805b0d4d03be07780549f6328b45558ac9156a40145614faf89aa15f409680f4890b414c7bb84849f5b414c7bb831d05aa13442a3879b15a23e8c5b090071176221481288570b3a25543738abb14d63eb454d4f9b941604ac5084f478256290a242cad11f4612143cd87131176221483e826b8b3a215a09cc26b1f0604e422c4f4184d63e0c22c85531f113c7e59a8d5a9e23286417089fc9d0f070431141bb8376189a6eac0e701de37540274e7b8d2a3d0434984ef1d4a09b44bd4981949228dc51d90471301384e268813909ad37866c886070d1e18826efc4d3188e1a8c0428dd59a8e015213bc86904ee228267aca83156e0e3c52e4c5198a233d26daca7d15361a7c5b5413982723e22668ca5d156e2a0c3b58b7b17ae1d8a24ccb9305ce3342089cfb51eee297c565907315461f3424c81129b3b03544848ddf01a135265578ac1159a41cc5708c329a130df41bd857a9a0728bc55b8abf142a1a1420a4cd199a228925c9cb93141533464b08a289727283c61889548f733424512476d9b220d141ea84d08ed728bc16f8a468d771a1447946019c3e180234fca2905be2902300ca2d14260b9c81c447582ee27e219fc50506c10bde27d836084d71344623805d187d044e4609006811f3ec439e8c3318c9009e2e7802707aa023c089826b00260c5c3508e7b05ee16ac19983390bf217bc381833f08ea0bfa2e6cab314b2275c53f8a1120422e4c4db45738ae619f433b8ab08ae72acc3428aba8ad72e545fd8f0888eb010c26d82db176e0aac14e8e39059213647ce8cd11f963e6438c87070a4a15ac06180d31e221cf446888cb11222d146818b94867f136c16d8afd009e3f2c07681170a02136470890771faa14947ce875d11be2374448885d216242e47848c6311c621fc51a905717b628ca17bc26b02260bdc198905d011e044c135802705ee13ec3508e7b0e060bfc38a8ff485ef023c13586a1062e044c01383d5063a0d2c2ff85f70b9e1c0c17b84db05b60cfc7d38f9908e9159e2a2840488eb41247e59053188615cc213888f21710cfe16487150e990bde16d8afd009e3e9c076850109b23f54292905484d7044c047802707aa048c13582f70b5617bc60f8f3f0e061da217bc26b004e0f540898123011e36ac1a4834509f6141c22a8f3f06fe0dec2fb876905e60bd434f8157001636d475284ef1c260a0c4b7426b822639ec38182ff011e044c01383d504d616ac60f870308aa13ec23a82f684d7009c1ea81130246023c26d831d0b9e0d241a284fb08aa14142fb833f0e063f5482982db1e863f2c2b98d00824717e42ff83448227023c01383d502260c5c18a86a11cf6048c2d5833304d62bf427f82c91aae2edc007856700e21ee435d876b0809159e089808f0d4239ec09185ab004e09ac57e82c9176e209c17f426b8226048c19c83330b56023c3508e7b062e009c1ea84db063a173c2b3826b0a02013c2e687830c021bd4280804f0eda0bfc5dbc211041a07da3b6ce3904f91bd65378abd14b62b0c5408ac908fa3c7a300c54309b20a8414e81f7041a0bfa2e6c2f30d761364150829d1f7d16863178a4284d7136c16d85230f3603b408b84d91c22149435d8fcb1baa3e6c37a8fcf0eba2b4446f88e10e1a2d6c454826a8acf048c2d5808f02261a8473d8315062e009c1ea85a10a02013c2b384d905420a740fb86cb20cd1686091802707aa023c0898317062a1a8473d833920e20bcc743800f07ea107426c810d0a45048e04781130d4239ec18a8317004e0f5426d82db063a173c2e6812309f61414198879b1eee414c03886010b421c347e58faf15ae24bc7dd8ccd1bc21c4c7d588bb0a5e21746178aa08d430c5c313904115be0a8426c813f0ed9048e013906d0b9a044c18a8317011e39ec0918afd09fe1a843014b6192622d845338a6f14da2edc5354b61a05e24c47d58b470ee22af46ce8ac28d43168416487b90e991686179800f0aa21a842024123811e044c73d802707aa0d2c83685cd062a0c5c26d82db063a)) (q (ReplayFast.packedGroup 6 0x1cf20afc54d06920ec40b385d320da009c19f8e59048e0c742e790d117f637dc801815f1f96387c0ba9037040240f213acfcb18863e9c0b7818702d20a8c1558e1f02ea40dc2d188830f9a2d1446984d10a4a1d6413a8685117e2ada13ac27515790806876842f18863e9c1cb903d21da3ce423f88bb118222e47319063110a224c5a2885f07de42e400f89630b3a2e4c01789931562190c63d82010fb10e5e5228ffd05c2284a0bacf631555057e7d3828b097e183471e8973114222d441280610056006401a88af110222dc2c3871f0ef61dc423f8f39085e398c27a8b291176230445c88c302ea1f6c02387d710ce224c42f884d02be0e5c70e4df78a9a180a5fdc0f10a9213522a6c167004e0cfc72c85990b5615342fc85ef0bfa307c021804b049e2fec2688d710e0e04cc0418c66984f40946134bfb855639642e9870321a2442c7cc84d7053e37dc2e7855117f606340b688b31c1a43226fbcd331b7234f41708f250df228d26dccd330ae63f2c63a875b0df2237c4488ce89a7b280c37c8a149a672b3437c8a7297f7173c2a885731f963e648818bfb191e307479a8f2505c232cc69988d115ef224457b4c8f91be2374448885d19d22ee46598ab297f728345088a1515ee2fec659477584da283a2a8cfcb1f322b3455c8ac713ba292456090990cea089c647454d8b56059c013833f0ba6153469e85f103160f3c38485510eea0c743869066987b19dc50847758b9218822a8c5ab1a7a1ecc2f881671cb2173c2bd8df70a8a3ca47e585cb0aa21dbc459886f00ae38346dc476fa09a00322a8c881209a3dd22a6c5ab02ce009c19f8e590ba60c742e787750bf6062c02683cf0a9a15443b78c3d09a2152c77886a91846015a778c7b51de23fdc369910d00ad30f67e58e1f15a23ffc7e3852509a11dbe72c8e3d187915460b38027067e174c3ba854d21a21c3a2a6c5fb03160f3c80182871b1617ec0c583cf0b56059c72c831d0b9e13443b785510ece15343698ef1001a4436105816ca007151c801477582ce009c19f8e590eea1822885ce3d00b2427631090050d4d122652c8ac314da29fc2448b288eeb16ac19e8e391c220a8c15287750d450cfe1e482d51c7216ac15182a51c2203cc35181bd037242720b3c1671bae0cfc878907297471ee482841679bae41cc0b38ba31ab617dc6c8910d06892e8e83981671bae2e8c8858d5a928f017c4a3510b8bfe048c1ea8d912215443e8098feb9f3e311c12b8db512ba1a147f44ba39bae2e8c3024fd186ce3f7c7f88feb1fa144361ea910b96ce094422990fb9c261162867c05700b201542214ba39ab6059c5d184551e7e412e8258252a07304ac5124ba386fa059c22c8ba321f9311e68188df110e224485b90cf12c640aa5d1c167067641cc1be8459014a013c04e8ba31bae43dc6238707128a252c6a34ba3a0e6059c6eb82f7094a303c5d185f720712e8e8398167094a303c6eb82f7174617fc81ccd911c252e8e6eb86051ab641cc0b384a5181e02946eb82f71c960dec38a825a82cf356c8398dd7046217dc2ff834921ee173c0b3831d05aa2e8a815ca0b05ce41427d7c8d11196221c4488b451726105485b4ba3809a2d9c7ea8fa7049e05bc0c381690c4e310c7168d0320562e8c5b690b482cf41cc6eb82310bee17fc1be906d21ee009c1b082d5069201340258b6702aa093c0c3816902ce004431390391f5e147c2a2821b0885375e8398dd721f61c547c05109832a09944e250fb9bae41cc2fe802921e31c543a5436b90822244858836b17862ee48788fd914fd43c64488841156a43c40ca8351139542b68568a729baf16ac87d8dd708aa094c6ad510797f63022761cc4d1d85375e6eb8d5aa20b340c56650fd9c263e0c61f805d1f11375e87d90730bde17e487b8dd717ea43f2881ca41141e440613689d4a1fb35c487e4bf5a00a07045fa4dd7a0e643dc2d585f90bde17f487d83411bae30fc02e90fca1ff2774524826d142d43f67c18f890e3211626ebc3a9014e1c64383871508b2392c12780a51bae0b5c12d84d303ce252c31150fba0e616ac60f85ab16ce43e61278d5aa1ef1c0c83950f593a628fc1368a0ca1e709b450550f194ae35d44e350ef93ae290c1368a109d97270c76589e0a1db272c51b90eb84da2812843c045116209b44594ba9885e11ec5d45081914a1aba7d4cfa9210134866908a4d210e2982874d02514d141c68388a82a1cf2b142758a9ca04b409455b50e584da280a76ecedd16a1438e492873ca1c3291486fcb51171a23ca86ec67d11e50ac6492873d056228c44f080091431436e86990d91ed60a12869ca1d0ee2287a142c28521a5436651a8771146d435e5f48c6519d1435653887711505319639e873918ca18bc5158b511485434e4e58f39139112566968a1284e309c424a50d18a861342693c72b1a4d340e85c8bd71a0509d64ea8275141d42ee5188ac11572277450b8d4f047606542c790bb0fd11aee54c8a230d7628ea867ca4113aa0a0c4da4d619ac22b2a5a1c68516862dea866c4a71c953f1e56b9045219a3f1c3898abd14b629bc54086850b1e3462866c8bb11722d245a2875921961a1455b8a7b14d237ec54c50cb957e29f454d8dfb14d5431e3ae869f0d0a42aa861c62f0d5d42fe7f48fce99fb33f451850bb91262f0285aca2f1446) (ReplayFast.packedGroup 6 0x3c414f81f10e060f2409183a902ce1a740ce80388d3b0f2409183a900ae1a7431146e386c243c4364c55302ce1a6c364802702ce032426782d51b220df422c8115101d1b26013816706c203242fe869b2166133c15481bd0e32203c08a8b548aa7059c01387510aa632f47af469d8d4e3c6c2f78d908aa7009c0b38c9701921a742a98d2a8d3b1a740138167192e0d8437186c91cb21c1486746e38d3a009c0b383610bde2fd4364c4cf05491a760138167192e0d842fc81670bfe364472c80c900b2015c6b884908d37135c14f86268aa7154c0798de32179181e5578ac104ea2b322f0c8d11196221c5a289670b9315cc3ac456f89a2134c1e480ed009d153650782e1148112ee2fa8de089370b243a8449192ee25ec1328ea4868b3ecc4aa8631068912165e58677194506763b7819d001911fe0dc816c88eb0dac46f44739f3a33a45f18fbe88cb2acc3be8ab888a7295c55d8f15153510d65348c2715650e6e1198eb886f317bc2fb823086c3032466d434588ea276a19fcf351421088e51f82e11419082e8738a6c840342345024175838a0aa2064c167004e03240ba83d508aa3cfc0c8ce39193638420bac1910e32064438281910e0e06440b380c90ba605d4105802708b208043b68d910e0618141a2804d1ae2155402f840304450a264c9895b14ae2ac448e89b513aa39d46b94277941628f4170905084471c540378e208403027405281750e060802105c1910e0a03240c884a5181e027405280270e0643340b381750ba608041a283cf04b61ec43024201867617fc71c804f1e8a433a0c8c1670192082c1be8453044636441a2876d009a0f3c10086071ae2174c0c887090b92155402f8ff70c150806064820b06fa059c22982230eda0d141e78d911ae2174c2e790cd0a8e182c6f09037120a151c7e58525040205bc70f82891592291450982e116e5088e2d583411c21082e0b385d30192009c2e78459014a0274105822302ea09dc6c883450eda35c402683cf067e1c2438685c92002155219fc0c908b20294105802702ce174c11181750b9e027430582779eee0c7419d8e39009e0a8c15281b9037a06dc07888a1115e016438689228447082c0648459013a029472581670ba6009c18e85cf02ea088c19d860684473ddc71c804f054606e40de88a100c222bc4568869104a21d458b849a8417032422c809d014a392c0b3802702ea082c19f85f51b220d143b68d71079e09dc2a282230d92096a19fc02702ce03240ba860b08b205d404e80a51c960c7419d8e39009e0a8c0de81b910ea228403090c1002e14942a38da715d1082e0ba860708b202740528e4b067638e402782a3037209da0bac5ab068238ea064c16701920f541b0815f9c7216ac12740c9804e059c19f85cf0ba639640af837d06f208c40c585ab009a06440ba85ef0bda411425b84bb02aa2fec12782ab04161c243c18fcb0f6603244408045002e22bc4598875044e19dc83440c9819216042a28222819303247b6420b9cb21a6c794417582ce009c19f815f06fa06440ba8719096d064623984d082eb057c1be82310b56059c013833f1cb205d42598c6682eb009c0b3833f21a239640af837d046216ac1bc84790ba6173c822860902ea064470f839b114221bc41288b710ea082c440439b97f60804268420b8e26163c5a142018a8a15bc10541918a8e13420bacbfb1cb238f402c8f2882bf059c013833f1cb2174c18e85cf0a9a0d24118906d07363e9c026815f0bfe17dc0ba8201219e1c2c0c842019c7a11941558c4320a63e9c7d482010b3a1f3444288d3114a10d44ed8ab7158a2afc5238675191111961518169049d10d645f8743050f2c2c2758a6a84033ea462190531f4e2a945568aa913a228f455388570e4219d41138427210106467d388b5104a018400b88af115a22dc2c3863708f630946fd41759cb2174c3818bfb219e38f46218fcb0a3e159c22181bf05460aac2a881551f3215cc0d3821b031a17046d2888f10ba41ea0afc54d0462059c013833f1cb2174c18e815f0bea064410082871c7a173c0ba870d1f961e6c7d38ad11f461214803858911762d248654287914222d40308017115e22b4440849109d61782100c70902bd06462a6823102be17d41a4804d02ce174c7d38027067e39642e78bfb032208042fa831d02aa1ecc81b8d090a8a088c022887500c2005c23288b2844700340ce81bf0b92086a100d0d11f5906460b38027067e2fec86882310bea0d241d88e590ba60c742e7869b0e1238f434e8f710f0622043108627114222d4022802b003200d400b88af085e11fc38f86730356401c83188c11172231445888a9168a0fbc0c88c7b0445057e2a6816720da009c19f85cf02be37dc143820084eb258c57088be8403174c18e8e5906920ec41008e3d009a09d42e98e3d086a1ed4105805f1fee100c75d420b801a1dbc611820b0da510d602e805b0d523fda143c54d004e059c19f85cf063a174c72c83490762057c6fb82011c7a310c8368aef1b161c2c14384d1086a05bc3714435886a2b447d385a31cc624c45378ac909d62a7a371c00d0d321dbc10587670da510d65688aad14f2215c5a342019f4e228445a8045104a015c030802b006a22bc02c8055115a161c3c88be7092213ac7e488bb1cc61b8c2198435169221740b884470202))) (q (q (ReplayFast.packedGroup 6 0xcd402d805f06720cc409c85550e1a181209cc339094a04e219ac52512b20cd4135854b0a9e003a135cfd504d525662a28549001d231612e88c51f5241cc381895892c3417c5204959918a00e418b8d7104ba0114839895900be1c1c2aa49598a4a0c5c6b8800f0a960cd4135436b941213ac501426b863a173c382826b1a6641dc2fe904884d73f2c18e85cf0b92237c46e88e3110e224442e887f21720dac8298fa7188609ac617436b8b9e2244858831d066634841b58ab31a2a29a48128bda918b097483987031f3200e418b8045004e41cc12e83351189245e44388910b3a4032462c3171ae21514007870309ae03b418e85cf0f3e1c14434cfa72092069c82c82771b4a04ac19f479f802a17bc19b851f0342013c364c1b7043616160f682a28aa718bc881433586720cc482e425da0e6154c12e9073066a1c0c1fa433580720c5c19a90730bfe17e400985850696012c6bd4585a0e61c642c2469d97d23fac3cf4585a0e600e418b8045066a17cc2fc8525063a173c7a0879f17d2310c5d1895d1a06237c62386f7110e392c8054335a0e60cd42a9c7ab0e950fd67cf8acd15461e645244335a0e617e42ff83350696013401c83171ae21c0c12e87070aaa017c38a8552866b00e483983171ae21c0c26b80ed008a0974013831d066a013c2c284ad093a0fd4809458580720c5c26b80ed066a013c8398d710e06011412e8027063a1c1c2c283f59f3e0fd22c2d0131c9633fa1fac7530be617fc2fc85250b9e15542a18e390e2a0a8c0f183f48a8709dc7fc8d012022237c3ac856f0d921a7212ed0730f621d2c01c907304ba0c5c2a485ff0bf2150c2b8c91709ad150e25290fa84bb00e418b85490a8a003c8028543004e41cc38185f30bfe17e429285cf09ae03b412e85850ae223147d3886920fe2b32434cfa71886253c55f8a5d14e22adc4348a82929f1e0451e8a35146e28fc39a8a32924711f424089a6918b1ec418e8335009e08ac03686d3219a19cc7a18d01213e1e04461c9ff0c0f271413389e288073b64519425d807215242a2800f20e61ec418b84d701da100c0138703200a3f2c2f985f91886150c2ff8525002a0c742e785850ae2230c7d3834b009a3b9c15189050556022c3038277207a43b412e847d14ae09d452e425d885e112c42a8b4510be20343ae8d4504ba4232461cfcb0f620c7419a804f04561b4c339806d219a3d0c680909f202239ba2c2c31709ae03b42a48545001e1ec42fc88c320da1c642c248c38f6217cc00a84a5066a161402781a10d961afc66148c195ae3ddc4608a2d15922af45558fc3148a18c476f48c19eee1c4c80d88bb117222145a28db51182426c4b08fb691831ee44b0876a90d73d542be48698d0a20023cfca31159a181c1578a488f0f431c3ac47858f0a2b2c522878d153d1e163cf87870f0a28ea3cfcaa30f3e2922400c35108fa42223dac9e702ee27223cdc0ab1001182e198860a8f231d742b78bcb067d1e3e50982e114891dee51e8b8914151d9e0f2824e8dc7068410d46c99e021a1455b82b7147d1a7613a908e8bc310bc1c74553801e01bc1fa44038412154a1fac3f508061b4a2b7ca411712283a2a9c1b7042640c4027436191222dea022cd7103824014007403986c200e43bc874b008a134438183c902463e62022c3610e0600e43bc874b008a3e620cec78f215901160b38361063a032401c87790e961b2469d8e59008a1c1426b80ed1ae2009c2e785f90bfe048c0268ee7037e00342a585451a0240a44418b37033a2ae452f8a8506a2253a0cec77f15363ccc5dc8a98808b173c43a886b115e22043be86fb0efe005c45685f90bfe17cc2a1806110de209477288b680730d840b38039033a011426884d3218215bc61f829f0e0a07c402f8fc4808b0d84878804489e329e45298aa9155e40341038a9686f32ac45608a5714fa2a6c55d857303b7081c5bd404586c21c0c0b38361033a00e469d84d701920aac0228705053e149418e85cf03b60de47a18fcb1886181c2b9875911be2374443885d20f641f21bccfcb0a4a0aac2e785ab0bde17f40b68707031a0de423a86fb057911d67e5902686f327ec4f88c1913e50af67e58fdb0aa236a4647910283b700e40b380c906c2067469d84d701da333c09140458e0634ec72c8875115e1c8429285530089067601c836102ce03240138751033a43047a2856e833b1c0c69d84d701da35c472c8525063a173c7e582bd008a0a8c0dc81bf009e00342a585450e0a06747a190531fa2310c19d8fd70bc21ce442b820b2016220c4458b450f9e3f320cec04f1f960c742e785fd0682010c83b80ab1a42030c38c857301a21d6423a8fe2808b3f2c69d8e590a4a0c742e784bf10ea21ac00c8035115e005c44086770df618bc0ce90cf12b217dc1bc87cd110a21bc022844111a6229469881da833b396444085cf0bde067215ecfcb1a7635c4292831d0b9e17e42ff85f302460ec42a982a3037e00341ee854b0a8a340474d8f43057a27bc4fd89e513e627a47808ed6857b3f2c34e82bd20221b8c46f8c9913a90af67a1899b125625a45608d490c0e4024542909f142e13c415e80b70d121f62371d01111be1d643428d228d3b2a6c5518f331831154e2f98e590b9e21d4440819d904a01147f988b080730d840b385530dc62c3426884d31ebe) (ReplayFast.packedGroup 6 0x1c2c26c80130072043407a805b00e20f54291804f01ae0ccc00a85ab09b6009c18e85cf12d61ea40e687770d8207dc15581da86e7272c53d8a7d140a065481141db97d2207c09c8adb0f263ef209cd04521b60cd2064c0371bae0ccc30480371bae0c5c13584d9002600e408680f5025a01c41ea8523009e411419983150b56136c18e85cf019232e456f8af50ce61afc0f385831c3e04e419a90db1596438451641399c3e0f540868523208a136c2518e3f203a095449284f10561032626c810d01ea016c02e84db063a1aa406490451c3e0cd486d8d6081930f540868523009e3b1423b85770aea128c3698e3f03da09546b5403782721c0c01c802701922bf47ae80270072032457e8803099a04e424a80c900e20dec1b9803915fa0b246ab877904d60f5426d80270eca0a8c20281b7006d057e5618a6d20422eca064c13902be01c401c83d5004e0c742e7849506661c2c06481db081a159c291440d8a02245c02741db89b61dcc206419f83b629f209cc15f0b5601c4135803907aa009c18e81390bfa307c859831509b20434078804f20d638ec0cf82c90e2a355a0cfc10d009e173c2918707010e147c00a81a1002602ac0cf84050d92003a0cfcf9d0086136c20385750af203342e6819f14e211cc4918a82833f3e647e5856b0316234446988cb112222a45a28961056e15442b9875b0d5a0b843178a0e8273057c01c86e30a8500de199831d0b9e2f1409c833306fa16ac01b819f08fd150e01c83d5004e150c027856781da2eba2a1c15f04d600e4013849506e60dec48b851f0a861e7c2024543804e00e40af84950666245c064878300e209ac1ea84db063a173c5e28543081b246c19a4139881a03c409c8054881b10340068e331ee1150e7e5833306fa1e0c8228037203a40dc0dc857305460aac278873c892b057c304418b8e7a1ce478482bd056e16820afc07104d600e41ea80270bf217ec0af90b30316005418a8baf0d2e068408680f1001e013c34c822b1985057e2d5807104d600e41ea85fb2166062c18a84d9021a03c4027815f092a0b246ab86c70d7a00ec7b044959c3e01c401c83d50bf642cc135818b09b20434291804f20d63f2c18a801509b6009c2e781a1024619cc24a8ac9159a42e45eb88c4892b13c424a8a3f157200244f844f191962d1413e8cd70f1e1d6a24ac495111e217413e8cd713ee0024522449584fa2b2c4ec8495157911464e4819514050af656089f300122902091c4d901e2048c0ab8cc3001d076e55e877114d5055e20e856682471b2c115906480e341cc381907304d600e4038870709f6048c3e585050a0e136c18e85cf02ae059c00983170662136407a805d213a310c7e58fdf1fe2382c2784157a0e600e41ea80710e0e13ec09187cb0a0a3cfc22a84db004e0c742e781911e8624f46218fcb1a92109c46e8fed0b9101c6839803909f6048c3e585051e7e1154283845104d60f5426d80270b9e16ac2fe8339008601c40b380c9122e147c7e5880301e613340788707068e3f7c816808703b6101437d8057036e1dbc0ab82a3031a03341558fe3057a1cf47f388d115ee440a0edc51f068e10147ba800d1d5a08a47b88573002e21bc43a858f03b5048e839826b00720f542fc87070246004c2ff80431b2213ec2828f3f08aa141c22884db004e0c742e784d910d23f2c2a18ec501ea04b4066910e8a87010c078808707ea055c0668191202609dc8768d012022150c468852f18662a6a434d07300720f5443449738b0e2dea4b5c69115bd1a5e34b87770d8e10122f4c01710de17a443a493d9e7e245e3cf906a918b291c55b8abf164a285201dc1b720c900de01d803708ed1e7e266880284d741cc381803907aa41cc3cf886504d61f2c27f8f9890cb17e42ff834a8f3f41cc381803909f614141fa826ba0e61c1c135469d93ae2acc50881951fb509ae839870304d518965f5835110c917be52b8a9b15623724535426ba0e609ac1b3cd5b0e2a001217bcc4f13ce1bf44f7426b8d3a41cc01c852507aa17bc17b894706ce0d241a585f705fa09aa1b3d0730e0a0bdc01c8f3f0f3e0cc42f7869d0a4a136c18e85cf129618946218fdf06ce0de42b98eeb09e313c4552479f8072132c01388c48c4b00e42648adf0c4a06f40b342f78bde1a748398039099214941ea84db063a173c17b84fb12b20d2c7d390050bee35246218fcb0b92109c46e45ef8d3a41cc01c84c90a4a0f542f785fd0f3e252c310891704d6062a48bc0390996009c19c8f3f118b200c0b3479fa0e617f42f7869d0072132429283d509b6009c2e784fb0a0215142a4818b213a003c0ce8fcb0b92237c46e889110ba33a43cf90d71b721be481f90b68d3b41cc3818707007241cc2fc83d50bfe0d2c27d85051e7e115428384510246004c02185f30996009c18e85cf118a200c49e8133019a1a72462c03920e617e41ea85ff069621a679f845502462bd40f381e50ad11bc64e38a0104da28ca371c4ff132d15c681786f114dd153e4a0874c866b4354564413983720aa201cc039062e41cc878813909a109762568e4a827341cc38188c504ba00e418b804520e6009c09c41cb8152241209cc139066a0c5c18e81cb0a9e17dc7cc85cf10d1153e02d85708a97310c48b41cb866a0c5c00a80130bde147c26b896b0092072c0aa86e28273)) (q (ReplayFast.packedGroup 6 0x776393875911ba226442e88df110e3bac72f8963117e0d8c1e081dd020a0f9c6948308825b221442e8e84820f04b4083806c839b226442e8c33039a0d8a2a1c685148115065138685145113c604e845c897b12f40c18afd1ad112f60f8864f03022cd41d181c6897728ac20a8a10896f152426944b1913a2382251c65909fe1ebc3a5449787560a0473284d9021a36ea24ac4ab15b912264c3894d0a8110662d486511c690fc62c885be87db0fc41f688a711222f0a135c0a504d50eee3e3885306da0dbc1dd841888ef13ec86640378b4e00da239c4270e921c7c55b8a15148e19f478c44278eba1d6419f867d044510160268f68873f07a415143979e7e134a1bfc36714b90df61a8838f0b8610bc2284367949613ac52843458466279485089be831b063415440f581ea2bba19aca5d06a22a0a18ac2c915f90a162e9818315f90a061d5831b0c42100484e427d9c7a07140b683a90c46085c3534271971e1d6a135cf3f08b9087626984d101da0e7c02741cd89b60e34268419f81e62c3440182a509b23cfc0af81190796148a0c6c0ed0179062e34a88fa82cf4104654415f89fa3f0209cc3a90d261882091c68d0fc5044e3428c1a81eb0e9402c40c9809a3b1a063c2a5054e08440e440bd83e20b62038c1831c75009e01b8705006e1c240134039801e03c426c4027806e00e4013850507aa01c41a585f509fe125a038c039004e13fc01b85ed092d009e01b826b00720f54038802702ce004c18b84d9021a03d409680c70976182c836834b1d760df405e40c787aa0c5c26c810d002603d4386812d063a173c39780c709f60cc47da88c1125d031e836834b1d760df42fa80bd8f66160a013c039004e02f479f879f017a00e41ea807109f6009c79f84550322136c18e80c71f6a173c8358fcb04fa3332063c0bd006e00e41ea80710e1a13ec0138f3f08aa064426d831d0b9e12ec2fa811315ae3ed47bb8cd91f961c4c45d88b9110a21745a280c7068a0af455f40c79f6e1dea05ec0711eee00e41ea803704d6136c18e85cf05aa0d2c2fa870d0f063aec19a8501009e41ac091819f1a92414c61788d1110e2d6c7d589551e72299a038c039004e01c479f833902ce1e7c01c807109f600dc2f8833902ce1c3456b8f3f0bda16ac13584db09b241ac07985cb08fe22bc2f488a080e300dc2f687830be209ac01c83d509b6009c18e85cf208a42cc26c810d00e21c341384071809e41143c1906b1f961c3419a86f521b20a1445d8b4910ba062c39c8191011601c483a8c0920421222038c15f088e324a01bc0bd06ce00da01dcba3155d00de038803705aa00e41ea834904d602f426c8afd09fe142c00984db063a00ec3858ad1018e3b1407a812d0c060d2c1bf837d0f4a001481d40c78ae2173c164906b104e2d843bc874c807700dc3018071006e0b5401c83d5069209ac05e84d90026142c01d80f500b613fc6d5834b06fa2b4c57e84db018e2bd40f3854e818f2b442b88349002a0c742e78c43039a1e144988d5b000a2cd47b0816f0b46031a01dc0370c0601c401b82d500720f541a4826b017a13640788afd059241b46d580270e9a1af401d82a2817b02f438180c900e200e41ea8037069602f44328fa70692004c1be906d05aa09ac26d831d0b9e3aec26c850101ea0174096909d0b061cbc3bc8d491a0615cc7d7808e819301c401c83d5006e02f44328fa7069241b416a8dab04d6136c013831d0b9e3aec26c850101e2013c835851f080a003c0db851f20a63f2c6218f991a92109c2b981a7111e22942e0818d0436087484186af155102f603880371f4e00e41ea834900260d2c1bf837d20da0b5413584db063a173c75d84d90a0202f438580c91d8a03d409685830ef21ea419a8fb121a643645a888d116b62b3c06982808193009c01c83d500e200dc1a4826b1d7636ac05e82d509b203c40648602824733343908abc81931a5c3d4800f0d321dda05ec03907aa01c401b834904d63aec28082d509b2004c1a5837d20da36ac26d831d017a03d4569805d025a160c0648941213903262e78fa70ef2352409c8600818f2d1c53c40bd80e200e41ea8037017a0b541358ebb0a02013c83584db063a173c70f9037072e40f43b890ec817b00e41ea8071006e0b541a4826b1d761404027906b06960df46d58027063a11dc30184d9017a00542e78e1f206e06841cb81230d7a12c4063819104f900de064870300720c5403880371bae09ac064850b062e13641ea8865002603d402d81fb002a017457e85ab213a073478f81f6862b0324381803907aa09ac03880371bae0c5c19980c910ca1c1c00984db0b9e136408680f500ba42743978f9921fe340c18a8c651b721be4206cb6d14390c562b988d1119622445a2896111e642da065c7190e2a3cc2064c0cb006e375c199803904d601c4064850b09fe0c5c26c8ec5002603d4096870b0c120ccc25b80130f4a010c002879a81971c3c01c83d50b5600dc6eb831706660324009850b04d6136407a812d1d8a13fc18a807115a612f40ed80ab01950dee5b68cfc8197010c06541db966a093a064c0371bae0ccc038803909b6032438581db208a0c742e7877304e30cd41388a6f14b628b45228a811dfe2d42138d0d921a60dec5a88ad5119a09c21bdd0d921a63dac38941db806e375c18b826b0192) (q (ReplayFast.packedGroup 6 0x9c03f8a2713a62a945588a55156e28fc157827904ea27c41938a6905062b744d9407f80a61de487b85cf220a014c361802720e61ec438d877921ee17e42ff85cf0932115c26d807f13ba292413c89fb15ba0a0c4de407f97d21c1c03f86f7011e232c5a280b19b6a1a1412b407f94a601fc1a88a7880ff2a9c85185aa80a743dc83985f918862fa42ff85cf08c2014c51389d3154a255c4c88a9915722ac452a8ab70dee1dfc3838fe914f628347e7823b11be2374409888710ba10e421d8e5f11ce364c0b8405388c243dc83985f918862fa42ff85cf00a62b3484887071fde3342029d0f721fe173c83985ff0bf243dc230876b125e1bdc6218be9097e1c1c03f8361145224744ad899314fa2a6c241852f0efe2de40298d5b04ba1dfc53e852f09060d444ea899312b6247437b89b5051212e41928883119610242bc8d9316d61f5c46f8863112211bc0c980b10fc50d8625f85cf20e617fc5f484610bf243dc4978c430e0e01fc37b86310d0a25541fa82571dde237c1b08a3680ff294405c877f00fd255650f8b7b112623847f2492f955e289454b877f20551dae23090f720e617e42ff85cf1f4e1dac5528a9915722ac45348a55156e1dfc31883271e562b844aa476ba0e617e423090f70bfe173c1fa90791a06126683985f921ee17fc2e78707093116ae55387b91bcd12667d38be9093216ac52b8a5f14a2294c1b3892f01721dfc77545ab9a42310c2d58aaf14f2248c7db8d188b573e9c19385ab0ed629f454d82870f6714bc45e476b9f4e18c4342854b174e23448388e9714ed16ae750888912cd12666218a6514c2287448389851292292c5338a73123614bc464877f16f223742d5893c88c341cc23084fb094a15ec22b86c5004d118687b90730bf217fc2e78461144e2a9455c8ab114d2295455b8a3f064e1e04157827482072d240818bcc88c341cc2fc90f70bfe173c383846109311506193900e893329345418a7d14c229e44a0832706e62dfc4b144619f4e310c5f48461217615044ec876b16f6223c449888509321034217832712d61fa2081c103089511862308c4317d23e9c85d854113b22dec4cb888f145e29c43d98a1493b3271c52b8a4b143628042178ceb1a59265e5bd888f112e224c40c88e10eb61d8c233842f1db2219c4b5ca0b04762892233ca1d1406114411d826308ce1fa22a0c91b125e1504342842f06a227544668a0e92832a143428a7c927b310c5bd888f11262214470875b1b8e0c9c4b349319e0227ea497ca570d0a297a491cffb155d246e535868514e523ee44888fa922f10bc81e48fb96f61bc227cc6630a121d2a081c10309f1233611d853d1e2523162758ece918308ec39282af1cd20b747be48bb9456270c5e88a18917309b44eb48a583e2042c02743c58b960e8c31043c187820f12450c9ef0b0e27c2200c40107fa0c6c02c487382be3c3c26848698b1e2baa432c3a911dd214e1ab882786aa2c5216bcaf903ce0b5a40fc1310276034a3f8cab3154a289c87486370e4a1ce23d9c23b1bf11e9681087a51421111e3118e090b6910ce0be824e835b05f47e2415d997e04e20a4c5870e4a13ac39e88d1110e0fa446587d310b2123c1938b33035a111422386430dd610cc14a829301f605740a447a9855e1c9442e881d1cd20a4c3158d668f4b08ec43340639322018c4c1479f801a003c0304287850e2afa3cdca27143e286c80c838e8f2729a4530897314951e3e11d8a14808b0eac022426b809209aa3c2ca3b16a2288a0fec893115219fc74481fd0d5d1e0e57a88808ef714143a7874b058e2cd41eb83cd0eef384c22e450b95e2142c3b9cafb0e9d1dc622c84571ada3e0a3b2cebd045a0fdc3104749837a3982389c72b19e51c3e0508c0e8e1b03b466285608d77377c35d470b9e2e388a384cf3f08ad1bd60958a9c89f3011c43984f88dc72b1452390dd145d043e087811104a11b2e27e841f0af51b26536812b14e11b1e53f812b150512ae2558e4a82931f5c69a81490f751b0632586008d7b061c0b485ec86270d54189469984220a9234bc08b179108a62828bb11cfe1d2c5b18c3b02163dfa0eec00f0451051e3938c9881ff396445a40b9949a14bc528407f9206260c52b86850eb20774851405386a2136c79f81cf00a6237c46e88e310c6224442e887f1b3211bc871855f0d1a047c07f405386a21c7c2c38b790eb21d744a98cb70d1a16ac029886110f61fc405c855f00fe051c68345ab910a2174473857880c701a4031898706a20dba2bcc2b30b5514ce211857882471c7c29985351b2616ac3eb81230eb50ace32182b31955182e09c800d0d2a3a1a304ca2716a228fa301c15f1ebd18061d18e3c8beb22d427588ac8be3067c77e800a8bdb15841d186268acf0eac09c818b00711586782804e8a9f108c2b342979c3215743e083e110a20a5a20bc2e30a9d0a5e5728417028a15820dac40915c215da093c885103a10243ef87c110162b940938297036a0a522f4cf3f1ebd173671c85708843192c1d184210676140c1ed44ef801613ba2e5cb350ea116ae6c98d068ae30a9415180ed0ae115e632580270acd15de32182b91955064e0c9868d1d110f161e2859c8ae306f402745678c960e8c27e83da806300cc01885c28aa3079474a454f9cf238021f4c3290c821672184c3e90611) (ReplayFast.packedGroup 6 0x14f45bd4037806e356a1e3c00b00c10df61f28aae8207249c4cc8ac5155a29745418103051f2b1433e8acc84af2aa433e8aae81073afc4f7405387b219c201dc89111f60dca01bc03b006e020c8398719080a1c2201dd0730e06020c83980530b9e095c3338027069e3f54716803b0ae63694095828e86cf15cc33a8ac084af014c3028257004e0cec33881f31c69095e029825720e61814254834f092a115c22d802d0a063cfc04e8367049e38d40f387650502189c1c183a906bd0d9e0f9817d0502433a1a7c4fb05d7129422b4083a1ee020a15aca6b056a292a174c9cb04da28da15aca65172e2982041c25701050a3e55d89d71422413c25d40c196fa16fa041cda501062fa4839837d0bfa014c2e784bf056a030469990ba818315cc175877d01820a3c5268a570b1e2762147c57305d61df41478a29138639043178891114e22ea053c5fd0e2a1c64202815f09a215ec1f983c7014d0a3e2b982eb0efa155c2a9828f14fa0dcc5eb82e8851f0a3c88142eb94562aec536858f0df20d3a15acbe920ee3f54690843b0ae603041bc858f0c5e0d9c4aa82b5051e395c53042e98eb21d6c17483ed05d61222147c77d0b1e372c447889310ba22644708cb3051e18521bcc37914fa1b9c229443b9a4229fc8108fe71b81020e839837d00a61c1c041441993fe271413989a4881b275c5088273136d030637c840d18e9020e83985fd008600dc38c8497080a10642da8181038e0ea41d1843b009e016c02b810f013203ac04180c101110d9e05c836717dd10ee3538446881322444318a6514c214bc6cc4403945629fc8108a5914222a74173817086fb0df46d24103885e0c9c23e8973174e223c31d863902050f967d38a7314be0c9c6cd437d86fa31721dfca2b14fe408452c8fd9136e28443928c790f4a21821bed0730e06014c1b6408f811e28c21b6d0ff025643ba1a7c9d714221e94408432580161e7a08fcfa7023e2aba158d0eb1395047e2c38725158e3f545398a85154618dc462823b142d023e81c8a2a810f1d4c7ea8fa7023e1d4c7ea86c70d9204ac4908995153a3f9c0478a1080a741cc2ff85f90086014c4e980870e0e356c50681270649021e83985f900a62a942ff8a5514d20c9c55b86f70e062ae44e9804305621ec43838a7b141a11f419284b3147e1e041a784db09a615fc04381511f1203421a7cbcd16de1822192c27313650ac60298ab720e643a4383907315321c0c55c877f0bf22a9437b8a271fd23b7451f4053a0e61c0c87f8da520e6014c38385f90bfe010c6ad81270291054e4e58f57146d05260a989391389049e05184ad1b39014e83985f90bfe3e9c38380530f0228f451a8069880628da029d07318be41cc02980690e0e17e47d38703208e052476585ff1e4e33c42c387b10e0618342e7832719be10bc23e8c51024e204c7c584b311a2101c6f782b08293424c83985f900a601a42ff87070b9e1bc48768b6d0b0e1ec47d38703208e0d4481e8917132e11f4339814902a627044ce82d7847637320bbc8150dd9054e62b827320690526259814905ae14040a9857e824f161c2e78351064a33c4193842f170a05dc406812710aa2d4c4df4127885e0c9c2c385cf1c0620fc41e888516921c4c59b885f1046239c2ce8bcd127625d44b98193071e13d439b8757024d05de4cf899d046a05dc406888316650c9623e848b135105262c3835102920d842178a03081a3c4c44b88931032238423389528293161c09189c9119a280a091c32704a2093c045816f1699047e42b807f947a3edc76e40699f2641cc2ff807f04ae047c69085870bf23e9c38190470b9e0acc5b68069056a0abc091891702910ace519836701723b72091c123055e0b7c0b881499216261c4a6814914c105c61a88b86824728d451b84eb0f65047e50f8a1d1436288c85a87b280d317e47d385ff0d5601a4481898314a2292c52680b91402023e6cf895280d317fc69085870bf23e9c2e782b5024601a404788d110c60efc4e582731409023e2fc8fa70b0e0ad42ff8d210b9e023c430836c811f17e47d38587056a364c15985ff1a42173c44283251046239c1b0834f02e2047c46f853520e2218c1be40698bf23e9c2c382b50bfe34842e7888f112a224c442885d064a210c40a887f11c2208c473836100c600fc034907106d60d442978c3680d3364c15980690066023a15ac9cf14ee29945048351085e2332091c5ff1a42161c2fc8fa70b9e048c46888cb11aa221c420886311222d1443f882311ce018c0188cb7077e272c5308a050326102417383e5056a0522091c5ff1a42161c2fc8fa70b9e048c430888f06db23741b69071077f14bc1be436d9b260acc2c38c2f0c820d3c010801f12162ea448341238bfe34842c385f91f4e173c44283251046239c1b0812320e20dac1a88b2317ae3c4a091cd930566048c08f43619b5a272a08fc34f11c621fc46f8863102e161c0b885350abe0df408f8a05032a3be21a7ccb702e2270459189ca82e3161c018819302e20d441a789870fb1048e6c988951126210c43f88e100c632dc3e287fd029a157c297894d02450c965a488670476280c1b58bce84af1c1c839417180623c4c2df89790d161f62034cd9305660dbc1b68069064e2524047c123077d01fe62f907280a741cc2fc85ff0b9e014c3bc871b0d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc03487031ab640f41b684b50e3a1edc25c80d703ae2c2a291cb091411075e1fa892503ae28dc25dc47b07f1075e27586f907ea24941578b5111a2232c18c88590fa6191c2d7831d18d23a840eb8a048973148c269436d8e060fd401b8069207a1be416b8fa506da126637c892509d60fe45a888cb168a09bc5028c8b142d0fe62758a3713fe29242178e6d16450db63458a3a8633232c18c8b45047602c450b431991a2232c5a280b11a9e2b042c7881285bb0fd45328a610976136c24c42d7935e26944d589bd09d612e2034c70700d101fe3d8871c80d301a45388a83085e2adc5568587145e01fc7d380370e062b3482382d71f3214d437142d795062ab455b87b103a629743c7825788fa10bc2c3853c83a71ec4770408f864e09d2034c70700fe16fc0478a7900d2282c25989b1033309bc51e4069885e2a945128a3d055e01a455487970e4a263c48a807f1f4e12fc18c87a7155e095c3dc875b1dde437c46f88dd0c7a18fc27a881d0f8a1f7c3fc880b141601ee40b823b03ae204c149807b02ca066477c408f80d2074c5138703011d074e2df80691f4e1c941fc82d71232255c4c88ab3147e29ec52a86370f2e10bc2f1832708fa30a473484f509e6234444388591a96167422586e90b1616345068e6911961f4c157872505ba2304149807703a50b5e034807f06da0fe4034807f1f4e00dc16b83bf89661c7216bc5870e4a0efc095870305ad0fe61fc90f48c13283413689d287f301fc03483f906db1e9c1b643f980fe12bc18cc0370e390b5616a838106320fe41af45bf80d229a453386c90e0629ca250c34d080e0e020c7c6d70daa19343544069a12601fc01b87b10e3a12cc7d3818f1fc61ec438e84b318b21c943d8871d09661284257858718b61c0c16b878100d10b5e6a78a5f150a26f450b835105ad14f629e86c2831f01fc01b87b10e3a12cc62c807f006e1ec438e84b318b63f8c39287b10e3a12cc25084af08f23e9c2c387090e0616fc26984db092e1c6c304823b04de063a304c725140a27fc47c8979127e18220c7ca37146610bc0c7471b8e4a2694476893312da18244d547098f621c742598ec28a47136406483cb1e5a3814291411f8bb6294a03fc7030e1201fc7ea8fa70e0e047c5178a71155a2b341478a151f762a0c2c390470476350c46f411f8e0e047a37acaa1152e2a6437a8aa28e133e9c03f8fd5156e1fc44658b450e0e42fc55c411f80fe023c043811e8dd71b2453346cb935e1a2e1378a0880ff01fc5854609885e161c5a890df1dba2344345868d0a7e216440987e7088a09041218ddc80ff0fd47d3807f156e2ae487490ab0c1224944658b4516d61c1c53d407f8e0e01fa2dfc6bb04a2094c5b388a48aff07c4027407f87ea3e9c03f8a2f14e22ab45668a831fde291c2c39047085e35f429ac8df0f1e204a03fc5bf00fe42d4838849989a6035c365407f8b7e1aac03f40b187ea02c203fcfa707ea15fc26980d70dd601fc47e897d0932287a03fc07f0a0614d41578b5111ae075a375c49714611b2e49284eb06d629cc51a903f04763a641578d368d8710bc2c387e90f9a0c9c2ea89731f1616743398efa8d77021408480a88ccf1bac302cb1304a1170657384688b7f356c0648f2d006e094412781170a460f641e583d109b23e2402e805b1c12189c354806f0da116ae4f489f90972278a2bfc4bb1439125e7d38acd14922abc50b8d4f124a125a2a9c26f135514d651b88ff12fe367c591450391f225e450289ff1b3e322a0c7c327031d12ee5388a7314c228d425cc52f1db9126651289fd1432367c74c449796a2161c11d8dc2892b177c4e8403d9fde33d201bd073006e00f461c85050e36116426984570212009c57890fc89130d442098b4a88df099c4e2446793de18b44f943799dd227ba01ed0730e0600f21b8c50915fa2cd40f9874c807b00dc839803d04b3356c38a8206807715cc39787cb06f2163c01d88df0f22321435d42079aae13e459a41df939e24d451d400790b22104431887f0896001c1b8418f9b5e111201ec18f1ab5001e6a98563011600f4003418f831e43d20adc467048e1c2c3bc87ad1a42056c5128a53155e3edc5338a790e56347a0adcd210b0e056c5428a5f1a9e29cc5518a17064e0d442098c151b1220f459b82591781056e33e80b9143e286c1038a22817319f42c38d210e56321446f88871082218c448806300621e4c2df85c10dfa206c0ad80b9149a28044298d4482b71bf44208887064e2ccc55a859d03be056c11d87ff1025119e1f98a2b14da2aa452c86fd0b0e0fcc508823b158e1cac53687a5204229fc430847d07ca17842b98fe70f5a1c2a230c52f1d65081e1038972831f41cc01b83f30c0a43bc23087cb0e0e063a230c7ad095e2f1c3658b3488a7287c5188a251386288c5148a190a5e089c3168484831f424c58585cf080a063c22989c90dfa2742229d0f30dfa43920c7c5cf080a10ec879818f21fe43ac223c67d0a5e0c0221dc9dd13a20d844e0872b0cfa23cc2c38d04831f43cc87585cf0c7618e41368587142e280c47c8979127e1cac33e8b6d11e614bc217847b1e42306c46f88e3031e0d54431881310fe354c03e8e1915e510165248a3d146e27fc4e28d0f16da14bc0ca8f2087e71eac7c28afd0cbd00de01b90f487db274c1368a3e87cb) (ReplayFast.packedGroup 6 0x2954552872b015e104c21790430bc61bf419388df000e238a05cc609003600ec38180b7035e00dc0d88d5b0f96076c101867d048e348464288df1082224405c85db043e056c62e8587064e2f7455a40b9940228cc529826d1d8202e2057c609003600ec38187cb016e06bc0ed8037036202ba101ca1d1446287c50d84611449076e6908a2b15661cac20141b18c9e16bc29a85b0835f00ec3048703003600dc6ad870b023e06bc16a8afd0e8e1d14128824f012a07940be8af50c46015c76441af806e006c01d8d5b023e0d9405b87030c123e940d780af144e288c50f90191432268c4fe867d0a5e327478c40af9f4a1f2c395837b015e410c5348a7b1fd2283446f842f10c61232057cfa506f6316c0a9867d190a23943e888e310fe237c43188e10dc602bc4d2879313fd02be3658863085e00bc448867d0e5614bc6a9841109da33ec23488f106ae0d54364814b04de2b8c0578a0b0dfa161c2e8881304822b9c3e1822103fa1f6c0f08304835f3e943e58a9d145624844af8ab314da408453f8a43136e3f9c554872b0b0e052c6be86fd11be238c42c8863102621fc66e84690482090c2b18c6f06aa1efc72e40b78e0600ec304801b006e2a145398ab9125625a44cd8aa31fa62b1c6ad811f155e1bf42c385d1016e122452f84ed09d20d447598327182a14b4298883f107a221459b8b330b3a2f041018972816f00dc00d803b1ab6047c38586090e0602dc16a8afd0e8e1d14128824f012a07940be8782823f193c25e85b0816f1c0c809403b8e0e1c0c229801b03b61eb43bc872f0c1243fc2b9803b144e24644ab899114d22a6451f8a7b156642ac7f48ab1141a321423d842f0476237c46e88e310c6207443f8d5308d2104470c80b7016a134c06b829505320ab40d781b10fb634bc1a987c28077182401b801b0e06076c3bc87ad1ab643fc2b984530e5e43bc08f803b0b96288c50f89fd1452270c29781950d69172e64288dd1132172a01dc01b0e0618240ed87ad21fe348420a803a8b9713441c6910310d218ac64685ca823f00dc00d86090e06076c3d6876521fe43bc22982d51a42047a16ac4b509a23af416a46c38d86204a3b2c7070036076c3d686090e061e5c3b28a308f2f054c38186090036076c3d6872f0ef20dec809904311be316c81a88630f5a26e43c9c26f0166354c51d478f9f4a408453f89b71fce34423b5caa90dfa1e923b2cfa51446287c80c8a2b134627f4514852f193a365238dc3cd0cd5114e00d81db0f5a1de43048703006e136c57e87470e8a356c38387090e36114c513471ba07a1c6c876875788f62c2a38dd0ff0ae6321446f903d10b209440458c5d21da1bf45e4411f8076174408f4709830616c2371cc8511c621fc46f889110c6077c217852f1aa62cfc67d855f08d223c420586c902962f4c4ff46c9936626844d885d1104e3a22244ca7309122b1a361ccf10e02346a35ac5dd1831076e00d82fb003614246ad837103b512265578a8515722a8c6a7848914bd114e3e58a2514561744229468b896a1c7233fc6d7199208ba304c01b0b1b0fcc6ad4565946e1e3453b449989f219644c64463993e298200dc7070035105620a85df0bb6275a20aca590bba271a204c1811c6d098e2de8262843f19f42ed840880d311ec21784eb0a5e39b47fa88c880373694849803700d2006c381867f0aca3e644928557093228fc5218a3511fe25fc4a18a3713fe2924687842f0476105446f88e1102e224440988a90b22164c4e285dd032a3be42e280b7016a118c1a8835715ce1efc736821f10a213cc02086b28933006c381867f0aca3e6449290ff207a18245b684990476090412190ef11f225e449f89c10cfa177477790df18ee18f431f84f50fae1eec1aa8a0489332db424c867d21dd1266157849886df3e641b789250b1a15cc4798eef11be0a6c11d853c8b1b3e6450b8ac1214e08ec2c6467f806e1ec42dfc3bf0291159637c903c89c309b44df449991e6437c46e84db103a35321fcc26514210dbe55c8ab1156615cc3178eee8633191c2d785b12166138216ec7b1077d075e26984d902be42cc32e85ae8037006c6d240b19d6a285200dd0f503ae348438183f50162006c50e8a23216a287c5188a1b145614bc6e4401b961600dc03481d70e0602c416e83f51a42126400d40b19ab61c0c49281d71a4201a401b831906de288c50f8a310a5e02c459e879a86df00dc03481d71ab61c0c18c8d2105ba1be41588a77141210bc11d836e8633191c2d785b12166060c0c081c685630fd449283f9056213ac37c83f5124a0fe45a888d1063221643238e711bf50b761fa89251a4229945308a73149640fc16e86dd02e10dbe551892501622a6c6f688dc8037348401b801b21d9053613689ca803713ac39286f90036290c47f897f128628cc4ff83511b92104c2ed823b0a5a14c41b7887d11a2159439c8d9319ca053431e8ce686df10bc42c88631122204c5e4846d0b22164c03a8b150f7e171433f8ae4803710bc27586f916a2234446988d510b22104454887f10ee37ec18e85af0c561bc487783510826176c73b836f185a1ad42b28063044a006a2c6c58f1b85162e7a78a368a7b204c2c791028a6b42cc25cd0051c12189a0ebc069006e1c0c49283f5207a075c51190b514620db650f852f08f64064736895c83af)) (q (ReplayFast.packedGroup 6 0x18ac2128a008037001c2a385450a92149447a897513e2279c4f1897713f607e439582df00361b6c37485870b1e164c45089f30f2e0c644fc89f51ab20abc27684c70ebe18fc27984f511ba1f5c40e88071b19006e4f180070a8e27ec16f872b13d227c4292801b019e13fc3d684a30f2e1d2c5e3825913ea27cc3158b4f0ec6042c46e889910d20e3426b40cf93ce10bc4f18f9d13f21e0405889de8037278c003854713f60b7c39589e7085e15242a2897713e214944f782f7019e27e427f87ad04b2006c3b1425993f624c473f8d58819f278c263812b0f0218ac4fa8edb084a237c4f2886305f502c6395823b19d9021e2758b4910ba39ac201406980d2418203aca27141a34147e74069a1ea021c37386e1000e149462685870b1e01a450f89e1143a288c50c8a25145211ec0678a2b0f421c0c518867d181a1d6450d85fd023e28bc85a8e6c80d3021c2c785870dd21b9c36d86e1000e149462680b10e061f2c6ad806918ba096408f8ac10f0e14f446f4069800e252c3e585870dce1b6c3708525207a0ac41b6823500ea28ec5248a4702e201a42fe82b280eb1b6c2c3836d0f6e1f2c2c786e9046a01d45518a9b154235f43d488dc80eb11ec03a8a150e6a09bc173c5fd0d1626ea03ac47b0b2616442c386e70db61b8415784eb0e7a234446a885910c621fc2018b5717920bec0178d450aba01d41de8cee81631b6c00385250e060dac1f9903d01620ac61738a8281631b6c2c3836d0bf20fd437080b1147612ec52340b18db6161c1b685230bf211ec15880b086db2ab45578a3d152e13ac276436b93ce16ac21c88a085af25ec137896e8267161c62e4087a1ea021c84940cf943e28745118a1912fa23f400385250d560fcc51790b50f321c0c518892512ba182451285f906d9021e8768b0b189a001c81e836b0e060b5c2178087046a1f2c29283c504b2047c39790ef21fe109c0b888df10c6224437891031aa602b42028939096a10240678095013e111c4a240cf84a2033c1678132888f2d3c64a4405938a1b244ff43c5989a001c81e836b0e060b5c043823512961f2c4a3852518ba140c37e85d1080a10ec2b184470c560f12223c44721fd0f1617e83c48ac743fc2bb87748a072b1c39584270ed6237216bc42f0f9614944fd8c510e563b6c36188de810f0dac38180070a4a1edc16b86ed096a43fc38e85fd010e369224bcb4910ba219c6018562881f02dc573436b800e1c0c2c686ab0a4a1bb42ff8da5046a0fd437c849706d61be4173842f0e4a204c40688d111be2154207875d1d4218ac7388aae892f1be4173842f0e4a0fd42cc849716be237c409823b0a06282224bc3f5154613ac24b46ed846a0fd43768a8315422b3452e842f0e5605c2376c7250df20b9c376836b84760daa16bc3f5202e3e9439286f905ae0b9c217817706d727fc50b836b09d905de11d817717a516ae1fa89fb13da27e47ce84eb0b551ee637c8da4881f1c94734840f0e711ece2e88c89111a2f723cbc4ff0f5a193c3a5431988721e5c18c47af8b0e1b9c3708aad14f22aa4529877d08fa30323cfc7df1016059234fc2fb14b90c663cf87b30bf20c6455f869f148229f43d78a568f672ab43dc8a3d14f2294c3d7c7810eba1e9e59e82fa8f3f2abc56085f906311e5e32384248037006c46f4793895e1d963d88dda8ddb10bc3768867102a237417d87648f2312bc41b47839eea1e0475244258f6217fc2128b9e8ecb28cc6be8a5e8e6b1b9c3708acd158a303452e470f937a2f4c50b45658016003c2b2470d8016003c006886e8acb003445a44998aca2a1221cc7ab0bf21262173c73320e22a142768a36852f10e41aa8b0682f318ec0bc8b3080f70b9c03d403380660a5a05cc431017115e637b8578882f1e0420b46098dee18222f8cce50be11c2e3a990428aef18b42bb45358baa14d2298c6f90a610bb639482ec836b1bdc0da46e58e4e3062208c78908211b8e32b906a88a71e0422946cb8baa25ca364c5dd1ae9100e23d840286cf10c41b342d58d560b5235acf8117590fae3d78f8518e2197a14bccfb052d02e600e83ea80cb019405c430f8e020c3a2bcc77f0af1105e38f84168ccf11f47c546098efe367a2f8c7251b2d095e37e82568bc31be446245cb8e1a013a2e0c7530f21167607985f08aef1c9c66545638dbe199a0b8c48302e10d1637483448ab7012430145358dee1cd2298c77f1959123e2478dc88a5b0d5c5c241fd8ba207f20dac7810369007e00f87fe89db1e0476e4443801e110a274c61d1dc5131e3c08ede897b013479b44a78df23b62246c7811ded12260e287e488c31b7c372409189da0242208c47b0821115637e8ed488a71bdc2bb41938bae064a1f4c6f707d110fe37e8cdc832301340c8442d88aa43f2201c6f91bf50dee2c78f8686cf1c8c26343538df23c2a184c4dd1da10c16253870e85f711f42f042d58b6e0d9a156d0bd16190a662418f3c846b0a2c1bd42218a0a115a10fc3b50611080e22a8e3e83b70c5c70741af83ea10fa0adc2350e0213ac3928dc30859051632785b0817305142ad85c0816f14c40a2855e815f0b8c3468760807714bc0a340378c8e04e200dcc511025001e00d80370e0e001a01bc7ad09fe0bea003c703003600ec30480370f9602dc0d78d210362076c05c8a2714d22a6453d90ab1fd2) (ReplayFast.packedGroup 6 0xa0417e81c502fa1af42b08053079a2cac4a58f5e85fb07141638e43054e03b4578824f0ed21af2140c71100d2356c1b4836b049e38e416183a30502433c07982fd09b237d484e436b8e2201a40c3855103e607c43b482a285fb19c40298b1a85030eac140867100a60f5c7328d7107fe1552140c3ab17ea0a0480282fd1d750da6163824f030e07cc3b48f5c866f196c64640378e0600da15ac04b05690bd650a807b141d0ad6024866c840f065c51940ff95622adc03dc7210e8100f671c804f01da031a01bc2b51ab600dc01e85f90e2201a41038fcb05ea102419b865b0b5e0da403d80fe866f38e471d825103061aec063407b8cb601ea15acd5b007a17e4388806905ce102432d82b50b5e03fe1e4833707aa03fa15ac03d0e2201a46ad82e70cb617e420482b50b5e0da61e4833707aa396444042b5807a1c440348d5b05ce196c2fc8409006e081c7e582f500f50ace46e82598df2125a03dc42f0b5e0f2419b83d5067a396469088b1115e22b445985f51cda2e2a01ec03705ea1c440348d5b040e01ec7f18117007a299451a8a6d14d62724538852f0c5e17740c5c2270909045e5248acd158e2b0450b89dd21320b542ee86c9111a2f4201ec07b03be3f2c29785c111be218c2b9807b1fc61e3c297842f1f4a096401e8bd30566269203dc7b71f960a146908fdf20ee01ec53482b514d901ee2b9842f0df201ec54c8a3b153a2a6c5048a510b1e0b841a885db18ee0f9203dc6f9085e15cc464807b09d623745598abb0b1e125a03dc6f9119214bc27588dd1ca617ba01bc2f50e2201a46ad820700f617e401b82950c8e062c2d881810306045c2e68e39009e1a8417f8cc100aa02642ce4117867a0e8c19b83d51cb222bc45a88b3115a22c4440886f104a1c7c21782e102e101ee6ad871100d20c641738e390b9a38ec12881830d76158402781c3022e026417f807b09ad0c6632883a3200a42745fa82fd07321364079910a856711ec217852f0566301424788dd1376269c37c871f0bfa021a173ce391c7609440c1809f009d00f623d842f0f6e40942758a47051e3fbc15888df10c637ac173803c850b17f43454259942a280c5068a09142e2844275871f085e11ec2978c0d08e628042fe8e6c840f081c163825906320da43a28285049d0da616385d3169e198c33280ed0ac22d642ac81bf161e0bfa18cc64f050a0c562da80270b610c4e11b8cee8603177c4e042f587ea10e43e542b38a5e33e2158cacd1fde33e2157c35507e10a562fc8d78852708cc40942598f46355c112c4f91e9907761b4842a832f19d42098dcb0bb62fda0b2c74b062a1d32085c2f31ee60bd400783c681c30eac01c40cf8ce631aa032c0650abd02c65308a69146a299c501891b14960b842ea893c80c33ac40058ead0aca003c0068ea503ba3dc44bd8061003200d43048e9880f70eac0e2805480eb1b1c53c40519f36285200fc6eb14e5001e00390928037105c3ae40078036007c028800721e901463d68206800f02c403d80070a4a01d42a38f991a4e237440e885d0dd21b6c08585450a9208d481e8051130e242c51b8a831ee22d4473482af1cf235940fc84f30f3e0a4a028c5250a8e3e6469388df10c6163c37386db0216151417d80cf02ca369411a85251a4e237440e885d11be218c40b86e90db6359402880e082cb17f437840e18b26164436d88ff128625fc4ff8a4301c202d43dd87c30be213cc27a87da81c31b9c23885bd1df1014636d881d10ba1ba46b286e70a4a12fc5a88e69055e39e43d484db09e618ac14982950d4e011484e85b101ae07e41d181830302059402780571016201c04c807301121fec05680e108e201442de87d71df223e2067ca4106de2afa058c07b000e149403a85470a8a40f487680cf032e10bc7cc8d2711be218c17d88dd10ba042c05887a510ce27fc47c8979127e2854500824304822d447348e7919ca17f4279862b0fb616bc84e87c3063a0e3418940cf885e3e6469388dd10ba033c0cbc6f91d6e34f2067c0b113fe285414d8e6880f71ec42fc85be80eb001c2a390fe803f006c00385470a4a007c5348a7b147e2ae4552842f0dfa01d455b83f309fe1eb45598e23141a1e2c62180b080eb29a455286fd000e151c55c872b14f610bc2a485451d5a264448c89570a4a13b4263878109b613cc27a862b0c6e18c432187d715662ac4305804500ae01cc6e98074803f006c00385470a4a40f403d83f309fe1eb43a5874f1c4618ac1558b3518861cbc58c90ff0ae608d40678763129a28dc53c8a7f14fa281446f878b0dfa1744180823b110e224468984851662065c112801e819f10bc11a876311ba20743b580cf0dbe0a5406b84d6819f08d43b188df102608ec4ff8a0b0f160c0421d407ba1da001c2a3810b1f4e40f429284bf085e033c3748587147a2ab4557898f122a0abc27684c705be1e046be84f309ea237c46e885d103a35943eb87f3100e01ec505410b8e4a1cac56640cfa07a10bc00385470a4a033c08541779e8e28f2085cf991f4e140c08580b1142a04ac505410b94922b345578a17055e18dc11d8dc30e75033e81e80070a8e15142a48525019d023e29a808e819f3e9c11a90ff019e36943d8842f0f0228f44ff8535146617fc1df89a5090205da067c42f0eba02c446f89ff12f6285443184c705f6))) (q (q (ReplayFast.packedGroup 6 0x40c55b437181c203c40cf817500a9038602d805d01c105963d684ff178e05941658f4d07a62c642c0857b17f612cc036436d93e227ec4fc8ef513dd0da655b89db142a065423a43638d320a9a1a4c3d105fb1b5c366820f00dd0bd65568a5d157e17545998b7f17710bce17982230eb90bce0a3856e85633f2c3ad8de7057a4242156c389070e0f3c116428784ca279a011c7070045096620a8ab313a617ac52a421f85c2082e8628bc2831715cc05d812302b203220c3cab313a618b4644415984ca1382091c9df141e27fc50886a51381042e23389f481ff282c507862d1421026604c82230132051c2a640f587f227d2064ca3f138a29040ca86e4815f283c4ff8a110316270203ec7330e3e2fc4239407b83ea0b62035c50b02c900ce5fa803309ad01a62a882a280731dfc01c4053803e1bd423d8fa7154a2acc55c8ab721d218dc5e48b6f1d1500e637c871f09d614bc3ae803796022f22019c0ed1b75008e876903d0e0600dc6ad802307e63e9c35580390e2201a414584bf1b4a00cc51f8aa515722ac40298a0c806700cc5854053a1d23fa4318848c80673f2c1fa842f188611ec029803300f613ac2f082590e72218443d88dd11a2234c017888710b222745ab843f08062f24190808b00f2094c0b7859f00d629244cd8ac1142e02dc11e87c3109201f41b186870d121f9a03ec393043e2cea03dc47b1f960fd42178a47124e2b347f78965157e28545c590910a5a344c46f88dd10b2218c44c843f08d2184c1aa839308c22122019c3f508f6014c7e5842f188600cc03d8b1d0c6213ac29782b30add01ee23d8fcb07ea10bc5238927159a3fbc4cc8965157e2e2c68986350c66237c46e88e310c621fc2348e1906aa11843ed406b8a6216e4464403380a600cc54d8631154100ce0298fcb085e310c123806b163a18c4320864309d614bc520891d1326096445e860910c221ec057803308d101ae7e5842f148e249c5668fef13322afc848852d0eb2344c31a863311be23744718863113221fc6a984691c3201f41aa87db0fae1f7442281630c2d014e7e5842f18862a5c5578aad124613ac15988c8804700dc01c8c430e2201a46ad82ad05623ea4829802314d228d45338a6d14d6272433a87b31405008e01c80370e2201a46ad82ad0562414c7d48c43085e03fc011815900a624644ab8991153228fc5528ab1141a274c55b90e908f610d43908f2b0bca0c842f088d311aa08fc454887f0f862f4405b867b0cf1014e07f90531f523e9c621805300d63ea407f905318863e9c02980c908f603d4217807b0556093c128816f0116302c444844880f7310c7d3805301ea174403d87430116234412988871ccd03fe8298fa918862aa45598a43153a2b14105899512422aec50889d708f630cc39085d7032a234446a85e1112221fc11f823d06f6103c2e140f5948e2afc50a89db0cea1eca064c4eb050e2852029ca97141627445568aa70d9213ac8834023885e00e401b871100d2356c15682b120a63ea47d38c43120a022c03d82ab049e05bc17e8551030e014c151804d019203c435d82f301ea042c007835f045a048c0118349096a0e0a03dcfa7188601ec07f82f500d728ec0358a090f66273a17ac42f08f60bd4143844910aa216459b88d10e862afc36489da850f0a1c2758675148e1ecc4ed40ff81fe2a6203dca97155a01ec55341239a42094404581230892215442d8859166e1f344688ce91812302c5584123a04a0dfc2e8812285630b1c3d1874f06e2093a156c039006e1f2c1b482b10f9600dc01c8c430e2201a46ad82c701760db42e982ad0c562ae45248ac7142e277416a87b286db10cc57e42ad806e0ac46ad871100d20b1c585852f0f9600e481e847b01761bf400a8c430ba618ac127816f02fa05a42b0871b1c860f5c1e982db20660bfc1b6805f11be0d7c4438863055a167c2e78381096a0e12158c7cb007200dc15883699f4e414c37a801f1f963694275873911962d141b48117822e2ae21b4c52f08e50ac63e58039006e1c440348d5b058e093c2a881871c8607cc16d85d309b60da415880bb16161bf4482808b179221545a28b3706da2ae45638ac1142e1b244ee436d8a5e02621b4ca3514ce29b45398a6b0aee2722158c7cb08f63f4c51d8a97153a2a6c2bb89ce855b10bc37e84690b3e3f642e885e314a902ee5528aa9155e27442ee8276813315cc3b04053818e0a9c02685511c7500e638880691ab6014c0308703007101860e2836b1f1e1a4c00680f1054e1b0471c40399ab6014c1f980370e2201a401c82fd06d60ab402e80f301760db404c808b1f4a3e9c71d824f009a0e8c1558f911cb2136433984db0a4a0ac481e40398e2201a46ad805306d60fcc01b8fa70d5601841d583691ae2017426d80390a4a330471c83d511ee0d34482808b207a1d5c1b7c42f17050ac61fa842f1792215442c8b4510be2344158870f0e3e1cf2156c0f305fe002c15682a5035e04e21b6c0f301122efc2ce40bb812a02ec044436b8d2a070c7c742b187ea291c1588a1486d3003c17f815d00961732030c88100ae016402a806080a71c0c02942fd8aa2061c0f88e6085030b1c14087491eba015c02a82fe85032bf42e986550b95014e01b871100d20a040e2805302da068c10a821716e9007e00f8a6880a71c440348d5b006e) (ReplayFast.packedGroup 6 0x12cc2bd40b199762c7c00a800d068e055a054c55b197d00d603680170046389c00c819f010603c401a80bf0282053c4074035804603c4259815110d600ae27e8bae803728d43c080b0803314942a2854912b2002c758878309de3a9400683251ee21c342b28ead1eea1c7c0da85d7003200ac01a8587117a0bec5bc84f310c2218c42e88df0035020e03680170046389c3d8808301520bfc02e80f103221aa4070806104623c3402a854f02be38e43a4419183de108c71c82a71de607a40af8f5f0cdd02a601180170f62020c1df806d1c4e067c0ce81d70132030420e8cc90d26040c6c1815f015206420ebccaf0d9e38e42e6866f031f07cc1274083802e008c71387b104fa1c7404182ff00ba03c426984d902be15d40f7818f0d52187c0f682a68107067404180990182107466481d702050b5e5418a71156e2ab422a8a5c84fb005c16e802284e3129c51a421f8e3e3a320cec19d00dd075e0af81af073d026602e83710d51020e0f78caf083a020c078849081072ebc269406d8046005c3d885f900da15142a480990182020c0eb8de5041a08445b886cf0cba15820ebc1d701da1aec3348191009e108c5ce8b7083af0a941548e3904122dc2041c5490bf21ec438e856d0106379410686d48133008c04c80168107389c04180ed165e02f474e4083901e0aa428081bf09ae42cc0c2406d802e17e401187b100da020c02f841d05fe0264081850102be19a4664819d83c61612081c581020e134a041c023002e01b404c80830182040c27e807102bd040e3d88b0d0206093c0c08183043a015a081ce39058a108c3f040c19d4a25ec13684ee810702642fc8e270f62020c38e81d701da19a459785af017a23ac85982a309a215d47bc40998bf20b72041c2d71d4901b62fc802301e2075a01fca8314e22adc4cc896514ba2afc8488eb113b626ec21783510b1e07e42ef803f1786030460d889507c614fc42183ba802f008c00b8007989a001a019c86304f9005e01180170a9215142928557097e00cc26d84cb09fe3e6403684431f4e007c081838900fa0aac1b1406d804600cc27f815f002e140426483a5037a36ec3134033802e14940198083033a09c47cc8fcb20a6087c03a809900da237c46e886304fa096409680ba84e3005c2928083033a00cc01187ad0e9e0b1c12c903d0ae6310c138837d070a11f42178fdd1a321e2c51f427184b2062a041c0330046005c2a485450a4a155c25f834b08863e9c00f81c302060e2404182711c72158471d81f31c6109c602683a30bda18a43158de5194e09c21c4cab9150a353c8578a5f158e2abc1c78e4d0f79020e1bd801f1f4e3e6423980750e3e237c46e842f110e2174041823310261ebc51f8aa5119e2aca1c2ca7f0f1628da1beca590f1628ca1a5c7ad00d500ce00b8525004608947cc80331f96087c0ce857308e6237c4708863112222a412c869d12c20dcc13e862f17a2274c4e482fb138d09f65358ab105f6295a0cecab914be2b1c2ed819c8067008c11280170a92149418c80332166133c1de82ff20820d8c31582ab1c723e7467f82719f3211cc46f88dd10c621746558a8314e21a7c55b406d8b92237c46e889110ba01b2112c7ad044a1d3a0bac3890b5e0f3402741678efa1c7c138407580ea29ea053c9b3136e04ac4d84017804605942ab84bf1f320e6400b8fa7003e0dec08180a71f96414c621837d0ae610041fc838511ba1ce444c84db09a20e343098ab1157604ac55340a7814e13f40af81bd0196379417f8769072613a448940cb8ae22ebc0d784cd0c4d029e58684d105a63d7c1a5800d0912059c0f8827c802f0e64011816502ea005c00980f3033e2c3426c82ff09fa017c1d74017804605941cc81751f960e9426890b3002e029c7ce80cb15722a146a78a5f158e2b0450b839b13f5029e00a8181014e2cb2065c38d043e3f2c7cc80cb07920f3c1fc829b0e6e237c1e3889104ca2e521e4c57304460cfc2a6858f0c5e184c44d889d1122234c036c3c912c1005e0118165073205d41d280c31f3201b400b43a5843e3f2c7cc802309b613f40af80711f3a032c2b58ab9150a353c52f8ac71582285c1cdc5db06a20e6a065c21f1f963e647ce83f307f2088c19f854d07e23022036c4d309a2430410e80ed074a0e2406580a70e32010c0368ca501a1087e7cc8a83156e2b345628a5d148e2afc10f8a1482eb008c0ba82ff2082194c30141758632008c0cf85710b9a100c695817501da36ec05e8c1e88070eac732815f035e41aa200c223067e0b84201434ba19e0eac73284fd0696244c47b8401068505de0bb8a3e880704ac51e43f98ae61d6a1f9c8df11ba224442e896119d2305c5ca43f191a20e144488a051b9628021f2c29b0c5e29041e9c26513e50f3e2b9875b11be2374448885d12c233a41e4c42917290f1e51a8a4313fe290437c83851969005e43a886f002e209445b88b3110222c410fc3510bb6087a1e2c4b302910ef60ba85cd10060aa430e8afe8733008c0b28f990aae12fc02e80f109a6136426d84fd02be2ebc859813101960e247d3801f06f6040c1c98fcb20a60df41c2873887271da40de81af054d0e262d981f30b5d0e1646888cb11222d141c1896086fb2ae41be8ec1155d0e0e2b98b9086ff03c425b4103956e2ab4760810286f7285c0288a0c8207)) (q (ReplayFast.packedGroup 6 0x2f5c36440638632173202acf99159a2ab45628a4713b615dc55f402fa0821da417f815f0a923d7a00dc40100d1003e011800f05b6015417b802f00c63e6400d8cfe80c71eb427f874f0e963d3414e8b1a805f008c007805505ee0d2c7cc837b1a0233fc16d8063005e35641328d0e80c7421401586372029015600782db0046002c25785fd007e3e647ce8d0119fe1c7c031806b07f2136c46e905706fe217417f805f04220f9439d82ab1cc2015400a905b06be0d8c0bf80ed009e107c19e838080c70b6c03190410c56194c6dd815f01da0d8c15580690a4a3d7a031c2ff0a92018c329887280d70fe446e885d057a30bc7848c170b41018e3b4815f06fd015e2ee8df28037414c2b9801b005f1c7c3ad88dd11c221744548cab20de00ac15b837913e900ae7a38a3e80372adc5568ac5148e27e40ee89da801f00bc00d82f70046003c7cc801f06f6369467f84010e3e01d421780570a4a00ac031405786f63e646d2840120ae421431b812b00d228fc15b89f08057070c15181c3005613f4065402b833e399402b802b184631aa007c02f00be006c011800b095e1eb427f81650e9e1d2c035852505923d3428f871b02aa107c1eb800f0436068400a835f0702173c67f818b11861e2c07a406d93fe1e2c508405984de230a017c01b05ee002c01180591f32007c1bd81a31b4a33fc20080750e3e10bc01780639886414c2b983f911be238482b8813115208cc1bc402f83f63e6401784430a8a067c0318c97038a00ac0b640638836151438f90cf03120d7473288ab0806136c0af8673037a07dc3ad862b171d01660b285450a921242019ca3713fe26942178dea805f15241b8401b804600fc00585fd003600bc02f803300b2004c079836310060aa416c804b02be0ebc007405980aa06fc15182a9005603b403d85b08067017c0e18061042e00cc5bb8054806700cc64b4055830a0ccc02b403380561dba017c5fd007e006c0d184910a8a067c019802e807f13fc11240338f2e0c6424885710a8a0ea41698403035e067c885402f806600fc02a8333067a16b4017805880ab3a742d9403f9d3a16c2019c0330b6616bc15a80bc80670ccc19e8059005616c4017c47f0cd900ae475818c803703c4015837e8017008c0058006802f2e940418a52801f0a7c26b400d94f2294c5528a0b21422742005c0170046389c3d8806d1f4e002c6ad800d0d2a084c10c820f18863f2c15182ab1c720b1421184fd017e149400785cf0065003e7e58fa70f620efc36b90ff04b618ac23c806f007d003601180170f6201b46ad800b03f2389c7d3800d05b60834108800f0b9e0dac7e5805508461b1471c8561039e2edc0b7808f21fe310c07086f100362ccc441888b0f9a2d1459b885f0f9e210c4698099005e1e043aa8a3f16f628da017d0ed17ca113c217847d0a7e39e40178b5700c639dc3ec4099929e1d72047cc4314e22adc5668a1513b6065417a4055802e008c713800b1ab601b43d8800d04220834007836b1f96173c7d38f790c5600fc02a852521fe0384378801b064e152c46f894f05e5015602a8363049e07cc0af857b0b0212cc08340559c720a740d783cd09a900fe566909105ad003e65786cf01561582006cfa7004600d41558e390846003c292800d0b9e01546218fcb006700fc0198ab914e62a1452f8aaf011e2b02019c0e1129e1bc400d832721da0bcc13a803311bd00fe5418a71156e2b3452e90911001003601180351c72108c3d883bf001900d605482a2801b43fc02f805b1f4e008c3d886ab0aae003436a86cd0a4a082411580351b060a8c0af8fcb0556096c23c803f00df1bc400d806f174a020e24a8aa480df03844a7832721da09d414440698e3e1d745c68caa80c3070c5ba40558386188c01accbf01da0aa2007c7b1017e057c0db822b0da6086c0d7800e803315d438e400f82d60682006c7b10daa08ac0af80be801701b400b80231c4e1ec400c8083006a002c35f800d05fe02fc27e8e3900d238ea006c6b7004e1afc02e809906861aa409880610a6623dc6e78e3900aa1d240af400b8046005c03680351c4e006404185cf00de108c20e80b105fe002c75887831d4a003c0068f710e1a3ab47ba897b0b9a0b848528874816338e407882a701531544127406f8f6201bc05482ff033a02fc36984fd02be02ae0f98e3a81531ec402e80a90262373c2c184fd0a02057c2598bc51c7605f40e540a981e20674152880305521b4c162815f163e2fea037c0610a6602a471c85cd0da6159c17f806f0e92015201ac023002e389c036801901061ec401a80ab0d7e0bfc09887190b0502ae01a8023002e389c03680190f620bfc09880ab078a160a055c06d002e008c71380190106340467f871f006a0bfc098813b00ba0b6c2e780431f4e108c362837f09b614040af857501622f14378801b01c202ac19380cd2022106413d88d111be1e0415840b1837a188a01ac023002e389c03680190106173c7d387b1006a19cc35f8099017e136c6808cff0e3e030434986f10036038419385411106222c59b87cf1e0e0dca01ac023002e389c03680190106173c67f8035033a02c2070ca3d0f0209da058cd011f4e008c38f80b1080e10741928f710e1a1594756897b12ee161c19382330ccd02c601180190f621b4c0548d8300f602c415140bf8206) (ReplayFast.packedGroup 6 0x204c41685a308922bb446381611b66130c190847b07ce0d640408ce081631e8c52487ad14760b1c4d2838301620b1c12782511212154405281bf9ea6390a058c2c70f5a28ec3d18a490f5626941c185050ba618ac3bc8393071606fc2548af10e0a02c21c5c5050ba60b1c1c58220872714142e982c71c520e2e1eb8190871321ec43c882d168a37621c1ca3d0ef200fc51a8a3909ba1bf424984310c0a21545a288291bb10e06163874d0e9e2d045a78665021a1e740c080c686ff1e5437b863719410df62958d7c86f319d403d43778e5a368a1b8c64f1aed07660ec820686d72bc43a843619a820d7e6b7855e83b32bec0ec434b858e09421a3cc350b890c9e12285371a390c9621b87290a6e303218fc1271ab509362188bd5174107ee25785ff114506a6287845881731ca405c8758820302945de4079835e04642da83d5062e013c0f38626800321745a48723086237a439c844503c204041e187d70f8a011c3f78833113e0c7c0008093049a06a40fd88668003000403c859b06590c7e5a48431088a0f0c391882d064e0c7c32281a9012601e403b88670c1e0d9a0d4cb49088a0f0c04681a90f750c6629790f7142d0bde69288e285eb1c7c33e87950bb6120c168852f0dce303216cc0cf069d0b5e02783cb08ad0b4672d8b7a85870f5429042c1894a303a15fca85146e2814541824b0e3e2da45c442838506273215eca07135a0ad61378a388563137c54a8a8904f61bdc03442ad87ea28ec5048a9715462a8437b82e100d10a7e3d58e25058e1d345b1879d021a01c214ec4dd18090a5e4ff8e45142909d616d82a30511071e13a81c714c10a2667e82351e2109f66188a1484f7281c1708a3884eb071c648424b935629dc5ef8a368463291c2728a34845727fc3c08a14844b2a0c3c08a3681c7038c854421d91a221b44f1871f12ba1d644a988ff12fe137c21b84c50986035c10d86ef0df21bdc5228a35147a343410e82ab1c721cfc1a08b9a843b25743ae82db0549086e38f8c2f0e7a0ee407e82c084333214788875a842f1c9c3948a8c842702cc2438dfc812f12b404b4211952a31cc41841d98e9e195c63841a596621abc74881d9034a05ea107ca671512137454b420d86ee2a4c55084dd14e108263d682078e9a1d2c1648c7083f7374c2ca8644835306a411b86450b2e219a0fbcdb71c9606bc7ac41ef9b6e028c3a38b350676117a0eec13d0395075e0278b4f1919073e5388a83152613745cc41cba1ee15520e3c431085e29d203ac075150905ce4428e5f02e61fac42e8589186622fc1e0824b057e219c3ed843d09ed06fe052804b166a09420dac5fd034312a46af40d5814a12b479d80d4833f1eac002419d8f5a1d343a58513166906461288e3b014a07cc027418d9b7616d40c18181038e0f2c027418b822a2d3a0c4c5890c5a3ee45e541878c7a20820c2ca3f14aa1f544e941078e9e041c3a5417f9532299452882fb14ed05b65328bc914ed039e073839682d7099451f4165955a169455b415780c617a20aac5050cae126a0a7c591052d05060bf85b082472d3c027875103e216c208bcab114fa295c85089d4820f3204168410391b61d3a070cac513b62f4452340cf8b4e009a066c83b0559032e2f28e0a812f025c22d40bf895a0522058ca430162290205ec8d904410096282877b0e9e2364012845c816328fc51d8207146d02be135804e8157287c50e901913fa37ac4d14033806628d204ccb191cb1023e38f8bf10eb101c62a882a680df291c1708a1480c706f4326862280ab2b3450a8a4705c2015201fc705001500f65388aa108f62a0a017c727005d00d661e8122805f184c2588c1c80570f4c507401b93de08cc505400b8e061c1c003c0230016001a007c0a71375002e011800b095e1d94011800f00360b6c0178035007a3e647e5806b00c20dec05d857307f200ac47091011152061c09588b8807b1eb427f82c70e9d00d6007801b005e002c011803f007a00d4038866c806b008c005800f003600bc01e862b007e01840358fcb1f3217f416d84af09fa107c19e83cd07020d342688525006900f62fe803c80c33e6408b40358ae60fe446f88dd11c2218c44888a9006a018436d86f914d211442e3406187da15cc030819500c62c8455d40638bba01ec064406193960d844ea84711642097c6f6403580de2842017c023069600d40178061015619c2030c4fd07462fec6f282ff042218a201ac319005e194c0af8561038618745fd82fe8037003c0118063006a0aac1638e3905863e641bd8da51f4e006c05d8fcb20f6232c5a28117070600aa00dc4fd1f3236941bd83a31cb2023c315801b15722b1c5248aaf13ba161c3d9867318d62204732806112b1006e1bd8f990e3e100400d873b0a4a232c10e8b45219e033c3ad408f874639643008045219d018e0078023001612bc2fe803f1f32018c28f8fcb007a026420f833d071600b40478116813338e41cf866c807b16c42d7818103060cf401e408f8ae617f401184af05ce012c02684fd083e0cf4204815502ea16bc1c081a109a218ac5dd852512b21d6410d88dd035622640478ab301062aea047c5730eb2237447088a9113201bc1f68083148201ec4ea40838b1e185203dc5dd17a101be50689c10bba02ba035cfcb1f322adc5668ac5148e276c50a8abf0706)))) (q (q (q (ReplayFast.packedGroup 6 0xab63c5857684ff1a942bb82e113bd08462fd8336840f275431889d0831b0f7c6d0415382a6063201bce23006e06bc0ce415382a60ab20d8c2f71af9054e0a9903d0e0226fc81e870102a606c44ef4079840e01e20d8d03d0e02054c6b1419f8a4e123a0a9c27f0e0e054a0c2ce2f0985054e0c2815304020b143a982b1033e1aac3e58a37147606c451942018bfa08420d8c6dd207a11ec29786d9033e30341404185858a1d4c00882890562067c35587cb207a1b7436c870500161c2c64188df11c6218c43f81850bfa3484100817f0de22f6c26e8f1c830b0ac41628753033e1aac3e586d900220a2438588e11152237c44888630016320c0a982c9042206c40bf8573033e1aac81e86db04b21bc40c28d1906e50b2669082118422075c1678f6482a70b140a9819f00220ac40ef852f0db21d4c35587cb05122dac46f8863127200ca162c70321fd0ac63d6819d04920b3c5a7419fa1de067c156d03d0dfa31720cfc19f04ff1ee481e419f833e40f438086f313ee19643d5874d0e9617e413f82c906923d3213fc6590f5617e4636898c833f19640c685f9033e16ba0c6d03d0de64182002c3810c9e388c5a0800502320632124c74d0e9e199463842118cca1c220f8c6471a2d01e63278b410e96046402781f100f2307a103c6550e962c641ea837083af17f40eb407f894a01fa0d2cdb10e7105864db8a1114fe02cc2408112827f12a438e41378d221a3c3248cbf0c8e186434a8693018204fc09b861b054e0be209fc131027e19cc31581af20661ae415581a502c20b1417c41a59f6a3ddc63982ab05b60be4162827f0e76232c5a2875b19ad05861fa8f4305b61c1c64182ad1b4a0ac410f8743040e2abc4fd8ab9142e23442c3823304210376234846d0a4e24b2068c0a102321162033c4ad01460342018c58706420ca4010889108621ca4576867d118e204c018875902c22374470882d113222a46d984c300ce02041f387c3101221241ca862d090a2c9c06e81d082f705842e885870dfa138c27381a51b8a05ec2d141a58ba205e431d81a482f70584124817a86bb269c1378a32864f296452e8a5302562952184ca75064e0c24526434b854e0a8c09b82fe86132da418440b78cfa3852048c72908f6024438088df11ba238c42c8863105a21fc634808d060e36cc2618411016d0c9e51b8ba1150902de05b855d01be0f7c425430994fe28dc3d08bda8137129416384591aba026c84342c78a1a3dba14ec5b10b5e060c1a0804e850702942888458845b29442958a5e840f2a140478a82840b281c26e8a088323029422e414b8a6e2a4a099caad0bca276a089cdff167a0912066cf3f0955031e79f87768163143c3a740a98eb208143ae409f840e2d3c28a82cb0e9d01ce29b811280e34334051904b0a1901761ea898c80b7284450585d1141900de3a78515188100a609988128027004c2db8251014a00a40268db7045a093c0f9802d0e9a1c54724401384a20294014809d002610cc84340299b0a013c3a883d708ad004e6db833106ba115c6c2824f03e600b43a68715070d00461638071184200440c882db013e02c403985b703921eac3d187ad0ef2016c1a5808b0e0e00dc141401180e616dc0e480710026004404f87ab0f461eb402d82c7015200b4383814b06c60a940638d690c9e1c5438b82ff0b5e0174066802882970b1c0a58070818f0b1c15380c700920a72039c70700e50a7602681e90a3a174a039c1c900e2027c3d187ad0ef2016c163807303220b6c6108283950a29d43948a7719063e9453084dd049621e45a2875c80e702a403982818e0a28fa054c071058e3082039c2c700b6027c3d687a300e20724641825f00e61eac3bc828b04a21aec15282db0151097e3828ab8839301c40098011013e1e8c01f816f161a396427882811a75064603882c716b2052e04282508153071c7d280a9150e26bc5048c9d1bfd02a60e380a9050626b207bc9b5151a283c2438437180902a63948dff11be23744718863105a21fc234846b0152118c50140a99c32137418480b7098a130c2af83e101be0c340a587f7136e20e4608835a80e3016c16380a901ee093c12886bb00e100de7f08c83038e3e945858037142e29cc54a829d137900de01b8a6314da280c23187290cfa0c9a01bc191140e282c26e8dff0dfa00da0c8c26f136226b44db86fd1d1e161c39482ed0cfa097c19340f7858e094407b85d30cca193c16380a900b61aec74f80c6815303dc2e982c70152198c0c840a9815207221acc0a504a102a616380a88393027c07b85d30f461eb41638e43054e04dc12881911b7e0f341eb84d11c52251c17f41bf88ae11641eb86a281ef016c163816f1c0e03dc3b38d8481ef3814739409f858e1d3c07b809f02df141401f40f7858e1d343a783d900223814620804f0ab2021425e409f858e1d343a783d91c0e07a4702804e80b70b1c6db824f04a200fc04f809502de0794027805b0e9a0f643a7405b858e094404f8db7007e02540b7824f02d207943d180f700b607245789087009e01743d583a10c421c1435340f781ee0d8c7ca416f858e06fa058c7ab0f461eb43bc82c7147623fc4a18a3d1492290c0588db7049e094401f8a3502de022c51c84dd0dfa14ac218872907122f6c3828a3f1a1e161c2e8875911be237444388591122) (ReplayFast.packedGroup 6 0x26e288809a80f71c0c055865105ce008c6dd864f0c8e18ac38380dd01c6040487f827b00f6043629b8f4a80f7040419f810d0cfa3e64639842711be2374470886310ba22a4019807b023504067cc8c730202404c070c10d0cfa1d6c46e88e110ba22a408d85dd00f6038451c83531469046e4ed89c906a62732086c153156e283451f8a691f1a08a4246410182c22b1a071c0a50a22129470885ad08bd037632880ab05ce193c71c81910e0e405c0118c830c8e3e6463986531b7618ac07182a50546043435180e90c3a0404708908702a608340e38fa50b5a1ce415f831b11a22c2c1a6886301b9038e055865105ce38e40c887071b760b6c78181af0386187415082ff027604c407190871c76193c80b80231906191c7cc8c731b7618ac2d685a906360d341a181a102a6146c1068fa504a6046c15f8a7301160dba0d7c651015638e432982a70d4609420c8c1c50302325c82d834a821f3e3453440ab9b7602ac0d78e048157008c6dd86510c9e191c3158e350b5a064408780aa84a7054c385820d171d02ae0a9870718e63e6414490ff1b4a02ac29282291906094c20390ef0cfa086446e88e110ba22a439d86ad0d62177418189c484a7160438b857c8157054c383898100d2237c46e82ab10c621747b280ab1cd200ca0b0ca6d02c22a3a0afc5dd1399008e6dd815f1ab641cc14f802304d602942d68252853f1c14839415f825e41ca075c0eb210d04be329815f025e026c01f412f8ca204bc0c08e34825f36ec382800b060a3b0a06ac62b0c3a0aa415382db055601a2061c5370f4e37fa04bc0a10a0e1162033c0a3008603540338707024e0d046db857f04a5019e03384ad17e604bc04b849f01850a066c8891f1c2e1882133c74f0a32310212fc52f0efe21545a48859168a0fbc43d8c7d18f602a41af41c99e7e115c22c8f8306761a8a0cbca991aa22a8a0b9c9111316254453b8c5513da05cc447402ba0a6310c0158573064e0b445fc8ab280572b040158ac681eb278c17089fa806b282418c8a04804b009401f402b94be065c55c4025804a30e4015842d0e2e1842015c025006a30e2012c025005600d638b8220805714140158a41004a1eb451d800d148643dc5248035146e365446f88870392278c18e8f8301da0b1451e86ff0c5a21c414040358a0a43dc0158a49148200340e489e3004a1de424e8e291892271414f80a1058a28f4133803480570724015800d04be072407a429f8a0a1dc212fc0250e2e43dc0e480250ef2097c28284571f0603b41628705053e19dc00682cf0d4a02ea167c1c90a0a115c7c180250ef2097c07682c51a7e0a7e33b89bf04fe27ba12fc0250ef2072428290f713f60a7c22b8f8301da0b1455789dd0d4a0b5412f429f8e2e009204cd0f71f961cbc14f8011013230ac04c872721290b161a08b4f1f410a7e5208727149102664f9872713f500960b7803f017a1d3c2568f4d0132009212bc265147108b613289ea813f1eb404f421593c608cc11641a3842a068a120cea713d508b64e287c9148106c6753846e82ef119455b411182ee291a072c9f313c627d415689ee801f003c4de40738c7e0ae46e8405d81ca0aa200cc351198e0e3a006c01900ba003200cc019207901762ff805d0292010c162406599aa130a00cc703001a17fc00c806507d63c9a032c00d0bfe163400c8a4f14be1ca42f9805d0882095c528822d09ba019414f8f2680cb28cc528878d14aa294c2c389c71206054c50d8d7d0e0e237c4718a4d1a42218c448881310fe06c40c982430482019200cc2570b1a00342f98d5b002201cc5458a9514720064669870707d629d41678a8680e711046ad82f90022054c12b858d001a17fc2f985cf0f561c1c19b83eb190601cc5428a17157228c411d811080e71104690831f00e50cde220815313fe28fc5248a37143208ec2c38cd30a6e11f47b34073953229dc2c38351117a01cc26d8e2315350c7e220815309ba314c3c68855168a217c1be879a85f3017462e42cf8f1a05c212bc58d04ae0b3c17c843119ed0be612b903c85ef2a2c2188a6885bf2a242188a66859f273421889c8859329ec3728a7c84af00342ff804300ba095c162c707063d095e2c68257057b1c1c8764257886e0af2126ca05086e281a09fcc430592219a088c47d0b0e0d4445e8b0709b639fc16440bf89ba093200cca3905be2882006c01916c61eac09f874f022230ec32f8e250c9218ac02e800d017e1162006cc510e0a310c38182890e5e1c1c0a9800719be071c40988670fd2237c44787cd1d3643fc1628791002e1bc4006859f04ae1ed2044c089210d092e24c824a85933d6c5148731151904fe00c86611b0a2bf402e864917562d8c08681af0c56381438381c70e06320c3828153027e0a9415382db035633fc10b870518861c0c16288df11ba221c409889900360b24167823308562702167c9f312621852164c70513e208cc6c042c58e061c1c64187050ec60b143428a3f1b022a645d08a8a858b283c5208a9b17422a3209fcc4302a61cbc628881311be0a2474d90ff16161d8c3ae878d0a8500663d5874b003201341e887ab05f900663d5874b0e9a046402781ed0dae006409f422994f614dc545402998a200a474d413f8f5619fc114813f0a3908a638287ab0452008a02ec6590bf21eac2d7805d0e95)) (q (ReplayFast.packedGroup 6 0x13ec00340d382a21ec425983bf01a61afc09e85828033089400b81c704e21e0455b89db155a29740a58a71032a161c23e801884e328fc51e8a4704e228ca13dc72b1301085e2ec821684cf092c0548c7d06c1094e3498c6a83c3078470d424b926e250c136893e848b1ec402b82950d9a10740ed862080d7002c25287ad00d502260758088811b023405a8244844f2a3c0068a90839731143a9820d07ea3e94641875d11be238c431887f1afe092a0a5c14b1505064e4268394831b361c4b840e9854a03a402741778f5a00da077c0ef096d0596076820681a3116c06882c280ef01dc61c41338b0e29e2086c459020312b476140d98616130c6bf83b506220f9c196882f06b5032e20585290ab902f66b881cb09a101de0298f4904cd014e3b9874a80830e8c32a85090d3500fe0c18d5a803f1c1c01f8041190608347cc810d005e054c87f801f0bee05dc6d28053180e01f200fc03f0082320c106802f21fe1c147cc81530222007c37a807508e60dec13788df11c6003c42c886310fe12d40ce40418e0a0102019ca37017a00ca039c75900be1d6a020c5571f320434017836521fe002c088801f00ee05dc065875911be2374470889110ba20b44548073124e25944cc89db155a2a4c55b813302ca089c5e881930d6618e431d83e10082213c42887e30f82139c06c8db280e7054c73c81010236263c5448aa513a2245482a82df09ca177403986b3031a130a065c01f02a619dc129867d05ee3e344e98a8b123226444ab8aa50c6e046c0d288cb1052032c2624177a1fe04440bb89d680ef01dc877419383261a341718e5084b7190412d83e880ef00bc00f90ff0222002c2ab8f99021a0d940a98da504f63e344e98a8b123226444ab8aa50bca14ec29c86370236234446988cb10b222a44148bd1185a1a0c3f18ae5109e010419483b306ce0bdc03b427b805e43fc088812b13a205de136837a82371df409586371f1a30ba065c637185e232c5a288d110b21d643ae80a90d020494572884700ee0ed4190839480ef032c22680771aa9014e00f80750dea11ec6418fd500a62ff410681c711ba217446f885902a6112408d8a7114c60dfc533410d807e31ca017c02f0291017e086827a805f05dc2fe802f1ab61c1402b800b0b6216bc19e833305ce041425c8e0900be076a0cecc6908f60c742ae84a11afd0076471887f11be218c42c8c6908f600742088307011a0c4c18741779ab608040a44145828a193c25c85af03b60cf4199805f1c1204120afc0a31b6e116c19d8e38819b002c06680a3170236da083c3f5001a1f2a002c7ad0d6a0012082c6230c4e0ff41d640bd8a6e28e203ccc230d4d01ae05e800a805f01e4220806b020a43bc03c844100d61c147cc800b005e057c5454105807e2a4a03cc079036a29c203cd0ff036a43bc3be8273140629ac51a862f05c2307446e810502ed01ae87f90ef0e0a0a1403587790882054c27280788207143c3d682eb0206041a058c50f0f5a0bac058819d07ae2cd2147cd7f10c22d245e6424590aa217c12242738e0a09ca13ec48b022509e651c84df148d09ce2b990ef0e060b5455c425b95c230ba129c28f156d08c63d681d8845328445078bed1419087613989ce840f081c1b184d309ae0fec060420781e22c42015c5e70055059e05b8bd715d9043e1a8848b186d03861a88a3280c304ac723402f82a601842b9807901c20374087822702ce139480f8a0308a229ac17086e50c5e13040174167940e2a34861888d1a5901e603c89ff13822834507829b1caa0de203cc07904460b842a69107080901e62b981670c5e3182002c00500f106ce6218aa51246294c55781b3152d00ee81a8a0b141e081c01d8705141a175c4e0403b8bfe27fc3818a170f0208743d88a090e0e28144e0827913be04b46c088dd00750876256871c840f27fc0338eae832313940c841f98096108c1ea825a83ab009c1a741ab967a23220b1c73302c504a629f812882c706ac4ed8163148d06ae10381ab02c628f20d9c2d114f106ae10386311482058e136827c820b026438387050016071c0a9870310ba226439d8c2f043a08a415581050d0a163c0418ded047608fc30981ab03aa058c84983b70462243c4c487df101606cc0fc834a84630edc2728391130a25244838af28453280c1a98a06843b29ac1a98a8c82ef1c1400581530e0e1c0c55c8ab702ee043c2b9822917dd071629d82e50eb9021e043887a813716c414e81830302026a0cfc4dd033d06be29584dd086217443c480b711be216401884448343045457841919692000464341879b760a720bcc52f043901f63a9807c810f1be404340ab9f3202aa0b6c753084d05860958608827700746714131a1ee2fd208dc15302d9040637c818681eb17440bc40f38a9221ca003d0f7000d027604e908681d303a48434095812a421a071c0f3210d02160429086803b0074217844102a6008422540e1939a13944e440dd846228e2055cc73159a0a3c037875a80f7122c19240578c9e1c0c3158647004601ec02b825918e6340446190ef19fe05644ef89c1141a19f46f940578c8e1c0c327807b004618ac87780ab00ae01be0378acc80af03746398cff00ae088a06ec0f513bd015e625867d05c2015c4e040ab8c8e193c03d8703036a43bc7cc802318e618ac38380e119fd) (ReplayFast.packedGroup 6 0x2ed201dc1d70bfa0134091401d8496002450a801113be0a2c0068a110e0e281447c8d810e0643fc382805100ae281c126803b0e5214dc05b88df11ba224444c805d141e372c6898391140208e411b87c30f7e20244028065041227fc504807b0b3206d400e8a0280f7283c50880b711c219f450580ff02ce09fc0fe819a80cb284433e862b169e020c02d81d1090901763838009142a014402b824d140a1c0c87f8a070a6e36040068a11016e238c43f801113be0a2c382860d04622bc43718a090c4242740278bd913fe0fdc50080911406145c19d83da80af0034382802502de2bc40984051801228540068a111b021c0c87f87070e0a0e3401d8007004a0e8c0aa804e80772814503824d0e5214dc0c280b680131c1c5028d810e0643fc38f800900a2284403d8a09006a1dfc02b8a0b00761bdc2c3806501a6281c12684df00ba0e340ed84c310da20b441588631026237446a829916d6232439e8a01051a19cc254909300c624a416b405d831a01ec50480d3140e137c383824d00ca360402b8a0b0b0e1bdc0048051142200ec38190ff0efe00d438f8a0511f203a4849805d037a070c060811d01de304c02786730762232404788df11ba204c42e882d19421314321808101fa3dea077c00900ae03a4849807b1412034c50384df14161bdc38190ff0efe1c7c077873d055627fc15b835913bd03be03d8a0901a6281c26f8707049a1c0c87f877f001228146c088d11196218c5a28829053237645008119022a12a422c405d8c4e18a465f813700ba39ea074c07b1412034c50384df00ae282c37b870321fe1c1c01a84ed13fd034e032805714161bdc0048051142200ec38190ff00f628243bf871f0e661c1c50280d301d219cc46488dd10ba03bc05e862709b63cfc39e81bd052d03be004805701de03540288a11007603a430f83ab0e0e281450586731b0201ec504870321fe232446f88910d96280421086950e0a31344ef809d014a06b402740ef801201445088057007603a430f8707140a282c339807b14121c0c87f88c911ba217437b877f0e3e1ccc26d84cd0e7a0aac153829681d3034c02b800900a2284401d86230c420e8c1d580e9009e351c0f281e70ad202746ad40e98012014450880570076034c310850701aa02946ad40d588ba11642548d9081a7019402b8a0b0dee00240288a1100761c0c87f807b14121dfc38380350c5632fc28380bd01a6424c07680d481a7015c50586f70e0643fc03d8707006a131c4ff406580120144508805700761a4c032813902ba21941d4864b0a0e135c26886a301da06fc22e8c010952005600a8e1680cb0634125800900a2284402b803b0d260f746c08a0b0b0e1bdc38190ff00f628243bf8707006a1c7c5028a07049a137c0328c130c4203e43158e971d9a232c5a2882916d602a42628291010204943fa40658496063403d8a09140e137c383824d00120144508805700761a4c1ee8a0b0dee1c0c87f877f006a1c7c50288f9071a0e9c1ce84c3034a20b4415864111ba23545b5873d05b615e4155909300c6094c07440578e0e01ec01a8a0900a22844004870321fe1c7c5028d810e0a06d4500848301a6283c02b806502721a4c503824d0c4239f426f838d1d262182032c70501a6283c02b805114220a5400481b5140217e403d8a090e0e28146c0870321fe20d40778d5b00ca1c24052850705fa1c5c22c40ef8906281c4748e7d0ce606aa069c07b14121c1c5028009036a28046c0870321fe163c342830105a102e63838705020a188c09e8e7b01de0504079407b80f63aa2043c0d31cf501ee0288a110012129438190ff0e3e1c1c5028d81050601c44d08065141600ec2c38cbf00f6173c2ff81d51402281c126848b0a6e39f471588610ce620b46098d8f071a2ce4175407b80a2284403f800880cb17e4334829c80a300243998707140a360438190ff0e0a1aac3be8051036a280417a8a09094a31344ef828300ce0b1c4d0818300f6281c09e82c1069e0b6418a8d5d030e07d40f4809d085a002e381834b20b60a8a004c70321fe1ccc6c080fb1402002401780508013063412587070e0643fc382800b01f628040a58a05140e14dc50184e5038e054c38f88f91b02021c4ef80091416161c032852d0f2628240b0815b0eba02a405c82f102522ffc09040658bfe11ec0e98a088013021c4ef80fb140217fc383870321fe1c14005814b1406281c27281c702a61c7c03288dd10ba00244ff40658e0e281438190ff140e14dc6c087051c2a051c3398a0f052a015c122831d0c422824634838d00c9021e07d8a010bfe1c1c38190ff0e0a002c0a58a05140e14dc50184e502a61c7c4ff84ed212607140a88a0b04220b9c3c989a11412021c5f041c588f6120450482dd134105466c0858713fe1c1c38190ff0e0a002c0a58a03140e13940e381530e3e281447c82b301730634125871f0a5a14dc2728e150eba051c05481c50f8e21340a8836f1afe0a3c4308321017105460c6824b0b0e14dc272871f0b720d5412d8395034a130c321882b11aa105a0a5c733045503ee3838a050e0643fc382800b140e14dc50184e5038e054c38f873311f236041a8847d117a0bec0a5828f10c2218c191885d105a237c26280fb0456063429b871f064a1cf439c814703c1052e1a8847d06dd034e02180d2827b))) (q (q (ReplayFast.packedGroup 6 0x541a7831d027a01ac38190ff00ea414c088805501761bdc00e81a706da04ac769800b14b100ae00a80230e0a1c1c09e82d3000e12941a782c10e0600ac141802d008a04c404e83a3009e05f403c8d46805b0f5c02781f5031d00ae015801500461c140358703189a0db2015c0150e0a1c1c003812f05b2026c6ad40238e0e1c1400384a5069e04f4011812f05b235741a081f1013623ac05c40238e0e1c1400384a5069e008c04b8793010e363a011c7070e0a001c1a7813d05a620ec252802d03f60cac6c882831ae239ec609400f84de003a00ec06121dd005600a87051ab603340a4400b8e0e1c1400384a90392013422b84591f060cc421680851c7206e40be800a802b0054011802b003a19740fa81f3049e1c0c3838705189a40b200ec015003a00ae01180150e0e1c140038f3f006a00ec0158f8306821a8c086403b802a008c01a87070e0a001c79f803b1f0604040df403b802a008c01a87070e0a001c79f810108ad00d63838705000e3cfc01a803b09ae3e0c1e680ae80771c1c38280071e7e06fc38c8409007609ac22e8175010a02f41ff84d080770d042d68e34806b1c1c3828007062a060401580cf1f060ce4075829c80573a0c2d74023802a1c1c382800700460c540158f3f008a070405e83a3009e356c0528181011203ac0ee839680570054011801d807e0c5200ac7070e0a001c015801d002a1a4c1a180350c9a00ec05e906b0c4e06ec25c81e70086356c0938255040623dc04e403b803a005430f8d91075600ac3498035009a08bc32686950e0e1c14003803b08b6356c3838705000e06b404e403b8e2e1c6436b81eb03da43e201ac02b003a005473d86730e0e1c1400380090e0643fc79f8d710746364430f80d5009e039c13580a11f2e14948498c4d12a627a44f289f10076237a00ac01d00561c1c3828007006a010479f8049017a134431080c7002a3002024c01d005601047c887070e0a001c6c8826b1ab5010632688ef0c4632c40f186d30e2a1b4201ac7070e0a001c0ab8063121a3e4407684d7040e045406a401d803a1c1c382800708821c0c04c8c43008200d45508a9914a22a5c0cb8a9b0baa1bdc3658173025a223a020c01d0e0e1c143818a7b14fa29e45418a4d128217540208525039a223c1b940418e0a1c1c53d8a79149a1754381800921fe0b240ca89ca806b0074004870321fe1c1c382852f006a2adc5568a5d21222afc19a84830baa18943728261041500d63828017006900ee4488863021e1b2c4d840358e061c1c38281b30dee058c87f852f001200d4849803b09b61234064403b8dee058c38190ff0a5e1c1462180990e0e001c00480c905e60b8446f88dd00d2221c448854b10ba0aac08b831d040e117422b84ad1d0a35b201ac7030e0e1c140d986f702c643fc2978009098e0322015c01d0e061c1c38280750dea00d40158fde806b007438287030dea1c1c03a90ff064e001c004803b006a12b4007826f022100ee38190ff0a5e1c1426d847311c621fc5ec90ee806b00743838705000e1c0c22b82811b22375200ec7070e0a001c00680250a0a01dc38b82211b2204c426b8657037d002638387050012285400e8035000e0094035850500ee1c5438b822121f60c5c754811f007624043b640358e0643fc0048a15001a01b43838a050e0643fc5038537003a424c6c08009142a0034508867d0e0a09ec46f8863112200d450487ad008228041a885db0d960bec1148a0b0d6a280a020c03514121c1c502870321fe281c29b824d003a002450a8d8100820ac40da85fd18a2054c0a28d13141d01060048a15001a1c1c502870321fe281c29b8705003a424c13d88dd049a360450585870082277c37f8712808306341258009142a00345088d810e0e281438190ff140e282c0b3870500b600d45048537003a424c13d88e11152237c443824d0cfa23e40bb80b1141e054c50189ff046a344c0c482ad0062090c0bd4035801228540068707140a1c0c87f8a070a6e1c1400e909304f6237441688df10c609345088d810aae0a6406d8a01006a282c02089df0076054c501847b035d00ee0048a15001a3604009c707002612a41668b351b0a2d72009c4a9002500d65038707140a002450a800d0e0643fc29b8705003a424c13d88df10c6360414c8057140100760048a15001a28443838a051b021c0c87f801d0096012401a803b1412014c50380b711be218c02880350e0643fc6c08707140a002450a800d003a014c50387050022277c07c804b009200ec504824d0082015e0da802e8083284447c8a0b00b60102029c2cb02de0592020c18d04961bfc2c3867d0e5202dc46f88e1110e224440981ff115203d4157823918fe2bca01dc00d041208c404f866a806b002450a801d05960034508870321fe1de43c4874f0a2a282200ec009142a1c0c87f800d00da002450a801113be00345088707140a360438190ff003a1b6436e81530dfe282c0da809f1402282401a8483181900760048a15001a28443838a051b021c0c87f801d09b600ec118836b00a628247a687170082281c10280b71406237c22b88630676014614c8a008077092c0048a15003a136c4ff801113be360438190ff001a284433e8707140a23e43828099004a283c503824d00e6163c46f8813112208e411b8dcb140200ec02d807b055e) (ReplayFast.packedGroup 6 0x3438190ff000a041c00390ef0e0e071c0a98c830e0a05b4471887f11ba20b446f88630012006448c8a99151629a451f847b1aa6137405f80b51822036200cc00d0022005c38190ff000a041c003828921de1c1c0e38c830e0a05b4471887f11be218c42c80090b2616442c3801904022c2c0b886f08033054c54b820f14ce2454544819f08f6354c2088bcd016a010200bc707000e1c0c0028c8321fe1c14083816d11be218c49c8032802700343818707000e001464190ff0e0a041c0b68017003e3f8c0ef88df10c600640068707003e10344488703000a001c641800921fe004c33e835d0bb636642a9401f895a09746db874703ed004e00680050025006600380090e0e1c1451b8a39147e0a641098a33134a12a40f781f6802f00145818017003e00343818707000e001464190ff0e0a041c0b688df10c6008c51c8a3f13c60a6437f80188047346c1328008803f1c1c2c58008802f00343838009002e162a00cca3d036a28ca00bc7030e0e001c0028c8321fe1c14083816d11be002400b8b031026218c00c81b10011006e131847080331c0c3838007000a320c38288a113e206d479189e4802f005c7a8843704ad005e4f4843713d500560998a7a801721b446888df098a130c4a98042800b002c0048703002a001451a801704ca007c4f340178e0643fc0058007000a298c0048a3505c200641434005800e001451c82410e0643fc0038a390e22006c113878b002e19f43d687070016071c0a980090e0a0ac40088037042e424c10c823b027e237200dc703000e28e400a800b0012099400f89ea800b005c00a800b000e002438190ff0e0e1c14394800505c20a2401182e1038e054c00680110462085452140058e0643fc39480170e0e001c00581c702a60024382801b146e14dc012800d0032343c4f187630466237477683770b0e29040028a3c804b1c0c87f801b002a002c38280238f2600bc088401b8e060054005801b0046007e3c9801e8047006c38190ff0e52005c00a800700121c1c3828023004a2a0c007879311be02aa012c0230036005c00a84af0016054c38190ff0e0a1394012867d0eca43ba012d0ff0f02087c15b879306d9008e00a800b0f261c0c017401b8e060054005800d21de00bc00c87ad001a1c0c87f8729002e1c1c003800b038e054c00487050cfa1e2c3ad88df00360764014401b8cfa1ca43c5875b11c222a446f888711ba071c0a98c43102637c4119801b13d223d408580e502ce17444388537008a00c200cc7ad001a1c0c87f87290e0e001c00581c702a6002438282b1002200dc8498273188608ec77688130a6e237c53f83851a7229f200bc01500161c0c87f8705147e088c3c990ef002e1eb401789d3154a393c15689f1006e2ac200bc70321fe1c143838a7b000e2a2c53490ef0f1637fc46e885d02a62adc08d802f154900560a484b3018a002c0a9800700121c0c87f87070e0a008c355800d0f621c742fc8019002a005c48c8a7b1516295453482231bfe11f402488dc802f17e4006800700121c0c87f8707002e0b8402f8a37146628d406e88bd1479005e38287070e0643fc003800d001217e400c8017146e28e451980c31469005e00487070e0643fc00380170299008e877825907da19f401282e1004500960e38a37147227145198a350a6e06541a8847d068d008e0a6878b002f09b44e689c70186272200acab7150601bc5498a5d018629c2005c00b002a17e403f4015802a01c40a440158e0a1c1c38190ff0012001c005800d18e6181c7a780150a6e08b200ac00d002a1e04680401585c200347a1875d11be224413289eb13e2228417687930689003e7a18ab7155a2a4c4fc8587086e0a4a005c0090e0643fc382800b002a044400b8703002a1c1487f800b00120444011825d001d008e38180150e0a43fc00581110012003c252806702be3cba00bc26506d9005600584a503521eb4058850f0e961d3c0d081028017129400581a90f5a143c124818b0e95002e004870705d206d438282590e063e640038c73001243fc383800b1a3605ac877867d00e6237c448910904ca03842e2400b836a019c0a440078e061c1c382800700161de400a8077002e008c7cc401780161c0c083401580161c1c3828703002a04f40834015804a026400587790e0e1c1400380090e0643fc00a83f51f320b041a784a5085a0c747c1879301e2364400b84d10a4a1514060804b08ee07e435181b7004e38e413a862b009a1d8c46f88910a9642e437b900c809b42443c09096804f009c38e404b9a021e043034049849606340c840478496097a022c24b031a05ea000c18d04960002021c18d043501061258cee807f092c3e1403b849606343f34035831a1f12016c18d008d00ae0c687d6803b092c187401580161c0c083802500161c1c38280070e060b041a784a505b23e0c00e81090cd23e62005c7070e0a001c3818015027a0b041a784a500563e0c21680f1001618ac0df81f503e607a4151802d1aba04d4042402d81320d3c18e806b21fe068c23f80e321820cc4292801705e60da413b802d11bd002e3838705000e00541a7813d00563e0c04c831d094a0b04035870321fe075400e800b0f26364400b84d104ee1494179836911be058c016c6f70a9500760848d5d058e0504042400b805609cc3838705000e)) (q (ReplayFast.packedGroup 5 0x320c00490ff0e0a000c47f8a39147e09e421b801502a628d423d80470026321c4f1800b0116218c1288299055628cc03e873d096a17fc46a887f0339005600180090022181a001c00900060564008c001095a00340028007002d000e004870321fe0af474c88dd10ba237c42c8005001a0fd40038c730e0e320c0a9820d09da123439e8c6305560ae415d800313d6298c23d869704a1000e0028703001a0fd40038c7311ba217410681530e7a0aac8498707038e20b446f88590002031464184c50986035c1dc82a506c60bfc08e800301be1fdc3fc87ed006a024c0108b6480070014003800d041a1c1c0e3815311be218c46e82bd0e060fd4639800921fe1c1411f80b510ce354c00a8a6880030af40028703001a0fd40038c730e0e320c00490ff202e000c0a981c7041a3e9400c89ad134a26a44d788ed05c23a6401c81cb11ba0044000401981660ad45e9811310c60b8447f82690015000e0069017001200640018058803300143818707001a405c15e83f5000e31cc641800921fe1c144d689a5136626bc476843705c23a6426f817111ba0d7442e882d036a131426180a713620e3437b858708a630cc74082ed09da1cf407b862b0c8208fc15d8621005639ec3f9811d01bd000e12382bd000a1c0c00683f5000e002487f80b3056a000c00c826f090e37f443188df02f100660598a3b14a20b8413e4003857a1c0c0048007000a0ad4123800d07ea31cc3838c8321fe1c140da81990dee000c26f821c800702cc21b801912222a6451d8a9705c22e2424685870c62190432188df11ba0bb4431885d105a08f411f84710e7a130c1ab83550576000a00cc437016609bc2438dfd11fe218c00540179b6e028c068825c802b10dc3818707000e001464190ff002a218446e85bb08e1005621b8703000e00346398707000a320c00490ff10ba20b439e84c50556035c6ec82a511be0b6c40b88630035004e04684370a5a08cc37d814f0026011c43b85930b0e007401f8c7b015200ea009c77f086e0bb4433881305de218443d88dd0426099a008c82d10ba054c1068c090e721cf426284c30c7e18f407e830d07ce00b40c9400d8012003411d9093002208cc68d400d800e1c0c87f800d0e52334c00889eb04ae0022006c00d0e061c1c00380051906002487f8705020e05b446f801302a6071c409801521fe320c083816d11be218c0e3858b11e2054c40988e310fe43bc00b8d21211605fc234801909ba36f406589e511be216409d801c80332a2c1c78a4e802f00bc68d8d0b0b0e393a00ac00d0e061c1c0038005190600243828017003229dc53a8a61002a137410083088033) (q (ReplayFast.packedGroup 3 0xaf40008003156e2a845238a9300de2e2c21b817111be238c52e885910c621fc25a800b02a6083401e8a711d46073c5e480ad02863aaa005c00d00061c1455b800515420af40038a93086e1c0c87f83f518e601bc0b88a5d0012291c5c588df002206d40074003800a00240018a3b00160044582400b8e061c1c00380051906003463983f521fe00240018a3b17122374416885d11be218c15e8a87086e1c140008153041a146c0bf848d04ca1e1439e84c5098612d431589ed0556035c1c68f65054a0d8c1538251049e0bfc0f28169012a207c027832f06ea0c6a001c001018a0af40028703001a0fd40038c730e0e) (ReplayFast.packedGroup 0 0x2b6483087050e0e1c0c87f8009000e00140068c7307ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1499982 : (runProg 6 (evenMask 217) (s1499982,get4 s1499982 0) p1499982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  intro h28 h84 h91 h96 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1499982 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1127 7),(R Z4065 u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z2003 71),Z2694⟩,⟨⟨(R u1 Z385 1),Z3763,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u28 Z1391 28),Z4129,(R u28 Z1391 28),(R u28 Z1391 28)⟩,Z2227,Z2814⟩,⟨⟨(R u6 Z650 6),(R Z3914 u96 96),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1589,Z2359,(R u57 Z2956 57)⟩,⟨⟨Z880,(R Z3990 u96 96),Z880,Z880⟩,Z1846,Z2485,Z3268⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3602,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1172,Z4081,Z1172,Z1172⟩,Z2049,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z460,Z3823,Z460,Z460⟩,⟨Z1468,Z4145,Z1468,Z1468⟩,Z2255,Z2849⟩,⟨⟨(R u7 Z694 7),Z3931,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1701,Z2379,(R u57 Z3110 57)⟩,⟨⟨(R (R Z948 u84 84) u91 91),(R Z4017 u91 91),(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,Z1884,Z2564,Z3284⟩⟩,⟨⟨⟨Z162,Z3654,Z162,Z162⟩,⟨(R u57 Z1234 57),(R Z4097 u96 96),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2117,Z2770⟩,⟨⟨(R Z525 u91 91),Z3862,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1502,Z4161,Z1502,Z1502⟩,Z2278,Z2892⟩,⟨⟨Z735,(R Z3950 u91 91),Z735,Z735⟩,Z1736,Z2404,Z3183⟩,⟨⟨Z1043,(R (R Z4033 u84 84) u91 91),Z1043,Z1043⟩,(R u6 Z1923 6),(R Z2616 u59 59),Z3320⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3718,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1339,Z4113,Z1339,Z1339⟩,Z2170,Z2794⟩,⟨⟨(R Z602 u5 5),Z3884,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1541,Z2333,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z806 1),Z3972,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1797,Z2459,(R Z3236 u59 59)⟩,⟨⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1965 7),Z2658,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1139 71),(R Z4069 u91 91),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2016,(R Z2698 u84 84)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3780,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u28 Z1395 28),Z4133,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2231,Z2819⟩,⟨⟨(R u70 Z664 70),Z3918,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u1 Z1647 1),Z2363,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z895 u84 84),Z3997,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1850,(R u57 Z2493 57),Z3272⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3620,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1184,Z4085,Z1184,Z1184⟩,Z2060,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z469,Z3829,Z469,Z469⟩,⟨(R (R Z1480 u89 89) u125 125),Z4149,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2263,Z2858⟩,⟨⟨(R u7 Z703 7),Z3936,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1710,Z2384,(R u57 Z3117 57)⟩,⟨⟨(R u28 Z962 28),Z4021,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1892,Z2580,Z3298⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3665,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u28 Z1271 28),(R Z4101 u96 96),(R u28 Z1271 28),(R u28 Z1271 28)⟩,Z2140,Z2781⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,⟨Z1516,Z4165,Z1516,Z1516⟩,Z2304,Z2903⟩,⟨⟨Z755,Z3957,Z755,Z755⟩,Z1744,Z2412,Z3204⟩,⟨⟨(R Z1053 u69 69),(R Z4037 u84 84),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u70 Z1938 70),(R u123 Z2625 123),Z3331⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3733,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u28 Z1378 28),Z4117,(R u28 Z1378 28),(R u28 Z1378 28)⟩,(R Z2191 u59 59),Z2801⟩,⟨⟨Z612,Z3897,Z612,Z612⟩,Z1549,Z2340,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z3977,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1801,Z2464,(R u123 Z3244 123)⟩,⟨⟨(R u70 Z1093 70),Z4053,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1973 7),Z2664,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1150 71),(R Z4073 u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2025,Z2707⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,⟨Z1440,Z4137,Z1440,Z1440⟩,Z2235,Z2834⟩,⟨⟨(R u70 Z673 70),Z3923,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1659 1),Z2368,Z3052⟩,⟨⟨Z903,Z4003,Z903,Z903⟩,Z1869,(R u57 Z2502 57),Z3276⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1215 u84 84) u96 96),Z4089,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u57 Z2070 57),Z2758⟩,⟨⟨Z481,Z3837,Z481,Z481⟩,⟨Z1488,Z4153,Z1488,Z1488⟩,Z2267,Z2883⟩,⟨⟨(R u71 Z720 71),Z3941,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1721,Z2389,(R u57 Z3124 57)⟩,⟨⟨Z1022,Z4025,Z1022,Z1022⟩,Z1905,(R (R Z2589 u113 113) u122 122),Z3307⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3690,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4105,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2154,Z2785⟩,⟨⟨(R Z577 u92 92),Z3876,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1528 u96 96),(R (R Z2323 u105 105) u125 125),Z2908⟩,⟨⟨Z772,Z3963,Z772,Z772⟩,Z1754,Z2422,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z1060 6),(R Z4041 u84 84),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1946 70),Z2648,Z3339⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3746,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u28 Z1382 28),Z4121,(R u28 Z1382 28),(R u28 Z1382 28)⟩,(R Z2196 u59 59),Z2805⟩,⟨⟨Z622,(R Z3905 u84 84),Z622,Z622⟩,Z1555,Z2345,(R u57 Z2948 57)⟩,⟨⟨Z849,(R Z3981 u84 84),Z849,Z849⟩,Z1825,Z2470,(R u123 Z3255 123)⟩,⟨⟨(R u70 Z1100 70),Z4057,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1978 7),Z2676,Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨(R u71 Z1156 71),(R Z4077 u96 96),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2035,Z2729⟩,⟨⟨Z453,Z3803,Z453,Z453⟩,⟨Z1454,Z4141,Z1454,Z1454⟩,Z2240,Z2841⟩,⟨⟨(R u70 Z679 70),Z3927,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1679 65),Z2374,(R u123 Z3086 123)⟩,⟨⟨Z916,Z4011,Z916,Z916⟩,Z1879,Z2541,Z3280⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1226 57),(R Z4093 u96 96),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u57 Z2078 57),Z2765⟩,⟨⟨Z495,Z3858,Z495,Z495⟩,⟨Z1496,Z4157,Z1496,Z1496⟩,Z2271,Z2887⟩,⟨⟨(R u71 Z727 71),(R Z3946 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1727,Z2396,Z3179⟩,⟨⟨Z1035,Z4029,Z1035,Z1035⟩,(R u6 Z1915 6),Z2600,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3710,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u28 Z1330 28),Z4109,(R u28 Z1330 28),(R u28 Z1330 28)⟩,(R (R Z2166 u105 105) u122 122),Z2790⟩,⟨⟨Z584,Z3880,Z584,Z584⟩,(R Z1533 u96 96),(R (R Z2328 u105 105) u125 125),(R u57 Z2915 57)⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,Z1768,Z2437,(R Z3232 u59 59)⟩,⟨⟨(R u6 Z1069 6),(R Z4045 u84 84),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1951 70),Z2652,Z3373⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3758,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u28 Z1386 28),Z4125,(R u28 Z1386 28),(R u28 Z1386 28)⟩,Z2223,Z2809⟩,⟨⟨Z633,(R Z3909 u91 91),Z633,Z633⟩,(R (R Z1582 u91 91) u96 96),Z2353,(R u57 Z2952 57)⟩,⟨⟨Z863,(R Z3985 u91 91),Z863,Z863⟩,Z1836,Z2476,Z3264⟩,⟨⟨Z1110,Z4061,Z1110,Z1110⟩,(R u71 Z1997 71),Z2684,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3495,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z1129 7),(R Z4066 u91 91),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2004 71),(R Z2695 u84 84)⟩,⟨⟨(R u65 Z396 65),Z3775,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u28 Z1392 28),Z4130,(R u28 Z1392 28),(R u28 Z1392 28)⟩,Z2228,Z2815⟩,⟨⟨(R u6 Z651 6),Z3915,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u28 Z1598 28),Z2360,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z889,Z3991,Z889,Z889⟩,Z1847,Z2486,Z3269⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3610,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1176,Z4082,Z1176,Z1176⟩,Z2051,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z463,Z3826,Z463,Z463⟩,⟨(R (R Z1476 u89 89) u125 125),Z4146,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2256,Z2853⟩,⟨⟨(R u7 Z697 7),Z3932,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1704,Z2381,(R u57 Z3111 57)⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4018,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,Z1886,Z2565,Z3291⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3658,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u57 Z1235 57),(R Z4098 u96 96),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2124,Z2771⟩,⟨⟨(R Z526 u91 91),Z3863,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1512,Z4162,Z1512,Z1512⟩,Z2297,Z2896⟩,⟨⟨Z739,(R Z3953 u96 96),Z739,Z739⟩,Z1741,Z2409,Z3184⟩,⟨⟨Z1045,(R Z4034 u84 84),Z1045,Z1045⟩,(R u6 Z1924 6),(R Z2618 u59 59),Z3321⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3719,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1348 u59 59),Z4114,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2179,Z2796⟩,⟨⟨Z607,Z3885,Z607,Z607⟩,Z1543,Z2334,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z809 1),Z3974,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1798,Z2460,(R Z3237 u59 59)⟩,⟨⟨(R u70 Z1086 70),(R Z4050 u96 96),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1967 7),Z2659,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1142 71),(R Z4070 u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2019,(R Z2699 u84 84)⟩,⟨⟨Z421,Z3782,Z421,Z421⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,Z2232,Z2823⟩,⟨⟨(R u70 Z667 70),Z3919,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u1 Z1650 1),Z2365,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R Z897 u84 84),Z3999,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1851,(R u57 Z2496 57),Z3273⟩⟩,⟨⟨⟨Z88,Z3623,Z88,Z88⟩,⟨Z1193,Z4086,Z1193,Z1193⟩,Z2061,Z2753⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,⟨Z1481,Z4150,Z1481,Z1481⟩,Z2264,Z2859⟩,⟨⟨(R u7 Z706 7),Z3937,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1715,Z2385,(R u57 Z3118 57)⟩,⟨⟨Z1004,Z4022,Z1004,Z1004⟩,Z1895,Z2583,Z3301⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3666,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1274,Z4102,Z1274,Z1274⟩,Z2141,Z2782⟩,⟨⟨(R Z574 u92 92),Z3873,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1517,Z4166,Z1517,Z1517⟩,Z2306,Z2904⟩,⟨⟨Z758,Z3958,Z758,Z758⟩,Z1745,Z2419,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z1055 u69 69),(R Z4038 u84 84),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u70 Z1940 70),(R u123 Z2629 123),Z3333⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3735,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u28 Z1379 28),Z4118,(R u28 Z1379 28),(R u28 Z1379 28)⟩,(R Z2193 u59 59),Z2802⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,Z1550,Z2341,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1820,Z2465,Z3246⟩,⟨⟨(R u70 Z1095 70),Z4054,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1974 7),Z2666,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1152 71),(R Z4074 u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2028,Z2721⟩,⟨⟨Z442,Z3789,Z442,Z442⟩,⟨Z1450,Z4138,Z1450,Z1450⟩,Z2236,Z2835⟩,⟨⟨(R u70 Z674 70),Z3924,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1661,Z2369,(R Z3073 u59 59)⟩,⟨⟨Z905,Z4005,Z905,Z905⟩,(R Z1874 u5 5),(R u57 Z2503 57),Z3277⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3641,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1220 57),(R Z4090 u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u57 Z2072 57),Z2759⟩,⟨⟨Z484,Z3839,Z484,Z484⟩,⟨Z1490,Z4154,Z1490,Z1490⟩,Z2268,Z2884⟩,⟨⟨(R u71 Z721 71),Z3943,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1722,Z2390,Z3158⟩,⟨⟨(R Z1025 u5 5),Z4026,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122),(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3696,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4106,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,Z2158,Z2786⟩,⟨⟨(R Z578 u92 92),Z3877,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1529 u96 96),(R (R Z2325 u105 105) u125 125),Z2909⟩,⟨⟨Z778,Z3964,Z778,Z778⟩,Z1757,Z2424,Z3211⟩,⟨⟨(R u6 Z1063 6),(R Z4042 u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1947 70),Z2649,Z3341⟩⟩,⟨⟨⟨Z368,Z3749,Z368,Z368⟩,⟨(R u28 Z1383 28),Z4122,(R u28 Z1383 28),(R u28 Z1383 28)⟩,(R u123 Z2202 123),Z2806⟩,⟨⟨Z625,(R Z3906 u84 84),Z625,Z625⟩,Z1575,Z2346,(R u57 Z2949 57)⟩,⟨⟨Z854,(R Z3982 u84 84),Z854,Z854⟩,Z1828,Z2471,(R u123 Z3256 123)⟩,⟨⟨(R u70 Z1102 70),Z4058,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1988 71),Z2678,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3589,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1158,Z4078,Z1158,Z1158⟩,Z2042,Z2730⟩,⟨⟨Z454,Z3805,Z454,Z454⟩,⟨Z1456,Z4142,Z1456,Z1456⟩,Z2242,Z2844⟩,⟨⟨Z682,Z3928,Z682,Z682⟩,(R (R Z1687 u105 105) u113 113),Z2376,Z3095⟩,⟨⟨Z919,Z4013,Z919,Z919⟩,Z1880,Z2547,Z3281⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1229 57),(R Z4094 u96 96),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u57 Z2080 57),Z2766⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨Z1497,Z4158,Z1497,Z1497⟩,Z2273,Z2888⟩,⟨⟨(R u71 Z729 71),Z3947,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1730,Z2398,Z3180⟩,⟨⟨Z1037,Z4030,Z1037,Z1037⟩,(R u6 Z1918 6),Z2606,Z3317⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3712,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1333,Z4110,Z1333,Z1333⟩,(R (R Z2167 u105 105) u122 122),Z2791⟩,⟨⟨Z590,Z3881,Z590,Z590⟩,Z1534,Z2329,(R u57 Z2916 57)⟩,⟨⟨(R u1 Z795 1),Z3969,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1769,Z2444,(R Z3233 u59 59)⟩,⟨⟨(R u6 Z1071 6),(R Z4046 u84 84),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1952,Z2653,Z3375⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3759,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u28 Z1387 28),Z4126,(R u28 Z1387 28),(R u28 Z1387 28)⟩,Z2224,Z2810⟩,⟨⟨(R u6 Z638 6),(R Z3910 u91 91),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1583 u91 91) u96 96),Z2356,(R u57 Z2953 57)⟩,⟨⟨Z866,(R Z3986 u91 91),Z866,Z866⟩,Z1837,Z2482,Z3265⟩,⟨⟨(R u7 Z1113 7),Z4062,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z1999 71),Z2685,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1130 7),(R Z4067 u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2005,(R Z2696 u84 84)⟩,⟨⟨(R u65 Z399 65),Z3776,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u28 Z1393 28),Z4131,(R u28 Z1393 28),(R u28 Z1393 28)⟩,Z2229,Z2817⟩,⟨⟨(R u6 Z653 6),Z3916,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1611,Z2361,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z892 u84 84),Z3993,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1848,Z2487,Z3270⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1178,Z4083,Z1178,Z1178⟩,Z2054,(R Z2750 u125 125)⟩,⟨⟨Z466,Z3827,Z466,Z466⟩,⟨(R (R Z1477 u89 89) u125 125),Z4147,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2261,Z2854⟩,⟨⟨(R u7 Z700 7),Z3934,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1705,Z2382,(R u57 Z3112 57)⟩,⟨⟨Z952,(R Z4019 u96 96),Z952,Z952⟩,Z1889,Z2567,Z3292⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3661,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1237,(R Z4099 u96 96),Z1237,Z1237⟩,Z2138,Z2776⟩,⟨⟨Z527,Z3864,Z527,Z527⟩,⟨Z1513,Z4163,Z1513,Z1513⟩,Z2299,Z2897⟩,⟨⟨Z749,(R Z3954 u96 96),Z749,Z749⟩,Z1742,Z2410,Z3198⟩,⟨⟨Z1048,(R (R Z4035 u84 84) u96 96),Z1048,Z1048⟩,(R u6 Z1925 6),(R Z2619 u59 59),Z3327⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3721,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u28 Z1376 28),Z4115,(R u28 Z1376 28),(R u28 Z1376 28)⟩,Z2181,Z2797⟩,⟨⟨Z609,Z3886,Z609,Z609⟩,Z1544,Z2335,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z811 1),Z3975,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1799,Z2461,(R u123 Z3242 123)⟩,⟨⟨(R u70 Z1089 70),Z4051,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1968 7),Z2660,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1144 71),(R Z4071 u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2022,Z2700⟩,⟨⟨Z431,Z3784,Z431,Z431⟩,⟨Z1429,Z4135,Z1429,Z1429⟩,Z2233,Z2824⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u1 Z1653 1),Z2366,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z898,Z4000,Z898,Z898⟩,Z1852,(R u57 Z2497 57),Z3274⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3629,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1210 u84 84) u96 96),Z4087,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z2063,Z2754⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,⟨Z1483,Z4151,Z1483,Z1483⟩,Z2265,Z2880⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1716,Z2387,(R u57 Z3122 57)⟩,⟨⟨Z1013,Z4023,Z1013,Z1013⟩,(R Z1900 u69 69),Z2586,Z3302⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3670,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1275,Z4103,Z1275,Z1275⟩,Z2142,Z2783⟩,⟨⟨Z575,Z3874,Z575,Z575⟩,⟨Z1525,Z4167,Z1525,Z1525⟩,Z2311,Z2906⟩,⟨⟨Z760,Z3959,Z760,Z760⟩,Z1746,Z2420,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z1056 u69 69),(R Z4039 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u70 Z1941 70),Z2630,Z3335⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3737,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u28 Z1380 28),Z4119,(R u28 Z1380 28),(R u28 Z1380 28)⟩,(R Z2194 u59 59),Z2803⟩,⟨⟨Z616,Z3903,Z616,Z616⟩,Z1552,Z2342,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3979,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1823,Z2466,Z3247⟩,⟨⟨(R u70 Z1097 70),Z4055,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1976 7),Z2674,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3557,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1153 71),(R Z4075 u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2033,Z2722⟩,⟨⟨Z450,Z3791,Z450,Z450⟩,⟨Z1451,Z4139,Z1451,Z1451⟩,Z2237,Z2836⟩,⟨⟨(R u70 Z676 70),Z3925,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1670 65),Z2371,(R u123 Z3083 123)⟩,⟨⟨Z907,Z4007,Z907,Z907⟩,(R Z1875 u5 5),(R u57 Z2505 57),Z3278⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1223 57),(R Z4091 u96 96),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u57 Z2074 57),Z2760⟩,⟨⟨Z490,Z3840,Z490,Z490⟩,⟨Z1491,Z4155,Z1491,Z1491⟩,Z2269,Z2885⟩,⟨⟨(R u71 Z723 71),Z3944,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1724,Z2392,Z3172⟩,⟨⟨(R Z1027 u5 5),Z4027,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122),(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3707,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4107,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2161,Z2787⟩,⟨⟨(R Z579 u92 92),Z3878,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1530 u96 96),(R Z2326 u125 125),Z2910⟩,⟨⟨(R Z786 u96 96),Z3966,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1760,Z2433,Z3219⟩,⟨⟨(R u6 Z1065 6),(R Z4043 u84 84),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1949 70),Z2650,Z3353⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u28 Z1384 28),Z4123,(R u28 Z1384 28),(R u28 Z1384 28)⟩,(R u123 Z2215 123),Z2807⟩,⟨⟨(R Z627 u69 69),Z3907,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1576,Z2348,(R u57 Z2950 57)⟩,⟨⟨Z858,Z3983,Z858,Z858⟩,Z1829,Z2472,Z3257⟩,⟨⟨(R u70 Z1103 70),Z4059,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1993 71),Z2679,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1163,Z4079,Z1163,Z1163⟩,Z2045,Z2736⟩,⟨⟨Z457,Z3806,Z457,Z457⟩,⟨Z1457,Z4143,Z1457,Z1457⟩,Z2252,Z2845⟩,⟨⟨Z686,Z3929,Z686,Z686⟩,Z1693,Z2377,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z937,(R Z4015 u84 84),Z937,Z937⟩,Z1881,Z2562,Z3282⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,⟨(R u57 Z1231 57),(R Z4095 u96 96),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u57 Z2081 57),Z2767⟩,⟨⟨(R Z521 u91 91),Z3860,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1499,Z4159,Z1499,Z1499⟩,Z2275,Z2890⟩,⟨⟨(R u71 Z730 71),Z3948,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1731,Z2399,Z3181⟩,⟨⟨Z1039,Z4031,Z1039,Z1039⟩,(R u6 Z1920 6),Z2610,Z3318⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3713,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1334,Z4111,Z1334,Z1334⟩,(R (R Z2168 u105 105) u122 122),Z2792⟩,⟨⟨Z599,Z3882,Z599,Z599⟩,Z1535,Z2330,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z798 1),Z3970,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1773,Z2456,(R Z3234 u59 59)⟩,⟨⟨(R u6 Z1074 6),(R Z4047 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1958,Z2654,Z3376⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3760,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u28 Z1388 28),Z4127,(R u28 Z1388 28),(R u28 Z1388 28)⟩,Z2225,Z2811⟩,⟨⟨(R u6 Z641 6),Z3911,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1584 u96 96),Z2357,(R u57 Z2954 57)⟩,⟨⟨Z876,Z3987,Z876,Z876⟩,Z1839,Z2483,Z3266⟩,⟨⟨(R u7 Z1116 7),(R Z4063 u91 91),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z2000 71),Z2687,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,(R Z4068 u91 91),Z1132,Z1132⟩,Z2011,(R Z2697 u84 84)⟩,⟨⟨(R u65 Z405 65),Z3778,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u28 Z1394 28),Z4132,(R u28 Z1394 28),(R u28 Z1394 28)⟩,Z2230,Z2818⟩,⟨⟨(R u70 Z661 70),Z3917,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1644 1),Z2362,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z894 u84 84),Z3995,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1849,(R u57 Z2490 57),Z3271⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3619,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1181,Z4084,Z1181,Z1181⟩,Z2059,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z468,Z3828,Z468,Z468⟩,⟨(R (R Z1479 u89 89) u125 125),Z4148,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2262,Z2857⟩,⟨⟨(R u7 Z701 7),Z3935,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1707,Z2383,(R u57 Z3116 57)⟩,⟨⟨(R u28 Z953 28),Z4020,(R u28 Z953 28),(R u28 Z953 28)⟩,Z1890,Z2579,Z3296⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3663,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1269,(R Z4100 u96 96),Z1269,Z1269⟩,Z2139,Z2780⟩,⟨⟨Z554,Z3866,Z554,Z554⟩,⟨Z1514,Z4164,Z1514,Z1514⟩,Z2301,Z2902⟩,⟨⟨Z752,Z3956,Z752,Z752⟩,Z1743,Z2411,Z3200⟩,⟨⟨(R Z1051 u69 69),(R Z4036 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u70 Z1935 70),(R Z2620 u59 59),Z3328⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3722,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u28 Z1377 28),Z4116,(R u28 Z1377 28),(R u28 Z1377 28)⟩,Z2183,Z2800⟩,⟨⟨Z610,Z3896,Z610,Z610⟩,Z1547,Z2336,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1800,Z2463,(R u123 Z3243 123)⟩,⟨⟨(R u70 Z1091 70),Z4052,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1971 7),Z2663,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1146 71),(R Z4072 u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2023,Z2706⟩,⟨⟨Z437,Z3786,Z437,Z437⟩,⟨Z1430,Z4136,Z1430,Z1430⟩,Z2234,Z2833⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1656 1),Z2367,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z902,Z4001,Z902,Z902⟩,Z1860,(R u57 Z2499 57),Z3275⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1214 u84 84) u96 96),Z4088,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u57 Z2067 57),Z2755⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,⟨Z1485,Z4152,Z1485,Z1485⟩,Z2266,Z2881⟩,⟨⟨(R u71 Z717 71),Z3939,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1720,Z2388,(R u57 Z3123 57)⟩,⟨⟨Z1019,Z4024,Z1019,Z1019⟩,(R Z1901 u69 69),(R (R Z2588 u113 113) u122 122),Z3304⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3689,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4104,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,Z2143,Z2784⟩,⟨⟨(R Z576 u92 92),Z3875,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1526,Z2317,Z2907⟩,⟨⟨Z769,Z3960,Z769,Z769⟩,Z1752,Z2421,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z1057,(R Z4040 u84 84),Z1057,Z1057⟩,(R u70 Z1944 70),Z2647,Z3337⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3739,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u28 Z1381 28),Z4120,(R u28 Z1381 28),(R u28 Z1381 28)⟩,(R Z2195 u59 59),Z2804⟩,⟨⟨Z619,Z3904,Z619,Z619⟩,Z1553,Z2343,(R u57 Z2947 57)⟩,⟨⟨Z845,Z3980,Z845,Z845⟩,Z1824,Z2467,(R u123 Z3254 123)⟩,⟨⟨(R u70 Z1099 70),Z4056,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1977 7),Z2675,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1155 71),(R Z4076 u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2034,Z2726⟩,⟨⟨Z451,Z3792,Z451,Z451⟩,⟨Z1452,Z4140,Z1452,Z1452⟩,Z2239,Z2840⟩,⟨⟨(R u70 Z677 70),Z3926,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1673 65),Z2372,(R u123 Z3084 123)⟩,⟨⟨Z913,Z4009,Z913,Z913⟩,(R Z1876 u5 5),(R u57 Z2506 57),Z3279⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1225 57),(R Z4092 u96 96),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u57 Z2076 57),Z2764⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,⟨Z1494,Z4156,Z1494,Z1494⟩,Z2270,Z2886⟩,⟨⟨(R u71 Z726 71),(R Z3945 u84 84),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1725,Z2394,Z3178⟩,⟨⟨Z1032,Z4028,Z1032,Z1032⟩,(R u6 Z1914 6),Z2594,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3708,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4108,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R (R Z2164 u105 105) u122 122),Z2788⟩,⟨⟨Z580,Z3879,Z580,Z580⟩,(R Z1531 u96 96),(R (R Z2327 u105 105) u125 125),Z2911⟩,⟨⟨(R Z789 u96 96),Z3967,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1763,Z2435,Z3231⟩,⟨⟨(R u6 Z1067 6),(R Z4044 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1950 70),Z2651,Z3372⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3757,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u28 Z1385 28),Z4124,(R u28 Z1385 28),(R u28 Z1385 28)⟩,(R Z2218 u105 105),Z2808⟩,⟨⟨(R Z628 u69 69),Z3908,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1581 u91 91) u96 96),Z2351,(R u57 Z2951 57)⟩,⟨⟨Z860,Z3984,Z860,Z860⟩,Z1832,Z2473,(R Z3261 u125 125)⟩,⟨⟨Z1105,Z4060,Z1105,Z1105⟩,(R u71 Z1994 71),Z2681,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3596,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1170,Z4080,Z1170,Z1170⟩,Z2048,Z2742⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨Z1462,Z4144,Z1462,Z1462⟩,Z2253,Z2846⟩,⟨⟨(R u7 Z691 7),Z3930,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1695,Z2378,(R u57 Z3106 57)⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4016,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1883,Z2563,Z3283⟩⟩,⟨⟨⟨Z161,Z3653,Z161,Z161⟩,⟨(R u57 Z1232 57),(R Z4096 u96 96),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u57 Z2083 57),Z2768⟩,⟨⟨(R Z524 u91 91),Z3861,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1500,Z4160,Z1500,Z1500⟩,Z2276,Z2891⟩,⟨⟨(R u71 Z732 71),(R Z3949 u91 91),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1733,Z2401,Z3182⟩,⟨⟨Z1041,(R Z4032 u84 84),Z1041,Z1041⟩,(R u6 Z1921 6),(R Z2615 u59 59),Z3319⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3716,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1336,Z4112,Z1336,Z1336⟩,(R Z2169 u122 122),Z2793⟩,⟨⟨(R Z601 u5 5),Z3883,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1538,Z2332,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z800 1),Z3971,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1796,Z2458,Z3235⟩,⟨⟨(R u6 Z1076 6),(R Z4048 u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u7 Z1962 7),Z2657,Z3378⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3762,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u28 Z1390 28),Z4128,(R u28 Z1390 28),(R u28 Z1390 28)⟩,Z2226,Z2813⟩,⟨⟨(R u6 Z647 6),(R Z3913 u96 96),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1585 u91 91) u96 96),Z2358,(R u57 Z2955 57)⟩,⟨⟨Z878,(R Z3989 u96 96),Z878,Z878⟩,Z1841,Z2484,Z3267⟩,⟨⟨(R u7 Z1118 7),(R (R Z4064 u91 91) u96 96),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z2002 71),Z2690,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1499982 ok1499982)
