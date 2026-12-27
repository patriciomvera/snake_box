import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1650216 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 139652339056726) (lf 141841429446674) (lf 141841429446674)) (lf 855785096552431766) (lf 119311441649815) (lf 1007675)) (node (lf 7969822190145161576584) (lf 140200686117047) (lf 69825364451415) (lf 3178765)) (node (lf 123708011454617) (lf 113812943986883) (lf 131407143297191) (lf 3375445)) (node (lf 15906349229) (lf 14832771277) (lf 132507192090799) (lf 3473791))) (node (node (lf 13825851550) (lf 94905178124558541550665754) (lf 123709622509721) (lf 70927023726687)) (node (lf 837756402579759250) (lf 96718788228421268288241712) (lf 140202699612367) (lf 3162395)) (node (lf 11544076450) (lf 44535120453701) (lf 59930565173291) (lf 3375457)) (node (lf 11745452199) (lf 16040730831) (lf 9372026984762365821102) (lf 1572928))) (node (node (lf 204821) (lf 4094124061) (lf 121510733373595) (lf 2105473)) (node (lf 12684894365) (lf 9445602263833815416992) (lf 141302345490593) (lf 3522869)) (node (lf 58827831894059) (lf 8560226109437932765320) (lf 7584194667) (lf 3359083)) (node (lf 131954281685164) (lf 12396716465226540220488) (lf 9445818464106941382832) (lf 128655075131446))) (node (node (lf 118209782145171) (lf 69823350956079) (lf 6510321693) (lf 17248952513)) (node (lf 12819112095) (lf 5167980613) (lf 6644342821) (lf 3408193)) (node (lf 3020251173) (lf 1053955576194228418) (lf 62129856929895) (lf 3539315)) (node (lf 1387141673934684180) (lf 5839151123) (lf 7986798679) (lf 126456722931776)))) (node (node (node (node (lf 13020446866) (lf 131956025983066) (lf 13020446866) (lf 13020446866)) (lf 3825655833) (lf 118761685827734) (lf 8255266907)) (node (lf 50029725442067) (lf 105015911309471) (lf 123710025195735) (lf 3326221)) (node (lf 2885984291) (lf 127007486189767) (lf 1071984270166769830) (lf 3490133)) (node (lf 3288719399) (lf 15906611405) (lf 140203907735759) (lf 102264782405656))) (node (node (lf 1812127763) (lf 105015911211163) (lf 123709622395033) (lf 115457138711704186634616894)) (node (lf 6241361947) (lf 106115691389105) (lf 8265145767599913156766) (lf 3490077)) (node (lf 56628540137507) (lf 57729796874309) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 16040452263) (lf 14966972615) (lf 62129856716849) (lf 1835104))) (node (node (lf 1237015) (lf 499741) (lf 999920078253801626) (lf 70927023743073)) (node (lf 14832607389) (lf 5033746499) (lf 9445746397716005191840) (lf 3473719)) (node (lf 102816082665643) (lf 1663051) (lf 925805) (lf 3285391)) (node (lf 417811) (lf 123709085556937) (lf 974931) (lf 109963645616186))) (node (node (lf 963870386419851410) (lf 69823216705591) (lf 123709890977949) (lf 3162371)) (node (lf 14966579355) (lf 112163609419970) (lf 1603338648525766692) (lf 3211591)) (node (lf 4094042157) (lf 7315497035) (lf 62129856897103) (lf 3219847)) (node (lf 34638307680279) (lf 1531274456747098180) (lf 2105561) (lf 117661166649416)))) (node (node (node (node (lf 1417373) (lf 131956428636256) (lf 1417373) (lf 1417373)) (lf 106115288719513) (lf 5973401673) (lf 7315628093)) (node (lf 10404224882845128286226) (lf 140200551833775) (lf 123710025162959) (lf 3260687)) (node (lf 11208532131) (lf 127008023044291) (lf 7047274569) (lf 3424599)) (node (lf 7449468971) (lf 7449747535) (lf 131407411994799) (lf 119856968712216))) (node (node (lf 10403094675) (lf 103366643761306) (lf 1794139) (lf 141304358887615)) (node (lf 4093878293) (lf 106115557105825) (lf 1843297) (lf 3260715)) (node (lf 127005875298467) (lf 128107668906183) (lf 130307900137643) (lf 3424613)) (node (lf 62126769446959) (lf 1712209) (lf 141303419363561) (lf 2080894))) (node (node (lf 47832447049751) (lf 105565801365660) (lf 6510321755) (lf 8657838145)) (node (lf 4228128799) (lf 13624729795) (lf 843875) (lf 3359035)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 892973) (lf 3441009)) (node (lf 3959840803) (lf 1080978823360118984) (lf 1007667) (lf 126456320278586))) (node (node (lf 84628054252200188107210772) (lf 69823216672799) (lf 53332690034775) (lf 3227907)) (node (lf 8191210140627843104918) (lf 1630279) (lf 108203214782563847118798918) (lf 3457353)) (node (lf 11879686315) (lf 6241755205) (lf 69826438324327) (lf 3441021)) (node (lf 93696104703966975552176150) (lf 1531274456746983444) (lf 1777849) (lf 128656283091016)))) (node (node (node (node (lf 148439304618014) (lf 139653412798566) (lf 148439304618014) (lf 148439304618014)) (lf 105565532897432) (lf 6510288969) (lf 14020102023849020457020)) (node (lf 120409073885339) (lf 9371810785588751548574) (lf 140202833862815) (lf 3211543)) (node (lf 1351717) (lf 1035945575462789314) (lf 15638257865) (lf 3359067)) (node (lf 11879702699) (lf 7449862223) (lf 140203773452463) (lf 131951596797976))) (node (node (lf 1677893651) (lf 4362575931) (lf 104576584825608357357961242) (lf 140754603065534)) (node (lf 10537361557) (lf 9445602264933595545776) (lf 106390194929471084095537184) (lf 3391797)) (node (lf 126456052375714) (lf 128107668971721) (lf 1071986469458493610) (lf 3408231)) (node (lf 132504104607919) (lf 62127843418185) (lf 9445818464107210014928) (lf 117659958689846))) (node (node (lf 100615985504407) (lf 35738356244535) (lf 6510321741) (lf 17249067201)) (node (lf 4228112407) (lf 4899512387) (lf 7181492323) (lf 3162431)) (node (lf 1053937981860438178) (lf 120410416439491) (lf 131957302050988) (lf 3391859)) (node (lf 3422855189) (lf 680003) (lf 13651140118577370775602) (lf 109964048269376))) (node (node (lf 101715631349897) (lf 106115691405471) (lf 69825498701911) (lf 3482023)) (node (lf 53330676293657) (lf 56630687883331) (lf 108203214782563297027211302) (lf 3457357)) (node (lf 12685025453) (lf 13758980293) (lf 110620845065368920025317422) (lf 3359103)) (node (lf 105015642742935) (lf 103367511432038939215151126) (lf 140753059381432) (lf 123159664394326))))) (node (node (node (node (node (lf 1335443) (lf 123159932829786) (lf 1335443) (lf 1335443)) (lf 104465886920854) (lf 122609976533143) (lf 8523833451)) (node (lf 7969822190145161560200) (lf 140200686117039) (lf 52232909938719) (lf 3195149)) (node (lf 864779649745649816) (lf 118210990497987) (lf 130857454854342) (lf 3391829)) (node (lf 8707709976289488486564) (lf 15906513101) (lf 140203907735783) (lf 3506559))) (node (node (lf 1204243) (lf 94905178115550791936065562) (lf 14564384969) (lf 69826438225983)) (node (lf 981871590655615122) (lf 96718788228421268288241696) (lf 140202699612319) (lf 3195163)) (node (lf 1409189) (lf 48933166964805) (lf 61030076801099) (lf 3408225)) (node (lf 12819226795) (lf 13893198023) (lf 9372026984762097385646) (lf 1638472))) (node (node (lf 237589) (lf 532541) (lf 122610245001371) (lf 8658083953)) (node (lf 14832378013) (lf 1597507) (lf 123709890961617) (lf 3359031)) (node (lf 58827831861283) (lf 8560262138234951729288) (lf 7584194667) (lf 3391851)) (node (lf 450611) (lf 132505178595533) (lf 9445818463007429755056) (lf 131953610063926))) (node (node (lf 118209782210711) (lf 69823350956063) (lf 761933) (lf 17248821441)) (node (lf 14966595743) (lf 598085) (lf 7315431461) (lf 3440961)) (node (lf 4094009387) (lf 1053962173398212802) (lf 69826572574827) (lf 3252619)) (node (lf 1387141674337337364) (lf 5973368901) (lf 7986798647) (lf 128655746220096)))) (node (node (node (node (lf 1245321) (lf 139652607492186) (lf 1245321) (lf 1245321)) (lf 35737953558553) (lf 122060220711062) (lf 8255266875)) (node (lf 50031738724379) (lf 140200551866551) (lf 123710025195727) (lf 3162383)) (node (lf 6644080675) (lf 127008023060679) (lf 130857387475110) (lf 3539285)) (node (lf 4228259887) (lf 8707854109071898132676) (lf 140203907735727) (lf 105563317338136))) (node (node (lf 3422740499) (lf 104466222637226) (lf 15101272217) (lf 115457138711701987074490430)) (node (lf 2214830101) (lf 106115691389089) (lf 9371954918371161129118) (lf 3277089)) (node (lf 56628540203047) (lf 99135754527527676485877828) (lf 109412288167125515646877738) (lf 3514795)) (node (lf 16040583343) (lf 16040714439) (lf 111225898279995991999184976) (lf 1884262))) (node (node (lf 47830433718291) (lf 106115557187757) (lf 120960977551514) (lf 70927023611969)) (node (lf 1302559) (lf 6644392003) (lf 9445746397716005126304) (lf 3506487)) (node (lf 102815948431523) (lf 58829979623499) (lf 7584194605) (lf 3309935)) (node (lf 3959873587) (lf 132506252353741) (lf 974899) (lf 117660227125306))) (node (node (lf 1253401) (lf 69823216705583) (lf 121510666272924) (lf 3187075)) (node (lf 12819095703) (lf 13423386818) (lf 1603340847951675428) (lf 3342663)) (node (lf 7315267629) (lf 5436448837) (lf 62129856897071) (lf 3375485)) (node (lf 93694038668630720082395158) (lf 1531274456747098132) (lf 2105529) (lf 119860189937736)))) (node (node (node (node (lf 1679517) (lf 139653010145376) (lf 1679517) (lf 1679517)) (lf 12953526455) (lf 5973401625) (lf 1711438235333132380)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 140202833862871) (lf 3293455)) (node (lf 11476967587) (lf 127008023109831) (lf 62129454243913) (lf 3473751)) (node (lf 4228243495) (lf 5302214727) (lf 140203773485263) (lf 123155503644696))) (node (node (lf 10403111059) (lf 104466155389082) (lf 52233044189259) (lf 141304358756543)) (node (lf 6241624093) (lf 141300197728417) (lf 53332690051153) (lf 3309867)) (node (lf 127005875364007) (lf 128107132035269) (lf 131407411765419) (lf 3457381)) (node (lf 62126769446957) (lf 53331750412361) (lf 141303419347153) (lf 102266795671606))) (node (node (lf 10256632915856673923090) (lf 103916332482716) (lf 6510321755) (lf 70926084087873)) (node (lf 6375612447) (lf 111063963566275) (lf 876643) (lf 3391803)) (node (lf 129205167055019) (lf 120410416455883) (lf 132507057873101) (lf 3457393)) (node (lf 3825623077) (lf 1080987069898670284) (lf 811091) (lf 128655343566906))) (node (node (lf 119307817394327) (lf 96111964126363120197550110) (lf 53332690034767) (lf 3326211)) (node (lf 1318945) (lf 47834058006599) (lf 108203214782563847118798886) (lf 3490121)) (node (lf 11611234469) (lf 7315628109) (lf 69826438324271) (lf 3473789)) (node (lf 93696104730988573316399126) (lf 1761367) (lf 17248887001) (lf 131954818023496)))) (node (node (node (node (lf 1433759) (lf 131957099724906) (lf 1433759) (lf 1433759)) (lf 1531963) (lf 6510288921) (lf 1711434935858593852)) (node (lf 120407194820755) (lf 9371810785588751483038) (lf 122610245099727) (lf 3277079)) (node (lf 303139) (lf 1035945575865450695) (lf 16175145161) (lf 3391835)) (node (lf 11879702695) (lf 14027448523) (lf 9372026984762366017742) (lf 139648178307096))) (node (node (lf 1946329107) (lf 4094124061) (lf 104576584825607806998102042) (lf 140754602934462)) (node (lf 12684861595) (lf 9445602264933595545760) (lf 106390194929471084095471648) (lf 3424565)) (node (lf 126456052433063) (lf 128107132035209) (lf 129758144315562) (lf 3424615)) (node (lf 105564995961004) (lf 62128917192781) (lf 9445818464107210014896) (lf 119858981978166))) (node (node (lf 118208171548823) (lf 69823350956091) (lf 794717) (lf 141304358904001)) (node (lf 6375858207) (lf 5167947843) (lf 6913024035) (lf 3277119)) (node (lf 1053944579064422562) (lf 129207314800843) (lf 130307833036972) (lf 3424627)) (node (lf 1387141674337452068) (lf 679955) (lf 8523800679) (lf 117660629778496))) (node (node (lf 6789122479188201341064) (lf 140200686117051) (lf 53332690001951) (lf 3514795)) (node (lf 10625612834976808796184) (lf 56630687948871) (lf 131407277777095) (lf 3178833)) (node (lf 15906250925) (lf 14832738507) (lf 132507192090855) (lf 3383707)) (node (lf 104465954168998) (lf 103367511405016791359471638) (lf 1040507) (lf 126458199326806))))) (node (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (lf 1515577) (lf 122060287959238) (lf 8523833435)) (node (lf 1269787) (lf 140200686117023) (lf 69825364451359) (lf 3244301)) (node (lf 1008894837821505688) (lf 127007083520195) (lf 130857454854310) (lf 3424597)) (node (lf 1433647) (lf 14832738501) (lf 132507192058063) (lf 1245208))) (node (node (lf 1543675923) (lf 105016045559963) (lf 14564384921) (lf 115457138711704186634747998)) (node (lf 1286173) (lf 96718788228420168508112928) (lf 140202699579599) (lf 3244315)) (node (lf 1368103) (lf 57729259987013) (lf 61030076604459) (lf 3440993)) (node (lf 16040452267) (lf 14966972619) (lf 1974385) (lf 1753174))) (node (node (lf 10470203538) (lf 4362575917) (lf 122060556427466) (lf 8658083937)) (node (lf 12684861589) (lf 4765294659) (lf 9445746397716005191888) (lf 3408183)) (node (lf 10994520702001000833058) (lf 8560262142083443769480) (lf 893035) (lf 3441003)) (node (lf 483379) (lf 123709085573321) (lf 1007735) (lf 139650191573046))) (node (node (lf 819742003801809042) (lf 34638576148527) (lf 761885) (lf 141303419248833)) (node (lf 10671579287) (lf 630853) (lf 1603340847951921220) (lf 3522881)) (node (lf 7315234859) (lf 1679437) (lf 62129856929871) (lf 3449251)) (node (lf 1499191) (lf 6241804357) (lf 7986667575) (lf 131954281152576)))) (node (node (node (node (lf 1638537) (lf 126458870415456) (lf 1638537) (lf 1638537)) (lf 4362543129) (lf 1777753) (lf 8255135803)) (node (lf 32437673615379) (lf 140200551866543) (lf 140202833862875) (lf 3211535)) (node (lf 3422904355) (lf 118211393151171) (lf 1908841) (lf 3359063)) (node (lf 7449485359) (lf 1695823) (lf 140203773485287) (lf 109961363914776))) (node (node (lf 82814444134824463330082835) (lf 104466222637210) (lf 14564270233) (lf 115457101795695841518534718)) (node (lf 4093911069) (lf 141300197744825) (lf 9371954918370892693662) (lf 3162411)) (node (lf 100617059360931) (lf 99135754527523827993837576) (lf 131407546245323) (lf 3375461)) (node (lf 8781505959783715651750) (lf 16040845519) (lf 111225898279995991999184944) (lf 1917034))) (node (node (lf 47832447000599) (lf 106115557187741) (lf 122060489179290) (lf 8657969249)) (node (lf 2214846491) (lf 13356277955) (lf 9445746397715736690848) (lf 3522871)) (node (lf 129205167038635) (lf 58829979607107) (lf 7584194605) (lf 3375473)) (node (lf 3691405347) (lf 132506252353737) (lf 1007715) (lf 119859250413626))) (node (node (lf 18143619768341) (lf 69823216705567) (lf 123160135041180) (lf 3195139)) (node (lf 14966579351) (lf 13691822274) (lf 1892455) (lf 3408201)) (node (lf 4094009381) (lf 6241787981) (lf 69826572574799) (lf 3391869)) (node (lf 93696104730989123407855654) (lf 1531272257321074708) (lf 1908953) (lf 123158724870216)))) (node (node (node (node (lf 1679533) (lf 128658296356966) (lf 1679533) (lf 1679533)) (lf 12416639129) (lf 53332287348809) (lf 1711438235333132348)) (node (lf 120407194837147) (lf 7084410014100092207262) (lf 123710025162911) (lf 3326223)) (node (lf 11476983971) (lf 963883583378350274) (lf 7584161865) (lf 3490135)) (node (lf 7449468967) (lf 7449731147) (lf 140203773485231) (lf 126454038577176))) (node (node (lf 84672462880915) (lf 1548349) (lf 51133398212635) (lf 140203773386943)) (node (lf 85837127663781805736280084) (lf 106115288670369) (lf 53332689952801) (lf 3211569)) (node (lf 100067236438178) (lf 128107668906181) (lf 130857723322570) (lf 3506533)) (node (lf 1369129474381430828) (lf 62128917192783) (lf 141303419314385) (lf 105565330604086))) (node (node (lf 100615582834835) (lf 105565801250972) (lf 53332555816989) (lf 17249067249)) (node (lf 4228112411) (lf 1613893) (lf 811075) (lf 3440955)) (node (lf 129205167022243) (lf 120410282221763) (lf 132507057873069) (lf 3482023)) (node (lf 4094058533) (lf 712787) (lf 811059) (lf 131953878499386))) (node (node (lf 101715094462601) (lf 106115691405495) (lf 69825498701915) (lf 3350935)) (node (lf 53330676293663) (lf 56630151028807) (lf 108203214755541699262988326) (lf 3162443)) (node (lf 12684992683) (lf 100344827939109294114947140) (lf 69826438291535) (lf 3506557)) (node (lf 105015777091751) (lf 103367511432038939215151174) (lf 17248886969) (lf 139651399532616)))) (node (node (node (node (lf 1695903) (lf 139653681234026) (lf 1695903) (lf 1695903)) (lf 33539064487963) (lf 5973286937) (lf 1711438234393477180)) (node (lf 120409073901723) (lf 9371810785588483047582) (lf 140202699612375) (lf 3408153)) (node (lf 368677) (lf 1035945575865442498) (lf 131957033582792) (lf 3440987)) (node (lf 12819243183) (lf 14027448519) (lf 9372026984762366017710) (lf 1490998))) (node (node (lf 172051) (lf 499771) (lf 122610379350219) (lf 1153061708313116862)) (node (lf 14832345243) (lf 9445602264933595480224) (lf 123710025212065) (lf 3473717)) (node (lf 1400875) (lf 8560262142083443769540) (lf 130857655943338) (lf 3457383)) (node (lf 131953275027628) (lf 62128917192777) (lf 8892402629997261095088) (lf 123157516910646))) (node (node (lf 118209782161559) (lf 35738356211743) (lf 6510321693) (lf 141304358772929)) (node (lf 10805829787) (lf 565315) (lf 7315677253) (lf 3350935)) (node (lf 1417261) (lf 129207314768067) (lf 131957301805228) (lf 3473779)) (node (lf 1387141674337452052) (lf 6107619411) (lf 8523800663) (lf 119859653066816))) (node (node (lf 7969714099905612644488) (lf 106115691372719) (lf 69825498701903) (lf 3547567)) (node (lf 123708011454623) (lf 12027664488512367419458) (lf 131407277777063) (lf 3211601)) (node (lf 12684992677) (lf 15906480331) (lf 140203907735787) (lf 3408255)) (node (lf 104465954168982) (lf 103367511432038939215052822) (lf 1007723) (lf 128657222615126))))) (node (node (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (lf 4362543159) (lf 122060287959190) (lf 8523833403)) (node (lf 32437539397651) (lf 105015911309487) (lf 69825364418639) (lf 3293453)) (node (lf 1008911880453079196) (lf 118211393167559) (lf 127558852591782) (lf 3473749)) (node (lf 3288719403) (lf 15906480325) (lf 132507192058031) (lf 100065759117336))) (node (node (lf 1812111379) (lf 103916399583387) (lf 15101272265) (lf 115457138711704186634747966)) (node (lf 1946378261) (lf 106115691421873) (lf 140202699579551) (lf 3277083)) (node (lf 56628003266595) (lf 57729796874311) (lf 109412288176133265261609034) (lf 3473761)) (node (lf 12819226791) (lf 16040714443) (lf 62129856946257) (lf 1785946))) (node (node (lf 10470228117) (lf 499757) (lf 122060556427418) (lf 8658083905)) (node (lf 14832345237) (lf 5033730115) (lf 8302034753247350751392) (lf 3424567)) (node (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 7315742797) (lf 3457387)) (node (lf 417827) (lf 132506252353743) (lf 974947) (lf 105565599039546))) (node (node (lf 963857191877664914) (lf 34638576148511) (lf 123709890977997) (lf 1157564758318907584)) (node (lf 12819095707) (lf 112713432342723) (lf 1603340847951921188) (lf 3547567)) (node (lf 3288703013) (lf 5167996997) (lf 69826572574823) (lf 3187075)) (node (lf 34638441930775) (lf 6241804309) (lf 2105577) (lf 139650862661696)))) (node (node (node (node (lf 147339658756124) (lf 128657893703776) (lf 147339658756124) (lf 147339658756124)) (lf 1405158271937331224) (lf 6510288983) (lf 8657936477)) (node (lf 50031738707987) (lf 140200551866527) (lf 123710025195679) (lf 3244303)) (node (lf 6644129827) (lf 127007486173379) (lf 7584161895) (lf 3408215)) (node (lf 4228243499) (lf 6376005711) (lf 131407411994831) (lf 117657945423896))) (node (node (lf 10134659219) (lf 855787295844155546) (lf 1008925627905540248) (lf 141304358887647)) (node (lf 6241394717) (lf 106115691323553) (lf 9371950412022486253726) (lf 3195179)) (node (lf 127005338427555) (lf 128106595147973) (lf 131407546245291) (lf 3391845)) (node (lf 1450033) (lf 8781650092566125297862) (lf 111225898279995991998988336) (lf 1966192))) (node (node (lf 47832446984211) (lf 105565801365676) (lf 1810525) (lf 8657969217)) (node (lf 2214846487) (lf 13624713411) (lf 9445746396616225063072) (lf 3178809)) (node (lf 102816082649251) (lf 12175256455500821782594) (lf 893005) (lf 3408241)) (node (lf 3691405331) (lf 1008921229322191048) (lf 1007699) (lf 123157785346106))) (node (node (lf 13745439023113) (lf 69823216672815) (lf 1826911) (lf 3219847)) (node (lf 14966841503) (lf 13691846853) (lf 61029942616135) (lf 3424585)) (node (lf 7315365933) (lf 7315529805) (lf 69826572574767) (lf 3416479)) (node (lf 93696104730989123407855638) (lf 1531274456344330260) (lf 1908921) (lf 126457259802696)))) (node (node (node (node (lf 13691617436) (lf 131956831289446) (lf 13691617436) (lf 13691617436)) (lf 12953526425) (lf 48934106505241) (lf 1711438235333001276)) (node (lf 120407060603027) (lf 9371810785588751548590) (lf 140202833862863) (lf 3522835)) (node (lf 93469629776035) (lf 1035941177416278210) (lf 16175145191) (lf 3539287)) (node (lf 7449600047) (lf 6375989319) (lf 140203773452495) (lf 128653061865496))) (node (node (lf 1220629) (lf 4362575931) (lf 104576584825608357357961290) (lf 140754603065566)) (node (lf 10805813403) (lf 7121298999747529801888) (lf 106390194929471084095537232) (lf 3375413)) (node (lf 126455515504802) (lf 128106595131529) (lf 130857723322538) (lf 3359079)) (node (lf 106114751783085) (lf 53331750395977) (lf 132506789224625) (lf 109963377180726))) (node (node (lf 118207768879251) (lf 1564735) (lf 761947) (lf 17249067233)) (node (lf 6375596059) (lf 42336097181763) (lf 811043) (lf 3522875)) (node (lf 837765199746654370) (lf 129207314784459) (lf 131957302051020) (lf 3359091)) (node (lf 4094058517) (lf 745555) (lf 679987) (lf 139650460008506))) (node (node (lf 101715094446217) (lf 106115691405487) (lf 53332690001999) (lf 3449251)) (node (lf 53330676293661) (lf 56630687899719) (lf 108203214782563847118569510) (lf 3195211)) (node (lf 15906218155) (lf 14027432139) (lf 69826438291503) (lf 3539325)) (node (lf 105015777091735) (lf 103366625961301253300994070) (lf 17248755897) (lf 119861129461846)))) (node (node (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (lf 94905178124558541550665770) (lf 15101272279) (lf 2089087)) (node (lf 120409073868947) (lf 1581121) (lf 122610245099679) (lf 3490073)) (node (lf 1351842) (lf 1646665) (lf 1925227) (lf 3318163)) (node (lf 16040468655) (lf 14966989007) (lf 8855513644349823500462) (lf 1523770))) (node (node (lf 1946361877) (lf 4094124077) (lf 122610379350171) (lf 140203706269886)) (node (lf 10805813397) (lf 9445602264933327044768) (lf 123710025113761) (lf 3506485)) (node (lf 58827831877675) (lf 7969930299079227113608) (lf 1941613) (lf 3506535)) (node (lf 131954281685166) (lf 12396644407632502292552) (lf 9445818464107209818288) (lf 126456051843126))) (node (node (lf 118208171532435) (lf 69823350956087) (lf 6510321741) (lf 17248952545)) (node (lf 10805829783) (lf 5167980613) (lf 7315677221) (lf 3375425)) (node (lf 3288703019) (lf 981897982156300482) (lf 1957999) (lf 3506547)) (node (lf 1387139474911428628) (lf 5839151171) (lf 8523800631) (lf 123158187999296))) (node (node (lf 7969822186296669536392) (lf 106115691372703) (lf 69825498701855) (lf 3383707)) (node (lf 123708011454621) (lf 12027736546106405347394) (lf 128108608413863) (lf 3342673)) (node (lf 15906218149) (lf 14027432133) (lf 132507192090831) (lf 3441023)) (node (lf 101167352037526) (lf 122610110881991) (lf 1007707) (lf 131955757547606))))))
set_option maxRecDepth 524288 in
private def p1650216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55411549ad8606102249cc0dd016e041239bc9390e6d26ae2d686151353223c3a74559846608ac05d88468aaf155c00a855890db17f443649a789a2176c2b384f2934b072c1348220934720e431389a184b61ed24cfc99f0bbe1794400499f8f7217743e2499d8f6617943e5499b903217743fd42998262080a14bc29900360a5a230c7710e4a118430b80ad09712666026841707f5265e18a839d075616f24cac3bd0ac2144c2a185aa9327103c489499184fe01640fe498f8fa608e43f1498d87060f3a4c5c65112a51d2e268874a8eb31d642ec49898b160a3431c4987894e1294010498588320f5c48b4983894e00824c0c285004125fe0e281c30f6521d6171887509ca19e43ae497d850600824bcc02110b225e24bdc021052625e6253863a92ef01043c2497589a2134c40a468b8ece1a2a4b9c2cf06c11b6e27886db09c9246e2ec891b07e91a6e00c80530d221d2434d41db838a076a4b8c23d12df1dc430d496d8386214a4b5c5fd0a8a184a480c5fb120125a62fd861292cf143c27249658a920b8c4b1c613115a0fa2382c7650e0925862c6863692bf19dc27347318eca1cc24aec95d0f0124f60e18953040e257a455c5fb0a9222ac49e86128ddf1d94377495f8ee21b1c0f746cd8dce1b324aec73d09e11b9600280330dc9256e301862692b313442a488888edb1dbc3b649578e7a1c4a490c415124125562af85348edb1db430949538486185a4a8c7550ea522161de832a8e131c2444281dc929f096c313494d90fa18924a5c1ef009e07b2347c68f00311ca63958728929317f42a18612928f001404f86e4928b15242724943846a185a4a0c601047a185a44ac601112924fe08a8158927b21e43b5493b8b561de63bc89398ef61d3249bc5a30a6924d646086169267230431249318972185c497c88f0e4524b62b0892b89b213c2494c1c303b5249e2af8638921f180c487492581f212e20efc04103bd248e20c8921877a12da363c7650d8d247e3bf873b8eca1cea48ec7150e561b2a48dc70f0ede1d6248cc5e107aa0bdc17183f510920fa245cc8b912191c362f2804d07f119fe38085e5009a19fc38683f8922324440ee491785c60fa248ac64d0c25244e1ea83e8922322dc35b490f8ac6189245ec64b117924361ea83ea921704c428549098262141a483c36108891b961b0844c8cfb19f4372490586c2112a481c57109e1240623c862491ff0f5422d83eb115a186a47ec61b0cef19dc39848fb877a16aa47cc5450c3523de12c81ee9097151430a454789a6151c17284e48cdb1da4336466f8cde0b74425468d8d1a006247ac1c303dd225e02088968d031a0400748f388de132a478c3d511df01041f5488985c61392335c88909c919a6335866891db0bdc1fa48eb808207723a5c2e309ca1ccc1f44579803215e4349871f0e9504fe09f8143087210dc045808f069a0d2c41e46f58ece1bd2128c2cf06f20bb2127c2510022093a474c58711cf04bc28248e58c6e18ec1428872918f0c4c46348e38a06141c2c3813491c323843f6841f0fd1238621184270ff1237e1c282ec91bb1ebc28a87a291b7161c2e048d98a1e1fea46bc7ab11ab14443d148d3850218ea468c1010101233e21484cc919b0c2428148cb8c0a22ea464c5c3033e16e2378c7550de1231e2c28502918b04940f648c38c262306440876a917f15f443148bd88f222ee2ef825f0c5121f643e83f48e231d9438848b990920fd245bc77b0e191b6e43c872c8d2b006413986910e921b6a1c8c2f709e10e3e1c783908ceb006433a8694916b08f411047038e061dbc39148b38bb615d431248b1813e08ca457c6770d7522b633b87049157159c26884f09153134427a48a784ea07f2452c28b0459228e23c85dd0c512286252889f8b2e18da44ec30b0a05226e0d3802091331ae437043918722189235cc76f0d711cbe24484068dbf1dbc397469f8e561a7a361c6c30ef61b7a350c7670d410e6631483990c4d1a8e3b486a2912f0f541f648958472185a449c49b06b61132448c5830c71223e3b7876c911b11bc20346c18cfa1b02445c3ed0cf719ec384488987da1cce39987550e0d221e38488858e561afa441c76f0e0522063bd877890ff127420546d18cfe1b42379c67b0de521f638887650efd21ee149829100411ac635387490d6121e63bd873689d30b8c274487789a2139a43ac60907ae17620a2c187028921ce1d5886490e30eac010486f82aa14f2436c4d30a8214a2435c57b0a7921a626985450a4d219e269854510c2149c3b587418ef61d02432c1ab0041218e32a863690c3090c323861490bf0df4225485d842a019a42dc09d00412166147828d0041013e028804f10b11cf63aa873c90b304a409588299052000242bc28f094e18fa42ac09f088d19e633c873290a701340f7484990921c32428c2f70fd9213e251884d89420082425c66d0001212633f87009077000408e883a908f14dc29e818106fa005a422c1a7022d210e1ab80169083164c010468d8d1a1a0e007866f0d0519a63348000907f0d7429d483d800220ee00786690ece1a0241cc5df04d2189a41bc549106b090c30a483386161012418c2e30fd920be2f084f0905b0c04415c35905a520a600c866d0ed21a32413c68d003119de33b8770904b0b3c29a482385e213d2410c05d0811) (q (ReplayFast.packedGroup 6 0x295428c87a514b2140a457c3bd0f4515d645781dc85eb15d417a895d116529761ef83f494b7114c4a046cf841a1b3a52cc2f1081e295e1ea83f494ab146444e4a53884620ca528c25b0c51293e4de844a8d571aac222445588aa293a4e9c23713a5293e04584388d5703a422540fb81f61a143554a49825a07ea44cc6d30dc10dce1b986828d9f071444c42db847e18540b2821e841f0ddc1e741db847203e4151410b8f620b6c10d876f02161ea43d38453149a2504136826904d6096c3b8876b0e0a1b9c44084750c4a0f5c4778437072a1a2c367820e82170b6c0e2823d04361dbc3d487a708a611d4526894104da09ac3b8876b0d761b9c44081db03ba18941eb803d0d2610dc0858a48949b114c23a8941149723043144a49872a0b2c414445f8eea1ca425c43b788be0eda012c02507c20fe2290c521028d00a61f0802907f10b6e16d87b088ff034425c42db84361dbc16d87a90862071411e845b12821dc43b586bb0da22204110821f0c4e18a4451819108de11fc23e8a49081a10643d287a30d0a1a9c2028a21061608143d585f90ace146c3d74a4988b625043b588810c5211f423f8627047a0714368821f032208843b886bb0e0a10c45218685104e1a9c049804303c20fac0848a3a948f010c0f04a45884a2852510c1c51442077401e809294870f6c01e83ea85b7086c3b782db0f5128e639e868890fb121c43e88b285b7096c135826904da08f422d89410ee21dac3ba87050d762204394879d0f420b6c520840f08361e9451c878494830714516868b104e1b3c107804111de078408d8a3a85b7096c3d082690f3a09ac13681c503b628840ee803d00821e1416d840f14721e9216dc8810236047416d8a2d88fa28b216dc68b104e1a0416d866c947f135c26a866c947b11e45124a3b87b20f6c3364157822a055a446c6c50efa07bc3148049111928e610b842510c2017420381fd093628de13e8020913308dc44c4a3587aa2002519c7e704b21f12518c313004128be17183ec85b70f6416d83e8945b0e3c25b44eb85c613aa515c5670fc11ac604986b1028d28a610b82130f0d0fc617183f0944f108c1a348998082274c44c81dc944b0f541fc4a238f4a0f543494a21838a08ec02181dc943f038c15e4a1d874a25ca50dc57b0a0523be20d88ee9433248c3d14a1787522184255432386460c8425b4a1580ba101a1dbc3b7096d284e02e81fc9423084c3ef4a0f842a1e5a506c81b077a1fc2505c6f50d01282620784110fd9281e26c85710e2a1df43124a05873a0f3a501c26d04d61a32500c04903f927fe047883c93fb08140ee49fb89a2134c3e8858d0fa527e63d484710f4d1d063a087a493ef071438a4741881e1ea209fc6e70e8204fc29449a193420242352c1c70ce21a924fac4d109ae0bfa000c4d709aa13441f4890d05c600f400042ff8726000617f80010dd5116622c82e507d127ce3fe858d0ff52686351882691ff268447f49f1873e0ea41a249ef84b208e415049ed82aa15621ddc3bb076a1a324f5c5450f8127a607480a293cf06940d4811693cb04bc28549e3938214d24f0c01f074a14f43aa815693bf18042fe87d293bb17fc2fe880693b723fc4d088370bb61efa4ecc25b04d21ed24d0c629106e26824d3c9a713af151440e49d58ac2149a4dec0e90141269e455881c923325d4480c54509c923fe3e388bb0f6522ae26984e4909715242a2881a906f177c13486288ef7006c256476f8c0217ec3eb476981da019a3b3c79d04161e123b2c791009a1eea3b1c06103f91d862ff86010f991d7e0de817b0ebb05c429b475b802602823acc5350eaa15723abc35d05a51d5629a81770a791d2632188aa8e57103c47f471f8822246238dc64f106d1c6632289008dbb17f4425400f8dba003a000c6dd0001006638f80188d0b1d2434246718ec619c237bc7690ded1abe3b486ae8db31d9c36c46ad8ece1ab2349c7650d251c563b787588df31dbc38d46d38ede1b4a348c77b0d211b9e3bd8718805b1b9c01646d78dce1b5a05ac72b01691aa6395871486eb1d541ba45d98ec2176234bc75f0bb11a4e3ad85d88d231d5c2ec46898eba17621bac6f906e902d635480b4805b1a5c01640198d260062342c6910031003e344800e8ce71a1400740018ce60002338c6710001252e2f1894a827f182c09f48ab8a1e22aa43ac4d310e91d4e2ee87528db7134436d474b8a221d2a4acc51312b1219e2fe88669333177c4de49958c9a26524c8c5e5133124062ee890090d3143c4d348618422264241cc607107105ce2fd886082bf17f4434412182e604820a2c15f028925ce1bc897293a703e410682a293a3032423689cf802a09524e6c5bb0742170a4e5c3210b5527261ad858f0a691d1e3aa8746938f220448746bb8eca1aea3a1c76f0e85271605b82ba938703a411649c18aa6155400b468b8d1600624dfc4930c7524ae17b892a832b065c0ca81ec937b09c423f86288d0f003c38f86869377174c272493b8a86185248ec5bb070617023a9c643077a24ec48047278ea61d5439341f183861794026820903e224741fe49b9911e1c3a4dbc5fb0c2919b633680008173054c1154031806202e40224121822604824dac11504551de63bc85ac936717fc229861289b7141c09281f08253178c09484db09e526c62b88624935f) (ReplayFast.packedGroup 6 0x2440e88714815310ec21b80d501522682139c23d048e09cc36c8680815b0edc25b84b9076602b43464add894e2b6e142863a873316641418638827f182409f418d8c4e0e64068818d104d2b661e68665099d2b5e18280089513070c2f28a8894bb070c10381ec81ef03dc22e84b8836706cc34642c5858a297256ac0c9017a08ba569c60509021892568c0bb01412b3e2a48876959b02fc15e4acb81860412564c479096d23ce121861c83270b9416e819280e30fe4479807094f3164453c4ac78b1a18e2562c0e500cd2b0e0318202890f121c4594a9d826e06a454e4ac181f201c255fc55f0a6d2af622d8a930bae23ba55dc04904ae07f255cc605090218a255bc3dd08e20fe255ac2f709e92ace22d8912947b177451e4ab1888a0eb429a40d38b26128431f40d181a2034c31445b18c7e16c431d4aaf88421cba556c5db02152aae0d381368dc3223c370483d8cb60a0431c42d985b220f2479c0f311e52aa62fe8a46954f104c3864aa588ae17fc30b4aa387ae115c1f54aa1807a00b254fc15304652a760d08536953706ac14e4a9982a60a34119425d8486191c15041ef82b208c2028c5e50386081c12e805103dd2a5e12a822c952b182426c86969527090c020845b0836077435f86bb0cf61dc41f585cf13151c2602084130e1223c21f8c41d07e119fe1eb841311e2120433f4a918cc2146c2fc45758aea1852547c1350a092a3609a850a951711d430286290872095c042822c9513134448d41678856059a543c69312dd2a161ca8a83858e0d3a194c3d7065111fe23d847e95030bdc4c8432980820ca253fc19f03790db61b5836d122502ae53e82a3015e02ac4864a7d816602c44864a7b891a18ea53cc1530a6d253e303894e94ef223c30988830e2a13741f44a758bf6254a539c0ef01d208ba538c6970d522642417c2f709b220ba488c3d508260104488870c90a7179442947038e0612e2531c5190629293613d86590c75272e32689210e4a1c8c388888f07ea173c30949ab8d221daa424c40f07aa1c3442488ee929b039c14a48ed81c6041a443c653124121a62f088ec905f1584417455b802600442ad44f58bc20fec4ab84f49077146c1a3475185f20bec414474d8d9a17623a4c3d50826293239bc3d50826010438483ec8d6b0f341a24675859a0c722b7c3cd099d12ce116817504650efe36f874e8773038c081438f85c60f5c190c56f09c90b86223823f889a03241bd8016836b135c0e386928327046c41d418b848e154430a416989ae071c38a40db8c8617ec2a484d10a1e176c2b381b50c4e189406d818b02d213c436d87490e721cec1b886df111e1d4443b86150b5602cc0b68681071e1a2a0b4c6430ace176c2fd81b50c4e062c312850f09a215240b487510e9e1cc4447887709ca184c30a8371016605b40c941698bf6190c2b385db036a18941cb81690c4e062c06d850f09a215242d5868b0cea1bec375823f09ca19e43b9861306da12cc1df423f872e0b141b582fd08f20efa0dac5670a1e134432185fb0a921dfc3be87810e621cec447895110ee139443486130c2a16b40b68371031202cc34186b502e606d20b4c5670bb6143c26886430bf615240b486250efe1e043988951139613920b4c1690ace176c28784d10c8617ec2a487510e9e1d34398888f110221dc27286130c2a189c0b682e10166062c0c9c683047d05a62b385db0a1e134432185fb0a9216ac2d683b906421394396867911021dcc31386130c2a062c11f80b302d21a0a0c5c5670a1e190c2a48193031621a439b85ac8b5f23942024329847a115c0ee888707d509ae0728064847f0e5c06d882682cf040404140d78af61412049c3d70871006608587af02ce08f430381c5065218a413586270732158c53a87710ed61aec368821f0442035c3428019104e1a9c359823f03c208ec01e809307ae28fc3494329847a1df44478a7285e712043d2423f821205840a341678f5e08f430381c50436095c134825b0f3a1e84531840d0856107c21387850f4a1e8c02083d505e6188c243823f0ee21dcc38286bb12a223c41f681e114e215340b389ab065216ba179c3d50082181c179823f0ee21c1451742f38ada0bcc4a64a638cc6084c3d785f90a1a07ec09285490c2a1dc4398873b10d21eac28c813309fa1e8c17184e509a6298c3d64a75847a181c539c5490c2908fe3038941047e29c62328463140529be3b586e7086d29b636b877694d719ec34b4a6989a61a4a533c20d11d5299619782cd05d1298e3af82bf057203fc1298175108d2986312890f0ace205252fc491004115be33c868884d7181c135856f0c4d29662698690948f136438a46ff801e1bfa11dc1c50476291a526c04107d908fe11f854d0c2929063888705144a01b44864a21859e0de4174410b82161ec24aec45f1281148626888188217042c3d4426d821e14820c8c6bb03b9042e30381c5021608f422d89410ee21dac3ba87050d761c4436888810e5209b45268221043e18a445183990c4e035c0c8846f0f4a209c3518a2112ba1ebc33087a10d9e081c3c28a450f3925763d3855f010a159c3d58a55088e11343d1837b08da10640528a43012509b630381c504da09a4135825b0f3a1e8433087af12ba11bc23c87a5148a1e14020841b148207724aec6251246157c2b387a30f56))) (q (q (ReplayFast.packedGroup 6 0x277630985ff11e61f72353c13f0c822d1420380490e7624b450a805b00421a9c309876b0f5613445a6855f0c7e0a345a8492d8e761c145a286590c8204fc5a98b5509a2143c278892d0abe18fc29a825710f627743f1893d0f812d362688b4c8d4f2774353876096ab20343f08a3d0f292d4e40887e5147a1e625a8c97f0d222d3e1eb87a6969b13c428787ae9697203440884d10a1e13c25a2c45b08ae200a438c4070cb2113422280e5006602f422789d108da02841c4887116960c1c1818b4500412d2e32c864105e204fc4aac955102e2d264088ae50fe521c64258b2d0d4e21c24aac54912aa20343f087ef11e610641de851505c61dc4377832a92ab1524268850f12aa152457287a892ab1f6447987710e7624b427889550fe12d1e07581a300412d16004828d1687053c115437786ee113422280bd070211b21bbc39b06ee0f4a5a0c251089a111405e838508d92cfe3048b3d947224b2381c41b01f21c0c4774ac1808208345604b3b82a6156259cc0c504a9252e1198115026d0be61ea840f1236176417d82f90d9a252a59bc13d0a792cd60768a0e96670a445954b31894a2cbe2c986369657165431c4b27842e0aea592c1ab0b3d1a7e25285c5860e1012038c1c307aa013402084130412214c36286cb11061a7c35483eb089e01c22d7c343068a0dfc17644938cae124c4df413f827e2c6c2e585c90b8a2c9459384a50b5e178c59584930c6e164c2c483ab074e212c202840d084a108c597884b08b61d2c3db878d05022a4c3ec4b2f881a23843a5844f08ae11144014b2b894a190432b86590caa18c42f4840507460c1c5968b2b0fbe20443f688350cee2562595cae516552cb629f853510952cae3ec87b7152628543c645af964a2c9c25285c70b8a16bc32b86550bd2203440b8405160e0c1c3f745af8b5e1f845928b27094a04fc2e584930c6e20341d58a93080a10943ca45af964a2c9c252813f0b8e171432c85af092618dc211880d0b121fbc583881692fb0a144be4b27827e2c9c3d54493883e124c2038637080a2ca60758872964f21ec5084b25827e2c8658d87a4827f171c2e28b25027e2c9c594849707520eb41cf87f90c72116c32086550bce17a43ff88d9160e2c82594cb25027e2c9c2e385c50c7618fc32086570caa179c2f4855f07560e844f487f90ffe0efc22d88d916431fa45908aec964f129431d863f0bd20eac202413f8f562c9409f86570cb217ac50887a514261e842e587a915261e12508c5e30f39283e0d4802080b30164203806300b61ef43da8a930f0d01663dc87f90fb607f402c8a930f1d27a62a285490ffa15f43ff413f8f4a18ec4c186390b161ebc2d2863b093a26fc31c855f0bc617142ca81a50352212c09f89150f7a07ec38d8a10922b116c48a413f8f521dc43b586e70e0a1694425846f0bc6172422d89e90f3e04fc3e088ef141e07ea09fc76b0b92171c09f87a693d311bc2e485c5046608ac04280bb087227a43dd803304052c962f087aa962b0164010400187aa0002139c24304e52b8e2888ae295cb14445724b078c9a2c1a00cc61f0031281e2ed8a069223070c48849198a3e2462567c649162925b6104896c9207143c567459d8bb6240a2cdc59b003e1672139c24904e52b8e2688ae2877f14541df49638bfa258a583c515160d29062098a4085b7180416d4a078c06281a194c1c506512446104891083b719440ed49a38c0e268a58ac5dd1629268626989a094a3181c528496d8bca25b2549c20d15251156306845485ff0b2417f49f5859627d24f0c3ad13c1240e26c8902961b1804586482f8a2620ba1dbc4d3076d22262b888889573177455c4a758c8e29d241bc607106d269630389a496471634285426d82ca09b20abc1a102ad2be61d18af884d700cc1354b2185aa0cf258dc5e10f56179458d879c963f25943db4b1b85260a041488b1f16361e8258fc29105262c762cb8020963700842e385c5163a140c1d483090c6e218c3d188dd0c82195c58d87ae963b171c2e2850d0a2e179c28c87af0c6e1e8c327849716372c1c3d448cd919a0082562c03315892c6622d89929253081c4944b17826a141a58ac479121d2c4e14581fa962319144b445758c0208f42ba4b0f808208240ee447d88fa22ca586c23d0c292b962688ae49377220c36f89ba9617000c022465b8afa196c584c27b0c7126ee4dd83e8960f0b8c582c45b15d92c0e0038314960324d43134aff88b625a257ec5dd08f20f5422d83f5137225a233ac83b0cea0d1257dc4d109e52af60918116947b083455e48cb881e28f2325c64b08ea232a57cc2d1062d2bde3b6870e85bf119430b41b388c60b7c1f441b1836206ca57ac60104721852579c35d08892bc604f823095df151427346ff8dfe0f02576c54915d72b8427249638a86258a574c6e105450ede28a83b695cf027c2254995932a116c3a7888f12910efe1de82e30b560efc2724ae588b61064571c2e30e9613942e78ae18cf21dcc3094adf8dbe1c3a555c9b5026928fe0418081005e01a2514c3450cea0d1a4d0c5410a4d23c60ff8aab03f922262ed895a908b055429d46d98a5a05fc42285588d4f0a342ca863e8d0b28a421dc41311e10ede2a0888887670e24064801683a31be43028437012618a41ca80d5004e029c0cb86850d1e209c3538671147e) (ReplayFast.packedGroup 6 0x301c4ab8c1b981e305e321864d1025303e40f86470fc9255e60c8c0112ae305c3be8c0f14c3298460acc15100130662fd85fd1039305e2e48c131809305658c8812982717844cd4c11908a166c1d747538ac61d4a4abc81f102e255c3ff88110bba02c43144c0f8e021c1c4408679134e17ec3144c0d8942302e12884449813193c32687de980f301c20784130f25301e3fc841b0f1d30163fc87ff0ffa116c4b14c03980617942f187fa98071ee42f087be9803212c36f888f17fe17342724bff906a184c5fec45b0fbd2fee1c282d293c7005c1ab89e297f303ac072823297ef069c14e4bf581ca00cc0344bf388ae2012379c2f707aa0cac379869684a7004c00a825284cf19945c6426584ca099c4134bf186fe0e142674b3d89b22cf25f7c27d057d2fb648983e907ae1fda467c3cd119d2fae2c6863e80bf017c2054be9880a101c189805b004127fe04589fe922f172448b4be780821e1a5f2c0e90466270c0ba815897af04cc1018bd7080627925f1c23d161a2f86536822097bf11444774bdd852600825edc31100112f66031884297af2b0c5cc884317ab2f3c0044ac385262b0a5e9c24305452f46143828900412f3e188850a979b04cc13e8b98979709d41164bc9875a03bc4324a3780c2102a13fc27f146d2f1e2e085b902f606ea5e2c4a700c614042054bc380160d125e0c39d06292d96099829103f5210e2cb8b6486e70a2c31f403b891e00ea12ec3d50bba246a0c6c9890c721624010416b888e111404c8842815f090c32385fb0dc61dc43bf825d054605cc4a9816b031a02bc1b94bbf842a002a1dcc4cf077213123e6c60b0c121f3252dc65114b52ef61488b9482a305440104bbb8b3218e22dac5b509912ee6126824b002d2ede13a81fa976b052c1154bb3875a00825d8c57f0b0200825d7c22b045a05345d6c099002d2bbe2698aee975715145714ba98c72283c1014ba7903e097c3f24ba5899213341c083d08dc31b8457a4ba388b625aa1a0c51906812bfe3228afe97430e9c226887f088a2e7e05e852e938703bc4e14b9d835204d25cdc5fb0bfe202a4abc5fb103d121e3ea860d1011105e3bf872508f217ec38c864508b626642438577096e118430b8969104e0db40b7868287fb0bdc20b85e1105e255c1fe408787460b441af403b86ae005c2348095088d00b6341866d0076021c0164b9980c2080a5cbc01b003e0c540028066972b166431f452f81ca14ba2d9c4c90b66131a5c9c45712d12e4604c8230971f039c2234b8d82021332356c6ad0d012e2e2c48636971317240854b87804223a40044b8581d600d25c1c53f076216e237fc12f004102c622d84790e3e103c1ea85db0bf61dfc3be87830e0a1c444478729122624341fa89690c2e2b2417280b105f6154437f420f8736083a5c0c3d5082225925bfc5ed0bce13125bec09b053200225bdc5fb12d2177c4994b5181da03bc0fe4a3b894600824ddc5ef057d253e25f80ff138216fa436c9bb0e450d0619e8341085a002a419c42315f11abe4a788c115e9151e20f840488ab0b8c5a8434f82661412120c5fd126625aa0b0c34902bd05162118832816b193422d896b0ee61d1c436815f0ed61b9c4a887710e621dd42a284d30bfa2bb42a384e70b5616b416e810902c20ed40c383bb104e1abc37b8a3b0cda05141a7808f0076115412084b501692de624b802096ef03bc28285030752226a5bac17d04552dce1ae83570132027c00b86d900112dc62f782b896df122c0104b6d95ea2dae4608a5096d3220437386290c4a10dc0cb83950af12d9e097811696cb16640104675801619d2307c2e308220f5426888690c1e1c3a480c4d312012d8e1ad8b6186ba0c52468c21711a12d7e17184110bba0f5426882f70a22183c387873910d21884278460f8dbe220c272860f07d12d764dd86ec96b7146c1e684271522131410b800b16b320ec1a282cd11bd2d5e17182f716a3144436d4b4b87aa10443a54b478a36109c19e4b2d86f60d82419c83300b12ca62078471096d23de10388f693bb0f5449ec9ab0c2524b6103879c90e303ac14a4533889a111405e80a080b3101420383630bce01645a0837710e20e8c57c82d1068e14cc31f80eb113600840d1800b00ae002408b8123002a05fc49683608d4f00442364533880a101c1b180591682179c1bb887115f20d1c16883a30cb218c4299805b00151a7e2a487d48a6700842ca81a506c2004c00a837b04aa111c115852f806602821b1c63b165218da02ccb45080a0bc409f86410cb217ac353877100b214bc59683ab0d3d01665a286410d4e1dc439d84070092101417883f307460b441b1835f002600541be8255125a157c31885330b2a2d2c115802100c6016c02c41db841609640ed492d8c7e2d1c29b46a793ba15243f288090bfe254a34fc40710962d44010805b0a7e0124496452f90e22d142f586590c820bc409f89dd0ee21cc437786a70aae2d4429780210d3e24f440688170fde221628a82e30832221249ec93d16a7144428787f2927b134427282e30f4514be39d840700920fcc075806300b6039431f855f0a5e2d2c11980598ec21aec3828b4512fe016449e878b0fba0f5c477493d848624f4103825903ba01043c44b518b2a18fc4aac1a30a791a9e320865910e22d144ee877105e204fc4aa83070d4d)) (q (ReplayFast.packedGroup 6 0x1f524a2c7d1106e1efa290c5211289333e00d85a2999b187430b86010d3d332e4a087d4999315245864cc18c7e33042224cc781b61f0a662c0db0fc9330e1ea832099830e9c4b94b6f891e2dba65fc7c704be1eca65ec0fd15b132e60fd8009025a0082480c133040509a66248269120132c640e89a70cee25aa199c33506661312480c9010fa531263e089eb115522264518889101d2bae30b896b131d209641285670ac62052412c8170ae2206a19bc7830e521ebc49187d883eb0cdc65c8825191e0b34167800703ea0e1422782d50a1a0bbc62c851b0a3232c42cd8c49002211b465e8277181e2baa65ec0211977122c1d74aeb98322baa624c257002e026423480c9089a07bc60b846f188a3122658c007051a09ec65881bf089a02f411482250b96005a65cc8df03e932de4ba8c9085d3146c1744cb5834606740c14bb38a861f920f7c28703dd2096167853b188e2094114844d01de2eca659c4e50cf21b7c3b9874f0b5a25ac40d4cb1851a2132657c14d0a7525164a2881e991f03bc6474cad893a32ac4398636995712742024ca9988e0534653c5370a760d6c2d14ca581d60082651c7c10a861f0a650c43d0a6a0eb42d14a6d8c0208f45368940991b00141ae8c8c992711a400b42ad835618da155c2ab055a1332645c11700112e3632e8b8c866f0cdc0fa8c93087a322407788df000e322a64fc47916f529b6536821e993b00d40044c9b89a22bb264cc38505dd325e32386450fbd1db6425876c991f0074073897308990cde0fa838505de0cdc19a88df18b2094422782d50a1a277c6478c9301de325c010848b0a36146460b8aeb90962baa64bc44f0a1a146c28c87b118ba25d442589df15d6303c60b864304fa12243ea8c2b0f8632560e58320992707d412888df000a3236646844c95d725d45754c9192ae1dc2647c9df000a3234227844d01de18cc31a849d09421234010887b08da06741418069018e030c2df807d1096301c4e986130ee21c1448987a4991b02f407380a09793215400441f583ea09442228bc90a69322e4f08020991306ac29a491f923e2222626c855189a1112643c021074a2b9a4cacc17103a1fd440f8819132a204a642c0190f3d2f8e0e28be29907102c202842504d5320663c8b0c9803101c6008404981f303c625864f0fcd31fe00c87ca98fb1fd4208880098f7247c2ce4c79903a150c40f4c778fb61f643f0882f0fc931ae00f8294989b0b3c0044c0b8bba1e92602c8010fea275c40c86db85ee1b6a017c02f00113006030830d001122d62b887e08b97047c0c141f5989a172c1288c3f065e07d412b82d50a1a31ac45a8c0b08de3004010849b09160eb44cf8c17151a3122600cc6b181611bc60c8251187e095c16a850d04ea008424d848b182e3004604877d0c52304c2ee8c050a3231d63f484190ff131ce1288c6d8896317e04f8008916b31346358c1904a230fc12b82d50a1a146c28b8021088a126c245846f18261ec4611877f116a18a2626c5cb04a2095c0d581a704ee0a340ce8287088a316419782d50a1a31346368c5e98df207440f89a7100220643fa872d10f220ba636c5e70b7d172e2e58c6c98d7094461f8c6a98db094461f8c6d18de1d6c01084450936122c28d8519182e31c66098c3c98df09442254c6d84a231ae0108c6789421112602c5c90bba3012632c81d0fea207c4098c3389a62c1a45ac6450fda203430787f88daf1b5c30386030fa51b5e3eb860b1039172e00d825108961d6c222846f04ae0b542868c650dae172c13e8519188a1ec462488998c861eba2e5c2510896111436b89df00361d6c19a846f010a0cbc12b85190f62172c2448c131896277c314877d111e30ca2e5c2970036007c12b84ad182e102402e8c3d0b96176c44c46d793be006c3ad825705220a0c24e851918ce300c4ba808518d21e7c4bf88b50dae1762634cc2b07aa193c3ed4c67810a212c3cf897f17c5319600d851b0eb5318e3fa88190c1e2002630c84b0c29317e285851c98bb176c3d54c5b8fea20644eb8ae510251d6e17582ef000a1d6a62cc33306fe0bba62bc37f0b7d0cbe19782cd05d5302640f87e7134e19dc38d49d398121eba44cc7d113a6226445a4c5587fe0c52629c5df0f3931460d38c4f829e045a612c28f004107d661281f5000e095c16a850d04a20bac422844501de008413b828d050e313628c851b08de31143d88c491897190c6074c49983225d43d886290efe1cc442584e4988f06ac0d18536984b001c176825100263092622c7b10bb6177c3df4c438cca16fa620c1cb0f3930966128c3f81de039c2244c258006309261ec10b0fae1f4461dc0db0fa930e632287a8986f042c3cf4c35838a22d2619c84b161a1e7a618c07f010202fc0224c2f89b213ca4e9c80d0fa21f844e98794985b1f543f288110d9e1e62615c3d50ffd30a61ea87ca984f0cd4197840483eb07d400e800700060bb41288013184b02842254c238e62308648c87ac9827304c4cd880083eb07d40038c1f8a360baa608c80d08f21fea606c81705ee1fca0facc0d000e0b5428682ed04a20bac009801506fe0cd419b832f0a3207d4608499b8bb6266a0fac48b0936211422582290246007c0fa4c17982e207c3228810983b204c207880092af1cc427241f588de095c08b813b04ea07e40fa88ed0102) (ReplayFast.packedGroup 6 0x30260a882cf0d56122c01082b103ea29ec1748c1f059e1aac245802114f63064244844b013211bc16a850d18b217b46318c0918da309c4cf8ab098db304c6914c6390961dfc62bc73119f5308e06d8ba6983f212c3318c1905aa14342f78a4f180b08d4559ccfb0cf21dcc6304a4f8456066415c4a219772288400b42e982a20b3c174851b000a0bbc0098a4e85d3054416786ab183e30141748ab316e3325c40986510fcd2ace174864102a20b3c15886ab183e306460285170a3611bc0fa82d50a1a2acc40e87f5102620644d3854508b6183c33c88010ee6126c30d8021046a06e45b84ab385d2301461c42e98a360bbc00a8151059e1aac60f844b01320ac460281f51566308c24d80210bce0ba46394c23800e12b400f815918e52ace60285170a36054416782b10d56307c62d8c59183211bc0fa82d50a1a1984559849b004206e42f785bf0abe283c0fd8c4518ad2ace62d8c1908de266c5048c230ee21dfc3128c210e6a19ec55985711746203260fc4a113120082602c151180a0b3c247851b0eb71d6c2254c0582a20b3c247848b0042334424481f514f6145c28d846f000a0b542868c6d183e30146318c918c8e1f6c3f0860f0fb1301625f8c191826197c23781b9020216fc3b4855f141e30141018c230efe18b466a8c210e5a22dc6488d2599be1fa420e878e99bf1044209878c99231e942eb8c9099ab25d4610872d0d2233061ea87a4996f191c3d04cab96be1f62636c151091e122c010865f059e112c04c82e903ea29ec66885170912146c23782d50a1a307c25f82ef002a31b46394c91944a07a466c4c7384aa08aa636cc191826197c0dc85bf0abe301462bc62518461dfa60fc65f18b217b426745b58b6a131a5f8c7d71a4e08e43f34ac18fc6203c56087969793092c5104ab18c520ccc4878ba69443052466f4a1d87aa21a21bcc54515c90ba60cc82e886671f8c45d87c085d305240d28c57002d0ac63558ab119a905460fa81510c820ac4222837905d218ec60b833314410cbe004824b135d0ac619781f518e6287457386ab056212840048021029e2624636822a94c320443ff8cf70f8621243cc42b1865e05443208c73143a1aac57381f505aa143460c80091956307c6078c170b36122c24480211826053c1158bb9109625d428e833517e20ac40d6812d0f62190c61587c303860c820a8c1f505aa14340a88a61046a2f24222837919560ba44258cb7198230646304bc9865e29840a88a1d0d5632ac5e484a100423244689c5fd0f5932464ba8989109608d416a850d19223182636ccab0bce344c626c17d0245262632a8988979329840a88235195611bc16a850d183e2ed660c8d27104a2ed431285db1a1620525dac77d111e31825d6c7c10ffa24443cb4a6182a20cbc0fa8a61189a2ed45d64a61943a2b9c3558a61094200245a1cb430041298650e86ab08de0b542868c19183e2f244da822b029e00841d483ad0936122c2858c13109634943098cf718421cb439a88810cf629825e4ca1d18d905461978bc918e62154222844702d602740be835b02a20022639c1f5065e34b46394bc9865e07d44d78bc903ea0cbc4d78c6d088608b2696c8450886343a695c7ab1a5315c43d64d279a162072692c7710ed61cc444089a71a4720943124bad888a111c1bc8bac9a431f0412f87e29a3f02741194779921e158c3bc4d1d87520eb428546ff8dfe313a68dc14b022d34660e1879c9a2f20944994d15902e190c40c4d138c7618e425089e70b3d2e9e5d387c29a231f8412f87be9277090c49d4d0f82aa08ca686c9751096274c27286790ee633e430e4d0b923219dc36e4d09804204b46274d07813a123c2244d058ac61f0a627cc4f0041340e422800899c314d466885a280cf33840334c85990a1ea267dc8ab0f59321623c87a48ef7007c3bd4c4998ba1ec2613ccfb15db04cc0fd432f865e0b5428682eb0a3614646138c17160a1dbc61e85c70bb6205c6698aec987b305c61e4c2785d6146428d832f184e1ec46098899190920e63b8876b0e62220462488390f3d2c1660b8819103e204c268876f1609340608587d699ff31143cf8cfd80321ec249bccd1156224da67dc5f5042a0ee2197c32f195714641754c9b8f5e19343d4432f83ea29ec16a850d05da0bac1978013002a0cd428d8cab1936196431d863904a6128c53f82b9057a085c0824c9b94f633ec63ac79f0f52274c3008cf30ee21c144c987fb19361ffa504ca0918e933ee53d8cf988b61ea267bc45b102129ee32b8a7a96d72dac44a4cf58ede185c11e87d714ea1f1a679c617047a1f3c4c587c6938b08f44e24cf18c2e184c4c785430faa22543f24a2b8c0e2944515862499df16dc15f4ced8f92096c3ec4ab38ffa2acc4074c278912309a675c0190fa933a600c87d299cf00cc0044c8199021f5a519ca330fad339622d87ce99c71f4412d87e099c303b40728448928b25143124ab186b62ac266fc1b7030505460a88c8a99bb054408b4a2b94561f9266dc35b09161112645c537141e322a4b9c447089612844b942238ff61c343ca418f8fe61e643e18c0d1321051e1118221031e051a4e2c2430f8d02ee05d89c499b31edc43487be959b03145664cd788b61fe266accd10041279601089e50011334e22d880c99a314d40d2853a928b25142b387c3106e)))) (q (q (ReplayFast.packedGroup 6 0x5b41158681027a1bd42948a850a5535963f483d51a7516c624e8d51176a16c42c58d5b0041357e5da8d5e9ac7072c1104d61852218e26afc6370b62162c5ee4d5b893a03ac0738d5b089935764ef8cf915d5356e19884bc9ab30a346abc9ed00110ac61ae82b09aab2ed443d4d538c3a18543008ce49aa3127431b463d850a128c31e4afb80ae00220c4c73d12a215ac57d81890b59353e01e81929a9b13441f587010e0e1a4433c81c91a97134443b819309c935260a68af093ef181c4fb4d4786ba00226a2c0db1021350e54d87589a83119c1e484c49a7f036c3ff4a1f81de287a5c8cb91013234f60d1822c9a770714348494f8e0210ea2c0c1b90b02253a15ecbb904ee0af269cc7ef0fe226c630189b098f71fa423c87ec95071fc42b88625150631ea69bcbb9175d34d63e888950fc134ce3e488950fb134c61ab8844970b08fc5c280209a5f0d741ac857f03e9288604c844c8dfb1bf45104d27813e08fc4498233093e054c0104ce9908a26bc1ab8bb89443209c1e080f50975280e1ae8a2086df12e425b80d10d161bec1e082e506de1392459c8b3140618a219cc01701fe0ce216fc24905bd3386172854f09c92a0e30186250efa1d0c447877f0e62090457789190dba057c1b8816d01660e4c505ca0b1505335606e80b7816e040a1f2c6df111e3084577896b0dba0f940ea8714905b1d0c447896b105a057a659c06106060022658c3cb002d329e1de87f4941b206c4078a0d0b55324e2478446990301540044c77953a31dc0968ca68663102c1988406957f1b543bf821f0c4e04f455f4c77822a2a7263ac23d038a087a2b3cbb9179508462fd86290c4a2e9c2b38d1080cf080c0fd821100cd31c6125817782ee08aa636c36115cd26e64dc898a98b3110c617c2d30011309e22d87ec976b12845c54b0586ba0b4c29a83ab19c12b464228155022e0d6c29b81a90b452996461862694430c0c1694839888e111404c8355002d20b62278349088908fe04f8855096608fc11646d789661b5a19cc6a706711db64168008898f092c4da8d1a8567131415984c68daf0b84116433989960ce426440b9988e02e2353c4671925108621082668aff311c21e44bd95f2102a21ec58116750d661ad857f0a690cd61ac802085d30054353420182fa09520a8c44d013e052c0a48009061a07d2050c151070a12f405041f58042027422640a1887a07d40508a7b168102863b68151070a0bbc17482ed000e001419a8c5904a210f422781f505aa14345a0844d08d214bc050801d003603746708137099a1b5c32085f50cc632c4100882510722baa3b6c151070a0ba41768c5904a2299421e844f03ea0b542868b41089a11a42a3809d002e304c657859b075e00840a48a210b36212c60c8975181e32c43b688250f561ce42798125035a06bc6594ab393b228ca53fc6430f6126ee4a487ac92e7207453a87e289ef30bc27b82f70fe11d4e2688390897b1464177443d82a20e14174843d03ea12f453d846d13a6004406180c914fd12f60a8838505d210f432081f5182e11a425e8c0f002e2dbc0db89ba887b054421f843d08de0e140fa82d50a1a25cc3a98489093a126c559851919c22c1423680c904592ace64c8150937b2ee411747538ea607d453d897302a210fc1c2844f05aa1434236801101860324177851914fe08b463a475392e605441c281f5137a1dec17682ef08da001c28c80111942056456a8752856f0af42fa82b6937b25cc0a8843d08de0e1422782d50a1a2dbc1778cd10a3232c460c8c6d0eda1df24b9c151070a0ba628d82ee859f06940d0850a82a3054416782e908891d6e10a806685d30ba40a882cf056200140fa82d50a1a2acc3ad8a7b12e6128c4de8ad1002202dc53f884b13a6277c63b4a7f8cb20af453f86388eb72acc174846f02a20b3c15882d50a1a309c6388c170eb61464582cb05176a30f42ed8c7f847a1f42638cc27059e001462c875b066a112c4de80b70bce133a3adc01b0eb5255e4ba8956984f2dbc60487538a1a305c3a9851918e11d4e16a87529813126c24f80208ea7212c60b8c091a02042c63f8ce919d61f243a987ce9813171c27286790ee632042ee8b0d0f953016247802095670ba40a882cf03ea112c355809918122acc3208c1713a612846024ab398120544167844b01321aac17482b103ea2acc61384a100420b542868cd50a3a34362f38bba98ef315c5ff4c7398ee1f8a613cab318120544167844b01321aac17482b103ea309c00f84ad11da0b3400282d50a1a31cc66ac2e70a32005c6868149192f08d41154c7385de003400a85ed0bde10240228255010608ac03281a103f5309e23782cf0d5600841d6849b089602644768007000a309c2f685ef03fa07ec0228067026e020c28c800c95670544167844b01321aac17481f51566128432c8c0580422eec510c007023e14741738a209567054416786ab05d20ac40fa8c0518320b5428685e70bde293c11a884b156530162378021075a126c60c800705aa1434613821303f604dc425851905de00540ac8c050455315e62b8770984f0b340038a8d0f62306416a850d18da1dfc398884b12ea1392604c151059e1aac17481f514f6122c244802118121ec4607864118b211bc00285ed0bde133c5278101046a1da44538643183f1ffc3e189110f31) (q (ReplayFast.packedGroup 6 0x29ac1f4408d8fea0efc409402d805a1eaa030c5e10f49013e0e2879e805b013c6c48061005a21941988423009210141b186410cb225fc3cf87af0a922c343b886c70f3a1e842f188f6805b01846c4804f1b4e1e7c4bf87af011a18ec31b82570abe00b46d1408d8c82365a016c54909a2300c28686010f4a0f546d483210d261a442138d410daa1dc439683391206057411e8c350c361e74232802d011a064a6d4c7a90c9a27726d3c04f0a3923f647e89589b4b180426883d512e31a4c4b840619b12013c60a80611b471ebc3cf87a50bc20f546d1864f0f41368e300854909a22c346b7cd6f0ee1357e3e48b578bc22d5a030cd5f0662108c0308063080a0c1c1818363004200242fa82911491357e6af827f0be618ec5998b3117b9365e2a48b0d0c021dc43d285e109a20f546b7c1c50d252d7e3e78ae50f9111565af80db1ade11543fa4b5f903e1fcc412845484bb08f40e28d970ffe207c3f98b5f04b9368617187f29b3f304c4258c6f104a367669f80db0fe6303422a4d9b89a2036c3fa8b07102536663b78d9789a2036c2a487f5146a3656171832099ff111c2228af9190529fe3d78a7f19fd33ae6c88cea96971ffc5a587f29693212c5a44ccf803a333a6c9c3890ab933ae60787b101b633aa6c8c5db0f61363e1aa80089b1b06f415f4d8b8c021e7a6c4c04f19dd35be41285611039357e13f85f30dc9356e63d8c2716f61eda432c27f0be618ec37286371ab62cc44324b49932a305c06d8b489a9f0b8c3fa4c6f8fea0b8c6374d3598061f543ff8c2b0fe630343cc87c30c0226446b7870e9a5319740104c9585c6325261dcc3b0fad33be3d88cc381b61eba655c54915c9210632c863b0c6e0a0c1428840982b1964469404f809e1eaa55fc819101a29c6322810a89eb244c4568d34809f013c45f87b109ea2afc5384bf199561f6a55fc51b0f02146c3d1891996be1e9236dc6db123129c628d804f09ea1e0445f876f0f3e146c3d187a5047a143412ec41107aa0bdc17184d10bb607144fb825d06421a4c39c853f0ea6188c55f49a7839629c24abc6a90d2d246632f851b001a085c080842b0102133451f80eb19dd1b6e109851b001a04042158081010616d402a8469008913d661c84f48d5f1f2c3e487cf19ca16c213fc27f080d13d602788bf0bb630da027c5e7009d04a63b8873b0b3a1eb2027c51b0f46143409482e3009e1eb41718545123219e43b98aff0f51013e02789df0a1a1f5c4eb89a7102619e422d8773047a186a1f2cc1305c60f9427a87fd101e33e42d8c4790e3d13d62a2857112ae1b6c3b88cd716221fe21f2cc150e66269a094c129009e146c28683e50fa2206440a87ef0fc20b8c32382391a150f96094804f0a3614343c08c1307ca1fc43fa87d909ea1f221f2c7ad182615142d887db10021f2c62183e48b630b8c48c872d10f20bdc2ce85b117e113d659e854507cb191c35742698f46075e1718c2082c3107c3d24129809e146c286878102521e94609897513be0f940b087a304260bdc4ba83d50822280427a812503f50586609897503ae1ec469487a307221ce436f82e304d104a628d87810f4a013c286851b0f02304c4ba89df07ca143428d804f0f0204a40b0855f04ae277c28d850d0f4616c4661412982521e923c0c41f0e5e09fe2028af9173d04a612b83f304fe04a40ebc3f3182625d44ef87b11a521e8c1c8873d0f022d7c3134161809e146c28683c703ae353c60987e90ffa151417189570e8a1fec3fe8545188611541788161075d353e20f872f080a0e8c5cf4c43900215c43fe41d7809e25d44ef851b0a1a0fcc60981d707cb1f4440a87ef0a8a0f5417181c50641075e02789df07e6304c12b89750a3614340eb8c4319861fc43fa862707ca1df2661c3f3182625d41c887390e7a1b7c3c0862705c6269a621c5b10f45075e1f98c13078e25d428d850d07aa2cf420882e30b62330c22784cb055e310c29f8c21064219ac33c877303ae1852661cbab0f592cf63f885710fe916c65af87b085cb19443ec404f8caa18dc2d88d5f0abe25d44ef851b0a1a300c3d28129009e1e7c095c1cb0f6e27ac17186da8253300c4ba89df0fa22cf440a404f98060f54344873d07221e8a016c1cb09a20f5434485d906421cf417282dd09e213cc09482fb0256013c01688268dcb18dc372863a967b1fec3f787bf0a8a0b8c0e58cc28c7b2e8431e4b2585ee2cf2372c6e516492e7e2228b9f08992f861f580431a9d277622d89dc95eb072c300823915ea09645f04d878f561eb426c87a50f5a0f5437a4d85874e0d82635c7fd10a61e5a358c01d18d50a8e12c8852830f0a841518187019a1ac26c1c7bd11de1e1a6c0c3ab074e30ba5d0c01d0036167a32ec65d15b500ee353803b08891b961d58ba0806700cc372844d06f6111a6bfc44f171d275626c89d49afb0d6c3aa4d7b835626026bcc63b03562f726bbc35b0eb135d607080eb010135ce30986170d3e152411c87e49ae3205c3e88cd30a9218043094d6f985614ac3e14be38c022f8a6b6c389088935ae147823f0011358e3f087d10f7e08e46b14d6986f611326b3cbb5004131d63008c749a7710fc25940b38dbe223c3a180b2950b27041ac46f58c1634ea295c1cb0e290636145818c82db151441a40b38bfa25ac48c86dd0a8a2bbc1b882350166) (ReplayFast.packedGroup 6 0xa8a06fc65f079a037c2fc425d88220f542f084d10d7904ae32f84270bf21b8c33a402d84fe00b4095825d083e1e0426b86630bf2084c53f4781883e101c2a3865706c51a261718d0a89af1eac12e827f0256124c675425d84fe135c331812b005a09743e8869f18761f2c31b86890abe357a12ec25d0f551b96331842b042e17e212ec60104fe135c331812b005a1b9410985f9084e30545a98c1304ba367a372c4d104fe135c331812b005a300c3728b530f0217e410b897f1a6a366453d863705060aac1d08d288f03300c26886010cc612c42158d3501b615244208a7b0c6e0a0c69483a7088a113c4bf8da5047a23f447046e584fe135c095802d14fe1a2633184270bf229ec32e8283055613d61e2802089af135c3d542a38396082c15144d78256368a0c3c2f107620cf2095c27f005a197c0c3812b04262d6c10b878112fe1eac3cf83f18f4a13443008c0307aa337c44b412b830e09fc32f802d0256107c2038781079a037e37184cd098a030c06f810282571e7c3d581870256085413f82050cbe00b427a83f1182619d469284d689eb1e940c3812b04fe109c2068215040a197c01685e107e2135a095c79f0f5609fc0c3812b0f4a13443008c030cbe00b41ea84f512fe1c5439c86e30f46104434446e38cbe0f3446784c500f22d6227ac4d10c02300c102865f005a1b9433a8cdf09ea1b8a33ac65f079a133426280c30206007433a46e58c02197c53d88630b160a5411e897f01c21324266844f079a1c2466f86e28257300c13f8187005a1e9432f840d084e180421586e309a2081409584f59082276462084f48257081432f8a7b117e218c12b855f09ea235409544f587aa134438a86c50e72214c34487b6830f1e7c13f802d0cbe17e4213841f0962061c27a8c130dca1eac475c1c50c021034475880112322382475c4d107aa225e38a87390d121e8a372c27f005a197c2fc841f030e13d4609842b084e1eac0e28601081a134437287a50e6f010411e81c50c020f5434887010ed61adc44b8b0d09c60782371c78703961b9227ac65f14f62ed44be418784fe00b432f85f90856107c21386e31806061c39b87e10f2a1efc3fd87ef0472072c10584f48e6f180432f85f90856107c21384d10e6e21043238bf0908328d43fa88010f361f1417b89a68e6f1344300865f0bf210ac20f8427081a29ec45f88630abe162c6d8829512fe08f407386e5088e113c6d9861b041a1c244f446e3805a197c2fc842b083e109c206823d038a0fc460986e30fc21e5440c8ce303211b8e0e2860109a2135c372820d0fb61b8c3ec46e589a21e343c786e387aa1af651c868889af071411e84d70fb61e2c3ec84f585c61cda26bc4d1038a180426b804103ba1adc35d8691146a096c05744d7838a18043cd878d0f1e096c37243f18cbe355453d4187886209fc016865f0bf2109c20f842b1806180420683f10fc21e543df87fb0fde08e412c820b03960f5442982e30d8a1b1c27a8883111e1b4c38a86e308ca0fb436e8d6305b6087c26b8039030d0fc6268865f0bf210ac20f8427081a25fc1f8823d0d7a21043e287870f6a27640c84841840e08243c546bd847a134430088410082077435e86b70d761cf43488d650d1228d43ed89d9015d2106300879b0f161e343c789d90dcb02bc39d868887e3180432f85f9083e29ec45f88630abe162c6d882951afe250213fcc4904fe30546c283f1040a085c64d8cf90f3e25fc4a087710d761e1411e88ea87e336144fd8a931b0a00b4624827f0cb217e4372842d0c0208f41f8872d0ed62104406881112b21fb24fdc02d189209fc32c85f90dca10b46c28a230fa21a7c5af46e59b0a1b944fd8a938faa19343e749fb9b0a312413f8c1512fe180411e83f10ed61adc42087bd161e1e4a420c45b1082212c30d46e5989209fc60a865912fe04fc31b8d8514461a7c3e7884113f6277c37289dd0f95288e624827f1b0a08f41f8876b199a354c2a48cf687e3180432c863b04ae18dc3688c35010a11341d38d7a84ff36146248a23028a09fc21283f10fa220343f08a930f290fc65118c491b0a051413f842513a61ea422d83f10ee2332c6558d3287e3116c398870507e228f43cc89590f19288e624813f14461ea26c5c9ab0e35288e3d58d8b09a236144e9845b19e61dc438287311446175c0e287d50f96103c48181d907d5288e4e9845b19e6288c3b844bd8846008407380eb097a11326dbc9df1aba194422d8db29b6325fc14a8db101ce36d61a4844c9b0b3124431858b0abe22fc4ba89df0caa2ed431d813f0042039c075828505261134223897f0692113c1bd8d8505a221fc6d88d5d1b66194412188f9101d36ce3e387e3047a23e26d8c7710ee61a4c3a383d502be1ff26a2c80d1a8a204a6d7c213187b311461e4dad9032304c3fd8c11081e0f544ee83f5145a00025c1cb070ba625920c8c20d008206440574b4b93ee1df2379cc4516951a261ea84d10d1219e417185110ea61bcc272855f170536ae3a883f49b531e6c549c1c51525369e4568a3c87e31f643c5804107e131266248b4a9b2f134417183208b631f143db85b10f7136261c483810b852d2e3d4879f02162afe32287b091ef2afc3e84865806201ea19cc7cb0ff21f6c19c878e8ca72d2c40b46498b2621ea19cc6530d9d0cc63248c368643))) (q (q (ReplayFast.packedGroup 6 0x160605885808b9b15fc2aa89c102d627445c844c189822b922b7c10701822e42260c53f0afd0fc600d809d088e11341bd89d105d211b411880c7168e0f9e1f38361000e05621f3c35d02aa00221edc04b07b3262432a8bb5147619544c48c250c750cc62158a3e85b7183c344426d8c9a1eba0f0c711119504261488876809700b402581090f3e1234609848b091e09b42688819047a0b6c01087fb0cc611bc0f081b90f2a24443df821304fa25d426082be85b7345400c426d8baa17342468c130916123c23784d1004220643f0818519c62a8442086470c52118c232877d111e1b4c16d8c750d0e1acc13641098f5604243cf42b5884e15ba084c02d0212012a0c5c1e10a360ad2084c48f09161234237818b021233ba16fc8010c861ffa084c10903c20b7c28d8331100224643f443318c1e1e8a16fc2b50cc6071460984b111d617e410983f08317123c245848d08de062c6098cfc8317042460981e103150ad621383cd04bb002c51441e18cc6040410b842b14e2003451f8083010201540108045037209f4566418b8316146c3d28601038a0f5466f891b0e6e0bdc3c6418b8f4a180433181c507aa097434887150ed61df44a082df161a062c22784630a7e078445987f483c3198c21383cd15b20ad45484109838a304c19888010fb6181c550825b046e191c231846514a21dfc3be86bb0d26223c36983db07b20f9c16d821f03c219cc084867086630cc465b87b086630f540e28c130c021a5c34887150d521dac3be8411161a008429f833108be21442a4881e88bf197c28d83cd11910cc63ec8a510fe9012e02584d10f55064e2e08061931a16ea025c7ab005a01840c98c130096117c3ea87cf06621f5a22fc1931826012c60b810a87c7084c0fe4193827e196425184a1009611bc0c987cb0faa1f3c010840f050618e40cf859507c6085c15f80f30fa61f3c4ef8ce50c9a150c22f861287c7196414186390b2a1e243e987cf13be3394326854308760be645686128327012c25084a30cb211bc0c9821705f200841418639033e165415f82b901e608d43fe860b0ffe1fe466b864d0a86186c315895d0ee20f8c398896685f31ea41ea81c50cb208f4300845b0d221dac30d802110960b961418b2a8327128c250846f180e071432c81930ff2335c3ff80210f1e08f43268283008225044ae86390ee203cc0cf86bb13fa0afa0c9c7a9038a0f5430086910e02116c315843b0c9a1e62025c6610096304c5da82e4809711bc02587cb18521f3c6728a2b0fae1dbc32281930f1229c43574193881e23bc42487010f66220445b821311462aec512404b88de012c5158a711412064c1ea81c50c020be448d82f70fea19143f64a71842e10b4548404b9456012c0c9c80114e21fe2025cc07038a11bc1ea8b6b0f26204c020860713ee08f42ec86910e1e1b043808a2503c21d2421d804b08ca064a5b5c3d5038a116c300862b0d2219143808b4b88761e6a515c4a105cb128c010828310ed018603082e490ef19542c5863890a32d2c515454b87ce0772172c2e5005911763d182e319f50b963cf82e50f4a274c1ea8b6a85cb1e7c23781c50c020b945b8845d07aa1a4c315877f0fbe2944409445d99ae200455087da85f318040e283d50c56214448d42e588ba18040e2846f0afa195431c825716da152c1ea86910e2a1c0435b870f08222dcc43b82e50a3610b42fc8205042a18043ce82f90f510b9617287ec96e708f40e28a6717fa10ea5b6ccc116d718ac3d448778f2619443c5445d8c02071422e854b07aa1a443b58db70f51152e3fc86510fb511766ae8d870ed50ad615a85c28087010c22e83ea823b152c08e887696d3194431541d187ae074225ac5e1096906461218190882f103c20b460f8a22183a43ec5e110f924ee327893a95270a445494a7f81de29fa3a9c5110ea527ee0e489fa96b716346a88ac7114218dc2538b5a96bf163432b8637091a125c31c80ef16b7226c2858021034614f4623837d010d0be62f282f8866f191419b4b598c0a2da24e5c8dd18ad02c632280b0911b177c4464415882a272a558c61f15612d1e04f8b84967f136459f40718bca01c2536c1c514d92ca660c8c6495fb277c6784aeb93be2baa559c64515f921f617d887c85eb176c17a41898a1e062227bc5e109ed24ee2fe893a949f09dc5274aa18c8e2daa549c59917ad29fe00d8be48a6314c45b94a398cc22d6a02cc49300b121063238b6c8db3055436c45778bb615da2c0c5dd1081130626085809257178449547538bc21d4a511c0ef171d0e462f08390828b124c0a24a1d88a22ca22bac1c50ae927ee1ed8aa09363176c4d84411882228724f4c5951ab1197624c865c93b3321c42a49a7991a2bca4cdc3d717bd25f61e68b4691fb086c559478189121e02470c61f1895233e1d48c54912f187c3b746698c3e266a1d9c1810765049e3418681104e049c334462b838a116c30089ab128115ae1da84b6896b03d425a8daa88f711ec07a84b8824f15ac09384f28aef09842bb862a908311e44d846cf99da1fb43ec86cf0f1920ce4068817102a15043f747d1880e20cc205422384461efa371c423080e32cc20246c38fbe1f8c3ec85418a820efa35ec6370c762ed42c584bc8ceb1f9c3eb8da91025132e456843a816f132c05b844889af1ac431f427f8d86) (ReplayFast.packedGroup 6 0x48c1748cfe89cf07842238445013a0d6c1acc53100410cde0aa8c77108a14dc0fd835b0356168a02fc0b108b2351422d8c1b1a4e027c449831717a231143d8805f08de139c1088243066d017e058809f112633fc02f8570832b351460d80b10cde0d640ca853f03c216c434286fd8936127c68486dd82fe048a342c40515f211122d8c7b10b6233fa337c459016118f63d885b188de079a2cfcc471a5915e620385c507e20192139cd27013e224c139809f112621541f8857193a2078405c802089cf31142fd8935042111661ae866f03c22bcc2258c090132054c29e81ab082f08ac1f2c18104a90d660048d27013e224c18b840504e7127c0108153188e2bc4136c1810d5d079e6228aff0ed62204108419582aa211429b835b15f2168c0d58d2d080903ee058866f01f6055456888450a6e048c1ad85a302fa02e207dc0090dc630241438d2681b3291410a8a1309362f42069c89b03fd030615f82b901820412058c0b10f49034653588ee8163034c02583d901b2012c60980fb12ea3064058880d1032205466986450a8a2c444ee877103861c143df80d10d0a09d450040b181f6036406981950f520f5460c89751826103c22d80b10f8a275c0e1874b0d221fd43808a71169502c622d83d50b4a11e4322871f016229c413685710df9065602580d901a603ec0f3819507ca1fb20f3c275042607f40fd8a71158a1b5c11984b30ef624fa0cac3d50096036413a821303fa01240f280d301f63064609840f08b603444eb874b0fea29c43cd8ac500822f2c11a872a81a3103c1ea864511960344387888308b103ee06985a51826147c07d8273101a206466987bf07aa103c2fd8645038629dc362870f0e461df44658a2d0e32266445181e7032a15e2139c7a901a603ec60984d107aa1ec42fd879d03861a4434987010ed6105a136c5fb0e321dfc38286930386360a058c45b0b621fd42fd80b081f703640258275042607ec69b85531a622a72069c0d90096034c139865904f618ec31e86390942283c2cf8737030a06943d4884b1806196413d863b08de25d414f8359045608d4136845b081e0f5430e87710eea1c143888729008610ec51283f50972033c17d80fa86b3205c40a87bf0c9a17f40e189dc84e7034c4ba8c1310961b746a28c17183227743eb845b0c261dc43b5873111021d4440f81d90a1e139a069c04b01a603646a28c171826012c13987b108b60f542078c130bf60d6440b87bf0386152453b8aff0e1e1c8c3be87710e0a36b21acc5fb08b6331c06d80b181620d6438c42739a8a305c0f282750426229c69b804906ca1ec4068c45b081e17ec23c88cb0e1e1c4444787250efe185c25c8719114603440cb82728faf103c22d890d0e021c1444087710c2631e43a8c4791a451cde1098b128dfb1e5c42487c08dbb305c60c880d102e206440a8cd3159e150c46146b387aa22e2357c55d1b26217a337c35d126e2c146688ca11681181e25981588b032bc4004457797ea01fa23fc09904650f8651e8784838f070c34940d9838e012c10d83e11a8a304c06c847e81a7034c42c857300421486290809f15310f860e3804b0f56274c3d7854907c21dc45ff87a90bfa116c30e88f3046a1f8c0698859135e15dc010815315e214822bbc01b094615a46b543e18f521e9422d87050e620f54207804314860f822b9c01b0946027411f8d0f001215a61ae81f48a4316540a989e909df0d7429e40d38942034c1ad859318ce11341748d93045214e225acd0f001103664e987ab01b6036469f447f9a8a274c40c8a35183a1f9c40f845b04861524287861d0ee21cc4382852117c2240a1f0c5490a1e352a1efc3f100410c9e0e189aa83c30ba46c940518e761b1c0e180510d260f7c1f087510ce213c42b4868e81b3103c22d85fb064e02c4451847f01b2078439243e7938612cc59c803487b7252c101432787aa17ec22d840f064e21f405888a30e32065c1ac869486df18a431282570abe27b21acc8a308f21c7c1ea840f10fa13440e18a890d261a44277826f0e4a1cb41b7432788f2103c22d83d50bf6262c3b8876b0eea1c1438881b511021ca45218577096e12d425c41c780960f6c6098b7107ce007c2b9846f075a1ec40e38cd70ff61fe43ed8a750bf61dc43b58705110228f445d862913621e3c3dc82570ffa08540fd89ed026d071e1ed857307ce1ec41d2846f071a2dc460985a50096071c5428359013214fc22589d1045a095c2fd8a4b17fd071e60c897516e2304c0e3880d0fc2334c40a83d5064d071e2c08243038e203c30389b0838f116c53a871f0ed6071c44085768c0f230436e45738f4a0f6c1f3804b0d0e1ec42d28c1912ea0e345b88c1307aa181c608880d0fc2334c40a83278482103c1218a750a8a15cc3b8877513ba2acc3958731036a1ca40e481d909ce2b24193866e8c0f2dc430385818b021f7a303ccf916e2306453a876b1102222413086068d0f0d6c5108a8487cf0f6c0258687095a1dec4e180e901da03bc4e882330966112c12a8013018a00d41f3468787b6169402583f10f6200840c285cd0c0f1e943d58c1912ea2dc4609860707cb14441f246078f52071e1ea845b081e11e443e8607038e072433785818b021f8a337c479081e116c1ea8a750ee21dd4382872908b22c6433786fc8c0f1a44503876b12e5)) (q (ReplayFast.packedGroup 6 0x15c08241e79832316c0cac5790c4904a660c8c45182e265469187830e5209cc3d4408d81b2017c0588cff05d2048c0ca8003011a09e413b813b022e08a422687d115f201942128404811b0654003802f01b2017c0468661016233fc36b8099190611b4178831707560e741b28389071a16e428687a90f62191409488150fde2e8c33b81d68253316c37e812903ce0924123827104de1a320cac0b101b233fc174802f00be065413c8277004205641358009066a0c34395426b813e0b845784195805e03643d4805f011a19840588cff05d2113c11f859f0dae002404c8c8308da0bc41868389070200840dc8d890b7e14342f7855f149e08d40ca897518323114278812909821ce20f3cc5b06b21eb20cac819102a1fbc32286888253306462d81290e95023622c802f81b2017c058808d084606545388401080e17140f3826b005e1b5c001827900c90656058808d00be065424d849f07be008413b8153167634dc507801506ae048c29d8c4f070e280c0044195884610142038307060600bc0aa8bf9004209dc0ca8b3b18e20f0e09189e6805f00240178d2704ee2d1a046c0d900be02c404683c30803126c24f802104ee10f21efc49f0936139c69343c3816233fc17483df0786001c0aa868702460c5c08b8c8302760b8420d43c38786154c6978008811b036402f80b1011a1002273c27700410f0e05883c319fd023624f849b08de305c6a280210b6209dc59d808d1a59100602f840109ce05544228ce90a6e0d6c13b85a28c2300d412680468b63305c6a2802104ee054c693800906ba20fc29e808d8a7e157c04688190f7e334c5bd408d982e116c2d8881f09a202322d8cb7b198d116660b84588b3f007400d809d03ea05641bd89bc880302c45a080d900be33fc0f08b0500120f7e693809f04f209dc4498020878711b41bcc0991a8e113206cc05f04ea02c410988a700c61d8c0fd8a1301b2126c2018021141e32e40cd81a1167608ac1198bb9088624e416982bf05ce1904330845881b3017c13a821303f6049405888a700c6284c36b893901b230644ba83790802190460b82bf057606e411a8bb900420d4c1e18445089e0f7c406864510310f7e32084c10e7236441ef44c1911e186c61c89d68803017c13a82130162284c453806306f207ec06c897518321b5c49c812508b2316c3308c5d057e0aec0dc8235177200843a5835307861dc4398873b07be1fbc46b81d687bf0f7c20083af0abe235427943df8bf21014286882286f3108c37185c51492008206ccd37002a0d5c0b58389108a2a7202fc0b100be00b42378b7106f2311406c8425021623dc680876f0f8e1ecc268854a86f32dc4058805f005a127c24d80d30cea1eac2cf85b10bb61734085878881a7017410a80d3142503665b88c450cea225c0c889db0efa223c22d8cf480bf017c0588b7101b231141bc846f0f620f7c60c84c10f510f7e24f849b08de1ea422d86c30f410de606c8c4516e202c41bc842300be0f7c60c87b10f4225d42a5879c81b32dc402f83790162108c06c866f18321b3c23787b10e321d2c5ff82430c2225ac3f147198ee21dac382888116aa26c44078797147a1f8a367c4230dc617141f88bd11a120484364cb75024519be4198c0907bd15e6460874a89830ccc3be888f08b61b3a20dcd3d04610de602f80b116e20de4622841b18321ea462d8719084a1f5a20dcc4516e215e4237849b093e1ec43d484c10d910de65b8805f016203644208c1918b6106c1bc87e08837090c3a587710e0a2d543d4837f08b619bc20d4841816215e46048833850e10f22e1c5c30b72067c0dd47d78f421e142e6c45b0cdd0f7e2e685c507bd1d46004806513591d2e67c86168e57320c226471992ea1c643f0854b0f7d1c664ba86fd0a960de63ef87d906f21f8a2a5c1c30486097c103888d111e1ae438a854b0c2d1bf63de87b713d62b92367cba312e51b263f08cd30d85130622d86c30fb2130401046c38bf629d43b588810c52008412b843c8af317342bc466f9b4e29d22bcc68707bd106e3c68bab0f2d0cce1998d110c510f4e202840703ce0c1c2bc437f8832106c3c640fb880a101c57c80fa83231f7c3de879304be070c0c8433393620cca1a1c34506860dfc1e9463d8d9e1f220e0c8110fda0edc407405f80be07022d8c7cf155a20322cfc7c7155a1f820e0c7b11836317461b405f983602c402f81c1084611622cecb530f5509ce3d7845b1431070602f8c1b016207044258d450c7a09ca2bcc26b0ae31134596844684e7311413941c180be30642cd8c1b0162351422c80d9038211bc3d8884b104a116c58887710ed61c144408b550bb618920e0c405080e1b8c183806317a200840a7812d045607040d6445992ea2ca45a48825106507060bc81c086b3247c2ce42738f621e743d0825f080a101c178804904e6209436486c70e7a1dfc5a6895b10290cde36187e484e7081c47a41e7880a101c16880fb84d6113202fcd45183602c402f842304e619bc00480fb0f620cdc237849b093e079c010853f0b3d0cde13984070b8a15e402d8021032a07842228531088d06565688c4d017103ee058842301f6078437e84070b8a1114223806306b1017e6a28c1b0162065422c805f001217c419b849b093e00842cf853f03c216c45e88cb8866f02c42738ad1066e) (ReplayFast.packedGroup 6 0x2094108831905e20e8c222844f02090c661e28427197609442208b7f0679084660787b1104a212c4ba8c191826084418c844f05e204162658613042a1dc40fd873b024a041218cc23f0dae016442589750422113c22084cb0c2608543b88cb90e620b4c16a87ab12ce1eba108c825088a0d2436788670f5900ee017821104e209f401d8719035606062ae81810eb20c1e298841a84fb09c436b823f01322ebc13e83e504022b440044271802a119c0b54211805e303c609821104ae2f4466d835b08ce1a9c3ac8ca90abe14fc3794211805e016436b80990422336c1ad84670d4e2ebc1f28cae842300840a98b3b0456283c34441e7981e304c01781e708de122c24784b5004217ec108826f10960c1a137c2871676054c50788b1040607ec10a876883cf303c609826f03ce306442588250ae620d43b88825109616742d88d9d0fdd09be017838304e20c6418d826f15e509c613882b100761c6417781530aba05fc0c0875718a21602138c23f0d1a09c405c89af13da09bc5078676870700bc02c80b908d21a9c0a6826f17a20e0c11f83e5040209f4645426f8d4e05342348467089e09bc1ad838307ca14ea37ecbb1138214e222ac84b1832303c62286fd08aa206237ecc4504e61bf2124c50d049214fc654884a849304e40e1824904120f2618b87b084bb109c372825c836f0f2425f8bb9036e2e4400b43018242005c2638bc900120c04010470989820d9448883168493304c3c187b1062e17ec16f8d1508261c2402083d5049235323c1c7b109970d9418b84cb12d1067654d819d05391d463d8872b99861eaa158c46706ae341c54d89550539091e57382b11a0506b626c852880770a74247809d035a091c01d4719988e32a414e86a7091e05aa37ec26b0efa223c4b9896912a62eca36cc7b11096209436c46f38f621b662fd86270efa223c4db82430d9f33143f04301878a0c0419a8cba8d871f6c3da878b0d7b0f54553468d891e04a2344c23f003e09f40048677989e11fe090845988fe0802199c9750f461eac0eb872d10f20e443d242db8666206440087f505b62072199cc1319221e8c17187a50666342c22c877e8b4716c43d0877f0c8e189c3d28d110b462d5a33ac5fb0c5223044db466f8f460ccc2d8877e8c232b1411945bf91f225ca2d8c73103ad13de3f787e90fb22cf43f884f70c8e20b439c45af968e00222d1c5451a4115e62b482430ae71f843ed8b570fb115a62ac864717e21f822acc5fb160113e60dd817102f208aa0bbc3c7139a131435383b302ed13be3538838833b06742e044c190021f14488879a897b21540a781491072002222cc71108b106de0db82bc8663085c0808330896b20644008a3518fa1fd440f886915be2562108c139181e304c10883650bf61dfc3be83d5111e070c34984d10fc21c6c40b4459902a10443f843079a461dfc3be873b111e0c1a200c36507aa25d442584010fde070c6ca4401904a212c6ce43df8a3a1b921e9c44f08ce1a9c5dc838304f209dc010826f84ae304c6548d770a7e157c329826f0c8617ec53243838d4e35244d7827086cb34fc3fd42b390aa2bcc0048155005e304c69b8ce90ab226bc1c1853f0abe08d4159826f08560c5c1b28771136e367468a43658d760d660e18b0e862f1e5406d8798861b09e427340b990aa111466d816b04e2008436c80b902fa2b42183c17318e50b86353816a84fb0d7457986a7076632ba139cc231a2109c6004835d15e6119c17787590eae360418d426f903220045ab87f484d720943134247995205341d9823083cf20645a98c6e835b027422341398f8a331c3df41298162027411f84b48163006c00e856880b3027414484b30d4e324a017c0b1005e12740168a4d00b2030432a86bd195a18ea02fc27b0c75016624e8059025217a46a8863b051a0a2c439805f097904a600e8857051e15cc5d040c1803a0fc202fc3a70e5500be058805f005e00b424d849f027204a46d78021187a108c069827d03fa07ec201819b00160d0c2f380c0827302c4017802d093e126c02f813902531bcc330821301a604a209cc0b1005e00b424f849b08de017c6d780211a8a11640d6813908321dbc3f78d9b0fe506b613e876303f632e40d081a909dd04e66a28c170ede116c09c8d71128230ea09ccc450ed61dd44408729128a12dc653881e8253008406cc1b904fa0302046c01300221572019c1a90a7900be02f80b101b200bc0468423006611bc24d849f02521984538851b001604e43a88021029e09dc0dc822b1772092c1e1891c8273127c24d8005013e00842d7841b08061842094c7a91832311460b884b08b61ec468b8b10806702c40468423005e306406c8c4500be0f4c202840714e2016c1788307060600cc0108c1712ea212c0048277029e08ac11a824b0246313c09287b10c2a20943b8873b020b13e43d5408d805e036402f80b1001a0234237849b093e04a433087a904d604e41238005181209dc0dc81e7035a064c2f685ef149e0afc5dc824d044e04141aa804500fe112c2018bfa83cf31142af81a5045608d455f81e6848f0c5c123800884d71ea40948c45004209dc0dc814f045608d4125812313ce064c2868abf1832316c3a587710ed61cc44408c2105c634e2123c661013e008420d82770372093411981a5032617b42f78409057e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e746ad80b905c6097c6318626848f007c00e833508890866098890b053207ec1d3875a83cf21542c78af31aad06de016823f07e2079c28c81b703c227440f1822b0042075c0a78ad6836f00b40f385190dae02641f8823f036e00840eb84bd060a0024115820116cd079e1f8802d048e07844e881e70456212c01081a1034a0864282424787e21b5c04c823f005a06dc222884b004212f411582010dfe002416881d7043317bc57682119a32037a0f3c02d03c704a453c802083af141c28181a90b4106de11f802d02522bcc004818b93da1644010416d8b422a3209cc8dd0f5e04e40a8c5630f6104e63f882e316ba2212097c505025e045468f8020825b142c4f281151a3d037e06f812b8f5a1ec407dc5630f5d037e3d087a90f5a267c60d87b10f5e180c3d280b707aa22f4534877e81731f8c2698336816f1ef43db87c109a60efa059c8850fe1012e2838a0f0a0500ee1d383a30a0500be28283ab0a0d00b6017803b091a00b41ec803b005e12340168a7b051e195c31b8873051a293402584271a8221641e28593074e13142ab844d089e1a9c1148225037e060c08c811f000e0bb419e850d0f42016612180590c9e1eba025c03b005e123432b86370abe00b453d828b04ae29343c088590096164c1d383a10856212c22284cd0ae6113c07986530c9e23cc3bb867d125a2f4a057c64f0ee226ea02cc84b12ea257c30e404b8516123431b855f051e21642c983a70742212c2ab80b70ae6113c35386530486193c47987710eee1aec33e8767089a095c1148225054206bc0c1811912522f9c0f1403b805e00ec0258489005900ee017803b0912107c2a384070172016433180af0b8a28e46a0802104ee02ca057c489080e02e43428af908ce1a9c5dc8151045609d413b80fb004204041ce84cc80b300bc01d8489083e101c02c80af0a36037a057c03b005e107c24480590b8a101c05c8021015e3114607812b04ae2a6c36c827105c232a43ac801107ca0c1a095c139181e1224622827d183225d43d8854b0d9d02e604e80eb0dad02be371806317a23424090847f0455016601d802f0912151c178841f0d0a2be4227846708d21a9c2268151013a016405c86fd183202bc082c2430f4102e6226809d08aa350c13e4059805e00ec244854715f2113404e841f0d0a1a9c0a88469089e0bc4522810300b2197c37e84cd18320f1c0108287045608d4057c7b111ae25d42df87710e621cec0eb87ef02ee176c2784059805e00ec244854715f2113404e841f0d0a1a9c0a8844f080e303c02c8bd110e607e46008755022e30644ba884b0232235c4af861280b3303c244854715f2107c34286a702a2113c115827d046a306442586190ee21cc446b8268807700bc01d866300b202bc237848b091e02e4213818b027200840db825d0bde293c11a8bb908ce133c08087088173139c0828021087a02e2082c139096a00841ef8365062e244411a822b02a602e2057c03b00b200bc33180af084e28e46a080b304f209dc01083c50556131426685f9089e1a9c080824881672ee436b823f016608ac04e80990b36155c18040af807600bc05780b90d0e0b842aa80b30afe09e401040b991ae1ec46958332816709c469b40af8076016446b8c13005e04e43d885fb08020f4c0578279056502be1e980b880b300bc33182750426229c0fd80af16de084c13a802f0cc6079c02c8101085235045dc82ba815f06840cd8233057e04045624059842609d401781e70dca1b6c28e403b805e00ec32f80590916123c05780b3084e146c1e685f91452067410c8079056a34ec35340b3815e00bc02c846f0076304c5b788d70f6232442fd866f087a15fc12b853f138219d411a8b90815f00bc02c848b0076197c05784270a360f342fc8bbf145102be017805908de00ec2188b6f11ae20cc1438975015e206440087f5103a104430780b30e1d02be46b8c191922235c60980af0b621dfc6958624815f2a0c3f740598076304c0178105183204ac02c88d70f621e8c3d085b10b46090c49682db0c4602ba02cc02f007604ac0828059025a095c108844f02da1ec2108c3c7003e197c2228b7f074e2f1a0b6c8d7182605b40bb85b10ee229d445a897282ef2cf43f7416d8af215a42a282430fc504b63d8802f007604ac02c801f09f205b40fe81050dae3064096416d8cbe17bc2f88176825b235c562821503f604940b6412b8a3604aa02cc02f00b20084143823f0dae00ec32f831b0422079c66a8ac50be2133426482030796110409682ef185d084646b8105005e0164010828712ea085452488f103f6012409282111032200451a8c7d156a1fd2108c8d7183205b627b88d712ea304c2d8877103ae1cb443c82110fc22054323816c842322a427982f71885079e36b8181958a07f2082c03b182600bc34382e1029a1554657883f0afe14dc128831d0abe25f43d88021013a04a4223823104ae113c11a85688077304c017803b08de04144258c19181e1ec4691877d111e20d43674105891e122c010826f02a60414158871915360602082c22b0466026421f844307ca091a01dcc13007630644ba81050272070c0f38a35103e362c3f341e792ea30646078c1306ca0f5434982730efe09aa082c03b181e304c08282570db10416017803b109625d460c859b03ce303c60986d70f62) (q (ReplayFast.packedGroup 6 0x80c08f8bc8840701942ab802d0a0a067c3538149089e172c01685050abe08d409c820303f608545cb41e3829230640cd81331096155c08f88dd03062f2411a8c0f032304e430b87710e6233ec17187f50fe6158c3f8418b933e2e9c0bf8a3518fa25943fa417f8c462ac209ccc0f133e3064094c155174e1e945c087a28163019401680b10272146409482e10bce17b45d280e100421bfc0bf8a7882ab1ec42fd86270efa1ebc4478549136d04a6094818a827302c40aa8065005a0b84008813904ae09ac1448279013a303c2238231089e08d4423817d0abe045c2808547133e064209cc12903c605fc37f40b1805a04e428c806504e20b841e880b1054e21546a48021076629e2058c2e10022006c058868d00122d1c07080470bce10ac266413980ca00b413882e100220abc00d80b10d1a00245a380eb04f2011c5578138855f09ac11f82a780120d7401085910eb104e6016806504e20b840088139133e303c0a680b10d1a002451182571a92113c11a88470abe06462ac87b0827304e413581e307ca2eba09cc2890d19030604f819110a9019601680c10a2e01941588003000e23a409c801d0b0a231c01788cd0a0604c408a8bc1001a0a7403486610b820abc15482a70bf208c4432842e8567004c4e742b1805a030428b81390b0a00ec281844d061e317a09cc0c100ca00b428b813884930ba4236815901922bc20f7c35b0565030603282b704ea07bc060802d06ee092415c85190bda0ac41d18405043333e410c42b1805a0ac427f84fd075d0ae65a08377005a00ec222844d089e09f410c8313190508664258c19182e2ca410c8612856f07bc060801f003a0194016829d026209cc15842b38b1e21ba158c445089a0ba41148abc84e70e9c1d1890a83df030400f8065005a07bc13a827305430e9c1d18a8c84e70304226809f048d0926124802c83df00b403280c1003e007414e8249048e027c42a82e913a207ba124c9c906b6078422241919ad2251a060c065061a03040c88007005a0fc437f8123002a0ba44834191818200b41f880210dfe1b7453c413984d609e41f840c180ca0c3401680c10a3209cc5948557109601940db8c19001a305c08f82a1013a026404f82250062008444d810700120a1c65a850b0bda17bc41c82f117b6020c2278a09133e064409c8248854300b40328273036e1134223837b05d227441b081ef05a205ac0b6427380ca09cc04f822900122bcc0f0883e84e70194226844706f60d740f0846d188e031c2d740c180ca00b4060826b8096226c4398504836f06ac2d0416b834e142a032c02d00ca145c0db88c702d506de032823f005a145c0db801d003e1614017803b119a140c187839d001204544da8233013209ac3308bb91ada16e2135c51709f20f944cb41b7805a145c0b5c16b04d6198411f802d0a2e06dc00481e705d2167c0258021060a06e42c3819282d700b428b816b04d723a40108201813a1b5a0b5c23f005a145c0db800903ce05ac16881f5089a161c04c850508da066c1c483810b79079e2228447013a012c1688008836f08fc0f18379138105ae174802d0a2e141c2818587141e056404e80df93a208ba032c02d01be08fc0b581b7003a0c4c202840b084a019410981fb0bda04c45a08d810a0506de01680df03ce1b5c04e80210dfe053c0db822a8167203c059881a83cf00b40b5823f03ce08fc01681e303c21114579852d1aad05ae01680df047e05ac1748201003a007c1358247054200bc28c81bd04e60adc56582170557179c15c42a1800e237c4da8bb9070209cc13ec309068109ce60c8c1704d22ca2123c02d00122d04108c30f105508060b5802d047e305c1088c190402001c123851916520c54134812d045606942d04247805a0ba409783c30b410806108802d047e05ac425844f182e00241008519165208644b442019096305c0eb82f1060a28245948201043225aa108c16b005a07840f1416b81be00b442a816b048e0024108844484df203c3fe8cf9193e1f02134c84b046a1d2c10cc76b1396220417187e90fda1fcc56787f08423007c1d383530746242c5dc8aab0a1506de125812282d7037c42a802d088a111c04e816b004206dc00483610dfe00540914201901e2acc3fe41b7897a20e4125822a82d7037c42a8af3065e05aa06fc02d01be06dc11f81e11682084400e8313139210142058201084a01942f68908842300b406f823f168206dc0f081e304020fc44e88b4284030ba40048bdb05a60dec2368ad5059e05620dbc855088a111c0db8313048e0e9c641890b001106de42a8447013202740db8021097a08ac10086ff03cf2f6c20285ed03ad06de2238099013a111442a8af306ae00245d782010dfd037e0db801f003a00b406f8519061223341d081e7047e084400388df068108465a0876c83cf06dc01680df0a3200ec22240df836e007c01680df04d60ba44e8884b0456056408a802f0bde07ec10840df836e08fc01681e7048e1114134884b00120e8c2eb821901bd09ae0f089c884d300b40db81e71652306c2ab884b1832091c1758855001209a45e083a30716112404c8017029608ac11a82010e96346c3b581311102272c4cf8ab105c631ea134cc1b10963064016821911ba267c3ce81c317fe1dc44e587310d26134c270825189d61fc2124c84b11ba) (ReplayFast.packedGroup 6 0x343c4e882b312090466016802f00ca145c08981190af605344f180990272123c0ae413984d604e40104119805a00bc0328a7f0a2e044c135811900120084094c0b11161046628b811304d60014010814b0b0e02c4088865f0b76156c20b411387520eb428140c18ffe30ac1fa406580ca00bc237802d0252056428685190bde030424f809d01de2d446878118818300b401780650252056428c850d000e11bc01086ff029e05f4626811304560c545e884890182314c594415982b2006c04e80ef1a1e1684097415984d6008437f814f02fa11640ba4129805a0194017812902f605b40be8021013a0564004835d0d56078429a80a109f61d5a0b6c17b025200bc2ab80a114fe00b428c800d00ca00bc256802102da0ffc5ed8403013e00d42f7856f08360314040804682db05b4016417b805a0194017817b180a05f653c859102a614f4221826d083505ee017848f091200b409485190a1a0194237802102f613fc08c85ef050e07ea08cc99f0183306460780c1109620d43f38119156105ee094802d0aae02840b6c065005e0b3c0b588b118b208ca0b5c1b702d5052e2568bdb009504a60948065005e00b40a5816d095a012c1358d2717b505b60a58129005e02740aec0ef02b200241ae86ab13a208b20acc0ed01de0f9a0aac4ad1462012a0a5c12900ca00bc01681d70296006c3bd80b104d622c45ed414b80ca00bc010809d01de05263038232825300b4032802f091e09ac6028129027316440a9853d1162351a094c02d00ca00bc247826b0096122401080b111620024182812915da21744804129983200bc2448c0f08de267c0608c9718c104460cf819b0a0903063b8876b0e622204558881f103a0edc3fa40b1834206942824065805a00bc1d683a90a06146424d8d1d071a007c00e806503de04c414e811080cb00b401783a9075a140c1d2848b003e007403289c90eb207841c389d904220022032c48b003e00742ab80a1042200244ec82e913a20564578402f80ca00b4058802f0a2e197c2c283c7007617042dc817b01810466425877d18c6223c17181730fb104462188125022a26d4119809911ba08d4607884b1832267c30a876b11021dc4363873104aa057408c8111025205fc0be41298c2a1dcc3a387710e6206442328463141633ea088c6150ed622040c581108233237408c4111933e04a2017c0b100ca00bc101802d005e1464006850d0272019405881f5029205544258c19003a113c23386a71772052c115827506621ebc3d8864300e3184c1128770805f019409c8663005a02c40fa814902aa155c4258007183200bc01d86e5024a04c40888115088a113c23386a711be2ee426381e70306095c46e82a90bf21034261807102da157c28182f1044a1dc4309864305be18843e181f10f310896398870519f60b8c3f4843b0f1901c640087c500e21e6a0b6c99f14ca190c16f87c300e21e6209cc0b100ca04e40b68203888a0e6c5bf416d816200b409c85190a1a01940a4816c827300b403280b103ea05540038149003e0074017803b024a04c4222829d089e237c4da81e7046a04e20fac3130a8d04e646e8c0f109630644cf81390c261dc43b587310d8e22040c5811883cf0f1413e4155805a01940588149003e05540f3855701420844004809f047e113413a82a083cf00b401d8445089a119c04f8009061e0b4c28183a105de078e37284271785055601680b100ca05240aa855701420844004802d0a32143442a816d889e212c6078c190c261dc4398845c82ab0194607802d0162052460c838d003e00bc01d8445089a113c23386a7010a027c00481e305860c3c16985030abe0e840b681bf026a212c2ab82ef023e184c0c18427068a1dc43bb8229177e07f43d08049048605520b6c5030abe02146078c19046a08941778427068a002c09a82150c2e07f43b88777009205564fd87b102aa302c2ac41558f4233041318c0b04c206d4414414986b6163c6be80c18d4e1112058c065005a02c428b81550182001c4748021013a15c2060c065005a02c40aa80c1001213bc0f3814903ea0b440b641498a2e006c0a4826b045505b60f3802d0162145c281804b0a0e161c04e816d0459079e01680b10a2e01940aa80c103ce0024277865f02f20ecc2dd8587004207d404e82d10dae141c0b6c289026905562bd82e1029b05342aa8536825b001c001801b04f2168409641138222044c0b6850a8233055408c817d9a9e33ea0bac111022614140b6c1b7045504663d685630f3a29743f240b182da001c03280b1183200b44258571013a008437f811902ea143428c85e70bde048c00a817d07a2293c5bf8c0f089e184c3b8873115de09420bac0070ae20274010814f0dfe09ac364416d80ca02c401685570182047c00481e302ea13bc00a8bc90496008404e856702d9078e5ed854682eb05d40f1416d8182002408f8557089a111c16886a702da052465a822e82eb05d40168519001a01942f385ed0bde2e941388203006215dc66a42038dae106c101427184e20a9c36b419182aa057c690881c82eb00b428c806505660f4411a8c0f0162212c2868c190bce17b42f78b7f174a113c3538175032209c411982a795da216a138c2870407038401041e38162019401681d701822f6c00481e705a20c1422786a703ea006c13581e30aae))) (q (q (ReplayFast.packedGroup 6 0x33944ce821105e2295c38787111106223c392856b01ed08463ea804b0d3e143428c87c905c621b44904201805a165425184a1093a069c0d1826b164614f428c8b6081ef1f3c3ea8ce501ee2c6423d84b703ae0eec100854d1aa507be0f7802d0cb20e620a6c59911ce05320f7c1ef0b1600b443b82038a2e2dda100c45b01ee11ec34582450d0107be0f787ae83e317943e141ef8f5a0194016849d0e82166423781ef0a321e7c1a7897f0f421e743d2860b07aa134c12c82070bca246c2ec82f10d9a231428441ef8f46212c3cf83b70cf21dcc58641db83b611320f3c5490f5d076e1d182d10ae1075e1b8836b096d06de18282d28297127400f831302d628dc0a541af8c7e05ac135419f93be223c3a18c6102be263a0cac88f15d506461088020831709643cf4183973e0d842b880130a5d05fe3ce8af50f3d05f657587730eee254433e817d0fbe05fc3ec417d8f5205f40bfc3bd0a2a16aa0bec7b70f1a076c3e4417b803618fc0738571089a001c1688a8c82eb2374575877312a21d1c0af8a0c82db22bc2d5416b8b2e135a097c12f0fc905762c1886282ab05543a7888f11e5056e1488bba82b3056c2e5414b829614ca0aac8dd029f16ac45787a882970cd4139800882731cc4481412f8f321f0c40887ff0faa09fc0ed41298aea1e7a06fc80d0ca21f82060c7af0f5a02862b087aa813f128444f409d80e2008204cc28107c501c632c84a315b501a62c78d7680cb00bc03284a3051e0802032c02f00ca19544c48d6680cb00bc0168071013a01a414580a10132001404f8139045a1284010852100c90286145813110862c4c28285f50c710266017807100d20a2c0168099029612840108b650bea2eea04cc07100d200bc01680a1094200842cc834e80e300bc016865904f629345dd884c80d300bc0168071094201a4010828d1a1901a60178071094200b404c806900420a340944099804221642cc812e80f70a345dd4069813a00bc038849d029e01a4250846f005a00842cc828d0a420024281863905a202c4006809900f6055204cc0df089501ee04c8031018223b403d415591ba212c4e98a610f5a17f45ff87710e6208941db8c26829f00bc03884a1005a00840a6c59900120c142814071813a00bc016811f027201c401085e7113d052e04e8139005a00bc08f8247004105262698540827300b4017811f0006027c42a8021089a0d6c1a98248823f0a345ca41198bfa041e4b287a280e30284010802d005e165c281831300d223340f7803b00e2227a03dc5f700f5030604c8031020e01f2038c8dd1096003432085e90bd61114618844f0f5a17f403840a1805e00b400480a104d62e5401040a18b2e0c3c281409d805e29ec016848d0cae019e44f885880cb0acc4e88c6c805f00bc050802d00ce145c03280ef013a006c08f80c10af6343c54740c1805a019403380a1003600bc247849f013a03bc28b811f0182267c089846f1832046409789c30466157c11a81150a0e0c5453884c1032a19143fc87bd12221e4a08cc01b0291030628b8007026a14142bd8148814300b401780670a2e044c05088e900410286032802d00ce145c330802f0226012c05084ad062209ac0aa8129001102860898c050b0e06e446d891d097e0af2033c02f00ce03bc04e806501c6006c05084b30bce17bc6c640a1805e019c24f8065023e267c050848f003a11bc08c813905e20c5416886ab089e0ba46c985350abe030209cc02f00ce019408f80ef013a0284687802d00362c5a08cc02f00ce127c032811f133e03bc04e80a11a1e00b42478c1701da11bc08c8009006a270c69b84b3006e08d41ab86af0d5614d422788df0702157c1a082f1025a200460e86b2825b17ec49a8624823f084c5a840c19412305c08f85fb0c4a1dfc3be8711111e02cc060411f9002204c40f87f50a92105208cc0a106ba00bc033802d00ca03bc355809d00360c1428382d3070a2ee42b38aaa816715244b440a1805e019c077849f00ca00b4050801b003a1684003812d14c604ba050c02f14fe019e033802f005a05f405081ef00410286016802f00ca019c050817d004205f468e83a5075a27246be81350a7a1d7c35782750426089c15540a1822605f40104067805a046428c8065005e019c2f385ef0142122c24d82188143008437f8c4d149d019e01681190aae0284425851918320194017846f00ce305c594811f0012027c09c849b0042052c13b841b179a0bc44588235027a1d2c3b887730ed6272c3778747110202cc0a685c70bbe3414294414d921e36820a5c16b029504e65948c17183212b43bd82691a3a2f2c09a411f800a0844010813917b612b2033c02d0232047c2ab851900ca00bc244848b004209dc5e4806700120c540a5c2cf1161019e3538065005a00bc24580210232155c0508005027213fc168844b0132005c1c584bf00ca00b4017848b004209dc33184890232212c28c800d0a1a11bc03385ef0662267c3d78a4f057e08d40d784c10c861de45d6413984ee0b3c169844306aa26f208cc02d005e044c13580210162046436486fe823300b4017811304d6008405888b10096052c5ed822b005a02c4458802f00ca1b943b48c1908de08d4480899f0982307c3218c610ed6271c3d64065805e00b403285170226046400388e90042123c04e80ef1386) (ReplayFast.packedGroup 6 0x74630281d10c4907ae37089ee83c32e7428341db8efe18b2081c4c5099a030c08141bb879e00540dd41bf846a04b20a0c141043d06be16688e2833f20c408c83e8832b120452b4191946a002405a418588ae1e9a0bfc257045605f20afc3151782007c0af417d946623f465f417b8eca1fda0bac2e30cd505ae3dd825f0fb9057e2c28bc682b31e3c3fc89250fb5055608888da8297125420f8406829312cc59c822c8267268c65f8626825f010420e83ec82330dfc3f6841d0f2503c650a81ff03fa1254248889a8067055c01940e781da032e2548009095902e605a8b4507d502d61eb83d50fed027e1b28800813b0e841d684cc80e3015c5ea403591fe230467a4009801212340168657013e18dc6bc8009091a00b40ae809d016a1e046348a7b00ca195c038829516be02e431b855f13be212c065802310361f943e182390396134c01a869306921dc461f844f0c35032e0048065091a00b45af815d013a02d43c08c6914f6195c038894d017218dc2af89df0c9e1f8c3ed87b50bca072c26986930e8a36d40af40b98faa193c3e340b5813a002424686570c6e00b404f8d7901690276004848d0cae00b404f8071013902de3da878b039608fa05ac00900ca12340168b5f016a29ec32b8071129a027c2b881db000e2c5a05ac00900ca123401680b516be277c0ae87810a1a146442580b70046206c61587c30fe6134c64a40b7801200b4032848d0cae29ec038894d001200b45af8065091a057432b86370abe277c22684470692113c57e87730e8e26843d640b580ca1e7a04dc5550eba16ea04bc28b0c7501c62cc863680130024320802d013e01a401084a300e205744e940698c820e645dd859913a6080c431403598561f5440d860b09a61a4c3a28526804707c43ff4009804600b4004858d0c6e19645f5815d00ca04cc034894d10e200d42238407012e17cc282403580ca04cc011802d00122fac2c686370cb20574034894d006a14642828447012f0ba40f081570a6d01a610c835b139235b40344035804600b4004858d0c6e01945f589a7006a0c542f38502806b0194016809f0cb205aa004c02d004600d40048229012e089c0168023006a002404b85830abe294c038806501e200b401180350012025c2c1884b14a6157c05b82290c7601c403289df029202e40658259039602140ed844d10fe10141a4804900b610342f9819f0a0e1b1409281f303d61724105878d12ca1e62004c02d013600d401180090c7618dc2c180e7191e0ddc0ed8340813733e403280350046002431d80e7089a0d2401686370b06212c149855f016e277c504825503960922004c1190c62002432a803500ca00b40118b4106ee026c00e80b503062df42b840b5860a0d0204dc65500460ddc5a08009006a01c400e8065005a02d42b880851096026c425817e816b146418285e90679026e4ef87df0fc61f1c2698184801304643188655006a01c400e8065005a04cc0118b41016a04bc22784470d56002404ac2d1062900262ab80e50136025414c824f00120b4c6c78159002d04be01a80710abe212c05c81550f5d02d608c855f0caa00d40388065004602d4078c44f19ca111c04280cb829602e205ac655109604642af80b70c62282401a80710196007403289df005a13b4011812f04aa02e4123814b010a076c22684470692067c362857106aa072c12c846d0a0e030c09280f1009207cc2f289f30ffe1fa428a80b4816f02dc3e1414b909606bc4258af503dd04be01181190abe1954425803500e201942f985f5001a052c1a4844d173e0374040817d025d052e4258174823300d401180978c7e0a4c00e817b005900d6032802d0266025c32c80350296008204bc02d0266008c44f8020806b094401681330c6200d402ac519119900d6032813304a2196414a8655005a008c5a08191006a113c222809704e621ea01ac02d0266008c5a081910caa0ddc504806504a2196414a863104ae0984485809700420ebc0048353088211b40638035009201546168339032a0f5434e81191581025e2ab8065088e1114010800906a6025c00b824f02b306fc0ac426180ca277c32a8a0904aa008c425825104ae076c0428be284ab30a43ea89650f910946016813300462c7431f42478f7a072c12342499412052412382490f5a182c26985270e8a1c1434989170fd217943db42498ba60f5461583bf0fd1091e50487f90f7a203c41883d50bca182c2698320847f1f6c3f185e510a6134c3a6422f8d520fea0a5c01d029503de3ef80f70fc908a607580e703b621fa113cbd9178a21fc14c8b9917b505263e787d30faa05243e44225822a04d210ccbdd17d5080617d8200842316b42d5836d0361080623b8a5683df328c05b4133805a008c0328132835f2bd43e141858f6a072c3ed814d8bca2772099c01b0b322e5431b82910506179c0d740f7910a1f62011c84f093a07bc07b8741004503de0168201158e165409985e70a09008e24e87a508de127425084a3030a07bc290802d040221dc563865901ee18041ea80230fbe1f943da845b0bca072c0a682f114ae29dc387414d809614645c087d880471ebc1ea802d030a1ea422d88950ee21dd438287110e522c6423d8887096e12e416a87a307620ed41a080f90a320bc40a68a5707ee008c2f2869a81ef1f3c3ea87c70f96)) (q (ReplayFast.packedGroup 6 0xe6c6398c031a2606a412283e70ffe205c606881b10121e643e184d900710f9e20682b70f4a0e8c38880ae87371ce439f888f0d520e8c36187f70ffa1ffc15cc4570557193c4a441a99a2606a439c873f111e1be43a186a90746088c3fb87fd0ffe0aac22b8438835331cc3d781a9056f2fcc22b85130fee24ac40341a99a26193c30b87710e220e8c3d2407b883e109c215840d0cae0e6c0b083e700ce18e403d863b17420b9424b81a9034a104431d846f0c3e06441d1870f11061aa4004840105720adc21d845702f6201c1fe87ea882318445d444018012205c40a879517e610ec3808705116e1dc41d1893b0e6e1f821f3c1610736187c20f8191084e10ac20680090f3e0f9c1f183c38f5617842008d13038a10443f8878d09b2115c0208691078510462f0840108220bdc59f87ac8803344c3f581c5080210462d2859c88032014592880686a70d4c3d343f188ae0fc21f9c4270f450fb63f8879715021f02117c5e50bb208bc36682f109b50f8e32b83e287cf195c1f383ed07c6205a1f8c2e30a8a2fb439988aa87db109c00488090736107c276884b08ae194a1f3c39b0f5a0f9c3d5865711210f9e0b085e109b21e7c0b0842b0c3e107c0c880090f0a061437a894e80f7195c4c4807a87c72eec03dc2e50c75019e32b806700f60b921eec79f181600621e5c45307ba0abc291893c87732ba430b435d8caa26241ae89788027004c1e5838507710f7e2f581fc87b32a4c4c341f983f2142a1cfc3dd08a626e41fa41cd8a2e19540ad858302ba22442dc8293073e008201cc41308ae01344c8822f0e1e07344418038814700240328c3680af0c4418980568007028c07280028147339c07280a287a715ec1e8c0d70136055a131c48504c618a2150c2a111390f3e1e6866502aa073c466425996b62b1c140825884db084c13642eb874a0baa17dc419170509c6138839a84cb195c10982fb050235840d481fa81df085414c842500ba284c0168409142a0ea407784aa8283072c338866d0d1e09940a043c38e020faa028c5e300a102a62e880a8806b1dbc01a43bf8bf61d2a1d1c3f3074506be00381ae832b17740ca4201881e080208ec50f02390eee2078ab2808b17745694005800a0112051c0050145000e00180a287670a4c44d43af88ae1f721d5c7f710021e3c02081b2874f0354413432f865e18ea1d1cc03044633641fc8869009a1e32138cb33052609c21cec65707360a3c14682708737195c31d86390b2a0b921ccc4810f72097c3ed438b8042163c46640f180ba03c2158c45305610e0e10b8659050207ec31d863910c20eb4507438196260a2c32b863b0c72126424b8a0e8047008c0e387c286ff10b428c85f8853308542128a1510420dfc3b1829886ff10944108313142a03bc069429997b6100c14c431781de09aa0c1c317113900be004802f0be2060c203437d84921eda1bdc9a50f390de6188850286ef00243d8406780ce18ea09dc1a702750dc62e385df0f6e2c1c3e1403f968a00fc4a9436d86fe23bc12883e886d7007407e849517490da60708ba486cb10743d143618f0a0d7e10687a086bb12945c5435b8ec233ca1abc92f15490d563ef88ef0f150cde19b880e86a70ca43c2433988a2266c16583b70f190cde3cb899b100d0cd63ca880517be203212ccac70b1a258407780cb04b227841d4890a8667071434b412f8f0a0b8c097432f83fa07ec3b48003026d0c664ba83190e290c7626987ac8637134c3f18a670f2d02de05b87c686331f343e9860d100d09864bf82610f55066e0d4819b0b750c5e211851905430c2c52983ad05410c5632c8b08861f0e64450898105850b0608086650581036600d80d8861b15143d6430785d218e2180c1b917dd0bee469865d16f107860f0850285df2cc4599897a8317062c3ce42eb81de032a172c49705c90ba61d680ca85cb1264010422f845e1a5a12ac01d04a90b86401864510150b7e29b853d06fa0d7a16dc3f507f611c43b24287850e2a7a16cc5cf0ba60f5c4018809160e1faa0ecc7310e0a1a4c27481d907dd0b2e4c287f28587228431d8bbb13050af639384b6856f1e443c38795056e1e5a15cc8090f86205c40d82b78386178c54a42b18c8a11d45bd41498062052205cc705141202e20d9cb93007f22b4551403987ae107455183e9036600fc01c82d8855f114c53789b28557150c4ea84350c350aa618882a7880a1244150c4090406101213fc279045509f622b8bec8443154c1e585b8843f109402e8409142e101a0e7c5870b0a00820b2c0090fed043e2ff86d50e3a1dc4110821f086e186c08782cb06d205944ff41bd89a613443cb8b5f0f2905c60b881bc815b065c05640a9839a073c338834d0151065e31281970c5109de28b801884e7197432b82e504e3008424b8b2e84db198c2fc42698ee22a92130c4d10d2509663588639075a18ea12ac01f05390946171878c849f27c41a14249876e1f02123c65905ca2cc456e8020847f19342a489b284531824523422788ae0c8210cc4270a361ad20ddc0c908d5064e0c981bb178d015e02d8057170d07be3ec864109621e340f780090fd6309c4cd85ff115a262a030c1550222161c0304203880603b402541f3884607c61858519080a044c02580ed081107be3fa87d909621e3431e802f0fd60f5c22884750e05) (ReplayFast.packedGroup 6 0x1fc06d8796821f1ebc6898453021e25243b887051335043e3f18953041a1dd43bb87290cfa157c12180f917a60a9412b85a90c7e11bc25d410d88a20b2a07dc0fb0f5902863d780a1004605443d640a18f5a028468987af0f52036e61987a281431ebc3d68519014102fe1d2853c815f15ec29b407b981e008c4e9406180c2064a037c07f017e23b2028c6370c720a344c3404d81b61eaa015c7b10047014403d802b0cae008c2c185990b2e0f8c172810d0041008e03d8009027e01bc17286350b2a162c0d28d1312ea0c3402c80af1a26187c249819100a21cc434981c503861e7c026837d004501be30f8493032204fc028807b0abe00ac32b863b035601bc08680210b2602741d08d1312ea0c3407984c5089e194c087857300be234c3cf897f12e1043e12b871b0c9e1dc43bb893d0e6219f40e281c317a61e7c0e9828b12061efa086c01d06d101be03d81ab0056195c2c488bf00de00846898975061a0384149828f099225fc4e2844f150d0146086807b00a20b942ca859912ea344c0d2858b0c6a11bc24980090c3e04fc0c8884b00b2043c3b8876b0d261b9c0e281c30f3e013411987bb010a115c049410f8c360ebc22b871b1011043603d805105ca16542cc89751a2606942c586350926002430f8265027e0644425805900ce02be3b881850c35019e68c869280b308d411e822b0f3d014603d80510cae00ac004863b0cba23940d58021078a02742628b8d01fe002c2358385067d0146249807b0056195c004810d0356043c033839d05160a3c09f8d1310e600841e28589013a131422780c30f5e11ac1c2833d0a1a1e943d0830d12ea1c6c02c80af0c9e1dcc3d5879d02360624028410f80f604340d584930056195c087815b0b06165c01080e10992113c590884b0f3e271468981c50c3e124c0c8861b0ee20c74349415b821e344c3cf81c50c3e124c0c8807b021a06ac0158657027e25d418689c50d221dac30d844f0992131407084f4821f187c249819100f604340d5802b0cae00241388b5f0afa0a5460180e10ec2132422789c50f5e09842a4896e821b195c31d40b78356329203dc65702b61e7c004861f00f6043405b8493027e18e431b8191047a1d8412b846f05ca0584268880517e60984087416180121d843cf823d0c3e0644349871d0ee21e9c22b84370c360d2429f8c89061902de32b80b6821b195c0ad810d12fd056e31c8637051a0b92086c04d009d02de31b8d6105c901ee033879f038a01ec32b863705ca056c3ce407b96be195c00484930c7218dc5bb850d0a2e146442587a30f5a1e943d385e510e901be141828500420b9432b8b8a809b195c1458381012e18e44df821509320b9424b81a5082100ae015879f00f610ac206804d05020d840048352809b01bc5af8d1300561e7c03d84270856107c206865712fe17b40868161009a06f405b404d84120132086cd130c3e064400487b90f6e1eec3e08b1b05c6134c11340b780de2d7c689861f083e0644213842b081a00243c3878f0f2209442f28226809b25fc12b861f032217940268853045e1b1436586b90d521c341fd846f05e2227c0258285016e08dc18d40ab89a20b8c445833280df107c3d2807b00de0a4414980210cae09c4140802b083e109c215840d001202ac1e38589178e14343d1830d12ea0b8c27287350cf606145f640ab8f3e187c0c8800907861eba037c41f180600ac3cf861f0322109c215840d001201bc05584d102ea220c0bd810d0f760b8c13e410d881a107c215842700561e7c03780ab02ea1344601861f032200240e5810d02c60c620bdc7eb0f6e183429541758c3e0644004870f074611bc45f83ed0f46300c17b851107f60fc40bd40ab98061e7c30f819100121fbc40287950f7e2fcc30682e303960c8405589750e1e058e45f846f074501be03787aa8157220c3a4406f8012107c21584270c3e0644015879f0156300c2068b5309a2058c03781cb02ea1d8438a417580561e7c0048657081a107c21584270c3e064460180ab16a6058c03783a308de01ec12b86c50e7205d44b6878c82eb1d4c2af863680df13443db878705c60bdc1fd818f0dda1ce4195832d0ea601bc2d38174831f1b7c4ac416389a2107c6018427081a1c3c38986df0de21cf408687b705c60bdc3a9832b0b4e1392086c7170d9a1c3c015879f0c3e107c0c8842b0012072c38a83190c1a09cc3c882a30fb902ae6018487102e1f0c0c784d10396255a01cc0410f2900ae03d828f051a008432b82e50c6e16242af839d1a260a2c13d80670c3e107c0c8842708561034004803901561ce439f888f0d52063c01587f70ffa0ae43ed402b911e063c0d487431106300c1f68543155227540d6802b0fd60ae43ec402b821a063c2a18c0305ee0fec015817b08660d341a5861b0ce229f40b18672835320545f982ab0fc1063e0c787fe815701ec147828d0042195c17286370b121ebc20f87a5084e019c20f807b04f60a3c14680210cae0b9431b8589073a31cc004842b0c3e064412b828b0abe00e41c6840d07e60adc05588150f2e0fb43e085130e2e082c1c886cd0baa31aa055c64f0a8620bc4a48963100a1e543df87710ee61ddc241820b0e0a1c444a8867d132202ac19282108073344c206839b18e600e43f887e90fe61fac2a183a30c9e115c57b4039881a)))) (q (q (ReplayFast.packedGroup 6 0xf2a01ec2f106120c1401e853f061a29e406b857b026a045416f403d8c8a0eec1d5403583e61464276831f0f521ec432280c108b603944cf8035019201943d287af0f4e02d4207823f0a921dc415783bb007a06ca01ac99f09da1ec432280c108b61e9401a840f07aa01943d38175032a0bc450d830d01120abc0d98771007b00f40da82fe81d71ea4322845b01d506a632a81a883830c5432c8213012e2edc45383ad166900fe01f87a6837b19ec097c12f0f4506c624885c482eb1774387871111061dfc489817507d506be004858d0a0a140c184830505be06b60d082248357195428b81a98b06022a030c8c700c1059632a8890829f00543a7814e81cb039464287b081cb1e9400489f8813f1ffc04f823f02c9037606e80e5010102ee10988a704ea02ec5e5418d8cc6040459340e9851604240c680ed01d20f6a0cec097117e06720cfc63905d614d2073c24700460a04073419d966618dc0c9863a83330c0401041938c92333c14d4191877a0af447d418f92a205b2065c0cb00420ab431d418b91761e820c3c8c7039e0d3c010411b880a0c4c5d24089861a184a007c6eb0dd2047408d800f011219b20c2c4d10ff505ee15f8171046505e6538801282eb0b740e84171833205c20b9c5d708f2228c0f483f882d718e431b8c47130d05a616386f70a8a0d420b1cb4505b20db40cf413381661c6c1d740bd817a0194099416187ea046438787111062223c3928921047e1faa0adc98717d102ee05d8002822316e42dd85050a060f1c1e68111160604d20a3c549028d005600a87b102b61b4c4478601047a008c5a2861b128214fc186864103ce15f431c825718ea04f429b415b802a0dda0a8c113062d039e31c80990b26039a0a3c7e51022296c40441398f3a08243c2412b88b619144a04015911e005461c823d077d02be2bd83d10a6d005600a80af005a223c0a181390dca1e1435c812b0cc604e42fc841f084e103444180410283330451787a28273145c3d7412b840a085c0a540af815e005600a87a0815f04ac30f888f1106180411e8141168a02bc30d89410c8a305c1eb851702720c342ef85dd14361ef43fc830b043e067a0a0c12b0d72223c3d38141028e08140a5c23d038a25dc0ee4147911e04ac3d386630c02071410d814307ae1ebc28b85f9083e1e942ee871509a61eb42bd8a1b07a614f411080868287190c6644141847a1b9428b87af0c862a92057cb45015d04ae09587aa827315142a785510da61ae4300823d038a27dc0b484d509be27fc0a3823b0d5904ae30081c50bb613445a78714815f0b844a04015911e05cc29f86d304b631d409e8015061a191c447823d154a1e9c057802c802b223c300871b0f5d004600a801108d5048e57d872e808f011c0028c8103f9047e1da8473096d041e17e8393072e10da07dcaed162a07f2075c0fb1096090413740c99ae6230447f40bd8c4a02f431340c1973601943b740bd873205aa04ec993081e0b5425b818714ad023e11f81390ee101e629f861a80b7016c0a540778a32109c00983cd14e2078c00583cf060a0d1c46f8cbc80eb1b9410b8101057e0aec1298179002e032406284cf02ce0cec006406f87ba1ec2019c427068e01d41a240138a36197c1e68033002600541c385c2802700cc00984270a36197c2fc806f056a01e410c8075859a0bb2037c033084e146c32f85f9002608541e6802311be06bc166802d04322e6c0dd807500f21024266806f003e02745e340338026109c28d865f0bf20f344be883b00f2133c26683a9011e00cc0aa8bc7004215ec247846b0022156c2e140338a36197c1e684270bf2004c41d8079099e023c4be84cd075201d403b8215004600b45cd8087037611ac00880bd0b86048c2ad806f0606125464e8021033a343c0198cdc80df311423780b5095e006c4e18bc70f62157c037408f802a0e242e1406f82fa09840ed4013879a197c28d8427001608641a382cd00260bb2015c02b00de1e9405080fb018203ac2af87b1011e1e82075c0eb01821ebc07d80a10abe344c3d687b10f5200243d38107023e1e72083c4710a86193c2f28106823f022c1a788cd0bd60a4c5a8863e8233295c38788831225043e4b287e8820f070c1e540eb80de03ac07d8191025600243d789d3168a2824689810681d7030407d80a10abe1ec4047c659011718e45bb863680df00ac060806f0116085c0f9820501f6157c1bb81190f620c541a9879e805703ec015408b80de0304050855f113a022c331841f0bf1022e05080c100de157c1bc80fb165219642fc8503119e2392037c0fb0f62022c050810f0bf21904060855f0a060c4c52a8d130012008c0758203001a023c0378080811f2d14425808f01b61e9c0e08339066d03ae2818313080e18fc075826a821f03042af8a550142140c1bc80fb083e233c2f486371651036e4e982f88117344c045812b00461eb406087af0142002c3d480db0616108c1278a52811f2d14570408b81f61ec43d080230f521eb43d785430046274c004855f0182295414c8565040a344c087879f138a062c3d387a30f3a114c1de893b14da2f8c1dc81eb0ee61dac2928143019a023c04581b10da2050416b8374821f002406087a70abe0284281855f10ae008c4e9810f00a20c4c1858021023e0a341ff84030f5e344c2f58149001a) (q (ReplayFast.packedGroup 6 0x29c03080ad00f600243d383d70f52116c12b828b10f60a443cf862b14da25d409e819d032602fa056c28104261964054c63b16a20c1a053c061002e1954053828104260e0c06c832e814f005c01a879f0caa0184004813f014e146c2fc8205042a301c1a940a7802e1e7c0e289c500121e9c2ff83d70f52116c05389850f45029e38087050d221dc426880df0c2d02963f2808f0fc1025e3d0801700121e9c3d4845b012e1dc438283e0812f17fc4c5406388b61f9417d87d880c3018400b80090f4e17fc1eb87a908b604fc03185e908460bbc1b68975061a1c0434881c50f3e070401a80da80c7005c00487a70bfe1ea422d809700c6305420282f106c619540a281630e0e1c143788771131603da031c0a5002e025c03180090f4e12944c3840310f604240fd81a1141e002c02c8d610c82179c55283430ee21c140b140a5802e025c00487a70bfe1ea422d85eb0bde084c5df81f705de18ec18684a5130e100c084834301b6058a04bc407094a129c43d83df1751018600b8215084a017450a8a1303fe12941d940358caa03a404b4017814e00d40f287a90f621914060845b01921e7c03287a707ae11d403080ad002e035428b80910e021c841aa898501de1f643ed842d01d5024644086e70c5202a4312401788ea0f5c322845b14ea090c3b8876b025a1c1444086e70c52065c131843708722a2c12b8395010a0acc41384b30d461bdc00b803d014a0fbc04882c706ce072452c835081ab1ec43cf80650f4e11d41eb81e50fc20354380872106aa261407787d90fb610b428d80eb881e05d404e40d588ea22043738629032e11f421c80d50d2902b63cf80650f4e0f5c0f2829f0cc202ec11a8aa5025a1dac44086e70c5202a60cb8437087203541ca869480c303243cf80650f4e029c01a87a90f621914060845b0bb6018405485cd13361f8438286610ee2250c05d40618f62177401a80ad0f6217743d280a70a2e03243cf80650f4e0f5c01a87a90f621914060845b030e060c031828906da07f438285eb04261dc4030857b0111032605380350f521ec4322845b02561dc43828b8911de042c2ee80a90a2e03241b681830f1d032601a87a90f62191408585dd015b03bc3d240a98f62176c33480ef0f29029e3d487b10c8a029c3cf8b89014e1ea401a80a90ee21c143d8864508b623bc03780ef079207cc1b640a78f5200d405487750e521dac37387710e0a1ec406080a703ca191422d821b00ca1e9c3d783d708ea266c21b843912460d2406480ad014618a4312819701aa157c2b687590d2a0a7c15940ad81821ea401a80a90ed61b9c3d880650f4e11d41eb845b0872021421b83490c8a1dd439487710e0a1ebc491899b0bba02b410988a7176e09d42b38233022a03ac0778c8118261fa417381b681d71ec42ed85dd0f4e266c1eb833506da07cc3c740c981821ec403287a708ea10e4042864515162f2c056c6670f0a1ec42ee80ef042a304c1bf87e881531ec43d7845b0c8a02ca053c64508b61df444780b30f5d019e020878c807b009c0538090806b00d43d487b10c8a030422d80670f4e0f5c23a803d188a02a43db87bf02a610642688ae30a221c04382846105ea153c2a888810dce1a0c3148197074e10e2054c7a907ae030422d80a90efe1c1405640a98f521ec423a83d70c8a030422d86250abe02a438087050dce1dc421b8b1101d60222054c7b10f52191423a80c10c4a157c1eb845b0152032438e8771086e2c44075c3490a7e14d2064c7a908b603041eb80ad930a1fbc26881c6815326140bb403d8f521ec403387a708ea0f5c01e80350c8a030422d84ed015a169406487710ed61c1444086e7086e0d24075830d02a6177c4cc8837056218a40cb8b59072a148c34780a90d25054e4c287b681d7198428b87b10af6286c06b85350aa628140aa813510de1e7c41b879c8193198428b86451622022429f857b01ae16e40cd820f026a045429c40ad89da1ec423a83d70c8a030422d8371015a028c28f80c9047e04343e1870113322d62064c7b108ea191422d87710eea1c143948a19021902b63bf877d0e0a223c11f810c814700ac499808880cf1ea43d8864500ca1e7c3d88c53021500f601a87a30f52116c3d88645006a00f43d380c90ee21c1420c89170f521ec43228035007a028c3d3403d80ce1ec432280c108b60f5c23a80eb0832261438088830e0a1b9c3918771087212e45888617007a03340b78c45015903ae3db864b0fb100f627687b10c8a030422d823f12d600f423a83d70bbe26643258b590fb21c044c240678f62191422d877d111e032403387a68193030430b80651389019e060845b0f6219143be888f0c2e1dfc382898504861f6201ec98b0f6900d601a87ab0f5200d401e87a9006a00b43d383d7188a03043ce84d108b6070c0688784807b1d443d8802d0f4e31140608a710f56134432283d7020a2a940338770806b14640c180350a321ea43d886450182116c072899f007a03ac1ee806501920c2418281950c4a0dbc2af850505be054c09a41958f521ec4322803d07ba01943d3877d111e05ce11f87ae819307842818507022a157c2c78a0f037e09fa01ec99f01ca00d428c87a90f621914060845b14e2042c603879f00ca1e9c05a803d14360c3404483ab0ee21dac38287111102360c19b862502e6) (ReplayFast.packedGroup 6 0x300c072801700121e9c3d4845b081e009c38f85ff07ae116c3df87e10386261417187010e0a0c84373877112ea10dc2be865b069214d463f8078804f1e8c53887a0804b003c000801700121e9c2ff83d70f52116c01287a9081e194400780011806039400b80090f4e17fc1eb845b1316090c01f839f0ee21dac3ba89310e0a1c44373872901ea2c6421b8439143a0c8c0eb839300520f045b486fb0d4200f2012cc030f7206140e189ab1315007e00087aa80371e14603800f0002300c072801700121e9c2ff83d70f52116c4cd87010e161c1445b86c10ee2088c4c586c30cb204e4194879f062a017c174801b0d7a1e7200dc7b903860d64068823509b2287c53987fd0afa05c2000c0250036007c072800f002e000401381a914c1009e012800f002e06bc186801b003e301c07280090f4e17fc1eb87a908b6193448a87710eea1c14388872907d2360c25b82d507620d04178802713361e3a013c5e505b50006012801f01ca006c007801700121e9c3d481a914c2193400040258036007c60380e5001e005c00487a70bfe0f5c3d4845b0a2e146453087a50c9a2c7c424864d08b60bec3c6401f802e007c32c830e803f005c0f981ab00121e9c3d4802516b600ac00f4025802e006c0f981ab00f600243d385ff0f52116c0f782fb0f5d007e03d85ff08b60c3446e808901b61dcc0c7810c8037006c28c842d054203943d480170036146421681a90f5e193400781af00121e9c2ff845b0f4a02243b887750e0a1c44394809d0bca1e7200dc01b001e005c00487a70f52116c00f80e5141205943d7864d000214342f38ac7124e0c340244001941217fc1eb800908b6009c0878b1f05e2070c281858d061a0224157814d0ee20e4c3828000803f006c00b80090f4e1ea421282c302b605942f38b9501621ebc2378059014a1e8a00dc01700121e9c2ff87a908b600d4029842502b6007c00d859900d2069c0d1826b03562f3c16f80250f5d014e01a800f002e00243d385ff07ae1ea422d80e500a6190432a86310bce1ebc28182f1004d014e01a8a0901ca003c00b80090f4e17fc3d4845b001a014c28b85ef0bda1ebc6ba864d019628fc2cb80f312ba24c43cf8243062a018a029c151011605744b0855f0f5e2374186864d009306443d14035801e005c00487a70bfe1ea422d8519085a07cc0d781a901ca0c343d789150c9a1dc43ba87050e221ca43d28b1b0139009e5048b1f021e17940b04025805602244d4864d0a1a014a007c017001e0094013803500920a2c14086330f3e096410a830d06fe022c286851701421ebc03d814e8093009c0128215001e01242f3811301f5012600b800f004a009c31c80358532085431786350151009e0078025042a005c013859710f603ea013c00f002e00d443d889f002e00d41408373001e2ef43d4845b0c82195401387750e520122029c30d02d901263208025002e19543d787a9001e0a64072845b12460a4c02a87a2806b18fc00b4025801e005c01283d9002e003c0128049006a18fa024c5970b3200845e28ac2806b21ec18981f90815009e00487a70bfe35ca012c7a908b6005c0078025004e00d400481730f4d00d600487a70bfe184c29f81cc804f02b40d5807a804b005c05680090f4e0f5c3d4845b0ee21c14012865106a9009600b80ad001e005c01281ab0f5d00963d4845b0eea1ca460380e502b212dc1d884b9002e00243d383d70ee21c141f583e905aa1c4400783bd0f0a03e403687d907ee0bc41a0400f83ca005c00487a70bfe0f5c3d4845b00c20394007840d0086009405680350c82195402487710ee61dac3ba87050e221b9c39483eb087212e40ac87af023e009c0668a41144a1a6c3ca85490311012600780350bee005c3208061004a02b400487a70f52116c0048aa506b608d41458181114900d604b801700c20094056804300121e9c2ff83d70f52116c01a828b0f3e27140e280530ee2186c024814680a71c1434984d116a900d600b8061015100960078017042a10b40478025046a090c3ec82810cb20aec0398098804b0184007842d011e1fa43f7806b0086103407281e5002e00243d385ff07ae1ea422d80350c9a2a9449887710ee61dac382871101721b9c1f48a250402009421b8367019e014c34d869902d2062201ac00f085a023c3f78043002e00243d385ff07ae1ea422d87af006a1e7c2688d6f0c36185c18686510afa20f43ec40a588b619341ab8922811f010c007840d00c2039400b80090f4e17fc1eb87a908b6261438087050dce1dc421c823f0f5e195401a879f009208e410e86911b2e25d43f080e7117d012632a80090f4e17fc30d853f061a22fc2be819e808704fc00b4029830a103c52b802913e9003e053801700c202b403d80e500121e9c2ff83d70f52116c09f87af012e02fc0528aa50ed61b4437384370692003c12b828b0c621e7c3158c75166e25d2007c5ff07ae116c552876b0dce10e421b87710e761cc40fe81fb009204940218419081e06143fd88d91152338404782c9001e041a052c07b0bfe090c3f080a50a9213440ea893c808717fc1eb845b154a24c43b8876b0eea1cc438287110e761b9c39483e91486010c55b84370872047c0eb82c7030a1fec46c80cd023a049a05fc09700c2005c05f80a8812f005c03080ad042a025a05fc017027e))) (q (q (ReplayFast.packedGroup 6 0x8c060802508560034004865f0032007400d85170bf2081410a899f005204442828503004214fc09281a70342057c02c82d10c2a14f43b8855b0d8e0f94115817f12fe07b43ce40298002008c00c80250012197c215801b0a2e17e410a899f0016003400e80c10f62157c2bd80bd061a1df4447801517261e7c03287a6804314142818135000e057a00dc0010016009400680090032007401180c1005a304c00d87a68023020c2da84cd0022031c658401d8cbe10ac3728101042e020400e80211aea03b415f85b704cd008610b81010cbe0664198401d8856040410b808102ce197c00e83c70662099c26783a50752326406382d31616320200cc0010012197c005800d004a008c060805b003200b43d3802900ba311400d821702ce001401083c709221082002c10100ba06e416082bf189a031409d81a3022e001457d4029803200b43d38001004a016c005800d0856008c06084070922034c62288d10037115c1eb88d70f561e8c26882e3020a076413440198002009402d80090cbe002c006842b0a2e231c0e786e50bf20a9c13580210a0a081402b81550336101c25f853f00fa00dc0a4812880130004012842b0016008c06087b10f5e0024014802b00b600f40108019042e17bc154826b016201642a480330036239c09182de80330004012802b00b6002401e80210052002c006842b004600c401a8019027a06840d2803f00e201fc39781490f4e1e7c0be845714d900fe00080250056016c004803d004200640d08121001600c437f8cdd138a0c3400d403d892207d200cc03500b200040058025001200ac01880290f5e10ac01180c10f6200cc00c853f0a6e0c3200cc00100461ec4060800b004a10ac3d78009005200ac0188033006a006c59d879f18a6006200dc0010046030430a87710e62223c00587a3005600a401287af0856006c3d840338b2200cc63040358002002c0128009005600c401487af001a10ac01180c10f6235d412a8a9b17ee0a5c14e8bcf00ca068c09982df00671dc444787a30e62006a018c00d0856198c080836b02ce046c04080310922100c01082cf006602dc44d850a8067198c215823300e900ae01480250f5e002c00680010856008c03780330662198c08082171aea03740bd4029801200943d7800b001a000421580230f62085407883dd00662edc13a818d02ce04c4126804680370edc124801b0fc500960058001004603043d880290f4e0f5c22b80270ee22e4c2a487af0cbe009409c8c530f3a070c3c280410056077c26f84e30f461074190402b8d6e1afc348867b09ba0fba014c78500561dc40058365005100ae032879f005a000401187b102862c343d7853f061a197c28b80ae80530104032879f005a002c00080230f621c1435d814b02720d7c09781410b92107c13b826c804f1c1409740258f4e115c00080230f62250453a8aa50f3e08d405d87a0803f1e740e180178d221c0409740138af6035c50d809b02ae2d8c435400b8002005c009851b079a05e451c801f0016124424a8025144d005e00080230f62005c0f9872a802f000401180170f62226403740178002008c3d8821b00ca005c0138029053e00ac01e8899006900f6331842704da003c28c8002806b0004011899f0f4e03043d887af05e6115c2a489690ed60f5c04887a50cfe1e12015c0010052008c00b80270f621b943d78519009900a600080230f62005c013872b0002005c01380650f4e115c015803300521f92019c00100461ec447080650f4e115c1eb80c101661dac44086e70f4a12042ee8ab9008a028c21b843904ae157c1a480850a6a08b404683e48057000401187b1002e009c47080650f4e115c06087af01661dac440802b0f4a000401187b10bba085428c8001002e009c03287a708ae008c06087b109022ae402280a304ae157c59d80fb003a0e2a015c45701661dac44087a50902062c3ce40298002008c3d88a750ee21c143c2843b0f49009e032842702f20f3432f801f004e131426681030022335406180e1152d009e21381790cbe146c0138065004612bc4e180e3056606ec15a4027879a0074081800b13e1007e28d83cd00ee28e40f183a904b9005e0008427002e05e41e6851b0362007c51c800b092a20ec012c03300420e1c22f401f8026000200dc1c304be081c44640178002109c0f880088007084c13a80bb03fa07ec12680031a1e0a1c09b400f842609d405d81fd03f6092c12680030466068449f40098002008c3a84001803e006c000800f002e00243d383d70f52116c3d784d10bfe19342a48d191279000600080428037006c000800f002e00243d383d70f52116c0138029004a28443d5402986ba25fa013c65500121e9c2ff8975048e22fc2be846f130e01440b586390346271429f853d0c360d245374025802e00243d385ff07ae1ea422d86930ee20d743cf823d0c36195429f830d0afa05aa00dc001001e005c00487a70bfe0f5c3d480e51806006c2d28025081e19342ff83d708b608fc3b8876b0eea1c1438886e70e520fac58c8a43156e10dc21c892109720b1401380cf0d2618ac352803c804f103c52b8a4313e9009660187b9013e0614193401b8036003c0008c03002e00243d385ff07ae1ea422d87af004a009c3dc81850fb6070c3488a710e0226143f44027804a006c3d7800f0002) (ReplayFast.packedGroup 4 0x1b941368015047a1c3c00c85030b0a0784003830d009603f424785710992110400d401998a6349411e82f10032006c2378a570f49006e2268445010a113c30d876b0da20dea009c0030002008c3d880090c82107c009802d091200f444c84050a2e0c4401785f880271e9c1eb80010016107c00180230f62002406080131132145c372826d18a6007c001831c802f1e740e1838f0f45004e4ba87a70c82008c06087b1113200143d585db0022070c3ce81c5001e1e7a008c3d7002d003605a848107461c3c4418aa30022003401c401180821e5a006cd190451000e00080230f62002432386410016226400980030f420016215802d001a085c0b386e50202020400880ed003a001452f40038002008c3d8800b00122264009802d0f4e1eac2ed84570c8e190406087a30f0a0b8c268802d0f4e0f5c020841d01561e84190879f0386000c3ce401380260024320800b0002008c3d8857b0a2e035c28185f905e2026c206842b083e0064435815700ca1e9c22b87a50bba1204359811905c6019a00cc03b0129004e00080230f62002444c801b04260024320800b000215ec28b80d70442140c0d68013010e21aa009c57b0a2e084c06b81ad0a6e270407f855500ca1a9c00985f10031006e00080230f6232dc0044019891216ca004c00b0002)) (q (ReplayFast.packedGroup 3 0x10ac0098003061a002c01180c1000e1e9c032879f047a186c3b88cc1004d001e00080050856000c18680090c82002c01180c108620f5c007879f047a186c0138770800b004c001830d0002008c3d880090c82002c0608899000e1e9c00a89751826235c0028017001e013c0084015800e1e9c22b80130002008c3d8800b00122264001830d0182145c372826d0f4a314c24080150e3a1dc43bf80930c36021411a823d00321e7c00dc22d046209e443981ad0a090066000802301821ec428181e10a0e157c08a862d04ae016200ac0b5004d001e00080230f62002c00488990026000c1868641018200b403285170f3e) (ReplayFast.packedGroup 2 0x2008c3d880090c8e1e840098cc100020014215800b00461ec4009800f000e314c2f6840d00060c3406087a5004e1c743b8877f0c3608d411e879f00ca1e9c006848101260064042801a801f000421580030016008c06087b108ae1e9c032879f19821e942ee831d037a0cca003c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1650216 : (runProg 6 (evenMask 217) (s1650216,get4 s1650216 0) p1650216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h20 h60 h84 h122 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4032 u20 20) u84 84) u90 90)
  have u42 := (R (R (R Z4037 u20 20) u84 84) u106 106)
  have u50 := (R (R (R Z4041 u20 20) u84 84) u114 114)
  have u62 := (R (R (R Z4046 u20 20) u84 84) u126 126)
  have good : Claims4 f s1650216 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4131,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1373 u123 123),Z2205,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z578,Z1567,Z2394,Z3372⟩,⟨Z784,Z1773,Z2639,Z3707⟩,⟨(R u70 Z1103 70),(R u70 Z1946 70),Z2836,Z3884⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1451,Z2256,Z3219⟩,⟨(R Z627 u69 69),Z1609,Z2422,Z3441⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1800,Z2707,Z3758⟩,⟨(R u71 Z1148 71),(R u71 Z1994 71),Z2856,(R (R Z4035 u20 20) u84 84)⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R u62 Z1491 62),Z2311,Z3264⟩,⟨(R u70 Z673 70),Z1639,Z2471,Z3570⟩,⟨Z1019,Z1848,(R u50 Z2754 50),Z3801⟩,⟨(R (R Z1215 u72 72) u84 84),(R Z2034 u8 8),Z2910,Z4072⟩⟩,⟨⟨Z516,Z1543,(R u62 Z2345 62),(R u124 Z3308 124)⟩,⟨(R u71 Z720 71),(R u50 Z1705 50),(R u50 Z2551 50),Z3615⟩,⟨(R u6 Z1063 6),(R Z1901 u69 69),Z2807,Z3841⟩,⟨(R (R u26 Z1294 26) u58 58),(R u57 Z2080 57),(R u57 Z3013 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4136,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u26 Z1378 26),(R (R Z2220 u105 105) u123 123),(R u57 Z3122 57)⟩,⟨Z587,Z1572,Z2409,Z3380⟩,⟨(R u1 Z798 1),Z1778,(R Z2645 u123 123),Z3713⟩,⟨(R u7 Z1116 7),(R u70 Z1951 70),Z2840,Z4018⟩⟩,⟨⟨(R u1 Z379 1),Z1468,Z2267,Z3234⟩,⟨(R u6 Z642 6),Z1618,Z2430,Z3456⟩,⟨Z913,Z1811,Z2722,Z3762⟩,⟨(R u71 Z1155 71),(R u71 Z2002 71),Z2869,(R (R Z4040 u20 20) u84 84)⟩⟩,⟨⟨Z474,(R u62 (R u26 Z1500 26) 62),(R Z2326 u125 125),Z3272⟩,⟨(R u70 Z679 70),(R u1 Z1653 1),Z2484,Z3577⟩,⟨Z1032,Z1852,(R u62 (R u50 Z2764 50) 62),Z3823⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2048,(R u57 Z2921 57),Z4078⟩⟩,⟨⟨(R Z526 u67 67),Z1547,Z2359,Z3317⟩,⟨(R u71 Z727 71),(R (R Z1742 u66 66) u114 114),(R (R u50 Z2565 50) u58 58),Z3644⟩,⟨(R u6 Z1071 6),(R u6 Z1915 6),Z2812,Z3868⟩,⟨Z1334,(R (R u42 Z2138 42) u58 58),(R u124 (R u122 Z3090 122) 124),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4143,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1407,(R u42 Z2225 42),(R u62 Z3178 62)⟩,⟨(R Z601 u5 5),Z1578,Z2413,Z3386⟩,⟨(R u65 Z821 65),Z1786,(R u50 Z2650 50),Z3719⟩,⟨(R u7 Z1126 7),(R u7 Z1968 7),Z2845,Z4023⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1479 u89 89) u125 125),Z2276,Z3246⟩,⟨(R u6 Z650 6),Z1627,Z2435,Z3522⟩,⟨Z939,Z1833,Z2736,Z3778⟩,⟨Z1172,Z2011,Z2890,(R (R Z4047 u20 20) u84 84)⟩⟩,⟨⟨Z493,(R (R Z1530 u90 90) u126 126),(R u42 Z2330 42),(R u62 Z3280 62)⟩,⟨(R u7 Z694 7),(R u65 Z1679 65),(R u57 (R u50 Z2490 50) 57),Z3589⟩,⟨Z1043,(R Z1875 u5 5),(R u62 (R u50 Z2771 50) 62),Z3828⟩,⟨(R u57 Z1234 57),(R Z2060 u72 72),(R u57 Z2925 57),Z4084⟩⟩,⟨⟨Z550,Z1553,Z2383,Z3321⟩,⟨Z735,Z1746,Z2615,Z3656⟩,⟨(R u70 Z1086 70),(R u6 Z1923 6),Z2817,Z3876⟩,⟨Z1346,(R (R u42 Z2143 42) u58 58),(R u124 (R u122 Z3094 122) 124),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4157,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1422 u84 84) u90 90),(R u42 Z2234 42),(R u62 Z3182 62)⟩,⟨Z616,Z1583,Z2418,Z3424⟩,⟨Z845,(R Z1796 u67 67),(R u124 Z2681 124),Z3733⟩,⟨(R u71 Z1139 71),(R u7 Z1978 7),Z2850,Z4028⟩⟩,⟨⟨(R u42 Z425 42),(R u62 Z1485 62),Z2299,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z664 70),Z1635,Z2458,Z3564⟩,⟨(R (R Z948 u67 67) u84 84),Z1842,(R Z2750 u125 125),Z3786⟩,⟨Z1198,Z2023,Z2906,Z4067⟩⟩,⟨⟨Z506,Z1535,(R u42 Z2340 42),(R u124 Z3297 124)⟩,⟨(R u7 Z703 7),(R u42 Z1695 42),(R u57 Z2499 57),Z3606⟩,⟨(R Z1053 u69 69),Z1889,(R (R Z2801 u114 114) u126 126),Z3835⟩,⟨(R u26 Z1277 26),(R u57 (R u42 Z2072 42) 57),(R (R u57 Z2929 57) u58 58),Z4090⟩⟩,⟨⟨Z570,Z1563,Z2388,Z3335⟩,⟨Z758,Z1760,Z2620,Z3675⟩,⟨(R u70 Z1097 70),(R u70 Z1938 70),Z2829,Z3880⟩,⟨Z1365,Z2193,(R u124 (R Z3103 u123 123) 124),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1374 u89 89) u123 123),Z2214,(R u57 Z3116 57)⟩,⟨Z579,Z1569,Z2395,Z3373⟩,⟨(R Z786 u72 72),Z1774,(R (R Z2641 u113 113) u123 123),Z3708⟩,⟨Z1105,(R u70 Z1947 70),Z2837,Z3885⟩⟩,⟨⟨Z368,Z1453,(R u124 Z2257 124),Z3231⟩,⟨(R Z628 u69 69),Z1610,Z2424,Z3443⟩,⟨(R (R (R (R Z897 u66 66) u84 84) u90 90) u114 114),Z1801,Z2712,Z3759⟩,⟨(R u71 Z1150 71),(R u71 Z1997 71),Z2857,(R (R Z4036 u20 20) u84 84)⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u62 (R u26 Z1494 26) 62),Z2317,(R u62 Z3266 62)⟩,⟨(R u70 Z674 70),Z1640,Z2472,Z3572⟩,⟨Z1022,Z1849,(R u62 Z2755 62),Z3803⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2040,Z2911,Z4073⟩⟩,⟨⟨Z519,Z1544,(R u62 (R u42 Z2346 42) 62),(R u124 Z3309 124)⟩,⟨(R u71 Z721 71),(R u50 (R u42 Z1707 42) 50),(R u50 Z2560 50),Z3616⟩,⟨(R u6 Z1065 6),(R Z1904 u69 69),Z2808,Z3854⟩,⟨(R (R u26 Z1295 26) u58 58),(R u42 Z2119 42),(R u57 Z3014 57),Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4139,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,Z1381,(R (R Z2222 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨Z590,Z1573,Z2410,Z3382⟩,⟨(R u1 Z802 1),Z1780,(R (R Z2646 u113 113) u123 123),Z3715⟩,⟨(R u7 Z1118 7),Z1952,Z2841,Z4019⟩⟩,⟨⟨(R u1 Z382 1),(R (R Z1476 u89 89) u125 125),(R u124 Z2268 124),Z3236⟩,⟨(R u6 Z644 6),Z1619,Z2432,Z3472⟩,⟨Z916,Z1820,Z2725,Z3763⟩,⟨(R u71 Z1156 71),(R u71 Z2003 71),Z2880,(R (R Z4042 u20 20) u84 84)⟩⟩,⟨⟨Z478,Z1509,(R (R Z2327 u105 105) u125 125),Z3274⟩,⟨Z686,(R u1 Z1659 1),Z2485,Z3578⟩,⟨Z1035,Z1860,(R u50 Z2766 50),Z3824⟩,⟨(R u57 Z1229 57),Z2051,(R u57 Z2922 57),Z4080⟩⟩,⟨⟨Z527,Z1549,(R (R Z2380 u106 106) u126 126),Z3318⟩,⟨(R u71 Z729 71),(R (R (R Z1743 u66 66) u106 106) u114 114),(R (R u50 Z2567 50) u58 58),Z3651⟩,⟨(R u6 Z1073 6),(R u6 Z1918 6),Z2813,Z3873⟩,⟨Z1343,(R (R u42 Z2140 42) u58 58),(R u124 (R u122 Z3091 122) 124),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4146,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u124 Z1408 124),(R u42 Z2227 42),(R u62 (R Z3179 u58 58) 62)⟩,⟨(R Z602 u5 5),Z1579,Z2414,Z3388⟩,⟨(R u65 Z824 65),Z1789,Z2653,Z3721⟩,⟨(R u7 Z1127 7),(R u7 Z1971 7),Z2846,Z4024⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1480 u89 89) u125 125),Z2278,Z3247⟩,⟨(R u6 Z653 6),Z1629,Z2437,Z3524⟩,⟨Z942,Z1837,Z2742,Z3780⟩,⟨Z1178,Z2016,Z2899,Z4063⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1532 u90 90) u126 126),(R u62 Z2332 62),Z3284⟩,⟨(R u7 Z695 7),(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2493 50) 57),Z3591⟩,⟨Z1045,Z1880,Z2782,Z3829⟩,⟨(R u26 Z1271 26),(R Z2061 u72 72),(R u57 Z2926 57),Z4085⟩⟩,⟨⟨Z560,Z1555,Z2384,Z3327⟩,⟨Z739,Z1751,Z2616,Z3658⟩,⟨(R u70 Z1089 70),(R u6 Z1925 6),Z2821,Z3877⟩,⟨Z1348,Z2170,(R u124 Z3095 124),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4158,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1428,(R u42 Z2236 42),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z619,Z1584,Z2419,Z3427⟩,⟨(R u50 (R u26 Z854 26) 50),(R Z1797 u67 67),(R u124 Z2690 124),Z3735⟩,⟨(R u71 Z1142 71),(R u71 Z1988 71),Z2853,Z4031⟩⟩,⟨⟨(R u42 Z428 42),(R u26 Z1487 26),Z2302,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u70 Z667 70),Z1636,Z2459,Z3566⟩,⟨(R (R Z949 u67 67) u84 84),Z1844,(R (R Z2751 u113 113) u125 125),Z3787⟩,⟨(R (R Z1210 u72 72) u84 84),Z2025,Z2907,Z4068⟩⟩,⟨⟨Z507,Z1538,(R u62 (R u42 Z2341 42) 62),Z3299⟩,⟨(R u7 Z706 7),(R u42 Z1698 42),(R u57 Z2503 57),Z3610⟩,⟨(R Z1056 u69 69),Z1892,(R (R Z2804 u114 114) u126 126),Z3837⟩,⟨(R (R u26 Z1291 26) u58 58),(R u57 (R u42 Z2074 42) 57),(R u57 Z3010 57),Z4092⟩⟩,⟨⟨Z574,Z1564,Z2389,Z3337⟩,⟨(R Z760 u8 8),Z1763,Z2626,Z3689⟩,⟨(R u70 Z1099 70),(R u70 Z1940 70),Z2833,Z3881⟩,⟨(R (R Z1370 u89 89) u123 123),Z2194,(R u62 (R u57 Z3106 57) 62),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1375,(R (R Z2217 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨Z580,Z1570,Z2398,Z3375⟩,⟨(R Z787 u72 72),Z1775,(R (R Z2642 u113 113) u123 123),Z3710⟩,⟨Z1110,(R u70 Z1949 70),Z2838,(R (R Z4015 u20 20) u84 84)⟩⟩,⟨⟨(R u1 Z370 1),Z1457,(R u124 Z2259 124),Z3232⟩,⟨Z633,Z1613,Z2425,Z3445⟩,⟨Z898,Z1802,Z2716,Z3760⟩,⟨(R u71 Z1152 71),(R u71 Z1999 71),Z2859,(R (R Z4038 u20 20) u84 84)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R u62 Z1496 62),(R (R Z2323 u105 105) u125 125),(R u62 Z3267 62)⟩,⟨(R u70 Z676 70),(R u1 Z1644 1),Z2482,Z3574⟩,⟨(R Z1025 u5 5),Z1850,(R u62 (R u50 Z2758 50) 62),Z3805⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2042,(R u57 Z2919 57),Z4076⟩⟩,⟨⟨(R Z521 u67 67),Z1545,(R u62 (R u42 Z2348 42) 62),Z3310⟩,⟨(R u71 Z723 71),(R u50 (R u42 Z1710 42) 50),(R (R u50 Z2562 50) u58 58),Z3619⟩,⟨(R u6 Z1067 6),Z1905,Z2809,Z3861⟩,⟨Z1322,(R u42 Z2122 42),(R u57 Z3015 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4141,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u26 Z1387 26),Z2223,(R u57 Z3124 57)⟩,⟨Z592,Z1575,Z2411,Z3384⟩,⟨(R u1 Z809 1),Z1783,Z2647,Z3716⟩,⟨(R u7 Z1120 7),Z1958,Z2843,Z4020⟩⟩,⟨⟨Z391,(R (R Z1477 u89 89) u125 125),(R u124 Z2269 124),Z3237⟩,⟨(R u6 Z647 6),Z1620,Z2433,Z3517⟩,⟨Z935,Z1823,Z2729,Z3775⟩,⟨Z1158,(R u71 Z2004 71),Z2881,(R (R Z4043 u20 20) u84 84)⟩⟩,⟨⟨Z484,Z1510,(R (R Z2328 u105 105) u125 125),(R u62 Z3278 62)⟩,⟨(R u7 Z688 7),(R u65 Z1670 65),Z2486,Z3579⟩,⟨Z1039,Z1869,(R u62 Z2768 62),Z3826⟩,⟨(R u57 Z1231 57),Z2054,(R u57 Z2923 57),Z4081⟩⟩,⟨⟨Z528,Z1550,(R (R Z2381 u106 106) u126 126),Z3319⟩,⟨(R u71 Z730 71),(R (R (R Z1744 u66 66) u106 106) u114 114),Z2594,Z3653⟩,⟨(R u6 Z1074 6),(R u6 Z1920 6),Z2814,Z3874⟩,⟨Z1344,(R (R u42 Z2141 42) u58 58),(R u124 (R u122 Z3092 122) 124),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4153,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u124 Z1411 124),Z2228,(R u62 (R Z3180 u58 58) 62)⟩,⟨Z610,Z1581,Z2415,Z3390⟩,⟨(R u65 Z830 65),(R Z1794 u67 67),(R u50 Z2659 50),Z3722⟩,⟨(R u7 Z1129 7),(R u7 Z1974 7),Z2847,Z4026⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1481,Z2285,Z3257⟩,⟨Z656,Z1630,Z2444,Z3546⟩,⟨(R (R Z945 u67 67) u84 84),Z1839,(R (R Z2747 u113 113) u125 125),Z3782⟩,⟨(R (R Z1184 u8 8) u20 20),Z2019,Z2902,Z4064⟩⟩,⟨⟨Z503,(R (R Z1533 u90 90) u126 126),Z2333,(R u124 Z3295 124)⟩,⟨(R u7 Z700 7),Z1693,(R u57 (R u50 Z2496 50) 57),Z3593⟩,⟨Z1048,Z1883,Z2783,Z3830⟩,⟨(R u26 Z1274 26),(R u57 (R u42 Z2067 42) 57),(R u57 Z2927 57),Z4086⟩⟩,⟨⟨Z561,Z1561,Z2385,Z3328⟩,⟨Z749,Z1752,Z2618,Z3661⟩,⟨(R u70 Z1091 70),Z1926,Z2823,Z3878⟩,⟨Z1353,Z2191,(R u124 Z3096 124),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4161,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1434,(R u42 Z2238 42),(R u62 (R Z3184 u58 58) 62)⟩,⟨Z622,Z1585,Z2420,Z3433⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1798 u67 67),(R (R Z2696 u84 84) u114 114),Z3737⟩,⟨(R u71 Z1144 71),(R u71 Z1991 71),Z2854,(R (R Z4033 u20 20) u84 84)⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R u62 (R u26 Z1488 26) 62),Z2304,(R Z3262 u123 123)⟩,⟨(R u70 Z668 70),Z1637,Z2465,Z3568⟩,⟨Z1004,Z1846,(R (R Z2752 u113 113) u125 125),Z3789⟩,⟨(R (R Z1212 u72 72) u84 84),Z2028,Z2908,Z4069⟩⟩,⟨⟨Z510,Z1540,(R u42 Z2342 42),Z3300⟩,⟨(R u71 Z714 71),(R u50 (R u42 Z1701 42) 50),(R u50 Z2547 50),Z3613⟩,⟨Z1057,Z1895,(R (R Z2805 u114 114) u126 126),Z3839⟩,⟨(R (R u26 Z1292 26) u58 58),(R u57 Z2076 57),(R u57 Z3011 57),Z4093⟩⟩,⟨⟨Z575,Z1565,Z2390,Z3339⟩,⟨Z775,(R Z1768 u3 3),Z2627,Z3690⟩,⟨(R u70 Z1100 70),(R u70 Z1941 70),Z2834,Z3882⟩,⟨(R (R Z1371 u89 89) u123 123),Z2195,(R u62 (R u57 Z3110 57) 62),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z1376 26),(R (R Z2219 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨Z586,Z1571,Z2399,Z3378⟩,⟨(R Z789 u72 72),Z1777,(R (R Z2644 u113 113) u123 123),Z3712⟩,⟨(R u7 Z1113 7),(R u70 Z1950 70),Z2839,Z4017⟩⟩,⟨⟨(R u1 Z373 1),Z1462,(R u124 Z2266 124),Z3233⟩,⟨(R u6 Z638 6),Z1615,Z2427,Z3446⟩,⟨Z911,Z1805,Z2721,Z3761⟩,⟨(R u71 Z1153 71),(R u71 Z2000 71),Z2862,(R (R Z4039 u20 20) u84 84)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R u62 (R u26 Z1499 26) 62),(R (R Z2325 u105 105) u125 125),(R u62 Z3268 62)⟩,⟨(R u70 Z677 70),(R u1 Z1647 1),Z2483,Z3575⟩,⟨(R Z1027 u5 5),Z1851,(R u50 Z2759 50),Z3806⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2045,(R u57 Z2920 57),Z4077⟩⟩,⟨⟨(R Z522 u67 67),Z1546,Z2357,(R Z3314 u126 126)⟩,⟨(R u71 Z726 71),Z1720,(R (R u50 Z2563 50) u58 58),Z3620⟩,⟨(R u6 Z1069 6),(R u6 Z1912 6),Z2811,Z3866⟩,⟨Z1328,(R u42 Z2124 42),(R u124 (R u122 Z3089 122) 124),Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4142,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1400 u20 20) u60 60),(R u42 Z2224 42),(R u62 Z3172 62)⟩,⟨Z599,Z1576,Z2412,Z3385⟩,⟨(R u1 Z811 1),Z1784,(R u50 Z2648 50),Z3718⟩,⟨(R u7 Z1124 7),(R u7 Z1967 7),Z2844,Z4022⟩⟩,⟨⟨(R u65 Z396 65),(R Z1478 u125 125),(R Z2271 u106 106),Z3245⟩,⟨(R u6 Z648 6),Z1621,Z2434,Z3519⟩,⟨Z937,Z1828,Z2730,Z3776⟩,⟨Z1163,Z2005,Z2883,(R (R Z4044 u20 20) u84 84)⟩⟩,⟨⟨Z490,(R (R Z1529 u90 90) u126 126),Z2329,(R u62 Z3279 62)⟩,⟨(R u7 Z691 7),(R u65 Z1673 65),Z2487,Z3581⟩,⟨Z1041,(R Z1874 u5 5),(R u62 (R u50 Z2770 50) 62),Z3827⟩,⟨(R u57 Z1232 57),(R Z2059 u72 72),(R u57 Z2924 57),Z4082⟩⟩,⟨⟨Z529,Z1552,Z2382,Z3320⟩,⟨(R u71 Z732 71),(R (R (R Z1745 u66 66) u106 106) u114 114),Z2600,Z3654⟩,⟨(R u6 Z1077 6),(R u6 Z1921 6),Z2815,Z3875⟩,⟨Z1345,(R (R u42 Z2142 42) u58 58),(R u124 (R u122 Z3093 122) 124),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4154,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u124 Z1420 124),Z2232,(R u62 (R Z3181 u58 58) 62)⟩,⟨Z613,Z1582,Z2416,Z3410⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1795 u67 67),(R u124 Z2678 124),Z3724⟩,⟨(R u7 Z1130 7),(R u7 Z1976 7),Z2849,Z4027⟩⟩,⟨⟨Z421,(R u26 Z1482 26),Z2297,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u70 Z661 70),Z1634,Z2456,Z3563⟩,⟨(R (R Z947 u67 67) u84 84),Z1841,(R (R Z2748 u113 113) u125 125),Z3784⟩,⟨Z1191,Z2022,Z2904,Z4065⟩⟩,⟨⟨Z504,Z1534,(R u62 (R u42 Z2335 42) 62),(R u124 Z3296 124)⟩,⟨(R u7 Z701 7),Z1694,(R u57 (R u50 Z2497 50) 57),Z3596⟩,⟨(R Z1051 u69 69),Z1886,(R (R Z2800 u114 114) u126 126),Z3833⟩,⟨(R u26 Z1275 26),(R u57 (R u42 Z2070 42) 57),(R u57 Z2928 57),Z4089⟩⟩,⟨⟨Z567,Z1562,Z2387,Z3333⟩,⟨Z755,Z1754,Z2619,Z3663⟩,⟨(R u70 Z1093 70),(R u70 Z1935 70),Z2824,Z3879⟩,⟨Z1354,Z2192,(R u124 Z3097 124),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z4164,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1450,(R u124 Z2255 124),Z3211⟩,⟨Z625,Z1587,Z2421,Z3437⟩,⟨(R (R (R (R Z895 u66 66) u84 84) u90 90) u114 114),Z1799,Z2700,Z3756⟩,⟨(R u71 Z1146 71),(R u71 Z1993 71),Z2855,(R (R Z4034 u20 20) u84 84)⟩⟩,⟨⟨(R u42 Z434 42),(R u62 Z1490 62),Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z670 70),Z1638,Z2470,Z3569⟩,⟨Z1013,Z1847,Z2753,Z3791⟩,⟨(R (R Z1214 u72 72) u84 84),(R Z2033 u8 8),Z2909,Z4071⟩⟩,⟨⟨Z513,Z1541,(R u62 Z2343 62),(R u124 Z3307 124)⟩,⟨(R u71 Z717 71),(R u42 Z1704 42),(R u50 Z2548 50),Z3614⟩,⟨(R u6 Z1060 6),(R Z1900 u69 69),Z2806,Z3840⟩,⟨(R (R u26 Z1293 26) u58 58),(R u57 Z2078 57),(R u57 Z3012 57),Z4094⟩⟩,⟨⟨Z577,Z1566,Z2392,Z3341⟩,⟨Z781,(R Z1769 u3 3),Z2630,Z3696⟩,⟨(R u70 Z1102 70),(R u70 Z1944 70),Z2835,Z3883⟩,⟨(R (R Z1372 u89 89) u123 123),Z2201,(R u62 (R u57 Z3111 57) 62),Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1650216 ok1650216)
