import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293455) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 16644186232) (lf 100617059360931) (lf 100617059360931)) (lf 12953575613) (lf 52232909938767)) (node (node (lf 1695879) (lf 3342661) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 136351656640566) (lf 12684992677) (lf 12684992677)) (lf 128107668906183) (lf 66527500738601)) (node (node (lf 84628054252200188107210760) (lf 3408249) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558581) (lf 138553095848026) (lf 35737953558581) (lf 35737953558581)) (lf 14966972615) (lf 69826572574799)) (node (node (lf 14966579355) (lf 11274616839) (lf 14966579355) (lf 14966579355)) (lf 68723839311917) (lf 66526426865689) (lf 1711436585126035516))) (node (node (node (lf 303109) (lf 3244315) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 126454038577176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1663171) (lf 9371954918371161129118)) (node (node (lf 1234000593027235859) (lf 3359063) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 1117024664621465800)) (node (node (lf 50031738740763) (lf 3506559) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023593) (lf 131956831289446) (lf 66524816023593) (lf 66524816023593)) (lf 132505178579145) (lf 140203773485231)) (node (node (lf 123705863954589) (lf 14630469639) (lf 123705863954589) (lf 123705863954589)) (lf 7084401006900703232156) (lf 136904298930377) (lf 140203706269886))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 126455112319016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3473761) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 13422592072) (lf 106114751783081) (lf 106114751783081)) (lf 7315497035) (lf 130857655943338)) (node (node (lf 1946378261) (lf 12214902838) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 14832836821) (lf 111225344864161882050265136)) (node (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 14698504347) (lf 16711950529))) (node (node (node (lf 1679505) (lf 3522871) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 130857387475110)) (node (node (lf 100615582834835) (lf 3441003) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163456660) (lf 139652204838996) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465227) (lf 139104127639757)) (node (node (lf 8117414157133615939732) (lf 1089636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 14430036119) (lf 1024053)) (node (node (lf 30239724216359) (lf 14228267092) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 139103053766813) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 17046839422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953559201) (lf 69825364451359)) (node (node (lf 927837191354318982) (lf 3375433) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (lf 128106595131529) (lf 62129453998121)) (node (node (lf 119307280507029) (lf 3506553) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558569) (lf 128657893703776) (lf 35737953558569) (lf 35737953558569)) (lf 1712209) (lf 69826438324271)) (node (node (lf 8191210140627843104918) (lf 12214255623) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 66526426767385) (lf 139104060407996))) (node (node (node (lf 1351813) (lf 3490079) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 138548666662936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042054213) (lf 53332690051105)) (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 1925227)) (node (node (lf 102815008792731) (lf 1089543) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107974313) (lf 131957099724906) (lf 101717107974313) (lf 101717107974313)) (lf 1761493) (lf 9372026984762366017710)) (node (node (lf 7084274890716363292816) (lf 819207) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244535) (lf 1794139) (lf 17114833089))) (node (node (node (lf 110512261243017) (lf 3457325) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 138549740404776) (lf 58827831877675) (lf 58827831877675)) (lf 47834057990211) (lf 1612349146718330950)) (node (node (lf 30238247673875) (lf 3375461) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827497320592) (lf 136352864600136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027432139) (lf 62129722712141)) (node (node (lf 4093878293) (lf 12885991488) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 14832803989) (lf 16175194349)) (node (node (lf 29140078370853) (lf 11275477032) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 53332555817037) (lf 1135043461647171776))) (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 139650057355316) (lf 3288703019) (lf 3288703019)) (lf 8486466157489704943750) (lf 57731273498697)) (node (node (lf 118209782210711) (lf 3342701) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396146674501730326) (lf 126458199326806) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5302214727) (lf 1135039063399416012)) (node (node (lf 4228128799) (lf 16107044869) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 53332287348821) (lf 2039929)) (node (node (lf 56628003266595) (lf 14630920282) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 139103053717709) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 102264782405656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5033730115) (lf 140202833862871)) (node (node (lf 663569) (lf 3539273) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 7969822186296669536392) (lf 3391869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136297) (lf 139653010145376) (lf 66524279136297) (lf 66524279136297)) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 53328528793625) (lf 12885426183) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 136903762043081) (lf 210015244632126))) (node (node (node (lf 188423) (lf 3522851) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (lf 117111478853827) (lf 12986944728738600517712)) (node (node (lf 46732801155093) (lf 3440987) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 131954281152576) (lf 62125695688745) (lf 62125695688745)) (lf 129207314800843) (lf 1630363545496281130)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719513) (lf 136355548954736) (lf 106115288719513) (lf 106115288719513)) (lf 1794263) (lf 1974385)) (node (node (lf 1335331) (lf 15704342535) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 1558297154291458122) (lf 16980582641))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 10994736881380318609451) (lf 105565196386356) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 98531217785703672605851654) (lf 131407277777095)) (node (node (lf 47832447000599) (lf 3359079) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 119860995244116) (lf 103916265447589) (lf 103916265447589)) (lf 14027432133) (lf 59930565189677)) (node (node (lf 10537361557) (lf 14228168788) (lf 10537361557) (lf 10537361557)) (lf 9150449853405433495704) (lf 1761367) (lf 16175177937)) (node (node (lf 99517413499043) (lf 12215001142) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117047) (lf 53332555767885) (lf 3219847))) (node (node (node (lf 385041) (lf 3408193) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 116560447045686) (lf 4094009381) (lf 4094009381)) (lf 57729259986953) (lf 62129454243881)) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 138552827412566) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 1957999)) (node (node (lf 6375858207) (lf 16912449541) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 66526963769431) (lf 16712016089)) (node (node (lf 88859811084653856798556166) (lf 1187940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738222010401) (lf 1826911) (lf 3244301)))) (node (node (node (node (lf 873787397950718084) (lf 3490073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 117657945423896) (lf 26940786663433) (lf 26940786663433)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 1712273) (lf 3178833) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 131953878499386) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 136905372803273)) (node (node (lf 17044376608787) (lf 3383707) (lf 17044376608787) (lf 17044376608787)) (node (lf 66524816023605) (lf 16643981412) (lf 66524816023605) (lf 66524816023605)) (lf 101553901283135817486237712) (lf 140203773485287)) (node (node (lf 53330676293661) (lf 14227767303) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 123709622493337) (lf 1720444884026638398))) (node (node (node (lf 1237127) (lf 3309863) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 117659019165736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 954875284410613892) (lf 12986944727638820388896)) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 130857723322570)) (node (node (lf 981886983818403986) (lf 11275378728) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288703145) (lf 139654620758136) (lf 106115288703145) (lf 106115288703145)) (lf 1794195) (lf 62129722499121)) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 1558297154224209946) (lf 16980517057))) (node (node (node (lf 630829) (lf 3408183) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 130857454854342)) (node (node (lf 47832447049751) (lf 3506535) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366442524836) (lf 128657088397396) (lf 103366442524836) (lf 103366442524836)) (lf 15906480325) (lf 110016824881924623227781164)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 33539064422427) (lf 1540282755513507862) (lf 991317)) (node (node (lf 810742502202318980) (lf 12886089792) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551866543) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 12214632502) (lf 11611234469) (lf 11611234469)) (lf 99135754527527676485861384) (lf 66528037642341)) (node (node (lf 48930482233353) (lf 3506545) (lf 48930482233353) (lf 48930482233353)) (node (lf 101167352037526) (lf 126458467762266) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 62129856929839)) (node (node (lf 12819112095) (lf 1105937) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 66526426882073) (lf 2072701)) (node (node (lf 127004935774371) (lf 15704662122) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568160) (lf 69825498701911) (lf 3162383))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 16912449553) (lf 127005338427555) (lf 127005338427555)) (lf 12953575609) (lf 69825364451415)) (node (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 138550679928886) (lf 15906218149) (lf 15906218149)) (lf 119310502125705) (lf 57731139051561)) (node (node (lf 84628054252200188107194376) (lf 3424633) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772813353) (lf 139652607492186) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 69826572574767)) (node (node (lf 12819095703) (lf 11275395112) (lf 12819095703) (lf 12819095703)) (lf 68723839311901) (lf 66526963769417) (lf 16980484317))) (node (node (node (lf 565253) (lf 3277083) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 128653061865496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 9371954918370892693662)) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063703115) (lf 1117024664621465768)) (node (node (lf 50031738707987) (lf 3539327) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023577) (lf 136354877866086) (lf 66524816023577) (lf 66524816023577)) (lf 132506252353737) (lf 140203773452495)) (node (node (lf 106113677910169) (lf 14630838362) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 136904298930329) (lf 17114833145))) (node (node (node (lf 79790579942186610048679940) (lf 3522857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 13134568226422339960868)) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 126457259802696) (lf 106114751766697) (lf 106114751766697)) (lf 6241787981) (lf 1941613)) (node (node (lf 6241361947) (lf 12482723845) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 14564368581) (lf 13577312605488510795824)) (node (node (lf 24741763391523) (lf 10200743953) (lf 24741763391523) (lf 24741763391523)) (lf 69823216672799) (lf 999920078253801626) (lf 1144052860462039232))) (node (node (node (lf 1286277) (lf 3391803) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 1908841)) (node (node (lf 100615985504407) (lf 3457387) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (lf 5436465223) (lf 139104127639725)) (node (node (lf 1302559) (lf 15435874309) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 122609976533143) (lf 827477)) (node (node (lf 56628003282983) (lf 14362001425) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548574) (lf 123709890928845) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 92369177608216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7121298999747529801888) (lf 69825364418639)) (node (node (lf 139273) (lf 3424585) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (lf 128107668971721) (lf 66527500509225)) (node (node (lf 119307280507017) (lf 3539321) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558553) (lf 131956428636256) (lf 35737953558553) (lf 35737953558553)) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 1318945) (lf 12214919222) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 136903762043093) (lf 2089087))) (node (node (node (lf 1613957) (lf 3522847) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 139648178307096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97926090784102505085681668) (lf 53332555800657)) (node (node (lf 1237139) (lf 3539287) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 12885721152) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 102814874558611) (lf 139269) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107974297) (lf 136355146301546) (lf 101717107974297) (lf 101717107974297)) (lf 1794261) (lf 8855513644349823500462)) (node (node (lf 8264866511433774596240) (lf 1106020) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244527) (lf 52233044189259) (lf 17114800369))) (node (node (node (lf 6198790635083801870468) (lf 3178801) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 139649252048936) (lf 58827831894059) (lf 58827831894059)) (lf 56630687883331) (lf 1612349146718330918)) (node (node (lf 47830433718291) (lf 3391845) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (lf 13758980293) (lf 62129722712109)) (node (node (lf 6241361941) (lf 13422362629) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 14295802005) (lf 16175194345)) (node (node (lf 55528357437477) (lf 12080021521) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 68725987057755) (lf 3162371))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 102266795671606) (lf 4094009387) (lf 4094009387)) (lf 1646665) (lf 57731273498665)) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579666835849238) (lf 128657222615126) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731147) (lf 1135039063399415980)) (node (node (lf 2080595991) (lf 16107217008) (lf 2080595991) (lf 2080595991)) (lf 104466222637210) (lf 48934106603593) (lf 8121032793)) (node (node (lf 56628540137507) (lf 15033171985) (lf 56628540137507) (lf 56628540137507)) (lf 35738356260913) (lf 139103053717661) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 140202833862815)) (node (node (lf 1187977) (lf 3162443) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 12483067962) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279136281) (lf 15435874404) (lf 66524279136281) (lf 66524279136281)) (lf 62128917192781) (lf 132507192058063)) (node (node (lf 53330676293663) (lf 12886007872) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021037) (lf 136903762043033) (lf 210015244501054))) (node (node (node (lf 319495) (lf 3162407) (lf 319495) (lf 319495)) (node (lf 101716168319113) (lf 105564391079976) (lf 101716168319113) (lf 101716168319113)) (lf 117111747322053) (lf 12986944728738600517664)) (node (node (lf 83418980840616371454885892) (lf 3490139) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446959) (lf 136352327729216) (lf 62126769446959) (lf 62126769446959)) (lf 981897982156300482) (lf 1630363545428901930)) (node (node (lf 120409073868947) (lf 10200743941) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 138554572243056) (lf 136902151184567) (lf 136902151184567)) (lf 1761475) (lf 62129856946225)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 35738356211743) (lf 1558297154291458074) (lf 16980582625))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 98531217821735768159698950) (lf 131407277777063)) (node (node (lf 30238650327059) (lf 3408231) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447573) (lf 123159530176596) (lf 103916265447573) (lf 103916265447573)) (lf 14832771277) (lf 68727060930661)) (node (node (lf 12684861595) (lf 14362001413) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 52232775720983) (lf 8892402629997261095088)) (node (node (lf 99517413531813) (lf 12482723857) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309487) (lf 68725987057749) (lf 3227907))) (node (node (node (lf 647185) (lf 3440961) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 99135754527527676485877828) (lf 66527500755017)) (node (node (lf 31338296188951) (lf 3441009) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015642742935) (lf 139652339056726) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 62129856929895)) (node (node (lf 86441664369572614550798358) (lf 16912523388) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222026805) (lf 53332287348761) (lf 16712016057)) (node (node (lf 88859811120685952352403462) (lf 15435874321) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35737953509409) (lf 53332690034775) (lf 3260685)))) (node (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 119856968712216) (lf 31338833174537) (lf 31338833174537)) (lf 1614019) (lf 9371954918371161194702)) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 136905372803241)) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638497305) (lf 16912449636) (lf 31339638497305) (lf 31339638497305)) (lf 114912858317001) (lf 131407411994831)) (node (node (lf 53330676293657) (lf 14228185172) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 136903762026697) (lf 17114718431))) (node (node (node (lf 1368199) (lf 3375401) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 119858042454056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 15101304993)) (node (node (lf 99516339658901) (lf 3375457) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446953) (lf 117661166649416) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 130857723322538)) (node (node (lf 981886983952621714) (lf 12080021509) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115288703129) (lf 139654889193596) (lf 106115288703129) (lf 106115288703129)) (lf 981902380739608722) (lf 62129454063665)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 14832853195) (lf 16980385985))) (node (node (node (lf 9887797121271134814212) (lf 3424567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 123157382692916) (lf 129204361715875) (lf 129204361715875)) (lf 118211393167559) (lf 130857454854310)) (node (node (lf 84022336846697872777953286) (lf 3539303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366442524820) (lf 131955623329876) (lf 103366442524820) (lf 103366442524820)) (lf 15906611405) (lf 139104396091627)) (node (node (lf 12684861589) (lf 15033171973) (lf 12684861589) (lf 12684861589)) (lf 1414164371881812010) (lf 1540279456911376406) (lf 991285)) (node (node (lf 1368103) (lf 13422362641) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 105181121517887267174711324) (lf 3416479))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 126456051843126) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 62129454227529)) (node (node (lf 84628054144109948558278664) (lf 3539313) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 855785096552431766) (lf 128657491050586) (lf 855785096552431766) (lf 855785096552431766)) (lf 13893198023) (lf 69826572574823)) (node (node (lf 14966595743) (lf 1187975) (lf 14966595743) (lf 14966595743)) (lf 35738221977645) (lf 53332287332425) (lf 8389501021)) (node (node (lf 100617059377319) (lf 16107044881) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779502624) (lf 53332690001951) (lf 3211535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424531) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875298467) (lf 16912621692) (lf 127005875298467) (lf 127005875298467)) (lf 12953575601) (lf 52232909938719)) (node (node (lf 1695903) (lf 3211591) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 128106595147913) (lf 66528037642313)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772813337) (lf 15033204832) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 69826438324327)) (node (node (lf 14966579351) (lf 12080021511) (lf 14966579351) (lf 14966579351)) (lf 95509714816837451367415836) (lf 53332287234073) (lf 16980484285))) (node (node (node (lf 1122437) (lf 3359007) (lf 1122437) (lf 1122437)) (node (lf 89464347790445215167578120) (lf 131951596797976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55530236715075) (lf 1843297)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (lf 12175328519692063694914) (lf 1080992019110232232)) (node (node (lf 10404224882845128286226) (lf 57349) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279021593) (lf 138553901154406) (lf 66524279021593) (lf 66524279021593)) (lf 8855446076609906966672) (lf 140203773452463)) (node (node (lf 106113677893785) (lf 15033171975) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808193998979228) (lf 136903761928345) (lf 17114833137))) (node (node (node (lf 79791760533807327459983364) (lf 3195179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438613270563) (lf 131952670539816) (lf 32438613270563) (lf 32438613270563)) (lf 56630151028807) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 128656283091016) (lf 132504104607913) (lf 132504104607913)) (lf 7315529805) (lf 62129722712165)) (node (node (lf 4093911069) (lf 12483338298) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 14564368533) (lf 13577312605488242360368)) (node (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 1810525) (lf 1144052859925168320))) (node (node (node (lf 1679493) (lf 3440955) (lf 1679493) (lf 1679493)) (node (lf 1053944579064430763) (lf 136351522422836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7896134315035445444742) (lf 62129454243941)) (node (node (lf 118209782161559) (lf 3506539) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396149973103861798) (lf 123159664394326) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6376005711) (lf 139104396091597)) (node (node (lf 2214846491) (lf 15436128358) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 999917878962077846) (lf 827445)) (node (node (lf 56628540153895) (lf 14362484822) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 139103322218709) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 98966247473176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1597507) (lf 69825364418591)) (node (node (lf 270353) (lf 3457353) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 117660227125306) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769540) (lf 136905372803303)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023607) (lf 136354475212896) (lf 66524816023607) (lf 66524816023607)) (lf 62128917192783) (lf 69826438291503)) (node (node (lf 53328528793629) (lf 12482723847) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665325) (lf 119311441764505) (lf 69826438225983))) (node (node (node (lf 1105927) (lf 3277089) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 98967321215016) (lf 92919941079177) (lf 92919941079177)) (lf 97926681115943859833552900) (lf 53332555800609)) (node (node (lf 1269907) (lf 3359067) (lf 1269907) (lf 1269907)) (node (lf 62125695688749) (lf 126456722931776) (lf 62125695688749) (lf 62125695688749)) (lf 129207314784459) (lf 59930564976683)) (node (node (lf 120409073885339) (lf 1187845) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 138554169589866) (lf 136901614297269) (lf 136901614297269)) (lf 1745091) (lf 9372026984762365821102)) (node (node (lf 8265006124671624773776) (lf 15435874311) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244511) (lf 51133398212635) (lf 17114800353))) (node (node (node (lf 7379382255801213173892) (lf 3211569) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 100067638165556) (lf 58827831861283) (lf 58827831861283)) (lf 56630687948871) (lf 1612345848116068390)) (node (node (lf 30238650343447) (lf 3424613) (lf 30238650343447) (lf 30238650343447)) (node (lf 33538661720085) (lf 139651399532616) (lf 33538661720085) (lf 33538661720085)) (lf 14832738507) (lf 68726792478821)) (node (node (lf 6241624093) (lf 13422862408) (lf 6241624093) (lf 6241624093)) (lf 7084382990303170461848) (lf 121510330671253) (lf 16175194289)) (node (node (lf 55528894308389) (lf 12080783412) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 53332555816989) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 105565330604086) (lf 4094042157) (lf 4094042157)) (lf 40136939708425) (lf 66528037642343)) (node (node (lf 7895918115861830975622) (lf 3342703) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1396149973036613654) (lf 131955757547606) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6375989319) (lf 1080994218401956012)) (node (node (lf 4228112411) (lf 16643981317) (lf 4228112411) (lf 4228112411)) (lf 103366643761306) (lf 48934106603545) (lf 8120901689)) (node (node (lf 56628540203047) (lf 15033573472) (lf 56628540203047) (lf 56628540203047)) (lf 35738356162593) (lf 8265136760400524181660) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 109961363914776) (lf 26940786663461) (lf 26940786663461)) (lf 1450199766641705027) (lf 140202699612367)) (node (node (lf 1319057) (lf 3195211) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 7969822190145161560200) (lf 3539325) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953542185) (lf 15704342628) (lf 35737953542185) (lf 35737953542185)) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 35736342732825) (lf 13422362631) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021021) (lf 123709622493385) (lf 1720444884026638398))) (node (node (node (lf 581639) (lf 3211559) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 109962437656616) (lf 128105521160357) (lf 128105521160357)) (lf 918844288368394372) (lf 12986944728738600452128)) (node (node (lf 83418980840616371656237060) (lf 3539291) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (lf 1053962173263995074) (lf 131407546245291)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297257) (lf 139654083887216) (lf 136901614297257) (lf 136901614297257)) (lf 1761427) (lf 62129856913489)) (node (node (lf 2886000675) (lf 16107233392) (lf 2886000675) (lf 2886000675)) (lf 69823350956087) (lf 12765570287955624935450) (lf 16980582593))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 128108608413863)) (node (node (lf 47830836371475) (lf 3424615) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 14227898452) (lf 101716973625493) (lf 101716973625493)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 1540282755513507910) (lf 1024121)) (node (node (lf 774711505958748292) (lf 12483436602) (lf 774711505958748292) (lf 774711505958748292)) (lf 105015911309471) (lf 53332555767837) (lf 3252619))) (node (node (node (lf 9961593105864873607174) (lf 3473729) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90673421238059478307651620) (lf 119858981978166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 99135754527523827993837576) (lf 66527500754985)) (node (node (lf 48930482233367) (lf 3457393) (lf 48930482233367) (lf 48930482233367)) (node (lf 104465954168998) (lf 123159932829786) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 69826572574827)) (node (node (lf 10805829787) (lf 17046683653) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 66526426882121) (lf 16711884985)) (node (node (lf 96218610196643) (lf 15436226662) (lf 96218610196643) (lf 96218610196643)) (lf 96716463925156082222497824) (lf 69825498701915) (lf 3293453)))) (node (node (node (node (lf 73733) (lf 3162395) (lf 73733) (lf 73733)) (node (lf 57728185999399) (lf 123155503644696) (lf 57728185999399) (lf 57728185999399)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 138550948364346) (lf 16040468655) (lf 16040468655)) (lf 58829979639883) (lf 132506789159081)) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119913) (lf 17046683748) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573321) (lf 131407411994799)) (node (node (lf 87045020344130017658339344) (lf 14362001415) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100905971885) (lf 119311307448473) (lf 17114718399))) (node (node (node (lf 1630343) (lf 3424553) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 123156577386536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 43435608825923) (lf 8302034753247350751392)) (node (node (lf 117108525703317) (lf 3408225) (lf 117108525703317) (lf 117108525703317)) (node (lf 91880723694654925561987088) (lf 119860189937736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 1744981) (lf 13577312605488510992464)) (node (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 14832853147) (lf 16712081633))) (node (node (node (lf 1286289) (lf 3473719) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 12080414772) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 127558852591782)) (node (node (lf 84023517546408279781031942) (lf 3359083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101167217803412) (lf 136353669906516) (lf 101167217803412) (lf 101167217803412)) (lf 8707854109071898132676) (lf 132507057873101)) (node (node (lf 14832345237) (lf 15033475168) (lf 14832345237) (lf 14832345237)) (lf 1414164371881811994) (lf 12617996333166656798742) (lf 1024101)) (node (node (lf 30239321546787) (lf 13422960712) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833775) (lf 139103053766869) (lf 3449251))) (node (node (node (lf 1302663) (lf 3424579) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 128655075131446) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 62129454227497)) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 104465886920854) (lf 131956025983066) (lf 104465886920854) (lf 104465886920854)) (lf 14966972619) (lf 62129856897103)) (node (node (lf 10671579287) (lf 10200743943) (lf 10671579287) (lf 10671579287)) (lf 35738221977629) (lf 53332287332377) (lf 8389500989)) (node (node (lf 127005338443943) (lf 16107315312) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238511067168) (lf 69825498701903) (lf 3244303))))) (node (node (node (node (node (lf 1204357) (lf 3490067) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 17046683665) (lf 127005875364007) (lf 127005875364007)) (lf 12953559225) (lf 69825364451407)) (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 105565599039546) (lf 3288719403) (lf 3288719403)) (lf 128107668906181) (lf 66528037642281)) (node (node (lf 84122774184073) (lf 3473785) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136309) (lf 126458870415456) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 14966841503) (lf 12080701492) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 66526963769369) (lf 16980353213))) (node (node (node (lf 1220741) (lf 3408159) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 136349643374616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530505183301) (lf 53332690051161)) (node (node (lf 1220755) (lf 3473751) (lf 1220755) (lf 1220755)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 1117024664621220008)) (node (node (lf 10404368998033204142098) (lf 1105925) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115288719541) (lf 139653412798566) (lf 106115288719541) (lf 106115288719541)) (lf 8855446076609906933904) (lf 9372026984762366017742)) (node (node (lf 123705863938201) (lf 15033491552) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 9150593986187843141784) (lf 17114833121))) (node (node (node (lf 79791760605864921497911300) (lf 3260715) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58826892337187) (lf 136350717116456) (lf 58826892337187) (lf 58826892337187)) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 131954818023496) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315628109) (lf 68727060930667)) (node (node (lf 6241394717) (lf 12885426181) (lf 6241394717) (lf 6241394717)) (lf 136902151184553) (lf 14832804037) (lf 13577312604388730732592)) (node (node (lf 55528088969251) (lf 11274616849) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405487) (lf 53332555817045) (lf 1144050660901912768))) (node (node (node (lf 1417373) (lf 3506491) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 8486466154191170060422) (lf 66527500755045)) (node (node (lf 118209782145171) (lf 3539307) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396149973103861782) (lf 14362116182) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7449747535) (lf 139104396091565)) (node (node (lf 2214846487) (lf 15704342533) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 1777753) (lf 696373)) (node (node (lf 30239724199971) (lf 14630469649) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588483047582) (lf 123709890928797) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 100065759117336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 401425) (lf 3490121) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772715033) (lf 138553498501216) (lf 31339772715033) (lf 31339772715033)) (lf 53331750395977) (lf 110621361574202983892762670)) (node (node (lf 35736342749209) (lf 12483354682) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665309) (lf 136904298930391) (lf 210015244632158))) (node (node (node (lf 73735) (lf 3359011) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (lf 112713432342723) (lf 53332555735073)) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 128655746220096) (lf 35737416622121) (lf 35737416622121)) (lf 129206509461699) (lf 1630363545496281162)) (node (node (lf 102815008776339) (lf 1089553) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288719529) (lf 139653681234026) (lf 106115288719529) (lf 106115288719529)) (lf 1745043) (lf 9372026984762097385646)) (node (node (lf 8265006124671490523280) (lf 15436144742) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956091) (lf 52232909840411) (lf 17114800321))) (node (node (node (lf 7379454313395251101828) (lf 3309873) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98530627489893313900199942) (lf 1612349146650951718)) (node (node (lf 47830836387863) (lf 3539301) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608667668) (lf 117661971955796) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 59930565189709)) (node (node (lf 10805813403) (lf 14227767301) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433594024) (lf 990910679573102740) (lf 16175177961)) (node (node (lf 99517145063587) (lf 12214255633) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372703) (lf 68725718605909) (lf 3195139))) (node (node (node (lf 253969) (lf 3375425) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 109963377180726) (lf 7315267629) (lf 7315267629)) (lf 48933703852103) (lf 62129454243913)) (node (node (lf 7896026205551422750854) (lf 3375473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 136353804124246) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 1135039063399170220)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 53332287348809) (lf 1693419987324829752)) (node (node (lf 88858040197222780681601030) (lf 819217) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738222010417) (lf 9298167940976811278492) (lf 3195149)))) (node (node (node (node (lf 1597603) (lf 3473689) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 1450129) (lf 3342667) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 16107044964) (lf 35737953542169) (lf 35737953542169)) (lf 101553310987325458780586000) (lf 140203907735759)) (node (node (lf 53328528777241) (lf 13422878792) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138605) (lf 136904298930389) (lf 1720444884026638398))) (node (node (node (lf 1122439) (lf 3227943) (lf 1122439) (lf 1122439)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (lf 954873085387358340) (lf 12986944728738332016672)) (node (node (lf 99516071190675) (lf 3178845) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672361) (lf 139650862661696) (lf 62125695672361) (lf 62125695672361)) (lf 1053962173398212802) (lf 130307900137643)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614297241) (lf 138555109113976) (lf 136901614297241) (lf 136901614297241)) (lf 1794243) (lf 62129856716849)) (node (node (lf 1306066984232058915) (lf 16643981319) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823350956079) (lf 1558296054712582170) (lf 16980517089))) (node (node (node (lf 630789) (lf 3359031) (lf 630789) (lf 630789)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 131407143297191)) (node (node (lf 47832446984211) (lf 3457383) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 62129722662957)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 12617996333166656798742) (lf 991333)) (node (node (lf 810742502000967812) (lf 12885426193) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551866551) (lf 68725987057741) (lf 3326211))) (node (node (node (lf 1302673) (lf 3506497) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 123157516910646) (lf 11879686315) (lf 11879686315)) (lf 99135754527527676485877768) (lf 57731273269289)) (node (node (lf 48932092846103) (lf 3482023) (lf 48932092846103) (lf 48932092846103)) (node (lf 104465954168982) (lf 14630551642) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 62129856929871)) (node (node (lf 10805829783) (lf 17046741118) (lf 10805829783) (lf 10805829783)) (lf 35738222026781) (lf 48934106505241) (lf 136904768684216)) (node (node (lf 100616656707747) (lf 15704342545) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238779568176) (lf 53332690001999) (lf 3326221)))) (node (node (node (node (lf 172037) (lf 3195163) (lf 172037) (lf 172037)) (node (lf 57727112241161) (lf 10201366552) (lf 57727112241161) (lf 57727112241161)) (lf 1630403) (lf 9371954918371161194654)) (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 139650460008506) (lf 11745452199) (lf 11745452199)) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 50029859659795) (lf 3473791) (lf 50029859659795) (lf 50029859659795)) (node (lf 35737953443865) (lf 128658296356966) (lf 35737953443865) (lf 35737953443865)) (lf 123709085556937) (lf 140203773485263)) (node (node (lf 88521357631641) (lf 14362402902) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 136903762026649) (lf 17114587327))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 11275108392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47833655337027) (lf 7315693605)) (node (node (lf 117110136316053) (lf 3440993) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494582086001678942224) (lf 123158724870216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241755211) (lf 129758144315562)) (node (node (lf 2214830107) (lf 12214255621) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 12544200349672429617172) (lf 13577312605488510992432)) (node (node (lf 93469629776035) (lf 17046683655) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705567) (lf 14967070875) (lf 16712081601))) (node (node (node (lf 1417361) (lf 3506487) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 87421443301523) (lf 3391851) (lf 87421443301523) (lf 87421443301523)) (node (lf 103366241058964) (lf 138552693194836) (lf 103366241058964) (lf 103366241058964)) (lf 1695823) (lf 132507057873069)) (node (node (lf 14832607389) (lf 819205) (lf 14832607389) (lf 14832607389)) (lf 1414164371814563866) (lf 1540282755446259734) (lf 1024085)) (node (node (lf 56627600613411) (lf 14227767313) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833759) (lf 139103053766861) (lf 3482023))) (node (node (node (lf 1433735) (lf 3178821) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 131953610063926) (lf 11879686309) (lf 11879686309)) (lf 119311039013063) (lf 66527500738633)) (node (node (lf 84628054252196339615170568) (lf 3375481) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 62129856897071)) (node (node (lf 12819095707) (lf 10201653272) (lf 12819095707) (lf 12819095707)) (lf 68723839311925) (lf 48933972287513) (lf 68726792364093)) (node (node (lf 127005875314855) (lf 16643981329) (lf 127005875314855) (lf 127005875314855)) (lf 11806208974138999439392) (lf 69825498701855) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c3f286931112154a1f5c663004600745ef869512962e444b1437f91a22464444400381ea03440638001019e2ea449f80030eea0dfc0cd8bce86ff007c00e810310221f9448b837f128e1ed43d7897112ea2ff45f0437f803a007c08188150fba21cc40887e5122e0bdc1d383f917c225d43d183d712e20de44a14003927e000c0cd89470f6a1ebc199897112ea17e43b0893b0eee198c3d789750666008400e8bb1170a0e9c20081db0f260b6448b822f0fca24dc41d82268007007400f8103102e1f7c41f88150fba22fc40887e5122e24fc1bf89470f5e1efc199897512d21ddc60185f912861e4c31b878f17820ef428a86fb00062f2c4a5437f803a007c08188170fbe20fc40a87dd117e21cc40887e5122e24fc010853f1276214c1bf89710f621e8c4b489750bf21e4c31b878f074e0edc1f5850d0df60bdc0018bd28a7f008400e8bc7170a0cb41d381db0eee0fe43318371044e0b64117893681eb254c00080c701ea03cc29f47d58046007428a866f174d14fe011801f101e251c3e087b50f5e256c4b889750a52253c2e9853f113e1f6c45e87d50c65203e493801b06160c5c18f893f127624dc5c281f7169d1606385878e81eb254c07a89470f6a16044b847d58bea30322c0c5291779154e4a5851508f103d64a9800101ea253c2a9895b0f661d7c4b8457f865a1dda2a9c023003e00740cd810310261f6c44f853f0b8e303207ac52912a5000607a855300022e1a07bc7e3108500064a98001128e16045ca40dd920a20f2000c57f127e254c07b80f5018e00044928bab074e05bc5e380dd1276203c3ea87fd17460e9c5e3893b125624941db83af00ea250c26f8b9905ee076c19a893710a21f9448b8bb70f1e1c044b48bed0f7a256a5dbc60718192146010801f003a20ec428822107d60b3a5dac187054a0f925d5cb8d170a0cb42b387770cc6076c4938021003a006c5d58937044e20f43ee887307f20dc416c81b9169d15fe4a980f701ea031c2bf83b517ba25d22bfc567176e25d42bf87ad17b61eac4b1895b12e225a42c2894b176a24dc5ef8bc4976b008400e8bb503ca2f225dbcb8d0ace008400e8bab126e2fb44ad87bd12d20aec1fe886f10e61f943ee8917107a2edc115868912952eae2b38bdf1296257c2c28baa981f17f43cb4c0d8a62255a40cc6e5103130261e88bb0972f2e5c4a34b919812111c5c888d898171bec3244c098cc6076c0ff869f12c6252c223864c979f2f3c4a34c078df619943254c05888e1552601c3c505ed30060ff865a97ff0f5c1b54be18bf21e4a2a9c0d1127e031c2b385790ae615dc2a980f712da256c4a587b317c225c45fec3a7178e2f125f0c7c10f661ef43d6894712e225a44ba8793122e1f9443783f907fa0dfc15d8be112752fee22f865897f31e3c5fbcb9f1175214e010801f003a040c167885310252e8e4ba8bdb17452fd6152808897e71f7445f4bf183b62e12273c4e70f1d2f2e010801d0cc61a7c5e548539226214a2bfc5670a5215fa465c91311952066373806c8c23231440c45818b0215f44ad87c112d915fe4a7857d0afe256c4a5861117e12f2611382bb107e2f241fe4bb7976e1e4c4b185f117e3117c2b24bef8e0a193a5f6c57d17292fae48e87dd10b60b925f4c85717cf24644374be58fba240a40ec90d10392f765ee896d0a521eb44a7857d12b52f8e481890510e52f8649b8bdf8d3e2e925eec58117292f6e3d387a312b6161c4b64bd98f2613c43c84bd7876a0b9240fc90f103d2f3e3da8bce97ab1f9448b879297a70cd4110893697a30e441b54bcf92e22f363ae895e9797089c49b4bc98fbe21d25e3c32d05ed2f163b0893a97871f7c41f4b978ec22e5a5e0c7bf0f1e1c044b44911922624425dfc94f0ec6257a5dec75f129d2ea64ad8ba912bd2eee2c58776977307fc17c4bb78f7a1e4437d8968976b19c43d58968976717d43c94bb1864e0bda5d7c6f10cb52eb619482f89757256c5d4c75d0f6625c25d3c6fb08f21e445cf8888974b0d043bb4ba38ec225c25d0c8ff173f246448b4b9d920a23ca5cdc4450c91000e4958003124a01d40f987fd106f23f441b4b9985fa24b449383d507a602225cbc7b512e12e56294894e9727223c4204b9188ea223e3f0888e971f2294482891c8c0318042268554971b24ec5c5c76512bd2e262e285b0970f25b43ab895e970b0cb417c4b8388be1a4c32e4847904623ac4234b81817e0d0c3c382da96f3140c5bc4b7f84be1b025bec6c50d612dee0fc86950cb9237648c88dc96f30aa40444b778446234448c883a96e3036406b8b7096eb21745b9c8f711ad2dc60f581ed16a72d4c0024b6f8876141a5b6c0d105cd2dae0f282e496d3177c0364b67872a2d625b2c6bb0d820a14267806c8ff71fec3f7c05b0fa31f443f74b638de6192a3e5c7cb00092d86002805b0f9624343f64b5f85ca23fc5aec91910ad2d6e468864896b31b8c370806c96af0e1c1b54b5587761e425a9c0750f9e243c3fd4b518ff601d25a7c5330a6a00625a6c45f03fe19725a5c52d0a5e02fc00c8b49839e0b725a3c75715550c6618c8a6c968b29b45a1c321145d2d065a08ae50b062aea5a0c5710aea2afa183c307061a2942336c66d16322c8c3328b308cdb2d04589866d162d2d06333867916412cfe573857116092cf63ab875915a9) (ReplayFast.packedGroup 6 0x2d92375c0750ff21f9a374c6e900d61baa441c90d110532e60ff82f491ab241446a864a996f19f46164cb587760d72659cb550f2232c61d78a6c990b081417e4be780d2019c37643e381a2321465543e187c6020c1f048a18616066c61883f917ce2282657c60d0f2532b66348b54995703442bb855a9953235c3c84ca791aa241448e8790994b03fc07e819b147a010455f475388ca13d42818752846b17ac2f4806c846708d41198496994717dc31b84e30aa9101e203840105e90e86034806b0741328619b80e51946044c2428ca09947055c0d6817905ed32862b282f705f21e7c5da4c9f830e0f9264ec5150de619bc363873c99370b7416c815b018532661e780e305ed325e1848c5f87520b925fac03b17e931463b3876515a91fe648687f8989b2bfc2cd8abc81eb258407a8a5c986b29743b38ad488631a642184bc985761d1a466c9051199017602e8c5f0bba30d240ac9051029235e46b891e91172414445486190f6218202ec9f1178a27c402e8bd297432dcc45344318132024c4bd807b092a125c2188468924b2e843c74917991e21d2461c919122e1e3a02ec05d0a9b14a44f2405d9792317c2f289ed13d21e8c50485f50f6a27643d889fd0f0e017404c8095012617144618c97123a246c48b89051226246445288af10de16cc08b8c4d188227742a6843b0abe15540638573138a044c08787731249153604c80950126123c24a854d0d3e272415d83fd0ee604546284c418ade310264bcbe118663132461c5f511852f2662f85e513da27a43d18a090bea1ed44ec87b113fa1e1c02e85c50a5227945e48c9713ba15bc28a8631118722f44618913118a22bc49085b317c2045c6264c9785fe026404a8093091e12542a6869f022a272418f89c4979327c421d8bc913ea199437d87dd18152f2617f805f126225ec03d87770d261a5423289c9002e0c7c18a81d5138a2f244e64c9598e62732649cbe50edd324637d89fc989b0e9c1d78c4c991f23dc47a4c8d8a2a11ca640c3af0f21017602e8c811402165c61a4c8b8df6111c644c7df0f1d321e068830b18620ed4642cbf305cd30be6178bc69907004c00b853a9903320402e47fd8ffa01d2640c7550eb228142f289e080bb017403085410bd931fe1968bbe98fb111c63dc555114e235e47b88d70c9131e65fb863298ef0eec3c98c3d05cd240e481876e98eb23144614c73812a024c1a1859f18c131c60cd8c3118df18cc636c7d5117531ae37d878e98d31cf4633c91718cb24644774c638eaa2812630c0bf0229317e502875d13e1317619687611399316e3bb83330f89316604a809301ca315e19b811298ab1bcc3244c538a2a160c31847e18fc2230a627cc4f14010d3e1a780bf06a131460cd89c4989f1d5c4f84c4d86d627523eec8d50fba24743c74c4b8132024c22f86930b221252624c5910eed311e0cd8632988b07943254c438af6310628a8630987f0ed45f5880e987b247442dc90510b530ee48e8c39920a23523f0cbfd0fc223e25f9c8a9118a217a481cbf312050b3e0e682ce986f0aec1144c3593c21d8c4f84c3380ee01740568136986303442ac4c2f80ee25ec05580ec985b0aec39f4c2b812e024c19a8b9098531bd43c74c278a7204d2612c33505f1308e1b88788984308143304c1f840a197260ec19b0aa5306e3db86ed0f1130661d78bb290f3248c1fc87e38fc621e260bc447182b1c143244c138bf21e3a608c75d1409303619682d89807145439e4bfd8a2a1d1a5f6c09701260cd41204bdd8e0a192a5edc3250edd2f4e3ab8a00979f109421f8474979b03445e5c3a905cd2f2605f82dc978b1d8c4f04bc18f6227f242bc857123220425cecb9d10292efe3b289cc977b1bc432c47cf921e1f3a5dbc1990ff71fec03a4bab8876156a5d4c0d10ab52e9e223851517471cf44778b5b92322d6a5ccc19307660ff23f6c37307f11f363f6805a8f971f343e54b97849209342d985b1023a048c24f849b16c11e561d78794912724344494b958832132c21c42f183720bc416e4b9183fe08fa5c6c4d708712d3e5a78b87146a19f45604b878d1219ec51f4b81959a1a0c58e4b4f969e2c5a5b4caf30b162b825a7cac70d0629125a5cb4b15861a0c5204b4b8cd219ac51a45e18bc22da2496c39b05b524ae22e8658924b153424b41f583ea08f244fc1f705f1223647b888c90a3081417c484387762f8241fc1db05f11f963f288a10aa91f664b687d9171920f63618742902717e4407c3b50f25200e2fc8be10fbf2e3c2aa47db920a22923ecc00112661f642cf8bbe8fb32efc00089330686031c4968927003602fc08887d91696013a3ecc3430eee02fc244895f0a9e1d745c089708fab2464450453f857608aa273c18b022503d61cf839d01e91396223864887d7139427340f58dca01b2079c38705b100060008b86800701d43ec88028003031c07a80d1127e000c00080f307d614fa2a9c5150c6d0fae1f58bc7170a0e9c2a989470f821ed43d787bf12b625c44ba89690bf22f8448b87e5117618dc31985150ba6252c2cd894e8aa70c7c49b81ff12c62ea41d38bcd12e21ec43d1896912ea1f544a5859b177d0fae1f5853f92760c5c5cb43eb85fe1ddc3318927004600745e38b85074e0a941f58937063e251c3e087af0f7e10044ad897512d20b645f081b9122e)) (q (ReplayFast.packedGroup 6 0x1f8c4914d3b85760c541fb4d3987760b9a69bc91b0f1d34d628184649a670efc1de87fa84eb072c1ba82b5049209d2698c12316c134be28a84769a5b024404686369a572c1457385f315ed27a64f48011001a003c431490f8576243a13ac6d104e934a60ce87d71059114601a84e908a2221e00288869a4f29642f98a56903f207c5a84d2586ae16ca690cd211a462bd43018ae49a4717d42fc8ae29a432c4457985f3160513de27b85010929347e519867d156132ee12f8cba9a3b144c28687fa9a3703041cc82da9a3303442ae4d179a2e28bc1928a0e9a2f0c4c1888a0a9a2b29f43668a789a272c442e58b029a230a8c15381be9a1f080c3304c9d944a288464e8a149a1b15dc6184d0b833618d24deccb1137934261d783bb14d932c63c989b91961334e59786cd1639302e4dc8a7f185229f24e0c6f30d5d26f6543880f14d5263e4c78b290d9a2c5a4dcc3bb0f2526d628a804108ed26be282872f1357020c311461f8052009c16e461b8c3e021430d49a7810201f4311474b8e961d3c35c49a3830a03b24cfc99f1346160c2c48a1c93472afc2c38a14933f2c345138585159125fe219848e92f325fc4bc499b8cfa1a1c58c404f8126013a4cbc993145e0c2c5054993863e0c24507498f8d8e1b4c58a498b960a161c50f4987960a172c57b49839436034453a497f92fe2b942bc8a1c92ff15c42c38a1892f7218c2e588b8928b004c4a244818cb6198424086a692f32c345778573144d25ce034813492cb00f401d866092b31994520494d94f20cdc50f4945817224e616e82db12630a040ea492f8b3624a63498776924f0ea418483f692331ae413e86c09227066c18f83fe921f0ea418481e505ca2fa41fb490d8cca302a00cc96b003124164aa891291fb254448748f792922432475c941120923164b988fc9173257447b48b392de23aa457c977118922b64a688b8915324f44594895926a22ba43ec965115921ee4b088a890db24e444a4869928a21f2431c95910f50a5e498886c84ef24bc4344037804a00da016c9290059006e00d886281130a5c13b404f804a013a025c02500950136012804c808b022c02240438116010a023c08b008d01160178044808700bc0214047805e011a008c0110111003e0078088801b00340444019936a0062489c99f0031243e4cd8018921b264c00c49059316006247ec9bd003123de4d3801891d726e400c48c59382006245cc997003122ce4c38018915f25fc00c48ad935e0062454c9ab003122564c1801890fb263c00c487b93460062436c97b003121a64bc801880ff01fc00c407d80fa006201ec03d003100ee01d8018806f00dc00c402d805a0062431c927003102060408018807300e400c405b90da016a002c86d000901d645c80748fe723ac3f947d791d61f5a3e9c8fd0fa5202e47e880a8fd723f43f54849921e2252422c90f108920ce4868832901b24344064415920a1052050c905014120c648988ae905f244c43148079232201a400c919100120ae48c88ac836f21ec0db417390f605ca414c87b10d1206e43d881a900b231440247f7918a1fda413c8c51165209646288a884eb23dc13a441590fa105213ac84904e906de41881b6900f20bc0db4173905605ca402c82902e5200641281728fff209c0b940a1900a02823fbc807014101d640080748fe71ffc03a405b8fee016a3f8c7f100b51f5e3f9805a800b1f5c00247d38fa600125b8c03116e11d4e01e87528863166c2184c998696334a198c33119310afe04782be833b02340ce40b3803e02ca06dc03101b507c601981f083df00cc0f741f3806607ca227c035089d114e01a845288a300d4228442b804610aa28bc0910a2d011600e80448087007402140b5803e02d228cc0910a31011e00e80469a0f0cf40794277812e09da62cc59318b130ae34a8c2a971b00ac5c645278132149a234c03d08d1119601e846488cf00f42334437805610da027c037009d149604c85248187009c06140c5804e0312163c097058d06a604a81a8809700dc02541af812a06ba026c037009906ae04a81aa96f300f45bc40eb807203aa076c03901d9083e01d820e841300ec10440ef807203ba164c0970591076601481d8835b02540d6420d80760832108c03b0421082e01d820a887300ac21c4435805610d20ebc02903ad075601481d4972b00ac5ca4d05839e074c131427784ee0b22681c19b062e0fe2680c06b074933fe633879099fb0e9c3c84cfb860a2db267ccbf70c6d238e47b88e299ef012408a4cf588761972660ccc115ad2156482885491bf244c46f4cf38dba1b7c0364cf184ae0da23fcc7f900e933be13e8262885b11dc23c840f085933b614a829305c933ae2ff87928feb016c45c87f499d3180c2aa4ce78b962b4247ac8f511ee2302672cadf19c71d7456a4ce181a20c141748bf30ab91f4644684768f9f1f3c00242bd857a016c3e8884c99bf1b1456c4cdd8a12336e21d849499b306f41b44cd78876196266acc670e7d334e02485a5022533460688a16999f2e3c6184ccd84f20da20f5c1eb0c95332e28f863c99931c143c74cc784be0da2662c811020132f665e8adc9987314452a4cc18cca2b52452c905114a1562632c73d11a331944684c498d3e312246ac91d0df6199446a4cbf8d3e1dda65ec75715a932ee1b7836902a6) (q (ReplayFast.packedGroup 6 0x2c0048007005224d442d88731c7a25bc16e82df06820d0c1b8886d112a0fe41fb82bb033625ac3de895c926b002c00480071c7e25041738025127a009c0058009000e00a416e8343112a034448285291c3d019645987550eb23952012ce29129225047158977076a019449a895512461f8c0124955928239644aa8e29129238ac4bb8dd31026257249ace5912aa374c4ae8e2b12ee38a44a48e5f128101960058009000e39240328e571269397e42d891d10251fb615d80638a2a1d12012c9411ba6019449a8e2912920c040318027004a0b9c063810f031606b40bc81750fd938ae032893500160024003876711fa38ac2cf8e489c57001c00580090ece23f47248dd30f4600aa3f6ce2912922504180800b0012001c1fc87ed06e238aa72cc00b0012001c72c4e5b84ba0dba729cdbb008538ce14f86ba9c570dac4344d8785520f9a1d9c3010766036417341c98392361a305c60b088615526e9cdd31c551fb618083a90fd9388637a87909ba7019449a800b0012001c29e8dd31c6536260bb80ee90c71a543bb40658016002400380651c9117be2fb8d8880cb001c004800b1c66002c00480071cb638a44a4806512ba25040058009000e15cc3b388fd0a56218c2f98c871c41019600380090016394c719402b80c60194015852b0bdd0f0e38387f8819b0f0c06682e69cbb17d43c985b3074e045c1b5486b8fae21aa6e9c0070016002447e85991ba5396e4828e598ece14a447e4e578b3e38aa729c7670016002400388fd0b2e374a727c86105d1390e06c85589c53393c49e800b0012001c71488b3001600240038e531c85393e0058009000e3924714c009000e002c71480270052393a72acdd31189394e01380291ca30e6c16f4e4f867a0b72726c75d1189392e1c38368981f1c04607414587fa05141fb4c238d86308a724c75b116532263058c889c8f17cc6204e458eae22ca721c7551189390612e86ba9c7f22cc71ec75712c138ee44788769c73196432e8715041138de15d82229c6b0aec49349518ebe2542719c761118938c62238c549c5f045408881770359310e6028c6d188538b63b288a89c571d9c4a84e2991521d944b04e278f462312712c65b0cc2388e34984649c431e8c4bb4e1f92a21d8c4b04e1d8bf226f270dc3431c3302fc16d4e178ab638565d0864c86ff0dfc23b4e1383ca03442238677008232ac45388ab1786206c430822902020fb41754e11883e13d42344e0f889611345a94e0d873a0e7c03645238a46125220bc41708d1382e0688a2a9c131d9458e4e078ec22cea702c36b04f60dba701c379121d38061b5836d054233ba1c1c383032a0ffa6ffc2e71bde0ecc3fc4dfd865a2e1417a80a307aa03b26fdc32d065625e225ec3d706d110ae25e842a9bf327b4007800d117137de19682f489db00d43f784ec9beb0cec0794df38c2e1c8c3d04df182fa03aa276c4ed02e22d426f7c2e705220ba26f6c1ff066a08f26f5c00f002200e22c0c6070b0100ae013802b0a9d16262c4857715dd37a6048808b08f2276a6f3c6070f1d37963018ae699131c042218c889bc719e451f4de18202377e40d88aa9b9f0c546e74ddd987213926edc78f18521bec58f4dd98fb630c26ebc8990a2d3756048808f0e89374e013802b12a217942a74dcf875e373c69e87929ba30c7418a8ab29b9f0dcc6a84dcd8a522a926e5c68d0eed372618f8d9888a716142294dc7856e1d1a6e2c5c51845370e18f819b07f9370636b873e9b7f077c3254dbd8832132c21a4d95875e36526ddc7eb0fe136e63f188c69b6736cc239443f887e15520a5c199029618ca46bc5290a563482222c70b088a235c2c04db78cc61dda68ec0911a3936d62ae8db38faa22226d8c69317f524a62d2892898af03942c98c5689cf031c273482b905622ea6d7c3af1a770dcc69d4dad875e1e4a6d5c6371aa636a60c887fa9b4717346d14da7875e0dcc68141478ade145462081470c6d369628886c90e79368e08e85b2905b16cc25f85b88fe720c42dc4475808211d20cec19d0fe620b26d0c637098618ca6cfc2070cc1367632c8ae89b3720bc4384453808211dc22984789a5f00d40178d2f13290efe0218476877b0efc1de8b508a17142c22184769b330ebc6cbc3791b2b066c1fc4d93939a0034008800f1151339e2e98ce69b23003c4364d8f801e22ca287c5d70a1d363604e85589b171c145914d898a1618da07fc58b0b3e286200fc01f003a000407f4d87838a2d8204fc09f0ab1361627785549b07182c3ef85809b03298c37d8a5e9aff298437a8a629afb17e42ac4d7b96161bd45844d79837a09826bbcab707522a126bac08b011e08aa146c28d0526088a62cc9d1138a31644f24d73929220645ac8d6e908f1bec556424f824e211c1274d71962e1bd458a4d6f955e1bd45584d6d81a2282a6b5c011001a00ea6b4c04108f1359e36a85130e7920a641489229acb2c1c37d8b0a9ac7223440b4d618ba2143a6afcc431449357628a85850c61114e20784529ab727cc4d687fa9ab31a2c5604d5783c6077c5a94d558f9a354e2e4850f8a1e18c26a8c2bb07ed353e07282f6836708ac11481b303e5353615d89129a9707945ee4d49965214545624d4798ea18c26a2cc6d1881350e6a18ad30ad62afa6a1c5690ade2ae26a0cb8f0f1d34fe5f08d031a7b) (ReplayFast.packedGroup 6 0x27d42188c9080f3159c1718c4f13da279462c858513ba312c4fa86fb178227f4502869918ba1dda03bc26f04e60ffa02fc4c7098a18e2022c7e9008901765e9809500ba198c04989e500be30ac4e4868313ba19f44fe807b00f201dc7438c4f13da17e41968777125224bc2b387b1138a025c4f0405f812a313c4f6805d012627942fc866300be27d433586650cd227244fe89dd066a2fb42188c6313c2075c2b48bdf0b4a1ec44e28097940a066c2e98c791825024e331805f0126025c500829713ea19ac4e4833517da318c0eb4297812e28046158c4b13921a0c4ee40978cc61a04333867f139227d45a689dc8127198c04b8093052e28043408667139227d41948b90852f198c19687770b222774334868313ea30ac4e4405d97a601741d789d5074e0a5c5e24c3383b206fa14bc529052d27362fa878e852f025403b852b0a5e14b4619829706de06f417a82fd066e03b202ec095189e27b403b805d13ea1d5c5008d7d13ca17e43cb891d1872139432589dd03b61d8c3b28c9513c227342cd832d170a2f7c4a280ec9afb1d5c500809505c6313c4f6855118b2066c3c8892118ea313c4f6807900ee01ec298852913d227842fa857d0b8e18ca02ec09500ba27246158bd280bb01746084c738ad235f2617c2f5177f06e40ea405d8f221d5c500891f191e017403c807700f62efc4ea8c2f07223a1a617c7890f621b0c65b89fc977f025403b80790f160fa41a983e5177e1d8c3ab89e1140231cc2948c2e9d271b5c3e64e8f861219ac0f2864b11b621845eb49d1914a247204acc1113a202544e483b5189e27b474789230fc61d5c50087b113fa0aec6e189c5192b1d8c3b28c9513c12f0637d8bc09d1f274403b807900f6313c4f6809913d2204c29889e499ff1bd467f8cb698c7025c0498241037208fa04cc5f5101d02565e980951d2627f204acbd3178a274462789ed0132277428a852913ca15bc63189c50b3e0d2c04a4c638bf20ed40cd8bd50a9b22ec31b409993a20ed462789ed0132024c03c807700f6166c5ef869f1b2612543bb830108760d2c4e2854d0bf215cc5b68bf31a31313e6278e8f1401313e6278c629d6b180c602406180f60184295852f0a5a12cc5bf82969d67010461b4eb182de1562706c2b31c193abe22387e511113ab61f381bd06dd1836067860d0ab136161978cb889e313c46c24eab877205ca747ce8f13e13aa6344853f80820c7c29f4ea787020fda752c6f51901313e3d98c4e9d470ed45b64ea185760ffa74fc3b707720f0a1f9c3f317f93a7616e80a319353a6e13783f68e671b0c399878906e20fda74cc89b0a313a5e3f18d4c9d2b1e8c6084e938f623042748c19b18f13a3e3d98c109d1b19bc6014e6b8cde39aa743c7651b25025604a809300ee3a1a745c7611b250f061e087030f2d3a263ea860a9d0f045408980a301dd3a161d387929d07125420b84969d030f14740815116ad3a0619382da9cff0e441b44e7d8d8a1aba73dc2f900520bda73cc0150185366e1d489271b360d6a73bc25f0d7d39c616e82d902b639c273ac2d91ce70e341c7806c9ce30a1403648ed800623b2737c695174939b61a08343009539ae2bb8c7c9cd3136c0af806c9ccf07f432d4e65956a2a7462f8a828047008c01086429cc7196c32c8459040a00f2730c0b9018204da72fc0ab134539664e2800f0022003444a4e5786020b9272ac2f505f2060c0764e11892e3844249423580ba08d2724cb6b05ca0b9c0f280d114412dae5b58ae89c8b0b740538c9a9c1b0ae43fd4007800e38326f5c0071bd535ae0038d6a9977001c65d407f800e01fa4d3c007134d01f6003807c8073001c01c4081800e020201dc007007500f6003803c92cb001c4b24235800e08d2679c00719e5326e0038c9a9033001c40c45e1800e1782036c00700d92d960038b6496b3001c5ac4b67800e2d9a720c4d9086938fe301878e9c7b132c25948a9915238ce3b2887a9c5b09e41304cad800e32b2715c155026d22ce0ea82d890d321a46e988b2995b1bc437d896510f921a63d1886891730b6c16f834103a921a6003803900762e14475829716b20e7c36d80190dc21b8c361807d00fe00dc4578ded07ce23dc16483b51c560b6c16c815103aa2f4411f87b310d2198c34a869f117221f445686fb0a2a32b2715c007073e006443d803d006e02041a18341112a21b40ea82bb0cfa0b7c06084390f661dd445c8525091e370c4568875191e2ff2714c5f90ad2321a70fc76311f937b66e987b51165374e3ab887a96c317e431849778a3e1372146c1e3051a192a4b7c1cb038e2d824b5c0d101f9258638e8e4092bb05f4076461f8c0630a2012c5f30aa9002e09083ad02e5002615a81cb0445001e003800b0012258471680070016002430f8961004a0cb4722495581d20bf24a8c20b054e38ca41fc0c7107d252630185589283066c07e493d8c061e4a49ac5f30ab1187e4b08009000e002c30f8e2c85231a546f6402b85360b22014c2a50415009e148828907ed00964b0800b0012001c722802b004a24f401380290eea0b72032c39105bd00ae012893d1c5225244a08027001600240038029126a0ea4434806505be0e44462802b12a101960058009000e24d403289411c5225241da87ad12ed24d649a8025127a0bfc30f4935804a24f47148949004e)))) (q (q (ReplayFast.packedGroup 6 0x2a947948aef06660bd41028ae903b614ac3c587c11a422b9457189e3133a254c3618d2515d61c143c7891d123630e441888df17de368c35786b109d2126c1248d329a4b14a4297852d120a3ccc1dd8a73074e0ebc5528f2915de0ccc17a81b9037a14ac3c587c11a422b8c69287b515e134963618ae5077629cc1d78aa50b963cdc3c7891b122220c469287809e6f0ccc37886c1099e39c47894f338a523ce42948f37154a1e2c2958f2915de3ccc2b385970b3603fc5728d211576066c3c9892118ea18dc28a87b115d93cce79985291e6e2a943c5852b1e522bbc3d98d210f26247449188cd0fc63cd42948f2915de1ec457687770cc614bc29689050a562b8c79e8a191c3602fc00387870f0a0b742a781c10376108c2658ae70d7e190c3628aea9e7b1ecc57287b115da03c479e8a731caa07dc51c8f418576370a79ec30b1e7a365451c83711e7f073c16c4f338a523cdc5528f2915de14ac5718f3314ae0d0c1968341143229cc51c8f3d0f662b9279ec09912461f8c6e187b105762bb279dcd951a7a0262799c5291e653cde2948f371e733cc45784f378a523ca43da8aee9e6b295c799c76515cd34d632d8d350cb93cc63ae8ae69e5f096c0074f2d88661a9a795c1d1073a0b7a794c5291e4f1d5c5734f2586da3c8e0bf81369e43030416f4f1f872a0e4c0364f1d89361fea74dc4cf0ddd0d3e16c834f05bd09ce1398e9a9e370c240ee8bd69e333c545324f17826e01b40bf839304a60da278ac75714b93c4e3ae8e698ec2297233ace69147e19d45894e698cce1a04520405d80ba39a2736c05d1cd939c602e8e709ceb017473a400780ba001a6b9c05d1ae532ee02e8cba801f0174007400d80ba0032008c05d0021328602e8ca099e7017467940f580ba03d240cc05d1031178602e85e080970174025404d80ba01325bcc05d16f101b602e806c96cb01745b24b5980ba2d625b3c05d16cd3c461b683691c5705fc7154f0f88ba197a786cb01127a2cea785c05d17da0034008800f007a197a35ec6db0d793c262f98c049e0f14b429782dd039e00e2782c1591c313c0e19185790edd3c0614182de9b1f01740088d8e9dff2cd41da8ab09dfb0ed41734ca98df619bc65440eb8a6a03aa739c05d1ce53bee1408ef982be0e8a77bc0bb06760b6a77ac05d0d26124424685a500953bce02e8b590d753bc602e839507260d8c03685e1095a170a6c8c05d002236426bec05d05f219746be865a9ddf0ed41dd8ab51a0e2a722f3c05d0bc6179c0364eed8576370c514834307ee0dc470c8eeb8ec62b7a774c56f18093b9e3cb8ee59876192a030c6fb00c2301a771c3b50f2d098635f86b905460982770c2a104c13b7e3ae8a5c9dbb1ed47624edb91b220942b785f918093b662fc8c8a9daf079433b864c9dab13ec20e84b29da7005c25782629da31a5432d4ecf81ce0bf2766c01501d93b2e39287a09c6305f47184ec982ae06a2763c12d06d93b1652e8ec38eba299a760cbf717c111ce288842708e50bb61dd82ec9d7f064c68e4ebd84861ac275dc1f904793ae6103865a9d6f1c147474ea38ad217cc3184e958eca2a4a727ca990da62a4a718c0a9026938b618583a91b2d323633d84290af6323270ec6690cca2b1a6f5c05d001a37aa673c6490cd6199452245cf99ce2b4c2e78af49c2707ec17a494181620c5c4a04e0f866a0dbc0de820a9b6715a43328447085214546d98c049be301740078011001a23126ccc493092a134421c4d7d83062de26bcc049048135ae024823e9ac30a9c5f6c05d17d9355e2bb8d569ab70fa470e496f86163a8a394c05d02a201b2393c727010e1ca2450c57311410086010896e9aaf0c247094cdb806a383a64ac0331aad32463798e6a833b02340ce496392c6356a2f7c56f0bdd31fe2bd8d608a1715bc28544518826114263cc66f1c61318e382879098bb1c64330442b882210aa62cc29f1af1313e0dd8e2c989702a46f84c2b80ba003c006801110f923de02e800f001a004447b492b925630424aec0a912b9304602e800d0022003c4b24bf580ba2fd25f6c00f1ad527c656f8b3b18e62bc202ec05d13e12f4e66d8554978b0c9c1e882f49783205406e8101107e089a5dbc193176d2ebe2fa85cb0c612d3621084b2941317e46144a0587ae0bd2500c55d13fb2e3c5f049f981ca0cac17c49f599363a740098e7a93db0de471a49e5817e0cfc16e49e1876a395a4eec1db175d276672788da93ab15c449a49c983760752435c3910f110e1643583848dd71bac02149c584be1aea476c0bf05bd1fa60fb82f48e1f0cfc2ce80bf19ed131e1fc83ff05160afa21ac69f092d0a5e00981b919350256476870e80bb017450487571d2a280202ec05d17a5024e380874480bb01744ec875d0f6a281203dc54f00f314b421a406198761e5a02ec05d13ca14a45e2405d80ba01845e2405d97a6017404a8c2b13ea2f04608406197a6024c4ee8c4f13da0a5c4e285f90aa2025402e80790de2272418f843113fa01ec4fa87051782111c4fc8a050fca21bc6cc806113a901ee03d868d0cb214b423244318d06010418f819b0576145431b88bf118203744458c8f045635a43208bfc812715445e9805d012a2f140498c7f125d0a5e64a8bd2812f167c6e54079989e27b403c85510ade15cc2b489dd138a278419b892f0127) (ReplayFast.packedGroup 6 0x29cc5b58a38a0132c2c5838b0914ee0c6451e5007872e0b7a802cacd0ad62bca801cb2f159a2cd45798b27088e1bcc63d401f803e24ca2b1c56315953fee5528aa1155a31e45584fe386e60d72253c52b094d3e463df8df49b9337246d64dd3965a1c1459249738eca2c6a3cfc33f05b5129e2538b9512e63e747c8879f1ba61ecc8014dd392e62e547ce8ffb094e40146e9838b0f11374e7c8879f1fc61f1c3078dd2a00b25cc5ca8f9d1f221e7c25387b7200714dc2988539134d400600680189fff15ec5724dd3802200346e98d8e863307945b14307860e2a041808ab2860f0c1c18c4973972a3f8c2538ffb1f3a25cc1f28fe98f6a32f24b9cb951fc63ff44b98fe89ffb14dc29c808092e70044006897308713fee2538ff8997b32f43b1875916313fe629b853900fd3fde034806b07453fd615d8aaa9b9334f46e44ff1931e3fdc58d44a78a56129a7f0c259037d0f661ec83db001d129e7f084a7002e10e45ca843700d63fc40c3800f17ea09647fa869f1f3a21ac6194ff7965a1b145994ff59f3a21ac78c4ff390d63e727f8cf911f39352e51f8b13162a29e46318c3b1a953fb656c8a7115462b5456d8ad7146e1bd47474feb8f261e447e086fb1f853f9615482a10d753f862538fe508f6005c21c8b951fc601a47f08013001e04d415485c31fd614c468786231fda3fbe3d98f9c9fdb3e743c487b70f761a8c0e783a09fd7004c09a8fe98f3e170a7f3ca2f1e82283a7f2c017086d3f867f08fe3830e05fc2e14fe1801e2fd415081be9fbf0f7c1ee800e9fbb297c52b8a5b14d2298c5298edb1fad2d065a08ac915de15bc58644a78a56129a7edcb3b165a3cf45924fd98eca2c5a7ebca5f14ae298463c8a529d930b6416f832b1d913e361e887c89f132b6479e8ad68c2b0c9c16c44a7894e021c0428017002610e45ca8069026a18541f28f891f171ed47ce4f89894e021c0428b950026005c21c8069026a18541f28f8f08021e2230ac6150b85129e29584a69efb3f3c59d4c17962a2b9c5898c17158137d67c487551ef9362e19d8e188f873c4c7e547179b162caa34ecb150e0a2c4a253cf8b002e129c34c8436894f3e2c00b866308722e5421b806900d639dc347869d0e2e129c30785bf1bea07640dd886b06da0e1c3e14df580263e343c48df51f313e362f88361037e076c7ea8b3d16563cf459147178c2a1c5c7c64fd59eee2ce27cccf991f9537d6043808505b20b7c0618df506560f9a7c5c52b1f153f4e1a08f3e9fa30d0416c4fcf8eba2c727e6c75d162d3f2e58d8fc98eca299a7e3cb3b15e217e45874fc58eba3e867d08ae69f872c1c2fc8ae89f832cd457685f916153e967d28af29f7f2c9c5568b0715d2290458f8a2114123ef669e8f409f773b6c63c4fb995da2cd45908b291f563ed63828c7a9f672cd45908f3d1651327664e8a229f572c842238ac69f4b2b3459a8b2f164e32445154f8b9f4a3e2c00b83a70cc610e45ca843700d6134473b847b0d261a7c7d585f11f323e6c435878903b20d840df81db1f623ecc7da8fb7962a3cf45894fb580c22b5c3b38a5e9f672c8459487051dcd3ec658e8faf8eca29a27d6cb1115c215a45794fab9cee1c9c2834fa995de17e45864fa58a563e927d3cb3f16313e967c584a70c1e3e3c7d1c78907161f1a253c4a71f1d3e862fc8b049f1f3e647c74f9f9e4e2bba7cecf991f373bac58d4f998eba3e5e3af8ad48adb3e5c2b68a170ae62b4a2b6c5690ada28727cbcae5159e15f450c4f95962e3e4e3b18ada894f3e442538f1f0f113e462e183630f113c666288f189f1f3df459b4f8b8c2a005c3ce8f8b1f1b14ac21c843709a211ec2834f8b8a562e5278ac75b1e293e2658c875d166d3e1e1ca806c9f0b1d7443d4ec79ce63b1a7c1c18302fa0dba7c0c2a507cd3dfe0be80a901dd3df63ab8b1a9ef7073418a82269edf003c7b74f4b80da0e5c7a54ebb839e3aea7a9c5f30ae21552787c7190f413afe0e982e09ca706640cd8e529c673afc1fe4d31823a34c24dac3211aa1184e1ef86130f41158e5248a29166626d45874461840e0bf423085631a1d364e7198d929d9f1c8c787446192aa0bf47678f5308c200e24aac3df12a93de633087130e2a003a7bbc7571639118623086609eeb0cbc5dc4f73878a0daa7b8c76315c13dbe0068011115d3db628281870552003a7b5c3cf17ea0c9c1e68deb05f13da638e871b1bd53d9e07483df190a14cc29a807c9d7b3af41b44f65865232e27b1c011001a003c4824f6186522ee27afc3771a393d763f380469ea3161c3438f511e813d6e6f583dd1ac21e82164c23f047a09fc1644f598e3e1e827abcc9b01863d5603381d4858f09fc1634f538e461c946f54f5197c61dba7a7c3d70f413d365fc863487871c241e14f4b81760b6a1cbc399072e01b27a4c4d900d93d1e360891918b121f629b853910f933c61c98cf09e8b1a7c2cd83350eed3d0e7a18a13061a283a7a1c323062629b279bca2306462aba450caef144e2bfc5598a9b15022c341d485f311413cce13d82649dcb0f747654d258a5214ac7948aef0a5e14b4482878b1e660e9c1d783bb154a29cc3e0833305ea34840ed81bd03ee081451c8ae91a4a3cdc79e8aeb0d761bc4772878e9e7b1c143ee8bdc9e6f19ac5734d258a5214bc29689051e660eec53983a7075e)) (q (ReplayFast.packedGroup 6 0x18e2884ca4f1b5a2942883c33f144d441676384ad0d7d3b1e763806ca1ff226c87f51038e161134324510187aa0f4c40350ff96a214640c98634a1fb023404783fc9b2300346c850f389c61922290c52109b93e1e8798cf11f0d43ee0038788a1f3226428c50f386d60da409690f2a1ef2aa42fc8531154943d60f1870d0c9543ce12b806ca1e300d4019864ca1df12b426e4ea7856a3a9a4e4c279139143b60ba814f035143ae06382f897bb2c845ee8b289ed73dac17b50e996522c246a4873ca1cf238c48f503fa11a320481f85f9154943960658cda89632544872820109610efe3f583bea1cb06f44a84eff8f261e3c77f86fb208d0e261c4827d06d142ee85d8b389e972b2c2238af09b1f0f541e9800e86770cec7a54807801a363a0e2c1c503be201a871c36b06da0a84131501b959a2c440318b34826b14ac80d81349c0b34246bb45bd8b7a3812870cad30a2a2ae286fca3703ca29c2233c72708ce141c7b7800f185637e47b19033171a22b286ec6cd1555436e01e80390ac943663b38a50a1af1d9c52d50d5948a2c8453f81e51f65434e7e68b32a1a31d8c58b50cf98a229543b18a5ca19b1d745ca8b12a19742dc58741358a6e04d2864c33d05b13fee7fd8aaea18f1d7456050c38eba2aaa860c78f0e0a401281ad03515254236846878ea17b1e4c8028c291dfd42ee54083b515654216555880f14f12d165a2830d062228ca802caaf101e29f2801ca5b0eca2c1278cca630ece2b6a66ad00520052e565738ac1163a305c76d8b04971b3b6c272436586ca1afa454d0330f1d140653e83b5155d129e098836e890f30a437a8cd4887314042828660826b04d45c6852b0a722e5421c8e77115110e62958439171a3c6421b869f0d3212242438069172a42f429c8531094e198c86090bb0f6a1dcc3d990c7210a430a863c0c5035a045407690c385ee430c7d850c58eca2982861cfed0ec6352a7dfcfbf164d430678c8b8d217f1e8c3e14fbf9642411c7df4d57964e292c5668af3150a2adc6ab8a2a9db32b145948ed9161142f634984369e332e342958f18a07740ec524500d80fe020403e900ca1772e343e1507396661bd459d4eff9dfe29fa823caad076a29ea750cb29155e3a84521503784be0dba666ce73199a40625c6c52b1719352e53c8aab076a352a817c3871b153fce55586cd155d376e0e781f91bb52e365c68ff302693f860e086429f131d5c5954e3195d228e45528aeb1d6e29ca6edcfe1001d0e8635c905d0e5d04d683290a3206e1e243da8135074240ba09ac52b214640dc8328789073e001c265839d06e21ed43d987b10ee642942538663086e1a7c3498ddb0d261a7c8548663026a3fb43b190431a95376e5e38df7018e38c40ed8bbf0b86411c2f889af1e8e3ecc85c90331f12376c48e87db1872192c8398c7315d142e67b88b1c9357021c4d550b78eba2c1285acb2516362ccc5248ab5150642ce37d8e8ea1633f6453150af840e0bd209ad05d0d72098435f853917c6021409a50ad94f20eec6a550ab9f562bb2854ca9f164e2cd45258ab7121e2a12853c76114d1429685187a320c93a5674a8a4ea14714ac7ce50a196261d9452f4eed87520c2442d88731dd9427e3ae8b12a13b1d74549509b95263ffe3b18a8a9a87350c55d8fff159d41b68368af0a1330b7c16c834301853b065868b4115de3b045b05097961a2b2459c8b4115de3ea45f08b8f1809325e0f28c96a12b038c6f550939a7a3202848cdad108e1e3a81fcb07152240fc55450479a9e27d22c4d0470b1215e455d508f95120ebc550508d8f2640f43829086a1071b1c39f4c0b9816420c54b40a9815200e2845c88f11f135de6bb8a9ea1132a7454885d31515421e54a83af155942160c290849f533ea459c508582fa170a841cc291531211e4238ab0a1030ca416c507f960e139455f507d95d230c4510426f8e8a09bc39e507b942e28dc6a68aa296d72a345398aa507522daa83cca6f180a29ea83bc20105f941d656b8acf15a63ba455c507396122d8c58350719a223fe2837cd2d13d541b657285d3159d41ae42d8864a0d32ac41d48a7ea0bf417c53850678e7e3fd67fa8a3ea0cb14ac65e50639822343c4b25049a0923dda830c0a30071417e1d48aa2826b04d479785050b85417635c82a30d7d416e041872ea0b3074c16c50578eba29e282ac76114b5414e54383b514d54146414835aa09f095435f4e5f85fa0bd41958e5ea09b0eec538504b9a7a3652824c7572085411e50c85751429411654e83bb1505362608a89451b120442821ca93075e2aaa820ca9d075e2ad281fc705190140f654b83af155d40ee0e68a66a0731e946fa50378bba2e3281ac3a9155540ce81986fb0dea2c7a819cb210e0a2ca2818c33d05b540be2958438a05b095c35f502b9fca095c258c6bb0d7e12c4397502394d2298c52f8a532046295a814cae1204f1d9c534502595722b6c5678ae115ae408e2238ca882bf05740af82dea0430ca416e4fd79fae298a7a8c3231ea1407e19582dc894f14ac253501d802200346f88f85801e3e12253c4a7203714dc5c650199ce60b7a726ce4d10f52f8e34c86930e5d26d65f189b4a02f14e403e50159e2a404e58c876514c9404661d8c62a01f1d7c570500d8e5a3042802d00515c135fe6bf8a68a0172a5437d8a9896d7) (q (ReplayFast.packedGroup 6 0x2a345438a1114d61bec2fc8ccf1dc539562b68e0519aa3fac7e18a7b123a1f6c83e4cd58df615b4659891d10b646848ca86fb1966248463a891d0fb6216c66a8a13234e29b266ac85b230e1f6c61c885b0df617e46398d2d0aaa1f642269135179a45da1bfd19121710a1e09a91a5050e464c1a190ce850f46940788f9d0f661ed48c79191026a395419b87770ace16941bf8bdd20363eec7b89195203633548198c81123a30e476c8c7915821994143501b96162a645768ab1158e0ebc8ad4fbb95222a3454b8fbb151133565548aa51ff63b6c55046eb875e32044148fe286ff2bcc59389bf140e2cbc55b8b11166a2b34379866f088e31e428a8cd506fe30e42fb85fb11e6406c15d82b30dd539565ee81351f3a463c8c891a51caa433a8d3cbcd01a231cc55451a58a62433c8cb8f9d0f6646443da918f217240cc8d28cb3123a216c8d08763155629e450f8bcd15cd46962b68a91151a2a645088a6b152e17e46678a08a34741f453d51a1959e2a8c50b8bcd14e144ee1a187870bc244ec3bb82d905b607440848e7a9cab0d0c7ca8e55233f16943bb4e5590d2199472a519d8ec62aaa8cdc763160946663b18a1ea32f0cb464d51958ec62b9a8c3d18714ed44d65108a0f143e199489a864aa327164c3bb51538ec62c727b8cad715c2454c56a8e1d1ee134263b18aab1a1228fa7f6cfed15c146463d18f9ca31f1ec47ce5161903a049a668ccd1159d365e55b8b11145635dc5428a4b22c2365a8c6d18d0cee19bc522518d958e19c451a516b8df619bc8b55183a3060c2c506518b97920ae4729505da0ba313c35f518994260ea45075187979a28728c2d05f14e22a8c50b830b15a62b3c5518a71142e365c5f4cbe9179b0c2c5e6518386020c145094e558cde2b0264dc5390a6e39548ae8c9aa30302940a880c2a2ff0d2c3bb517b949634e45174eb7960a2c4451e8aa916123adc53b51778ec629e28a1c677147d04d62958134a2531d9453150ef8eca2aaa851ca5d0d8a2982832ca5d145a32dc5284135a14a04d281fcd3d1b4d3dc655c8acf15a63b6c8944135a19e04d45eecad70ec62c4a434c8690f6a1ecc6a18bdd15822c747d08c8b15cd2f767b886fb172a2a345448b8d15212e5637d8bdd196521a63d88f94850f45bc5ca8f7110d240fc8a14135850e04d4298906521461ed434f87b31a8643bc5608b1d20862c148ad8ae6a1df428c83287b30d3e198c7b890ef22872a345458a89152243de2fc8db2a1df1ecc3da86fb10d240fe6408bdd923a30e43b19128914b43bc87d48698df62a845528b8d15510a1e83290a30f622c5c83290a30f623e4a09ad06521461ec409a8f950f6a1ecc2988868826b45dc83290a30f6614c45ee81078f6245bc3da866322fe45ec45290b90f621a942d2832d0cc6320448e891b123e1f6c61c88df191e1924325843b03b62e14063903f020e28dc51e8c731471041e0638663057630b43a286c30a1204d4247810705b61e1c00384dd09321b14143914318e62c1281fcad915d631cc58448a5956e2a945518aa9155e43dc81f856922da247406388a4a2f745ec8bfca8d153e2a4c5188a91152e2a1c2fc82bb0d8a121a8bdd17d22f645fc58e9043160a287c7de8c80a2ff3dc41d7917f161233fe3628cfea2ff0ebc640891f1246323c3f18c2d1e821b14511517d955645e63b18aa297bb419485187b522ee1ec43318a99166a2b6c5589033190224743ed8c3917ba076c5c28531018e2bb463987b3161545de83290a30f6214c43da87730f663e54258886990d22a7c5498a3114d642cc5434869a2ee198c434917922f728dc3b18a3ea2f334243b18ae1216629c28bbcb05162228f453b90b31551342658e8fa114f207941848c3e90d32adc5528a6d1466211c68485f903ca3b9a258c7b50f6214e429b84b110d21b845ac87851ce20b6c0dc80bb1ca945d659986fb167545ce58b86fb1639416e042905aa2e3136c377516fa0661bcc5975001801e40021bfc37f0c9145b65c28bc703b60e9c8088b62a2d730e42728acea2d300e45c25167a0c224e2258c4b1170a37dc0c191659fca0f92895c00d2255458e0e080af05b945865f48c969b1302fc1a1859f1b11457e3b28a4ea2bb06e401d515b888e200a8acc4470ade31ea826d04d1515455e56287051599455634e8b1ca2a72b643828ae0a2a32c4c8a7c75d164916ee2f085bb0dc6413a46ec8dd11dd453654c8a31185a2a1a8a5cb2122932ac453f8c971489451e58f8aaf14fa325c52151459612066c511514395ce2bb473e8ae90de62bb2143cad515ae093e3798e7c82cb0fdc1fc828702ca093a8a0c64b162544fe3b38a4ca27b17842dd8918a27717843c3913983a6420289bcab106e6298a395c08501061caa7c6cf8d0f4144d62258b70a2672d9413d83a2a26305e40c18112a25f0b0c205512d9646325c540512b801e004443d512595562c145738a79224a287a894cad7159e139455c5127947e2aac64b8a78a24b066c4b5428996e6323c37f864b05121cfa891c91d10b625ba631c87918c544861218b7ca23f0edc68e511d91be39f288dc4230c85445e88b8788a2330e4443591178f3e02ec5ac511584be06fa889c15702b20b6a882c1d503764412888c74f0f11443e150836a984f309c2e14df9802237e2886c9df085237a2885c091011a) (ReplayFast.packedGroup 6 0x1e4a8d8c0b1020546be8d78ab90afa28528d7c57b0b0a285a8d6ca830ec229323a6c74d047d149624a849309a214928a5d14b1531464e1a19192a3571a7c8d4c34b232535266a48aaea337466c56951a7877234728cbd1971709469686b8ad2a1b34364551519f95121fb4518519797ea2f1a8cac335197d46368c68b2114821a245614d49961245146a48636a31745dc5385187a2de2c7a8c1caad1e7a2aba75ec6c30f0a3af28bfcb0916522b145118431148540465a78b05162e2c545608a3f1852319c3f64e1387a6384a60ad011182945be5908a4122d31b1465b511986020c2451651058eca2932851c78909ba3c7a815d0a314c5405e18082e6821314c40844fed850207621d2c28303b10a1614283a4913f039444f4f99807200ec17c4ec7991e30b2750c76714ad2fae5f587909a0b27241b44ce79a0a2722084cf8b0211315658e917318250426084887da32a2b3a084d18f02111c9e55a8b2d15062924379915a88cf2abc8a28ea0821346447ce8467219e1da408383911fa6042480b8fec8213119c8678769020e0e447e990170e4e0cb416c82db193607440dd81b90bc23b1c73f836d170a21ac26783a71b1e16fc063810909aa3eb43bb850710fa198c21d855b114e1f6c5b9891d19ce2c9c59a8c55165d339e8198f991f42339c7e1446788ce3e727d6caa315aa2b6c5708ad919fe28da43ec5691f5a2aa45828b0b161233fc51e44678a72433c80b846710fa3fb67f687631fa32c4c58b8b1d147e19c46a54f99a0661e5a43ec32d1cf614dc8b344678ed2041c1c883411fa20b6c0e985e11f32438c43584cf230213543b48107026214dc7fc887d0b7e006443d866513e2119a80bd18f23221da408390cf202e3e7412f8013072239fc7e9836d025a2d6484c902b2209405e3b48107219e405c726c5370a72393280bd1690722446403282d90686405a88cd16922320754141902b19e144661c8834103a60b6c2f09119202f46045e885371ff2405c1f351698a7214dc01d9168a23f2e5455050d18ba631c27ccce7300da04b48714f85888e3b5a41ec8d11859018e33780628c5f17141fb83fd06e218bc41e8788877f22341df87fc87630ec415983fc9c1f14547074f5d8bf23b8a707ce0d0e893426225864899c73d740804cd58bf618da64fc317033618dc39d83ff07fa0dec1be83b9223d31e639f891707fd1ce6145873916a205a431b4c5181aa1f4a0cbc1970c650fb648e88f3117e0fb431b4bdd832618da1f6c79707da1d125cac6f30a2a31e43378c6493e316944d7c69f22fd26ae17b8e0f05f9268e3c9878f074e1bc465d48578d32467a2f8c00d00223e12143d05715050906120823d05320842083c107197905ee0cd830b179a215c4b541079f162f7484d82870be2314467189f1232226ac64f817b020e295c5798aa515da37dc1d781db0fd301845734107850e46444d58c9f13e226bc5ca87e9219e0cb46fb8bc70416004c0de82f1134602ec08487770f8a3bcc0834c359e8228323f4c9f123220a1c4d58c9f172a0cd43f48c35178e06147fe8dea986b26ac64f83350be229a452d8a51075e442448e87db18e6031c17d81db00c230d25caca6315622c2c59a8bc7075e2f84063891d0fb631ca434ca33063229b20bdc17b19c64644684417b850e338c4f891911f3a43440bd88690cde2e54566417b82f633548a94e55943e29e44fecc3117e62f324f8c2870f561ec44d58c9f1f3239545e380c70ebe2bc45878b3b208227f44f84e558be239548b7817b0ebe2cec55a8a83149232c461e8c96a2df38143af8af1161e2cec78b8aca9cab15b43af8af116762ad45418c871451338e1438c5114aa338c67287b115aa26ac64f8adb15462b841d785f100c239548b5c1db1bed39565518ae1075e2b6c2f880611b5a24748b58ab91caa05ec86f4ce399c61e8c56f515b8cca32dc4688c44a27719bc2724cfb97e633ea89ad09d153932660068011226905ee2d280490d3e13dc311818502f63262456c00d0022003c4565135801e23f25d1c6650de61b145d150f78de62b6287ac4d50a493fae68e86369eb71e2c7f54ef781d23d6a729c0131ca510c62c28430993714c464d4725811a1c92230c3dd08c10e661cc8ef6a05b1b8c81650bd8cd2139218cc67106313dc63988f709d030e3c740507d803a462a80dc78b217932862d28ca09e2f15bc8ad4e539e2e04e2621c57b1885360e2268d82851319941444725803a394a230c72508c13eee33590f4999b01ac66644738cf611ca4a0c57d12813a8e2e38ea29ab70d4c6ad4f718c8a45ba784c5511e513b662b78f089c0b0d4c7024ed387d2460a183c2cb060d38f6193892c8b131da42c44d79810e3b4a20cc4191c790176142805c83d31fbc3e68b5103d21f2a613c3451af12296046808f07fd12c62fd81930c6507a637f81e90c9507b60f6864a86ff17e466442879f3a1ecc2988bdd231e3e7414387b523220dfc76c8f71026a433c7dd901b068641f489d84b10a6e445c21b8785000e0e7c45284ad184e0214293507d8f6a3dc47dd8b950cde21a25cacac11c3a2e5280dd18f1f3a1ed48c8837f1db23dc48678769232e39527ddca8b15222a3454490f715253dc66a1901b16413b6609a90cf1db20d0c8cf4ed99f3a433c1bf91910f6a463c3b4856d1f2a465c72a8a951522))))) (q (q (q (ReplayFast.packedGroup 6 0x7c441a88390f9e01d42fb84490aa9486e8528a8ea4331e6c3ce818882d31d5c58a416782d2059c17352178616289a90ac757162d40060089000a0e31c848384c119e1e0f7460852139a123252908c15f21313f8e4178fe2a41f192456b520d8dfe07b2608cf0f0e320f7c6084e33828a38ca905c27904c5482615c86cb0e7d237636286f9049630b446e8b7ca3c3035405051db81c647828ecc6cb056e1cfa81ad03514f11c960cd8a1488f31c9423c46819bc62cc43408b169bc7266c6f18a468cff47645988b170cfe2b1a8ecd1db23b22b22903ca9114ee0ea455451db8cf2476a721c5fb1c852d0e1868b429b4b36947075205a1fa38343f7837507ed480e1ba87ee9ccf1a5473346738ce62b0c33f8b12a30b2a2c8c28ade9a3f347c5555201a20a29e28ffd0ef14a147f628a844317fa477431b51d7a3ae2a428fdd0e115b53b3e0ff8ecea3f30f7483b51f7a24e2c4a340c681148947d63698a66a3e72c5c5828a1f147e3fd44898aaaa3e3192459251ef8e5605fc3d051ed83360c2c4b551eb9e021bb28f4c1911a393c0687d80071e011246351804b0921479e3b789090c221d5c89251e595122a4c85e8a8ca3c72b9485e8b04a3c30cac17b51dfa3be2c7a655c4471955441e540912d179a441c52351df95d62b1485e8b148ce7199c3398ac0a3bb064c70651db8d0a2b028ecc67b1631475e53b8c5f1551201e8958757100d47563d38df4a3a72cac58c86cd166d474633f868114692d1e5a38ab2a39715fc3e151bd86821f0a8ddc19907f1467680c838d04f20db289fc19b143d107620e8658a23f2c3c5418af114922a745148be987522fa47a050e788ca19627c3cb331f0e2ac286cc73f20ca435e3b28ff4a14707fc1644417882e149283dc95d05f941c61ee87a0a0c70c5450548d191a246fa813ca530eca2b02808c765143d40367fc87c29ffb430c55a4ff98b362f7a7c3ca2514fe2c2c5768a991c5b2fa47164f579fe23d5c5924f5d98da18da7abcb330e4e2c6a76bcab11dae2aba78ccba7144a2ca45ca8a7f13b2291276bcaad1552447c55249d9888e079418780d113b23b5a733c71d1ccd32e60ff83351afa32e2785c761149d3bc65448a990d1228c2756cf571271393638e86c09c4b0b9453f4e23a2fe2aba687cab514922b2c5878431145132661a18928934f0d0424145c3a22606b22dfd1c31931129e8c880c488732b4c83d8ada84b3216c80b40c59f16463c0624187956a0ed454140c5818a042421c8539134e005c29885bf04b2020c0c390370e5a129c71185c2934f343c29c80c50a6e14c43d989a69a1f10e406281090a6e14c42df8e4d04b2020c0c3836f206e06f43968e2484b3003c12c836f02620aa434984651a1d3a8614f82a30cb510e606281090872021c0428ffd0b7e081475645278a4e2b6a2f0cb3b0bc22a0a6edcac70dea2b12680cd711639178655a83b5228503167f7918f0189177e0348d008b7b2aa453b8e5714b504ce1a48928818b3e743da81330bbe04242f08531018a021c04283a707ce08148e386950d2616f47d691530ec635c22ded0b91f5a46743b185bc9af713fc27d8c2096f3094c1b645df9ffa03160628f9c8b8314dc29c83648263472c5fa8b790cb5031609983a7021214e42ef80171b1e14c42f08ddb1af61a54349804f08ca418c33083c90262060c0bc81db037a0db47d68395072203143b8810f218a436478c89970b82409a6bdc1330212177c2f08ddb0cb62fd40988d7a9bb70aa43964d7b821204cc2ef81bd06da0e448674cc38d5e439c3c845e19de216ec12f878906da04b45ac45df8a72177c29b8ff9007200ec03e87b507ce1dcc17c45df8a6e0d92099d18f02650d9601d803d0cb904ce7c585310a6e3e741b285390102433c1c88fd30265170637a8cc3233a16f41c991048b7b3e8480843659f3a0d942ef85bd1e3e04cc86745278dea2b6221bcd7b16210e4e1da8bea86cb16f4084853906ca10dc3498537201a129c39691bb20e20da41c98e7f03b1129e32d8203037a129c785443782120d9429c85bd0a4e14dc2328437201a170c39691bd237641c42e090a31cfe0e922e1c66120c606f425345bd8b7a04248e685e10d2a14e41b28537201a2dec0fc843b0cb61bc43968083053a376c6b5856d21b23d7486b913f2052170c7504f5d959e2b4c5708a710b8717e47ae44838eee120c11f43659f0e1b84256878906ca170a8e7c6e30f11473619a8cb88bc3473408445bd8b7a17827aec7df1eb9473629c85372389472e32e8d610cb1471634a846516f647128e4c4ff09f619628e3c65b0a0619728e2c465007619728e1c763225535ae34f834b1ad530967098deb1849384e19a8e12a38342b451451bf8ce230b28a1cb3b16362ccc55a8a4919fe2cb286ec1e50df62faa5a5cb4b21ba2b027c2cae715822c4c53c8f85147d43168628b1482670dac1b4812d0266272484c50dda2862c4a280cd150a020ed486e51bd86de46ee29c82590a6e01fa8dcc75d1539309619a8c2517ea0bda856c75d143d04267f781089fb742b454949b180d2019c3774967964a292454181e51fb51fee4b389b113ee1fea8dbc95f135227bc3fd51b583f608fa8d9cc3d1379365e6cb8a9ea21f443c1b64e8f9d1e2b028abce910f253a3e5619157146a3a3c53750c18d9a2982823d0c1208e) (ReplayFast.packedGroup 6 0x3316891881297eb3ce43a6c813187a2f32176ca13156e2a9454385f901a2210c48e885b0fb60bb468c81db08761d3432f4887a246203a175c7ab05d51d4e2e5810488b737fc3e6440f945229245878ab515062c045658af1033613d402080d11bc10bae8c787b10f7a1efc2078dcb05fe0d0c5fa845b1452292455a8a830a522cec0cd83b51f8e2bc45ea857301a22f844378811123a0ff4080885b04320baa22dc40f17ea372c1a187bf0f7a172c22d87531a422c0c53a8ae314362a9c62191230f251d4e295918e88b714a48c7440f8f7e1ef48c787b10ace167c2c5859b1f1e1d4c66290cb0b36167c2b3853d081e2adc5428a4b16d228ac566845b132e066c020810110222d745e68a9f1bbe0b7a207c5cb081e114e2958aa6881f172c2cf8997081e14ac53a440f8bae17642cd858b0b3e159c29e82cb1a5a3cc2064c0410336205442d888b02023c6c23b8d6908a6032420788869a5b0ed440985f9123a2484491881510b61f6c63a87e3003e34b44b78a0b12fa285478d8ea7087e1fc440587d3016a035c04f80a0998b28a45248b0f156a2a0c59d8fc715e22b2c777819b061601040688bd519891d4e8c7858b0b361a342968d35177e06e413f82830ea638e27c7d18f0b36162c34687751f1e0b5c1408939177e3e4e00b8d349f1f463c79dc7750a8a0b72782cb0314ea286c5538c430616159c6268b0315c6286c5538a3b130601045ea819b19893a7e5518a71142e2b845458f3b15a13a4e3b18af69c17171c6384e0786da0da40bf8d869aef0e9c1b48d159aee38148294cf79a2a2a0a669ccd3167532ce57b8b010d9a2bea655caf718d71d8c5684c4394ea0ed45534c2794322b946238aa497f738141724bf58f7a2dde3d890ca91671a6c5d24881967645d43c744ef90fe22043fc805b09de09ba12cc80f076a096448e48af94ee17d453a488595322a4c4868a948c4732cc82987908c3b296c5548a77076a405a2fbd05900d9173e3b28a508ac33cf481e8ee689eb03442b9893489c71b5474944d18fb632aa24ac9fd150912161bd831707fe0ae459a87b11c0d116e29e859f1c162da20cbc5cd032d116628a84e30c561f6c2e685c916fa27040da8269082616b43f787f11a3a22143e9844f1b1a478222bcb0b160e31ac588445595aa2bdc2e38b04858314cc8ae82d88423173c5808b0f0b8e2b7a0fec485009d07d619b8e1b017e167c4f28777045e08dc17a840703ea04520fdd0d303fa2ca419b85f3042206943d187b5166a2ac4160891d0fb607ec7c9842f9c3602fc3c38007058710cc2a742c18f2636b43c783a715321bc465d8cf1072222ca108c1a50421090634a8cb8842327c456383370eee218c33187a316423eac59a82c1114e3c5c5b983a722d619320fec3370be6154435481a50eee198c3ae8b330f4607f452289f110c62b1c2b78fb883fb0b0c0d2833711961ddc331875d166609040fe86430ec6108c56d8e1b017e1e1c2a741fd8586069419b87770cc61d7459987a30f6a20c435482110382072c16c81fd0972001a161c2c3068b2cd43d190d28587246c45186a90be61e4c45483a719322f1c56380c70ade1562160c33713e22b1c76c856f164224d40638bb8842317342f9821084830cb43548ff10d9e1b442f98831034a1ed43d181fd0b9a08466d185b31532045c1c8910f06da339c16c41fd966a2ac419685f312d226cc4fd82130d521f343f881fd193207ec3ed891d0f263a7c3c741fd966a17cc4b489b313f622a48198fb31642247449181db03be078c61c82f505f2440c68483a7018e1fe43e98193023e05ca0fdc32d0c4a013c563856f126a031c5e3811303eb44c42e141a58b3e3e4a0d1c663169e16942bf40e1830a03ba01ccb77007201241a28111017e03847ce41058eba2bda077c61d214a188a070c049068a00e408880bf1fd1037e5988b2316c62caa01cc345007202fc783403980721a7c65e403980722ddc0d1870f17be32f201cc0df16ee0d1402480ef19ee22bc0d28bdf020a37ac22d845509ea00e424b801301c224b412081d300da10cc7c7410596ee22bc06f834500920b04613823f039e07ec2b085f681df037c5bb8345009202fc05b80bb020a07d483081fd0926115422b8deb01de0b048da41f5802e073c0fa800f0072116c6cc41fda0c210bc1cb806d0586084206fcb77068a012434b81fd01be37ac22e88af092a02dc27c8c0117f603ba06fc697068a012475d8b7701be060c0d1807d19ee116405d8495092613441cb912f00d907f60fe82c1047d2dde2d2859d197908465bb823f08160bcc1084b77810e020c160823f17ea102a457c345009233dc24a8493034a13441cb8ebf00d917de1088087010617da01cc03901de17ee0e781f7047917de234801501dd0abe15783ab1b8511c605f90b888db14b429788ae85c303041a1859f1e0a04520bdc30903ca2ddc62241498c4a2bcc6908c4280bf2a1455b8a2b0616066c0688a07137e25d43d88b35243e20d454f8bcd02f627f442c885f10b602bc2fb85fb119618444128c7510e604042ad83b11e820fe43fe8b5114960dc40a487eb0682481402382e100be11c423681c10c862c7273ac2db1cea0304141806ca43f20d46bb521d8c4a15445818d210b9631c26efc0af243a03f46ef8934a43b2c0c41ac52b018911263a4878883e3)) (q (ReplayFast.packedGroup 6 0x161431c41fda326164c2e189f901ca08c40fe856484ef2b043628ac48227337c56a401b8de646fa008c00d100d003e5ac8788801b003c0068011003637e42f887b3118900f60f28bea806f04840c783ad0c0a033c7f187fe805b25243018d4080370044007800d003617c4713401b805a22b4007800d0022044c00c8f6f006e30ac37d800d001e0044089802d115a00dc61580191e36006a01bc69306c9006e2918f631ede17e43c7891d1872148c7b18d090bf2003c0068011007a09dc00d8deb17da1e3c6c1891d0fb615643258b7111d62e146c9402d8a463d8c007800d0022044c00c802d185619bc01b8f6f0df62e3201bc00f001a00440898019005a30ac28a85230c4a3d8c01e90a513d217cc76c87db117e18c44bd8e26805b003c006801108d6148c01691c510d900b6007800d0022044c00c887b0a463d8c01b802d1ede42944f485f308621ebc47b402d806e0104007800d0022044c00c887b0cf614542918f63007a09dc00d802d0bf232b428585bf1ad2109c609891f1242323c63a826f0e8a051c31b82b11b5116fe2fc867b0a2a2224446888b173e23044798797028e09bc6b387450e7a1fbc39c450b9d1222242854037801e004400691c311fa39640078011001a084c6c985230022003c00680371bd6465c6c44523a2560044006800f0a52387a0abc5f318e1044e895800d001e00443ae87b1118900f601e8d9120021efc403403d801a003c0088807007a39646f6803d1cb2364480085670022003c00680371bd6044c0888e8b02ae23143db81ac807b3644800800d001e00442b388070b7e14a47b1803d006e15dc2b988ad0a4637e26c8c8070b7e14a47b18d91115a3a1c2b785771bf239643d98df11d1716fc2b38011001e003401b8deb022202fc7454e878b7e201c6c888ad001a003c00885291ec615dc72c8ded8686364a6c8c731100e159c0078011001a00f401b8d910ee614943d9901c9b230044007800d1b2223dc6f6901c9b230044007800d100e21ec6f58bed1b2223ac5c28e869b230044007800d100e16fc43d892f1856159c3bb869f1b220c2415d81e5200a396482990b31edd414e2df88070f5a14a46fc85731ec540161f488070ace0044007800d006e37ac08981110316055c0d687ad1ede2f5c1da8f8f90b621cc1fe45238d32148a087c0bd034e043a4bfc51f12fd3c6e332912a9e0b222c3ed850b087e2d4a777c341012d3ab67ce8b0f0a523ab276dc4471db6243276ac7770d361f1275dc7bd161d3ab6312841d883a2bc2665cb710c99178e2f18cca9b33117c20d8d9881470cf46fb8bb1040a028a62bc3a722d5170e1a18c571a9e05e42e14ea78eba2c0271cc9e7214a281a6efc5f90be62a148528a749a8f351c49049cd94f62a1437d89cc9a5b0aec33785150082066c31c88bf118203744458c8f186e11dc32380629a271bec652c66f17192fde3018c8a92cb334c8528cb2920b1e4c3c789bd200a0e9c3788cbb0a5a14bc4b245d389ea287a04bc7b1012e3e72236c37724050bb659d85f5160104fe8a28aae81ff3b5435c40978f621ef48658097125e013434680ff1d76372c2c587b10f561ef409f8fc71e6217e4236413f827e372c2c580970ace1ec43d5803b0f7a1efc176841d0ba63f3a20ec41d1451174e3df87bd00761eac3d88dcb0ace025c2c5813f05da241431985d3123a2e063ed875d0ab2287c0688a788ba72f842e9852b1885174e7fe80990ba524163df88bb173e1d7484242ed95e62a945398c2717ee203a09fc2ed01ff1ec43de90cb0ed21a3416587bf0f7a00ec6e587ab0f62025c497858b0a5604fc690856717022b9c5528a3901fe2aec613831f0082066c341890497031efc3d88ffd0ed21a3416587bf0f7a00ec6e587ab0f62025c497858b0a5604fc690856717023294319819b2381329645f88bb102a1f6c5cf8793074e37dc5e38205018e24e44a480af19492e065258b8114562b3418f819b17eb01043198905917e20545e09163020504fe2b3813f16222adc5428b3b15e64874515413fa196348429e85671e0a04fc5528a73184e2fdc04c413f9a423ff44cb840f120a1f6c2aa843b17ea246c490883118ea16c42d986330c6212ec09f819b1a5a283a5facbbd0f1d241645f891d0c66204c2e9c19b141d114e5548a77143a2f34548441d956a174c54142eb883a4724873403ba31e14ac175832d231e114c4a2868d0afe162c49780970f621eac3de87bf1a4222544828bf51afa0814296803a97eb15fc2b3832d1bee2f1c10280c7127202bc5fa8811173e1f543c7855d19731bc466b4bf5994a32e42e58a2914922fd455a4cb9955228f45fa8a1c994b286c5538a3b17eb0c7c65249059a262cea44acae515e2172c571445385d60bb63468cb8814724e40518eac81c313f407042eb8d1a0bac5d287b105da162c7ce42ed85d61ec43468ba505da167c7ce42ed8f620a1c34687bf0f7a0bac3d587b121960bb422984a70421114e1a08ff9009a3aec482889517ea2ad42e58452912b28a42e58a1b0a6e14e444a490595e2172c57185370a7224125faccc508d9174e59d8fc7110d0bb634687bf0f7a0bac3d587b121962e942b382ed20da461484485d314522ad47e389fc85db1a345d2856706821ec43d587bf1ff201341768bf516762bcc5158e2d153d2fd68e08bf5151a) (q (ReplayFast.packedGroup 6 0x1a44162823891d70ce42fbc2db05b202e41cbc1cf00ff14b403ec07d00fd020619c8d1b072e17da03fc08100fe0042462cb39144e2bfc5408a9b15de180c66789b8915b153c29485a68e2b41ac1ad47138e2a1c4c008487b8c062c02436ca95155a29ec5e68a20906b287c33e8a0a900f2c1433e8a3c8fff2bdc33e8a3a8fd32c6c33e8a488e7330f449e46b78656353a310c93d171e252230cc6030fbe24f22f8c1b516f916fe55b90a5154d148e1ee83df1d9e0042285cc590d81135e30c86170021115e3c782950f250d962b886328583180c7da42638c06187c482423787be0042117c76515ed082687b8ada834b2b9c5558e551525022611a85491e550036006852f0111030e04383e6811300340538089001a004c3d98391117201ac03385ed1e0102b619682da81131e8c41a4029944629f42b98c70801b1ec43d187b3015a0e440d2886b0112129c014820905b20b6c061918117ce0db41b586b504be1adc4e483a7001a08dc1ea8c250a66107c6fe861b0a0e076c11781ff0a12098c5938af915ae36741608b0684c7348413190b906ca2bf45858adb05830b0449e43658df601843cb8ad5160a2bdc160c92118ea3a8a131caed0fd22bca11bc4a704c61dc4299841f0cb208da131c4d70a6608de43e82371a4215b41b28263150a2b845818e0b1455098e13182c086cb287453b8ccf08ad0b065688adb14e2334437d802c84c745dc7149198846f28841608b268413022425381a510d61ec43d187b50f6602b41c882ff06820cb473687730eea08dc16f9099015e46045f3836d221e1ad412f82090cb60034299841b1c22098c6ab42c195d22b5c53d8e29160d098e6908eff0ada247440a87db224a1d8c83a423787220a0c4e481d51cfe0db47038435002e05fc0348be707ce1b0404384b2811308dc0d2886b0f620e44160808904c6142c1b2806d0dda030412f88b886cb02b426c84d50a560d9402585230ee6125a285c02910d61b0c3d887a30f6a1ecc05684d30a5214ac1b28d210a5a148c3b98b4f0afe34d47d28fd11f7e40cc7188e8f1e323ada269cb590dc2030403d426387220a7c0de8cef117203045ac40898f621ed404480ad07221dd43b8859b05b239d402681bb13921b84131829f047d0b060d2886b0f621e8c3da87b3072239fc1b6817f05820b6c2958e6088e328845908b07183a2b0a160c36d02fe0cb473687730eea381c1f38f81010e43d429685290a56196c7418e611c82153a11bc1a510d6019c13e852b086906963d180ad072208dc78881a5046a09e42a482de834b48440dd8279034a030c45c42378bba03120d2c06702ba22e2056c39106860b6c05b82d91c32129c05d84350376003413c806d0f661ed43d18237058211c469084d30106098c5ac84ab0d721bc43c78391068638643d9919b07220d0c16d80bb1c32129c05b843505b206ec13c87b50f4608dc269808304c62d64006806d10d602143d884ab0d721cbc26b85c50f6611c46908cab015a069458b44d790c62722269c137221e0f9c1b5400d810201fc03e800c88e30d0c16d80b71c32129c2c98533010201f431090da886b0e4428542c18f460e441a1847105b508de3d183910686386485c839106860b6c05d82d91c32129c05b843504f201b40dd8f990f661e8c11b8d2105822724709826316b2445c25586b90de2134c1b583a70f2d134e71591db026d10d61c88e7f06da0f5409b42c18f660d0c1c88e1923360e441a182db016e08dc3d88e19094e0b0457e8aed03f62c5a160c3430722386425387b305b602dc11b87a31a420b040568caa85831ecc1c883431c32129c22a8c6b0f660d0c1c88e19094e11543d882c10b8e068c33d89f115710b062fa839106860b6c05b80bb00521ec43d984350b8a171c43586c316b2149c56c84d3058238fc243891f0576323c51b873d13e247ea269c4a70b8e0e441a182db017617144358b5915b21ec429380b700521e8c3da8099076a246c7d688df1fa63af47918e00886b17d41c8834305b602dc05d82d9094e00a43da80ad101e10d449e83a71cba39fc5e88831139204dc45e89f123b631045374435858210d411b887c886b17d43b19084846f0d0c11b42c186862b3c5388237858227e2056c92118ea246c418839106860b6c05d82d90f621e8c3da87b30b66045c1b6910f06d627240dd827904c6445c03684d709a608dc3188515086a16940564435a3f61d8c56042378686159c0568d43232608bc11b89f922620f9a056c049086900a63da8391155600a41a18e1922f100a63da87b10f462adc3d98aa9142645f40568aa70bea00a42e2886b06ca148c1968a6d0b7e01a40338be7018240640ea852913462a9448e85731bb116fe3da87a3156e1ecc55485f51ae61e3c48e87db09ea3732291c39105b20b6c4a289c90182142e7928e7e86cb0e441a08fd320b20b6c73a80b901821b847008137010605fc1318e7e815b1ed4295917c80530e443da87b315521e8c55b87b11562284c8be85f50a16357455080ad1b9a24743ed859b0052465427a8a6c815b1ed43d18ab70f622ac4614878f0f262abc42383a713461a4c5e880ad0a5a0d92014c5730bea247448d87db106213d44a485b314da031c08b832d170a2f1c1b6892f037a00a2285c8bd117620c45cf8e5c89ef13dc29244279a6a107c32e42318336) (ReplayFast.packedGroup 6 0x34c3da8aa30f622b6c3d18ae10f6601148678ad3001a43ec54585c51902247c4908c8f18ea1d1415d8a37068231245678b610ace2f7a069c7b315a61ed455187b115b61e8c5708045157247ec0738ad5219e19ec0068a8b01a62b4427290fb046244f48d78d430de206240f58a3689cb034c56887a315c21ed455180450f66039c867800d15160ebc00387b115b62ae456a867b23f62b4c36184e5146e2f244778b9f17c214c456744e58d2a3f4c2e0444198d23202118c00d15161ecc56987b515461ec456d87a315c243ec2e2913d0de232040f58921146e31d434a823116c22e9450b8593159d07ae3f68c671901034e02281eb1aae1ec43d991fb15722b4c3da8aa315b61e8c5708ad5219e19ec0068007151636b448f8921191e31d447e85c50f121b0c5fe873d0e02034a0f5cd57008a039c3d887b323f62b4c3da8aa315b61e8c570894f13be26648d78d43031228dc02782bb15aa433c00685c3151641344de8a711236247c4918309187e20c464787e303c2368c5cc8b4f0e8a1d1c38086d5240a2d420c4c6952351039e3d887b323f62ae456d87a315c2042456b8ad10df619bc6ab878f123e323c39e86c3219e339487d40d3a3f62ae45698adb129e277c4cc88fd0c6e354c2e691dc808b433c0228ab91f3a06240848ad115ae12e44a789df133200343da87b315162a8c56980e714e2417c3d18ae10bea26f448e891b123e248c61c8831191e368c3d88adb23f619bc37d8ca90e8a09bc22281eb088238343e681930016034c3e540e79f3a1ecc3da800d008a06240848ad115ae039c51b87a3157219dc1968ad315462a2c57083af18323c5c48e8acf03fa285c8d78e450082066c18f81c11781039e0358f9d0dc20034130832d0f662b4c3da8aa3151601140c481090f622b543d180e700fa14ec0e7889f1c89039e56d810915a22b5c57085f5075e409403080e717e112b60638bac808b06247ce90cf008a1b843da8aa3001a2a2c56a810915a22b5c256905d099a12ac3c487a30f62355c1688ae115b642443bb83af123a16442d2853b00c2216c05581db170a4682256d0cf095a0d044f88e44895b06247ce90cf008a1ecc56987b515460034545810915a22b5c51b84ad14e2325c42d891d01321e8c57044ad865a15fc2d289f4808b1b843d98ad3001a2a2c3da806b08d62b5c25c86630d3e1a6456d804504c210e434f800d00d201ac370905d13922efc2548ef31bee1e8c7f28be284c3005c2108260808b2a8c51b82bb129e277c53890df20be325c184890f10ba216c1ba8377178621cc3f782291e82011221cc69f02120cb416e89f5014e328429d43e189ca30ec71f41899f3a1b840358069219e00343da87b315162a8c56988670932133425584a9095a1e2456887a30f620dc46ab8ae115b636b41d7891d12362484491882710b620bc63a87e3022e0d6c1218ef30e3a004421c853500fa186c05580a703120b7417f832d06863a7a0c4cad3151607541688f6110c60f848d08567031224a40c590e10c6d10e656d8aa31906353c0df81cf146e10e415d892713f229c26a7c65303f2464c21c48678dc21ed4551800d151601ac034826120ba1afc35c80132132090c378871906e22b841d790510f21209e1ae85b9104e219a5dac7b11ef91cb63bb86990f8902ce2b9921c813b0404081809d016507f619b8d4f13f22ed40fe45038026307c73185030e5936760bc817705f9364e33286fd21e61cf2061c08501852dd65ba8c449b231aec27f86be8c2f185c043825d06d20aa46c1c5330a62312e35d86c1099e12ca30bc6171b060b6230bcd07065a185c12f85348c2f0da41b683e702fe312c00886170e3e1dd42b284fb0d81341e6838387067a360e4e482db06da14a48c045358a6a14cc03e49838aaa156c2f989829ae70f4c72d4d69857619f41114d458b3e0d0c05f811099cf1fb455b4c71810a021c1f24357956e0aec0cd857d0c4a2c0c6908633117a231c41887e30b66244c1ab8f40829304240a489a78b8e2c0a32fcd451db1121634f89a715c2166c3bb865f14d2269c5708f45150a1ed455b87b1166a14a43d9834b145614ac588819b15e603442b98301137e25d45818d2109ea31c445587db0b9a21843f188bf1bde0ecc2428fea934f14f4814865fa2a63fe457041d3812e326434f8f611eca07fc74e818303a60f9401582a9134e197a672c1090b8a26644ef894f15a22b6c55c8ad515ae339400687b30f6a1e8c6ab8a8b15a647ec5518ae10df61114848891f1e9a323c0c9819919cd355e3d987a315a617d457048fd91fa2b4a6a0c0c7170934468638aca99cf359c70743e786da0da40bf83e699bf1bec71f4cd1923a0262667c825126932b600690ce98d723d43184c2b8a2a08c2440c881164930965938ab7150a292c64b8a9e97db0cb473d80830306082c6fb41aba22606aa5c6c25f06d9080e1018d110cb516262c48aef144e15dc56449e994561bd4511497b85060752285c7190a163172377c2830ddd251647a8742920b2c7458285f515ed008e011895e91fb47ec31843c987920da247bc3c900211ba60418ce68a732ce4577802d15fd14de32d91c70e590e5e29c853700f90ce67f48239867214bc11c839b072e0b6235ac6f516610b163ab8af6847314bc19c807f03f2073c0df82390dd21ad47688df48473)))) (q (q (ReplayFast.packedGroup 6 0x29dc5548a1d13fa2b92297caf115d22a3451c8e03154901fe297807e9bcb180c53983b51549260e3ed89829bbf2c8454a8af9148228845568b07057615826eeca1d0bea286a652cb3b153a2a0c5788a490a4a28a2433c867151124ae37d8b0f15e23294565443580221c6c495415d82ba08d42ee80b904f210d20fdc5510c4a17cc0fd8fc08a17246428540198032068a6d4c52d0bd208d4371904f04aa364425941fba14a2bf200cd0b103f636a405f8d890a5e14b45a480189bb30b840364d89809e14a46c44dd3817e407a0fdc1fb1b52167c19b8777162e1a9486987b303ea44a26e0c52b021136a67e68da89b63246c3c94da99666360e85885a5085e3e520fdc1fb1ad71ecc86941fb9fb22c2c0fd81a29aaf0e7c16d41fb94c632644938aed195214ac0278afd162e07ec6c44851817a003a072c33701ca214429a4d4f817e38ba6a3c59b0e59350e0cc86369a4f374c672c75d22a933762948f38880b2e442028f6485231a5419a8290998329441da8a68997b29dc6ef8a72995b39bc3e14ca98b3e0d2c431429185222e4413f81d699430cd44314c9b8a56068a634c06917ce43ea5a4c34116910fb66ee83ec985718dc6368c30982b00343e94be3854a083a1c9c6fb07252b763228a51145a29a46c08ad7876a00f2567ca6114a2298c67f8a5c942f285c50990631419285e50b831b062e28ca50bca51063e28b2500cb33156a28a45878c2b159527d629a8f2f1b0526d638f87210021269e7ef84631841253e5828b090d8a2c2a493c529034523f64d38ae0913f127478e487d95da286457284311471219e50885851521208e3b28a0c9043111c70a8c048fdb15dc64347e18a7a068a3efcae91e7a2baa3ebca351472301452047d3845e296224aca9f1456125455b475987762db2392caa7075e2a3a33bc59b034518be6f28af68bab28b43b28a3e814b0e44032836d014a054421a45d194861b3451f43ab87560eb41ba8f5e8ad7068c2a4878886ab0aec0cd86f3003631e447888fb11be1f8c35883551e8115861d78c190a7734f46e144e58fc230aa22ace4707e323d428942458c6647a431841a3997a3e743d984e50ec63e2c55582451582433c7ce800d15262c141f88b1302122bdc22a87a3163a241460c891d1242216c3ed8c750a76287c2d281a3224e1a7c8d5804910fa15a46748cdd1d45068e2728763219e3e740068f8b160a0fc408484550ac2091456087a3163a241429d8a1f15ee2a4c5558c19123620c42d981230242247461c8b130e6245cc4f7895f03fa27c40d1887d147e192c88192128a771d8c2be853a87e313943b18f9d07e213943b18b05048a2b048678c99143e15f43498f9d1f162aac00685610e6215ac196857f0b22326c7d084550a7515ae50f8693160a29e47148ae70b22117c5ef804b01d509162728f9d0ec609141f8c7a3163909167ce87b31f3a13943b18725219e00347c590431556158433b887d0ad6322454989ef1352257c5828fa10a2a2f8438e891d1236247c49089230ba217543ed882f191e31d43f1843f0c6e064c706812706ea0fc48db87030c5d049e1ae835b013e049c41088230fa609143eb472589ca1d8c8678f9d001a3e2c82185610cee21f42d4893d124231d47f78b0508aa391a33bcf9d0f6a13943b18f9d0cee1ecc58246778ac213943b19191163a2aac8678f9d001a2a4c28a857b0cee14c457b471d9a8e36b233bcc190bea171c6a3456594ae349c2fc90a514d11496068830f18622fcc69c44f798763112075c4f70a4a159404280ea83d71a240f545ed8e4a2a821abc3571455158627287630ac22c5a2e0cab11d2236b22b0c4e50ec61d648c78b188a772aac821915689cb2cf402244598d9609243584441936a1dba089c0bb06560b6a073d0a50f4e17b2022cf9d15ba01143d88ada808b0114570919115b901167ce845912461f8c48f8c8f123a216c2208add008a2b6437a878b01ce1ecc5698ad5219e044c00684e51572438433d873c8a271a243f6445988822a8c56e804515b21bd46408a8b195a3e72220cf8b15b908c6063802c81cf2b747ce87b101cd0826615819b0b5618da073cad715aa2b6c3328045022608247ce90cf001a2a2c0848ad115b2253c4ef89990f461ed43d98d5715c22a8c8488ad30ac2121c1d78441123a246c1598c151062237c5be8459172d01160228f9c81a717e40638a00818b17cc4fe40458f461ec43da87b315c22b6c55180d3008a1bc437d8ad70d2636c432c843b219e2b4c56785f9001a3264545856d0fbe36b2022c0d30f662b4c3da8aa30f622b6c3d18ae1129e277c4cc80450d862d6409e8ad5219e00345458c81123a247c491885b1872323c3f184e5196e042456b8a3715a2301c3328d930682355c0ed873f1ace31241558e0d159e35ac0c9800b019e285a022c7b515461e8c57080450462031454580e7190108c602287a315c22b446ab878f01cf433c49187e3123a216c06987b315a61ec456d87b50f4600342728cc0808b034c3d98ad30f6a2a8c3d88adb0f462b84022894f13be2664073850d0a26433c00690fb15161714640891d1236247c491885b187220c464787e315aa13940848ad7241e2b446ab8da30b6608c40918121082638346e081e889cb2b845518a8b075e326450b8f41146e0d040e98c49234108c66ab85b081cf) (q (ReplayFast.packedGroup 6 0x24bc544809715323a7c54f8a6b061e1a245488515059219144a1898d150e34546628f410a9a03260648872881315242a582c9065a24bc071804d012e0b6c16e82810812162c2ed89310d2a3d945c884050055102619682dd05b60a0473781d50a52176a071c32d125e32a42cf80bf1ba6386c027811105020b8463080e300da10240d687b31fed152619682c90efe167c05f85490a9d293e2ed807e910b0cb417a8b8503063b322edc32d040a176a3bfc6290591152603f85491cc60b6c16e84070f0e074477c4629865a14a403f8e630bb70bd45c2842d830603b203bcea300ee2a643d88a9d059200ec785407795221f84545842d153e176c03b85c91109176e3f08a8b0b9a2212216ca91214a2a3c2e587a315390b363448bc880ef01dc54382cd0f6a2a72166ca910fc22a2c2e5888480ef1e2c3988a910fc22a2c1f4807715121f141668a91142214a45468cc5085a29aa277ccd70aa910b6164892f065a3a52166c2c90fc22a2c49782ff07d21e2c6548c99066e28c45278a6b1a2a0aec166842d0a1a1c04607891f191e1d1433e8a92885b0b243f08a8b195228c415d87791286274c4c6842d07fa0fdc314837b0fde2d440f08c3e885b21cc437885b173e2f5c04c81e10bb50b361648b9910e6216c5eb83b303b62e0c546407795221f8454585150a9a366403b82cd18de2f72166c94313a626345f78a9280ef11ac548873105921f84545807719523bc46cc851514622f2436182bb0a9a0fa43c585c51286274c4c688c70fc61f145498bef0f120ee40c9837107f501de6cc87e115161534548851508d60fa439882c914220134433819b00ee1a542948a8d0bf2331431b8a6b11760cd45cf90a31412399c54b40778a2a11ac398894313a626345188ef1233e2f24020870300ee231c4488bdd08ee2fbc277842c80ef0c7c02082bb0336206c07b87e302063aa44898077059a1dfc1c24d998fc22a2c548851511de23e45cf8c7518de3664508819b1d1618da6ccc46b15221f8454582c91952167c0278d99066e3a2c31b8a93031631848af4d998fc22a2c5488a6b01322212637ca910fc22a2c2b78e868a9b2a442a68a9314621c042fe846b059219ec8cf843111de28445cf8ee314d60394546856f1d11153654885fd0a2a11ac1648ca90a5228444338a8d03363a242a64bdd8bfe2f725f7c67b0a2a383470787470e061fe42714ad78df62b5a41fccc9123a1f6c61c855d107e2fba628c5cb116d2a566368ed8916f17cc6378ed885932a4c6cc82c8882f0cd476a42c99526105c84d82c9110b14ac54742c9a13a2a743da8a9f152a427454e88850f662a442fa8a990df62a4c332909b1286274c4c68a87116e247448d891f187220c46478d6718a20b24518914d05763eec29486d70d8a1d14546850d0c5634242d885b30942225c02d811b000531465488a110ae63a1a442d09d153a22143d98a90910b427454e87b5153e17d454a8a990df61e3c48e8c3910b6426c5498a87110a28447488529151a47944b78f4514d522165498a99152a427454e8a9f0bea1bec3c7891d1872247c647892118ea22142e68a870cca359c3ed909b1286274c4c682c91462453415d8fbb1b7e14a436b8745151a34743f889351a123142442ca87152a2a7c37d86651ace250c4e9898d0c6618c40cd8199032614345088e0d05921cfc51886d71f763472249c59f0eed105e3d891b885932a5454f8c9b151e3a8c54887b1116e247461c8a990df62a4c4428c070876076c16485291ffd0b26751834b152a479402485a50d3e124c20b808705913a8e84e87b315393a7e3da913495af0c5456b48b78bea05622edc7f9116e176a74ed21b153d36663d191b888bf16445ef804b0d26117c24985291b313a4654c86fb146219f415d83e9128626343c7891d123e24844918c39191e31d43f18fbb229a1d140cb8f410dae469a747c73f0e861a1428b4caf877232ba746c703076e1e42745c5f91d0f14a45464e838cfa0aec5cc81451c661fe42718bc88cf329e433c8a7e9cc7081403f4e5b961e145459941e9a1e207a272cc56f1d5d103e6f6840e925724ac59d41d39e8a074a29fd18d0a7d30162a88c04900715a44014c2b8ae630aa5d3c66f174d02ce66280b297f70b8c5fd4e55830247ba46ec67d11b9142e38c850a9b53160c2a945bb8ae647b205cc0b91b5104e6332920c826f1c6435c40b98b760e5a03ec0b900f904ae095807c825f04bc03e40b7816e01f2053c0a700f902ae055807c8137026c03e4015802a04da009c013027138de00981368277004c09d40ed802603b229fca4114422b0c590853f155938c618f8e369a5b0c7c69642a998e20f9415489f49c5728945098a0b1a762842714c087010603bc8384e2796022c3c2f98af09c3f387c581488185da220270fcafd15f22bd455e86fb1d19384e2f985151c8e18dc2e58e009c232bf45818af9157a344c5714e0b96662cec5928b01159628a45788bf78aee2fda0acc78f2122402a0a7c159029e2e326eec0191449357e50a8a1d1bba357a701ca3b21ba2be20c3c187167533066608a4c9c032c3c55a819b145137f66018c2d154137e655f8abd142a29bc5508df18b96055e2b98156980b468c83c8559180a034450a4def9bda216c3ed8b6b180a21b26f6c997142628cc1878a6c8a5f14bc5394deb9522) (ReplayFast.packedGroup 6 0x377457e8b0b15da298c53f8cfb09e92fce52c8a0d149a13d45f98b6c940328043d186269967033c0054c6f96262c543798b1697371d948154a018c4e1ecc59a8bf51a021a4c5668695009e189c64d8b03086e1d8c5708a01145625842948af292c317cc4b04a018f6a319c7d74961966a292c21887b5156d189e31390a51a0225843ae907292c3189c85289608c4f189c5004adf8aee2522313c62715be1ebc8394b618b0a17cc0a38daa95bf189c3d78b608c4f189c3d68adf20e6189c3d68b618eba340256fc7ad12c3258468046278c4e28067438b2c8c4f434c3e18b9b16c21a5433186f92196072e0e58563949213b63ae8a3e83973fc40278c6f12e2280c5808b1b15962ad43b18515059a2b7c47988f911f6319c06e888b18ea1f8c6878a291d5228047a08627039617342e484ed0ac531be3a990c3057631bc85684e5218d31be02781a318cf0d0c2cf82e11a9d318e2c28d2c97eb3dc45934b9ba1a62b745cd909f15b92e6e3798e8696c3434c3498add1d0e1a4c56e86f3213d2b765928b330de62cb256cd17516492b5628a8bae903f1bd473e46078c121fe41e18de68b6f227c2db85b1024a181c40f45bf8be617e42df48d591aa337a54fc4470aee3462253c52b094d28c65178a6f0a2629b24ecc1db17f503261a68a4d145a276451880c914d128c65068a511462294c3d58a6305761a243d58a630f5a296c8528a5914ba1e8c53386d30b96139254bc515185528c6349892f0eee29542b385910b42295c52d8cc50aca29a486887a314cd27660d18a2d149a297c1a68a5113b2166c52e87770d32298c8598a690f463b0a4ecca4d145a297c5068a5313b214a452b40c98192316c51840c983460d345068a4d14a244643c58cc1145a24ec4c28645125e294c5478a5b198a161452b8a970b16372c5a78a630e023d0428a80c8952f28343c58cc114a228b454f8a9714c61e4448f8923191e1f8c7a08a5b14ba41943d991f4953f293452891190f1633045168a5f007a2932518c78b14612a5e1a683cf1b952a3e3d987c2951705440544a3194a2297c526911915b9263e55a8a83164a29245ba8c9692cb1ec48a749618eba2cb241fca3f15563fd44f689170e7d203e49c8e45014e3d5473c477d8d2a30023bdc96100fe39dc12f8d7b1b1e00447c18c848d9b30b4280cc671c7d05f63bc875523a620fc4c787790eaa474c51887790eaa474c5cd8ff3131e05f467b850106161ef456a819b0efa2e6c7f98c6f18c63a1a0bec17d151e263c3bc875523a61a64366856712c91b363bc875523a6263c3af8a970f56334c3de8ad517363fcc0cd86cd0ef617d42988cb28ef705f454787790eaa474c2cd898f15aa1eac669880f0ef618ca407cb9b02fa2a3c4c787790eaa474c34c8cd711762e7c823857f19711b363bc875523a6263c0be8a8f0ebe2a5c3d587bd15aa2e6c7f98cd3153e331467b86990b362592302c605019e15622e8c3b919d505f63bc817d1be9170e1958e1882fb3c4c4078a9f079e263c4598e8719ae11ac5a5877902fa2e6c4c786cd1a9628c20bec5c302fa3c4a2e1c80f153e0f3e2c581a282fb1de45458cb3101e2a7c2358b9b1fe6335c4c7832d11661eac3de85d1079e013c5a58cd315aa170c2fa85cb02fa066c2c28bf49517203c2988a9e92cb1de48e5480f8ef2203c64d8cb2907f2d840be480f901e2b6456a480f8ef220fc67b8c6f088e2e6c7f9898f0ade259401287db123a203c518c7ab19a520fe637846b17363fcc4c787791c9e1d84518832d15b22b5441f8cb318a2066c3af817d152e2a2c0fa804e907f1de456c8ad512ca1d84518832d1c9e31bc22390a519a620fc743c75d162925962fc85f312c9393e4c7856f0f7a2b525cdc7790eaa2e6c8e94c6f98de335e4c787790eaa474c0d187bd15aa1efc7f98e4f19a6335c67b8e8702fa33142948a9e9d0f1de43aa91d30346263c3468493068632e2727c98f0ef21d543d591d29b330bcc3304cd78ef2263c3aa91d3182632e63b08a3098df2c4c3668b1e98b71ec43e14c13865a025a607cc3d10852ede378802c97371efc4c74b618ed21de48e98b6106863c4a5b0c77923a6068c4c787790926215c3df869b009e2a2c3e14ad98f7a263a56acb050d9a2c2254fcaeb0d9a2b9a54bcad90d9a2b52547cac50d9a2b02508cd8903450f3e7f88f9114210f361e683cf0021284650882ff1fe22a3c58d8a49156a0c8418a91d314ce215c0278a8b1dd52a3e50882ff1fe217443ae8aab06420c548e98a3110ae013c7cb8a8b817e167c17087bd1c5d284650885d102fa0c7c7f98a1102fa174419291d30f7e3fc2518d0c114b928467f88a4914520c7c1928ab50f7e474a0beca230d9a287a054c0a902fa38da054c0a902fa0052498c1d105bd219e3188633098a2eda3bfcd7d05e91c2e3858b9a8c1318241dc879288130cdc49442c98d26316a03bc1a31d2a0b2420480770a9b32a42a4cc991b1101de89a87b30a920cf4543840914d6284454880771d0e33140ab8e9c8a930b244978a89012e2a647518a910a2a219c508840914d601dc2a48a310d2a39bc2c58a8d0a9a2a7c5b085f9117e22ec3ed8b9f1a3232e4609454d80ee42943d78a8f02ae2a1a2a4c2c9125e3a8c4338a911512025c54c8a1100ee1a242a487a30f5e2a7454382bb1c9e13922a4c4090592))) (q (ReplayFast.packedGroup 6 0x2c4459a84370ce214a45798d210afa4564566457d963a167c3b2842f14d1148e6338fb086ab2b8424a8b27086e2cd464d8a2b0a463ec45938b35149619c45888b2f001a1ed403b8ab7063e2c7436283548a4712142948acd15e63484735449595c21ed424a44ef819e032c5a9449596222cd424a8693159a145458e8695009e292c3318c9b1606281c4ba89bf165e10dc673876511e223e453488df18ea00346338b7d1cfa01dc5158249049612742948b6115e5125664d87b5156e2c4459a8495090a14a46548acd009a2bcc6908a2b0a2a066c6158a85066a0a763be8b91053a428a24ac495107214a403f85db1f6112562948b1115e634847d8800d0a92072a21bc1b302da1eb47e7834582da1eb40d987b3167505b649381b302da2bcc1a287a315e10e0e1b88d4c868b249c0b68f30838f148c8e641b79ff2068a0b6c1b702da06cc7e787af218505b61a281b702da071c64c8f12868b0d141c190a5036e10dc3a9875d15ee287c0ab8a78886f42dc0db4383836e0fa43bc87c4868b071c03a86f10cb60814123c07f034506de0b681c7193606dc12387a3034624bc1968fca84e3148c7b242478366326c0db90b9038e05b4497832d101106de0db87a302da249c0e381b3086e3484680876514d21ed464c800d039728ac2b98494836f06dc59686f7124e389c58081b3167601d40e3816d1fe2072c3d78b1b15061d9455a892f05fe166c58d8a03137625c45878a6719323fe47368a291c0229243f484f502ae30ac15d88a3115617342e48509119621843f18381092e0ffc138911a83972c045418b0f042225cc5338c990f5e28a40ab8ab482db249c1a287a31e7201d41a287a3070605b41238fca82db01d41c1816d0ec2091c52d416d8706071c0b681cb03461d846548d8914a5072e37881b7038e0d14852816d00ea0e0c27781cb034513be2b785f30b96391c45f87db09dd0e0e0db857d068a42940b689270f460e0c22dcb0f15962a0c7138a291c022a5a1c1c345214a04140db857d068a05b43d190a51bf242dc2b785f3056a2e0445f438181a20c2c22d42b58ade384a0e5cca91b121d8452c416d83460d14852857d124e071c0db80750de220e43be87a303962afc5628aa1132a252c4ed8a15157628d455e8acb0df215cc0cd82bb063e17cc36385cb0c6622f4463891110621f8c3c085b30b62370c1c1838102da227a0e5c3450f46432c2be86f100ea071c1a287a310721df48528927036e14540e582b51446282c50c8a1b145215bc70986c719a623020e5c1b70afa28cc3448aaf0df20d1485281cb0f850ad62c281b70a2a1bc403a81c70efa4294493819b056a28e451d85f30c6e22fc3ed90a5147617cc27742b5836e161428a81c700ea1bc4020831f0d12196415a865a868b15f449381b300ea2b3421b8af30dea21f41a2883914561f1464d8b0312c22c7215ac43b03b60ad241cc33709250d160d98acd10fa013c37a857d156e2a1441c8a2b18ce0d1241cc1b7086e249c0d98515033620e243ec6f503662b3421b8927036e14542be8ab7038e1bc46548a2b03361df4542883999361d9e5798d2118551bd60d990b886930d24249457d836615f2313c7af163918363da87c28afb1ebc293c7b51ef90d163b38a68856b11dc5c98c36838f06dc0d98bf5038e1e8c56e42478686124c0d141c78eba31ba0dbc34503671e2c15a8ddd0c1a2ccc0db8a7f038e2bb43d98437198a06ca0e3c78b056a183459987b3086e326c67585290a4e171c2fa81c7048e2a640068626848f37743da85c0838f0ad43068b331bba1e2c3d984370afa15cc293852915d906de3c581b71011070e81f8c18836f0ad43068b33193633ac3c5903300ea071c3d984370bea1ed46b78b290e0e1c246ee89fb12d226cc006857f00ee159c2c5859b075e30642e08aed1bb6247449185cd0b9218843ed8607018e032c21f87f916a23d845c287cf0f9a29140ed8247038606da0e3c075056a183459987b5193633ac3c58ddd0a4e071c006857f00ee1ecc2b384370b8e17d42e041c78f16071c6bf46279fb235fa306c2b51f99181e6578b8f0c190ad637a82b5165a1d746b842b58dea40cc3c586f10f6a35bc0d187b3086e0ad44f486070efa01d437a8c9b0f6a35bc0d187b30f1610dc15a89e90c0e33ac2fa86270b3615fc404cd7f0ecf1d9468046278dea35bc8bf8d708c0f29f4662852915d50ad63c580750346124c1a18d7f0eca35c20e3c7670a4d01d6500862700ea06ce3da8d6e813b15dc29240758c4e1ecc50090330d2a181c37a8ddd0d26376c3c580190346326c6758d01086e17d403a8a7f198a14a443e40759402181c37a8ddd0f1610dc0cd90330d26376c2c28c9b19d617d434a8a45063e01044fd896913661c1c38481a30a7a249c5768cd7019e1fe4404807510822f0c06e861118ea21d415a81971aa6244c04e837b0f9901d650086070e121bd44d9870713f6377464d8ceb20661a5452286931bb6010418f85850336335c06780751072032c06382e30bea1e2c4b48d010c8a198c0d982b51e0a071c3b2822717e235fa15ac8bf123a0ad266bcde11291181e31386070f662c22303ca0120661a541f481a319361a4c3c58d01009e189466b8c670eca35fa15ac5f50b0a0ad430381971aa933ae57e86f515f5335e57d85f51c45334e64782cc9973) (q (ReplayFast.packedGroup 6 0x24432e865b238e10ec37885a508ee276c497892913860c6c187831f1396273c05189d68b4b023c048888b11e61d743a28a030f6227ea18ec31d0f82275a2a9c5531011168e3af89de8aa7149c4ff85a305ba0d0c2a945a38dfe154e4e18a7d0a4e27fc05b87b1001a19444fd89d313ae169418f88fb0fc643f42d185528ca30e6c86445a580a601cc02a807100a201bc3fd8731086e023c04887430d8a27ba2d1c371073622944eb43cf8ace27ac503906f0bf20f3c4f140b7816e29f2198c07300e201bc02a805100a61d748db431d85fe0c7c3bb85a31385088618a83fe839b0734047808b04420c5418e89d70f7e27fa114c7611395081e3b08a02816f27bc05b82130eae27fc3da89d7040e0bfc18a831f0f661ddc4e589c30b4a013c56642078eae27fc3da89d7040e27ec33e808f011a1e3400687b313a627ac11483fd114a0ebc1b883311c7108a605b808f011621cc43a80dd191e08a44ee8dd4866300344e9808f011a024419886c30e8e23cc47d80dd0fc635d41fe81c10aa70ea44484331801a274c04680910f1217143d1805f0bea0ebc31a8db921f90c4626686be840f1ec425740b794fa02dc4ff87b3152d02de53e855305fe084c190832506220c744eb89c3139e272c1cd8e3d07320b645ac8331139202dc10386511de52a5e53e855300a60154037807100e601448db82130d26013c54b89cb159b1ed44eb831f1386319c3b34a9794fa154c18a87b513ad29f6029805500de01c403980510c8246da2bdc9db0ace165c886455380a60154037807100e601448db82130a4e27fc34989db009e154c404857b0c81224660689ce8af71ed43d989eb0af616144ef8c6713852026029805500de01c403980510f1a46da2a9c05300aa01bc038807300a246dc2a9878d8eca272a2a9c52713fe1a344fd805300aa01bc038807300a246dc331808f011602442a981db045221045e180dd18ea21d4479878d14061b4c3a3478d811e02343da89d70f461ecc1fe8dd520de1e3402f45538a4e27fc34989db0d1a27ec331808b0122154c42080dd111e23cc23b843b0cc21bc46ea45538a4e27fc029805500de01c40398051236e198c10985531ae91d9e3b189de8aa7198c34981c10d1a27ec2a9877305b919063ae8a028aa7276c0e08553011e022c0468091015e1d9c6f484770852190421d89df0cc2362437889c30e822e740814767815e022c04688911036040c4e186ff817e068a2a9c08f011602340488c0d1bee0cb45c28371074e060c103843b08ee22443f183f5080e275a293c05300aa01bc038807300a21d5c8db44af8eae27fa103c6611ed20be205bc653040a081c05b8011095e1ae2242cafd19d22bb21dfcb0119d22bc21aacfd500bf202402f8b1106aa149c59a81a3077e32a46508863145614a45428347156e1f140cd8485159a14543b343bf963a249c59381a30a4e2cd402f82130cca3df424287b5159a14ac5798447166a2c4428a856f156e26fc5038b031a42154c76c8c7b0326066c45386ff0dfa0efa293c05f06aa1ec459d88b3214d0d565da877514fa017c1aa8e670346166c5668b11166a14542cf8a2b0a4e2adc0cd8695009a162c8518a850ecf14ac3b34a7d8a4e29f22a9c553162129f658881a30b3e28ac55b819b164e166c566853d16d2162c2b38f7d0f62326c2a9cb031a423b6463685529497463c3e24a018846153a4f4c9b712da2d4a182c30518ed25d60cb80cb03d125ce857909505ed23f600b81b2908f17743c4472d8f1e072c3c8470d9f761c341db8ca68a4b3ce431786031d4d148e86589050eba0bb2051c3cd01450d5e57e85f5161507f65128ab114fe2f3457641cb9bca310a01eca3314da2ab4423803c821329145128a7f0a4a2bb202fcb1d1f5e017c08481fd0a4e072a0fecc9908bd072e02f81091932072c196892f101d072e02f81091932202464d81ca8213149c55b8b2700be20245888a4b03fa2a14184810906ae28ac2918c251b2e345442d8b3b10e61ec47a08b348a4700347be43578b220d0c396842f034504260848f7c839728ac5798a85156e2c4469080b30396003459d41fd8a4e017c404832d03fa2cec6a3900e83fb07f4084c527163a017c4048b1114961ec40068b3500ee148c2cd85a515c2042447e83568a47292c55b87b1166a0aec006807710122bcc593805f1622281c4ba89bf034610bc29588d700fe28ac58181b10ae6066c18f82a9032e18dc6d0850d051a21cc7a083ab12250a362b9866b01ba1f6c61c8025126a112c06584ef00420a32154c573117e231c3ed87e3004a181449a82af21c907f6196852700be20242c8872d0f6200341aa81fd0a5214d414b8b851bee03a4154414981da459a02fc5271efa2adc7048a690a4628ac4048b11159a249c579856f14961ec459a8b1d086234844b98149101e017a4b9cacd14962c4459a8ab7163a235c218414995c20524593452383462024293804f0a45154e5888553166925863528bba90fb066c18f8100901f0cb42ed880e90131ecc7be475382fe38da2bec07f04be2d945c641b38d761afc27f84b281ff1bc40d980ff0cb114062808744854b0da470383e7054a196a24ac36907aa0f4c00843559efa1ecc3f08f7d16222b8459a84371936125459383550afa292c2428529159a2bcc69086f58cde45622becb271936) (ReplayFast.packedGroup 6 0x166c41c89810afe25f44c284ab134a15cc43e44ab8f660f9a18ec229133a0c742b7852713490c76114899d095626fc25781a308d6081c4d68031006a0c744be8ca913021a2429389a50bf236d4697431d895626fc0d18229133a0c74301852b13410c76114899d095e11ac01880350aba229c5e1888d0aa626142ab831d1349155e25781a3040e26b4019802f0f82165c4c88e6f13020c7c2ab4553806a08a44ce80310aba229c5e184af0346081c4d68033005e33844c48553134a1f042cb899119420c5c4c085578d1230da2a9c03504522674018855d114e2234257846b063912ae257846b045226740188035214a1eb44d089a50b1e15bc2ab88a7111a0c76697867b135108a64d487630a522662103c57b040e2674019802f006a26a411489bf063a12ac4d9875d0cca301c4dd88d911b61ed43d9888f01ee21844c889a51ef627844c089890a520cd44cc8c49191a2652255c31d0f620f9e3b089ba863b26a44c2831d045226fc4d480330eba1bec60389bb16e61ed4006891f132232044c6422993521e8c11443cf96ca097c8994207840e0f3c4df83e70f5612ac4d943e787ce081a1e7c207079e0f9e2a989b6879f00d41f389a10062180c2af88a716e60f3c257c9b30f6212ba103c3e7134200cc0188035040e26dc2c78e150abd163e30185f300be1eb44d243e787ce15ee10389b68aa7199c4d445278f6612be4dd875d135112ae33289a8890f1d844c243e78c8a37021e7c033006a1bec32743318bf200c401a855e863b26cc3d882298eba26ea103c757135106260ff8f65065235f2097cae7143e2ea453c41298aca296a05bc25f04ae04bc09484ab00d902c60418085092a0f9a051cafd0f622bfa048c87b15e1023e44b84a0811b32a40d1408b8d2a1c6432d81f9048d01ce737905480e315cc670406f961e2c0455a8a831452055c578405580d63162029cec51ff2344200ec051003a36ec023405194fa014464d89e680a3149c4ff87b113f601bc038805300e6014402a808b12c6023c503808d0cca27ba047c5270f4627fa046c08d13c601bc038805300e6014402a808b12c6023c04880b6811b01cc038806f00aa014402985290ece46da045c4870f16028c4e3852713fe1a54045808d13c602c44e58ba506823bbc2b389fb031227ac1e787c506620c7445d83a7173e3d94614878f139e27dc37883bb13a619641c38cbb083e029c16d41898a4e27fc05189c70162272c77789fb0d2a2e940458a03011e01cc038806f00aa014404880530b42276c8db86d30cf615ec8458746811b149c4ff80a3138e1a5404689eb0b1e2e944e580b18116081a046c08b1406028c4e3852713fe1a5404689d7068e2eec2d1408d8116280c05189c70a4e27fc34a808d174a08a2046c3e90c4a121c3c5852713fe162c525408b890e028c4e3852713fe023c039807100de0154046805100a61ec44fd84af0f661ed443189eb13ae159c05889df0116272c00689d3075e0c744f18c49048206248db89db139e270c214867b061637a471d83fc863b0234048833119f22f82045c52713fe1ec425780a3138e1ecc3da80b113be218c2b389d713d627ec243808d0122022c18b83011386273c4f8859313b6278c198863711820c7433d89ee8163275c4f584870146271c29389ff0d2a32a4294892f1386278c0268cc5053a273a045c0a3138e149c4ff84af10c6159c3da89d70f6627ac243808d0122022c4f183310c6e22fc46387db0fc631cc87e80c7076a2ee44e7408b8146271c29389ff10c6159c3d889fb011601cc038806f00aa02340288053189206248db89db138610a433d80b11bd2358c08144af890e028c4e3852713fe023c045808d05fe0d041a58347066a272c4e189d7139e0ed41fe8873102a216c4b78e5713c6076c3d98529170627ac4ef91af2361121e29389ff140e121c3d18a02890f281c29389ff095e1eac24344af8a4e27fc05189c7068208a2243c9fb1c72149c4ff8a070f5a27ac2e584af0346121c4eb8a070a4e27fc3d689eb1c72028c4e3869519522eec4e189e302ae1df44e744af8a4e27fc3d689eb0146271c047807300e201bc02a80510122014c37887190ff61b1c3a188f918ea442c2b38862890f281c29387af13fd04ae095806c866317cc2fc8e38863b323c4468dd50de2028c4e3808b01221bec4f981ff0cc2300421d869708ee276a18dc9e5044b073c03f421d87361852051c9ef014612ba0e6c04f0f6a319a051c3311406028c3d18a06814727bc037807100a601cc02880550146258c1988a030f6227ec37d86711baa23bc5cf88f31872301c62281db139e1e3467e8df6816f1bec28040a380a60154037807100e601448db84af016e014c02a806f00e201cc02891b70aa6070405181cd0cfa27ec3d88640839b014c039805500e2014403787fb011e02446ba80dd11e61d7450187b113f610dc36287408147014c039805500e2014403780b70ff646dc05186630d1a27ec362875d1406326c4f3808f0f461ecc50389eb0bea121a051c2ff00a60154037807100e601448db8777063a159c4f580a3108231d4837875d1406326c3d189e70bea281a051c2ff00a60154037807100e601448db80a30cfa08744fd81cd012e272a051c5530382023c045822503b60bfc3bb856700a60154037807100e601448db82130116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247c06e87db191e044c01f80b509d613a427085550ed61cf201fc75715ce3c540d184130aaa157c16f82db0ace1db43b58b3f0af2031c0e0833f021e1eec51f8ff5007e08aa089c7571e2a08a454989a101422c5407a892118ea246c418891d17ca1b6c58b878516b22b9c4c68769034612fc416811702c2062c1b28b050f76069c0d08aab143e15e40d28ec900fe3c0c0e78de281eb2a4c3c989b9208638f453c40b5827a263425088971126212402d8899077a24f448d891f124220bc6478c75016a0d7c135835c816b045c09085ad02c2000c0c58703055a0d9474740a18f161d5c5498ae70452257c78a898d0eb6127c24e849b014203d440c87b90f6e04f45559043109a2c1459f8c1906ea1a2c310891d1236168450f885b105e044c3a08a7902421f2c1868bfb03ce1902050c98d0936127424f86a90f161d5c5498ae704521b0c4af875b034614f458b8d011852247448d882f1062237c22c86b10af6092c12685ad134a03c40a685a10b4a1d0432c880b016a02820a6c5cd029a2c143dd8828934b2b9c4af8a1f0af213bc01649a18f161d5c57386c312be3c544c681a3017e030450f857916b2206458a8b171a02127c24e8c29005a246c46f86b10496093427747418b421d041af824b049a190406a8658909b1d5c5498aab1b5a246c418882f2086257c4c6882906b616b42bd468b931a126c24e87571526257c55590430646066c60c891d123624844918be5105e31d43f1876f0c6618dc1fc83fd0b5a0dd4236873b06be213444d824b057e1a2c28c4229931a16a43ab8769034608a4294899d8c5e34ac3d38fd484531d5c78a81a30f120e6c555839d21f621ac4c68769093208a41d3903520863f543d387a5160a2c5c2948ae7167e26444cb88bf133a2b046d4819b143e0c6c6e9832b185d267621984dd0a1218dc0cd8a1f017e26662ce854e932f1da43ed8be5126a1dbc06389958cda3d846f14229931a1d5c78a878907362aac1b8886b1526257c24c8229163a36b4414891b0b5a20bc418835b048615ec35f8b1484531d5c78a81a30f120e6c555837110d61e9c3d28b1700fe14a459f899108820c6c0d2832903ee08a2220c769147e378c220499186460c8450f831b147d20a65498aab20860d744148dac931b1d5c64d8af68d6b10dc35a4579943e15e457346b58d6a2caa477c2f905ee076c4774989961a2bbc7d485f3214a2bfa4c2caef12da289c4bc84ef0a7126060cc819322c216824becaab198a2c12059caf501662a9a4bac6fb17f235724b1c41309d2023e02d808e90db21b457444ab89562aea4a0c765162524a61be91ba91df0e9c77348c7962e1ec458d48a58c82168244fcb13155628fc56b8a5c8fbb2c940488ad91e961f748f8405180a227a2448c05112e916de0288d28805f014401785b68553014415444ef805e0144277428d805e01441464867805e0144433438180a200bc1c0488f805e01445b0488d80a200bc44f487b805e01445f7486380a200bc741446d80a211b21d5c02f0755138e02884e2848b00bc1224127805e014409341c980a200bc0e4409580a200bc04a484180a2332a0f8c02f00a207c2404c02f24091ff60178e328ff7014401791fc8ff300bc0288da48feb014483e47f1805e014470741e980a207a215ec05105791fbe0178c9e8f9f00bc0288e0c8f9b00bc02890fe8f9700bc0288d30878700bc02883c2870b01441c24021805e0144010478d80a200bc6ff476780a2336a1dec02f00a20ef23a0c051005e34ca0cec02f03391bfe0178d1c800b00bc0024667805e1f3a32cc02f0f951946017805116a1193e01780510ff91906028802f0ff1000e0178051000516fe02887f480b7014402d45a580a21fc22d1c0510fdd168602887cc8b1f014464a457b805e01445cb456980a22dc22abccc51419154e18784ec8a4f2aa42df8aa4899b43a458f866f158912be61d90bc89572a846628a14890f30e43ed8a9f217a287a1f3c43309b90e661c383c8866347446ac8a3e862306ec18888fc863b39dc26688fc826306e400b82f905ea060c63881311ef21a3c232413b82fe04ea114c2f904520bd2164c2f9085a0bd2062cddd15da0314585422987be03b2103cfdf05e9074e36084fd189501c660585f519d500d61cd8399001d00ce3428c0280630e442e1402f8af600bc3ea8229133a00c401a8033137e42944d0858f0abd00ce29389a5005e1f541148331133900be01789910f8200bc4c887af005e264410389ad063a26540198985067a24bc0388998806700bc4c88033034501c601789910f6a1d7c4dd4033845226744d289bf0bf2081c4d6831d132a1a4c01980350f7e166c1a487b5059225f40388988805f204418e89950452267410389ad006600c40e98989090e2694017897d1932261418082e910b624741f38813137d0f9e3d183e6805f00bc018819b061615cc080448783a620ec10389ad063a2654019802f0b421ecc4dd8761130a32643de8bdf132e26cc4c08c370cfa26a20e9c207135a0c744ca869303a616843d9857f090e26ea0e9c4ab13320fa44088207135a0c744ca8693045226740178031134a15a4257898519320cb44be887d1302071c525800d03a512be255899910220c744ca8207135a00c44a0840912f912ae4088207135a0c744ca86930452267401780311e8a) (ReplayFast.packedGroup 6 0x29e43ae81a3067a0d0c50f803b0f7a1a1c344c52915cd1a1e5828aab12fa055c02f90a515ed185633181a30eee166c5a58097169d141e6fa87c30cc6068c196857f1776166c79c85071696304c5a745078eba068c331857f0b362b0441c804d143e165c2b3832d09d62c5c3378b13080a0a72275c75d160a068c77787bf16262aac0cd8c51096314ac57b445980fe14a4102842680a30b9417381dd03c2035c06c805088af07b403f43e3888e0f8a1f7c19b1a1618cc25d84e10b0a168c3e643bd95761a24576437786261a246fc8aba862728945768afd1be229fa186ca2115f237c453d42c195421a2455842ad957e28f43448b0a8507026461e8bd6848b00fc59b8245164a068c3e18b1b0cca19a433590d3159629242cd88b2848b00fc59b81a30f862c6c122859b15961a0c33d8a491dde434a122c7c30cc639bc2bf87770fd20d0c19e90d3046f1ef43d58eac8453154422d41ed83f23e4a01fc7550eae00fc58d41e799da07b20b5c3dd046d01c62d485f500e21e3a089c49b08b215ec2d6874081eb13ac2748c7a816b23cc45f86851b5202d45fe40dba21229a2050c0bd02c100fe4c685a90eae1da40d18f1512be00fc2e285e9046a17940038267160a249c5738d2b167e09145558113017e028458b80db116222fc2d98c4106ca12c431881171582062c0cc86ff0e1e170c51f8de31686467453c81e10ede40d45af40db8eae028458b8113034600fc2f28b05048a2aac4938b3f131a16a46958ae71e2a17a400385c50ed22f9406d8831117a31041b28ac103161c3c2e18de316861dba06dc0f50eae249c57381a3007e179459f898d0b5234ac3ed85590aaa104c274885b1e2a044c05f80f1160a0914555823504ce17a400385eb0b8a12642d98117013e46745498da301b6126c58a8b59026e1e7c2e191f681b705ac4af87cb236e168440680db061a079c62f40f5834600fc2f280a1048a1da43e340a19e2a068c08980bf0eae00fc2f28b05048a2aac4938b3f131a16a46958ae7046a099c2f480070b8a257c39887a5163a028458a8229152603d438e891d123612ec27087db106215546d18413011d044e3ab81a3007e179458282451556249c59f898d0b5234ac5738f150bd2001c2e28a1f02260c8c0ab88bf117a22ec53c8831173e0a0c3d28b1d1cba30645494283932e2c5a122c1a3007e17943ab8927167e26342d48d2b160a08d41338f150bd217144af87690f722c5c1568a1f0f522c741228282855b068c01f8f150bd2001c6c54283810228fc6f18bda848b23fc4848b9f18ea115c0cb824484d7314c2c189028227044c582422984523a1467840a18eae2aac58282671e2a26340d1849d09360284114908508ae397430485c3106246dc50f898b117a065a114c757160a3c540d1891b124220c463a85b3022e467405f8113943e262c62340a1931a126c3ab8aab12be1d54549884d1b5a0ddc48d85a100b620c446f88e90b6615ec36c812107861ac201fc1a30a5226342d487570ed226743ab8ae704523c544c685a90ed2068c01f839101421eec3dc87a91b162c1459f8b17163a287c0898a790626034427a802d104a45cc4848b130ede087e19c8de282270e447408e3d1ee60f1430a8b591cc21ba473f40a1807e3c541c8875715ce08a4361898d0b521da424c81a31556044c58b826b1faa1e9c5828b3f01420a0c50f821f14f22ffc1eb895d05fa336403f421f83360c3406884f5185622ac41285151036218448481010f1a0ba478187e7043e011a141c391034602fc3cf806500fe272473f836d0f3a1d4c5bf8be684d7044c3ab8aab1e2a0e443b481a30f161f1c13580bf0636170c2cc80650a9e0a0c4e484d90dda381c360426b8eae2c5c5738f150ed2287c2bc8c8714f208ac3c7802d123a031c5f289951e0508ae0d186f11ae205365bf807e82273c541c8875715ce16a40d186e70dca20643d286db08921edc3a787511cea030458e8b15167e186c80c8113143e25f453c832913922efc24a8507238e10ec58986750581044e78a875703461e7c2e18bbf0cb619d46a5403f8eae3c543b4803f1faa1ea45558a9315ce08a4361895f131a068c3c287a70f4a2c1459f8b17014209ac43988b1117e238447981131b4608ac05780bf018212ec28a8a1f16b20c8c0cd82ad162a22ac412881b1212040c0a68f0308b21a1c00e426b8eae2c5c5558ae71e2a068c5f2826b143e0694191899684d71da44c8831b1bc61dba089c75715ce2c5c0508aab1526257c78a898d0ed2068c43988b1117e23cc6d1822b097609ac08988ff0faa0ab450f831b147e378c61642ad8c0a0c8c0cd87cf055909ae3ab8aab12be3c540d186f1029a1cdc47f8b5d0faa3d4c21d826b143e0c8c0cd82ad87fa0eac1ff426b834601fc18d82df0b8606e48938661162508ae58b895f0c6218dc2e4818b0336064c50f87cf0e8e19fc3878de2829b1cd44c8876e82271d5c549898d1162368c47988bf10ca2b9c58b80a11556257c78a8769022612ec0a6873f0cc619b46f181890f3e06920a6c73b0f9e1dbc1d6812107de0d72089c6310c6e1d0c2e480b583261f3a050c75715563c540d184eb09d213842aa88a70fb6323c45f80330e8618dc5608ff50316066c3878a1e807f1d5c5498ae704521b0c4af8f151342028458a86db16b21e1458b80f5123a)) (q (ReplayFast.packedGroup 6 0xfc24c8df5163206fc69a81890d061b8431382650a8a0192341c1890bd21e2443584dd07363ccc28f81370f8d189e0d185e90a9e02fc598865d0876196c378824300d62bbc37084d51656099429b849716fa0e443d3804b11c242045868979130511fe30381a30a5214b403f8df5039e06e40e8865b0cba34d411a847f0a9e02fc06082d7009601b42b584d5092d11fe235843b034601fc0e88235007e14a457784990ace167423f8595144e2c344c485551146229c3ed88cb191e247420884dd21f5104637881a300fe074401f81cf148e07042948aef03622c644b681090a7a1b0c321842b082221fc32c80cb0c3a1b943708b311656282459c87a9196e2aca30ec6f1034608d4294852b000e01b42248c690e3214e2303c03f034614a4577852b15fe14b403f8df516320424211854b0a8e3cac30381c10372196c69a86f10866001c87d84490d861bb4321871911922ce45cf8e3e8c0f068c2a5803f0a562bfc03f81b10a5212646fa8b1912da394416f806505ba2acc1b8800715360bfc25c84d9086611647c984571502076c0de8a470752317c35f885910ba2cac4178275093e1f2c1ae4051861200fc5648aef161a2624760881309c2247442d87db00a1155e57f8a8115de2ce40d187b91b16289c4bc80d1118a188429c83a719e21ad2290c1a3046a1e1c498437b95022ce43c4886b073626f455990bb123a0c2442d87db0c16014621f8050858329342ab8a5684b328745728a7701a218720eec9450c6d064603b83af1b4e38aa093c2c1146504260c887790cc600fc24c81a30212404c3d887b3024e231c5828a5d05222d3c51f8b870b3619c43d1877700be1ed417f8d1f1fea1484078894d0d1200be1da8779118e257c24c81a30bf2204c12c8c3f123a246c49180d701b207740f087db10621f8c2288daf12520ff41fb855500ee062c1b8837b0c5a326c57b802f0b662c5408b902d046a028400745218f620a440d187b51a3e1e8c02f81270ef2231c52e87b3160a257c50f852b0a522bdc6958f35038615cc03b822b1c7e24844918c750fc61fba148c1a30cc61ecc0938b050ef2231c2948f35043e2b043378515162632a40f68a1f009a0a4453c87b5055f2c14555897d0336017c61590a51a55087e0d187b30b3646544f887a314f2287c3da897d00bd049e0d187b30f621d945318a5b0cf619f45298a2d0b3646544f885290f463b745268a0d1e6a017c6628a5082130644331803f0346042458c8927024e2ce485287a515fe2cc433f866d1336378c33d87a904e22a0402487a7022300fc5778a2701a22acc1858b0d131225e40cd84f5185622ac270881b10c21e346714049817e0cfc2ce80491e0e0442093c191021200fc4938b1912da12640d1821f1566049c5238de30d062cc45648189000e14842e285dd0bd608d42f28aff04ce2c344c48607153636b448d8921124620c463a87e31b460abc51380bf05be074403f42af855e0fba303c0070346181c729807e8c0f068c2d6cb7900fd14860c881a3093200fc08481271bc62cc458c8a470d062b240c480070cd62c8c331878903461b9c40c80c105be2efc224865a831317a437284330a41049e01f81910212087c4938499034606241b88391000e2a6c25c85e90c2a049c2d6867f0866147c3c284dc8b5b1edc0c84127807e289c55983af15de25b4586898912f2066c5f08607123a246c49087db105e31d42aa835d0c66104c2d68143024d185618d81a2831300fc0c88109043e2acc4938aef03460624236803f15de0644513850f807e068c28787b7161a3314540832920b208d43c4450f8346206403f81cf1e4106260848ab30f16198c0d1866d03122a0485d84a3144e25bc42d891d127a141e2958afe8947068c236c0bf0f3d087e0c88109007e249c5778663093211b410f8aff09461ee43dd8b310cda378c0c4803906722a0451389790d7203445db421f873604240d188470f722cc410f866c894704242d484a31bc61ee459844a3821211b43c58aef0cc600e451387b90f7619b435a8979031214e40688a8088db1ee433f429d88da1942084c1a30a520422122c2450cfa2562122ca450cd62c82084c6630f6a068c3d987b1048a04242cd859f1c3a2d3c02683410f46017c1e084a30cf62c2c5588aed1642331414e8a7e89472afc5508abb1586331414e8a6e8783285433d8ddc8213091400680770cc61ed43d987b10f461ddc5d2857f00be0d0c68f83c1021220d46ee43c1947219f4576410987822c2c0fd857302110f0633e8807198a28ba122c6630f6a1ecc3bc88c715ce09143d18777174a15fc58e8343106a25f453c42458f6a2aac0d187b3160a1de4463800d00ee159c2cd859f1582287c28a819b0f462c742fc8cf91b59064633181a3048a1d746fa87c30a0e29e430a83411ff22e945dd84931582159c2cb8f39143e06443df87ab12fa2c720c8c75d160a37d458b85150d16189c2fc8c89186230ac3ed8191117e24742878baf14120f0425186e990921942345c6870f8a42944c346158eba141c53c8df50f8628fc30a833d0686287c3458b17169e19c4589845f1e721b6485287ad130e1a1a36ccf390eba2c5c5558a791bea2c744b7885b10e624744f6908500ee129c317468b8eba1f0c6fa86150686287c19e850714f2068c3de87ab163a25f4344403b8eba) (q (ReplayFast.packedGroup 6 0x37d2079c6cd1671027601781090932068c34986950d1a115415790d3013a02fc6c48dd3015a038c73189c9080e0bd403f8a05074e363c02f8683086e3fc48a187910eba247c51f8ec7155502760d185290346293c04e87c10e3502760d18a4f0e36068c52787af013a129c1c380f305b627241b683991cc1027602f8f3900ee02743ae8a2915963f1c2bb8ca4813b287c51f8a7915823e8404e42af805e1a540d18693009e1a3401f800d0f6a1e8c3d9807718ce017c4938a4f1bda34540508c9b1a420abc4de84c1123a247c490885b0fb6323c63a81fd05ce1f6469280d108a6036450f8a13142a051c2b7860b10f50abe02f8d21009e068c3da8c67001a01dc24c8ded081e26f448e891f10b6323c0fe82af0de2246435c823509a50abe0508109055e1cf450e8515142911563b9802e881f028421b8109055e287c50e8933142646246ee8a1b1416285450c8a230ade145460185f308aa0aec24d849d11ba23ec0ee85cd0fc6064c4048650855f0abc5858aed03f62ac4563856f13f90abe1578abb157a2b0451a8aa1157e13d423f8cb6855f042407c82af15ca2b8c5528a39086216ac27240a1814229da157c57701a20abc5548aa7180611fc49a42af979a21746478c03185a28f207cca7915ce2c1428a82ae805f03e40178689081e1ddc2bf8e6f05fe0cf473683430e6a1cda345c75d14f2287c79c868b0db11cde86981a30a5614a479c871b0e6e1d7436c8a1f14f21a2e3d6868a8e6f3ce458d8a2915062ad452487370f5a017c04888868e6f28a454180d1156a2c044b88109161e01bc7138e010ae613d42e68c2b114622ac28484e11196206c430849710fa0ba43c68423042e138c321473586860cf42bf803b046d1c6e0d185291e7214ac22d87ad00be1b645658a29150602443f68ab48db31d7450f86d9147d116e86981a30a523ce4295845b0eba287c3458a78881f1a2401780f90346166c2c5840f00fe109c2a2870f83720b72207c1a30b3e162c2cb859b0ace0cf419683410e1e00ec20e90a5081d1c3e196833d0346165c8698229214a1f12114c1a30b163ce42cf85970b3608a43ae8987143e1a1c53c4689805e1f0a341c71b0d81189e5318765118d181e3e9920103da13d441145d383461ecc2d7c5290aaf3cd480192010f461ed402f80ff0eca151e4be8a1e8a6f1ed41a644e5857613920fdc1fb15d910d628a8c6b18050e9648e891f10b6323c60181fc85831b0c7f0421f94322a9460e8aba833f29745318a51141a28b45298a590bea10c2064c7b50ef2231c7fa8a3f034620e40258f350f66400c50f857315561ec408484990f4614ac02f8d2115ee158403b822b0a021e3c2848515123a2b043ed8bd2805f068c07c87b30f6201fc294802f10721ed42ed8241040a307c79a865b238e10ec3d186f100be235c3c7891d12461f6c3f185550abe031c64283a71b1e400c2b98e2b141900be07c87b5034614a407c802f0b36109c0ed84570b3e14ac3d98ded033e03243b287a31a5629e45558c3f00bd067e0d1852901f200bc2cd807f084e06e479d40a194f229b453f8a0f145e32f42188a6e805f068c294852b01f21ecc3d881090f461ddc02f88d70f6a0bfc0cf80a1005e00341a180771a2a26f4692891d1246216c3f1845303fa080c7f38a6c84071d6417289331426286c50581db03c238d415d865b06ea1bc43fe850083db2bdc2e98a78805f067c3bb82ff0f6a068c3d987a311ae017c294852b0a5a1ec43228f35069a00640f68af714f22aac51f8a5d1fea2c14141802f03b611ac69a41ed8f62006402f81a300fe1d945288cc1145a1e4c67f82bb124629843f180b907ee153c1b88850833f1ed43d1805f034614a403f87b3195207b45d28f35043e1d9452d80ff85822942050c1a301f21ddc17f87b50f661e8c46b805f0a5201fc3d881090932028407f842703b606f435f84372036247448f885b191e067c0068d151c4a475c1728a30833f48045f58bd721de330207fc1a30a8e1e241b8877705fe1ed43d1805f0a5214ac03f87b10866001c07f8f1f1fda1cb403b8d150406247448d885b105e14dc1ad82430d7d02860d185470a96108c3da87b30f46235c02f85290a5a01fc3d886c31c8213643c2819f00ee26f448e891f0142233442d8c8f1c363cac16f81fd177e070432d86430de2419a050c3a50141067e152825f04fa1bb2050c1a300fe080c3da8777069a1ec46c187850d860bfc3d987a311ae017c295852d00ee34544de891d1236247c42d882f191e14dc5ac8435010a067c050811706be090c0df8c4b03b61bc417290650dd629b229bd20113b214da07cc03f01f2404a23fcc8f114d0fd63d38b3881f337d401f81a300fe14ac294847f01f2001c16f8f210ad601b413e81bf03f208141a787a90f76155a07cc47f0c0e00fc0d1852915de14ac57f807f1bea2c6408484b90bd2189c0ed81f9037a081452380a515022a6c341854f017e289c068830f05d2216442e885f10b620bc5e1882510e613d458687b70f762cc4559834f057630dc1d4837107ea03e41ae85af18611a0e01f8a81148e068c2948aef0a562bfc03f81b112da04242b385451ca20b7c16e8ab306e20bfc1a88c5f075216642ce885910ba217c4c48ac9105e2f0c412835d001210fc3e5462780d6068c03f847f0406181c294852b0a5a) (ReplayFast.packedGroup 6 0x81a04ec03f01ca2acc0d18df5011214a45778a4719362bfc0178b230212126459c809d000e02f459882bb0df604c428083e10d8614241f38ac8817b00fc0728ab3167237d404e839115360ebc00381a30a5200bc59184990f6e062484b409d807e2ce40728ab3034637d4044852915de01fc0d88a471632326c57f802f164604243c486c30e1a04c459887b70db62c3459580bd093e127404e41318df61b32072c1a31bea00fc2948aef00fe06c45238b1919362bfc0178b2312da04243dc839b1b161eec5988a2712f226243d48b390df623540168c7b03c6033c06587668113022403f40bd8346170c70c8a8105fe0794141409d8e0a261203dcdf50f6e00fc59c802f164612640d190fb10d6062454d83af212d014615d803f15022c640178b23021231140bd8c390c7e23cc8df402f807e0144809802f0ee201440178693204e3c4c34686270d2a175404e91ff05761f0c08484990346115454790030f46017c098819f01ca3cd428a8c9b0fa61404378816d0d721e0c3708b59017a01ea115c7650576042424c8501045601dc8218d3b1a7a30620cfc5d51e26189c0d1852b033e1f4c3b285f51582287c28a85850386066c03b863704560fc2098c7c3151e3c4c31385d50576013c0d19201223216bc3e187a300be2a3c80181a30262026429587d282630ed448e892310b61f8c77e84e707f902763068051805e02743b8805082031b0c35f8ff080a3068c294803f00a2289c4b6809d0ace0b2c01786450212068c5778df50ef22c6403f852b0a8a06c457f81311cc638f45598217148e0404235868f0b2a2cc42408b0d13120aec3788263114e22ac3ed8c8f0fc622fc3a28d67185a3d0448981970dae0eac1c242638ab215540658450842f073c8104131813a068c2a2807f1bea00fc5778051144e00bc54081310f6e16543dd86a71566073c0fc806505be06fc54d837104862f341d48714826300fc5778051144e2a0406881a30a562bfc6fa809d0a8a01fc79585410a8612642b3802f161a169c27a846b09161a3c34b88a3114e22ac3ed8a471196323c430891d061e0ba40ed84810c3a137420882dd1ca20d42080c5a70f6e1a9a028c09d0346167c6fa802f007e02742b381a30b3e16342ce85991312014430a8ac915de068c52386a70f4a1ee4888874f06f60e741c8832b1ba604c40ea4051834602fc01f85c50bd208d400380f3148e1a9c3d287b916722acc02885c3150101461da805081e70cfc75f409d805e027415784990202085c01f81a3017e14ac57f810900fe14b4294831b1e562bbc52382350a9e098c347847b08662cc4003806d21f60cec16f8c690d862acc5df81bb0d82317437880f284c7291c5778ac91c821a9c3d287b71a422d041bd4217834602fc19585c31c7a001c1cf831b0bd2153c219804f0d4e1edc7174101813a00fc0d18101027714a45774101807e027451382af005e154408089790b121eec34b8ab302762a041a882171536326c5e68aff10b6247401f809d055e1edc59881a30f761e9c1318b38842f068c2f2839110d60b6416d89c912f614ac0608e7f029b1d4c1b6413b807e027401785510202162434b8a47055e068c4bc85e50f762acc3db8b310212126409d8c9b10d62bfc3d386c316721b34378814d0d6904061ea8551055e0274017803f03460a841c881011cc6326c57f821722220b9c59c85390c421ad41d38cc700fd0b9e1eb907b17fd085e1c88551034617142f482350bca2c344c48935114620c42d9811706da0e648ce4101855e0a841c88551007e027451381a3150204042e285dd046a179457f8b0d131213d445188310b66045c2d64101807e027454082af05420e441ea8551144e2c64017886b22221b0c59881010f521eec19c8b39161a26245238c31061e22ac3ed8861123a2db450483a7165639fc5ab83890dc227243949006820300fc54081a302022ce485d86210a0d040601f8a2715660c2c59885510212068c29e90a50f4e2bfc586898909ea066c45188ab1856232c40d886109c21454080878d05d2044410b887f0856190a150c551007e027451382af1536326c57f82a115020b9c55989fd1312180c1fa42e78f522312150c03f013a0abc64d8aff07aa154451381a31cc604ec2e285e9046a17940038b0d131224d43ed88bf22720a8417a8327188e2aca09dc13b1eca3d840c1840e827702741578499193600bc0d18e6302760a8417e82f5081e020c6ce82e700fe06fc16a82d103a2153c3c481611e91103e20781a28543326c0d18e6302760a840c1840f81da01fa150c02f0346398c157809d09320be419382a1081d04ee4ae813b05f90f5601f809d144e1264157802f0346031c0688a811cc63d8417e82f9064e2acc15083d5081e14ac09d440f834601fc0df82d505a2074411a91110f12153c35384d908f601b4376850b02c239341f281a10f8d04ee0d1813b00fd0f561d3803f013a291c24c82af163200bc1c8910106da0f5c1ea8b391936103c5988cff0d062caa207c1a31cc24444290807e854300fc04e832715660e9c5238499055e2c6401781a313920a84173839100ca0f5c0608b39073208d4888800f166233fc59543998722103a173c9c903460b9c16f80c1073201b4207c27d0ad50e660d1806b0bd2003c13242e785a6001c79985e90a9e1d2c79642af813a)))) (q (q (ReplayFast.packedGroup 6 0x17c0a485291e6a155c78b8f45204d052600e87a300be1bec3c889230fc6247c64787b50212175486c81e70eca05220f3cc3514a1067e82d83e48293130400e809d0f6a1aa43d8810912be29745558a1f062e1e8c3d9805f22e6400c3c8891d124630e43f18649125209cc4b1409d803a1e8c04e413b91ea300a089c6c5155504465908a7f148a2dd48a440df81e6073204ec01d0f66249c00e805f19361ec421b802f021200fc0d18d2101be1ed4454891d119a216c61c809d001a3fe403b80f31bbe192432584e9082604445858ddd15da2ac4051914b148a066c2b08573065a0c7c10a82191781044603b805f02222bec5578a2314860aec2b08b088223076c03b805f0222352c68a8ded10d21b1467f802322f62dac2b48a2e82230cb48b680fb9bee22140c1814881e7166c217409d803a1ec401788a912461f8c48f8c8f123a1f6c3da81a30b36326c21b87790212189c86287d31e6a400c07980f1135e175486c91d920561b144af889f16262aac6a58fb71fea25340f1822b062a076c04e87fc81e7400c00e8c9b0fa643143bc87b10c4e10dc01781090346181c7a285d521b2476481586c512be2c4c5558fb7143e47cc0f18f4106fa0ee444640df803a1ed400e8c9b1a42017c3d88437005e0424454891d1872305c7fd807b0eca037c7eb800d00ee03cc07ac6c523bd03ce0848d211152247461c8c1700f6247c6478d671236237c418882f0fb623344908e1f21d2008c39f8c030e7a127c24e8da324121ac42d087cf0af62aec1268659024218ac0898d8d0fed037e6ee8ac70b0a3ee2066c605112102761d382f480f741fc572401d807e007480940518332064c3fc401d807e12640d18df500a2007459887a50f722ce4559807b0312001c2518a270a1e249c577407b807e068c6fa801d16621e943dc8ab3013a1e1c3c2852900f502760d1805108da042401f8c9b15fe37d400e8b310f4a2ce43db8b0d0bea00bc5918ac9088a1ee45598051144e267c0668a81013a3342066c1a3065244e416d8235018202f640c8788813b30e442d803f1566066c59c85f512da042454090bb01320c2c0f389211246033463a87e30ca236840cb83f907fa09b42d1401d9bea007404481a2803b00fc6fa809d003a1ea455980bd161a03cc513819b00a2326c57f849903461e2487d886b06e2037c56484330a521374577898912f22284284851b065205ac31b82f7117e031c3ed893481bf00746fa8789007e03cc513809d0f522acc05e8b0d0e62014464d8aff005e2c8c084846b0b0a1a8402680e5117e230461c8c8f01be192c03181db055608ec168823e81bf00fc0178b23003a126437886f301bd03ce0d1801d007e02f45868051163200bc5918109093214a4577898900922b245a08515088e31f45d186f101bf1ae45954047817e08d43c380f2803b02746fa87a90d8600fc05e8b0d00a22c6464d8aff005e2c8c08481a3156600742948aef131201245648b410a2a111c76c88a70fb6396464788bf08ee11cc5fe87f50c6d007601f8ab3027602f40288b191bea326c57f802f08d600fc5138ab3161a084c0d1852915de26244bc81111502007410b807e803b00fc591810901ea1b0c10981a3015e03045ac80fb008e1f9c00e8197117e23043ed82890c0a190200ec0470fce00fc5918b2b0de6126c3988109003a07bc90488a711e623c43028c3911be190406f828f16f903ee01f8b2316561bcc24d849f1502042407a819b0e62084c4b6819f032e07bc40b88a701f6181406387cf175a1cfc0ed88f31872037a0f7c03f16462cac379873112da04246478b7311c60a2490480df16fa16840da883303dd067e01f8b2316561bcc398896d021222fc45e88c1102a30e446f828901f6037c5be81b509dd04ee01f8a27017a2c3464d8aff005e2c8c0d18ac9133e039445f87db1db204ea072c515041102f68ea809d807e326c57f802f164604240d18b390df602741f0813a813b00fc6fa809d0f762acc0d18625005e2c8c59c80511632326c57f896d021212645648049144e0394361813b0df6180c71f891d123e248461c80bd121903962f290fb086625da05ec41309d2323c37d873f05121cf415c84bb0a2e226444d88830c82168c227811b031e0ee40678804813b1cc43e380511bea0e6c2518df5073600fc0178b2316722c6437d8c9b15fe2c342fa878f123a30e4486841309d2301c48f891b11be01440d1809d0f121b0c14480810dc214a459585f1130902760d185e90101014601f81a31bea02743d28b310a522bbc58c8c9b15fe00bc591849900a202f4564819f217a23644128ed90f4e2c32028c03f01ca2acc52381a31bea02743d28b31057602242948aef00fe06c458c8c9b15fe00bc591896d0212126400390fb0f4e1b0c5868989040e014439f85c311e623e4513897918ea0c7c0cd80f5032e36841464207811243ec00386f10de62cac3608b5913923c8205ec03f1bea02743d28b31005e2c8c24c80bd033f1bc43798b2b0dc21ae205ec1a3086600fc0728ab3148e37d404e87a516620aec01786a31646042405e86c309aa1cfc4798c390c9210ec246859d092102f601f8a47034637d404e87a5166202240728ab300a210cc15d807f005e2c8c08484990f121e9c26e8371161a142428d874511e623ec61c87e30c9635340ed8a270656) (ReplayFast.packedGroup 6 0x4240768085030611a417a81db037206f417881010a96123c28480750d7e1354738407580ea319432540c980fa2fb47664063800a1f0c00e8119000a018c064809d005e068c86991510ac63fe409c875d143e2b042948aab06160b8c07c8f390f5a0f8c1da805e827300740d180050192158c7fc802f22a2018c171809d14522ad4565830b02721eb4294818707c63ce209cc005013a046400e82e308b5018e08c80c905c60274002801d005e068c1f487c121a645442b18ff902e62b2c0c6892b0a6200bc08c800515b2007402f90d3161e145458d809d145225c48a880c902122c04291888112ea247448f84bf0b9a30e4647813900c609bc15e418d8f5e00720b9d15121a61f043ae8a1f160a2b042c281731e72111c689812f00be1f6c85288bf1a56261c6ae41738eba2b043e08a1f0f5e017c29881498eba2c14482898712e9046600e87bf013a001400e811905c63ce43de87ab00be10743ae854682330324002801d0346162c3e188b30ac50326002801d01920464091875d0f7e2aaa091c7bf15690466064809d0426001400e802f021204645148ab5164a0c3c0f2812315e20344174885d16e631143d78ad882470b8c3d7805f15b22fac3e18d0720890466064875d15561d74109809d000a007401781190f5e017c8a881e50f86287c8b9830f17d60eec6838076823300140179151000a007408487c10f5e1d748658f3922e613dc62a41118a522bc2064c005003a00bc08480c9022210dc86991511fe220f46224111819202741718993000a007401781090f5645440f2805f1a4e2dd45eb40c98192027417189930426001400e802f021212640d187c322a2044442c885d105e2dcc62286f10d721b7c36e8cf301821eac02f83b50f86046403b812306e20d6c12186c082470b7c4e486c082332dfc73988b8822307945eb87ab00bd032604e8005003a00bc24c90d30192454435f82e3132607941c9805f214a1eb436181111636456c37886c082230fa40d1875d130e287c3438cdc8193001486982bb003a0fa410982e3013a00bc0d1824301aa01dc06490b50a52017c3d6911e81ab097c03f40c986f2366a04ec005003a00bc084805a811f0794410405b83461f0c05f80570f860d0c0d1805b21a61ef43df8857009e319a02dc1a30f860d0c249859f017e14ac39886a51c320b7449c81c1050206e4294800b0a9e45c42f3831100b610dc3d78ef9140a3d5c3ae8b13155629e47fa817b147d016e39887c300be14943e28407070e259c3ae8fda80170d0c249843309123762002c01d0f660074005805920061e8c00e87b10016006404e87b5005e01648ff808f0baa0aec354810900be0324002895f14ba2c4c8b983150f22247448f89231872323c3f1864b0e8a30b40f182730ff9001608481a30eca24ec52f8d810e1a1e4448e891f124630e464786491b7e359c61684e90826128436b8529112e3cd42b2800500b6000c06a818d023205ca047c02f003a002c02c87b10032068c2cf8529135e3cd481387a30f66017c80180c920463c5c4a04059834603cc3d980bf039a015e5a4807e801700740d1809d0f6a1ec43bc802f09321ecc02b8b0b0c4e2ac4590800d00ee1e8c02f83af00161bc4047805910b624742948f5a80b33d1c02c408f8f62068c2948ff915da3c5c56340598346452c6fb8b8500fe00fe294842c801700740d1809d0ef21ec402b86270f46017c0068077005e2c843da8ab11bba25a43d98b0b0d52042401f8c81123a246c4908923187220c463a864b0c92076c274841300f6291408881e30a562e1405180c706ae066c005805880f71ec42948ff9215501663288849094a12846d18059097e0fba02bc01d0f6600bc02b807b011e079c064c01d034602743da91ff074e1aa43d8802f02121e2c1dc83b7076a480429587d30bea048c58991730f1e247461c864b03b60bd43b98775066a14a4064412382121d9452f8d810f1e247448f8c39191e19246b384e908261ba425040fb80ee410c1d785ce811f0e9c0d187b5001a01dc3d1805f1c0a421c82186fb1bee076c6038b73123e235c3c7407b8f6a400c554800d00ee1e8c1d7805e80af068c00e87b30f6a00bc0848123001a1e8c02f81490df61e4448e885b1872192c0ed80570a52068c572807b08a63fe419680fb1709015e00e81230f46017c01787b502921bec0848791123a30e432581db0fb6249c64d8057154e2a94509857309ea00b46a08a6c80af00bc00e809d02461e8c02f87b502921bec3c8891d021230e43248927082613a448f8c8f123620c400680770f661aa469081ef1436287c49980571b46359c1ba808e83df068c00e87b3013a048c3d1802f00be1ed40a486fb0f2224740848c39124e348432581db124231d43ed800d00ee1aa40f78ff9042a3c5c2b98207157a12b40164215957608262c2821e840f15cc60241ef8df61e4449187e31e82066c084891d1872192420984e9124231d448f8c8f147e24dc51d8a391ace015c2b98cb306ea22440164149801a01dc0d187b3155a2c1c0a48c1919362be20a4ca21160e1ec4490892318ea1f8c7a08a410a523fe45748fc30ae611c2091c01d0f6600bc0a490a080af042448e891b187220bc325864906b60d742748413051e06d409181210ca2212433380570941079e3d1805e8293400c00e81a30f46)) (q (ReplayFast.packedGroup 6 0x236c54e903b0fc60e0c30b433f95e2389c5248a83156a0c240f28b0f12e201be5148e0100de13d461585cd0986229c455850d17862184004838082331ebc0728693164a1a64599869f14922ad419f80e50d2604643b9869f16361a643d68e291f92056e852837b181a0b741a5815b07ae28145e3820b015240da1bdc9c906ae37dc3ce86c10d76133c37743578372082a1a5d0a5181a0b740ad8ff722660e8c738871f04f62d3435f41198232039434c8ab50d262c94599869f14920cfe5968ff1003623c419dc8df000a270208cc77301ca1f0c29a85330a520cec3cd879d0e3e046417b433b8d3e1a4c34c87ad067210e44e481d10d823a6c35d433987ae32ea17dc04110f903963d587af01ca1eb45878acb05f628a42c28e5b214a38044938b0f1c4e065c57840e596662b2c17d8b1b0cf61eb45878a290b0a396c85280b30f5e2ad419c8b2d086e3fc439e88f111f2237c63a80e51cf90ce659281a305f62c6c59987ad214a022c68785291c4d0c5e0028e7c85f70bec188c7af15690bee5658b3305f62c94337805a85f71eb41f48f9b1952013c63387c285d3172c86542bd8912153a0fdc1fb16150abe0a980a8838f0dc41bc80ad00ee0f5c5ff8a8b178d042e34a87ab066a3b940ff8ca1038e428c026810b0efa1e7417d403b8076025a155cb07051a2ba2150ca3d051a28e214dc00519850a362fc85f300be4294059428985123f1402f4289a16e429405985f31e610a0e5838b0b147a2344804427f8eae2b0203ccdfd180628d201ac7b50f7609cc13f878316b21b8401a80c100f222b213fc273073602243c440a5957e478c58340818f521eec3da87b90a5602047d1823504ae33c4052840302ba24b2040cb590dc2346c0608081080601944e48e7e84e71ed480a426d8eae15e2131c0af140108fe2f482350bba3c7c7298b7884773c9c2b8822b8eae2c12103c23d04fe08fa059c207014708ac57b87690166028c75340b395ee02cc753410581c63622059c7b51d262b443128aa70166305408241ef801a1dec03f86e3040a079e12f8c32816702cc51d831f062a286c06f8a58820b017c3928077020a29d40598a3b154e0aec3ff8af712ae079c57c86fb0e1a320448f8923191e1f8c8df87450dae1ff20f3c05f1d262b4431287d301c6286c46b81ee820b2a9c02f8e9315a202cc51d82e30612079c3e9800d0a9201dc50d8be9020908be32084e3179108562e88d3d173107be55380b3147601dc3928fbd1b5902ce6558af703de02cc50d82190d362bf46548af90696085457b820700be3b6c082420795ee1e8c75340438a2a15bc22386371cb211dc0c980430fd6193a059c0f1045e29641a08ff9009a02cc1038eef0d2a3d942028b910536428a103caf715f214a4571823b1d4d02ce05981058a522b8a059caf7045e29641a08215020a2be43348a75045616147fc820712ae08ec58085d70bb202cc3d787ab154e2bf40cd84d10a2a1b4c45f88f30bde2ff466a87ce8167154431280b30f7e384211dc76901461e8c11d805e820b29d41178a59068208ac34a8bbb15c60414580800d0f461ed403b805f0e9a2a9a11dc22b15ee3b6c55e82151e8a0d1c53a8cc5154d08ae57b81ef83de2bd210cc34b0925081e10387d2842b1da455e8c4d197d081e7498ad10a522bdc10387b11d4d081e57b81ef15fa2b8c7498ad11ff22af457a856f0a2a0414580800d0f461ed403b805f1a421c7455341ef8f663a9a0f3ca751886380a0e6cc392275067e28a81979eba3ba2077c087010603ba0c6c6fb0cde0f820a4cda31056065a09ccff121a60a1c7ab875d107d046677b8df682131d744c38aab15ee066c45b409d96422c1c57c8b1f0b9617cc03ac6c70869018e5378a1515762afc7168aa0807f216c3ac402f81a2216c3ed896f15422b7c553401d8baa400c81391ff03d6189a002c109034600bc00e8005013a018c01f82870272052403a8529159628a458785850f86454479c87ab00be3f1c08c4075800a00fc09c8acb013a28a40a48b0f0b0a1f0c0318287005e454408490d3031a429458089271e7201d476c81db0fb62f1445f82b4831b434c8a881a30a5224aa0a4c005027200fc017801d0212068c3d687bd00be14a464d87dc827300140318287003a00bc8a8803f013a04240d1875d143e2b0409c8149160a1eb4294805f22e63ce41f084b08293434c3ae8ac122a218940a490a515ee261c4938f3902e72a547234149a1a618943ae8ac122a2068c02f852b029104e63ae8a1f0f8645440d187ab00be1ef4582858519ba17e408ccf1718ae208207cc19f0e3e05aa03acb2515962bc47138820807f068c03f801d00c6001403a8a8303461f0c04e80f91bee00fc5c241018a5203b207cc005003a018c03a8a830346166c3e1857f0d32434c1968b1b1e8a29240178b25013a28a4084849903b606e40de8c0d05ba04041b8815b0a5614a45808f3911aa017c3d687af1c022ad418f82bb18f21bc40b68b7f226501d60d1801d0b36018c04e8005005e042424c875d0f86454453c8a1f1ff215fc2b1869921a6249c79c807f0a562bdc03a8b85178e06e40de83a7181a04041b8840115563fd418f813107ee017c43887ad1222261c3c04075834600bc00e809d0932001403187c30eba29e47fc89270a5a01fc2cd857f0d32434c025832d22a2) (q (ReplayFast.packedGroup 6 0x67c0f685290141081e3d88286833f067c108822714de081c0d1422794f2089c1068cbd03da283c53b8a730ae6145482b8a830f6a29b40cd863711762e7c3d18a851ab601dc0069104844f14a48c5421194fe1ec477791ac833f067c53b820da0ae026a103cff92401067e14381ed141e462c2948a730ae6189465e87b114fe29ec3da8a6d2402066c7fc819f14dd07ce3da828683db48040d181ed1b1203cc14341ed834602fc02b41e3800a16c20efc9651625075e0f988370b4907462f98364838f097c66385df11f9071664d87ad00be22a42948524829708341078be3054e32ea091c303146504660f68ae68223118426b40e58e323c3c069c9a70a69028e85281c72185026e3d980208123001440f40218042068a037c70303c22faa010c02101460242010c0911d7602440728a290042159c2c281d1159500860888091024604645928b1b0136166c565866900de2cec2fc84450aa23d2c072804d012228a44b8802114921a6c06981db0295034e19a85510592081c11e81d7170a37dc1d380d2829704645928b1b0136166c565866900de2cec2fc88208043066c33485f9063e01043f288bb107620444448da105f6040c5e780cb019e052c2c78021044d026e0378b3b0bf215443128b1b02322c9404880e5145225c43df8ab5082e2924335870d063e077c45f88bb01ba30e45cf87e522060dfc5f08caf0f1e3d2c3238b2d0ca21a6400488450afe299c8208b9f06a6268c296809b04a207143b341df81ca28a404887bf156a1894037841714920c7c08c8b25163619ac7008b3b0bf2154431985c503be2b2c7a580410fca2044444810304c611d20efc09103a31a648e54119812204645418c130f85061e1f5811f8c8243e208cc09105c6028e3df809101ca08da048c52901461f0408c80e5023e07445248b33156a0aec0378b3b15e204640728a29150617840c380d101221a4c56585770c4214ac580409180de061c0728a2914922ad418f8af11676077c29580d501220a945ea837110de0fda0efc06f030e2a0c55a80e5145201dc5e6885b123a14ac78641d18146165c6568118814704640518a490d2a07441a380eb08ad074603787c4814701bc3e2852b014505ee6078d38823f293c3e140a382321da40378b3b15e23f1c08f86b516661c0438186f101ca28a45878573163625c4051817b15060ccc4978acb1cb607441df843b184201fa0e8c67d114e1f6c64788bf111e1b5c6e3417b95e201bc051821301ca28a458785731f8e2cec17180d1194a18841d38157997601fa08fc0e51452047c54180d1161e15cc4e8806f0f1e2cea08fcb33163619f40728a29161e01bc59d811912e20ccc4978acb1cb614ac2b980a31c7e14046448921056e0ac463a888e82332ccc0728a29163601bc59d8971164a2b64332852b0146055c52481190a522bc466f88d5123a078c0ef8c39220634243e084ef161e15cc01641198a560394037811f08d6046208fc157149201bc58d8b3b164a14ac55a870d16660aec051866515b20394514897102f636fc2948af10a4a337c28081312206342449184c509de00b42b985171132190432c811f031e3aaa0bdcb3b164a1c3459982bb0cca2b645b98c39123e23cc44085810c1232dc3a286410daa375a0abd00d0a56039403781198a52382a075c59b197d03960728ca906f60862072cfcb02322c9403780eb01ca0cdc2cf8b3b0a5602fc6e9893903a206e44fc8b851bee2bc404880c7074e3c3448e87db0abe3d2c6a3800b0bce153a08cc0eb01ca0cdc41c859f00de1a4c346804f0f8a1f0c2958105017e374c6a282e118c224e44e480a90c7614b41b7854f074e363c7208d91228503ae072883901d61a4c3e1902f020903ae07287c1161e1efc41c8663066e01bc59d8b2515b21f0c29580bf1c320bb449c840705e223ba072ca49163601bc59d8a8301d62c940f280e50f822c3c3df8b33180e2dcc48f852b1101039607580e500de2cec7e58d890d3242d2075c5490f85039658d849306863f22037c7ab01ca01bc07581a30b360c42075c0e50f5a42945418211145203ac2c8859b02322bc2075c06f01d62e943e140eb82ae01bc3d78ab50eee08445148b2515062c6c599866502f603943d68b0f214a02cc524804b067e0d340f280eb069610ec30b864d06e23a5c46d42119636055c5928b330cca016a08cc21102310c462bf8fca82f7039433b806f0eee46f40ab806f0f5e1eac7f88b3316362c947e5857f0e4d055e072815719323f2a0abc7af156a1eac599806f01ca1eb458790a5016628a47008fcb08be389c57881a30ae63fe42cd892f1492012c2bf82ff1506447c27a8c2b1156142440d87e3092e25ac7a08d4d086602bc1d383711a0a406208cc7ad161e42940598157062101be072869900de3fc43498b250d3e2924599811915062cb418c833b11a501be072869f14921a4c59281191506079434c8b331636198c3d68b0f214a02cc4b887af156a0c240bd8e2715e201bc072869306f7198c02d417b81ca1a4c331805b02f50d2e5418ab50612079403b8eed1cc905ee072869f1492046454187af156a0c2434c8b3305761a4c59281e51636198c3d68b0f1c0205ec378837b06963f221bdcab5150601dc73283a91f1d0d2e30b838f079e14d20bdca2914922ad415d8a83164a2c6c622898f02f6) (ReplayFast.packedGroup 6 0x5e42ef805f030a1ec46908cb900561cbc3cc891d123e216c64781c703ce07640ed86571dea07bc4f0812305c907be5288a530a2628b20f3c529002e2dec0fc869508ca120c88a859b0465071e29480a904b216f465481db03b105b603f8b8d014e2d9c3e140d58e9226c202ec25f00ba0c72053c52d01aa0e1c8188b8d014d035629580b3001a00841d380a900fe14a406a8b8d06e239cc1c7857d0de23db40a1817907b6017c3c8891b122220c40b6831d1cee1264264818505120ba42d841858b2e18f20b6c0210d8633cc26d84d50f021d748698987045218f20a1c9b51b0d02a60d1852b015104ae7898020821300848e08f3909d6344207ad0cb23823ce48a881091a2102a605483d70f5e1e8c07a82470672331c81b825f136a054c7c18bc702030a140e340f5834601fc05487a30f560f5c07a810105fa47e466c89ab02a6395471b410181521eac1eb81a30256281419b81010e5606147a7412b837a04ac66c40f5815200841eb82051bee3c4a054c1a300fe08340d1814300421ed400687b1013602cc05481ef068a14a4120816d08b203d400c8773059103d63d88b4f01e905b60d18143004202a40f7820d0f621a4c28191c707a63a8411b907681eb3cd43d8900300be11640b6877304ee0be42b78230815308340d1814300421ec404d80b300be02a42948f45066a348416482cb1072006448e866318720c0c01087b100be068c1a282f101ea305a054c1430042003404d805f0166400c2fa80a883b344547f691cf03b102a60a180210f6a00348ff820d02860084006805f0f620b2c0f380a9048617520f3c91f191e246c46f81a3047e00343c482110dc6079a054c39506c602a417e42cb934622a2121c20d028600840068243171a3fb488a4243828600843da800d0f62026c02f88a92006246c48f892311be323c3f1821106e20e54121836f074e2b3c68183151aa23772121c1a30a52090a108c1a3047e1ed43d8878917ce0cea106c14300421ed400687b1013602cc02f81a303b608140de81f711ae14a40a6820d134607b448d8b671062331c5c682f305de045c2dc84990d821bc447790a0841b053401087b100be0d1445491831f6e3ecc3ef891f11aa323c8c3414d80421ec412288c7162619c451f414382860844789414382861de43e2814300be0534059820d216e17d4059805f0522246c672878e852320c42e581e2851f15bc2c28a18841b3c4c0d1832d041a1b74110ce731ce908360d1807f01aa36446c78237178d05360a68f1282db05b417082ec829b050c3bc8c1304221f120a1c77900be02cc0d187690b2e1f043ae814319421ef4555820d147e2c5c734832d1b6e14a457386cd0de21ad43bd80d500fe26c45b2814c8287068c3e087610eba165c3bc805f016629745558b130f7a15fc58b8663044228fc0a1813119b9050e0d186c302fa01fc06a89c51b22050c397422194ba1ef458b8b1300be014c18d8529143e2fdc79c420d83461b0c3bd817c82870f4c1064125883e195405582fc813f0b2c64d80b30aa2237c41883e90f6210dc3bc809b000a1d9480190c50d5e34ac36486b30d9616e42d881430b42207437a9027024a027c2b9862d143e27c47fa8221147d049633882910ba9027e63d844d236e092c147812516c62e8404f42fb83260ee41fc42438f6a326c3bc809b0f4634843d88769056e22a448d88df123e323c188800d00fe0cec1b889230fc610dc12181bd06c20bd417f8335066e47cc2338b7d05f50cee3d8843719361de404d87890d86053412186b1155e2ca458f91bf099a3d14521414d829a0da2188c23f00fd0c0e3b487a3056e1ec43bc809b0b5200340f785291a420bec181902721421e3c48e81cd1e690c0e37d89411b010bee3d890b083df09040f742f18f621de400686270f6210dc3b482b70ef2026c3da800d0a520bb448e82e11872090460b87651fb90bb621b8769056e38fc79a42e1923e323c03c9002858b01dc54d42b780be2ce2158c5a31d310abe3e7873e854f076c62e42a58b86068a151c1e501290a1e15d858703363d446a6837107561d1c31c86c30b8a1e22139c6d50dae06644c084e306be06d432c41ab864e1adc5d8840b01d206aa133c4631b31098e19382f4847f17ac11f425d96b21e147904251810209ca0c0ccc7206e06040a98e36847b1f5421f844716b6157437e884080cb0cac5e8918100c908de24a812b855e0dba05bc25d04ae02dc00884a91af204aa113c3c711ed08461e28210816702cc1628afe84232ec474080a916ad05de19383cd081606ac0bb8f6a841b0a8c1538d7306d20abc17e41f3964e429457c41ed8d7e1aec82d84ff1ac1067e37c865081430a1c05087a3150902860508a7b033e28bc53c905715061ec453f809b14ee1e2c64d8a75139a247461c8fbb12461f8c4908c75115e068c0f68a0f127e08442e2823504ce07cc536820d1e823534685800d07721bfc1be8a4c8423415c54187b50142415c54187b114fe026c53b878b193629d44e689230fc6247c6478a7b0df6067c5178a790cd607b45078a6d185a308c6a6420d94da2a140cf8a2f03da283c5358d151f7a32c2103c537125d02860f9820d040e29fc0cf8a2f14da0aec0f68a0f14ee415c541917714e20284294892f0f4629cc1a68a85001a29ac68a853b1ab502868bb8a71040e))))) (q (q (q (ReplayFast.packedGroup 6 0x14c3d880210eba027a04ec29111a5014e04e809f0052249c01584370202048c04d87b30ec2071479c84af00a5048e493812302aa003479a4155924e3ce4091c09f02aa0034801800d0056040464d817d02da10dc04e8ba7024627c48134123801a249c091417d924e02a4050876915da2c2c6ee8019062633140bcc02102eb1e8c15b416d813e00ac0b641018056027c0bc810102db3fc40068b9a820300a404f8245005610dc04e80a9124e0284141810115da07ec5228ddd21aa31142b980d1214a02cc66788d88203027404f80a90142456c2b1809f013a02a4050915b001a175204ec09f124e00a40158b1f02ea10dc0be82ab160e06040f9809d22de1d944788a5f0522040204ec02903021da415b817d013e05d4590816d158619ec04e416d8ed2060415b90a5005205f4583892715d202a42cd89af0f4605b204ed0a500522c1c493802b086e2ba4561856f013a054a0c0c02902fa2c1c49382ab013e00ac58f817516421b1421b8ae9015202841da88a9198a33fc48f8a211482323c4f882191586198c601417d813e05e63ae809a82eb00a40ef409f8052027c589416d861a008204fc769013e0adc3d581a30ed2027c15b87ad214a02cc1f487a30042249c144802b086e02a40508b1515ce05f45828987162e0a445d3868711a62b0450f83190b3626bc51f409f924e2b9c04f80291625027e05480a1005605b4010809b076a1ec421b809f05362c5204fc00d00561ec481586c30056326c0598927005202a405083b50f623d6c49187e3123620c448e885b001a32e43c58d210ed2405c1d981e30fb217143c48371013d05b60b6802b02f905b605480a1076a1e2c014802b162a455414d41558eba00820a9c7a30041049e01584370042017c03a90ca8203003401040298202049c3618029005605f4010809b0f62326c3c48437016617143d1900300be17d43c78143923620c40f14101834614a408081430d2600ac093817d0042198c3d1805f0f6210dc64d80b3013600a43da90030bea1e3c48f8c8f2056048c81380190a2a435c3a241438056049c0be8021034602a405087a300be1ec421b8c9b0166026c08080290f6a400c2fa878f12461f8c81583710a52048c00c849321de0bfc1da83f71fea0aec3628a42824f00a462d81430f4600ac0a18c9b124e10dc09380290202068c05480a100be34843c7891f191e054c10386930692006483290ef076a0a6c8624153969e409c8588c032005052e64d80b2828700a43e1412781363c4c014c1a300560034010817d005201e629580b28053050c015800d00521f043de87ad00be02a405080792036247c6478021024e247442d90c3029625bc6ee414b8152028401487ad00be00ac080800d00421ef43e0843700f2406c48f8c8f21860ed40a18b4f185a0a6c5214143801a068c01487c10f7a02a408085490296008203cc5a900521eb402f81a30f821ef405481010a9200ac3018079123e323c093845f1b9a18bc0e58aeb147233fc576412780521f043de802b086e04044938aa514722bb41de8c2c80f302a401487ad00be068c3e087bd005610dc294872c80530034010802b00521ebc02f87bf086e129c0598075216e008203ac5f5052234da014c00d004202a4014803b0f8900a608080a9034615240068021214a02cc3d5814302a614a42e5802b086e02a4050828900ea0c4c03c86c700522baa03cc3130522228c478814f06ee01e203ac12715422abc5588a130b0a01d20a9c143001a1eac0158437214a02cc01080a90202068c2a480a108be05f41448291114623c408c814f02a62a9427a8a1282a732dc189414f941613d451c4143801a1eac0158437004202a408081a30a922c245858aa9147a0aec0a1814b88be1a2a0a1c549143a2c2c05082ad157e420c47987db0a5204ee1448d0d15c904060d181011cde162c34a8ff908ad04ae31886330a2a17b2080c1010255048e05485568203068c65480a90ba5029e5758aed15ce2aec10f86c50cf604ea015c02b0345017621d8618805702a401580a70de214a429580b300fe331c81b8153022e040402e87b50f462d6402f88d71cee1cb424c87f3123501760108f13005601fc6638e7304be392c080852b206e01740a980a70152048c67984d90f8a1c640a1854f017e0b5c88a814b17be116a0a1c59b0b3e116a091c02b00fe331c1c6825f1c9604042948021051214ac059903702a638dc04281170a5a02a473b84990b7222c441887db117a048c2b3859b0b3e15143ba877108ca2d2416e8bbf0cba301444a8c26824700ac03f9037022e14ac05981010a520a2473b84990b7222c461c87db198e054c71b80850832017404180a70de202a42a782d3017e0b5c3bb91150ca6083c5ef80a50eba0462080c02b00fe40dc2958cc702a638dc0ba805d0302165c3d9863d0f82040473984d5099239da080d037198e054c08040d58ec20082061c50509f218f2053c157005701fc015852d06ce14ac3a980690366029c3da80d50a52029c1e5852b00be00ac3a9822702aa053c059852d06ce045c5bf81d3093213cc0c28d210b7220c448d89a2814f00ac1b3852b0a5a1d4c03481b302fe02a40a18c4b01861eac3d189b080570e9c05480a10a56029c03f825f171a14a402e816d11fa39dc4e28fe51b2201ac26584c90de23db4008822707b2) (ReplayFast.packedGroup 6 0x370405985f5017626f448e87db00b201cc02f803b1b8202cc2fa89f10686002c0108ed50ebe164c2cf90748177002c0fa81a2815b0d0c01d800b001a249c0568dc10176037c0458c8316b225445f691651bed02ee08281a2815b0d0c02c80ad10ae2842045c0bb1aad01c603980b30bea46bc005800d00ee1e3c4908c7500e2171c6af812b0b8101c60388ada807700ec0d1407195462ae40f58a36807714a4038876902ea003401d8071011628e40718a19011a068a071caa500e61ec4576800d00ee0aec2b0814a8117022c0d140c58616066c1d8829d1b29022e03887a300be39bc2b387b1007601cc006808d1ff2022c04bcc9b1a45022e552807315da003403b821f11762e7c4dc879501421bc43be4071807600844938f30807f017c0068077001600fa01dc1a30a5600ec04b80a1016600340468073051a154403b80710f46017c68a8843123a246c48f892110b61f6c4188c8f18ea07f408c84f51b46284c499808b095615bc6a9860b1c8621ea045c0b3012e0284039800d00ee210c48e87db09ea248c3f1885b011a3fe43498ded106a080a038c09700e200340468551004202b4045868a815b002c3e24097801a02342a88a4e80e30034038808d81c61532038c07300e2159c2b98e6f1426288c505803b1bba02b450f40718aa2293c04680b300e60a342a8800b001a01dc05080d11426288c01d80c5034a01c40568a0a807700ec04b40ad8e621b1421b8cb7014b040447840719446284c0068077014202cc039800b0ed239bc7778ff9086e031450a83c10d8a0e94114807102e9023600680b300e615440058769126a1f6c48e808d1cde3bbc21b8e3f056e042c3d182291f0d02362a88a4f016601cc49a88ab10c2228c46f800d00ee1da40508ded1a722f2c15b8aaf0f562ac421b8317155501ce005800d00ee2aa404680f100e628f405280ad1616041c5728123065a0284229885b10e627b401087a3014a048c19680a1001602b40068077011a03c40838ae508a6216c48e885f104a0344903805f13722d547ad8d210ee614ac5de856d1755049e1bc8152820f14a4005919a815b002c5bb403b8f620084196803a814b002c0528b77161502960058b05014a017c4938ae5001a01dc55483af011a01cc51e831f01e2256c39882bb100e02b46408e8d17b21e4c6578f5b0de219443208d21020e21cc4798daf028a202452d84e31792144455f8693125e196c14b8396820f249c00580a500be003403b8aa9075e2b9405687931a4201cc58287311eb60234078885b0eca114c52d852b101d02b6039800b100e2aa451e800d00ee029402f82bb160a249c57283af011a0c7c078891d1246037442d87e30eca114c1fb8a5b06e202b460681c10446076c5c2888505924182052c00b0149032649c80c91cf50406002911c80e7249c0058b77001601cc052d0b702a501ce039800d00ee017c0058aa9075e3d6c48e8c391aca04043b481270166041c7a280a4824f01cc006807700be002c55483af1eb6247461c810116162c1c572808d01e22fdc55f8f45234a15b431080c7170a076c6038b04820301cc0058ae5011a03c4006920708a6216c48e81011eb6017a080c08d01e200340058ae508a6217c41280a102a61d7c3b0813b15a6296c7fc8abe80e704043d1800b00420a24080808d01e200340858deb0ace01ca085c10b0f361df2080c00b15ca017c006807715520ebc34a808d01e20904229885b123a24f464080b30de2196c0fc8396811b002c50e8127011a002c4938101143a049c4f887b11552003403b87a300be0ebc6b28f5b123a30e40524127834604040058a1d01be048e00590028203040401041059072167c005800d18ce02fc6e9804f015a3bec15e4101801642da054c4311625027637d81ea81370aec00680770ed23d0448983af06f205e201fc75d15562c1451f8a1f120a3722005c1a30f7a002a017c00d00ee02847248d391ada2daa005c00b01361de466e400b8a56003403b809b0ef21eb402f859700162a3c7378ffd1ff23444059802f0aee37743ae818d162500be1d7893d123a1f6c3bc8d111d6a427a005c09b218635ac01f800b169e14a4006807701361de43d6805f075e027429580b3005e1f0c19680e30bb624e403e888503b63cc449e891d0ac634448e080dd1d6500be29580b3001a01dc3d6809b00be00fc6b5809d075e002c294877901423cc43b0893d1dbe2474082802f238100fe04d90c30016026c3bc8563001a026c2cb82ff0eee1a943bc8309063e02843e180e32381002e2cb809b0ef20034547803f1ffa13b4184831f014247046e985c3017e3bec140800b0a9d00fe04d87790f5a017c01f892f1ffa003403b90d3013b0de41d784ed0eba0aec58983f722e6424a01fcd6b0f5a0034547832d01420d0c03b809b0ef2017c2948f310eba158c555875d13da287c01f887280a714a43d18f388057050c3cc4029954a149c5578aad1562284c6488aa0801b00a401080530f6a43bc00640298ec20036006809b00a6430c3e0800d801a1efc00687b100421d7c0298aa30a56003405987b10042014c5548029155a00ac55787ab00be1c1403a400d80a6249c014802b015204045588527155e2ab45288aa9001a00843af86c715463b5c7fc8dc110d2027405941018f6a1ebc093814a813f06ec90540538346)) (q (ReplayFast.packedGroup 6 0x28540e18aa080e30024120802f14be00241208940803b1e8c06a400980c200740048025007e006441c805f001a01dc01f800b075e3d6c48f8c8f123620c448e8c39000a198c01780731e6a1754850828d0576373c37d873f127629746b38d091b7e1b5c03c80378f9616e2012c02f23fd002601791ff00c601c4039802f006e28342b9819b007e298c516801d14be19c449d828d142e003403b90a50166052452e807b10e621dc06e87db187231d43008605004a15646d0844b019607a42c7800880f70aec039800d00ee049c489403780e601c4146802f003a01ec01b85d480f700fc039800d00ee017c8488d3d032100de038802f142e007401f90a5016640447ec8073001a01dc1b9828d005e066c2b98d4d006e214c0a4887310ee03743ed876118ea42843008025029a36842258559019607242c78e3080e300bc79a401d80e2003403b806100be002c01f802f00e61f0c5a7877900c6006479a828d0baa03ec00e91ff204e373c15d87930e0214542b7893b14ba247c4908c8f18ea1d1c0a38bdd0daa21ea031c02f00c61f0a038c061007e00bc00584090f8a018e3bc8f35001a01dc02f803f005e01cc14685d501f6189c8ff8dcf0f263ef45064061805e42fa02cc05300c62862029c56f00b100fe3d880211e2600be017803f034603cc056403f834600bc0058c670636013a017c927005d00ee13b8ac6805f014c01f800b005e1ec408088b2805f00bc01d8071001a017c029807b211a248463a891f191e247461c87db007e01cc00584371ff6326c05981a3012e2b0c50a8ac715822aec68882771c3a364c2b98060812f0a3c0538eb508e101ee04b807280e300fc017803b00e6002c85280b30f5600a43d180210512172c14888bd11e232740cd86330ae6018e2c28aba80c3003403b828d18f601ec2238a1512962b14560819b0292001473e88e511ce237c63a8cb311e236841574057a14a02ca029c0530f5600ec01f8b4b007600bc01f80570042249c00590cc80a7015c00587c5007e00ec0058053124e0aac054405380ae008403990a50166172c01d803f0346014c196806115623774563819b0b0a22dc4b08aec80c3015c01080730b9600fc01d802f001601844938029157628e46318a1880c3015c01080730b9600fc2a8828d01ea197c02cc5731429014e0108073214a02cc2e5800b001a01dc0298551051a018c32f8f8680af1e8c02b802f193602cc01f803b0f6210dc039805f0bea01c429480de80af326c3d8803b001600343d1805f1bbe326c05987a300ae00fc01d87b1231a016202bc02f0f6210dc64d803f0f621e8c038805e807f00ec01f8a21036e00ec5899151007629040178b1f155a01cc3d884371642015c8b7403f993602cc0178073001600fc0db81a30b3615fc331869900b21e8c0108ff10b96028c3c089150fc61d748f94059805e10dc196803b00e6003402f85f502b2247461c864b03b62e146fb81830a5203b40644057922e026a01fc1b70b5200ec0178057146628fc521803f148a091402c86c5005e10dc050800d00ee0ea43b4829b02e9016601784370076003409c807680af16a402b803f8f621eac01f4057800a028401d802f086e016402b8c450ce2434a02cc02f0076003403b88d311b6237c43091472296093c89340578ef21ec41a2814d188900be01781a2807b44fc555402f80ae00ec006803d1ff2166c294802f065a15fc0648699059206e40de820105ba30340608b6501f22f1c076905b0f46056a017c03b007a015c7fc852900b2015c01e8ff91bda14a401d800b001a1ec43d1805f1a2a00bc7ad405980e6002c00680210512016485280b30f56172c7c3852f00c222c40f14061814201cc006807710b61f6c436814f09ea325c509405980160a2406f403d8a52003402c87a300be1ec402b803b00e6002c46b8159124231d401e8aad15862ba42b78470807b01cc01d8059007a015c3d887a3013a003402f800b0682235c0ac891d0fb60414062908f158201840ed82c900fd04163d1805f0f62377403d8aed0a5615cc24240c58df6056448e8921039a31d4062409d801a01dc02f803b00e6002c0508d1509563d6c48e891f1242248c42d8c8f18ea1f8c0fe886d0df619bc04e8487018b082450c409d80e6002c0068077051a17f42ff85271f42254c50c8d67018900f6006807700b21e8c02f87b100ae00ec039800b020a02846f68d1501be12ac01e82a103f6027415541058f620cb435280c90eee151438782c8815301cc5568a4115862c840548a2081eb01cc2e5800b0512038c5638a15154228d40958db90135038e03985cb0cbe3144558819b1bb90166493802100b2002c3e2805701ea038c76a81018ace042207ac03b00ae370401fc03f0041037e02f800d1a2a37b406f402f987a00ba071c05f001a00ec00582ff06820cb44938d150512037e8d9802e80b3008402b803b00e6002c0068077214a02cc3d5805906820cb429480631f0e14bc14482b50ade37bc45f40598f5600ec02c80e30b16037a071c777044a1a9206fd0a500ae00ec2b38021001603d202cc2dd00b20b6205dd2191369016606090a5001a3fdc1d1852d1ce209ec47e807c80af002c02c81a318ce02fc3d180ad00ae013a056c0bf0b3e0d0c249800b18ce00342448e1905ba3bec2a74059801a017c01d8073015a) (q (ReplayFast.packedGroup 6 0x397a06fc7190d7604dc27e8f59095235ec77090fb00fe019c073407380e6037c60484d701c102d63618719026e184c0088d7b048d00ce2c185151a8602d437b8032830317240c040518d961b240cc80510b46067a09dc5830d0a1dbc4848c751b52064c09d85c50a2a350c02b8d5312161f8c47f87d5120e323c3c58f5308861fec3f88095052a1cca0c0c5cd0f9d05f65a18077061202720bcc2050efd036600e80d8826319c4098406b80d63c02006c9c50019004e2d4801282eb16a471b40158b5200520b6c5a90969056e2d484b282b316a425b412d8b52186a059c12d016505562ee80b282a7183c059414f872e02ca0a6c5310165052e054847081b30364892414781523522097c56f032d048e091812e828b048c0d240e58222039209dc68504d502c61e480b0800300042774139800a209a09ac06b233904ce34b827082570ca42fd41298b2a178a093c59512fd043e2cc810e824715e402940b9817201fa08cc67900ed042e79b807a8213262c02941078d223002004c0090e2d041600490148203002434040ff8012262207dc009115903e6004867e81eb00242c440f380121242076c009220d03ae00491d281c7002489640df80123e3206dc009217503660048fa681ab002418340cb80123e22064c009069d03160048f9e816f00245a040ad80123742054c009133d029e00489788147002424040a180120d4204ec009148d026e0048b0c812f00244b6409380122aca046c0090f8d01ee0048b2a80ef0024540407580122cc2039c0090f9101c60048ac880c7002457740618012299202fc009144d016e0048b2280b30024350405380122c6201fc0090d4d00be00486a2804f00243364025801240e2010c4990b6900760048f431502485c5594019801237d2006c6bb016e1ae2005cb4700131da4004801d005e028400481a30f6a0084013800d0016023449380250f82006403b83bb0f2624743ed8053007e00bc050805b00121ed4012800d00ee0eec3c9892118ea24743ed8021193602cc00c85cb09ea31046ee403f805e028402d800903461ed401387c1004a003403b83bb0f26248463a8021193602cc005808d124e00642358ae515da016456a402f804e068c006800b011a18a2005c03f0016427a012c1a30a5200243e0802e8017068c00680770016017c6928645004a002c031805f00b6377400487c100321ed4645856f219500960308025124e3ce2031c0090f6a002401381a30f820cf4006802105122eec09a852280c3002401387c1067a006400680770aa215dc223800b00be01841d383bb014237dc17b81db018e156c3ed891d004a0084144805b00121f0402f801919162c2c031806f8cd22082031c05b18a9018600c85770aa2016c00487c100c22c2c645802f851200ba030cf170031016e3df800880a704ec50e403f801200be3da8020803b1ebc15b401983460064294801c804f00943e1401d804a3ce200cc01900121ed43e090ca8033002400e8333004e1efc49787b50f5e017c01f80b300a600bc00c40538aa200fc05980090f6a0ccc075892f0f5e1f0c02f80210f7e42b40648573002e0b240dc81bd181a100417b80c701da00b4042905b189610da01fc0090b360ccc006892f026a1dda017c02100ea1bec8a8402780121ed4688401d801200743da8d1100120d2433187b50266016a00ec0a1001200743da800901421ebc010800d00ee017c8e080d10aa605ea012c7b5001100760068077051a00241a380eb00a62854068801d0166429402f83bb13a21e4a00ec00d00ee24d43ed891d0016210c02f400b8f5e0026012876900120adc00e802e801300bc3b28009014201cc01f802f0602003403b837307520184109892700162b9c58b8fa112be25f4421817b187e287c48e891b1246036406b87db105e1f8c1ad8027036a27c4560856f03e21bec0e6402f805e018c0378a5c80c700bc0318a5c80df0024050802f124e295c0058129007e298c030821300e6003476989f114a6145433d856f00de017c06d8edb123a247c4908a5f1116323c63a8ca90c6e29541f9842918fe1b5c23c406f805e01844f88a53124e01ba031c02f124e295c00480a1001a01dc1d4806100e61da403182b7214a2fcc4f88a5300df1d8c52a8ca9012e297a031c009014200bc4938a57001604a401f8a631276003403b83a900c201cc07f9109187e05ec4f8891d1236247c49080d714a61f6c4178c8f18ea145476d8c410cf615bc21f81470c6e297c6548a550b8e200c63f82730ff50186493802f001a0024050803f00e601dc030805f1a2a018c79a85d523fe0064146884306120aec0378dcf123e248c10a893b14ba323c3f1867d1c6a05141ba86ff0126218a004c1a30a52068c01f802f00e6002c0048f45048201c403d8a5114ae298c0948a530ade19bc28a809700be36041f6409780e600bc01f8a570ade002c09490a50166038c0a9407b80e200247a2803f005e01cc005800d00ee1da403d80191562377489b8ac715da07ec02c8097056e429405980e30c4d025e1d78d3e80f7003403b8071001209047a2803f005e01cc03d82190cc6018402f8c9b0166348c848891d123e1f6c61c8c8f1716025c76c9026812f1bec5528abb15ce1bac3858d670242047443d407b803a01c400482411e8a01e4006807700be00fc03985f5018a) (ReplayFast.packedGroup 6 0x14a40318813123a2334662805f017e000c02980e110321d3c3c2874901ce1674024807f11da153c04e81c10372108c321865b0cd6016a073c06300a601c4002807f084e06e479040e180f6024c03b809b0a52018c409891b105e24743ed885b198a017c05f80ff076a025c004886b21f61e2416284b901160dc45eb8071016e32d41ad843f036a09243e5807881a70ebc31040cb819601fa045c43313310026004875713222aaa00ec0c11031002600e82ff0012031c0698dd30b860a0404580df977e0be2069c2ff003a024c02f831f01a503561d7829a8013024c00e80090116027418f805f1ba602fc2e1859d0502001c11a82c281170bfc066801c8013007417f80090116034e04e80cd8a5201fc18d80cb83ee0b22045c7a500ea03e40388093003a0bfc109831f009e00fc02f8dd3017e170c045828103aa14a411a817900c6016c22380cb0a9e159c2cc8e170ab6026c10d88a70a2a1f42065c5430f4e38ba004c009016b14a403140ad873a44e2004c2b700a6024c00e82ff0aa201e430180090ace02dc07a85e50636374c05f80310b86153c04e89c9058a001c6de8dad09b21edc48f86bf00ea323c06586b522d100262a8802d0c420e9c1d782c5072200c41b58e7f05b60b644ae8151139205747b0800f0011007600e831b02fa2d14049403b820a0e6c01d8788815705c4758409f832a1f3a041c10500fb0e6c6c540699e7e01f201dc2ff0472386404e830f00bd00460088f2f1c9900de0a9863c8007000c07587b70169000e0018052805701c404d809700c602dc21f8d530f950096041809f0161000e3f080eb016a1ee4022800300f1001603d805b001212bc1bf400381d60114012809b0d86001401b8003056e17d404983b70f2e246c41881e300760b12001c03701d6011400282c50136009415b86c3000600ac01dc5c510d60412015c07b0bea1e3c48d8831093a16c2001c037008a0014162809b004a0adc2fa809301d601ec36886cf0d8a025c361800300b6332448e891b1242248c61c883118ea1f8c015886700d23d3401d82b10a322264320811b0b6501a60cc8193114900ee334846f0c9100ae04980970b8a17343c4886b0b7e168c1b88061109e19441dc819305f60fec05682be800703ac00282c50136009415b85f5012601ec05a86d10d9e1b1404b86c3007601a40cc802b0772000c44e80ab17f2219a055c09b0a520adc031856f0a323d32015c09b056e17d401540698d8600ec2fa8093012e168c32883b9005501961c888ec807717d404980970b8a17343c4886b0b460dc432881630772064c3898797007621e201bc0450136009415b85f500f61b4436786c50d5600dc03285b9013617d44188db080cb1aac15b87090e0e026c2fa8093012e0ee41e185a10b9a06642da8831117a246c4338635030e11ac29480b6806f01ec3558025056e1c2400487070de203ac0228005058a026c2fa8093016a1b4436786c5012e045c01b83a707722f441e180610076212c2d085cd03320df40a085b1116222d442a87e3059e131a01bc09b056e17d436187931236248c41887e3006e2e2443540378126025c03080370077018406a80ad020e027201bc5f51252168c32882fb1b8a16c2002c09b004a0adc0498065000a009415b8093075e026c2fa809700f61b3c36880690f2e247446f8831105e03ac05a86c30d6616c4125824d0b8a173401b85b90f12168c206812106b21944082803b09be001c0388159031101a641885f50e0e1c2435580690b9a168c32881210b7101a638387090d5616d4090811d1149019648d8c1880771b3c36885a306b60d74356824b049a04843e58651084a10f420a4025816a1e94075400d801a249c0828057004e3fc405a87a70476253c3d4802501a602ac2f980e100d2241c47f890901be2dcc3ea861118ea0bfc19489d51ea6007c06686c50dae1b5401d8065163e288c0b78ca308962242066c0b51ea627542f9802718de2c545898a1f1a121b2c364844d019901a601280b50ede3c0c0348a1e81c33fc43d480250f4e253c05a80270656037c3b781a30eae264206fc0b5004e015c48388ff16e61f544ea80c705f2076c3ab8c6f2281034e90a80b4810f020c043872113e902ee3ab91f280d3042c19186c51449019609f86c5144a066c585403b8d8a2c245118f51148500965588113155d004e29487a70f52015c012871f136a1e744aa91db01d20bdc19483570416019400b81bd0d7e056c03481af002602ea012c4d70f423d3c0b58d910a6a1ae46278255095201b40af90fa801b003400c87a501be48540068019004a05a406f4025820a003400c802501be0f440b587230f4e1e9426f80570d8a034c0998f6101f200ec0638aab12be2c142c180e104ce2b9a070c5150be624d445387db191e22fc07040d38d8a04140068019004a037c1e8816b0e461e9c1d38aab147e2c141908f51143e034c11d844106e20a92070c6370326014206fc7a5016b01ec03a86c500a5009608280250032003436181a3048e081417a8e5f01123b2c3c4886b05a23ccc0df40ab95d61b145734073859202ac17c4025822237cc7658f670021003636181050e321aec0068eb907ba367c12d8124801b1b0c09b8719004a02d402a83d7001a2f4403940558e321aec09b802500ae01cc072842101be05ac608815b00aa)))) (q (q (ReplayFast.packedGroup 6 0x1c3c3802500be14a4031843307220b143c2839d06e20adc015809b0f6e165403f854f04c20b4c0398c59040a07b2015c3af20962f82012c0bf0115004e029809700e2009402b87a50f4e01d407c809b0a2a004c03180ff1c5202dc02a805b02e6111c76c806f025e173463d88a70fb60a4c0cd81930dfa323c45f822f0085004e0728012804b0b1415b83af004a1edc294802b1ba602fc2cc854f1b7a4172015c06300ea01c402f80f500f218845fb80c700b63d840364025858a0adc1d7809b0a52018c07f80b717c2247449187db0fc6365402f8dd3065601fc2ac81b921d500160018021012600142f287b70f4e1e240078075056e01fc36186e10182005c10b80790a52097404e81011392018c36681310de2016c3608d7b02b5001600280210006024c0048025017200aa009c087002500ae029852d0f4a01d402b85c300be026c0cd80970f12003c36186e30dc2030416f82db0a5207041948dfb01fe02740808bbf1392032415d82e70a120b140528f4110e621d44668c8f0c8630b421186f10a9e1b04051815b09f603ca012c003011a1b6c05c8788800b00842e1805f0006024c0048071000a01d401285e50f4e003c15b80c10a520b7c16d806303820ca404e803f1d5220ec22c8b9f00f2337c02d40258b8614b405c8789001e390406080fa800b01c42e1805f0f6e1e9436d809b01520adc3c4819b0b8a055411a85f5227218cc04e88bf1176010440a8b9f020630643c980af058a0e9c66640038112024c0108005005600941c882c50f4e000c03d8093056e1ad406a4031839e4202012c7a7056e1ad4001807b011e014c3d382b70d6a01ec03a8c69002a02748b48cff11e20e9c46f91211cfd00563d38329015a42040e782db00d2438c012801500f100ae3db8005800601ec010809b0056374c05f80310656170c2948281000e018c0458071016e001403a8b9500b60334036c03f08b1001602982c50136008404987a5056e001403c80d3018e3d8406f402b8136000c03d8093012e002402f819b005601d405a837107220b140368529056e018c07f80a700ae014c0a480a1013a040446e8d4d019221d443780d704ea1bfc09080cf100102d601580750136024c02f819b000601ec01080970012023402b878900a614a403180ff014e025416281490142027408088dd016a02bc06480d71e8221cc43a881504ea03f406786fe81af0eb41d586ff1a9a09d443a40c98c6e23d45e440b591ba0aec08087890a52066c171806b05be1bb40ea81c1177e12e40d880a51e8221cc43a80dd191e09d4718801b03ad02961d38e5f0f421bc463c83ab03b902860338020812b0b9c25e83d719b20a7c677408f81aa0b12036c2c506e21ad46ca886f173e1e542fa807880cf0ca4066402b80be026c04980090f4a0adc033802b00a611ac3d282b70e62026c049805f033601ec01080970f121b9c40c86e5027a030416f82db065202740ea89c9002e14a403180ff014e023c16284490ea201b2047cdad123a247c49087db04ea31d46d0863719460ac2036c49506da39fc05983a702da04b45b7861880571e9415b809b0126017c004802b00cf0dc41c882c51b2a21bc5cf8c1900f100ae3c480a510310086049800900a6008403a802b0bca1e9c15b80db00ce02fc2cc831b0a52153c03c809d0202018c211893d0576247449188cd0fc60fdc1b88789058223b2033c06d00561e9c06d82b70bca01dc049805f00fe01941c882c51a4a01e439c896e80cb003c06082df00930b6c0e780a08057008403680930012023401580b9017e01dc294804906e20e440038785058a022c03a831b013a00fc487805b026e1c641754049817e1e2c04d80750d52014c03b87890d8601942ce804911da153c04e81010382108c15d8643119e232c07b87e311e235a45cc8bc9196e07840f2850d012901963c4800f00ce14a407f809b00ea01dc03880f9016e145403282c500e21b0c294806300ea11b44768e19013a00fc5df82cd11e6216c21380ec80cb01c4294806300ca11b402d808f013900ae03680b900da01dc049802b058a14a402f8063014e03fc4fe40a58182026607d804788363902015c39110d6003c3708221018202841129018804301b43548077012600243db87a50db6026c15b80db014a02fc01585c502aa08d42f58787008e02642fa809d123a246c42d883100420b1407187111de609e4064402184ae04d4703811700421af2015c0bf013601dc43590fb0f1214a4162808b06e2018c07f8d5b02f6247448d89211246035c42d87db105e31d43f182e5196a0d6c1fc83f7036a0664134802b02c902963d282b70f6e026c049805f00ee331405a406d81c20adc3d3808901c20adc3d2800300f6024c0048c6901d202fc052808b00d601b2052c0570a52018c07f809b0f4a01d40298077012e01c407c8515172a016c05286f90dee03ac1b88391000e0b1425c83a90272048408e86510f9e202448b874681d714a43d2807f063623b400b81b9007e34d2032c529017e1e94032846d00d62efc01f8f9303a902960528c0281d3038415b809b00ae01dc049805f0a52018c07f80a709ea22ac4fe881b058a16ec1c880af01cf0b6c16f822501410386001807b00ee024c1da80e10d6a0a6a070c7b700ee024c04d80e10b8a055404c85f50285038604980770136) (q (ReplayFast.packedGroup 6 0x1dbc00d822b1212184400f890b0fc631d447f87d508d612e41b883ff1e520a2c05585f303a2328c31b8181023d009e0808133004d006e001800d06e200443d380090035005e006801300221e9c05387a506e2000c00480f90ede242c3f180bb0652032a008c011001a14a41c8837100060024005875706aa287c5828ae700562a4a002c0050ede08143318f928023004c00680070bd2005c29484330b2a004403f854f0a5a1edc37082d300e608140de81ec802f1edc0068391000614a4824800d000e03e425c83710006002407a876f11fe24244858b9f0c221f8c00f8079002e00dc0248031156e24f4552403187ee00c41fc40498ede23fc5cf8bd906a900de50c893d145500c60c7809e802f2cd449e8aec8027005c009800d0722000c294805704561d5c57385f3028900be8348a988037242c3f1801b0455008e3ab9034803700f41fc40178f4e004e0068391000601e42948f29005e0d52008c0070bd20e7c219851f00fe01e400b878509ba056427e8085035204a2006c089001a004405f846d00261e9408087a70f160b7c0e085c30d52000c0048f090f123ca411d86c30ede1d5c48388ff15562c1453c8b17147e3fd46478bc30faa390c616822309e20a4c15140138112004c00880bf05be11b4006859d0b86000c7848789001e153c03f8f2900f21b0c36d81b9011a04043ab81a715562c7458b8a3f02c204c43668f7f16261bc4087847d0cc10046044800d000600243c4800f0d861b6c06080110f4e006c16f82db065214a408089c9014e1dbc25e8901120e242448588cb191e31d43f180230eae287c5558b05162e28fc1438a928037006c0064011801a003c06087890db61b843618013000602342ca85290a9e01fc794807904ba012420d8217037600443ab8aab163a2c5c51f81311625004600a815b002206840b0895d02fe321200acd7b0d05003600980150f4a003404480bf004a47ac3c4400d811200543d2803700620b6c194810105be00343d3800300121e24294806b12f6029c3768bbf0ede1364483854f1e52323c02581010ede23fc3ea805701461e7464280c7009b2754115403781ce00c60448529002a1e2436187a70f4a000c00480a70062025401b80270ede241c647806700971d5c5558b17147e31bc8df8b12806f01fc00b820500e60b540df827d04ca03bc7724031802a1e9c05380af0f4a000c00480310202479a018c0150f4e004c00180af006e1e940048031015e029c01391e680631a5c03f803103f233d201bc81100d900c63ea8757024500560448015002623b405f804b08da27242e1800300120134784807f047601e40dc8f771aee112488880210cb6247433a8c92802b02240018f09002600540258079009a000c00487890062112488886e700920b7c16d8329177e196c01b822b1eee1d5c47f80290d3a230a024c07f00923c82026c08d009717942ca807f0a9e3cac2198c1a806f19d43b7875702110056294808901820054018c0bd01190056001800900fe005403c826d006e1edc018810100d100de001801500f23ddc062802f8c061d5c0a24015802617942ca807f0182000c004886b0f6e09b40268015009604043b788ff0faa00dc37684d909aa049c7948497087600bc2ad845d018e363c642403784a62de4058849521da05d428e8036809b002400185e510d609b43db80130b2a01fc060804d0dda136426a80791e5201543b7866302320d54005848d076a017202ac8ff173e01541aa404d84a62de4058817500f1004e0448012807b1d5c01e40298be617d457940138026003c3c480c100521e9c04c80290f4e015c00987890db603e400180091e1202dc3b788ff0faa01fc12e831b037200fc213822b0eae2b045738ed9162500a600987890db603e400780c1000600240468529008e03d43b78907178600a416f82db03820ca401f845900f23ca429f8757143e2b0458e8bf7162d00a600987890db60234023801b80ca01fa009c0130f4e1e2403785c30a52000c00487a501f202a43b7890918ea23fc3ea8907191e0134361805700fe3ca40438059005208ac09585f31ea6051c3eb814b00363eaa043c07f002e1164102803f065201ca037c52900261e243d280f90f4e000c00480b70ede241c5b9806f017e01fc18d8f2b11da00fc5df8f930eae3e12037c0f9016e1dbc4848611013202bc036c75701b101a63b788ff173e0d5400ec06900dd004e29487890026170c0368099003a0232036c3550006002400985c301ea1edc07c876f11fe2e7c03c806d00df2abc552861f156101b60098079000600242e180f50f6e03e43b788ff173e31a40348015007e3ca422c90331c7d01a60348aeb15da3a9454640698c0624f46d6903d0c3e2a62021c0f90ede23fc5cf80550085004e00985290016000c00487890f6e011c0348354808f02fc2cc80470a9d01a607c80f50ede23fc5cf804300f20156301901a80872bac5398aed076a3882020c8ff173e3ddc010cbb3127a2b92009c0031eee14a43c4808d1032030404c874f000601fc790831b03720cc47c987571a950016339876e800700240498021000600141b88391000e1e1c3c282c5002614a42198063004a010402b87a50f4e38a404d80ff014e015403f81b100ce016c02f819b00ea025c04e8d4d055221cc31b87db0a12155421d80f28083) (ReplayFast.packedGroup 5 0x2c5451f83250ede23fc5cf8c291c423e841d381ab05ea008614c82c6803f003400ec003020a0c9c1cd85f70345003e0068003020a08741cd8009003a1d5c0848a1f001e040451f8017124e0c945898fa10ede1bec492400f820a00340018e3d073644e40d180c1046a003a00ac015079a25ca00ec003073600342e18b3c8037000c1cd80c102aa003a00bc327002a0f340bb90af058d00564e48d91002a25ea009cd850005003600681050346004603e8002801b00440068d17020200243ab8b0514f20424549876f077623fc5cf89b91766004a008d2150022003468b810100121d5c58a8b0502121dbc47f8b9f185217d4009c14d1f4100460d18251000500160aa8004801b003459e400580060e2c0078005029d0036082800b80060e6c47540098f76000e00181a2800f1a5c0ff877e800b02cc5c64003820a0024001800d000e0e741cf85e9002202fc0128f09000a1e943d3800b1ba60cac00980c71e4e03e405b876f11fe1f54026805680270bdc17c83df177e06b4116810c8017000c004800d000e17a40088025000a1e9407c8f090f4e02dc3b7890918ea23fc3ea8b5d120e323c480883100ae03c425c83910016251c5438aa515422ac4554852714da3d4c28a8da31b52059c221819d0b6e33b4137400b8006002400680070bd2004401280050f4a03e478487a7016e1dbc4838b7311fe0e441b8800b0d52005c903802f002629cc1d48a8c80271f5402b85f300260ea449f8a6f1db204ea00bc0031e123c9c004800d06e2000c00385e90022009400287a501f23c243d380b70ede242c3f183f907ee0e4400588ff0faa2d7402b84b9045606640c98f53002e0acc15c8757236e110c5604017887638941538faa8027015c2f98943153229ac544823d0275002e0118f091e4e009407c8f09016e1dbc48587e307f2242463a88ff0faa241c6478be500ae12e411585f31ea6064c3ab895f15822c5c58a844300a200ca002c00b0012000c00680070bd200440128f09002602dc00b800511fe1f545cf832b072201e402083a7003600a400e8af31b5a2a3200ec935018e0bda00dcb11075e2a42002c00500fd005e00683911a2a001c2f48011004a000c7848013016e002403c8355004224745f2876f06360cc2009c00d000e17a400180111e12009405f839d07220dc40048599063601e4023807f0a9e3ca43db804f1b7a004c6e9832b0372417408a82f51eee062c1d388790039004e01f8d1500261ae435f86f118b23e4c1d090a90186188c0c5887880273ddc021857504fd0046294800b000600443d3822b007a0024001800d000e004402b87a500261e9c00b8027014e))) (q (ReplayFast.packedGroup 4 0x5403c800700f6014c04d82b70bea005c03a80231851001e00187b90019000600b8015001a014c002809b00ea000c15b81050736087400086b500f6008c504879100c60e9c0d5802104c5000600682b7020a0014001821d1c7a0e6c029810100ea003c02d86fb0002249c031400180060e6c04d8005013a15442fc878f123a1f6c61c8fbb1b7e342488181a31b16006c053805f00022522002c017003a00340028015056d00160068075000a01ec029892700c60024012809a800b00340018027124e003402980070026016c03a80030df6068c00280390209001649380030f7603fc03b8063014e017c068802d000a002c162830500c1004e006805b00c601d40018071006a0114004809b01fe36ca003c009003e005400682b700060cbc4938063000e02dc0d1801300f20e9c7ba80c70c41007e0068003003e009e3d482b6803f00340298009003e01ec04d892700c601d4012ca090047246c46f8090803f003403b80090006005415b81a30106026c49380630006029c02f80d1003e0554002803b02f60b1200fc92700c600b431086f1074e0eec0ab82c4802f1ee4001400d80061ea400640158f52000a006c00d06a9003e1938015002d003690a8003020a0e6c00682a5001e00340018105064e08741cd8009003e04043ab8109143e) (q (ReplayFast.packedGroup 1 0xc08281a3002a1ee4006801100be235c08281a3002a000c00387b9001a0adc04082c5000201dc4dc891d10b600141dd809d061e2db469240078346) (ReplayFast.packedGroup 0 0xc80030f76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  intro h58 h105 h114 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z4010,Z935,Z935⟩,(R u128 Z1617 128),Z2393⟩,⟨⟨(R u71 Z310 71),Z3641,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4074,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1833,Z2662⟩,⟨⟨Z552,Z3859,Z552,Z552⟩,⟨Z1376,Z4138,Z1376,Z1376⟩,(R u71 Z2002 71),Z2814⟩,⟨⟨(R u71 Z727 71),Z3945,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1496,Z2239,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3445,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z4026,Z972,Z972⟩,(R u105 (R u65 Z1684 65) 105),Z2432⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3716,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1150 71),Z4090,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),(R Z2694 u114 114)⟩,⟨⟨Z596,Z3885,Z596,Z596⟩,⟨Z1393,Z4154,Z1393,Z1393⟩,Z2049,Z2847⟩,⟨⟨Z769,Z3961,Z769,Z769⟩,Z1528,Z2266,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3514,Z161,Z161⟩,⟨Z1003,Z4042,Z1003,Z1003⟩,Z1749,Z2560⟩,⟨⟨Z466,Z3761,Z466,Z466⟩,⟨Z1194,(R Z4106 u114 114),Z1194,Z1194⟩,(R u6 Z1915 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3910,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R u105 Z2144 105),Z2882⟩,⟨⟨Z845,Z3978,Z845,Z845⟩,Z1552,(R u105 Z2320 105),(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3579,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z503,Z3805,Z503,Z503⟩,⟨(R Z1321 u122 122),Z4122,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1962 7),Z2787⟩,⟨⟨Z682,(R Z3926 u114 114),Z682,Z682⟩,Z1456,(R u105 Z2211 105),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z903,Z3994,Z903,Z903⟩,Z1582,Z2365,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,Z4014,Z945,Z945⟩,(R u128 Z1629 128),Z2398⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3652,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4078,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1841,Z2666⟩,⟨⟨Z557,Z3863,Z557,Z557⟩,⟨Z1380,Z4142,Z1380,Z1380⟩,Z2011,Z2821⟩,⟨⟨Z735,Z3949,Z735,Z735⟩,Z1509,Z2243,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3465,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z4030,Z976,Z976⟩,Z1707,Z2439⟩,⟨⟨(R u65 Z405 65),Z3722,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4094,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2700⟩,⟨⟨Z609,Z3897,Z609,Z609⟩,⟨Z1403,Z4158,Z1403,Z1403⟩,(R u121 (R u105 Z2093 105) 121),Z2854⟩,⟨⟨Z786,(R Z3965 u114 114),Z786,Z786⟩,Z1535,Z2276,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z187,Z3531,Z187,Z187⟩,⟨Z1013,Z4046,Z1013,Z1013⟩,Z1757,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z477,Z3775,Z477,Z477⟩,⟨Z1213,Z4110,Z1213,Z1213⟩,(R u70 Z1935 70),Z2756⟩,⟨⟨(R u6 Z650 6),Z3914,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,(R u105 Z2150 105),(R u128 Z2887 128)⟩,⟨⟨Z856,Z3982,Z856,Z856⟩,Z1563,Z2331,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4062,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1798,Z2650⟩,⟨⟨Z519,Z3817,Z519,Z519⟩,⟨(R (R Z1346 u25 25) u59 59),Z4126,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1971 7),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3931,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),Z2224,Z3052⟩,⟨⟨Z911,Z3998,Z911,Z911⟩,Z1587,Z2372,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4018,Z950,Z950⟩,(R u1 Z1647 1),Z2414⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3660,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,Z2680⟩,⟨⟨Z577,Z3874,Z577,Z577⟩,⟨Z1384,Z4146,Z1384,Z1384⟩,Z2023,Z2833⟩,⟨⟨Z746,Z3953,Z746,Z746⟩,Z1514,Z2257,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z4034,Z987,Z987⟩,Z1721,(R Z2456 u64 64)⟩,⟨⟨Z437,Z3737,Z437,Z437⟩,⟨Z1170,Z4098,Z1170,Z1170⟩,Z1892,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,⟨Z1407,Z4162,Z1407,Z1407⟩,(R u121 (R u105 Z2102 105) 121),Z2859⟩,⟨⟨Z792,Z3969,Z792,Z792⟩,Z1539,(R (R Z2297 u41 41) u61 61),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1028 u5 5),Z4050,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1769,Z2626⟩,⟨⟨Z484,Z3784,Z484,Z484⟩,⟨Z1306,Z4114,Z1306,Z1306⟩,(R u70 Z1944 70),Z2760⟩,⟨⟨(R u70 Z664 70),Z3918,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1426,Z2170,(R u128 Z2899 128)⟩,⟨⟨Z876,Z3986,Z876,Z876⟩,Z1567,Z2340,Z3320⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3615,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4066,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1809,Z2654⟩,⟨⟨Z527,Z3827,Z527,Z527⟩,⟨Z1356,Z4130,Z1356,Z1356⟩,(R u7 Z1978 7),Z2806⟩,⟨⟨(R u7 Z706 7),Z3935,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2229,(R u128 Z3095 128)⟩,⟨⟨Z921,(R Z4002 u114 114),Z921,Z921⟩,Z1599,Z2382,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3437,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z4022,Z957,Z957⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3689,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4086,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2690⟩,⟨⟨Z581,Z3881,Z581,Z581⟩,⟨Z1388,(R Z4150 u114 114),Z1388,Z1388⟩,Z2034,Z2843⟩,⟨⟨Z755,Z3957,Z755,Z755⟩,Z1519,Z2262,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3505,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4038,Z999,Z999⟩,(R Z1744 u114 114),(R Z2461 u64 64)⟩,⟨⟨Z457,Z3756,Z457,Z457⟩,⟨Z1178,Z4102,Z1178,Z1178⟩,Z1905,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3906,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1412,Z4166,Z1412,Z1412⟩,(R u121 (R u105 Z2109 105) 121),Z2875⟩,⟨⟨(R u65 Z821 65),Z3974,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,(R (R Z2302 u41 41) u61 61),(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3574,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,Z1775,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z493,Z3791,Z493,Z493⟩,⟨(R (R Z1317 u89 89) u122 122),Z4118,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2779⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1436,(R (R Z2193 u41 41) u59 59),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R Z897 u114 114),Z3990,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1575,Z2345,Z3328⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),(R Z4070 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1825,Z2658⟩,⟨⟨Z545,Z3831,Z545,Z545⟩,⟨(R (R Z1372 u89 89) u123 123),Z4134,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2810⟩,⟨⟨(R u71 Z720 71),Z3941,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,Z2233,Z3158⟩,⟨⟨Z928,Z4006,Z928,Z928⟩,(R Z1610 u64 64),Z2388,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z4011,Z937,Z937⟩,(R u128 Z1620 128),Z2394⟩,⟨⟨(R u71 Z311 71),Z3642,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z4075,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1834,Z2663⟩,⟨⟨Z553,Z3860,Z553,Z553⟩,⟨Z1377,Z4139,Z1377,Z1377⟩,(R u71 Z2003 71),Z2815⟩,⟨⟨(R u71 Z729 71),Z3946,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1497,Z2240,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3446,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z4027,Z973,Z973⟩,Z1693,Z2433⟩,⟨⟨(R u65 Z396 65),Z3718,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4091,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1876 u5 5),(R Z2695 u114 114)⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,⟨Z1394,Z4155,Z1394,Z1394⟩,Z2054,Z2849⟩,⟨⟨Z771,Z3962,Z771,Z771⟩,Z1531,Z2268,(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z162,Z3515,Z162,Z162⟩,⟨Z1004,Z4043,Z1004,Z1004⟩,Z1751,(R Z2564 u49 49)⟩,⟨⟨Z469,Z3762,Z469,Z469⟩,⟨Z1200,Z4107,Z1200,Z1200⟩,(R u6 Z1920 6),Z2753⟩,⟨⟨(R u6 Z642 6),Z3911,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,(R u105 Z2145 105),(R Z2883 u64 64)⟩,⟨⟨Z846,Z3979,Z846,Z846⟩,Z1553,(R Z2326 u125 125),(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3591,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,Z2647⟩,⟨⟨Z506,Z3806,Z506,Z506⟩,⟨Z1322,Z4123,Z1322,Z1322⟩,(R u7 Z1965 7),Z2788⟩,⟨⟨Z686,Z3927,Z686,Z686⟩,Z1457,Z2214,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z905,Z3995,Z905,Z905⟩,Z1583,Z2366,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z4015,Z947,Z947⟩,Z1634,Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3654,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z4079,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1842,Z2667⟩,⟨⟨Z562,Z3864,Z562,Z562⟩,⟨Z1381,Z4143,Z1381,Z1381⟩,Z2016,Z2823⟩,⟨⟨Z739,Z3950,Z739,Z739⟩,Z1511,Z2252,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3467,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z4031,Z977,Z977⟩,Z1715,Z2446⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3724,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1163,(R Z4095 u114 114),Z1163,Z1163⟩,Z1884,Z2703⟩,⟨⟨Z612,Z3899,Z612,Z612⟩,⟨Z1404,Z4159,Z1404,Z1404⟩,(R u121 (R u105 Z2096 105) 121),Z2855⟩,⟨⟨Z787,(R Z3966 u114 114),Z787,Z787⟩,Z1536,Z2278,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z188,Z3545,Z188,Z188⟩,⟨Z1019,Z4047,Z1019,Z1019⟩,Z1760,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z478,Z3776,Z478,Z478⟩,⟨Z1269,Z4111,Z1269,Z1269⟩,(R u70 Z1938 70),Z2757⟩,⟨⟨(R u6 Z651 6),Z3915,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R u105 Z2152 105),(R u128 Z2890 128)⟩,⟨⟨Z858,Z3983,Z858,Z858⟩,Z1564,Z2332,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z4063,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1799,Z2651⟩,⟨⟨Z521,Z3823,Z521,Z521⟩,⟨(R Z1347 u59 59),Z4127,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1974 7),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z697 7),Z3932,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1477 u89 89) u125 125),Z2225,(R u58 Z3066 58)⟩,⟨⟨Z913,Z3999,Z913,Z913⟩,Z1589,Z2374,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4019,Z951,Z951⟩,(R u1 Z1653 1),Z2418⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3661,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),(R Z4083 u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,Z2681⟩,⟨⟨Z578,Z3875,Z578,Z578⟩,⟨Z1385,(R Z4147 u114 114),Z1385,Z1385⟩,Z2025,Z2838⟩,⟨⟨Z749,Z3954,Z749,Z749⟩,Z1516,Z2259,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3498,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z991,Z4035,Z991,Z991⟩,Z1730,(R Z2458 u64 64)⟩,⟨⟨Z446,Z3739,Z446,Z446⟩,⟨Z1172,Z4099,Z1172,Z1172⟩,(R Z1900 u69 69),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z625,Z3903,Z625,Z625⟩,⟨Z1408,Z4163,Z1408,Z1408⟩,(R u121 (R u105 Z2104 105) 121),Z2863⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1540,(R (R Z2299 u41 41) u61 61),(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,Z1772,Z2627⟩,⟨⟨Z486,Z3786,Z486,Z486⟩,⟨Z1307,Z4115,Z1307,Z1307⟩,(R u70 Z1946 70),Z2764⟩,⟨⟨(R u70 Z667 70),Z3919,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2177,Z2908⟩,⟨⟨Z882,Z3987,Z882,Z882⟩,Z1571,Z2341,Z3321⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3616,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1820,Z2655⟩,⟨⟨Z533,Z3828,Z533,Z533⟩,⟨Z1365,Z4131,Z1365,Z1365⟩,(R u71 Z1988 71),Z2807⟩,⟨⟨Z709,Z3936,Z709,Z709⟩,Z1482,Z2230,(R u128 Z3096 128)⟩,⟨⟨Z924,Z4003,Z924,Z924⟩,Z1604,Z2383,Z3376⟩⟩⟩,⟨⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨Z959,Z4023,Z959,Z959⟩,(R u105 (R u65 Z1675 65) 105),Z2429⟩,⟨⟨Z368,Z3690,Z368,Z368⟩,⟨(R u71 Z1144 71),Z4087,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,Z2691⟩,⟨⟨Z584,Z3882,Z584,Z584⟩,⟨Z1389,(R Z4151 u114 114),Z1389,Z1389⟩,Z2038,Z2844⟩,⟨⟨Z758,Z3958,Z758,Z758⟩,Z1520,Z2263,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3508,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4039,Z1000,Z1000⟩,Z1746,(R u128 Z2477 128)⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,⟨Z1181,Z4103,Z1181,Z1181⟩,(R u6 Z1909 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z632 u69 69),Z3907,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1413,Z4167,Z1413,Z1413⟩,(R u105 Z2112 105),Z2878⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,(R u105 Z2307 105),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3575,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4055,Z1043,Z1043⟩,Z1777,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z495,Z3792,Z495,Z495⟩,⟨(R (R Z1318 u89 89) u122 122),Z4119,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1951 70),Z2781⟩,⟨⟨(R u70 Z676 70),Z3923,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2194 u41 41) u59 59),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z898,Z3991,Z898,Z898⟩,Z1576,Z2354,Z3331⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4071,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,Z2659⟩,⟨⟨Z549,Z3832,Z549,Z549⟩,⟨(R Z1373 u123 123),Z4135,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1997 71),Z2811⟩,⟨⟨(R u71 Z721 71),Z3942,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1492,Z2234,(R u58 Z3175 58)⟩,⟨⟨Z929,Z4007,Z929,Z929⟩,(R Z1611 u64 64),Z2389,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3405,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z939,Z4012,Z939,Z939⟩,(R u128 Z1622 128),Z2395⟩,⟨⟨(R u71 Z312 71),Z3644,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1835,Z2664⟩,⟨⟨Z554,Z3861,Z554,Z554⟩,⟨Z1378,(R Z4140 u114 114),Z1378,Z1378⟩,(R u71 Z2004 71),Z2817⟩,⟨⟨(R u71 Z730 71),Z3947,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1506,Z2241,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3460,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z974,Z4028,Z974,Z974⟩,Z1696,Z2435⟩,⟨⟨(R u65 Z399 65),Z3719,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4092,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1878 u5 5),(R Z2696 u114 114)⟩,⟨⟨(R Z601 u5 5),Z3895,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1395,Z4156,Z1395,Z1395⟩,Z2061,Z2850⟩,⟨⟨Z777,Z3963,Z777,Z777⟩,Z1533,Z2269,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z163,Z3519,Z163,Z163⟩,⟨Z1009,Z4044,Z1009,Z1009⟩,Z1752,Z2594⟩,⟨⟨Z472,Z3763,Z472,Z472⟩,⟨Z1207,Z4108,Z1207,Z1207⟩,(R u6 Z1921 6),Z2754⟩,⟨⟨(R u6 Z647 6),Z3912,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,(R u105 Z2147 105),(R Z2884 u64 64)⟩,⟨⟨Z847,Z3980,Z847,Z847⟩,Z1561,Z2329,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3593,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1054 u69 69),Z4060,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1794,Z2648⟩,⟨⟨Z510,Z3808,Z510,Z510⟩,⟨(R (R Z1344 u25 25) u59 59),Z4124,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u7 Z1967 7),Z2793⟩,⟨⟨(R u7 Z688 7),Z3928,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R Z2221 u123 123),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z907,Z3996,Z907,Z907⟩,Z1584,Z2367,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z4016,Z948,Z948⟩,Z1640,Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3656,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z4080,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1846,Z2678⟩,⟨⟨Z574,Z3866,Z574,Z574⟩,⟨Z1382,Z4144,Z1382,Z1382⟩,Z2019,Z2824⟩,⟨⟨Z743,Z3951,Z743,Z743⟩,Z1512,Z2253,Z3231⟩⟩,⟨⟨⟨Z88,Z3472,Z88,Z88⟩,⟨Z980,Z4032,Z980,Z980⟩,Z1718,Z2448⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3733,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1167,Z4096,Z1167,Z1167⟩,Z1886,Z2710⟩,⟨⟨Z616,Z3900,Z616,Z616⟩,⟨Z1405,Z4160,Z1405,Z1405⟩,(R u121 (R u105 Z2098 105) 121),Z2856⟩,⟨⟨Z789,Z3967,Z789,Z789⟩,Z1537,Z2285,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z189,Z3546,Z189,Z189⟩,⟨Z1022,Z4048,Z1022,Z1022⟩,Z1763,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,⟨Z1286,Z4112,Z1286,Z1286⟩,(R u70 Z1940 70),Z2758⟩,⟨⟨(R u6 Z653 6),Z3916,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1422,Z2161,(R u128 Z2894 128)⟩,⟨⟨Z860,Z3984,Z860,Z860⟩,Z1565,Z2333,Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3613,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),Z4064,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1803,Z2652⟩,⟨⟨Z522,Z3825,Z522,Z522⟩,⟨(R (R Z1348 u25 25) u59 59),Z4128,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1976 7),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z700 7),Z3933,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1479 u89 89) u125 125),Z2227,(R u58 Z3068 58)⟩,⟨⟨Z916,Z4000,Z916,Z916⟩,Z1595,Z2377,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4020,Z952,Z952⟩,(R (R Z1661 u41 41) u49 49),Z2422⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3663,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,Z2682⟩,⟨⟨Z579,Z3879,Z579,Z579⟩,⟨Z1386,(R Z4148 u114 114),Z1386,Z1386⟩,Z2028,Z2839⟩,⟨⟨Z751,Z3955,Z751,Z751⟩,Z1517,Z2260,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3500,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z4036,Z992,Z992⟩,(R Z1742 u114 114),(R Z2459 u64 64)⟩,⟨⟨Z447,Z3741,Z447,Z447⟩,⟨Z1174,Z4100,Z1174,Z1174⟩,(R Z1903 u69 69),Z2730⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1410,Z4164,Z1410,Z1410⟩,(R u121 (R u105 Z2106 105) 121),Z2865⟩,⟨⟨(R u1 Z804 1),Z3972,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1541,(R Z2300 u61 61),(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,Z1773,Z2630⟩,⟨⟨Z487,Z3787,Z487,Z487⟩,⟨Z1309,(R Z4116 u114 114),Z1309,Z1309⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z894 u114 114),Z3988,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1572,Z2342,Z3322⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3617,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1079,Z4068,Z1079,Z1079⟩,Z1823,Z2656⟩,⟨⟨Z534,Z3829,Z534,Z534⟩,⟨(R (R Z1370 u89 89) u123 123),Z4132,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2808⟩,⟨⟨(R u71 Z714 71),Z3937,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,Z2231,(R u128 Z3097 128)⟩,⟨⟨Z925,Z4004,Z925,Z925⟩,Z1608,Z2385,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3441,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z960,Z4024,Z960,Z960⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨(R u1 Z370 1),Z3696,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4088,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1866,Z2692⟩,⟨⟨Z590,Z3883,Z590,Z590⟩,⟨Z1390,(R Z4152 u114 114),Z1390,Z1390⟩,Z2042,Z2845⟩,⟨⟨Z760,Z3959,Z760,Z760⟩,Z1525,Z2264,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3510,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4040,Z1001,Z1001⟩,Z1747,Z2483⟩,⟨⟨Z460,Z3759,Z460,Z460⟩,⟨Z1184,Z4104,Z1184,Z1184⟩,(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,Z1414,Z2117,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z830 65),Z3976,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,(R u105 Z2309 105),(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3577,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,(R Z4056 u114 114),Z1045,Z1045⟩,Z1778,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z500,Z3801,Z500,Z500⟩,⟨(R (R Z1319 u89 89) u122 122),Z4120,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1952,Z2782⟩,⟨⟨(R u70 Z677 70),Z3924,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u25 25) u61 61),(R Z2195 u59 59),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z900,Z3992,Z900,Z900⟩,Z1578,Z2361,Z3333⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3625,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),Z4072,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,Z2660⟩,⟨⟨Z550,Z3854,Z550,Z550⟩,⟨(R (R Z1374 u89 89) u123 123),Z4136,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1999 71),Z2812⟩,⟨⟨(R u71 Z723 71),Z3943,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1493,Z2236,(R u58 Z3176 58)⟩,⟨⟨Z931,Z4008,Z931,Z931⟩,(R Z1612 u64 64),Z2390,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z4013,Z942,Z942⟩,(R u128 Z1626 128),Z2396⟩,⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4077,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1839,Z2665⟩,⟨⟨Z555,Z3862,Z555,Z555⟩,⟨Z1379,Z4141,Z1379,Z1379⟩,Z2005,Z2820⟩,⟨⟨(R u71 Z732 71),Z3948,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,Z2242,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3462,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z4029,Z975,Z975⟩,Z1705,Z2436⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3721,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u71 Z1155 71),Z4093,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,(R Z2699 u114 114)⟩,⟨⟨(R Z602 u5 5),Z3896,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1402,Z4157,Z1402,Z1402⟩,Z2062,Z2853⟩,⟨⟨Z778,Z3964,Z778,Z778⟩,Z1534,Z2274,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z164,Z3522,Z164,Z164⟩,⟨Z1011,Z4045,Z1011,Z1011⟩,Z1754,Z2613⟩,⟨⟨Z474,Z3764,Z474,Z474⟩,⟨Z1212,Z4109,Z1212,Z1212⟩,(R u6 Z1925 6),Z2755⟩,⟨⟨(R u6 Z648 6),Z3913,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1419,(R u105 Z2148 105),(R Z2885 u64 64)⟩,⟨⟨Z849,Z3981,Z849,Z849⟩,Z1562,Z2330,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3595,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4061,Z1057,Z1057⟩,Z1796,Z2649⟩,⟨⟨Z516,Z3809,Z516,Z516⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4125 u114 114),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u7 Z1968 7),Z2794⟩,⟨⟨(R u7 Z691 7),Z3929,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2223,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z909,Z3997,Z909,Z909⟩,Z1585,Z2368,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z4017,Z949,Z949⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3658,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z4081,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1847,Z2679⟩,⟨⟨Z575,Z3868,Z575,Z575⟩,⟨Z1383,Z4145,Z1383,Z1383⟩,Z2022,Z2832⟩,⟨⟨Z745,Z3952,Z745,Z745⟩,Z1513,Z2255,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3477,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4033,Z981,Z981⟩,Z1720,Z2450⟩,⟨⟨Z421,Z3735,Z421,Z421⟩,⟨Z1168,Z4097,Z1168,Z1168⟩,Z1890,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z618,Z3901,Z618,Z618⟩,⟨Z1406,Z4161,Z1406,Z1406⟩,(R u121 (R u105 Z2100 105) 121),Z2857⟩,⟨⟨Z791,Z3968,Z791,Z791⟩,Z1538,Z2291,(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z190,Z3550,Z190,Z190⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1768,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z481,Z3783,Z481,Z481⟩,⟨(R Z1290 u25 25),Z4113,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u70 Z1941 70),Z2759⟩,⟨⟨(R u70 Z661 70),Z3917,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1423,(R Z2169 u122 122),(R u128 Z2896 128)⟩,⟨⟨Z873,Z3985,Z873,Z873⟩,Z1566,Z2335,Z3319⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3614,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4065,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1804,Z2653⟩,⟨⟨Z526,Z3826,Z526,Z526⟩,⟨Z1353,Z4129,Z1353,Z1353⟩,(R u7 Z1977 7),(R Z2805 u114 114)⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),Z2228,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z919,(R Z4001 u114 114),Z919,Z919⟩,Z1598,Z2379,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3436,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z4021,Z954,Z954⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3670,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2683⟩,⟨⟨Z580,Z3880,Z580,Z580⟩,⟨Z1387,(R Z4149 u114 114),Z1387,Z1387⟩,Z2033,Z2840⟩,⟨⟨Z752,Z3956,Z752,Z752⟩,Z1518,Z2261,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z993,Z4037,Z993,Z993⟩,(R Z1743 u114 114),(R Z2460 u64 64)⟩,⟨⟨Z450,Z3742,Z450,Z450⟩,⟨Z1176,Z4101,Z1176,Z1176⟩,(R Z1904 u69 69),Z2736⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1411,Z4165,Z1411,Z1411⟩,(R u121 (R u105 Z2107 105) 121),Z2869⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3973,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1543,(R (R Z2301 u41 41) u61 61),(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3572,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,Z1774,Z2639⟩,⟨⟨Z490,Z3789,Z490,Z490⟩,⟨Z1312,Z4117,Z1312,Z1312⟩,(R u70 Z1949 70),Z2766⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,(R Z2192 u41 41),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z896 u114 114),Z3989,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1573,Z2343,Z3327⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3618,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4069,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1824,Z2657⟩,⟨⟨Z537,Z3830,Z537,Z537⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4133 u114 114),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2809⟩,⟨⟨(R u71 Z717 71),Z3938,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1484,Z2232,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z926,Z4005,Z926,Z926⟩,(R Z1609 u64 64),Z2387,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3443,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z961,(R Z4025 u114 114),Z961,Z961⟩,(R u105 (R u65 Z1681 65) 105),Z2431⟩,⟨⟨(R u1 Z379 1),Z3708,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4089,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1869,Z2693⟩,⟨⟨Z593,Z3884,Z593,Z593⟩,⟨Z1392,Z4153,Z1392,Z1392⟩,Z2048,Z2846⟩,⟨⟨Z766,Z3960,Z766,Z766⟩,Z1526,Z2265,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨Z1002,(R Z4041 u114 114),Z1002,Z1002⟩,Z1748,(R u58 Z2559 58)⟩,⟨⟨Z463,Z3760,Z463,Z463⟩,⟨Z1186,Z4105,Z1186,Z1186⟩,(R u6 Z1914 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3909,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R Z2139 u41 41),(R Z2881 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3977,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1550,(R u105 Z2315 105),(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3578,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,Z1780,(R Z2645 u123 123)⟩,⟨⟨Z501,Z3803,Z501,Z501⟩,⟨(R (R Z1320 u89 89) u122 122),Z4121,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1958,Z2783⟩,⟨⟨(R u70 Z679 70),(R Z3925 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2196 u41 41) u59 59),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z902,Z3993,Z902,Z902⟩,Z1579,Z2363,Z3335⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3632,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),Z4073,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1830,Z2661⟩,⟨⟨Z551,Z3858,Z551,Z551⟩,⟨Z1375,Z4137,Z1375,Z1375⟩,(R u71 Z2000 71),Z2813⟩,⟨⟨(R u71 Z726 71),Z3944,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1494,Z2238,Z3178⟩,⟨⟨Z933,Z4009,Z933,Z933⟩,(R Z1613 u64 64),Z2392,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
