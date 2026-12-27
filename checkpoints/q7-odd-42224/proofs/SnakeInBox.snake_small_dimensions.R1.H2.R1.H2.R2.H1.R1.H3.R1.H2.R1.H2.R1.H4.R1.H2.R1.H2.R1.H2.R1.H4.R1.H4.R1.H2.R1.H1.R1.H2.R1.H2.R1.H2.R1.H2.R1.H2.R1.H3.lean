import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2478545 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 130304007577771) (lf 6913024035) (lf 10201382936)) (node (lf 1433735) (lf 139100906021037) (lf 16040935630) (lf 13423370312)) (node (lf 7969822190145161576596) (lf 128106595131529) (lf 3178785) (lf 7969822190145161576596)) (node (lf 11476967587) (lf 1777753) (lf 3506535) (lf 11476967587))) (node (node (lf 2483200005) (lf 12819243183) (lf 13208337187768711561254) (lf 94569274638376)) (node (lf 1204243) (lf 8523341855) (lf 8523833403) (lf 138551887888456)) (node (lf 51129505521677) (lf 7315497029) (lf 3408183) (lf 51129505521677)) (node (lf 125905424130211) (lf 15101272217) (lf 3441021) (lf 125905424130211))) (node (node (lf 1630343) (lf 106114751766697) (lf 128108407095464) (lf 13087637548)) (node (lf 83418980732527781374738436) (lf 1614019) (lf 1040449) (lf 14227914836)) (node (lf 10805829783) (lf 1827023) (lf 3539273) (lf 10805829783)) (node (lf 95668720124038) (lf 139103322218715) (lf 12482723847) (lf 95668720124038))) (node (node (lf 6198790635083801870468) (lf 12953526425) (lf 68726792429613) (lf 123157785346106)) (node (lf 253975) (lf 125908377182341) (lf 3383707) (lf 253975)) (node (lf 106113677910173) (lf 12544200349672429731908) (lf 3539287) (lf 106113677910173)) (node (lf 8560118009301034123400) (lf 6376087583) (lf 16912539772) (lf 8560118009301034123400)))) (node (node (node (lf 1597573) (lf 130303739076749) (lf 13134550210374361710628) (lf 94568469331996)) (node (lf 927837191354318982) (lf 139101174472861) (lf 7449976881) (lf 15033983072)) (node (lf 1269787) (lf 8560262138234951729288) (lf 3457321) (lf 1269787)) (node (lf 2751766563) (lf 6510288969) (lf 3375473) (lf 2751766563))) (node (node (lf 13221568645) (lf 16040452263) (lf 57731273498697) (lf 13087604776)) (node (lf 10403094675) (lf 105565935485086) (lf 139104127525053) (lf 15033172047)) (node (lf 86322065875085) (lf 14832738501) (lf 3391803) (lf 86322065875085)) (node (lf 125905424130181) (lf 14832853147) (lf 3441023) (lf 125905424130181))) (node (node (lf 22541666230281) (lf 797232803100295312) (lf 109412288176133265261609002) (lf 123156845821996)) (node (lf 117108257235077) (lf 55530505183301) (lf 3162371) (lf 15033221216)) (node (lf 14966579351) (lf 6510223433) (lf 3342667) (lf 14966579351)) (node (lf 26940786647049) (lf 139103322218709) (lf 1597575) (lf 26940786647049))) (node (node (lf 42334217707533) (lf 1414197357364863002) (lf 139104127639725) (lf 12483280954)) (node (lf 1253401) (lf 8412670172895966150788) (lf 3211535) (lf 1253401)) (node (lf 106113677893785) (lf 121510599237829) (lf 3490145) (lf 106113677893785)) (node (lf 58827831877675) (lf 1843297) (lf 92369177608216) (lf 58827831877675)))) (node (node (node (lf 1597587) (lf 8707709974640019669132) (lf 130307497435301) (lf 109961632350236)) (node (lf 5435957257) (lf 4362592315) (lf 811091) (lf 1032259)) (node (lf 102815008792731) (lf 1794253) (lf 3457325) (lf 102815008792731)) (node (lf 2751766533) (lf 48933972287513) (lf 3391859) (lf 2751766533))) (node (node (lf 1105927) (lf 3288719401) (lf 57731273269289) (lf 116559507521576)) (node (lf 5704425491) (lf 869299194305118384) (lf 139104060407996) (lf 835663)) (node (lf 8117414157133615939724) (lf 14832738445) (lf 3350935) (lf 8117414157133615939724)) (node (lf 1026915284316102788) (lf 51133398294557) (lf 10200743943) (lf 1026915284316102788))) (node (node (lf 79790579942186610048679940) (lf 20669825044) (lf 7315742821) (lf 11543756844)) (node (lf 954846693886673028) (lf 55531042021381) (lf 3293443) (lf 138553766936676)) (node (lf 35736342749209) (lf 941365585509941392) (lf 3473749) (lf 35736342749209)) (node (lf 10920940892388331913224) (lf 139103053717709) (lf 14227767303) (lf 10920940892388331913224))) (node (node (lf 112711552966797) (lf 104466222637210) (lf 139104127393965) (lf 12885549120)) (node (lf 10330573011789929414664) (lf 1646665) (lf 3358995) (lf 10330573011789929414664)) (node (lf 106113677861009) (lf 120960776315028) (lf 3424613) (lf 106113677861009)) (node (lf 129204227498147) (lf 106389051217826615441096736) (lf 10201096216) (lf 129204227498147)))) (node (node (node (lf 872488965) (lf 4228243495) (lf 129757741613220) (lf 125354795368476)) (node (lf 14026940553) (lf 4228341807) (lf 1777849) (lf 116561655005256)) (node (lf 981871590655615122) (lf 1794243) (lf 3473717) (lf 981871590655615122)) (node (lf 6778363941) (lf 14564368585) (lf 3449251) (lf 6778363941))) (node (node (lf 581639) (lf 3288670225) (lf 7047028777) (lf 138549740404776)) (node (lf 1677893637) (lf 565315) (lf 14093884496544365527102) (lf 1032271)) (node (lf 4228112407) (lf 778319) (lf 3375433) (lf 4228112407)) (node (lf 6912532515) (lf 53332555767837) (lf 11274616839) (lf 6912532515))) (node (node (lf 92919001391241) (lf 20804255766) (lf 8389501029) (lf 109963645616186)) (node (lf 2080579607) (lf 125908377215173) (lf 3482023) (lf 16912466044)) (node (lf 53328528777241) (lf 5704933395) (lf 3408215) (lf 53328528777241)) (node (lf 6789194545579406164104) (lf 1826911) (lf 15301927012) (lf 6789194545579406164104))) (node (node (lf 1302673) (lf 106115557187757) (lf 7449960551) (lf 125357211287616)) (node (lf 88520954912905) (lf 99135754527523827993837576) (lf 3473689) (lf 88520954912905)) (node (lf 1335331) (lf 1540282755513466950) (lf 3359079) (lf 1335331)) (node (lf 1417261) (lf 1013431976446263456) (lf 13892780056) (lf 1417261))))) (node (node (node (node (lf 1106053) (lf 130303739125925) (lf 1876069) (lf 138548666662936)) (node (lf 1433759) (lf 139100906021021) (lf 16040706222) (lf 1695939)) (node (lf 7969822186296669536392) (lf 128107132035209) (lf 3309863) (lf 7969822186296669536392)) (node (lf 11476983971) (lf 6510288981) (lf 3539303) (lf 11476983971))) (node (node (lf 78582687194285503361908741) (lf 11745452199) (lf 13208364209916567142438) (lf 102265856147496)) (node (lf 1543675923) (lf 96114251527134608856825886) (lf 8255266875) (lf 13422805064)) (node (lf 10478164982626875818004) (lf 14027432133) (lf 3473719) (lf 10478164982626875818004)) (node (lf 125905692565667) (lf 14564270233) (lf 3359103) (lf 125905692565667))) (node (node (lf 1122313) (lf 97318390276241) (lf 1925227) (lf 109962706092076)) (node (lf 117108257235091) (lf 1630403) (lf 1024097) (lf 138552693194836)) (node (lf 12819112095) (lf 1958095) (lf 3195211) (lf 12819112095)) (node (lf 1384489) (lf 139103053766869) (lf 12483354682) (lf 1384489))) (node (node (lf 7379382255801213173892) (lf 12416524441) (lf 59930162339885) (lf 125356808634426)) (node (lf 87421443301523) (lf 7822338331541218279556) (lf 3178761) (lf 87421443301523)) (node (lf 106113677910169) (lf 12544200349672429731860) (lf 3211615) (lf 106113677910169)) (node (lf 8560118009301034107016) (lf 8523603999) (lf 1032199) (lf 8560118009301034107016)))) (node (node (node (lf 1204359) (lf 6936768500368374268044) (lf 13134568226422339960868) (lf 102265050841116)) (node (lf 1140957193) (lf 139100905906333) (lf 909361) (lf 15302418532)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 3522857) (lf 32437673631771)) (node (lf 6778298403) (lf 6510288921) (lf 3457393) (lf 6778298403))) (node (node (lf 11074183301) (lf 16040583343) (lf 57731273498665) (lf 109962437656616)) (node (lf 84672462880915) (lf 105015844126878) (lf 16980476124) (lf 15034081376)) (node (lf 103914386186389) (lf 15906480325) (lf 3440955) (lf 103914386186389)) (node (lf 1026915284316102818) (lf 122060556427418) (lf 3473791) (lf 1026915284316102818))) (node (node (lf 40133852274697) (lf 20669825044) (lf 15906726059) (lf 125355869110316)) (node (lf 117108525670533) (lf 55531042054213) (lf 3195139) (lf 138553498501216)) (node (lf 14966841503) (lf 53331750363153) (lf 3375445) (lf 14966841503)) (node (lf 10920940892388331929636) (lf 123709890928797) (lf 13422878792) (lf 10920940892388331929636))) (node (node (lf 24740957888517) (lf 105015911211163) (lf 139104127590605) (lf 12885450816)) (node (lf 13745439023113) (lf 6912811079) (lf 3244303) (lf 13745439023113)) (node (lf 123705863938201) (lf 121510330671253) (lf 3514795) (lf 123705863938201)) (node (lf 10994736874783114616866) (lf 53332690051153) (lf 94568200896536) (lf 10994736874783114616866)))) (node (node (node (lf 1597603) (lf 1433647) (lf 129757943210180) (lf 13892812828)) (node (lf 9731940489) (lf 4362592303) (lf 203417839222866) (lf 1597566)) (node (lf 102814874558611) (lf 1925325) (lf 3375413) (lf 102814874558611)) (node (lf 6778331173) (lf 123709622493385) (lf 3473779) (lf 6778331173))) (node (node (lf 73735) (lf 35737416605737) (lf 7047258185) (lf 123156577386536)) (node (lf 15944596496389) (lf 869299194305118368) (lf 139104060407996) (lf 1695846)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 3547567) (lf 8117414157133615890572)) (node (lf 1368103) (lf 68725718605853) (lf 10201653272) (lf 1368103))) (node (node (lf 79791760533807327459983364) (lf 20669825044) (lf 7315742765) (lf 105565599039546)) (node (lf 954848893111279748) (lf 97926090784102505085681668) (lf 3326211) (lf 15301853284)) (node (lf 53328528793625) (lf 1008921229322190992) (lf 3490133) (lf 53328528793625)) (node (lf 101716168319113) (lf 121510330736797) (lf 14228185172) (lf 101716168319113))) (node (node (lf 918820095555379332) (lf 855787295844155546) (lf 1067481769849749676) (lf 13893107776)) (node (lf 10330573015638421454856) (lf 40136939708425) (lf 3178773) (lf 10330573015638421454856)) (node (lf 123705863905425) (lf 118761551593620) (lf 3457381) (lf 123705863905425)) (node (lf 129205167022243) (lf 123710025212065) (lf 13087473688) (lf 129205167022243)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 56631493189671) (lf 10469818396)) (node (lf 11879587985) (lf 4228341791) (lf 15638143161) (lf 123158724870216)) (node (lf 981886983952629915) (lf 1925339) (lf 3506485) (lf 981886983952629915)) (node (lf 55528357404677) (lf 14564368537) (lf 3187075) (lf 55528357404677))) (node (node (lf 1122439) (lf 97318524526761) (lf 15638241481) (lf 11275321384)) (node (lf 5704458261) (lf 581699) (lf 1040509) (lf 1695870)) (node (lf 6375596055) (lf 909391) (lf 3408201) (lf 6375596055)) (node (lf 6912598055) (lf 68725718556701) (lf 11275395112) (lf 6912598055))) (node (node (lf 110511187435657) (lf 20804059158) (lf 7315693645) (lf 12482895930)) (node (lf 204823) (lf 117111478853765) (lf 3514795) (lf 204823)) (node (lf 53328528744465) (lf 745555) (lf 3424599) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 6510338139) (lf 835591) (lf 8560118009301034123428))) (node (node (lf 1433745) (lf 106115557187741) (lf 8523735143) (lf 12885737536)) (node (lf 101715631349909) (lf 99135754527527676485877768) (lf 3490073) (lf 101715631349909)) (node (lf 2617548835) (lf 1540282755513466902) (lf 3408231) (lf 2617548835)) (node (lf 11068532859376786292772) (lf 1013430876934635680) (lf 116558433779736) (lf 11068532859376786292772))))) (node (node (node (node (lf 1204357) (lf 130304007577765) (lf 13134568226422340206660) (lf 10201579544)) (node (lf 1695903) (lf 106115557073053) (lf 909421) (lf 14228676692)) (node (lf 7969822190145161576584) (lf 8560262142083443769540) (lf 3375401) (lf 7969822190145161576584)) (node (lf 93469629776035) (lf 5973385289) (lf 3441003) (lf 93469629776035))) (node (node (lf 10000343173) (lf 12819226795) (lf 1908841) (lf 105564391079976)) (node (lf 10109185061857406386195) (lf 106115691405487) (lf 2072701) (lf 14227767375)) (node (lf 10478164982626875768844) (lf 14832771277) (lf 3522871) (lf 10478164982626875768844)) (node (lf 95119098552453) (lf 1794139) (lf 3383707) (lf 95119098552453))) (node (node (lf 40133852209157) (lf 106114751766673) (lf 7449976939) (lf 13892943916)) (node (lf 117108525670547) (lf 1613893) (lf 1024065) (lf 14228111444)) (node (lf 12819095707) (lf 1712209) (lf 3244363) (lf 12819095707)) (node (lf 22542605918217) (lf 139103053766813) (lf 12885426183) (lf 22542605918217))) (node (node (lf 7379454313395251101828) (lf 105565532782744) (lf 139104127639781) (lf 12483084346)) (node (lf 86871620378758) (lf 8412634141899923931268) (lf 3227913) (lf 86871620378758)) (node (lf 123705863954585) (lf 12544182333624451366932) (lf 3244383) (lf 123705863954585)) (node (lf 32438747504683) (lf 105785658228184424664121374) (lf 1106046) (lf 32438747504683)))) (node (node (node (lf 1335431) (lf 8707709976289488486564) (lf 130307766132933) (lf 105563585773596)) (node (lf 2214731785) (lf 1135012671898615964) (lf 13577299093589848621104) (lf 16912449603)) (node (lf 32437539397651) (lf 12175328519692063703106) (lf 3309867) (lf 32437539397651)) (node (lf 3020234789) (lf 5973286937) (lf 3482023) (lf 3020234789))) (node (node (lf 13221666949) (lf 8781505959783715651750) (lf 7047274569) (lf 11274936360)) (node (lf 1220629) (lf 1581121) (lf 16980476092) (lf 15301640271)) (node (lf 121506572230805) (lf 13758931085) (lf 3522875) (lf 121506572230805)) (node (lf 1026913085091496068) (lf 1810525) (lf 3506559) (lf 1026913085091496068))) (node (node (lf 40134926016521) (lf 2523172) (lf 130857723322538) (lf 11543560236)) (node (lf 702645114753925252) (lf 46734143692805) (lf 3227907) (lf 15033417824)) (node (lf 1318945) (lf 5436416017) (lf 3391829) (lf 1318945)) (node (lf 10920940888539839889416) (lf 139103322218701) (lf 1105999) (lf 10920940888539839889416))) (node (node (lf 42334217805837) (lf 855787295844155546) (lf 139104127590573) (lf 13087801408)) (node (lf 10330320810210796666888) (lf 98531217785703672605851654) (lf 3260687) (lf 10330320810210796666888)) (node (lf 106113677893777) (lf 120960776315076) (lf 3375461) (lf 106113677893777)) (node (lf 96218878664867) (lf 6510338141) (lf 102264782405656) (lf 96218878664867)))) (node (node (node (lf 873787397950718084) (lf 4228259887) (lf 129757943210148) (lf 116558702215196)) (node (lf 10805715081) (lf 4362592287) (lf 1908953) (lf 13422420040)) (node (lf 120409073885339) (lf 1794255) (lf 3391797) (lf 120409073885339)) (node (lf 55528088969221) (lf 15101272277) (lf 3539315) (lf 55528088969221))) (node (node (lf 188423) (lf 3288703017) (lf 7047258153) (lf 125355600674856)) (node (lf 1946361877) (lf 869299194036617376) (lf 8523735103) (lf 16912449615)) (node (lf 1302559) (lf 663631) (lf 3178821) (lf 1302559)) (node (lf 56628003282983) (lf 53332555767885) (lf 10469212167) (lf 56628003282983))) (node (node (lf 79791760605864921497911300) (lf 20669825044) (lf 68726792478821) (lf 12482797626)) (node (lf 1237015) (lf 117111747322053) (lf 3449251) (lf 16912449638)) (node (lf 18143888220177) (lf 696403) (lf 3539285) (lf 18143888220177)) (node (lf 128105521160357) (lf 139103053717661) (lf 15033171975) (lf 128105521160357))) (node (node (lf 9961593105864873607174) (lf 103366643761306) (lf 1135037413930401964) (lf 116561118134336)) (node (lf 10330573015638421438472) (lf 99135754527527676485877828) (lf 3375385) (lf 10330573015638421438472)) (node (lf 123708011454617) (lf 120960574849172) (lf 3506533) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 1013431976714764496) (lf 109961363914776) (lf 1053937981860438178)))) (node (node (node (lf 2483101701) (lf 11879702699) (lf 13208364209916567371846) (lf 138548935098396)) (node (lf 14027071633) (lf 8523341883) (lf 15571026104) (lf 125357748158536)) (node (lf 1286173) (lf 1053962173398220994) (lf 3522869) (lf 1286173)) (node (lf 6778298373) (lf 15101272265) (lf 3219847) (lf 6778298373))) (node (node (lf 1237127) (lf 106114751783085) (lf 15638241449) (lf 102266124582956)) (node (lf 5704491029) (lf 680003) (lf 8523849825) (lf 123159530176596)) (node (lf 6375858207) (lf 1712335) (lf 3457353) (lf 6375858207)) (node (lf 88859811084653856798556166) (lf 68725718491165) (lf 11543085063) (lf 88859811084653856798556166))) (node (node (lf 110512261177481) (lf 106115288604825) (lf 7315693613) (lf 13893058618)) (node (lf 2080563219) (lf 125907571875973) (lf 3522821) (lf 2080563219)) (node (lf 53330676293657) (lf 679955) (lf 3473751) (lf 53330676293657)) (node (lf 8560081976655523119240) (lf 6510338079) (lf 1106022) (lf 8560081976655523119240))) (node (node (lf 1695889) (lf 139101174472891) (lf 7449927727) (lf 138551351017536)) (node (lf 101715094446217) (lf 128107132035269) (lf 3522841) (lf 101715094446217)) (node (lf 2886000675) (lf 1540279456575832086) (lf 3424615) (lf 2886000675)) (node (lf 11068532859376786243596) (lf 6913040483) (lf 123155503644696) (lf 11068532859376786243596))))) (node (node (node (node (lf 1335429) (lf 130304812884133) (lf 13134568226422340206628) (lf 92369446043676)) (node (lf 1695919) (lf 139101174472877) (lf 7449976913) (lf 15033172035)) (node (lf 7969822190145161560200) (lf 7969930299079227113608) (lf 3408169) (lf 7969822190145161560200)) (node (lf 1351717) (lf 5973385241) (lf 3285391) (lf 1351717))) (node (node (lf 11074084997) (lf 12819226791) (lf 7047274597) (lf 11274838056)) (node (lf 10134659219) (lf 106115691405471) (lf 1711436586065690716) (lf 14228774996)) (node (lf 88521223397525) (lf 15906513101) (lf 3359035) (lf 88521223397525)) (node (lf 125905692598437) (lf 6376104027) (lf 3408255) (lf 125905692598437))) (node (node (lf 40134925950981) (lf 106114751733905) (lf 7315742763) (lf 116559775957036)) (node (lf 117108525703317) (lf 46734412161093) (lf 794689) (lf 125359358771296)) (node (lf 12819095703) (lf 5436448841) (lf 3293515) (lf 12819095703)) (node (lf 26940786663433) (lf 123709890928845) (lf 12886007872) (lf 26940786663433))) (node (node (lf 24740957921293) (lf 1414197357364863018) (lf 130307900350637) (lf 138550948364346)) (node (lf 86871553228934) (lf 8412670170696942895236) (lf 3162383) (lf 86871553228934)) (node (lf 123708011454623) (lf 12544200348022960848916) (lf 3318163) (lf 123708011454623)) (node (lf 32438613270563) (lf 122610177917086) (lf 85772107743256) (lf 32438613270563)))) (node (node (node (lf 1335443) (lf 8707709976289488486540) (lf 128108474179749) (lf 13087506460)) (node (lf 3288473609) (lf 1564735) (lf 1007715) (lf 16913031292)) (node (lf 50031738724379) (lf 1695949) (lf 3440941) (lf 50031738724379)) (node (lf 55528357437477) (lf 53332287332377) (lf 3359091) (lf 55528357437477))) (node (node (lf 13221798021) (lf 1450033) (lf 7047274537) (lf 13892911144)) (node (lf 1677893651) (lf 7121298999747529801888) (lf 16980345020) (lf 15302516836)) (node (lf 121506572230797) (lf 15906611405) (lf 3277119) (lf 121506572230797)) (node (lf 1026915284114751620) (lf 53332555817045) (lf 3539327) (lf 1026915284114751620))) (node (node (lf 40134926082057) (lf 2523156) (lf 1941613) (lf 138550008840236)) (node (lf 954848893111279762) (lf 55530236715013) (lf 3252619) (lf 15301656676)) (node (lf 18144022470681) (lf 123709085524113) (lf 3424597) (lf 18144022470681)) (node (lf 10920940892388331929608) (lf 139103322218653) (lf 1695879) (lf 10920940892388331929608))) (node (node (lf 95118293082253) (lf 104466222637226) (lf 130307497500845) (lf 109964048269376)) (node (lf 10330573015638421454868) (lf 113263053914246) (lf 3293455) (lf 10330573015638421454868)) (node (lf 123708011454621) (lf 990910679573102740) (lf 3391845) (lf 123708011454621)) (node (lf 102815948431523) (lf 53332690051105) (lf 105563317338136) (lf 102815948431523)))) (node (node (node (lf 1089541) (lf 3154468903) (lf 127558718357668) (lf 123155772080156)) (node (lf 11879456905) (lf 8523358271) (lf 1908921) (lf 13893173320)) (node (lf 120409073868947) (lf 1925327) (lf 3424565) (lf 120409073868947)) (node (lf 3020201989) (lf 123709622493337) (lf 3252619) (lf 3020201989))) (node (node (lf 319495) (lf 4362477609) (lf 57731139051561) (lf 11275124776)) (node (lf 46731190542357) (lf 869298094524989600) (lf 69827243532351) (lf 16913129596)) (node (lf 4228128799) (lf 647239) (lf 3227975) (lf 4228128799)) (node (lf 6912548903) (lf 68725987057749) (lf 10470088732) (lf 6912548903))) (node (node (lf 92919001325701) (lf 20804255782) (lf 59930565189677) (lf 13087752250)) (node (lf 1677910035) (lf 125907840344261) (lf 3457285) (lf 1032294)) (node (lf 35736342732825) (lf 6107603027) (lf 3359063) (lf 35736342732825)) (node (lf 128104984289417) (lf 139103053652125) (lf 15033491552) (lf 128104984289417))) (node (node (lf 1187975) (lf 104466155389082) (lf 1957999) (lf 123158187999296)) (node (lf 88520954929289) (lf 99135754491495030974873608) (lf 3408153) (lf 88520954929289)) (node (lf 123708011454609) (lf 6376022087) (lf 3539301) (lf 123708011454609)) (node (lf 1053944579064430763) (lf 1013431976714764448) (lf 10201194520) (lf 1053944579064430763)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 13208364209916567371814) (lf 10470015004)) (node (lf 7674638256168252833928) (lf 8523341871) (lf 8389615675) (lf 13422608456)) (node (lf 51129505521691) (lf 6241755205) (lf 3359031) (lf 51129505521691)) (node (lf 95119098552483) (lf 123709622395033) (lf 3416479) (lf 95119098552483))) (node (node (lf 1368199) (lf 106114751783081) (lf 15638012073) (lf 105564659515436)) (node (lf 5704425477) (lf 811075) (lf 1040481) (lf 125358553464916)) (node (lf 10805829787) (lf 1695943) (lf 3490121) (lf 10805829787)) (node (lf 96218610196643) (lf 123709890978005) (lf 11543830572) (lf 96218610196643))) (node (node (lf 110512261243017) (lf 12953526441) (lf 68726792429645) (lf 116560715481146)) (node (lf 188435) (lf 125908377247941) (lf 3547567) (lf 188435)) (node (lf 87046201075363972919820304) (lf 1744981) (lf 3490135) (lf 87046201075363972919820304)) (node (lf 8560118005452542083208) (lf 8523604059) (lf 16912449543) (lf 8560118005452542083208))) (node (node (lf 1302663) (lf 103916399599773) (lf 69826438291503) (lf 12885934144)) (node (lf 7969714099905612644488) (lf 119310502109321) (lf 3490077) (lf 7969714099905612644488)) (node (lf 11208532131) (lf 1540282755513368598) (lf 3457383) (lf 11208532131)) (node (lf 103915728511147) (lf 7181492323) (lf 125354526933016) (lf 103915728511147))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a122b5c5b70b09159e2ec857e8abf17942b545378b76159a298c5bf0abd0c762e585368307173c18e403f807e060a177c33f05dd0aee2e7853080730cdc15d8038863b172418e401380260c72004c00906390046008831c802b1a2400a45918d1e00522c6c5f30029162e33680148b0b183c00a457f8d1600522b5c6930029159e31480148abf190400a45378d020052298c68300290c6618c801485830b0400a44d38a62134a186c567061901d62b380748003159c00045338b2e14da27fc59d09fd132e2ce84ca804714cc011450b8a66142a26ec59f09b914a62cf85288a8f15ac2af453f8ad614fa268c58d09a114f62c6858a89e316342bf44ef8b1a14f2052c5a50149124e2c9849289d7165424944dd8b22124a224c58508910c362a3830c814b13c4052407589de01d226bc4eb00e9008e26e802289a3135c011400189a20002269c4d300011be6163878285d31ccc1744231846e08c206bc03501ad120603c876e87cb0afc3c0405588561be2019c03300a90dee1c3837a82d30f5c0b442c385861d0a1a8c2610e4506f61308738806f00dc0de42ed86720f92169c2b905a5014e019805280a300cc028403980720bb2171c2c105c5019601d806480c300ec03040638076018a111c33d06a1039e01e80e681cb00f407241838446060a0e0c03f03810b9616082e485cf0b04173434386861202241c34309050f9e1a083e685df0b0c17740f9807603e21d4c12d0751170e23d852d87fa107a1bdc35501b60dea265c4cb000108360f8820c8a4f14cc29641438b4a149a04dc09b0285138e2d284e28b3707bc1374331865e0cc410745018cba170a1f1c3e307be1c62273c07509ce166c28047a780f601e415547a581761812276c341067a0fe2151c1b708f6108a118c23104720a8c27680748f47064c32547a184a214240e5479f86aa0d8a3cec199031a18d2395c2470e551e6e1aa837c8b87170c0444799835210523cbc19f03de082a3cac35b07b60de2264c59b09920002272c59709c91e4e12082b081f3025401280f900c51e46127858f8b1e0d8a3c7c2eb05f51e3616586d28a93152418640ed849e1454076477587fa10ac3b68775080d1e2e28a824e8f13097c24e478786aa0e1416583650e6210123c2c3a3087e017c1844783885a0b343c08421083a06e423c86ea8f030ffc20086ea8eff0e7424e40d781b2035c267472f832609422b9c2cb0ae5142639785088efb064c3694779887a1de23bdc0db04b11de622c86d284db04441364777887a105a27ec245047a022226fc4df09f913a627480748e130bac372c3fd0839138627080db0dc9136626c8508843b08740fb45458a8a0c322a6c7090a991dd62b785068ae70ff420243ef87de03ba219c2cb0866102a28bc6510332109420483fd0dad13ee1658728866702ec1b24169851205a42588333026513562b584fa82e7145c28c84d509b216842b984a7091e101a0b2c16502e51dce21c834905f51dc6212840508160ff40cc864c8edf01ec12282ab05691db621581b70395161e0db84310399155e05d8254836316942ab41ab8356001c0d843a981520ea408c452f82e2091c12e82b489db13b42c3852e8ed710f40d481de89e7026c04440c180020304264859b09e51da60d482e1082d1d9e0c3824c8ecb03241b9476387fa101a3b0c35506f5024617c809105e91d7e05d824e8ebb1284133475b88121666378824c8a9f16642a7475784821d5a2a1c29d04b113fe2a1830c89b7136c27f4759853a19fa3abc19f03b11d560f78274854f0a94153423b847602223a9c283095d04ae137812b04ed1d46131843f0e451d3e1e784ae8e9b0f542c4c289095d07860f0817f03c515e62c485788e971d141b2474787361d1a3a4c58f06c91d1e06381028e8b163c129474380820bba3a0c287095d1cfe22783ad09551cee195832909550d4e1d0849c85af1cb4184830b05ae0d4a174c73b05d11cf628e82508e770c2c18482d506a51ce60ba83a102091cde20487358ae6136428c82528e670b04161830886cf0d541b342a7854e0222398c5730b1a15420a1c22102860222397c4d90a311cb619e833f061514462c685108e5708fc044456f8b3e15ba174c30b06120c8c174472986aa0d92287c5170b32143a393c46d09591c9616c84168e470e8c24e46858d0a0052390c2d908251c7e2e986a7011115c62cc85708caf195c2e180148e3b1bcc28245898b4a162238dc0ef0a3f147c2d284f48e3301d418684e90b3a150a38bc2c506e51c561e583708e1f0e54387471387aa12ba388c10901aa02aa387c3c906e115a62b585688afb16642be452589be1492386c43d0829168e2d285a28ab716a42cc855a8a3b137c28e470b81e2145628a87098b3e13da2c7c5530a3505ce0b9808889c7163c249405580ea0154273859b09c51c1e03780888e0b06341264703833209320c1c18303811c0616283648dff064c12646fd894e093c37385a08aa7136c2a946fb82e60e841fc46f987fa063c0db8407083e1bde2b686f58b4a15e2379c5a50a3d133e00080750996167427444cd8002133c26646f18a321bbe2c685728ddb167c2a646eb80020c3426685970a891ba61e484aa8dcf135428b46e58a3e0962371c59f0a291b8632c86630cbe0b2c1b046df836e095a36ec1bb08fa107a36dc2d906d9) (ReplayFast.packedGroup 6 0x77a3e8c19908ba1ef23c9c2870f251f3e15882b3047e0582314c4290c5115c6165840887db15b42b881b10b420dfc1f684a68f9b1bdc20e47cb8986131433b444988f207a422447c98a8e15d239ac45d03321cd43de47c78332094a3e2c37306e20ca417247c3887e0e743c447c1858a1a12157c2af045a0582112c22503e91efe22c87bd87fa109c203441f87fa109c20f47bb8f760e1c1c586bc8f7717ec1c185fc80bb01740f147b980ca041223fc101004a041221bc391086e11fa3dbc6cd09761b2a3dac1db012e077a309c0bd016a17ea2dbc6130b6d13ce1d68790827f04fc2794227844a089c0c2476381520eaa29ac76304b513260c980af04a10c86147825885a70c84264853505a50506083814102051ece1e487b186e20db405682c50e6d05860b6816101111ebe0b782b68e170e1c06d80bb0e161d7a3d6c07b00c51e3e2b182ec8ec70714078474b88621ce606d838d05d61c6e38d837d0922096c38e84208e371584292825a8e13036c175879a8a67101429982f481bb06c437a84ef0dde0372372c57b0dda0d821eec1b70b0e0bcc21042cd858a0eb41b642c7859a0b1c1f240d381a6199c25d866887b70f741ed871888bf13c42a844558a0e1b8c126421b88b2064c3b140dd859610a41fe82eb0ae610243ca8091083a108422f8455033a062c10d80dc88ff0b2c23f46e1805200bc0ef4661885a1e3a32fc42708f61b922e1c4270b85196623d87088cab0b8c23583290965188e38d82588b23164420945c186aa0de22ddc2f5083a1bd429c45a5892210722c9c0c906e600a40814549832615222c8c02f05c503ae1e184ae81a703ac33084bf0cd1033e067800501a5147e0b68247056d0e9e05d83a6888b096c28f80f0874f0e3c3af412181b6164c12d40eb82420e9c3318445093a0e7432c80eb08521992222c4250e72111431e83a70cc619a433280eb087e188c23d85a4888b19743a08287079a0f042dd84ac81d7199433483a70cc6164432f83550e72170432a865b0cb20e1407582cb089e12b42558287075a18f4370846308890e9e2c8865f0e721d2c14482870cca182c31e80bd074e109421e8623046a1eae0c6873f836e1e821d3c1210b22197c3448659070a19941758355093a0e842f680db0ebe0df42a3851a82431ce412f86230f560a1c31e818d0512182c2c8865f04c217b41d385190a22146c2a984d50a261bcc05d85570e7e04823d5c7390b22197c13085ed04be188c1d3851b0aa602ec3d4c4af0f470eb42ab43a781760e9c397874b0cc5164639c83c90e8218f43d4825f0c4606343d185ed0e1e199405681b701b6095612a859104b51ea639c839507921d0424e84ab06da1c3c22782c5081a02b412786630a321bbc3b847a387920e540ba826107f61274255836d0e1e0c9c20682fd0d2503ae21483fd06aa0e1407582cb075a10143cfc73106c1071e28481c681d70e14175835507fa0b2c3c384050ada15d40d8853f06fa0de417a82f907b20d1407583f5074217b22ddc4690b751ce63cf865288ff02ec39c44458aa21bbc277854b0dea06c41fe82eb080a0de420e8091088a11fc1f1479f898219a23c1c2eb0e511e0621781b708f6096c38e841e8eeb0564077476f8a8e16023a5c4af095a0f043a54761879212ba3a5c65d08ca11ac2dd401f803a007c3a5448785960ff41c882eb0f0e1a142a585510dea13bc20e848705e91d0e371875e8e73064c39c84910e951ce60c987368e670f2c06383708e5306dc36f84230e3b13c42914693805a0b922a2c35b06ba1baa1f0c37d06fe0d74266854507c2135a06ec7190a8a0f7426680dd0ec1063e0c7823508ba1dd2347c4210b06149436f468b8e0a063428c84d90b0d15361b2854d01e11a2621d877e8d0b0e1c3944557870e1e7a14dc29b0532135a1acc35909b9036606c855682a7054c06c80f281eb012c07a455785360962174c6a705d1139e11a82370c7d0e9e1438557031a18f21abc1cb003a073a18fc363063e0d920a8c151027603ba15fc357074e0d8a0afc4e702bd0af615e82bf09c51a0631786808d0716ac278841c8d03002400980110a6d0ba600482e88ba719cc2e945b7801216da336c18d0f45195e0c681c68c8313c428c455b88da12ca2a4c3fd0856101a299c56f0a750fbe2bb8408876b05740ab8616875f156c1bc4049875e0ed42a4403981b6144c28d86f3036213543bd825b06fa03c414d8299036e013c02484d70a6600e21c7c0db06aa0e3c289851b036213542a983ee8c530ff421043ef86f60fbc1b1460f853a1dea2ddc0090b7517ce22784aa838f013c21c81d082430e1c06d812104b603c40e381fc82430e1c1aa80db06c6048407744d1859a1342298c0090a61173e05d85ce8baf0d641b145d38026004400485848a83142c2a045cf849e138627085128867117421944f989de13e2000c0010a1a07aa298c011002614c22e4c6f30dbd16fe36f871d039516ee00980110cad16de00980110ad50ba600982e88b67079426745a588ba01522cfc0f10a3e150a2cec417082a0cac171424980f209222cbc11304e1165612c8593849e1646371852086330c64138423d84f208f4122826d854e09b40444319822e0c62174c0110afd0b5e16b82e885870cfc16140158bae00522c6c5e10b21162e2d9858c8b0b171c2c5457f8ba6)) (q (ReplayFast.packedGroup 6 0x1a8c05685e505de1b341c5805d0cfe057431180ef052213d427b80d30de61b8c12d8251036606640c281ef0ca1017621f83990d76097c02e82d70086111407881b309ee076c37182410e061942090c6a300320e641b883d50db21c54090405180a20774351839905b20dca0eec05100321b5c17581dd030e07b436c81f104c61264126860506e61c5428d838d058a1b3429f81d283e31f8c09041ed87aa0dd420884aa83bb014400c81dd0db20f541b8849907361da430241dd83ba126412f87150f95077621e87690c0a04d61cd849c80a310f400c86d7015a031c06286050abe036c0d087250ed2105420b86a304be0cac1b582eb071a10b433f871b0366061402881ef0cd20276148859480a3112c23a84af050608740fb87ad03b9006630f80190d9a014430280b50f1607fa028c051026a00642f282ef0d760e6c131809d0fca1f12092c4c30db10276131843f00be041c16b809d0615014630f8019026a02b402886cd0dae092c289851b0a321bd426a86ef03fe18141cd81250cfe1e24212843f087a1a8c36982eb07fa1ef4242841c824b006426386cc811711a42564051830e02b409a81c30c3e006436685e505de1b5c35c85e30d22093c289851b0a321bd426a84db0a7e15a437781ed0da60ff40f881ff0c0a0e6c061826306da0eb43c286a3084e0d2417583890dba198417a841d00a20b2423c812507e2022c1ed41ff81b60e2c3ba41f180321b3409a80ad049e07b436985190dde0b141b586d707fa109c202844f08b212ac36c41ed8a3614fc36b843d082e1c9416286a305d60e240e9c349085a0bd209ac1d30a421b8c3f781d30a4613bc29086e3026a1b6436b863b01f60064366837303da0b14382824d0dfe19440c386d308d2105416c84250d460bac1c4834905e9074e09a86d90dae18ec07d80190d9a131c0e941ed86e60dc419483c30fb1074e0db825b01b6181412b828f0bca1aec33f8261093a074c328828705620acc0b184fc83a710940b2c1b7031a08d40abc455039504d600c812189861b3207dc39907361a8c076c60501c706dc3a540198032003c1ca861f0bca0bbc36b80e302421a8c0768605019a036c05a8373026a1f9c12781570a2619fc379825f04b606dc31d40ed872a187c35d80fb06e60dc438780ed0db2048c0b287e50c761fa4382840f081a19440f8844d030a08a424141658dae05943f2863a82cb144c37981b704b6131406a867f02ea0402091c2610fb503ee0bc83950dae1ae42f18691015a048c1b682c5026a098c13080fb0c7619fc1fd8345049e10c40db82eb0a26146c379853f0dbe096c17b81390526037c0a7c04d008e133a09ac6d705d60e5435c85e30d221274212843d081a18ec37481b70db204d412783b3077a144c28c86f30dea136436f825b0846108409c80df08fa11e438c83e504720d5a091c0ad0dae0bac1ca83ad07920dac36c8123093a04d6212843d0c7606dc12785130dce1bd42d084230842123c24284a682471b5c24b826304c2105c31d867f030e068c0db84310ca208cc3d04121872a0b6421d83730612033407e868881c7006400783950c3e1aec36980e3026a181406680db016a0dc41d680ed02421654127863b051e146c3e184db0cfe055c148812301a604240f98276826b04843a8863a81c7006400783950f8a038c066405980f20164073810481c70e543e280ad0dae1b4c351842905d60ff42f286bb049e144c28c86f50dde18a420e81b308ee038c0c38199030a19440f681f101da0db4172832302ca0fea076c3bf078e004a071c6bb0f62101c3d983bf078e113c36c8013089a11840f8865081530b3c0ce840880a305340748043011a0414073813509ae139402882cf003a102200cc3950c3e1b5c35c85e30d22157c05080e30da6074c00c86a30f8a10a405680c30c0a036c39c87e7071a093c0dd81b902aa053c28d84d709aa133402280f080331b5c1fe83950bca0bbc21f87c30cfe006405680a90186093c30285130a32036c0ab86f30dde1654076825b051e0a4402181b301a60c241388277058a109c3e884090ca2061c0ff81dc80331f0c33f843f05e2070c1ca86d70d720dc41d687e104c6181406d8157016a03b412787110b2a146c0dd829509b6049400c808b0065074e369863b02431b5c21583fd072a064c3d9824d0db2146437787be81c7074c2af82650cfe1b5c31d81b701c602b406181210c09038e36b863b036e0e541b9837105b20efc35184310e7218141308175020e040403280e301320f9c37d42658c76157c1ca8265012a1b5c0db825b0a421b8c3f687ef815a093a04ac0d501b61814061810106e6040c04a82d900c90996132860501861fb638787eb898a1b623f4c705049a19440c3846708291c4612785130a361bcc26d825b0e22048a132c2ad01d209920e9c3950c3e1794177843d0f1219fc3f182630c0a036c05a81570fce1a8c16c872503a60c223f3c38d0f1603ba3f2c43d09391f8e21e87e1872a12723efc0c50e291da6074843d0ed21b5c39286a3085a1f7639c81b30f691f6e262867e8fb31aec00980110abd0c660568594844b0ff42148406822f045c007800506360c641128274854b09c413a82a503e91f5e21682eb0b4b06c437a85a506f90176123805c8fab1194256470189221c0420b47d384f2034a3dac7b500c6) (q (ReplayFast.packedGroup 6 0x1c6c06f80e101aa1ae42f18691015e1b3402380b904a1011e21781b70a26146437986f509b21b7c21081cb039a08c42008239008e133414d40af870a10bc0db82eb0e36037c06a8349015e010c08180ad018e0942057c5870a820bea050c6d7013a18ec21781b7093a10ec3698193014215ec283841f0916072a050c09d0c761b8c37f409d8c0a02743a886a2813b02743028263002e1b1436b82f1015e1b4c0258187035206842af80a106a61b341c282eb0d72178c348824d018f144c28d81b10dea14fc3ca86f903a5030613183528097098c02540b9815a02f4080816b0c3d02be00b86c505961b5c21483fd013a181413186b90bc61a4424e83a10d9a02e436c80af0ca206643ad40b985960e141aa83b706c2152c06e8550813b181413180170d8a1b5c35c85e30d22109424a843f087a1a8c36982eb070a0ff404a82cb033206740c58651015e1b643bc85730f0e14cc2b6809d01620d3437a80e1099a1b7426b40af802e1b14165838506aa1b5c057828b0c3e02f43a4824e815f0b2c25684af089e0eb43cf85728153117c1b24095870a0bac1aa83fd08520b2c204856d0aea06c429f855306fa0be41b2809181aa010c056810280bb160c02bc50b039501462c782528097105c20a832b05c6001c017c0570ed600960f1821f038100661cd8094802f017431d802f00a21b4c00c80170dae1ae42f18691004a0e0424a849907320e6c1ca86a30c0a1b3417584290e72036c0d981bb0372077c021804b012213d40788153015e133a048c6f3036209641bf837d027a02e2025c34b02b60bec27c80f2804b017431d80510da6006400b85e505de1b5c04a860501b6024405680cb005a009430f80a30de606c412c804b0d4610fc184404b81b61ae42f1869105d610a41c68739037606e41bf837d027a0d6c1ae84cb0ac613a4176834b009607fc27c82fa8147144c12740918032017431d80950c0a036c02886d3002e1b5c35c85e30d220dcc1b882c505b600a435182eb08520e3439c81bb037202a412f867f014615b42ba86f3036214fc12c837d01220a5405cc35d099d028e36b80510da610a406d83fd080a116405140a98dae014436984290e7206e40d9838d01b6017431d802f07fa006400b86b90bc61a440ef81d9013a145c202824108b219fc051c6d907aa1c3c30f83b5016a1f9a04ec2eb0ada15d40d887d70a7e0df423c82f5068e151204ac0050192015c13185930282039a02ec0510da61b5c1fe8019036e10ac0c980fb00ba18140648373058a0b6c20486a30ada0bac37a862880bb1b5c07d81b700a21b4c00c80db01c6096c351852105b61b8c1b980ad0e5d00be00c802f00560dcc36b80510da6061c07d863b034a0572028c0190dae0b8402881a9005618ec07d837280a3006417086d7013a105c351843d092a18ec1b980c901d9006636b801900a218ec02e80950da603ec04e86a301c61814063873306e21b341ea8124813b10ec392409580a218ec00c86d7012a18141cd80c706e60b1421583fd03261d6a04ac6d700a218ec21583fd036e036c07d819304b61484371856f0e5e1024056871680bb1b5c028863b036e0d7c02e86d307fa10ac04a860501b6038c31d86d3030e178c34881ad02f2096c29086e30ade1cbc2648409080e02e416940958dae014431d805d0da610ac1fe8187036e006408e835f01d20e6c0638373058a10242b685770de6147428581cd0da618ec2f18691035a1cbc0bc825b0146006c060405d80ba1b5c028863b036e00640d1855f018a07b407d86d90fbe0dcc36682d90d460bac07184310712181438d812301290176028863b0bca0bbc36b805d013a181407180fb0d4610ec16c830506120264030409d80ba194436b80510c7606dc00c839b018e1ccc1b981ed0d9a0b6436c86a305d610c41c4871b0d16048c06a80430e8d01760d5805180320144369805d05e2077404e80a9030e0484089815d82ba1942089c19f04fe157c08985970156051c072415d8dae057412641218152061c04e801900a2017417881dd0c0a036c05680c50abe09440c0851302561bcc19040a9813a0064028805d05e2077430286d70da610a40df80c50abe1ce40bc81b3037606140f780a8813b0064028805d05e2077430280db0dae1b4c2148669024206fc05680c50abe027439c81790cfe06cc0dd825f0f6a075c3ab80a98ca2066405441d783ae03e403187a7056906fe00c805100ba0bc40ee86050dae1b4c21487c5092a12643ee41218032014402e82f103ba18140c381210abe03143e28499037e179435d828f052219fc3e78285035d04860c3801900a2017417881dd0c0a05e40cf8651037e0a3c09041dd8736031c3e241bf89c20932090c0510da61b5c02e82eb05e200642f286bb05220a6433f825f01521f141c0839b072a1f3c30286cd0512036c3e8845d0db2127c1f640a988520bac1fe86b90bc61a4405680c704a61814289851b0a32036c1c681b109aa1bbc07882250152012c22b846307c1017602886d300321b5c09080ad018a157c02e8187033e0944328815d8a321bbc3e8405d80320484063860501b6014436980c50abe1a8c056843f07321b5c1fe805d07961e2433f809d01a605743288199084e1ec20aec1ef04fe09d40c2826f022206fc154405d80320484063860501b6014436980c50abe) (ReplayFast.packedGroup 6 0x105420b832b08ea07cc0ab8275044e044415486b7001a027c36881a1087a10540238417065611d40f982750222097c39580170f5e12fc365409f8daa1adc023864f01371f442bb851d0e0501c613d851f054e1f3a037c1a10e19016e09c80ee80931afc05d85fe808f05141898125008e09fc0068007022a07bc0378071001e026c11e8797041e082c198844f064e061c1a180dd051e0a9c0b6809f026602b4068805b032207b407e86cf0092094207ec72f0a26146437986ef0dbe102c36082cb0d3d03760f7827f00de003411e820b02fe051410783270662011c003800f055e08b406e8161013e04cc07e80d081370514092827f001a07bc0378179035a074c04d81d7033e072410881110261075e09281790321074e3cb8190825f04bc369417984fe04540f7806f00e204942cd828f098a05e20a2c27f022a07bc03780130b360514107844d0442120a0a2c27f00de07bc13a8111039204940c8827f00de07bc006811503a601c40a2827f030e082c11e81930cf105160928185001a0454227827f00de07bc2cd828f024a011c038823d054e051425d86d2828b05b40a287bd037f12ec36b41458aee14742b685c9037e05120e9c4c5024906fe0df84bb0f4a1b120dfc261056d06ce28a80ee830b131425d867e824b09fc08a81ef00de01c40d9844f01261b440c287970c7209bc36a828f024a15220c2c27f022a07bc03780710366024c2278205030a18e40e4811104e904c61978130830b08bc368843503de064c0c285070ade152436a41b384fe07bc006806f041e08f41378221037e09d20c2c1cb03660612037c27f00de166a0e4c00d0f2e090c11d41a5841e082c2278187080d068e31c8191897618ea0bcc67b0cf2049407941458e5e1b3a094c2c3060d01c60d1821108ce05e2037c1ef001a045413f807100de004c1538275028a0aa4113822b04121132093c677022712fc33f409388e211a4009404783de003408a827f024e09bc13a839507360e6424c8495028a075c0238093022604a2049c00703c21e5c0498062808f068c023841502f311bc0094113834a04b434d86c70bfa1b2406d8112825b12fc00b412982f218ca093c1ef001a045413f81c90322004c2cd8275051e05141f381d303ae04a40ee820f030e11a43cb8129025a0b1400b81e307961c5409383f6825f130433c4129825e04a41b841d78442075a0f1c20f089e078c0f6c1ed086a10bc36741ed8c6a109c31b41e383c612fc31941e383c612f43db41e38da21b542058125824a1b7a0eec1ef04fe0034113820b03af08f4154412d86da04b41b941d385b2074a0e4c1ef001a045413f81ad0392068c11381d305be004c23382750422051438341d383460db420c83d308ce004a0e4c1ad03de001c13f87c503920db40968274839307bc13f800d000e0b941958329065a083c04d8221047a04c40dfc145055106b613f859a834b10d421c869c83230b541e9836c831312b419784ae82f312fc31d415d853a095a08ac27f022a1d520adc26106a5055e225826e82a70e6436d415183220624266413d87fa06dc215868e8227064c1fe81b704b61484291856f09b213c40898408824b14942bb4123877202f41aa83830f21045e005811682430ae437c411388620f72080c65505cd007e05f801e81f70ce41f140f3885e086a076c42d090d037613d826c8197109c32c40c7870a1c22023c467008d02be2148572813b191429840478346083200bc0170d8a011c05d80af0cfe031c31d809d002e1b1402386d7070e0944289838f03621b3438487c30d45031e04e80170d8a011c06d80c70dad03262178237039502be00b86c5008e036c04e86d7015e031e0db80b981760952057c047013a005c362838701b60d5436b86b901760944289851b0de606c426a825b06f61c2407780f102a206ec046801f006502863bd852509d5027602380170d8a1b5c04e80a101c6064c351843b0da5028635c863b014210fc21e878d0d45027602380170d8a02ec0c3838701b6179417786d70d72027405082c5082e1b4c16586a3015e11140218309073a0e9c36640af8d4618ec02380170d8a179417781b3015e010c38540af861212640ef40a181760e1c06d83550a9a0ccc00e854b0aaa1bcc0d884df0ef6096c1bd870901de06ec09e808d0065027602380170d8a02ec0c380db0dae06dc0c9825b0da6148420b86ed0f8101262e48512808f1b5c04e863b036e1814217804704c219fc11b8157013a18ec302804704c219fc24b8187032606343698651082a11b43f540478dae027431d842f036e181435c85e30d2202841c083a30d460bac38d80e101be0124023824c80931b5c1c0809d0c7610bc0db860507461a8c175871b01be03841d086cd002e1b1435c85e30d22064c0c481910da6133426980488143027431d8605002e1b1436b80a10d4602bc3be809d0c761b5c00b86c50c0a1a8c05781910bc61a441c2842f036e0bac38d80df031213342b284d301c203541aa86b900921b3405c80c70a26146c0d8855306f20afc1764049870a0bac21781b706aa032429c853b03621bd4376879508461be423c804906c103261a48187085e074c3b982c5009a072420c84d7089e11f424685790845031e36b80170d8a1a8c1c2809d0c7606dc175871b01aa181405c824e815f0e1421781b705d6)))) (q (q (ReplayFast.packedGroup 6 0x1ba40c2400f8056068400781d502820e5433f81f7018b12ec33e400f80560314007812a818b098c09a402b805616140628257015a061c12585190dde060433e828d034e19e43df867a830302b412b81870496144c379802b0b0a030c2f781810502194c307867e830300ac0d78275095610441b68395024d04ae33f85ef0056061c2c280cd030202b412885130de6036c3bd8543051e04ac32942758792049a138c1d909121db2137c4af095a06241e184650ba509b625d801684af095c0c2426b853a1382132c7d10dee032a12bc761024d08ee2f7824b0a2619ec06d823a84ab0c4418d8472830b061433e42438e6207d211ec3c906d908ee3798237836e096a012c029004908960cc82248467036c311413785e61e6a02dc13700b506ce05d875f070e036c0d942318a2606c41bd422f866e1702116c3d906f508ae0f3875c8453164420a41bb8016000c2c540d784ae09640dd81b901ad009e1cc843b004d01861cc843b0586009e16c8309060a026403080270e49089e05a824e843f1c74065421d88ca0ba210dc0e30c3508461b48412841f0e341c5869a841b1a6c07186c8841710b4217862a841306c41f0420588f610b420e41f7879207dc0394203887a0302059c28305021822011c0b30045067e214819e805f06a4017420188a60802011c2cf004502a61c280a88403128c22441d988560762072c32f01c903f61e480fc83ff1d0c2ac80c683ef10fc3bf41f5870a13ea0cdc46b0139008e035819b008a008c1f74025804a1b82099c355070a04ca0f9c38505d61e6c3b7842283df0f5c0f741f188e2174a0f0c1e10a3507be23584b283c70f5c1e285d283c3154c2ab417b88e212ca0a0c1df002d03260db80c8805f001c21e8263005d00de0bd803682070504073810283bf12fc260867683bb10ec3904057884618fc2738583031a015a0edc0b10bad07660db852c839306dc0ae4195832a072207ec3c301f9075e05e824e83a711b408041c985a2102206ec3c301b902a61aa82cb0152032a0e0c43d01961b1a0d6c0cb034b13c4249419f87fa0b2c3cf840883230bac308415182a209320b6c64f050a18720b0c2870e4d046e0048013023505161a282f4827f0b843b2412582e2058c042411b8022162a08cc0090022004c2b34101850212b2072c60701ca188207ec3d101f300440048013002903de35e83cf0c2903961e284690d01011e1c8804681bb0f442e940d1879201ca067c79d0cda1882049c40d095500fe01f8092815700fc09f4009807e0022008c03f0021022601f84fc802700fc0094087807e0a9a042c03f011101f61418712805b0db4016837080e70db41b8873b0d25018e28e875e80bf10d4203404f87aa0f0c1e885b6808f0b2c199403f82c21adc19e834102da1aac01f86a7072a051201fc16d0d56011c2fc803f0ce61aec14b85ce808f058435b86bb009e0cf41a082630742011c1a983f50d2e10f435983ad07920bac35786a70cbe0b2c1c283550dc9011e027843f0746017a01fc0470d76049403186af0bf200fc32e81610d6e013c12f86b30d76021c04282ab053a1e4c3bd86450a4201be2b787d080c700fc02781610d6e0c54042843d00de1e2407284ab095a1e64209828905760da408d80cf0155011e01f865d02c21adc027825f0d760c5c18780470f2611cc21e8789053a018c2fc85cf0d4e0e5406e4063809e097c21e80630d75011e01f8087010a0aaa01fc1610d6e013c12f86bb010a0c5c13e817f095e011c03985210dc615bc01f843d08da0a941d484bf0d560d4c38785f90ebe1a9a039c04702c21adc027825f04fa05fc35d8087062e03442b6803f087a11b40fa826f051e0642031c35301b900fe03e804f02c21adc12f830f02fe03f4080800500e609f401f844f0d660c5c3578473084e0ff43de82410f26061c0ed82b703b2069421f80f900c609ac07b80aa8203013c0b086b704be05fc07e804704fa00fc22786b3062a021418b82bb023209d4152820304021c9c0ed82b703b21abc21f849501f200a434b8373015e1a9a068c0470dea013c12f81610d6e09f435d810104de0a3c0688191897e1aac1a9877b0bf1034635986bb009e10f4068410182c21adc027825f04fa00fc0bf86b30d76021c18b81f50406080439381db01a31abc21f80cb0d2d011e0b086b7009e097c13e803f061e12bc0bf8315010a0c5c0078007008e034408c827503de11cc21e84170f12077c1b482ff020100fe0b0804f062a021c04281c1007e003c023811904e905fe13e84ac82f310b4175838d01b616920b0c4bb0d75013e027862e82670bac1bc4131836e170a027c6bb02c219cc02785f9024b04cc06e404f82f2013c355839d0249013e098804f0d2e0e641d386a682631acc06d8381026206dc35380bb088905e607486bb03860cfc03e833d0d66038c06d86970f020ff4357843b060a1cb416e806082db12fc35d4125824a1aca099c3a10265058626086ba82af0634125405380a6139426b414587920fd2099c17509d904c61cd83990bf204960718696822b15ec2b785488223064c0e6405f80be1cb2038c1930b321522023c047013e0a0c3a7800d002e03f403884bf0ced01c612f807081fb005c141874f01bb12fc35540d18342067c2394047808e09ec33e809f8982005a023c6b7008e027c36881a1087a) (q (ReplayFast.packedGroup 6 0x21e05680bd0c2e0a240b483c50faa03e2042c38506aa1284289851b0362138c2a9813306c2076c1ef82c68097061c0c68633087a012a036c6770baa1a1c07880d3095e12ac0da8289089e192430b80bd01021a6c0428033087a18cc0c68235028a094c03680670a2614640d8851103f607940f480fb0265021607880d3095e020434d84ab08ca11ac07c82890c2e128414e85cf0bfa0984019849d05d611ec216838101820f641d5810904d214ac37381d6810310ec1a88071838a17f2011c6cb0d9a130433b802301fa01c403f85fd0e82192407880d30baa1a1c354803302a61d3434d820f0c2e0a7406d82eb016a10b43bd82330e36167c290815503720114294810a80ff0e6c09a805a80e3008c07e86c700e218cc03f839b0ea201ca03fc4c10cee008c07e87410c9203c406985fd04d61c0a038c02301fa00cc2f98070804701fc01184ab08ca1b1c34d84c10cee022c3248265006501fe2608677011619241cc803300de1b1c0c78633087e1e22037c46503b9008e2608677011619243a686170baa1a1c354869b0066008c2fe805b00de18cc0c6814e80df130433b807f038201bc36340238d360bac22184c10cee175434386a9016a083410780db0c661f9c0aa807f0d8e066421483fd0e06165439c80230e6e144c14f81b90592082203fc465087a104c1b4878880df01bc2bd40778fa200ca03ac2eb0f361f240574053836e096c36f81390eda044410a808f00a501060db80db017100c6023804102c600c2001c003039d011e00181ae8087000c03a40418006049a01ec003024900ee00180aa8063000c04440278006021a00ac003010900361ec84b8801712fc2af4003801a000c005855f001a000c0058015001a000c0058027073a0e8418e858b007600340058003004e0e842c58077010201fc1ca871f073a0c741aa83810b9a00c405d801d008e159c019843d018e16742b081870e79009e006800300160344013800d0006002c12f8789087a03b40fb855f0976163201dc1290a6d009e006800b000600f401d80f3037a162c29b8027063a038c019402781e6000c006800b0a6e157c0138567008600ca013c003001a002c01e803b01e606f42c5808100fe01dc02085cd0062009c21d871f06120e1c1aa82c5003a0cca021c0430262113c08a412981c61772079c00d0016000c06840ed801a002c001857f007600f404f85c7037a1f0c3c481bb0b9610f401985d9017603b2068c5850982157a00ac4bf0029010e0db85c30af615bc2c18525010201fc03b815d0a0205fc07985e08073106c2714033813e19ec021864d0bba060c3648033074207c41438038808700e402180d10d8202f430d81830d92027c33d83cf0b11034602180ad0066060c3648397013e19ec0ba826102b606fc0838373060200a2021c1f903061b24019809f0cf605d40a086cf03320e840ad842500861b0412985190dde034436a846102e60b343b840d1879208f406882fd07f5010e01981830d92027c33d815b084a0e840a086cf033207e422e80370d3e1f0c31b8235002e094428985190de61364377853d03a21dc402182c5037a04a406a834503be09620a0c1410d8206fe01981830d920e5c04f867b02ea09840ad86890dae12ec09f86d5079208f410183fa8283027c33d803303061b240a0869f0876056a0a0c09f0cf600cc0c186c902b610941c2835503061b24019809f0cf605d41d081bf0c6e063411a82510a26146c28c81b10aa613643c8836503a20eb4179814107ed080e191809305c907c6130817505660adc0ad8241011209140a5814707f206f418180dc839f097413e81270566091c04341bf8066060c10186c8806700cc01cc1bf0da900ce01981830d92180401c86c1079203c433280170e1e036c14e83188073060c36481cf0f8618dc30080bb0d62176c1c38355003a155c1d680f10cca00e412741df896a12320e7c6d70d3e18041c880bb0d62176c00e8557075a03c433281c5853a173a045c287011506d6143855a835f0adc1598245010d060e25f86d6826b12ac206836c81e309f425740ef850212ba03ac25d024d016e1308134806f090c21940338dae130433d401d81b602ec2a585550de606c428e84df0ef6096c3cd825101e203bc02d82190a6a0074046803300ea0bac281803682e312842714145831a08d4129850f03f9049e15b82b102e2021a060c0c1097212441d7410b894209a43ae810b021a16ca06ec47f0f7100a63e28373000a00a2060c6830971004e0d7863e8013060c009800900220b041b64037838a00da02bc47d036a108a026c04d0472073a007c00f024e0f24255826f081a12a41b6400f824e003c33780c10c4a10e433f86e90cf611b423d81b705d6015a060c00f0cde19fc33d847b024e10b438783c9018202b42f782eb01b60e343eb87e7047a14e40a682c5028a0fea007c2d90e421c94232800f01ba0dba0eac63f09ce072e0c681ca835f11a40f840918a3a1494285825104b602440e6414f85d610c40db824d0a26146437986f509b21b7c12d84210b0e0a8414f80df0802053a0d5c3fd08561f342a4418181b60a742ca414187b21702081c3e9028100a60148102825712f400b402b8c7e139c32b400f8cfe03140078625015a061c11d802b0cf20e6c0ef86e9082208f2015c00f04ae100c0d582070282) (ReplayFast.packedGroup 6 0x106033801701b60604227809d0c960ff40358647070e01d43218041021a1e04310406b831e193c03380e900d502760a9818f0c9e005c0c0806702ee04a4078863d053a173c3238085013a190c067849c8303063c327815300ce056c0bf8647038a18f20bbc46503350276235809c8083054c12f86210326063c327806701d20104323806b80d60512067c15304be18840718067802e12fc32885eb01a2019c32381810c42130431f8261024a1274019842508f606dc067864b0876190c17581f3084604c606a858101ba04142a3809902ee04ca067c4250c4216f420183fd026211042c1857b05e21494285856f032a100c067805280cf17ac0c7864f00ce054a04ec465081a02741e1836c80cf06043108651097e03b40ad807f00cd063e25d8650830319440198181087a192c21f8643098218fc25f8125031e191c0d584bb0c9d06ae1fe80030c7a12841aa81ac831f034425d864f00e703b4039418184c602c409cc4bf0ca101ae2f5806b0c7e09f4144863d0c12194405a818080d7130432840678066192c22785490aee147437f864a805f01ac033802e826b04e409a82b4827304e415a418385d611ec25c85ad0b56151c2788379092208120bbc3d9004500462358465002105be0b7878e81e70494079810682eb0ff4214857082bf12fc369403d847e00f20adc0ed0955053609480fd05d104de07e84aa821b10fc048849c81b304340878176817f127c37e40b181a21272023c67509821b12013c279008e0ac409c8026810b049c36d4069816a056a028c0510cea1264007405180a211b431f8069010a17bc13180330c4a10bc0d5408580a201a423584650ba602c4337875f071e04a404240b1870e17143af801d0e16036c2898685036204da046c24f0a261bcc06c838f0ef606cc3858299011a057a042c51303620dec1c781b307b202440a6814080d3014423584650ba60e94236863f089e19ac2e280b1017a02fc05d860d0bde078c3a9826301a6189438284e7031a144c28c86f30a2207ec0fe81e703d213340bb806902ea0212028c0510c4a060c33a84ad006610bc0c780bd0c1a0a2c31f8705036e146426c81d48357139c3d5418f830619d4127851b0aa6125c0c741a586aa0e141b1418f89560eb420982c506cd060e007849b0305014621e82630bde01440078183842212aa028c675017612ac1d681e10ebd00be017805080a700bc029414f805e053a00ec02f003905de01786ea81af00bc06b4175805e0a6a0afc02f02bd05ce017830c82df00bc27f416b805e135a0b4c02f07c90486017812082cf0a740db85be823b020c12440cd823a03320adc235031a071c0ab4153813e18fa09ac1350029042e085813900450426257806d8252042403683e6828b03b42574057885e015a026c439009903de07680f680470fe4011414187ee008a09ec3fb004504e60bb8022826b059c01141298782008a093c3bf004504960ba802282230e7c011410b869e008a084c3f3004503f61e6802281f705ac01140f9879e008a079c397004503b61e4802281a30e8401140c9872a008a055c16f0045024e1c9802281230e74011402f80661ae425d802e80c71bfc32081d8805f00bc031869501220e342fb40918122024c00b815b0155024e04880630d2a00bc1c086b501260e143524093879208f404980728123018c34a802f0712008a031c0630ea218b4017838106760cdc0db80d1084a10ec21186ad0b06064c28580910192098433840d1802e0d44055c4c10ce1018e01783810d6a17dc03180ab093a005c2608671070e097c352862d00c203b435640ab86760cdc212843f087618b435683fd0356064c055844f0b061474374825101761a92031c02f0716008a017c0d10d4a03cc316802f0ea217dc04f86710f860e9c011402f81a21a9419c869501f21ab401785f7045e018c2b040f986760cdc19a83fd08520b2c2dd402f81a21a94079862d067208bc2b0851d087a00bc3b3859c81e70ce419d8337045e157427880f30d2a10c407c40f3867208bc2ae84f10ac21474079867101f61d7c2fb40fb86760cdc1a8842501f306dc21140f389821ae2068c6b90d6a034425f802281db0cec19b81ab027a113c14e817f01a5034619c833b072a0f2435c84c10ce203c432d84a1053a12e42d785250dbe18b43c4825f087a07da060c509009502ae19b833b083900c613c80308047008c25287b6811f064c020408984be0ada043c0bd07761e42042c6df006501b60a582b2807708fc01d40518456042a021c27d0085012e11a81ca8047008c26086cc8047008c36586cd0cee1af402580510bfa01b413e81c501a501b635e804b0cee01442fe80bb0baa1aa43dd801d0f510146363806d00a21a6c25782870512192430b8199017a1d140fa405180a21d04324406d84c20d5436383ad00da1924143803101a61284042869b0ea200cc31983fd034a04c2042c6c7075a01b43248261050e00c4069835505960e141b0854b02e201c61fe803280db0d540cc80510d360e140cf803280a31d44019818f0c65012e33b86bd00da0eb403880d302fe09f40e9818908ca192407c83c50c2e02f404085fd00961a6c21d835080971af41aa82f1070a012c0284081817a07840eb40718d7a01b433b80710d7a021c01983ad0baa1aa4040869b010a094c02581610c91))) (q (ReplayFast.packedGroup 6 0x100c01482f10032003400b403580520bc400c839b0016070c1368065006900a600c839b001609b4014803504c200fc35086d10876127201fc261073612740198425007e04b403f403f82ca036404584af03120f0c08c4035802e130433e800f025d00a6019800b002e03a41fe847b0f0200d400d40198016005c26080e90ba219d400c82f106a200cc21d847b00361afa00cc26d002e1b0c0058033036a1a64260867504c2070c25f82eb0162110402e8040801709b400b84c100161b0c33a863104c200cc3a88699097e034409281950d7e032c2bd856f0182048406c82b6801709b400b84c10736002c33e8625001e1d44006c4bf073601ca005c01704da0984006800b0c72033c09082b7097e0492005c261073605140c484af095a0f0c0378751032a006401480c300b200fc005406f80661a04059806f02c6026c31a400d84c2005c1cd800d093a036413e803301a611ec2508059053a02cc21d863507fa1f442b686f50b4605c432f8377097102ce1cd8065802e016e25f806480b309841cd80330ea206540148073015a1cd40af400d84c2005c136839b0c7200cc23d80cf0166128414e805b0ea2065408886a1005212fc06580c3024a15f402c85a9001a0232067c6390066016c3a8811104ca1a8203cc7510d410196130849d024a110409f80cf0186019408280e700f20524046406580ca01e404c813d0046049c1f340cf824a03cc1b88065024e01e404c83e7004503060ca80330fa21afa055c0c10049009e12f802680fb01f401240a781560092027c0fd02f5010e3bd8602804b187c25f861f0982183401980cf0c3a013c012861501ee03241b6849d06e205140ad80ad01b2103439a8618804b013c067861d0c3e1304306803308f60094303842f00860344092849d036e029c30c843b0c220644089c1f30262019a053c1b7083e044c08a404f808609840d04043804a181c0de861f0066045c0128607036e11ec260860d0bce12fc021861900c2010430a80a7031a02e2021c2f1004a181c0ba8139028a1852012c02504be0682012c1a10066009430c804f0c16010c013845d0c3e043430880cb0af615bc11240278242009a021c4bf0c3d009602181a10c3e12fc003c25f087a04340ca80c90eee167400380248087010c0d0c60d0982187a021c43d0b6a0ab412f861f0342034c24e84bf01a203242f380430c2906860d081a90ad6069c260860d0022045e25d861c802305fc13e811700210726118875e818f06c4063416182c218e20e3c16100650016002806500a5006e215801a833f00dc30141758856023c2d8801a812b05d42ba853f0ada06c416582eb012a0e141aa813301a20bd41f5819e838b0e9c2ff41c1895e06243ea81290ba505860b08602837b184410d85e682c3038c35040a186aa0282020c161008106e60dc8040835b07e412a408583f20212059c0b3008105ee0bd8040804f009c020411d83f20472018c0310081022e045804081df03bc020402b83f200aa01fc03f0081045e0fc811682df1204020416388d2010209dc28b008104861208040823711c4020410788da0102060c28500810236068802302820c94111404381760232001c0030085029e06d85e681470a443ac409d850e0274060804080a704140538106803706dc0ec81930b061474292850b0e5e006c029409d850e1c140204037806e17bc2608604806f06f404880c90bea17ec01b85ff038a0a2414385e70082184c04e84ab075a03f40d285550452147421e8253031a17a204ec0370bfe071413e85ed037a03242fd82890bce184c1438041012217d41c0846b08ca046c1d280a300660bac21683550b6206c437a837d01be04841b285550aa2153c28e84ef04a60bd40cb83470362050c1aa85b10be200cc1758133035a0df409d816f053a027201bc163031e058c0de80c9012217d42fd84af051206642f38613006d058e0de80c90bf602442fa82cb06aa0e041d683610226058a0dec033038212bc0e081c50bfe03e407681bd0bce022c02086130e69071625787d503790706144827d050e179c2f68041038212743028033084a0a7423d81c50e6a17fc0ca843b0bd21e0c2fa41c5815a184c076837083830a1c020827d0bda097c2f48033036e10bc02585050de6072430241bf8a421b8c0eb41bd825203f408d41118da210f431c410b8222042a0ddc129023106e6147829d0fa60ac20dac4390d31017611a818d00ce06dc02e41a7834e01020d7c0d1020a03740118303093906b61ff820083570a743ae419b84fa05120cac25f0fc901fe076807e831f1d0402041638aa21bbc0578032829301e40b1814901b90606227845d02030404020417781b608da0a9c2b3056e1e9c0a382210029013e30c804f0c3d04e6143809b0081044e227845d095a03661438040809f033c30e80d9006612841fe80cb0af615bc26e87d106aa010430a8287009d036612f8611025a0432067c4bb0c3d013e257808b009d02ce13c82870ccd0276250826904560362042c085013a010203bc6ef00ed027633a82890066026c35f84af03de12b41e2821c810b0104389808505120324007803d0cf102161448112807b026c0194003807a000a03ac4050de2093a035c093010900860eb80b28037006c01081cc80cf10bc1514041827200cc02080c90c8e024432181ff00cd) (q (ReplayFast.packedGroup 6 0x24c076800702b500460008033000a04b400a8017002609b42ef86030c721b0c0db8387003a036c05d87810172061c008403587b21d8a005c00b026d001e00680088007001c00140298082000a013c195000500963ea8002803701ac001401380c2000a008c701000500362328002801711ac00140058876000e096803d002e00342608011000609b436180350116004a001c00104da067c01e80170982004405d800b014e02ac002800f003610dc39785130362000c350804901220eb41168140800702ac001401b804a18e2007c1210111002e00b84bb000a067c005800f011e00ca007c0170982004401e801b004e18e40148129001d006e00b84c1002200f4013817f0c71002e069801b000a1bfc28985190dde016c00b84a1057a050c005401b800a006c1dd80bd08b202fa00dc017000a1304008819f016e1d7c28d855300861e8c025400b800a116c2288017094200f414e801b0356085c005404b807a005c260818f0021010e05b8639002a07d4350400d80020032005c17d00150036136819f001a00140c98033009605da006c01700860034021803d0346036407680eb005212c2021c017008613040084043802a000400b84c1007a09b4008804301b20512021c03d004e034c00b80050d4200cc14e821f008500f601e8004807f00fc001404b87fa1484291856f09b213c4138805e8093180c2ef8022808f089c2fa4029823600a2012c025095a0394257403b82521a02014c1630d01008604f8010802b097c0864005800a09b43684005825e001413e8663005200042ff803f02b202d41c58014800b00143318029000217fc02386bf071612bc02780b502b20056119829d002d001601480010bfe005412f80470d7e0e2c0108005035a0ab4007807d065e02d40ac81190466112c14782b3056200ec1394047805200040e24029800217fc00a825f0066043434e802903fe1afa014c0c900e5008e05d8022802b005431a8005000217fc0f68047005200fa023c6350bfe071435f8029009e12ba014c0290a3213640158032802b18d4002823500021e7400a80ed01e2198c019801703da059a00ac635009200cc0f6873e800b036401081630236046407586bf000a048c00a402b836e012a011c01d0aad008600084ab075a12b401086bf007e02042ff4021825a056a00ac4ad095e06240b18015023100660648020801f03c40074011830a003e09680330022011c06480ed001e19e421383fd06da0dc40ad82c5015a113c03a401180b219e402a8625002219bc00c80010bde02ec1c8802b06aa008a015c18d08aa00aa011c10709e612aa00cc67d025619f4008866f070a0d5404380550c4a00cc07185ef003210bc0db82eb0e36038406f80d500a21bb4371866b0b8a008c02985610aba142c278804d00ae05440b5402381a2008c046814101320eb407f80ad0349014601980550c4a19bc2bd82eb00ce005a008c0590cf210ec0c28051002212742f783a70121016e2a4803280ab015433c8059800217bc05d805900b602ec2e28017003a155c25d83ad01de19f202dc19904a201dc28c405980e2194c00b84a1053a028202ac103000217bc019826d0cfa014408681ff0cdd014e1ec8132804b04ec012404f87aa009201fc289004900761c3801c8057027c0154035831e011a018c0b5017602140124029816a055a010c12706e1006e0df815c802b0f14012400b84ce09a40f5810f0015004e076814c801b13043124001800200ca005c1730a19000e01280f9095d000600680d3000204b4001800b002e004c00a80f9004a02f400d8261024a036415b806d02de054c09081ae802b005c0058003000204b400680d300260054257813b004a02f400dc47b098202a433780630ea2189200ac0d104c2049406c81090281004e1fe87d10ada0d540b8400d800204b400b800b000613040c0800d002615dc28e80150ea6009405e87c6802b000c0cc800b01f2009405e8252802706643de400d81de0404094801304c200c2000c017097e005c00184c101a209b433e8261093a000401986390bbe100c074847b08820bc400d4001802e002c00184c104da19f400682610062034c25080d1093a1094092868d0bbe0484086803302de0adc15a81b90d420ff423d808d02da0b2c1ec814b017a12e400a87370b5e169c109819d0316149c2b78359035602bc2238000801b005c25d800c803303ec012400d8066005c260867d04c2034424e84250006002c0cc845d08f6015404a80790c71000e001812d01a1000e001800d025e005c26080c5002310ec0288722801b000c00b8261025a1c8c0868425006610ec31a84bb0da206dc002809d024a0acc15b8109044204740858014800b0364045804f037612ba001c017097604b4006800b002e1304001866b0b8a19bc09781c100a200cc24e842d08f610f4175862500ce053c3948583031a028c28e80210ca5000e006800b002e0494019800500060654069869d09420a741c2818307b202343d3852e800b0984092849d0882010400c802901ce014c002801100f6025c3d381348053020c0a3811d0269006609280dd020a01ec04b8135056e09f43d3400d8016005c260867d0da21a841308033085a11ec0968125093a065408882eb036e044a005c02905e200641cd800b0386005c260826d001a016c33e400d806a) (ReplayFast.packedGroup 4 0x108017000212fc00e80330012006c00784bf08f612ec008803f00d20ab401880030c6216e4313839103ae144c28d85190de6050c26a8007000a034c14e80d7005e065c02284d0800b002c13e80f1004a00ea001c033000a11ec00484bf0036003c25d8011004e0e0415680310006061c1258513018e036c00940098066006c25f847b0976004401f800b019203b40ad819b001a034c00484a1053a006401680cd071a00d40c14011800a071c00286390006009c0c3838101921b0c06d80bb0022144c128400f897e007400a8033097e02ac053800f0052001425d8160803b12ec0cf4015802a006e0198005097e17d400d801d0d3212ec350803f008e144c28c84d9003e082c015862a803f00cc0d886f3004e0e0406d85cf03920d543cd825b096e00e200ec033000a0324013820b02ca18aa00dc005005212ec3504015806611ec11381790a25004e01987d70d31004601987d70d41001e0aa80f4800b00cc0088029000a0d440968037007e02d4003818d046a10bc0094007806600440028029025a001c00a8017003600fc1a88037016a16e40eb83870366036c1aa80230e1607242e7801d0a26047c18f83b1003e12dc27180a502d1006e0198631085e0592009c73f0065001e008800b0036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 5 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h43 h56 h58 h64 h90 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1106,(R u57 Z2503 57),(R Z3955 u115 115)⟩,⟨(R u71 Z328 71),Z1535,(R (R (R Z2853 u115 115) u120 120) u127 127),Z4080⟩,⟨Z595,Z1860,Z3469,Z595⟩,⟨(R u65 Z843 65),Z2223,Z3791,(R u65 Z843 65)⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1163 71),(R Z2618 u59 59),Z3980⟩,⟨Z387,(R u27 Z1572 27),(R u57 Z3118 57),Z4112⟩,⟨Z667,(R u37 Z1911 37),Z3574,Z667⟩,⟨Z894,(R u124 Z2268 124),Z3876,Z894⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1219,(R (R Z2696 u115 115) u120 120),Z4004⟩,⟨Z462,(R u101 (R u65 Z1692 65) 101),(R u64 (R u56 Z3273 56) 64),(R Z4135 u115 115)⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1999 71) 101),Z3660,(R u71 Z736 71)⟩,⟨(R (R Z969 u91 91) u115 115),Z2358,Z3907,(R (R Z969 u91 91) u115 115)⟩⟩,⟨⟨Z188,(R u124 Z1439 124),Z2771,Z4058⟩,⟨(R u43 (R u27 Z512 27) 43),Z1758,Z3341,(R u43 (R u27 Z512 27) 43)⟩,⟨Z787,(R Z2138 u58 58),Z3724,Z787⟩,⟨Z1021,(R u43 Z2395 43),Z3936,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1121,(R Z2565 u58 58),Z3961⟩,⟨(R u71 (R Z333 u69 69) 71),Z1542,(R u56 Z2863 56),Z4090⟩,⟨Z599,Z1868,Z3512,Z599⟩,⟨(R u26 Z866 26),(R u43 Z2228 43),Z3826,(R u26 Z866 26)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1174 71),Z2650,Z3986⟩,⟨(R u65 Z418 65),(R (R Z1604 u91 91) u127 127),Z3204,Z4118⟩,⟨Z683,(R u101 Z1936 101),Z3591,Z683⟩,⟨Z906,(R u101 Z2311 101),Z3883,Z906⟩⟩,⟨⟨Z158,(R Z1231 u120 120),Z2722,Z4010⟩,⟨Z481,Z1724,Z3317,(R Z4148 u115 115)⟩,⟨(R u71 Z749 71),(R u56 Z2028 56),Z3670,(R u71 Z749 71)⟩,⟨Z982,Z2367,Z3914,Z982⟩⟩,⟨⟨Z263,(R (R Z1470 u25 25) u30 30),Z2788,(R Z4064 u127 127)⟩,⟨Z546,Z1763,Z3384,Z546⟩,⟨Z796,Z2154,Z3762,Z796⟩,⟨Z1032,Z2435,Z3940,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1127,Z2586,Z3968⟩,⟨(R u7 Z341 7),(R u27 Z1554 27),(R u57 Z2926 57),(R Z4101 u127 127)⟩,⟨Z628,(R u101 Z1891 101),Z3531,Z628⟩,⟨(R u26 Z878 26),Z2238,Z3835,(R u26 Z878 26)⟩⟩,⟨⟨Z88,(R u56 Z1189 56),Z2657,Z3990⟩,⟨(R u26 Z450 26),(R Z1654 u128 128),(R (R Z3208 u125 125) u128 128),(R Z4122 u115 115)⟩,⟨Z702,(R u101 Z1940 101),Z3613,Z702⟩,⟨(R Z916 u90 90),Z2336,Z3895,(R Z916 u90 90)⟩⟩,⟨⟨Z162,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u56 Z2754 56),(R Z4016 u127 127)⟩,⟨(R Z490 u90 90),Z1732,Z3325,Z4156⟩,⟨Z764,(R Z2060 u120 120),Z3712,Z764⟩,⟨(R Z996 u28 28),Z2372,Z3921,(R Z996 u28 28)⟩⟩,⟨⟨Z293,(R (R Z1496 u89 89) u125 125),Z2799,Z4068⟩,⟨(R Z570 u28 28),Z1818,Z3401,(R Z570 u28 28)⟩,⟨Z801,(R (R Z2166 u105 105) u122 122),Z3778,Z801⟩,⟨Z1056,Z2457,Z3946,Z1056⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1146 7),(R (R Z2592 u113 113) u122 122),Z3974⟩,⟨(R u71 Z367 71),(R u27 Z1564 27),(R u124 (R u123 Z3088 123) 124),Z4105⟩,⟨(R Z647 u69 69),(R u101 Z1898 101),Z3568,(R Z647 u69 69)⟩,⟨(R u26 Z882 26),(R u124 Z2263 124),Z3861,(R u26 Z882 26)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z1201 56),(R u56 Z2666 56),Z3997⟩,⟨(R u26 Z454 26),(R u37 (R u1 Z1666 1) 37),(R Z3237 u59 59),(R Z4130 u127 127)⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1973 7) 37),Z3652,(R u7 Z722 7)⟩,⟨(R u27 Z932 27),Z2342,Z3899,(R u27 Z932 27)⟩⟩,⟨⟨Z184,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R u56 Z2764 56),Z4053⟩,⟨(R u27 Z499 27),Z1752,Z3335,(R Z4167 u127 127)⟩,⟨Z771,(R u57 Z2074 57),Z3718,Z771⟩,⟨Z1017,Z2382,Z3928,Z1017⟩⟩,⟨⟨(R u71 Z320 71),Z1528,(R u56 Z2807 56),Z4073⟩,⟨Z583,Z1842,Z3436,Z583⟩,⟨Z811,(R (R u43 Z2191 43) u59 59),Z3784,Z811⟩,⟨Z1076,(R Z2486 u128 128),Z3950,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1109,Z2541,Z3958⟩,⟨(R u71 Z330 71),Z1536,(R (R (R Z2857 u115 115) u120 120) u127 127),Z4084⟩,⟨Z596,Z1863,Z3505,Z596⟩,⟨(R u65 Z849 65),(R u43 Z2224 43),Z3792,(R u65 Z849 65)⟩⟩,⟨⟨Z61,(R u71 Z1167 71),(R Z2619 u59 59),Z3983⟩,⟨(R u1 Z389 1),Z1577,(R u57 Z3123 57),(R Z4113 u127 127)⟩,⟨(R Z675 u30 30),(R u101 Z1932 101),Z3577,(R Z675 u30 30)⟩,⟨Z897,(R u124 Z2269 124),Z3880,Z897⟩⟩,⟨⟨Z141,Z1220,Z2700,Z4005⟩,⟨Z470,(R u101 (R u65 Z1698 65) 101),(R u64 (R u56 Z3278 56) 64),Z4138⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z2000 71) 101),Z3663,(R u71 Z739 71)⟩,⟨Z970,Z2361,Z3908,Z970⟩⟩,⟨⟨Z189,(R u124 Z1440 124),Z2772,Z4059⟩,⟨Z520,Z1760,Z3351,Z520⟩,⟨Z790,(R Z2140 u58 58),Z3752,Z790⟩,⟨Z1022,(R u43 Z2401 43),(R Z3937 u127 127),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1123,(R Z2567 u58 58),Z3964⟩,⟨(R u7 Z335 7),Z1546,(R u64 (R u56 Z2868 56) 64),Z4092⟩,⟨Z602,Z1869,Z3515,Z602⟩,⟨(R u26 Z873 26),(R u43 Z2230 43),Z3829,(R u26 Z873 26)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1175 71),Z2651,Z3987⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1605 u91 91) u127 127),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4119⟩,⟨Z684,(R u101 Z1937 101),Z3593,Z684⟩,⟨(R Z912 u90 90),(R (R Z2325 u105 105) u125 125),Z3884,(R Z912 u90 90)⟩⟩,⟨⟨Z159,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),(R u101 Z2736 101),Z4011⟩,⟨Z484,Z1726,Z3319,Z4151⟩,⟨(R u71 Z751 71),Z2029,Z3707,(R u71 Z751 71)⟩,⟨(R Z992 u28 28),Z2368,Z3916,(R Z992 u28 28)⟩⟩,⟨⟨Z264,Z1487,Z2796,Z4065⟩,⟨Z548,(R u43 Z1773 43),Z3385,Z548⟩,⟨Z797,Z2161,Z3763,Z797⟩,⟨(R Z1046 u5 5),Z2437,Z3941,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1129,(R (R Z2588 u113 113) u122 122),Z3970⟩,⟨(R u71 Z361 71),(R u27 Z1558 27),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R Z4102 u127 127)⟩,⟨Z631,(R u101 Z1892 101),Z3563,Z631⟩,⟨(R u26 Z879 26),Z2260,Z3839,(R u26 Z879 26)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1193,(R u56 Z2659 56),Z3992⟩,⟨Z451,(R Z1655 u128 128),(R (R Z3209 u122 122) u125 125),(R Z4123 u115 115)⟩,⟨Z704,(R u101 Z1941 101),Z3620,Z704⟩,⟨Z917,Z2339,Z3896,Z917⟩⟩,⟨⟨Z163,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R u56 Z2757 56),Z4050⟩,⟨(R Z492 u90 90),Z1734,Z3327,(R Z4157 u127 127)⟩,⟨Z765,(R Z2061 u120 120),Z3713,Z765⟩,⟨Z1010,Z2373,Z3922,Z1010⟩⟩,⟨⟨(R Z295 u69 69),(R Z1497 u125 125),(R Z2802 u120 120),Z4069⟩,⟨(R Z571 u28 28),Z1822,Z3412,(R Z571 u28 28)⟩,⟨Z802,(R (R Z2167 u105 105) u122 122),Z3780,Z802⟩,⟨Z1067,Z2465,Z3947,Z1067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1148 7),Z2610,(R Z3975 u115 115)⟩,⟨(R u71 Z368 71),(R u27 Z1565 27),(R u124 Z3098 124),Z4107⟩,⟨(R Z649 u69 69),(R u101 Z1901 101),Z3569,(R Z649 u69 69)⟩,⟨Z883,(R u124 Z2265 124),Z3866,Z883⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1209,(R u124 Z2687 124),(R Z3998 u127 127)⟩,⟨(R u26 Z456 26),(R u37 (R u1 Z1672 1) 37),(R u64 (R u56 Z3266 56) 64),(R Z4131 u127 127)⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1974 7) 37),Z3653,(R u7 Z723 7)⟩,⟨(R u27 Z935 27),Z2348,Z3900,(R u27 Z935 27)⟩⟩,⟨⟨Z185,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R u56 Z2765 56),Z4054⟩,⟨(R u43 (R u27 Z503 27) 43),Z1753,Z3337,(R u43 (R u27 Z503 27) 43)⟩,⟨Z776,(R u57 (R u43 Z2076 43) 57),Z3719,Z776⟩,⟨Z1018,(R u43 Z2383 43),(R Z3929 u115 115),Z1018⟩⟩,⟨⟨(R u71 Z321 71),Z1529,(R u56 Z2811 56),(R Z4074 u115 115)⟩,⟨Z584,Z1843,Z3437,Z584⟩,⟨(R u1 Z814 1),(R (R u43 Z2193 43) u59 59),Z3786,(R u1 Z814 1)⟩,⟨(R Z1098 u30 30),(R Z2487 u128 128),Z3951,(R Z1098 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1115,(R Z2562 u58 58),(R Z3959 u127 127)⟩,⟨(R u71 Z331 71),Z1540,(R u64 (R u56 Z2861 56) 64),Z4086⟩,⟨Z597,Z1865,Z3508,Z597⟩,⟨(R (R Z859 u89 89) u113 113),(R u43 Z2225 43),Z3805,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1169 71),Z2647,Z3984⟩,⟨(R Z410 u25 25),Z1581,Z3158,Z4114⟩,⟨(R Z678 u30 30),(R u101 Z1933 101),Z3579,(R Z678 u30 30)⟩,⟨Z902,Z2276,Z3881,Z902⟩⟩,⟨⟨Z156,Z1222,(R u37 Z2703 37),Z4007⟩,⟨Z473,Z1712,(R u64 (R u56 Z3279 56) 64),(R Z4139 u127 127)⟩,⟨(R u71 Z745 71),Z2011,Z3665,(R u71 Z745 71)⟩,⟨Z973,Z2365,Z3909,Z973⟩⟩,⟨⟨Z190,(R (R Z1441 u90 90) u91 91),Z2784,(R Z4060 u115 115)⟩,⟨(R (R Z544 u91 91) u107 107),Z1761,Z3353,(R (R Z544 u91 91) u107 107)⟩,⟨Z791,(R Z2141 u58 58),Z3753,Z791⟩,⟨Z1025,Z2406,(R Z3938 u127 127),Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1124,Z2579,Z3965⟩,⟨(R u7 Z339 7),(R Z1552 u90 90),(R u56 Z2882 56),Z4099⟩,⟨Z605,(R u37 (R Z1888 u5 5) 37),Z3524,Z605⟩,⟨(R u26 Z875 26),(R u43 Z2232 43),Z3830,(R u26 Z875 26)⟩⟩,⟨⟨(R u65 Z70 65),Z1177,(R u56 Z2653 56),Z3988⟩,⟨Z440,Z1606,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4120⟩,⟨Z685,(R u101 Z1938 101),Z3596,Z685⟩,⟨(R Z914 u90 90),Z2329,Z3885,(R Z914 u90 90)⟩⟩,⟨⟨Z160,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z2748 u113 113) u125 125),(R Z4012 u115 115)⟩,⟨(R Z487 u90 90),Z1727,Z3321,(R Z4152 u127 127)⟩,⟨Z758,(R u56 Z2030 56),Z3708,Z758⟩,⟨(R Z994 u28 28),Z2369,Z3919,(R Z994 u28 28)⟩⟩,⟨⟨Z267,(R Z1494 u89 89),Z2797,Z4066⟩,⟨(R Z567 u28 28),Z1788,Z3386,(R Z567 u28 28)⟩,⟨Z798,(R (R Z2164 u105 105) u122 122),Z3775,Z798⟩,⟨Z1050,(R u64 Z2438 64),Z3944,Z1050⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1137 7),(R (R Z2589 u113 113) u122 122),Z3971⟩,⟨(R u71 Z365 71),(R u27 Z1559 27),(R u124 (R u123 Z3086 123) 124),Z4103⟩,⟨Z635,(R u101 Z1895 101),Z3564,Z635⟩,⟨Z880,(R u124 Z2261 124),Z3841,Z880⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z1195 56),(R u56 Z2660 56),Z3993⟩,⟨(R u26 Z452 26),(R Z1657 u128 128),(R u64 Z3220 64),Z4128⟩,⟨Z705,(R u37 (R u7 Z1962 7) 37),Z3632,Z705⟩,⟨Z924,Z2340,Z3897,Z924⟩⟩,⟨⟨Z164,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2758,Z4051⟩,⟨Z493,Z1749,Z3333,(R Z4160 u115 115)⟩,⟨Z769,(R u57 (R u43 Z2067 43) 57),Z3715,Z769⟩,⟨Z1011,Z2374,Z3925,Z1011⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1498 u89 89) u125 125),(R Z2803 u120 120),Z4070⟩,⟨(R Z572 u28 28),Z1839,Z3432,(R Z572 u28 28)⟩,⟨Z803,(R (R Z2168 u105 105) u122 122),Z3782,Z803⟩,⟨(R Z1072 u69 69),(R Z2482 u128 128),Z3948,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1158 71),(R Z2615 u59 59),Z3978⟩,⟨(R u71 Z369 71),(R u27 Z1566 27),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4108⟩,⟨Z652,(R u101 (R Z1904 u69 69) 101),Z3570,Z652⟩,⟨(R u26 Z884 26),(R u124 Z2266 124),Z3868,(R u26 Z884 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1210,(R u124 Z2688 124),Z4001⟩,⟨(R u26 Z459 26),(R u37 (R u1 Z1677 1) 37),(R u64 Z3267 64),Z4133⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),Z3656,(R u7 Z725 7)⟩,⟨Z940,Z2349,Z3901,Z940⟩⟩,⟨⟨Z186,Z1437,(R u56 Z2766 56),Z4055⟩,⟨(R u43 Z506 43),Z1754,Z3338,(R u43 Z506 43)⟩,⟨Z777,(R u57 (R u43 Z2080 43) 57),Z3721,Z777⟩,⟨Z1019,(R u43 Z2389 43),(R Z3930 u115 115),Z1019⟩⟩,⟨⟨(R u71 Z322 71),Z1530,(R u56 Z2813 56),Z4077⟩,⟨Z586,Z1856,Z3439,Z586⟩,⟨(R u1 Z823 1),(R (R u43 Z2194 43) u59 59),Z3787,(R u1 Z823 1)⟩,⟨(R Z1102 u30 30),(R u57 Z2490 57),Z3953,(R Z1102 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1120,(R Z2563 u58 58),Z3960⟩,⟨(R u71 Z332 71),Z1541,(R u56 Z2862 56),Z4089⟩,⟨Z598,Z1866,Z3509,Z598⟩,⟨Z864,(R u43 Z2227 43),Z3823,Z864⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1172 71),(R u56 Z2648 56),Z3985⟩,⟨(R u65 Z415 65),Z1582,(R (R Z3183 u30 30) u58 58),Z4115⟩,⟨Z679,(R u101 Z1934 101),Z3589,Z679⟩,⟨Z903,(R u37 Z2278 37),Z3882,Z903⟩⟩,⟨⟨Z157,Z1225,(R u37 Z2710 37),Z4008⟩,⟨Z479,Z1723,(R u64 (R u56 Z3284 56) 64),Z4147⟩,⟨(R u71 Z748 71),(R u56 Z2023 56),Z3668,(R u71 Z748 71)⟩,⟨Z976,Z2366,Z3910,Z976⟩⟩,⟨⟨Z261,(R (R Z1469 u25 25) u30 30),Z2786,Z4063⟩,⟨(R (R Z545 u91 91) u107 107),Z1762,Z3382,(R (R Z545 u91 91) u107 107)⟩,⟨Z794,(R Z2142 u58 58),Z3756,Z794⟩,⟨Z1028,(R (R Z2434 u107 107) u127 127),Z3939,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1126,Z2583,Z3967⟩,⟨(R u7 Z340 7),Z1553,(R u57 Z2923 57),Z4100⟩,⟨Z609,(R u101 Z1889 101),Z3530,Z609⟩,⟨Z877,Z2236,Z3833,Z877⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R u56 Z2654 56),Z3989⟩,⟨(R u26 Z443 26),Z1653,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4121⟩,⟨Z687,(R u101 Z1939 101),Z3610,Z687⟩,⟨(R Z915 u90 90),Z2330,Z3886,(R Z915 u90 90)⟩⟩,⟨⟨Z161,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2753,Z4015⟩,⟨(R Z489 u90 90),Z1728,Z3322,(R Z4153 u115 115)⟩,⟨Z759,Z2055,Z3710,Z759⟩,⟨(R Z995 u28 28),Z2371,Z3920,(R Z995 u28 28)⟩⟩,⟨⟨Z287,(R (R Z1495 u89 89) u125 125),Z2798,Z4067⟩,⟨(R Z569 u28 28),(R (R Z1817 u107 107) u115 115),Z3388,(R Z569 u28 28)⟩,⟨Z800,(R Z2165 u105 105),Z3776,Z800⟩,⟨Z1054,Z2439,Z3945,Z1054⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1141 7),(R (R Z2591 u113 113) u122 122),Z3973⟩,⟨(R u71 Z366 71),(R u27 Z1560 27),(R u124 (R u123 Z3087 123) 124),Z4104⟩,⟨Z644,(R u101 Z1896 101),Z3566,Z644⟩,⟨(R u26 Z881 26),Z2262,Z3854,(R u26 Z881 26)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z1200 56),Z2663,(R Z3994 u115 115)⟩,⟨Z453,(R Z1658 u128 128),Z3227,Z4129⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1971 7) 37),Z3645,(R u7 Z713 7)⟩,⟨(R u27 Z926 27),Z2341,Z3898,(R u27 Z926 27)⟩⟩,⟨⟨Z181,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2760,Z4052⟩,⟨(R u27 Z496 27),Z1750,Z3334,(R (R Z4161 u115 115) u127 127)⟩,⟨Z770,(R u57 Z2070 57),Z3716,Z770⟩,⟨Z1015,Z2375,Z3926,Z1015⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1499 u89 89) u125 125),Z2806,Z4072⟩,⟨Z577,Z1841,Z3433,Z577⟩,⟨Z804,(R u43 Z2181 43),Z3783,Z804⟩,⟨(R Z1073 u69 69),(R Z2484 u128 128),Z3949,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1161 71),(R Z2616 u59 59),(R Z3979 u127 127)⟩,⟨Z386,(R u27 Z1571 27),(R u57 Z3112 57),(R Z4109 u115 115)⟩,⟨Z656,(R u37 Z1910 37),Z3572,Z656⟩,⟨Z891,Z2267,Z3875,Z891⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1213,(R u124 Z2693 124),Z4002⟩,⟨(R u26 Z460 26),(R u37 (R u1 Z1678 1) 37),(R u64 (R u56 Z3272 56) 64),Z4134⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1997 71) 101),Z3658,(R u71 Z733 71)⟩,⟨Z944,Z2356,Z3902,Z944⟩⟩,⟨⟨Z187,(R u124 Z1438 124),Z2770,Z4056⟩,⟨(R u43 (R u27 Z509 27) 43),Z1755,Z3339,(R u43 (R u27 Z509 27) 43)⟩,⟨Z782,Z2117,Z3722,Z782⟩,⟨Z1020,(R u43 Z2394 43),Z3935,Z1020⟩⟩,⟨⟨(R u71 Z327 71),Z1534,Z2824,(R Z4078 u127 127)⟩,⟨Z594,Z1859,Z3456,Z594⟩,⟨(R u65 Z840 65),(R (R u43 Z2195 43) u59 59),Z3789,(R u65 Z840 65)⟩,⟨Z1104,(R u57 Z2499 57),Z3954,Z1104⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478545 ok2478545)
