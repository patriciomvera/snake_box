import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2180590 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 565285) (lf 141839281831940) (lf 141839281831940)) (node (lf 1261025489527685140) (lf 3440961) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1333091880732508168) (lf 12953542815)) (node (node (lf 148437157003280) (lf 3080313) (lf 148437157003280) (lf 148437157003280)) (node (lf 1319071) (lf 3440993) (lf 1319071) (lf 1319071)) (lf 3288670225) (lf 14430052551)) (node (node (lf 1677893651) (lf 3547567) (lf 1677893651) (lf 1677893651)) (node (lf 87046201075363972919820304) (lf 3473785) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12148170915) (lf 5570600981)) (node (node (lf 99516339658901) (lf 3457321) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557105701) (lf 117659824472116) (lf 3557105701) (lf 3557105701)) (lf 20804059158) (lf 136904298930329))) (node (node (node (lf 4630814725) (lf 16712016073) (lf 4630814725) (lf 4630814725)) (node (lf 6789122479188201341064) (lf 3457353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550758563) (lf 1581121)) (node (node (lf 2214731785) (lf 16712007864) (lf 2214731785) (lf 2214731785)) (node (lf 35736342749209) (lf 3457381) (lf 35736342749209) (lf 35736342749209)) (lf 12953460881) (lf 2703450)) (node (node (lf 29139004497941) (lf 3260687) (lf 29139004497941) (lf 29139004497941)) (node (lf 123705863938201) (lf 3219847) (lf 123705863938201) (lf 123705863938201)) (lf 169328347856932) (lf 186922480205844)) (node (node (lf 1677910035) (lf 3424565) (lf 1677910035) (lf 1677910035)) (node (lf 99517145063587) (lf 1572928) (lf 99517145063587) (lf 99517145063587)) (lf 101716973658265) (lf 123709890977949))) (node (node (node (lf 40134926082057) (lf 1007699) (lf 40134926082057) (lf 40134926082057)) (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11409850508) (lf 175926222913568)) (node (node (lf 10805715081) (lf 8255135803) (lf 10805715081) (lf 10805715081)) (node (lf 53328528777241) (lf 3408241) (lf 53328528777241) (lf 53328528777241)) (lf 3959857203) (lf 6510223377)) (node (node (lf 29139004465157) (lf 3424537) (lf 29139004465157) (lf 29139004465157)) (node (lf 123708011454609) (lf 92369446043676) (lf 123708011454609) (lf 123708011454609)) (lf 169328347742228) (lf 118761685926086)) (node (node (lf 10256777031044749778962) (lf 3359031) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 99517145063557) (lf 1638472) (lf 99517145063557) (lf 99517145063557)) (lf 136902151184553) (lf 12913153249393756520478))) (node (node (node (lf 110512261243017) (lf 1666398938913718322) (lf 110512261243017) (lf 110512261243017)) (node (lf 720662262378037388) (lf 3539285) (lf 720662262378037388) (lf 720662262378037388)) (lf 35737416622121) (lf 598085)) (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 35736342700049) (lf 3375481) (lf 35736342700049) (lf 35736342700049)) (lf 417827) (lf 745555)) (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (node (lf 11476983971) (lf 117659019165736) (lf 11476983971) (lf 11476983971)) (lf 101167217803412) (lf 136903762043081)) (node (node (lf 1253401) (lf 3359035) (lf 1253401) (lf 1253401)) (node (lf 3154452519) (lf 1835104) (lf 3154452519) (lf 3154452519)) (lf 1116998273120764072) (lf 193520556703776)))) (node (node (node (node (lf 1335429) (lf 195719646969892) (lf 1335429) (lf 1335429)) (node (lf 1261021641035644936) (lf 3506497) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1333091880732491784) (lf 1581243)) (node (node (lf 1302673) (lf 3080313) (lf 1302673) (lf 1302673)) (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (lf 4362477585) (lf 1477224663142137864)) (node (node (lf 29139004465171) (lf 3162383) (lf 29139004465171) (lf 29139004465171)) (node (lf 88521357631641) (lf 3506553) (lf 88521357631641) (lf 88521357631641)) (lf 12148170899) (lf 22817685572)) (node (node (lf 99516071190661) (lf 3522857) (lf 99516071190661) (lf 99516071190661)) (node (lf 2751766533) (lf 123157382692916) (lf 2751766533) (lf 2751766533)) (lf 106115288703145) (lf 136903761928345))) (node (node (node (lf 1122313) (lf 16712016041) (lf 1122313) (lf 1122313)) (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12483649698) (lf 175926222913568)) (node (node (lf 3288604689) (lf 16711876792) (lf 3288604689) (lf 3288604689)) (node (lf 53328528793625) (lf 3506533) (lf 53328528793625) (lf 53328528793625)) (lf 106114751733905) (lf 1786060)) (node (node (lf 1946361877) (lf 3227927) (lf 1946361877) (lf 1946361877)) (node (lf 106113677893777) (lf 3416479) (lf 106113677893777) (lf 106113677893777)) (lf 169328347856916) (lf 22817570836)) (node (node (lf 2080579607) (lf 3473717) (lf 2080579607) (lf 2080579607)) (node (lf 12148056227) (lf 117661166649416) (lf 12148056227) (lf 12148056227)) (lf 136901614280873) (lf 123709890863261))) (node (node (node (lf 84122371432581) (lf 811091) (lf 84122371432581) (lf 84122371432581)) (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (lf 11812503692) (lf 175926222913568)) (node (node (lf 11879456905) (lf 3195139) (lf 11879456905) (lf 11879456905)) (node (lf 35736342732817) (lf 3482023) (lf 35736342732817) (lf 35736342732817)) (lf 3557187619) (lf 123709085556937)) (node (node (lf 1946329093) (lf 3473689) (lf 1946329093) (lf 1946329093)) (node (lf 2617548835) (lf 1277980) (lf 2617548835) (lf 2617548835)) (lf 101167217918116) (lf 118761685827734)) (node (node (lf 118208171548823) (lf 3408183) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148056197) (lf 123159664394326) (lf 12148056197) (lf 12148056197)) (lf 136902151184537) (lf 1576312102422495262))) (node (node (node (lf 10537279629) (lf 2039929) (lf 10537279629) (lf 10537279629)) (node (lf 990878240020267148) (lf 3359063) (lf 990878240020267148) (lf 990878240020267148)) (lf 3288719401) (lf 565253)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 53328528744465) (lf 3408249) (lf 53328528744465) (lf 53328528744465)) (lf 417811) (lf 679955)) (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (lf 20804157478) (lf 136903762043033)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 1384489) (lf 2031736) (lf 1384489) (lf 1384489)) (lf 1414197357163462682) (lf 123709823844512)))) (node (node (node (node (lf 10872832132) (lf 1908935) (lf 10872832132) (lf 10872832132)) (node (lf 1261025489527685128) (lf 3522881) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 6789194545579406164104) (lf 1581215)) (node (node (lf 1294480) (lf 3080313) (lf 1294480) (lf 1294480)) (node (lf 1302679) (lf 3514795) (lf 1302679) (lf 1302679)) (lf 12953460905) (lf 7969930299079227113608)) (node (node (lf 1946329107) (lf 3211535) (lf 1946329107) (lf 1946329107)) (node (lf 88521223381137) (lf 3539321) (lf 88521223381137) (lf 88521223381137)) (lf 12550824099) (lf 22817685524)) (node (node (lf 99516339626117) (lf 3375413) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557072901) (lf 1474612) (lf 3557072901) (lf 3557072901)) (lf 106115288703129) (lf 1794139))) (node (node (node (lf 22541666164741) (lf 136904835670185) (lf 22541666164741) (lf 22541666164741)) (node (lf 7969822190145161576584) (lf 3244363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 96768433094796) (lf 21475369008)) (node (node (lf 5436088337) (lf 136904768684216) (lf 5436088337) (lf 5436088337)) (node (lf 53330676293663) (lf 3539301) (lf 53330676293663) (lf 53330676293663)) (lf 105564995911824) (lf 990906280989720716)) (node (node (lf 1677893637) (lf 3277079) (lf 1677893637) (lf 1677893637)) (node (lf 123705863905425) (lf 3383707) (lf 123705863905425) (lf 123705863905425)) (lf 1387137825643986964) (lf 1540282755446358038)) (node (node (lf 5838675991) (lf 3506485) (lf 5838675991) (lf 5838675991)) (node (lf 12148088997) (lf 123158724870216) (lf 12148088997) (lf 12148088997)) (lf 136901614280857) (lf 53332690034719))) (node (node (node (lf 92919001391241) (lf 811059) (lf 92919001391241) (lf 92919001391241)) (node (lf 120409073885339) (lf 3473749) (lf 120409073885339) (lf 120409073885339)) (lf 3288719399) (lf 106115221553312)) (node (node (lf 11879587985) (lf 3227907) (lf 11879587985) (lf 11879587985)) (node (lf 53328528777233) (lf 3359091) (lf 53328528777233) (lf 53328528777233)) (lf 3557187603) (lf 123709085524113)) (node (node (lf 3557007381) (lf 3490073) (lf 3557007381) (lf 3557007381)) (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 101167217918100) (lf 136904298930391)) (node (node (lf 86871620378770) (lf 3473719) (lf 86871620378770) (lf 86871620378770)) (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (lf 136901614182553) (lf 193520556818512))) (node (node (node (lf 10537246853) (lf 3080313) (lf 10537246853) (lf 10537246853)) (node (lf 2214846487) (lf 3244383) (lf 2214846487) (lf 2214846487)) (lf 4362477615) (lf 13423386756)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 53330676293657) (lf 3424633) (lf 53330676293657) (lf 53330676293657)) (lf 3959840803) (lf 14698602707)) (node (node (lf 99516339626131) (lf 3375401) (lf 99516339626131) (lf 99516339626131)) (node (lf 2751766563) (lf 1376296) (lf 2751766563) (lf 2751766563)) (lf 20804157462) (lf 136904298930377)) (node (node (lf 13745439023113) (lf 3375425) (lf 13745439023113) (lf 13745439023113)) (lf 1333091880732508196) (lf 12550758555) (lf 123709555343520)))) (node (node (node (node (lf 2483200005) (lf 127558517047462) (lf 2483200005) (lf 2483200005)) (node (lf 1261025489527668744) (lf 3547567) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8560118009301034107016) (lf 1532063)) (node (node (lf 1187857) (lf 16712007896) (lf 1187857) (lf 1187857)) (node (lf 35736342749213) (lf 3391845) (lf 35736342749213) (lf 35736342749213)) (lf 11879653521) (lf 8560262142083443753096)) (node (node (lf 3556941843) (lf 3244303) (lf 3556941843) (lf 3556941843)) (node (lf 106113677893785) (lf 3187075) (lf 106113677893785) (lf 106113677893785)) (lf 12550824083) (lf 186922480205844)) (node (node (lf 1237015) (lf 3391797) (lf 1237015) (lf 1237015)) (node (lf 11342749859) (lf 1523770) (lf 11342749859) (lf 11342749859)) (lf 136902151184565) (lf 120960977617050))) (node (node (node (lf 22541666230281) (lf 24696717360) (lf 22541666230281) (lf 22541666230281)) (node (lf 7969822190145161560200) (lf 3342667) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11812552844) (lf 21475368992)) (node (node (lf 10805715085) (lf 136904768684216) (lf 10805715085) (lf 10805715085)) (node (lf 35736342732825) (lf 3285391) (lf 35736342732825) (lf 35736342732825)) (lf 434227) (lf 6510223433)) (node (node (lf 3556974613) (lf 3408153) (lf 3556974613) (lf 3556974613)) (node (lf 123708011454617) (lf 1245208) (lf 123708011454617) (lf 123708011454617)) (lf 1387137825643986964) (lf 1540278906820018198)) (node (node (lf 5838725143) (lf 3522869) (lf 5838725143) (lf 5838725143)) (node (lf 11342749829) (lf 136352864600136) (lf 11342749829) (lf 11342749829)) (lf 106115288604825) (lf 53332690001951))) (node (node (node (lf 110511187435657) (lf 679987) (lf 110511187435657) (lf 110511187435657)) (node (lf 1286173) (lf 3490133) (lf 1286173) (lf 1286173)) (lf 1450033) (lf 1613893)) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 53330676293661) (lf 3252619) (lf 53330676293661) (lf 53330676293661)) (lf 483379) (lf 712787)) (node (node (lf 3556941829) (lf 3522841) (lf 3556941829) (lf 3556941829)) (node (lf 15235063971) (lf 109962437656616) (lf 15235063971) (lf 15235063971)) (lf 99517749035156) (lf 123709622509721)) (node (node (lf 117658348609682) (lf 3506487) (lf 117658348609682) (lf 117658348609682)) (node (lf 2751782947) (lf 1753174) (lf 2751782947) (lf 2751782947)) (lf 864792845361676440) (lf 193520556818464))) (node (node (node (lf 13758603405) (lf 3080313) (lf 13758603405) (lf 13758603405)) (node (lf 6375596055) (lf 3277151) (lf 6375596055) (lf 6375596055)) (lf 4362477609) (lf 1630279)) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 53330676293649) (lf 3449251) (lf 53330676293649) (lf 53330676293649)) (lf 12550840499) (lf 14430134419)) (node (node (lf 86321931657349) (lf 3408169) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557072931) (lf 109963242962996) (lf 3557072931) (lf 3557072931)) (lf 170427658059798) (lf 123709622395033)) (node (node (lf 18143619768329) (lf 3408193) (lf 18143619768329) (lf 18143619768329)) (lf 1333088032240467976) (lf 102816283967642) (lf 811043)))))
set_option maxRecDepth 65536 in
private def p2180590 : Prog := (q (q (q (q (q (q (q (q (w 0x7bc0e6821702b9 0xb2c13341ef80de 0x9a217ec2bb04cf 0xadc146423b8476) (w 0x9a600081a9046a 0xa1217fc2cb0525 0x4bc0a543018482 0xc1609881488607)) (q (w 0x9ac154c2b30551 0x411b8234860f 0x8cc1648244846b 0xa0211bc0010042) (w 0x88c0c782bd057e 0x9c61668270857b 0x9c415c430984fa 0x8fe11f82968617))) (q (q (w 0xb1214bc0e10291 0x9bc186c2230482 0x44e00d8112861f 0x9b210cc2b50431) (w 0xb2c12742b5847e 0x9be120826e8623 0xa0c151c2a50545 0x914164828a8627)) (q (w 0x97218ac0210352 0x78c117431784e2 0xc6617f82ba845f 0x41218dc26704fd) (w 0xc7609280ed02c6 0xc7e0a1805b02a9 0x962190c20d045d 0xc3414242598592)))) (q (q (q (w 0xc360db81c6850b 0xa9a074c0e902a5 0x60401242a78596 0xc8e097815a8303) (w 0xc1e0a683070405 0xb02192c12f0299 0x3ac0a942c1847a 0xc9e075815682a7)) (q (w 0xca610f82fd0649 0x92195c2b5038d 0x5d41904185830a 0xcb6084817e8643) (w 0x53a197c1870049 0xa2c0d443318262 0x7360db81cc8517 0x52214dc2cd0535))) (q (q (w 0x52a199c22505fa 0x4bc17ec21d05fa 0xcde1528254866b 0xce611280810586) (w 0x71a06cc0d90215 0x36c0a6410b809e 0xcf600880868677 0x76c115433f8162)) (q (w 0x6640e541db82e6 0xc360cc830c8683 0xd0e1018213038d 0xa4a1a2c0550681) (w 0xacc12943118622 0xa340d4425384c2 0xd1e0d781f8851b 0xcfa1a4c31303f1))))) (q (q (q (q (w 0xc640e2433f8096 0x88a1a5c1b70446 0x8f4130430b8616 0x8941608260847b) (w 0x916122802084c3 0x942120c24104ad 0xa841a34257857e 0x572128c251057e)) (q (w 0x75411542a180da 0xb0610b81c4857f 0x8da192c0e10649 0x522034c06b00d2) (w 0x8440e2434d825e 0x62c18482a08423 0x9b40a54309826e 0x9560438255054a))) (q (q (w 0x55a152c0e10205 0x13c12a434f827e 0x6a614781a884ab 0xa4c02a82c105f9) (w 0xa3e11082bb0596 0x8a2149c2b50389 0x5ac0ac42c18416 0xc6618c81c28597)) (q (w 0x4321a8c06d0105 0xbf21a9c0e70212 0xc3c1a64355842e 0x73e0db81ce86af) (w 0x7121acc29b0571 0xfc0e4435b836e 0x704101435d832e 0xc6411041c18426)))) (q (q (q (w 0x3841994319836e 0x6c04c4333825e 0x92615782488037 0xca2157c1a103a5) (w 0xb1c12d432981c2 0x70a121c0210486 0xb3410c425b8382 0x9e616682788433)) (q (w 0x82119c2330001 0x5040a942498492 0xb1e0a0832682a7 0x2117c173045d) (w 0x91c01040018472 0x8e615982888043 0x8ca123c28704c5 0xb2414542338592))) (q (q (w 0x92e15b824a84c7 0x572000c27b0001 0x4a40c0427b825e 0x4cc09a82348303) (w 0x51c0a280048267 0x52c1338272828f 0x1da139c12f04f6 0x56a01ec0a3007a)) (q (w 0x1a2051c13701f2 0xcfa143c0f901ee 0x8aa128c0b104a2 0x2f41a3428982ee) (w 0x50c02e81548517 0xade0ec82268567 0xbdc17882c98412 0xc9e08f818c859b)))))) (q (q (q (q (q (w 0x40a19fc04f0295 0x4a40c2435f8022 0xd0a1b0c1950253 0x6dc14943638332) (w 0x99413882a08527 0xa8c1454365826e 0x12c0e2428b8506 0x2f4145819086cf)) (q (w 0xc6c0c7428b823e 0x53410b810a86d3 0xab4155826f047e 0x6e40e242ab8406) (w 0x7fc0e0821886d7 0x30209ec13d01ba 0xd6c0f840c18486 0x7061b58249053e))) (q (q (w 0x1740f8c0650009 0x2de05b818e8433 0x71a05ac0b503f1 0x6a400081bb0082) (w 0x1040e240018402 0x34c08041a98376 0x2e401042438206 0xdb6035815c853f)) (q (w 0xa1e0ad828702b9 0xdbe055806b0109 0xd0a1b8c1b90385 0xbfc1b9c19b01c6) (w 0x4dc1b64375854e 0x27404f81f686db 0xdde0dd81c6813f 0x7e60d880bb03f1)))) (q (q (q (w 0xcf211cc2390529 0x20a14ac04b015e 0x89a19ec1c70622 0x4ec119437983aa) (w 0x824178437b8272 0xbe410582dd04a2 0xaae07082aa84a3 0xdf61728167057d)) (q (w 0x854109832b0299 0x72a10ac0e10556 0xd420e5c1990096 0xba41be82f70022) (w 0x72c14c8241052a 0x8241788199042a 0x1d20e5c2510096 0x7440e981bf014a))) (q (q (w 0x82c16e407583aa 0x3940a640a58396 0x72e05e8254837f 0x63a0e8c2b50295) (w 0x47c1af40ad815a 0x40c129808483a7 0x2c404042518022 0x94e18880808163)) (q (w 0x85212ac1dd044d 0x13c1394215809e 0x8560cc821484e7 0xaae02782930649) (w 0xa5a095c12b0329 0x6bc1074297825e 0x99e13383028657 0xa4c19f435184fe))))) (q (q (q (q (w 0xa1a149c12f009e 0x8e40d14217842e 0x8e602080828347 0xcfe020804d0465) (w 0xc5c0b0435f8106 0x3dc11b43178202 0x82c113437d81f2 0xda40a5437f83aa)) (q (w 0x8d203fc07d00fe 0x10c0a5436981be 0x37c07281330466 0x8ce0cc81c68087) (w 0x2cc0c9c1230325 0x3f613080fc8167 0x412130c05502a1 0x6e40e340f581ea))) (q (q (w 0x80610081058002 0xe0617f82a70685 0x83e0cc820f0562 0x19603280f10595) (w 0xd02074c14101d1 0x3c60cc81af0346 0x80204dc0930135 0x1dc04640df81be)) (q (w 0x2c2011c023002a 0x2540f3407780da 0x50607980048163 0x19400241a381d6) (w 0x212032c2b301d2 0xdd2042c0bb001e 0x37c0a640bb809a 0xcb206fc04f037e)))) (q (q (q (w 0x4ca04ac095028e 0x5ac160405180a2 0x63418d829681d3 0x7e00f81aa8267) (w 0x4ca0a3c003012a 0x4bc1504133823e 0x6fe08f82d4829b 0xc9a0d3c209034d)) (q (w 0x79e10f82c50602 0x92100c2850319 0xa161a98127824e 0x60c17481e705b9) (w 0xa160a38187050a 0xac417f82a704b5 0xbe40d7832b041e 0x45c06d81ab03d6))) (q (q (w 0x2541788199021e 0x51c08481110006 0x6bc0d681aa835f 0x51c0018095033a) (w 0xc01b812c8007 0x444073810f0302 0xb3a001c1470212 0xc9204ac2dd0556)) (q (w 0x65c0e3819d856a 0x78c04581a7007e 0x6dc0bf803d012a 0xbdc01a8033006e) (w 0x82410381a1025a 0x35c06a81450006 0xa1417d810f0302 0x39c16e80eb05ca))))))) (q (q (q (q (q (q (w 0xe0a381090222 0x542019c33f0381 0x34c11b403580a2 0xf60d880b4806f) (w 0x42a028c0bf0325 0x6f4058408b8332 0x5c012409583d2 0x2d610482548163)) (q (w 0x63206ac0c50049 0x17c00240d7823a 0x37411a405f80b2 0xd601a814881cf) (w 0x6e049801b0049 0x24e0e683590441 0x63a061c0c301a9 0x6ec03840d586a2))) (q (q (w 0x4ec1be4071836e 0x4260a0815881d7 0xd2085c04706ed 0x29c12280210086) (w 0x6340c780d70056 0xac08a8036806b 0xae0c6818f0646 0xde02381d10215)) (q (w 0x1c13d80390055 0x6e40dd8090800f 0x3600680868057 0xa1a01cc313031d) (w 0xd240c8404386f6 0x862043c1230362 0x10a048c2d10006 0x97412f82710176)))) (q (q (q (w 0x36026800c8087 0x912085c1f105a5 0x7ac0d5410f8172 0x2441a7411183d2) (w 0xb4c02e810a8247 0x74c1c0825e80bb 0x2a414f410b8332 0x44400f809a825b)) (q (w 0xb4409180910346 0x91402180fe803f 0x39c096404386fa 0xdf418b81190086) (w 0xd2021c0a90172 0x43a01ac30104de 0x94c18640918152 0xc3204dc0af0096))) (q (q (w 0x73a073c303056a 0x12c040410f80ce 0x4d40a54111815e 0x4d401b4119808e) (w 0x1960b58064806f 0x412043c0bf010d 0x93c06e80e305fe 0x12c0cc82950216)) (q (w 0x41619f8090817f 0x356057804901a9 0xc62085c355038d 0xc441ad41238332) (w 0xb4c0f582f8825b 0x4ee10682b6826b 0x47c00f80ed0225 0xbdc17c832f012a))))) (q (q (q (q (w 0x63408b818f017a 0xbec11082c50602 0x71200fc2e705a6 0x964108817b0056) (w 0x63403d81150122 0x5740ad836d031e 0x9c413c830105fe 0x88415c82c50576)) (q (w 0x7e00f82fb026e 0x2e405e80330121 0x63409c81150152 0xbfc1508161031e) (w 0xb1415d82710602 0x1b411080930572 0x1d200fc01f05f6 0xd1a015c379040a))) (q (q (w 0x36c12840338072 0x10402681570086 0x440cc833d007e 0x6dc16e811f05e2) (w 0xac17b80b500da 0xe60328079027e 0x41201fc0790055 0xc5c121808301f2)) (q (w 0xbc2008c11f0022 0x8f419b8011016a 0xc24150827504ee 0x4dc01f82f700da) (w 0xb7408f803905ce 0x19416e401180ca 0x3aa01cc01f05a6 0xa840f78161010a)))) (q (q (q (w 0xadc17b403f80da 0x95c0068209007e 0x9f414082710536 0xe4145818f05e2) (w 0x7c00882f9017a 0x8340bb401185a6 0x7e0ee82270456 0xe615f837f02ed)) (q (w 0xbdc01c82fd05f5 0x62403c812f0526 0x72a01fc2e5009e 0xbe4097827300fe) (w 0x4600882e5007e 0xfe0ec813b0511 0xbea020c29305e5 0x10e00880af057a))) (q (q (w 0x196036812d0221 0x1b4149809b05bd 0xbac05f82d880eb 0x196025806480f7) (w 0x3a405a802b00f6 0xae021801100f2 0xe403a80d505c1 0x62403c802b003e)) (q (w 0xb8a00fc0430022 0x2fc16d402b8082 0x194179403985da 0xb2407480388083) (w 0xe600f80430022 0xca03ac0e90085 0x3410b4033815e 0x9c417f825706ce)))))) (q (q (q (q (q (w 0x63c13e827f0502 0xcc16b800d810e 0xe403a82c9015e 0xb8a019c0430022) (w 0xd1c16f403981aa 0x9fc14182670546 0xcc01f8039031e 0x12c057818900f2)) (q (w 0xce00f80430022 0x2bc032800d05b1 0x10c008804101d2 0xb82006c01f0066) (w 0xa04133825700ee 0x34015818f04fe 0x4402580af0066 0x3941b4400d803e))) (q (q (w 0x18c0a980048023 0x42200fc16d00b6 0xae0b68153063e 0xce090811b0629) (w 0x53201cc1210201 0x54201fc29104e2 0x2602b810b0012 0x10603580ab0671)) (q (w 0xc32021c09d031d 0x10c003405b833a 0x10e0a18004800f 0x9c4180800702b9) (w 0xd5c17e82b9058a 0xcd2003c12f043e 0x77417c40498092 0x1960ea82f880c7)))) (q (q (q (w 0xbe2035c1e105f1 0x6cc17c40758192 0x1ee0da82f880ef 0xbe203fc1df05f1) (w 0x33c17c408583ae 0x2460f482f8810f 0xbe2049c0d105f1 0x7ec17c4095819a)) (q (w 0x2760fe82f88137 0x8aa054c06b0455 0x34167406580ca 0x2d603d81a4815f) (w 0x8b205cc0290181 0xdf2031c20d00c6 0x48407b80690472 0xdbc08180ff0236))) (q (q (w 0xaec17f81a8817b 0x7b413440bf844a 0x2fc1be80ab03ee 0x89416182a301ee) (w 0x2ae11282bb0176 0x912007c00f0071 0x37408d806906be 0x9041b780bd0202)) (q (w 0x91c00782bb0176 0x1f40b0400f858a 0xdac02080328073 0xbfc15c82710072) (w 0xce110800f0576 0xbfc000803906d5 0x37415c8271001e 0xaec05d803301fa))))) (q (q (q (q (w 0x14c1b940018442 0xce104822e801f 0xe604080b90105 0xb60fb802d03e9) (w 0xcbc0c380c50035 0x1ec04e401b80b2 0x2840124041812a 0x67c0874053812a)) (q (w 0x2c404a80b5011a 0xfc0454059804a 0x12e02580f0807f 0x23a020c07f0081) (w 0x1fc00b805906ba 0xc2c13d4017836e 0x57202cc08900ce 0x6e41344067813e))) (q (q (w 0x6aa034c1c30376 0x8203dc091026a 0x1f6056818d023a 0x15c1ba408180a2) (w 0x2260b283608107 0xee046803b011d 0x92414e81f30059 0x714038824d0496)) (q (w 0x172016c34b06d6 0xba202ec2cf014a 0xd0a038c2cf001a 0x1a2026c19b009a) (w 0xb3a034c20303fe 0xae174800d0056 0x564079804302a9 0xae01582c702ce)))) (q (q (q (w 0xba4015801f015d 0x54c02e802a8087 0x10c0b3822900f2 0x7e015801f059e) (w 0xae0dd80450389 0xfa021c13700cd 0x1bc0ae403f836e 0xa940148244808b)) (q (w 0x9c4191818b01f2 0xa04135823d04ca 0xb92014c2970476 0xbdc16e803f01d2) (w 0x5c012403f859e 0xaec17f82b90536 0x17604f837c802f 0x2aa033c0870111))) (q (q (w 0xb0c151800103f2 0xec0114001844a 0x1d41694015802a 0x84c11f82328047) (w 0x6640a7830704da 0x49c077810c8077 0x1d604b807a80df 0xc7409280d90219)) (q (w 0x1d603a82d280f3 0x1ee11a80d302b5 0x1640be806f02f1 0x30c00e80130132) (w 0x17c002832f030e 0xe10d80030036 0x20408c800900f5 0xc1738131060a)))))))) (q (q (q (q (q (q (w 0xae4138828f05a6 0xbfc162826f0602 0x3416782210576 0x2a2001c2e50312) (w 0x7c17d400582ea 0x4e09b815a8013 0xb4a00bc053002d 0x31c169401b80c2)) (q (w 0x14e06582d2803b 0x65202cc11701e9 0x56202fc16f003a 0x24c095401b8036) (w 0x740b9836080c3 0x1be035809a803b 0xbea031c17100c5 0x1be011807500de))) (q (q (w 0x8e03a80230135 0xb7403781e705d1 0x15402d407580e2 0x16e17282f505de) (w 0x6ac0f282630051 0x1dc08f812f008a 0x1540e48197034e 0x9c40db826d047e)) (q (w 0x47c152800b04ca 0x384130826b047a 0xbdc18682f105f6 0x984136823f00aa) (w 0xba403a82e501c2 0x1ac03f805a8053 0x982014c0750052 0x16e187804581c2)))) (q (q (q (w 0xa402d81bf0401 0xd8a014c2e900ea 0x384136823f00aa 0xbc4022826b0552) (w 0x1cc157404585ca 0x1140208085004a 0x79c004802900ea 0xb7417480af05d2)) (q (w 0xa600282fa804b 0x11607681690035 0x1e022800705c9 0x4a00bc187002d) (w 0x4e173820100b2 0x48c1788019002e 0xd417280ed02d2 0x88415c82c504e2))) (q (q (w 0x2bc01482f7000e 0xaf40538244800f 0xdc413180b301ae 0xaec17f83010332) (w 0x4a00bc221058a 0xbc400c8041065e 0xb940768169002e 0xb141388023006a)) (q (w 0xbec04282210572 0x941748007000a 0x1bc167400580e2 0xdb40518038800f) (w 0xbdc138833700da 0xc94164826504da 0xbec10a804f05e2 0xb940c182e705ba))))) (q (q (q (q (w 0x2400380050312 0x76c07382f6800f 0xb3c019800505e2 0x4e0038055000a) (w 0xb9c164836505ed 0x4c10a818305e2 0x15416e8005064a 0xbec00f82e5000e)) (q (w 0x19c19982e4800f 0x1c00282dd059e 0xa1c071804c8027 0xaec13882ff054e) (w 0x9c09b82230572 0x140c1818505ce 0x1e009800705ba 0x612009c16f0029))) (q (q (w 0x1ac009401580c2 0x3ec0c2803f0126 0x5c4032806305e2 0xbfc06f401385f6) (w 0x88c16282bb04de 0x4bc0b782cf0026 0x14003816305ca 0x1400a80068027)) (q (w 0x4cc16e40058026 0xbea003c2e905ca 0xb74174801f03ce 0x4403e4007800e) (w 0xbea009c051069a 0x15c03440158642 0xdc414680110076 0x460cc8299055a)))) (q (q (q (w 0x44180826f0025 0x541788199006e 0x2417282cf025e 0x261748007000a) (w 0x8741628301016d 0xc0b480ed0036 0xb3c003800905d2 0xe174800d000a)) (q (w 0xb14137812f01bd 0x1e10f82bb05fe 0x260ca80530309 0xb7417d812502e2) (w 0xb2417b400d8006 0x85415582cc8023 0x3417d801d059e 0x17a006c00305ca))) (q (q (w 0x9c02e4013824a 0x9c40c2832304f6 0x87c16182a30572 0xaec1948083008e) (w 0x4e00982dd043e 0x4c1728007059d 0xc002800d05ca 0x36c1058106800f)) (q (w 0xbc4078803b0016 0x5cc02a81250642 0xcc178400d8262 0xcc4136823f068a) (w 0xb9c00682dd01c2 0xa3c02a82fb0306 0xcec083400d85ca 0x12c14c800b04de)))))) (q (q (q (w 0xbdc0ec82f1068a 0x29402a812f0526 0x5c411682cf05f6 0xb3c17d80a5024a) (w 0xb3c14980108017 0x2c16e821505e2 0x14167800305f6 0xb9400682cf0092)) (q (w 0x1e0018005000e 0x614017803100f1 0x4940b181950306 0x1c00182dd01da) (w 0x2609480088017 0xb409e823104c5 0x84122815f046a 0xac01e804306fa))) (q (w 0xa8c0518009001e 0xb0c13882ff054e 0x4dc11182b90576 0xb3c0b2818305ce) (w 0xc002801f05f6 0xbea001c0070016 0x2c001801f0002 0x5000e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2180590 : (runProg 5 (evenMask 217) (s2180590,get4 s2180590 0) p2180590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h42 h44 h46 h50 h52 h54 h56 h58 h59 h63 h64 h94 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u56 (R u54 (R u50 Z2754 50) 54) 56)
  have u62 := (R u56 (R u54 (R u50 Z2764 50) 54) 56)
  have u38 := (R u56 (R u54 (R u50 Z2765 50) 54) 56)
  have u22 := (R u56 (R u54 (R u50 Z2766 50) 54) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R (R (R (R (R Z3206 u94 94) u118 118) u122 122) u125 125) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u86 := (R (R (R Z4015 u22 22) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u127 := (R (R (R Z4167 u62 62) u63 63) u126 126)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2806 119)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have good : Claims4 f s2180590 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u54 (R u50 Z2560 50) 54),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R Z569 u28 28) u44 44),Z3616,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z995 u28 28) u52 52),(R u95 Z1582 95)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u95 (R u71 Z739 71) 95),Z3760,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R u56 Z1201 56),(R u115 Z1799 115)⟩,⟨⟨(R u42 Z444 42),Z3339,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨Z782,Z3862,Z782,Z782⟩,(R u121 Z1270 121),(R u42 Z2126 42)⟩,⟨⟨Z478,Z3512,Z478,Z478⟩,⟨(R u50 Z879 50),Z4026,(R u50 Z879 50),(R u50 Z879 50)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2268⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u115 Z2681 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z593,Z3656,Z593,Z593⟩,(R u86 Z1054 86),Z1606⟩,⟨⟨(R u7 Z339 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z764,Z3780,Z764,Z764⟩,(R u86 Z1222 86),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53)⟩,⟨⟨Z452,Z3386,Z452,Z452⟩,⟨Z797,Z3868,Z797,Z797⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R u42 Z2142 42) u46 46) u58 58)⟩,⟨⟨(R u27 Z496 27),Z3566,(R u27 Z496 27),(R u27 Z496 27)⟩,⟨Z892,(R (R Z4077 u62 62) u126 126),Z892,Z892⟩,Z1434,Z2359⟩⟩,⟨⟨⟨Z161,(R u57 Z2924 57),Z161,Z161⟩,⟨(R Z621 u5 5),Z3707,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨⟨(R u71 Z365 71),(R u57 Z3124 57),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z771,Z3827,Z771,Z771⟩,(R u57 Z1242 57),(R u56 Z2031 56)⟩,⟨⟨Z457,Z3434,Z457,Z457⟩,⟨Z804,Z3960,Z804,Z804⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2217 u111 111) u123 123)⟩,⟨⟨(R Z515 u3 3),Z3572,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z904,(R (R Z4112 u62 62) u126 126),Z904,Z904⟩,Z1438,(R Z2404 u39 39)⟩⟩,⟨⟨⟨Z187,(R (R (R u57 Z2929 57) u58 58) u59 59),Z187,Z187⟩,⟨(R Z699 u94 94),Z3715,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1187,(R u50 (R u42 Z1726 42) 50)⟩,⟨⟨(R u1 Z389 1),Z3327,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z775,Z3858,Z775,Z775⟩,(R u57 (R u27 Z1250 27) 57),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨Z467,Z3443,Z467,Z467⟩,⟨(R u65 Z849 65),Z3991,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1340 u94 94) u122 122),Z2257⟩,⟨⟨Z546,Z3589,Z546,Z546⟩,⟨(R u27 Z922 27),(R (R Z4151 u62 62) u126 126),(R u27 Z922 27),(R u27 Z922 27)⟩,(R Z1442 u91 91),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u50 Z2565 50) u52 52) u58 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z570 u28 28) u44 44),Z3618,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z996 u28 28) u52 52),(R u127 (R u95 Z1583 95) 127)⟩,⟨⟨(R u71 Z320 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z742 71),Z3762,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u56 Z1202 56),(R (R Z1844 u44 44) u52 52)⟩,⟨⟨Z446,Z3382,Z446,Z446⟩,⟨Z785,Z3863,Z785,Z785⟩,(R u121 Z1271 121),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58)⟩,⟨⟨Z480,Z3515,Z480,Z480⟩,⟨(R u50 Z880 50),Z4027,(R u50 Z880 50),(R u50 Z880 50)⟩,Z1431,Z2269⟩⟩,⟨⟨⟨Z141,(R u115 Z2682 115),Z141,Z141⟩,⟨Z594,Z3663,Z594,Z594⟩,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z765,Z3782,Z765,Z765⟩,Z1225,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,⟨⟨(R u42 Z453 42),Z3425,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z798,Z3875,Z798,Z798⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u27 Z499 27),Z3568,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u86 Z895 86),Z4106,(R u86 Z895 86),(R u86 Z895 86)⟩,Z1435,Z2370⟩⟩,⟨⟨⟨Z178,(R u57 Z2926 57),Z178,Z178⟩,⟨Z631,Z3708,Z631,Z631⟩,(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨⟨(R u71 Z366 71),Z3319,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z772,Z3830,Z772,Z772⟩,(R u57 Z1244 57),Z2048⟩,⟨⟨(R u42 Z458 42),Z3436,(R u42 Z458 42),(R u42 Z458 42)⟩,⟨(R u1 Z814 1),(R (R Z3978 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2221 u111 111) u123 123)⟩,⟨⟨Z526,Z3574,Z526,Z526⟩,⟨(R u86 Z907 86),Z4140,(R u86 Z907 86),(R u86 Z907 86)⟩,Z1439,(R (R Z2408 u39 39) u63 63)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3052,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z703 u94 94),Z3716,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u56 Z1189 56),(R u50 (R u42 Z1732 42) 50)⟩,⟨⟨(R u65 Z415 65),Z3333,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z776,Z3859,Z776,Z776⟩,(R u57 (R u27 Z1251 27) 57),(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨Z469,Z3469,Z469,Z469⟩,⟨Z864,Z3992,Z864,Z864⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2259⟩,⟨⟨Z547,Z3613,Z547,Z547⟩,⟨Z970,(R (R Z4165 u62 62) u126 126),Z970,Z970⟩,(R (R Z1470 u30 30) u31 31),(R (R Z2484 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u119 (R u115 Z2626 115) 119),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z571 u28 28) u44 44),Z3619,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1017,(R u127 (R u95 Z1589 95) 127)⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,⟨(R u95 (R u71 Z748 71) 95),Z3763,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,(R u86 Z1219 86),Z1866⟩,⟨⟨(R u42 Z447 42),Z3384,(R u42 Z447 42),(R u42 Z447 42)⟩,⟨Z795,Z3864,Z795,Z795⟩,(R u121 Z1279 121),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58)⟩,⟨⟨Z483,Z3563,Z483,Z483⟩,⟨(R u50 Z884 50),(R (R Z4032 u62 62) u126 126),(R u50 Z884 50),(R u50 Z884 50)⟩,Z1432,Z2276⟩⟩,⟨⟨⟨Z155,Z2693,Z155,Z155⟩,⟨Z597,Z3665,Z597,Z597⟩,(R (R u86 Z1123 86) u94 94),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z3103 u123 123) u128 128),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z768,Z3783,Z768,Z768⟩,(R (R Z1233 u87 87) u120 120),(R Z1957 u118 118)⟩,⟨⟨(R u42 Z455 42),Z3427,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨Z802,Z3881,Z802,Z802⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u27 Z503 27),Z3569,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u86 Z901 86),Z4107,(R u86 Z901 86),(R u86 Z901 86)⟩,Z1436,Z2386⟩⟩,⟨⟨⟨Z184,(R u57 Z2927 57),Z184,Z184⟩,⟨Z635,Z3712,Z635,Z635⟩,(R u7 Z1135 7),(R (R Z1658 u94 94) u128 128)⟩,⟨⟨(R u71 Z368 71),Z3321,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z773,Z3833,Z773,Z773⟩,(R u57 Z1245 57),Z2055⟩,⟨⟨(R u42 Z459 42),Z3437,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u65 Z840 65),Z3981,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1337 u94 94) u122 122),Z2255⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z3577,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z917,Z4144,Z917,Z917⟩,Z1440,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z710 7),Z3753,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u56 Z1191 56),(R (R (R Z1762 u97 97) u106 106) u114 114)⟩,⟨⟨(R u65 Z424 65),Z3335,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z777,Z3860,Z777,Z777⟩,(R u57 Z1253 57),(R u121 Z2102 121)⟩,⟨⟨Z472,Z3508,Z472,Z472⟩,⟨(R u50 Z868 50),(R (R Z3997 u62 62) u126 126),(R u50 Z868 50),(R u50 Z868 50)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2266⟩,⟨⟨Z548,Z3614,Z548,Z548⟩,(R (R Z992 u28 28) u52 52),(R u95 Z1487 95),(R (R Z2486 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R u115 Z2644 115) u123 123),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z572 u28 28) u44 44),Z3620,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1022,(R u127 (R u95 Z1595 95) 127)⟩,⟨⟨Z334,(R (R (R Z3099 u122 122) u123 123) u128 128),Z334,Z334⟩,⟨Z761,Z3776,Z761,Z761⟩,(R u86 Z1220 86),Z1870⟩,⟨⟨(R u42 Z450 42),Z3385,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z796,Z3866,Z796,Z796⟩,(R u121 Z1280 121),(R (R (R u42 Z2141 42) u44 44) u58 58)⟩,⟨⟨Z493,Z3564,Z493,Z493⟩,⟨(R u86 Z891 86),(R (R Z4063 u62 62) u126 126),(R u86 Z891 86),(R u86 Z891 86)⟩,Z1433,(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨⟨Z158,(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z158,Z158⟩,⟨Z598,Z3670,Z598,Z598⟩,(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z3104 u122 122) u128 128),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z770,Z3823,Z770,Z770⟩,(R u57 (R u27 Z1239 27) 57),(R u56 Z2028 56)⟩,⟨⟨(R u42 Z456 42),Z3433,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z803,(R (R Z3958 u62 62) u126 126),Z803,Z803⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u27 Z512 27),Z3570,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u86 Z902 86),Z4111,(R u86 Z902 86),(R u86 Z902 86)⟩,Z1437,Z2389⟩⟩,⟨⟨⟨Z185,(R u57 Z2928 57),Z185,Z185⟩,⟨Z652,Z3713,Z652,Z652⟩,Z1182,Z1712⟩,⟨⟨(R u71 Z370 71),Z3322,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z774,Z3854,Z774,Z774⟩,(R u57 (R u27 Z1248 27) 57),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u42 Z460 42),Z3439,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u65 Z847 65),Z3987,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1339 u94 94) u122 122),Z2256⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z3578,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u27 Z919 27),(R (R Z4145 u62 62) u126 126),(R u27 Z919 27),(R u27 Z919 27)⟩,(R Z1441 u91 91),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u86 Z293 86),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u7 Z723 7),Z3754,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u56 Z1200 56),Z1765⟩,⟨⟨Z440,Z3337,Z440,Z440⟩,⟨Z778,Z3861,Z778,Z778⟩,(R u121 Z1268 121),(R u121 Z2106 121)⟩,⟨⟨Z477,Z3509,Z477,Z477⟩,⟨(R u50 Z873 50),Z4022,(R u50 Z873 50),(R u50 Z873 50)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2267⟩,⟨⟨Z551,Z3615,Z551,Z551⟩,(R (R Z994 u28 28) u52 52),(R (R Z1498 u94 94) u125 125),(R u57 (R u50 Z2497 50) 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2180590 ok2180590)
