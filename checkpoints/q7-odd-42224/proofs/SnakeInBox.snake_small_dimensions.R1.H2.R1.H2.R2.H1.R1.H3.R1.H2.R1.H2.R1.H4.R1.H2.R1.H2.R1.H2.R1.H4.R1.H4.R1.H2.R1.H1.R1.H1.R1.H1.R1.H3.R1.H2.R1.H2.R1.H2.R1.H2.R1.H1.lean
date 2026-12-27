import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s1723561 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1387141674337452052) (lf 140202699612319) (lf 116558702215196)) (node (lf 117108525670533) (lf 139100906021037) (lf 17114718383) (lf 117108525670533)) (node (lf 10671579287) (lf 7047012361) (lf 140204578824415) (lf 10671579287)) (node (lf 10920940896786848186376) (lf 48934106603545) (lf 3375425) (lf 10920940896786848186376))) (node (node (lf 1122313) (lf 4362543159) (lf 1859683) (lf 102266795671606)) (node (lf 819742003801809042) (lf 34638576148527) (lf 974899) (lf 819742003801809042)) (node (lf 53330676293649) (lf 15906513101) (lf 3285391) (lf 53330676293649)) (node (lf 103915460059301) (lf 1794139) (lf 3391829) (lf 103915460059301))) (node (node (lf 95118293049477) (lf 94905178124558541550665770) (lf 131407143526567) (lf 126456722931776)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 7986798679) (lf 7969822190145161560200)) (node (lf 1335331) (lf 1728595) (lf 3490073) (lf 1335331)) (node (lf 16040468655) (lf 53332555767885) (lf 3457383) (lf 16040468655))) (node (node (lf 7674638256168252833928) (lf 35738222026797) (lf 1941613) (lf 138553498501216)) (node (lf 121506572230805) (lf 106115557171377) (lf 16980599003) (lf 121506572230805)) (node (lf 11544076420) (lf 990910679573217428) (lf 3375413) (lf 11544076420)) (node (lf 12953460909) (lf 139103322218653) (lf 3441021) (lf 12953460909)))) (node (node (node (lf 10872832132) (lf 1499191) (lf 1843297) (lf 126454307012636)) (node (lf 954848893111279748) (lf 139101174472861) (lf 16040960233) (lf 954848893111279748)) (node (lf 14966579351) (lf 12101532535098593280008) (lf 140204511707358) (lf 14966579351)) (node (lf 58827831877675) (lf 6510288981) (lf 3375433) (lf 58827831877675))) (node (node (lf 1677860873) (lf 3825655833) (lf 1594332549051342882) (lf 123157516910646)) (node (lf 18143619768341) (lf 106115691405495) (lf 811059) (lf 18143619768341)) (node (lf 123705863954589) (lf 13758931085) (lf 3514795) (lf 123705863954589)) (node (lf 8707655931444491223180) (lf 6107586587) (lf 3359063) (lf 8707655931444491223180))) (node (node (lf 1433745) (lf 105015911211163) (lf 1071984270166769830) (lf 123159530176596)) (node (lf 120407194837147) (lf 7084410014100092207262) (lf 1900760) (lf 120407194837147)) (node (lf 11476983971) (lf 14430150867) (lf 3277083) (lf 11476983971)) (node (lf 12819226791) (lf 51132995575837) (lf 3309933) (lf 12819226791))) (node (node (lf 10403111059) (lf 8389107771) (lf 16980484331) (lf 2080894)) (node (lf 8117414157133615939724) (lf 869299194036617376) (lf 17114816699) (lf 8117414157133615939724)) (node (lf 6912663591) (lf 103367511432038939215151174) (lf 3506485) (lf 6912663591)) (node (lf 450611) (lf 8265136760400524181660) (lf 105563317338136) (lf 450611)))) (node (node (node (lf 10000343173) (lf 93696104703966975552176150) (lf 106389051217826615441096736) (lf 105564659515436)) (node (lf 30238650343447) (lf 1564735) (lf 15906709713) (lf 30238650343447)) (node (lf 53330676293663) (lf 1925339) (lf 8523849825) (lf 53330676293663)) (node (lf 102815948431523) (lf 123709622509781) (lf 3162443) (lf 102815948431523))) (node (node (lf 9664798852) (lf 4362543129) (lf 128658297348258) (lf 139650191573046)) (node (lf 84628054252196339615170568) (lf 106115691372719) (lf 2056403) (lf 84628054252196339615170568)) (node (lf 106113677893777) (lf 1712209) (lf 3211535) (lf 106113677893777)) (node (lf 1433647) (lf 14967070931) (lf 3539287) (lf 1433647))) (node (node (lf 2214731785) (lf 7010609527555859234970) (lf 7315742763) (lf 139652204838996)) (node (lf 837756402579759250) (lf 35738356260913) (lf 2056315) (lf 837756402579759250)) (node (lf 1351717) (lf 14698569875) (lf 3227943) (lf 1351717)) (node (lf 3288719405) (lf 139103322218715) (lf 3359091) (lf 3288719405))) (node (node (lf 1220629) (lf 8389140541) (lf 16980484269) (lf 1220629)) (node (lf 4228128799) (lf 5704818693) (lf 8389501021) (lf 4228128799)) (node (lf 100067236438178) (lf 122610110881943) (lf 3424567) (lf 100067236438178)) (node (lf 3959873587) (lf 1826911) (lf 1245208) (lf 3959873587)))) (node (node (node (lf 11074183301) (lf 855785096552530070) (lf 1013431976714764448) (lf 1409068)) (node (lf 47832447049751) (lf 69823350956091) (lf 130857454665904) (lf 47832447049751)) (node (lf 53330676293661) (lf 6241755205) (lf 3187075) (lf 53330676293661)) (node (lf 1417261) (lf 15101272277) (lf 3293515) (lf 1417261))) (node (node (lf 9887797112474236461060) (lf 12953526425) (lf 108203214782563847118798886) (lf 116561118134336)) (node (lf 119309428007061) (lf 140200686117023) (lf 137454121795762) (lf 119309428007061)) (node (lf 123705863905425) (lf 123709085556881) (lf 3326223) (lf 123705863905425)) (node (lf 4228243495) (lf 1810525) (lf 3490145) (lf 4228243495))) (node (node (lf 10805715085) (lf 9224218816401005428890) (lf 15906726115) (lf 138552827412566)) (node (lf 51129505521691) (lf 96716463925156082222497824) (lf 8255266875) (lf 51129505521691)) (node (lf 3020201989) (lf 12544200349672429731860) (lf 3506473) (lf 3020201989)) (node (lf 106114751783085) (lf 139103322218709) (lf 3449251) (lf 106114751783085))) (node (node (lf 1677893637) (lf 106115557187757) (lf 1648386740300103726) (lf 1677893637)) (node (lf 6375858207) (lf 6912925767) (lf 139104999932092) (lf 6375858207)) (node (lf 10920724719606016802824) (lf 999917328870719638) (lf 3359035) (lf 10920724719606016802824)) (node (lf 12550824099) (lf 140202833862875) (lf 94568469331996) (lf 12550824099))))) (node (node (node (node (lf 1204357) (lf 1387139474911428628) (lf 140202699579551) (lf 117658213859356)) (node (lf 702645114753925252) (lf 139100906021021) (lf 140203773485287) (lf 702645114753925252)) (node (lf 12819095707) (lf 12101460473105837752328) (lf 140204578824383) (lf 12819095707)) (node (lf 1400875) (lf 6510288983) (lf 3408193) (lf 1400875))) (node (node (lf 1677795333) (lf 466999) (lf 7181492323) (lf 105565330604086)) (node (lf 963857191877664914) (lf 34638576148511) (lf 1007699) (lf 963857191877664914)) (node (lf 87046200935750735069642768) (lf 14027432077) (lf 3350935) (lf 87046200935750735069642768)) (node (lf 130303739125925) (lf 6376104027) (lf 3424597) (lf 130303739125925))) (node (node (lf 112711552966797) (lf 94905178124558541550665754) (lf 1071984270166999238) (lf 138551351017536)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 7986798647) (lf 10404368998033204142098)) (node (lf 3422855203) (lf 5839167571) (lf 3522841) (lf 3422855203)) (node (lf 11745452199) (lf 68725987057749) (lf 3506535) (lf 11745452199))) (node (node (lf 1812127763) (lf 68723839311931) (lf 68726792478765) (lf 139653010145376)) (node (lf 103914654638229) (lf 869299194305118384) (lf 16980598971) (lf 103914654638229)) (node (lf 1368103) (lf 972894631594852500) (lf 3391797) (lf 1368103)) (node (lf 11879686289) (lf 139103053717709) (lf 3383707) (lf 11879686289)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 6510338141) (lf 138548935098396)) (node (lf 1237015) (lf 139100905906333) (lf 16040960209) (lf 1237015)) (node (lf 14966841503) (lf 181426532859980) (lf 140204511707326) (lf 14966841503)) (node (lf 10994520702001000833058) (lf 53332287332377) (lf 3408201) (lf 10994520702001000833058))) (node (node (lf 139273) (lf 532537) (lf 15772475619) (lf 1490998)) (node (lf 18143619768329) (lf 106115691405487) (lf 679987) (lf 18143619768329)) (node (lf 106113677910169) (lf 15906611405) (lf 3547567) (lf 106113677910169)) (node (lf 8707709976289488486540) (lf 14967087323) (lf 3408215) (lf 8707709976289488486540))) (node (node (lf 1433759) (lf 138001528610987) (lf 1908841) (lf 1736788)) (node (lf 102814874558611) (lf 9371810785588483047582) (lf 1900728) (lf 102814874558611)) (node (lf 15235080355) (lf 14698586323) (lf 3490077) (lf 15235080355)) (node (lf 16040452263) (lf 68725718556701) (lf 3285391) (lf 16040452263))) (node (node (lf 12013723795) (lf 33539064438813) (lf 15906726061) (lf 138553901154406)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 16846250171) (lf 8117414157133615890572)) (node (lf 56628540137507) (lf 103367511432038939215151126) (lf 3522869) (lf 56628540137507)) (node (lf 483379) (lf 9298167940976811344028) (lf 116558433779736) (lf 483379)))) (node (node (node (lf 11074084997) (lf 105015777091751) (lf 123710025179297) (lf 116559775957036)) (node (lf 47830836387863) (lf 35738356244535) (lf 15638077617) (lf 47830836387863)) (node (lf 18143888220177) (lf 15705260236) (lf 8523849793) (lf 18143888220177)) (node (lf 129205167038635) (lf 14564384981) (lf 3195211) (lf 129205167038635))) (node (node (lf 10201669764) (lf 106115288719513) (lf 1892455) (lf 105565599039546)) (node (lf 84628054252200188107194376) (lf 106115691372703) (lf 2056371) (lf 84628054252200188107194376)) (node (lf 123705863938193) (lf 6510223377) (lf 3244303) (lf 123705863938193)) (node (lf 3288719399) (lf 14967070875) (lf 3277149) (lf 3288719399))) (node (node (lf 3288473609) (lf 9224227824150620029098) (lf 7181459499) (lf 123159664394326)) (node (lf 981871590655615122) (lf 4362592317) (lf 8523849851) (lf 981871590655615122)) (node (lf 3020202019) (lf 981902380739747986) (lf 3375401) (lf 3020202019)) (node (lf 4362477615) (lf 139103053766869) (lf 3391859) (lf 4362477615))) (node (node (lf 5704425491) (lf 4094009373) (lf 15906480301) (lf 5704425491)) (node (lf 2080595991) (lf 117111747289221) (lf 14020088513050138345532) (lf 2080595991)) (node (lf 126455515504802) (lf 999917878962176198) (lf 3473719) (lf 126455515504802)) (node (lf 12550856883) (lf 69825498701911) (lf 126454038577176) (lf 12550856883)))) (node (node (node (lf 13221666949) (lf 855785096552431766) (lf 1013431976714698912) (lf 126455380754476)) (node (lf 10256777044239291965458) (lf 35738356211759) (lf 129757943038128) (lf 10256777044239291965458)) (node (lf 35736342700049) (lf 7315497029) (lf 3195139) (lf 35736342700049)) (node (lf 90673421238059478307651620) (lf 14564368537) (lf 3342667) (lf 90673421238059478307651620))) (node (node (lf 95117487743109) (lf 105565532897432) (lf 108203214755541699262988326) (lf 117660629778496)) (node (lf 6789122479188201341064) (lf 105015911309487) (lf 8523800679) (lf 6789122479188201341064)) (node (lf 123708011454617) (lf 14027432081) (lf 3211543) (lf 123708011454617)) (node (lf 7449600047) (lf 53332555817045) (lf 3514795) (lf 7449600047))) (node (node (lf 11879456905) (lf 9224227823600260169882) (lf 15906726059) (lf 139652339056726)) (node (lf 85837127663781805736280084) (lf 106115691421881) (lf 8255135803) (lf 85837127663781805736280084)) (node (lf 303109) (lf 12544182333624451366932) (lf 3522857) (lf 303109)) (node (lf 11879702701) (lf 123709890928797) (lf 3187075) (lf 11879702701))) (node (node (lf 5704458261) (lf 106115557187741) (lf 16040943847) (lf 5704458261)) (node (lf 10805829783) (lf 1753287) (lf 139104060407996) (lf 10805829783)) (node (lf 10920940896786848202788) (lf 1777753) (lf 3391803) (lf 10920940896786848202788)) (node (lf 12550824083) (lf 140202833862871) (lf 100066027552796) (lf 12550824083))))) (node (node (node (node (lf 1335429) (lf 1387141673934684180) (lf 1008928926708973726) (lf 123155772080156)) (node (lf 954848893111279762) (lf 106115557073053) (lf 140203773452463) (lf 954848893111279762)) (node (lf 14966579355) (lf 12101532535097922191368) (lf 140204578693311) (lf 14966579355)) (node (lf 32438747504683) (lf 53332287348761) (lf 3440961) (lf 32438747504683))) (node (node (lf 1677795333) (lf 3825655833) (lf 6913024035) (lf 116560447045686)) (node (lf 963870386419851410) (lf 69823216705591) (lf 1007667) (lf 963870386419851410)) (node (lf 87046201075363972919820304) (lf 14832738501) (lf 3449251) (lf 87046201075363972919820304)) (node (lf 130303739076749) (lf 6241869851) (lf 3490133) (lf 130303739076749))) (node (node (lf 148437157003280) (lf 94905178115550791936065562) (lf 1071984270166999206) (lf 139650862661696)) (node (lf 10404369013426501148690) (lf 140200551833775) (lf 7986667575) (lf 10404369013426501148690)) (node (lf 11208532131) (lf 6107603027) (lf 3195163) (lf 11208532131)) (node (lf 12819226795) (lf 53332555767837) (lf 3539303) (lf 12819226795))) (node (node (lf 10134659219) (lf 4094124077) (lf 68726792233005) (lf 1884262)) (node (lf 103914386137229) (lf 869299194305118368) (lf 17114816747) (lf 103914386137229)) (node (lf 3691307043) (lf 990910679573102740) (lf 3424565) (lf 3691307043)) (node (lf 12953460881) (lf 139103053717661) (lf 85772107743256) (lf 12953460881)))) (node (node (node (lf 4630585349) (lf 93696104730989123407855654) (lf 53332690051105) (lf 139648446742556)) (node (lf 30238247673875) (lf 864795044787617948) (lf 16040927441) (lf 30238247673875)) (node (lf 1318945) (lf 1794253) (lf 140204511576254) (lf 1318945)) (node (lf 102816082665643) (lf 5973385241) (lf 3457353) (lf 102816082665643))) (node (node (lf 204809) (lf 4362543129) (lf 15504007331) (lf 126456051843126)) (node (lf 48930482233367) (lf 106115691405471) (lf 13651140118577370775602) (lf 48930482233367)) (node (lf 123705863954585) (lf 14832738445) (lf 3178765) (lf 123705863954585)) (node (lf 8707709974640019669132) (lf 16846135515) (lf 3473751) (lf 8707709974640019669132))) (node (node (lf 11678236816) (lf 138001528610971) (lf 860263) (lf 126458065109076)) (node (lf 120409073885339) (lf 9371806279240076607646) (lf 1769656) (lf 120409073885339)) (node (lf 15235113123) (lf 14698602707) (lf 3522845) (lf 15235113123)) (node (lf 16040583343) (lf 105181121531399715726917660) (lf 3309935) (lf 16040583343))) (node (node (lf 14161207443) (lf 4362575917) (lf 139104127639725) (lf 139653412798566)) (node (lf 2214846491) (lf 1613893) (lf 16846119099) (lf 2214846491)) (node (lf 56628540203047) (lf 103367511405016791359471638) (lf 3359031) (lf 56628540203047)) (node (lf 417827) (lf 9298154428528259072156) (lf 117657945423896) (lf 417827)))) (node (node (node (lf 10000375941) (lf 105015777091735) (lf 123710025113761) (lf 117659287601196)) (node (lf 47832447000599) (lf 35738356244527) (lf 130857723297968) (lf 47832447000599)) (node (lf 35736342732825) (lf 1679437) (lf 8523620417) (lf 35736342732825)) (node (lf 1053937981860438178) (lf 15101272279) (lf 3244363) (lf 1053937981860438178))) (node (node (lf 1155085) (lf 12953526455) (lf 57731273252903) (lf 123157785346106)) (node (lf 101715094462613) (lf 140200686117047) (lf 1859795) (lf 101715094462613)) (node (lf 123708011454621) (lf 1513262256791060496) (lf 3260687) (lf 123708011454621)) (node (lf 7449485359) (lf 14698569883) (lf 3318163) (lf 7449485359))) (node (node (lf 5435957257) (lf 9224227824150620029082) (lf 109412288176133265261609002) (lf 1753174)) (node (lf 1286173) (lf 4362592289) (lf 8389615675) (lf 1286173)) (node (lf 303139) (lf 1744981) (lf 3408169) (lf 303139)) (node (lf 4362477613) (lf 139103053766813) (lf 3539315) (lf 4362477613))) (node (node (lf 1946361877) (lf 8389107757) (lf 139104127393965) (lf 1946361877)) (node (lf 4228112411) (lf 13691822212) (lf 139105000063196) (lf 4228112411)) (node (lf 126456052433063) (lf 972895731106496662) (lf 3506487) (lf 126456052433063)) (node (lf 12282388643) (lf 12913288357932669026334) (lf 138548666662936) (lf 12282388643)))) (node (node (node (lf 13221798021) (lf 855784546461073558) (lf 1013431976446263456) (lf 138550008840236)) (node (lf 118207768879251) (lf 35738356211743) (lf 974947) (lf 118207768879251)) (node (lf 53328528744465) (lf 14027432133) (lf 3227907) (lf 53328528744465)) (node (lf 90673421238059478307602444) (lf 15101272217) (lf 3178833) (lf 90673421238059478307602444))) (node (node (lf 95118293082253) (lf 1531963) (lf 108203214782563847118569510) (lf 123158187999296)) (node (lf 7969822190145161576596) (lf 105015911309471) (lf 8523800663) (lf 7969822190145161576596)) (node (lf 123708011454609) (lf 15101206673) (lf 3375385) (lf 123708011454609)) (node (lf 11879702695) (lf 68725718605909) (lf 3228003) (lf 11879702695))) (node (node (lf 14026940553) (lf 1548349) (lf 16040943787) (lf 1835104)) (node (lf 85837127663781805736230924) (lf 106115691389105) (lf 17114833147) (lf 85837127663781805736230924)) (node (lf 11544076450) (lf 12544200349672429617172) (lf 3244331) (lf 11544076450)) (node (lf 12953460911) (lf 139103322218701) (lf 3219847) (lf 12953460911))) (node (node (lf 5704491029) (lf 139101174472891) (lf 17114718443) (lf 5704491029)) (node (lf 12819112095) (lf 1884359) (lf 2089087) (lf 12819112095)) (node (lf 10920940896786177097736) (lf 53332287348821) (lf 3440955) (lf 10920940896786177097736)) (node (lf 837769598262853778) (lf 140202833862815) (lf 102265050841116) (lf 837769598262853778))))) (node (node (node (node (lf 1335443) (lf 1387141674337337364) (lf 1144036915530088606) (lf 1277980)) (node (lf 954848892909928580) (lf 139101174472877) (lf 1144045712696983726) (lf 954848892909928580)) (node (lf 12819095703) (lf 12101532535098593296392) (lf 140203773386943) (lf 12819095703)) (node (lf 32438613270563) (lf 5973401625) (lf 3547567) (lf 32438613270563))) (node (node (lf 1677860873) (lf 4362543159) (lf 7181459491) (lf 117659958689846)) (node (lf 1253401) (lf 96114251522628260181950494) (lf 811091) (lf 1253401)) (node (lf 106113677910173) (lf 15906480325) (lf 3482023) (lf 106113677910173)) (node (lf 6936768500368374268044) (lf 6376087579) (lf 3539285) (lf 6936768500368374268044))) (node (node (lf 1302673) (lf 105016045559963) (lf 1044962122311188646) (lf 117661971955796)) (node (lf 102815008792731) (lf 140200551833759) (lf 15638143161) (lf 102815008792731)) (node (lf 11476967587) (lf 5704933395) (lf 3244315) (lf 11476967587)) (node (lf 16040452267) (lf 68725718556749) (lf 3506539) (lf 16040452267))) (node (node (lf 10403094675) (lf 4094124061) (lf 1639370194860736556) (lf 2064508)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 17114816731) (lf 6936696433977169445004)) (node (lf 6912598055) (lf 1761367) (lf 3473717) (lf 6912598055)) (node (lf 1466419) (lf 139103053652125) (lf 100065759117336) (lf 1466419)))) (node (node (node (lf 4630814725) (lf 93696104730989123407855638) (lf 6510321697) (lf 100067101294636)) (node (lf 47830433718291) (lf 1135011022429847708) (lf 16040927409) (lf 47830433718291)) (node (lf 35736342749209) (lf 1925325) (lf 140203706269886) (lf 35736342749209)) (node (lf 129204361732267) (lf 6510288921) (lf 3490121) (lf 129204361732267))) (node (node (lf 84122371432581) (lf 466969) (lf 15772442787) (lf 138550679928886)) (node (lf 84628054252200188107210772) (lf 140200686117051) (lf 2056419) (lf 84628054252200188107210772)) (node (lf 123708011454623) (lf 8707854109071898083468) (lf 3162383) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 14832853147) (lf 3490135) (lf 8707709976289488437388))) (node (node (lf 1187857) (lf 138001260044443) (lf 1908967) (lf 138552693194836)) (node (lf 120409073868947) (lf 1581121) (lf 15571026104) (lf 120409073868947)) (node (lf 8338730055520019054755) (lf 14430134419) (lf 3178785) (lf 8338730055520019054755)) (node (lf 1450033) (lf 123709890978005) (lf 3482023) (lf 1450033))) (node (node (lf 14161240211) (lf 4362575901) (lf 16980484301) (lf 139654889193596)) (node (lf 2214846487) (lf 5704884293) (lf 2072701) (lf 2214846487)) (node (lf 10847144912193109418018) (lf 122610110881991) (lf 3408183) (lf 10847144912193109418018)) (node (lf 417811) (lf 9298167940976408625308) (lf 123155503644696) (lf 417811)))) (node (node (node (lf 13221601413) (lf 855785096552530086) (lf 1013431976714764496) (lf 123156845821996)) (node (lf 47832446984211) (lf 35738356244511) (lf 130857723101360) (lf 47832446984211)) (node (lf 53328528777241) (lf 7315529805) (lf 8389402689) (lf 53328528777241)) (node (lf 1053944579064422562) (lf 14564384921) (lf 3260747) (lf 1053944579064422562))) (node (node (lf 24740957921293) (lf 12416639129) (lf 108203214782563847118798918) (lf 1523770)) (node (lf 101715631349909) (lf 140200686117039) (lf 1728691) (lf 101715631349909)) (node (lf 106113677861009) (lf 15101206733) (lf 3293455) (lf 106113677861009)) (node (lf 7449468971) (lf 9224371956933029675162) (lf 3342687) (lf 7449468971))) (node (node (lf 9731940489) (lf 9224227824150619963546) (lf 16040960235) (lf 126458199326806)) (node (lf 18143888236565) (lf 4362477601) (lf 8523833403) (lf 18143888236565)) (node (lf 368677) (lf 12544200349672429731908) (lf 3457321) (lf 368677)) (node (lf 3288702993) (lf 123709890928845) (lf 3252619) (lf 3288702993))) (node (node (lf 46731190542357) (lf 8389107741) (lf 1957999) (lf 46731190542357)) (node (lf 4228112407) (lf 14228693124) (lf 139105000063164) (lf 4228112407)) (node (lf 2617548809) (lf 999917878962077846) (lf 3522871) (lf 2617548809)) (node (lf 12282388627) (lf 123710025195735) (lf 139648178307096) (lf 12282388627)))) (node (node (node (lf 7231862348606289805445) (lf 1515577) (lf 1013430876934635680) (lf 139649520484396)) (node (lf 118209782210711) (lf 69823350956087) (lf 974931) (lf 118209782210711)) (node (lf 53330676293657) (lf 14832771277) (lf 3252619) (lf 53330676293657)) (node (lf 97318390292645) (lf 1008925627905638552) (lf 3375445) (lf 97318390292645))) (node (node (lf 112711552868493) (lf 67624193450027) (lf 108203214782563297027211302) (lf 1572928)) (node (lf 7969822190145161576584) (lf 140200551866551) (lf 8523800631) (lf 7969822190145161576584)) (node (lf 7084274890716363292816) (lf 123159329734800) (lf 3408153) (lf 7084274890716363292816)) (node (lf 12819243183) (lf 51133398294557) (lf 3359079) (lf 12819243183))) (node (node (lf 11879587985) (lf 4362575931) (lf 9224444023324234498218) (lf 126458870415456)) (node (lf 121506840682651) (lf 106115691389089) (lf 16980599019) (lf 121506840682651)) (node (lf 11074289796) (lf 990910679573217476) (lf 3457325) (lf 11074289796)) (node (lf 106114751766673) (lf 123709890863261) (lf 3416479) (lf 106114751766673))) (node (node (lf 5704425477) (lf 103916399599773) (lf 17114718439) (lf 5704425477)) (node (lf 14966595743) (lf 4765294601) (lf 8523735135) (lf 14966595743)) (node (lf 10920940896786848202760) (lf 5973401685) (lf 3277119) (lf 10920940896786848202760)) (node (lf 1387141674337452068) (lf 140202699612375) (lf 105563585773596) (lf 1387141674337452068))))))
set_option maxRecDepth 524288 in
private def p1723561 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd141d18358824b01ec39040358a9e049200fc0dd06ba00d4176801e8a330d141dd8358833b1bd42aa4039833a066c01c81890a3214b2159c23505d60b9415987028eeb08d426547738dda158c38047718a4e06023b7c1570c311db608f81150c0914f62d4853c8a6b0e2c03b83c506b1103604a8343071615842b485a90a82169429a840d06b11bd633986f48ed70a1c3a847678c1a1d9c304476988de0c4a3b3c44f08fe132c16d850a8ecb01ec1004763895e14223b0c44f09951d4627c84fb09be138423a83128dc71c4c29a829107e214320b2c0b10ada1b8a0a9c16502a605f2375c44f09911af625f820c8bbf12c41b045dd84fe14e22a3c1910a8e0c4a2edc1fb0ea20c4a2e0c1e90b8208042ebc6730add175627683b68ba707cc15f86bc8b7713b42dd82548b9f07cc15f84e904a5076613c81d903be0aac02680c704a1171e0fc82588b8307a410745bd83d208322ddc0cf001116d60d5858788d60c4a2a5c27f0a9509860f882608a6b131429a430b8b6a0c2a022c5b5008910a62eb84288aa3175c2a840018bba0002297c5db0a5d156e2c3855a8a6f177c29b457b8bbe15ea2d7c5bb0b5d163e2dd858e8b33173c2e0458d8b9e1632256c5d5095914de2e984ac88ab171c22a44298b7a10a2185c5990615011629b80448a5f14bc02245338a660112358c7610dd5152e0f9854a84c309843584535870214d2350c3d70d411d860f08748835b11b40d642bb83e60aea371c1f10dc51cd60e387348ebf0ad41744535868602541b5451b8a6a0112000c51b0001178e0b4817c8af3178c2bc40fd80be03f22e8c5e30ba11d760f181db00991d6e0c882528a8f13ac129451d800214742a34759813e08623abc4b30a190eb61d683ab0a191ae635c82008eab0cac19681aa8ea707cc3a8c4eb0326094a3a7c47d0a151d3618f832b092d016e02d801e8e8f13ac22b850a8dd709ec3a384e9055e09ec0ee8591018e094412a81f90e6a142a2e5c47f0929153e022852f0bb6153a166c049008e0b3229ac5cb0a69095e23f86eb0e61094612b84b304a11d2e0f486f2875f0eb41d782548e9309e43a3c2af05cd1d16368804d03b20b9a3a1c55702f51d062ab82028e7f0d0c1ac473d8032021a39dc2b30562013239cc1e90d31159616282c700990fbe187856487d70d0c1b6430d87de0c341f547378942127c395473588ba0652399c1eb04d20812398c47f08851cbe33684c30c611cb632d84c50c611cae100869d06b11ca613886448e4f01d4391459b8b360c2a392c38b00f61c8e059856304011c860f5825f04010cce19983068cef108c21286768e3f0f0c1ac471d89460d6238dc091011a1a12348c2690d211c6611682068e2f080c35cc4ab06b1155e35c85568b4713cc2d183588e2b0e542664713812a1314107470383be07640264543871e1c0a295c52b0a8514c629880448e23158c059470f84721a32350c4b1083e0c741af45278a4e155a2cac5950615168635085a0881b1034057470d8716047c057470b89ba19a2384c337083d1c1e11c8705872e1332381c1170dfd1c061c686ff805a02ca37ec2370df70e7426646f9851613ea37bc1510405165e03d835a8a430c2c29085968a8316ec2a046f584ca1bd20d6c281032606b237ac1eb0d311bce261816904191a5e14282e305d60ae434b46f182d211340be46ef87b20e641b246ed80f6081a2d4c5e30b5105860f982a904a905760ae800502c115fe13a81fe88f70ebc06942a7808a0a9c29a85cb0afd10ae23d842b08850fde1fb834d06e51bae257850a8dd31374360459183ca077402641c180be070402645198a32164418546e783d6097c0ff40d18206034236ac46908de1b52372c34306d5176626b82408b4717842ec85a28dc712fc152820e8a970aec02680c7057a095215dc18d0576094a294c5290a951b8616082c300991b7e1fd850c8dbb064412c42ad89c613a433742ab85560ab236dc28309f11b6615f82188daf137427c46d589c20c4a369c3e5051213e2368c2b705720132367c69d06b51b3613682710c391b2e34e82048d9307ec0fc80088d8f08e4266413f882e107c07f813e8d8b0b1c10c46c3864e0c9427a46c188fe142a35fc4dd09e91af6274825a8d770ad428542ad855a013207ec1bf01fa013235cc5270acd1536295854c8abf173c2af46b788e213da340c4df0d0114ee29d85458bba151235ac6730b051ace26e85088d630a4c34446af8d0e154a082c10501a51ab61c984cc8adb15b42f1853c8b27011418585310bba164a355c3e509f11aa61ec83608b7316ec2dc46a786920dd22bbc52b0aed15c62ec85708ad714ac2b546a586920dca245c48b08351a8e05885638ac61a862ef853e8d3f0ad4286469d8b4a15a234dc239099517462e884ac8a7300f40d74523808a148c29c469982ae07fa34bc13100991a560f584f304021a4e29285e08b4b14a42d2469183d608020a3c1af0356051c0cb468f846e1a361cd84cc8d170cf420d45bf8bc616fa344c4c3044e07540b482d9041a1604343c5e30ad91a1600080450a361774298451f8002147628f851c8d0707a4100468187a619fe1f183128cfb0ad415f828c8cf7177c2d04679808e0124164467780020c2c28e85d70b2919d61ec84f48acb0c441f645258a4a1592339c5df0ac519c609981290099) (ReplayFast.packedGroup 6 0x16d615a850e833707540ab819a8ac7088c39c454789c61b6a13fc3e109f109360f4822103fd06961ca82fa8323192c03d85f08207151c13f8191034a040c0d1c1d90345040e0c8827f049a040c12880c70eb909362a3827f032206940d1c4730355040e07e8547034609fc0d2810309d2093407483df0ac6161e28b863e8ac718f428986628a8f09fc00286c90322069418985c7018e1ed400286c90b0d12760ec85b4885f09fc00286c9032207640d285b48597158c05741a3834a064400286c904fe1e2c0d581d90eba040c06384e303460ab4128864301fa03a41ef85150cc10966254849d041900060398000834b0014364827f008606942a341c989c61aaa081c1f9032209fc12982590206069400286c90eba16d20d2c191000a1b2413f81f9008600f418982ab0dc210bc2e384eb0206152c16581c9039a069422f45b5835611cc2da47b58eba06aa36ec39705f51af626e833389ee0cac27c402b80560cca152c2a50d79170603a85c08d9309fc06684ed0d921b723a2c28501d200f43a247b380f60d620aec19902b91256288862e8643126419084948b9b13a43ef4045808a17323d4c2eb05ca0794368474f89ca1d3a399c33f092d1c5e33d87168b8f13ac2e3469389aa1ccc34984f28f2b11bc23483130a9f0f5427c44af87aa110e2348312885b11a427b41b58cd20a7c315415582b6055428f41718892110c257842d0d7606d40b841238a9e048a352c29105261434274863681430d2435287b30212040400180a08f27120424a478b88e6161a3c1c3c500fa0d0c1be872a8bab03342ea477b8e160f4c27a419f80ee067a319c2230c65089e113878281c708940714773844a1ea2092c22d02491aa61a486a88d4708a43da40df898a037a319c1e90f1516ee26187948b5b08bc3b945a184de1eea2a3c1f90a8d15de11286a28aaf0e2c3db452184621482067c4ed019d14e6138863286a30a1429c42a988e218620d1c4eb06a105260a4817283431c4c2bb84ac833f0f2c2d041958aae07fa069c22301a5037e10885ad0ae60db42cc877a81a705a42268792802700ec001801d002606840cf81a304aa018419780df01a5033e06781fb000e000c18885bb032a09620b0c2a909c605823acc73b0eb201320b0c27d03e6058403482188fcb0a241f384fa8fb306bc0d48279032d07163ec81c48fc713a415f850a8f5711dc3d547e183520a3a3eec10b080910de1b487a1086d07163ee85e682030d8c1b0832505e901a60348100832b07140ca47df856e120428547dd844217a22fac5110be91f6611687d90c4517ae2f587db0c920e1432347db87160e0432945eb8bd617bc1be85ec8fb308942f447d78a3615242c980c309b2090a242c11f04621212080c101014501e603c802501651aa61c886a88fab0fe43e9c4e70a1902f601880be802302f400880be8fa308ac11785e88f9f08ac11186228f9b0f2c3c0415f8006001c0af47cb80fa01d42f547c984ee09bc321479186920e441ec8790890b00b41c780b286a313b418941c9838a07240a7406786a2019c1db43a7856a0b8a0e0c3a70a3a03120dac485056e142a0d9c1b5036610e2093c131024e013207fc2b505ca0b8c07f81c08f8f0fec28447c58ef60da23e1c34907260d82351c381012a07a403d86a30ec91e4e2618095070e0be42d6836d0956129c1088793087516b626185b10b5a15dc2cc8211095210ea3e0c44f0f791efe1fd837306ee12c41a780a1020e14323dec47f04ae1cc4224842d039205c23ddc22d00ea045438887188f730ad41748757856a164424786c58d76143c25981090d8903fe07d80ff0ead0ace0f082b305c604c439d47b7868601ec38f47b5805a07a426181690de215b40ad81550e351d5e3ab82188f670dd41b9810900ca02823d8c34306d11ebe1b484a7086d1eb61e983608ee701ec3b947a983d201ec20687648113022423687a88f570fc428447a98ea211d409f45c1845e081c2b18542811313ec27b83d507ce1e8a042c085000602222b6c2110ada02c22d5c3c5051b0d0c1ac83690cf616aa09fc3d50625038e03d85c08107038c09f8083051a012402f8007032e057c0d447a781fe101a2d0c11506b2168405747a58ba215823d1c4df06250dae1b5853d015d1e0e17c87828f4316bc2e1479f871607a403d82250e3e1a74100479b823e08b4392463384d218ca367c3930d49165e0e4800f8396142a006c1c30f35002e03c800b016614fc339867b0406003c2cb400b80160034367475b83f21d6a3cec1fb019609523cdc14903291e66264844f05f91b3e36782028f2f08d4266479582d21bcc21e87938b3215ca3c8c35f06c21e3e00d82f48e130f5c384406b80d602923c6c093011e1a123c1c4c3089a1e3425484a70de61e0c1b4478d898605a4113843b0b8a170c2bb85af0de612ac1b4478b8d32055c2b385270de10b9e0f0828505cd1e261c4835d0a320bbc2c941d783ae1c6a3c3c39509911e161188077022a1c023c1c5af0ae91e061c0873e8eff08d415a82e48efb0e2c38f453983be14e2151c1f101220a8a3bdc4a70875172623e84e50a11119e0f886f28617119c18585c88ef30ad410c4777823614ca151c2a3041d1c0e0eb81808deb07ac3b2452d8522142a290c027023602ca1d1c3a306330d6418c835a874714842d983cc85db)) (q (ReplayFast.packedGroup 6 0x632156c0130ec1068e33680e18982196a009c0e105760dec009821f093e1284156807b0eca15a42d281a30e3e093c1b241a3814e038411d82cf0576131c17981a286cb087c156807b05760dec25080130eca15a42d2849f0e560ee405380e1047600ec04d85350cce137427c82890ecd0d4632f84c30c51038611a80e10c7d0bce3c3865c81c3038415d82f306730e540c642f38cba0ab42508013043e1d942b4854100f61212070c0e105760dec24f807b0942004c10f872b098e00ec17983c301d20c7e0d2865c85e70aec263803b01d211fc17d866706de1aca070c2350576131c070803b0c720c7c07481a505e50c7e07082bb098e00ec053864f09ba03a423f81a50a120dbc1cf419582ae07540ca42f38a2e192215dc2bb0dd6095a16fc66b098618ba163c6250986193215dc2350c7e132401d844f0576145c17e818d0cba08561fd837306ee12c410a86de85771324227803b0026087c25082ad0eca15a42d2866705760ee434e42bb89ba063435f848908d214241ff8768855b0384325410389421c9a070c0e102060e4c0d1410381c21bac08180a705fa028411a863e84af1994127c4c30c55040e1258235019b0334081424b8c76130432041ab87b21e3a0d1c63f046a06aa070c24b07320e4c26380e10076093c28b81a2849f0b3c053823b05f603a2125c0e10076145c37582fd031a09261a4837304270fec32e41d98c06130430441ab8c56131432a40e1859e00ec053823b01c2131c1c982fb01d20632070c03b01360b3c053823b0cce137426481ab0dd6038417e850b042a0b1435381a307b219d427c849108e2107c338867c8357026c01d82cf014e08ec33384dd08121bac0d582fd035b038435382150a1506ae26e80e10a161424163840507a6069e1a5878e8347197c2608652831b19542608664819b130c06641038c5a131432b40e984ae11fc10984488197032c32c40e78c2a130430d40e18992137423e848909ea1dec33f40cd8982189a065c4c10cd502861a480a106e9031e07b82a680b700b4391404389ba13a400d404184ba1ada01ec6230986190200cc5fb09861822009c09b014e06b4009823b003200cc01e826904ea18dc30784e9055e130c285847f0c3500f604d80330c5e187426182650cd618dc27482af0d8100ce30f82750cdd00660d680190c6e09a43334019814e004c11d825d0136006427482ad09d613b413b83130c1a10bc021803d05be0b7412582ab00b600ca01ec4ed09d60c4c021803d049e127201ec0cd04a100660538013047606b412e809b0082031c15782df05ba19bc13b82ab0c1a00f4217803300b6092407480e7065600641a84033801200cc0658061063e03a2063c041002606b412e80e10a16199c13b80c70bf6130c23f8608818f029c11d80c7031a03ae09386b081c3097402080a7002608ec0d6809b0cde09dc30680c7019b063409382e6818f010c0d1405b8086069c3aa801901d501060538013047606b404d8041055e19a2020c25d0076143402083b307fe0eb42008251031a016c13b80c7024e1d12063c5fb098a180a02dc62f098a1962020c50b04ba016c13b80410bf60c4c26184830c1101062ed875b00120c4c02081930e8e07640d5405b8c5e0c4c26184830cd500ee04d8668802706b411a801b00261b3432182750c21006e31b853904be190a009c1ad046a116c04d81c904ba07cc27482bf0b9e040c12a879d0a960334063800900761d4c00d80e1064a0cac18f801300b6177200dc25d035a08d422d8103013607cc0e482bf09d2095406687530f3a00242a5803b018e0aec10f849f0942143417983650c8618e403d84730672080c2b485a50efa006c31e433982a21d742ee401b8ce20ce4075801b065d0d96138866685e702043e182f307321012179c08105e60d9222dc7c90c1609c42ff41c98e5219ba0d6c25d043e026c38584f90772116c0d6863704ca099c2fc86ab0c261dbc29d41ad88b6097404d80a7035a08ec38584f7066613e410f81c9055e1d1c1d741c981361c2c12e84f90772187c0ab82730c1a072429d865088b7097404d870b0d6d0ebe1d68312835b13bc12e809b046a0ebc136826f04be06b431b82ad04ff13e419984f704fe0f44189846d0bf10ebe12e864509ba1af427c84f7075e0c4c236845b0c22173c1328636875f0eb41ea82bf0bfe099c31b41ad89de097404d826d04be18dc15681ad0c3e0af627c833309ee0afc2e783ad08b60c4a0d6c09b09de097c31b82ad04de097410f82bb075e0afc15e860d0cc6013401e87bb0ca20e2c27c807b0136183424f84a107721fac1ea87b30626169c0d6856b0ded1eee30683e50f750ebe12f863703e613bc156825d0eb613bc12e826d04de097c31b82ad04a61eec1d787eb0ea61cd4285861e8ea71d4c18947eb8d7a0f9c30647bb89de0ab427c470d80f608b4386436186be006c1b0478f86be0d84361878e8a77128403d853b0d3b127c1c687b28bab0d342ea409b8f7618fc25d84bf013514ee34e820281371994315844f0ee9018e03180c30a76026a393c1150e4d1eee25d87bb0cc91fa627186368f77145437587bb0fcf0e5432e47bb897a19520cac4a1032a06021abc2ef06ad1ede13e84f68f6b0254071478b85f20da239cc1170e4d1b6e0ab8206854b07c415246c981160de22e3c2230e95) (q (ReplayFast.packedGroup 6 0x6ac1a5803287d701d430343358e22081a163c6b70bf109fe23284630b3506d6297859d066905e628b8628824711cc24d40ed87321baa050c393014102de2f884fd059e0b1c05b80d78dd6199205bc5f10aa213f416781c30a26199c347862b03d20fac0da83d904fe102416385c70ade19cc2bd85ab0c6e135c121824101ae11c433a84df09c2177c37d80b70625035e2e385730a4e15bc339816903d218643b781d50d120614103817901da035c09145ab89c6176c33a828108d21dbc3b4820700e2121205bc0b70e1116862eb85c68aa3004c0b7864a858f0e740e1406f80de0b1a2a1c07d04de1a0a1bec283050217e2000c07f00010d9626e83648497004c125418d86fa0632250c26d094111b6260846c83b3004c0ec434789820d1a125c37d0495120e1158482898b13143da453984d21a4a071c01301c50ea626083a888b3004c2de436989c61eda0d2c1a50f310ca619483688853027c02643a389460e8a0dec47103790a7e2e786028533116421841a183d618da0c4c1e90ec905be1e6854b04fe0a7c03d8539071a00b42d0863703d61c8c08a860707c2116c14f8539079a152c13f807b005a0e342d0863703d61c8c08a82d709ae0a6437a85610af2090412185670a4e046c087876f0c3216ac0bc8185030e0624225844d0a86146c3c385510852152432a816f018606822d0c4e30b9e176c30382810ede168214fc3cd0a9614e42f8839d0dfa1bac332827f0c560a7c0f4874b0ade19cc126868309061dbc03e82a90baa181a2edc4f709f20ccc23483d1062517561f086f884ff097c3f4825d04de09b413f45cf87c2151a2d5c02d0dda16b42b382d70ee1152e28986668a8b034c3154543821e1dda29ec02d02fd14ee1ee84f48a730f3410f82cf0df61f421f5c2210c550ea61a1837f0f150d1e1bf82f907d61e8421e432d87520d1c06241c78eaa0cb43a681c7028d14561f5853d01610e8e1d1871c89db0f542ea41b9837210e2275c53f0a8512fe2a28530897b01ec1168700895f055c2d644a1845a07540ab82d90d6a1c62061c345068e030a1e6c5150cb90e9618c83a5079910be21784f8893f19cc38b43b583de0ed224ec28b0d6d12161a587ac876b01cc1da448384da1a62236c383089a0be43e2445b85161d42217c4af09ed100635b8618876b0d1c395439f80fa1a0a1b4c01705e90ce6080801d06c507660f581d885bf0d041b442c7876a0d4a125c07d0b55070e31f81c30cb907663d286e681130a2c04441cb89c60a0c3ca84f68387145433441bd89c60b7a0d1c6730cf61ae20a4c1c30291048e0288122833709b40cd418d878a01f439f403d807a1432081c4030a1d00f6201804c803704dc095804c802706f400d82c700260e5c0c6401b8d8e004e00982c70496072c11a8103034600f400d84ca8347004c16387970395040e0ec81a302050b1e227869b058d076611c823503b1095e27383ff0a11072e2f384c30be506f60e581bd04ad0b7e14084f6837b06f40e582c705be0e5c37542df819a0bec3e042c7802617c215dc4dd0a150ab607484ca8397072c15642b3846e1332156c18d002608642f841ad8726137427e81ad0999092e2f684c10be5072e22781ca843308dc38241cb8026072c26541bd837a086439784bb097e18b210cc44f0026076410c83970991086639684bf097a189a0ecc5f7097e179a0dec1bd0026076438a84cd073a17dc25e85ec83b3004c0e5c2370be1068e38281a2837b06f426584cd03960e5c22781a2837b004c11b81bc8397004c0dec5f70bd214542f741a3834612ec25e8656820717dc25d85f281ff090c031c0f300c5038615f81f30439032e23f87c6813707cc36c405f821a1c8a01dc4e903e612e2019c4690ed10066240804c8027026c00984cb099a040c00c82ad01c200ec38a863d0cbe130c314803d0037039c26e80fe803308bc00c801b055a040c00984cd06f6132c01d86ad00be032c019803d01ff0ad407384b309d2086410b83710a1e072c3ac8173029207940a284890ebe04c402c87e080670b7c01982c68197190c019863880bf026c33780330ca100ee156818c806701ec1e18736803308bc019805f01361c2c00d82ad0812004c266837b014e032c01d839f0512039c163801900f60f1439b40e7856a14341b88219043607d42cb8172819700cc00d82ad002613341bd809b072600b406581d905120aea065c4a10e7100ce00d82ad0206004c266837b014e12843e8824b0d5a18e403d803280bf026c00d82ad002613341bd866d0982196c356809b0ca201ec250822f006700b439b840f0e49006e15681030026026c19c80330196026c009810300660974265801b007a0b7c134863709d20abc285848f05c500f615a877f05c6017c01e84b3042e06f43ac403d81fe1aea00dc25d007a006c02181f3057e173c10b850b038e0522065c25d0496032c13482750c6e039c15781e105c500ce12e86450cde19b401982770986183415986308673097401dc09b0e16004c265836500750aee38586aa8207004c2668103055a0ce432e40e18cc619b41ca80e0832b0a442864103802613341bd84cb00760aec2008517023e08b422584a1005a1c9408181950c9e184c30084dd05160d92200c2cf04ba09c4021866706cb13dc27c848908d21da41d5850885770ab400984cd0726) (ReplayFast.packedGroup 6 0x2ac05680130caa0e0404885810b0616a43398765024a079c31b84e9057e06ac10e4091834a02ac056865507020d0c05482d70cca046c04840a9805a01ec00582d90b5a1c04250872303a6050c0ad853f0a82129425481eb03de147c33d81a30c6e157418c83bd09e213a415f818b0b2a142c23b845481230be4226802d071a1024040810f01c219ec048816702fe154c2ac85a90b1e03b2048c4c105f20d0c1c680910a4616242db85a907520db41fa80a905d9038622685550b1605fc0b38090815b113c15640ab8e2a0e5410a4091860a0c1c17781b4805300a4041800b02f20624262856101c21a1c22c81630dd6113c23f8449088a0dbc3b14083834a1f02014c00b005205e41c6851706a2197c03d81e901c60624048808d0ac215a4343858f0b4a009422c872302d605b408d868505e2052a014c2fd0016029c10780cd0052043c08d862b081201ec0f480e30312131405580ad0ac215a432b86870b1e1694041845905e205b40a5c35d078e06d41848435060500a605382fd041e0334005862b00f607a40c482cb0ac215a432b86870a820e3403c80b30052020a091c4c50c5903e60f485610e461a1c012c029004a020a076c10d0686130417c83a906da0c1c1f880a906621e041dc841a81c3145c3294069857e085a02ac1eb0e55006608a807701b5002e07882d50015003628682bb00aa0b7c03481090502174c05180070e69002e1aa800b0702020414880190e1614341f88343045a01ec009836706d6022c00680550c6e097c07c40558a1a0aec0f980e105be052c140821d0e6a11040e2400d801608b403d834300260e04040829100321c2c28683f106d60254315400b85aa002c1c68637024a15a42a0807b045a1bfa005c00b00320204385807b045a0a441aa80a703e60b7c12e828305fe00342f586530c060f140d1853f0e1a022c374821c801b0a4400c800b00aa0e2c040870b0a1a100c1ff82df05020a0c12e82bb00f608b4374848108fa0c4c23784f50772068c29f870d0116038400681730ba6001c23d405581020a4400c870b00aa0b7c140825d095e03b2005c2d300320204148870b00f608b400586370526049431385690dbe150417a811f0e01002e00c838d01020a44385850d057601ec11680550016189c36f83ff0c52083414185fb078a03de0d184ea80ab045408f80550eda194c0d882830d7a13dc3a3831280ab1b7c14f400b845a0a7414d8019071a0204385829105fe01ec0f48723031215a42dc85a50a5208f4148850d07e20aec23e800b0ca603dc14180550c0503de35e83af09f1002e14882bb08fa1ba40c485690a8201ec057820b011a07a439185610b72169429485bf047a0fc423b83ff02460a0c005851901ee01561e2853502de10441968055097d03de009831301ee1822005c07b03d21c8c32f802900150bfe15d847d052d006600c866681ef01e418a867701ed0bd631a82930c510a9e23783e70d7d087628682a704390b7e28584f9075a0836199820c854f165c0b9814b800e052c25c83b106a50a5e3ea831308de0f7435f4295891213d2131c34506b1083627b84570625078e30583df0cc106c61ff84ec82df0f1406d41238a1a142c19983ff08fa0c4a00cc081003219a2078c0810cd1006600c806f8a2e1972027c33b03c6048a00cc01909d218dc09285690a820b5425e401980320a4416a807b045a004c1aa86df0a1a142c1f8816f06860e041b5808b009e06c414a863701c211fc0a481730ba6052c037404f85220064138816f045a14341f8801300f60b541c0834306d6022c07883fd0102013c07cc12503d615842b487230b5216943d882ff06b5013e1048637054e03840278597009903c607c80f0838b174c037c06f007505be36f8654816f113c3984019859e029c0e282910032098c26a8295052e0a4c0bc801300f604940f585690faa15042d282d502de13940d28313041e0c541c680790c4e02bc05983430f0200a405b83bd0b26109c3c6401985a600640bc829d053618dc27482cf014e0714148851705aa14342858477090211fc0f481890cbe158434385a90dc6194c201804d009e0e34005c1890ad215042b085bf03d201ec0098723015e082c04680f7094e1094005868481ef10fc180843881e303c407b836a82df142c23f850d07e205bc3168765041a1582165c07b03120e04063c09505950066063838d0031031e14d862a80330a4431b84e90dbe142c23f80cd0a1a0fc416a82cf014e071404082df02de01ec00c834306d6013c06342df85221b7c285847f019a14341f882cf014e071432a8343012a01ec1b5420f872a1efa00cc50d0a160ff400c420d8b520ea2082c3b30209003622e800c8357022c28683f10dc905be36f862681db185c36f8614816f07ac3d2869081070834107816d02d61c6a040c3cd0a96020405b80a7059e0e54009816f0c9606ac1a486a90f220f643c7836106be0c3c350832706520c7404184fa8103152c05b84650c6e0f34016801302de08c4325839907b203b432a83870a5e043408a8709083e106419883f10cca1214303844d05f2020418382f50b120d7c2d482de8a5f004c0b7864b0caa0e1c016825f03d612140388722890b0f641cc86ef0bbe121436184430ce9144e30185fb01a61822232c55103560f32231c075066906ae27183990cea)))) (q (q (ReplayFast.packedGroup 6 0x4e61088248825b04e4096804c850304ec174427b84ba0b9415782690c6d07b60ee866f0e1607b413d84c9092213d213dc1dd03da1e3c121824506960d243d3427980de175c37341d784261f9c1b941d188fa17241058158826704cc02641598eba125a0a9c12f027a0132048c169005a048c048815302b207440eb41f584e617020b6c21b03ea05b20e0c22f0382171a00ec03f065e0bdc00e80050fb109c626a869484df084c286420184ee003207fc27901fe0b8c09e82aa80a3004c0f582010ac21a1c151840d0e2609bc2bb82a100a200d20a2c14502d907063578122836707040d942338426172206fc22501bd03b611780ec801b089400641c984ee0722091c44d024500a6260802881d70abc07541c184660702110c2210a8509be11282ca84c710241f4425b88120cfa12ac4090809094e204830c84a3107432e424788321972122c4170cb9090e20f865c827304e432e413d827a1972094c1290cb904b6096865c825f04bc32e422d87a2197210ec3cf0cb904ee09d865c842b104c32e421187221972107c33d0cb9083620a865c84170ff432e420587f219720ffc3370cb907ee1eb865c83f30f7432e41ef87b61972099c1330cb907b61ec865c83bf0e7432e41dd8732197209ac1350cb905d635885cd024d020e04184c881d303a40ba41058fbe00f2075c5cd01d604120edc16d042d074e3d482e3026e1b420e4c07d07961caa0e2c0e30c6d07060e0812b0b21070e14384710ed61a0427b41c183660b8c158801a836708cc17282eb03ca1cea08ec44d02d200b40f4822f002606d439185610ace04742df85270d4606cc04841b584461a0a0d8c2730db506ae14483e50da61b5427d41a589020adc287419f879601f413b819f040a15a429285a50bc21c74279419f894a12ac2d1418b8de2127c2aa411588660452051c0a30cc9032e0658664831310cc28940b7816e19920bfc42b0cc905e6219829882ef1d8433240e78866039a074c0e90cc90526219814882eb1ef433241738dd219920b8c5cb0cc905be219817482db10cc0b9416b888e19920a6c47f0cc9052e2198430828710cc17e4131889e1992092c3bd04c5048e01685e2820b13a4285850d02461cd4129825103f60412091c00703f2041412a411b83b61e4a08ac1cd090d043e26e869e81ff0bac17281df055503ee271827d09f1038e13d80f90262049c15580e281f30b9417581e5055500f6368803c81ef07ac12240ed871e00b423140e383ba0b8a070c11708c502e61a6837307ee0ffc0e140b5817202d41ba40df812a01ec0f480130b3e169c343856b0a56084410181770161033600981eb09ae174204ec34f013a0dd205ec70f0c95004600880bc8197113c23f817081930fcc063c5730aea16642d7846c81870a1c35b40ad815207fa055c15702f5029e17c80de814711fc3f14091889a14f2047c15703d2088c0b487430afd02260408651001617da041c39305f501e627184f880df0a4c233406381f6028a029c4e7076d011602284788083001c0a6810504b500a62d885c50f5d00661c986eb05fa0282006c0c70d05002e040800d001609b430f82cf03921c2c020400d81020034385800b04ba09bc13682c70016097435e80810e16002c12e842e801b199c138800b81e208c40058029071a19741e2807701ed002e1c6801906ce002c040802906aa029c029870b001a18dc3c2853f0ce60492029c667003200a403b8115004a169c2958700804b01dc3e640198016069405586548017020400c870b00520b3c0418053022a002c012862b00161312012c0cd00ee189c32b80f9073d00660538029010606941078667019a01dc08a800b079600941a181230f02067c2d38093011e015439582f90a5615340f6828d00f2070400c4025819a189c32b81e90e46068c2b7802480a71b7c1fd86b3039a1724065805300c60b2408382fd06f20d34189406380a60fec2e486df06260f441a683b7048e13e2029c46f0a7500a6118802900de024402986050eda002c1c5820900f6020438584a10bf21adc238837d09ea17f41dc812503d6068c39585610a7e128c1a283430af203fc386405380520204385806f01920244277863700c6127409285690b4a1f6c2b085250b0a15042bc81eb00f6002c044811f0e1a1e6c28c82d900a602b41a1808f01260c640e987d6815b128430a4089824a15a42d285410ac215e403d800b0c2e1484250810f0159018e09285690b4a15042b0857903d6082403d84ef00160d9c1c680c307721cac38e83450486018c38680af0112185c087811b0159032614182bc8187020438584f9051601ec005865d023e128430c40918122181a006c2bf001902b60f580ad0482090c0c2851b0a9216cc06183a50e550246014809100dd02b626c84db074502461f086bf08d20a9c18982970aca0fe4099868a80df181c04080290e160b3c04880ad07ce0f54037831308fa17243ee850a80df0b3c040870b01220f541f381cb062611f423485c90a16100c03740ad801602b432a84c50c5502b601480810e160b3c2a386bf054e11a41898257069a0ffc1db84810a1a0324164409187c21afc2e782a708d20244189812907f21f5416484810d6502a60f481eb0c4102461f086bf054e11a418983f909161aca037c679059206fc39940298cce01bc0148355034a) (ReplayFast.packedGroup 6 0xa14107801508bd00f614880b9040a1424240812d048e094410e820f0dc202a432a862b03a2192a017c02f03fe0c4a017c1df01ae003c11b80070c7e006c086812d01fa073416084970c6e0c4c10882610c55006e148824304a20fc41098655062618ac11381fb06fe192a00ac18f0099003e26681bb000e077c005400d8caa15142f84007800e003411c8235043e0b742c8825505c203ac007863704ca073c0ab844d015a159c293818102f600b40b485e6801f032c0a6810305f500360bb800703ca1b44226800d0a16123c265400d800e09540e7817709ba132c3338757011e18aa003c00d002a001c33384dd02e6030c0ab800f0c56006c0f485f1045e1d04091400f89ba1f7c0b982350f2e1dd40848296800f001c00787970c55003e006874f002a17c4003800f0c96014c189805702d207a40c8822f0026050c069802d071a19542b6808b06ee0dd4109834109620f0c264879f0fbe142c01e818b04ba09d4244803f02a206ba007c5f10f2e035c315801905a9001e00a85f1059e13f4003839303ba0ab432a80d3001d001e006874f002a17c4325802f00a6001c189402f859e13f4007862b046a0a8c01782150349001e02b8143009200540c8864b06f617c4117800d03d2012c1088007098e0b8c174802d04ba04343928152800f084402b816903d200542f8822f0026046c24d804d03fe0c8c0038105080600b425886c90ad9015e0a6813106410126325800d0e9e00542f88049005e08d4263862b00a60c4c027832100960532029c7d3040a0ffc1588654809707a4117815704ea1a642b38527024500be00a81910c960dec00685f1059e13f41718177052e097408e800e801b0ad431582af0c6e1b4400a802f01960534098800d010605c4190849904ae192c230820f062600cc14286670786006c0ab8538805f17c415a862b04520abc31b81f105221bcc2b78673005e0b6c00d86910cce1374200815704ca081a017c2b50c560abc31b81f1052217c411486f30ae6149c2b7867302d2093c00d86910cce132c26684dd08960dec061802d012215b200ac23902ee074c12e801505220ad431585a1005d005611c80150502012c2408707053100be1118563036a095400d870f0472192c0e9839f041a181a00dc209032217c400c82c70ca9005611c81c6801b0bec065400784aa001c0ba82b7021a006c00a400784aa007431b814704d2083400386550be208243b9800d0c96045c0c482ac801b08243b983850c96003415680750311005632a86070be20e1403a8200800f007412a8147041a0824387823900360ba415c86d1000e017424d8015092d007618882ec800f001c05280bb010e1cf40028066802b1c3c11c813109de11f4240848f0912123400d81d304f60ba415782b90da2141c281863700b20054030806b004200bc25b863305ee0a3c003825301a20cbc0298312802b006c02b80bb01ca00541298287003a018a035c13104721c3c325801b05d20abc36884d5052208240b781e909de0184010802f05ee18cc1478253065e0c4c00380d10012014c25a806b0afa09040c1814f02a219540c6860680d715c42e34007800e057c033c1970351018e043806706250166104806b014a001c036814b0971003e31f84ef0c5608d4334800f053e018c240877500361ee2007c77502620ad411a80590ef2086c0b684b3001d01663ba8235013e16443af83a7028a12042448429024e01640734145846a16d41b884cc81cf0ad411a814501ce13320a2c4b309d2085c1438149028a06a2031c2b5046a0bec14f80cb0902076c0b68063054105b615a816c83b7001c0fb81da85db1394085411d8f3e129c08e429f856a1b1414f40f783d6004c2bc85d108a603da16ac0d30ca9002e005864a831306242f241d1889a0b52005c00b0c7d0596114809502c9043e0878618803b007430c415982b218620ccc1d10c3103fe07f861881d7066407541c38386186208dc11b0c31030e0618618837b06f430c42e788b61862067c199019d0b96173861885bf06643b742d78ed6186215bc7490c310a563ae8618851f1a5c30c418f831e18620c9c1930c310a2e1458618828f051c30c41a98352186201fc03f0c3106be0d78618850f0664147428588d61862108c4730c310836142861883c30be42d485bf075213fc21e4027804e1c0a060c4e10a9d02fe11781b080cb02fc03280c0838f006c174415382a61f7c0d2820d056d043e23a828703c2071c3b5410989ba043c35d80e70212084414a42d586fe0be411387ab0b750b4e1f186be859719a4040863e8017002c2f842c98bda002c32341f983d6099c3c141e3862607e40f1425989861a1c2df843d087611dc296825882130ad4025810902db05b43bc42998a1e0a6428542c781a60ab212ac1e10c3104ae023812b021200420e8c46b03a1013e02786188377077426641b98c7e192c33381ab0c0d04de08881210a6104ce0dd81b8821711f408585c8825304a4099410b8a16042c12a4061826e079403042bd826a0baa097c2e505c604bc2c842bb86360c5c18442b78a02082c2c8849685630e2c06f8556855b05dc098808301d10a8e11a82a18ebe1d5c26541a787a613840d3429f856a1aec287829989ce095214bc15305d105e60bc84b8831b063403e86ca851b11dc1a342498a22199a108c3ab04a9)) (q (ReplayFast.packedGroup 6 0x181c1c58369002a18dc26f84e10626043c1358157045e038200dc289018200cc27b87e50f45005e33380050c7e06ac001801705ae181c00885f0802f001431f835500060f8c1e985f103720c4c26f8015818600460ab81f4800b00040784003801e1c3c002800f047205dc38380030002192c334865502d20be406480010cd20fcc111824b054a0714303400380020b2c0ef80050412000411c813b099e04c400a828105d61c3c001820f059a094412180e304fa0eac1f783ed022a1d32001c23903be133c00a82810276005c00282090022000c38380a48007000c0188064800b00140ef800f0472133c00a8281003600140ef800f047204ec26780150502005c000820f04a2090c1d58707080d006e39d862a802f011c0838010802b04ec2c8849302560942007c001059500160008005001e18fc0408631046e05da007c005047205da005c4950c61001e0008668800b001400080bd0c7e0204318868f0ca100160028007010218fc3838654800f000431882190cb500160008669000a0be404083f30c7e092c303862b051206ca002c2490cd1000600080050016001c0f381e90c5608dc10c80a3013601a43f18655089a022c0b1828c800f0004274800f000e18fc28b8667002e00543034017800e18fc0078005000208ac28b8667037a09b40ea84830a4a161400d83b90ad214a42b085bf047a004c08c807d01b60b6406e801701ea0a4401b84a7065a05cc2a4844d0266146a00dc4e90a8e1afc303803302321e0c16c801b0ca9005e0008005001e0e24003863f0cce06f4136872b07720f142a38606802b0a0c21682a7027e151a000c005001e002c003863f0c6e07ac12f8017072e007432a80150cce08ac0fc8607054e0c4c01480c107aa136414586bf0906075423085690ace14942d2855f0b0a066c0c38185047e0b640888121081e04dc0008788805318dc007800b002e0e5c32a8005000e18fc11581f90c0e005433383430dba097c0f58389002600a402a872107720f041dd85610ad2159c35f82e70ba2163c2d2855f08c2055c0ea842106b602dc17882f9089a00ac01c4029800e18fc11580150cce00140058017072e19541a1800f003a1b7431b81eb071201f403f80730c0e0a9c18983a101820a2c0ab848303b215842b484210b52169405b83a908160d5c33b40178c6e001c31f80050016003c15984c901ae1f3c315827900de0b7c2b786730442145c303866705160d92002c00b001e001c31f864b07361a3434784c901ae087c2258143002618ac0f480170c6e097c149806f0052195401f80050e9d00a62b985990b1a15bc2bd816909fa0e0c17c80a7008600ac21e843b013200ea002c00b0c961a3c00b80070cf20e6c06b81430d1a003c1a480b5013a1b3c201803f0202141c282804d061e00140df825b03fa05e424b40178c96002c1cd80d709921a3c315816903d2004c0a1844b0d1a087c00780070c7e13a401486f30ae6149c02082c3008619541a480b5007e0ce40808363002e00bc14a8285032606a2021c5730b320be406387ab08790106325800b0736035c346821f0d1e18ac0f480290de605a40a1800f000e1d3c286803f07e2031c32a40298c96002c1cd80d709921a3c315816903d2050c225868d043e003c003863f05221a9414d829d0e9e142c1f88477007e19541c182f9014e00a412c80970ad6156c2c4802b0a66055412682d102f500fe1cd8349016a02e43e18363064a0c4a01ec1bd0c6d00ee2688423048206dc022402f83aa02aa00dc3ff0329002e00580150ccd002e2f880070c7e002c31b81cb005e01040d3839306960c4401f825d037a1374007811f055a055c01e82bf03e600ec00d850c808300bc0208769008501060058637005e1374007847d02161f8c00c403f805e137436b84f70d7a0f4c221400b800e002c01f8041055a050c0d64041800e18fc2f88231001e007402180070c7e0104156404389fa1dec169831280830aa4226802d008100fe0178019001a0ab201ec0ed031100be003800a802b003c0038586801f001c31f800f043e005411d803f028600bc15f8565058a18dc107825f03d600f400585f1027200b432a838700861c9c303404383de04a4121404182ae07540ce8180807f003c09880d7063e03a2017c143005e075c258826e805f1d3c00a800f043e001c01784e90086139c31b831303d607fc01e85f100161954016838703f6177c121807100bd00f6003801503ba002a017c74f002a003c003863f0a16143423b848107e208141058313009a00bc1bd84c703ba013c164844d00260be4014856b090612a42558436805f07fc00a800f043e001c2f8800b0caa00b41c381fb089a0be401482430a56043409483eb0165006e020814a802b00543a781df01ae11340078237002618ac0b4801b04de142c286865508ee12041f8820505f210f409683130b8607fc2d78243075207ec325401b801e08dc0ef862b03d200543a780d7089a050c10f80070c7e12c427484e703ae18dc1898655052609e40ff82f902ae16ec10884770a1e082c0ac401583be035c0078237000e18fc00a84e509ce1414281831303fe006c12280fd0e99005614881df01ae050c0078237043e001c31f803d005e1724105823308fa113400986550c560be40f481690b8e09642b985610b3210ec21084830332) (q (ReplayFast.packedGroup 5 0x4004800b03d200340008003000a087c32580090026045c1c587cb002a09dc02d40158012199a009c5f50bed002600185f10c96004c00681170c960e2c001800501aa02143e583c5043e08f40de827d00f20da40ae815704e606c4195849f01c20ed42b482630a7e008401185290b4a0e8406780af003e036c00480f3018a050428e4013801a045c0028235043e18dc0548267005a1c92006c01d0fce005400b800f001a192c03d8005046a004c10f80010cd218ac0f4802d071a035c0a181690ada022c0468375068212c4061866709a60724303813505ca0a440e085c702b615bc33d8537024a0c6433b401d8002005400b8005001e08d4006864b043e004c03d86550cd20d0c1c082fb0c5607a4069809501be00b42b681310f0202c40b183b90a5605ac16b84210cce134c256400d800600140078235001a009200bc0030002007400b863f010207b40444017800a08d43158017004e00140ab8015043e048c2aa86730caa00140f48143046a005410f80030142192c03d8202802f009c1b38005046a005a013c00101ae1f9c334801d02620bec0bf8655004e199c12e826504e618dc03c822d03c5009e012864b000a005410f81570dda15a42d285610d0e01ec0988235003a0d0c3c083b90cce03ec31b80cd084205ac0b182a50c55007600e8275002a001401280010006022431f864b046a04c4179862b0caa00b42bb402583ba035a00ec0050002007411a82ca803b0054002821f00060074325800d8032003200ec15704ea1bb42b38527024618aa00bc0030019005600185f0800f14440034005800617c400380150a2200a4002801d002e009c26787e7071a005432a8607068608bc0e44005804a001431f8027099e1f9c01586550c0e038c31b802f0eea18aa017c07b044a0142012c07b004e133c3f380150caa00942d3856b017d009e1c68015005600142258131005a00bc03d822f02ae0cd437685690ace15042d28527016204940be802701de059c291803504fe067a017c02d08960e3400a802b000e001431f8255002e007407f860700f608bc31b83cb0392068c3b2872304e20d142c58561021a0aec185857905d2114414885d880570054002863f04ba09a40978637055604f407c40298376192a00ec0050c7e095410682bc802f001431f825501fe068200ac4cd002a001431f81770cce006c303844d000617c401680010cd212ec1bd81dd0fce192c32a800d00ee0d0c17c81610c6e08bc13381eb09ae145402a86f50e46024c1e483bf01b2158408980f70b26059c0f04015802e199c002863f0036181c00185f10c96005400882a8802b000c2f8802d0036) (ReplayFast.packedGroup 2 0x3c0008669001a14440058607000e000c0028235001a000400485e70c62144400881c30c5d00260038003000a08d400c800d000217c4334865500ea14441c2802d0022059401e8666800f0024303800b000e0032005c01b0ccd00260028235001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723561 : (runProg 5 (evenMask 217) (s1723561,get4 s1723561 0) p1723561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h26 h36 h50 h56 h58 h64 h84 h90 h100 h114 h120 h122 h123 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have good : Claims4 f s1723561 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R u26 Z1311 26) u58 58),Z2424,Z3971⟩,⟨Z484,Z1535,(R u120 Z2841 120),Z484⟩,⟨(R u71 Z742 71),(R u36 Z1828 36),Z3251,(R u71 Z742 71)⟩,⟨(R u20 Z996 20),Z2227,Z3614,(R u20 Z996 20)⟩⟩,⟨⟨Z141,(R u26 Z1395 26),Z2488,Z4034⟩,⟨(R Z540 u67 67),Z1564,(R u57 Z2922 57),(R Z540 u67 67)⟩,⟨Z778,(R u101 Z1934 101),Z3324,Z778⟩,⟨Z1107,Z2276,Z3708,Z1107⟩⟩,⟨⟨Z290,Z1469,Z2633,Z4074⟩,⟨Z598,Z1594,(R u57 Z3013 57),Z598⟩,⟨Z811,Z2064,Z3437,Z811⟩,⟨(R u71 Z1165 71),Z2340,Z3789,(R u71 Z1165 71)⟩⟩,⟨⟨Z386,Z1502,Z2753,Z4151⟩,⟨Z685,Z1643,(R u121 Z3137 121),Z685⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z2166 u122 122),Z3563,(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u120 Z1223 120),Z2371,Z3876,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1341,Z2435,Z3975⟩,⟨(R Z492 u90 90),Z1542,(R u120 Z2886 120),(R Z492 u90 90)⟩,⟨(R u71 Z749 71),(R u36 Z1844 36),(R (R Z3258 u123 123) u128 128),(R u71 Z749 71)⟩,⟨Z1032,(R u36 Z2234 36),Z3652,Z1032⟩⟩,⟨⟨(R u36 Z159 36),(R u20 Z1402 20),(R (R Z2511 u33 33) u50 50),Z4043⟩,⟨Z547,Z1580,(R u57 Z2927 57),Z547⟩,⟨Z788,(R u101 Z1938 101),Z3337,Z788⟩,⟨Z1125,(R u37 Z2294 37),Z3716,Z1125⟩⟩,⟨⟨(R u71 Z321 71),Z1487,(R Z2645 u123 123),Z4133⟩,⟨Z629,Z1600,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z629⟩,⟨(R u65 Z849 65),(R u121 Z2093 121),Z3446,(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),Z2347,Z3816,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u26 Z1507 26),(R u120 Z2781 120),(R (R Z4157 u50 50) u114 114)⟩,⟨Z702,(R Z1657 u128 128),(R u121 Z3144 121),Z702⟩,⟨(R u20 Z926 20),Z2191,Z3569,(R u20 Z926 20)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2377,Z3945,(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1365,Z2457,Z4002⟩,⟨Z499,Z1553,(R u120 Z2897 120),Z499⟩,⟨Z768,(R u101 Z1901 101),(R u64 Z3267 64),Z768⟩,⟨Z1054,Z2250,Z3661,Z1054⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R u20 Z1411 20),(R (R Z2537 u97 97) u114 114),Z4049⟩,⟨Z570,Z1584,(R u121 Z2940 121),Z570⟩,⟨Z798,Z2011,Z3384,Z798⟩,⟨Z1129,(R u101 Z2313 101),Z3724,Z1129⟩⟩,⟨⟨(R u7 Z339 7),Z1494,(R u37 Z2710 37),Z4139⟩,⟨(R Z646 u69 69),Z1608,Z3105,(R Z646 u69 69)⟩,⟨Z864,(R u121 Z2109 121),Z3501,Z864⟩,⟨(R u20 Z1183 20),Z2358,Z3833,(R u20 Z1183 20)⟩⟩,⟨⟨Z440,(R u26 Z1513 26),(R u120 Z2794 120),Z440⟩,⟨(R u7 Z713 7),(R u36 Z1727 36),(R u64 Z3172 64),(R u7 Z713 7)⟩,⟨(R (R Z964 u67 67) u84 84),Z2203,Z3575,(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z1248 57),Z2382,(R (R Z3954 u50 50) u114 114),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1390 u123 123),(R Z2484 u128 128),(R (R Z4011 u50 50) u114 114)⟩,⟨Z512,Z1557,(R (R u120 Z2910 120) u128 128),Z512⟩,⟨Z774,(R u37 Z1910 37),Z3318,Z774⟩,⟨Z1076,(R u124 Z2261 124),Z3668,Z1076⟩⟩,⟨⟨(R Z269 u5 5),(R u124 Z1439 124),Z2616,Z4070⟩,⟨Z588,Z1589,(R (R (R u121 Z2945 121) u122 122) u123 123),Z588⟩,⟨Z802,Z2052,Z3390,Z802⟩,⟨(R u7 Z1146 7),Z2329,Z3762,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1498,(R u101 Z2732 101),Z4145⟩,⟨Z656,Z1627,(R u57 Z3123 57),Z656⟩,⟨(R u20 Z876 20),(R Z2140 u58 58),Z3514,(R u20 Z876 20)⟩,⟨Z1210,Z2367,Z3861,Z1210⟩⟩,⟨⟨(R u26 Z454 26),Z1528,(R (R Z2830 u39 39) u56 56),(R u26 Z454 26)⟩,⟨(R u7 Z725 7),(R u36 Z1773 36),(R (R Z3207 u122 122) u128 128),(R u7 Z725 7)⟩,⟨(R u20 Z991 20),(R Z2222 u123 123),Z3589,(R u20 Z991 20)⟩,⟨(R u121 Z1279 121),Z2411,Z3961,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u26 Z1312 26) u58 58),Z2427,Z3972⟩,⟨(R Z487 u90 90),Z1536,Z2843,(R Z487 u90 90)⟩,⟨(R u71 Z745 71),(R u36 Z1840 36),Z3252,(R u71 Z745 71)⟩,⟨Z1023,(R u36 Z2228 36),Z3615,Z1023⟩⟩,⟨⟨(R u20 Z155 20),(R u26 (R u20 Z1396 20) 26),(R u57 Z2499 57),Z4035⟩,⟨(R Z541 u67 67),Z1565,(R u57 Z2924 57),(R Z541 u67 67)⟩,⟨Z780,(R u101 Z1935 101),Z3328,Z780⟩,⟨Z1109,(R u37 Z2278 37),Z3710,Z1109⟩⟩,⟨⟨Z293,Z1470,(R Z2641 u123 123),Z4077⟩,⟨(R Z621 u5 5),Z1595,(R u57 Z3014 57),(R Z621 u5 5)⟩,⟨(R u1 Z819 1),(R u57 Z2067 57),Z3439,(R u1 Z819 1)⟩,⟨(R u71 Z1167 71),Z2341,Z3791,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1504,Z2762,Z4152⟩,⟨Z690,(R Z1654 u128 128),(R u121 Z3138 121),Z690⟩,⟨Z917,(R Z2167 u122 122),Z3564,Z917⟩,⟨(R u120 Z1224 120),Z2372,Z3881,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,(R u64 Z2438 64),Z3978⟩,⟨Z493,Z1546,(R u120 Z2888 120),Z493⟩,⟨(R u71 Z751 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3259 u123 123) u128 128),(R u71 Z751 71)⟩,⟨(R Z1044 u5 5),Z2236,Z3653,(R Z1044 u5 5)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u26 (R u20 Z1405 20) 26),(R u121 Z2525 121),(R (R Z4044 u50 50) u114 114)⟩,⟨Z551,Z1581,(R u57 Z2928 57),Z551⟩,⟨Z790,(R u101 Z1939 101),Z3339,Z790⟩,⟨Z1126,(R u101 Z2304 101),Z3718,Z1126⟩⟩,⟨⟨(R u71 Z330 71),Z1488,Z2647,(R (R Z4134 u50 50) u114 114)⟩,⟨Z631,Z1604,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z631⟩,⟨(R u65 Z853 65),(R u121 Z2096 121),Z3456,(R u65 Z853 65)⟩,⟨(R u71 Z1174 71),Z2348,Z3823,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z427 65),Z1508,(R u120 Z2783 120),Z4160⟩,⟨Z704,(R Z1658 u128 128),(R u121 Z3149 121),Z704⟩,⟨Z932,Z2193,Z3570,Z932⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2378,Z3951,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1372,Z2468,Z4008⟩,⟨Z500,Z1554,(R u120 Z2904 120),Z500⟩,⟨Z769,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u64 Z3268 64),Z769⟩,⟨Z1058,(R u124 Z2252 124),Z3663,Z1058⟩⟩,⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z1426,Z2594,Z4050⟩,⟨Z572,Z1585,(R u121 Z2941 121),Z572⟩,⟨Z799,(R u36 Z2029 36),Z3385,Z799⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),Z3746,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1495,(R u37 Z2719 37),Z4140⟩,⟨(R Z647 u69 69),(R u64 Z1610 64),(R u57 Z3106 57),(R Z647 u69 69)⟩,⟨(R u20 Z865 20),(R Z2112 u97 97),Z3508,(R u20 Z865 20)⟩,⟨(R u20 Z1187 20),Z2361,Z3835,(R u20 Z1187 20)⟩⟩,⟨⟨(R u26 Z450 26),(R u26 Z1517 26),(R u120 Z2795 120),(R u26 Z450 26)⟩,⟨(R u7 Z716 7),Z1756,(R Z3183 u58 58),(R u7 Z716 7)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2217 u123 123),Z3577,(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z1274 121),Z2388,Z3955,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1392 u123 123),(R Z2485 u128 128),Z4012⟩,⟨(R Z519 u3 3),Z1558,(R (R u120 Z2911 120) u128 128),(R Z519 u3 3)⟩,⟨Z775,(R u37 Z1911 37),Z3319,Z775⟩,⟨Z1098,(R u124 Z2265 124),Z3670,Z1098⟩⟩,⟨⟨Z285,(R (R Z1441 u84 84) u90 90),Z2618,Z4071⟩,⟨Z593,Z1590,(R u57 Z3010 57),Z593⟩,⟨Z803,(R u120 Z2053 120),Z3424,Z803⟩,⟨(R u7 Z1149 7),Z2330,Z3763,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1499,(R u101 Z2736 101),Z4146⟩,⟨Z675,Z1633,(R u57 Z3124 57),Z675⟩,⟨(R u26 (R u20 Z878 20) 26),(R Z2141 u58 58),Z3515,(R u26 (R u20 Z878 20) 26)⟩,⟨(R u120 Z1212 120),Z2368,Z3866,(R u120 Z1212 120)⟩⟩,⟨⟨(R u26 Z456 26),Z1529,(R u120 Z2833 120),(R u26 Z456 26)⟩,⟨(R u71 Z736 71),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z3210 u122 122) u128 128),(R u71 Z736 71)⟩,⟨(R u20 Z992 20),Z2223,Z3591,(R u20 Z992 20)⟩,⟨(R u121 Z1280 121),Z2414,Z3963,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u26 Z1313 26) u58 58),(R Z2430 u103 103),Z3973⟩,⟨(R Z489 u90 90),Z1540,Z2850,(R Z489 u90 90)⟩,⟨(R u71 Z746 71),(R u36 Z1842 36),Z3253,(R u71 Z746 71)⟩,⟨Z1025,Z2230,Z3616,Z1025⟩⟩,⟨⟨(R u36 Z156 36),(R u26 Z1397 26),(R u57 Z2503 57),Z4041⟩,⟨(R Z545 u67 67),Z1566,(R u57 Z2925 57),(R Z545 u67 67)⟩,⟨Z782,(R u101 Z1936 101),Z3333,Z782⟩,⟨Z1121,(R u37 Z2285 37),Z3713,Z1121⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1472,(R Z2642 u123 123),Z4078⟩,⟨(R Z625 u5 5),Z1597,(R u57 Z3015 57),(R Z625 u5 5)⟩,⟨(R u65 Z840 65),(R u57 Z2070 57),Z3443,(R u65 Z840 65)⟩,⟨(R u71 Z1169 71),Z2342,Z3792,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u26 Z1505 26),Z2773,(R (R Z4153 u50 50) u114 114)⟩,⟨Z695,(R Z1655 u128 128),(R u121 Z3142 121),Z695⟩,⟨(R u20 Z919 20),(R Z2169 u122 122),Z3566,(R u20 Z919 20)⟩,⟨(R u120 Z1228 120),Z2374,Z3939,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1363,Z2439,Z3979⟩,⟨Z496,(R Z1547 u90 90),(R u120 Z2891 120),Z496⟩,⟨Z758,(R u101 Z1891 101),(R (R Z3260 u123 123) u128 128),Z758⟩,⟨Z1051,(R u36 Z2238 36),Z3656,Z1051⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u26 Z1406 26),(R u121 Z2529 121),Z4045⟩,⟨Z553,Z1582,(R (R u57 Z2929 57) u58 58),Z553⟩,⟨Z791,(R u101 Z1940 101),Z3372,Z791⟩,⟨Z1127,(R u101 Z2310 101),Z3721,Z1127⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1489,(R u36 (R u20 Z2657 20) 36),Z4135⟩,⟨Z635,Z1605,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z635⟩,⟨(R u65 Z856 65),(R u121 Z2102 121),Z3458,(R u65 Z856 65)⟩,⟨(R u71 Z1175 71),Z2353,Z3824,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z428 65),(R u26 Z1511 26),Z2788,Z4161⟩,⟨(R u7 Z707 7),Z1712,(R u121 Z3150 121),(R u7 Z707 7)⟩,⟨Z935,Z2194,Z3572,Z935⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2380,Z3952,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1373,Z2470,Z4009⟩,⟨Z503,Z1555,(R (R u120 Z2907 120) u128 128),Z503⟩,⟨Z770,Z1905,(R u64 Z3274 64),Z770⟩,⟨(R Z1072 u69 69),(R u124 Z2255 124),Z3665,(R Z1072 u69 69)⟩⟩,⟨⟨Z247,(R u124 Z1427 124),Z2604,Z4058⟩,⟨Z575,Z1586,(R u121 Z2942 121),Z575⟩,⟨Z800,(R (R Z2035 u39 39) u56 56),Z3386,Z800⟩,⟨(R u7 Z1139 7),(R u101 Z2320 101),Z3756,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1496,Z2722,(R (R Z4141 u50 50) u114 114)⟩,⟨Z652,(R u64 Z1616 64),(R u57 Z3112 57),Z652⟩,⟨(R u26 (R u20 Z866 20) 26),Z2117,Z3509,(R u26 (R u20 Z866 20) 26)⟩,⟨(R u20 Z1193 20),Z2365,Z3841,(R u20 Z1193 20)⟩⟩,⟨⟨(R u26 Z452 26),(R u26 Z1518 26),Z2799,(R u26 Z452 26)⟩,⟨(R u7 Z719 7),(R (R (R Z1761 u97 97) u100 100) u114 114),(R (R Z3205 u122 122) u128 128),(R u7 Z719 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z2220 u123 123),Z3578,(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z1276 121),(R Z2406 u39 39),Z3958,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1393 u123 123),(R Z2486 u128 128),Z4015⟩,⟨Z523,Z1559,(R u57 Z2920 57),Z523⟩,⟨Z776,(R u101 Z1932 101),Z3321,Z776⟩,⟨Z1102,(R u124 Z2268 124),Z3689,Z1102⟩⟩,⟨⟨Z287,Z1447,Z2619,Z4072⟩,⟨Z595,Z1591,(R u57 Z3011 57),Z595⟩,⟨Z804,(R u120 Z2057 120),Z3432,Z804⟩,⟨(R u71 Z1161 71),Z2335,Z3769,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1500,(R u101 Z2742 101),(R (R Z4147 u50 50) u114 114)⟩,⟨Z678,Z1637,(R u121 Z3132 121),Z678⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z2143 u58 58),Z3521,(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u120 Z1217 120),Z2369,Z3868,(R u120 Z1217 120)⟩⟩,⟨⟨(R u26 Z459 26),Z1530,(R u120 Z2834 120),(R u26 Z459 26)⟩,⟨(R u71 Z739 71),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3211,(R u71 Z739 71)⟩,⟨(R u20 Z994 20),Z2224,Z3593,(R u20 Z994 20)⟩,⟨(R Z1282 u90 90),Z2418,Z3964,(R Z1282 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u26 Z1314 26) u58 58),(R Z2434 u103 103),(R (R Z3974 u50 50) u114 114)⟩,⟨(R Z491 u90 90),Z1541,(R Z2858 u103 103),(R Z491 u90 90)⟩,⟨(R u71 Z748 71),(R u36 Z1843 36),Z3257,(R u71 Z748 71)⟩,⟨Z1028,(R u36 Z2232 36),Z3620,Z1028⟩⟩,⟨⟨(R u20 Z158 20),(R u20 Z1399 20),(R u57 Z2506 57),Z4042⟩,⟨Z546,Z1579,(R u57 Z2926 57),Z546⟩,⟨Z787,(R u101 Z1937 101),Z3335,Z787⟩,⟨Z1123,(R u37 Z2291 37),Z3715,Z1123⟩⟩,⟨⟨(R u71 Z320 71),Z1476,(R Z2644 u123 123),Z4132⟩,⟨Z628,Z1598,(R u124 Z3098 124),Z628⟩,⟨(R u65 Z843 65),(R u57 Z2074 57),Z3445,(R u65 Z843 65)⟩,⟨(R u71 Z1171 71),Z2346,Z3808,(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u26 Z1506 26),(R (R Z2776 u50 50) u56 56),(R (R Z4156 u50 50) u114 114)⟩,⟨Z699,(R Z1656 u128 128),(R u121 Z3143 121),Z699⟩,⟨(R u20 Z924 20),Z2170,Z3568,(R u20 Z924 20)⟩,⟨Z1235,Z2375,Z3943,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1364,(R u64 Z2451 64),Z4000⟩,⟨Z497,(R Z1551 u90 90),(R u120 Z2892 120),Z497⟩,⟨Z764,(R u101 Z1892 101),(R (R Z3262 u123 123) u128 128),Z764⟩,⟨Z1053,(R u36 Z2241 36),Z3658,Z1053⟩⟩,⟨⟨Z178,(R u26 (R u20 Z1408 20) 26),(R u121 Z2532 121),Z4048⟩,⟨Z569,Z1583,(R u121 Z2939 121),Z569⟩,⟨Z794,Z1957,Z3382,Z794⟩,⟨Z1128,(R u101 Z2311 101),Z3722,Z1128⟩⟩,⟨⟨Z334,Z1493,(R u124 (R u120 Z2678 120) 124),Z4138⟩,⟨Z644,Z1606,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z644⟩,⟨Z859,(R u121 Z2106 121),Z3469,Z859⟩,⟨Z1182,Z2356,Z3830,Z1182⟩⟩,⟨⟨(R u65 Z431 65),(R u26 Z1512 26),(R u120 Z2793 120),Z4167⟩,⟨(R u7 Z710 7),(R u36 Z1723 36),Z3158,(R u7 Z710 7)⟩,⟨(R Z943 u3 3),Z2201,Z3574,(R Z943 u3 3)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2381,Z3953,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1389 u123 123),(R Z2482 u128 128),Z4010⟩,⟨Z509,Z1556,(R (R u120 Z2909 120) u128 128),Z509⟩,⟨Z771,(R u37 Z1908 37),(R u64 Z3280 64),Z771⟩,⟨(R Z1075 u69 69),(R u124 Z2259 124),Z3666,(R Z1075 u69 69)⟩⟩,⟨⟨Z261,(R u124 Z1430 124),Z2615,(R (R Z4059 u50 50) u114 114)⟩,⟨Z584,Z1588,(R u121 Z2944 121),Z584⟩,⟨Z801,(R u120 Z2051 120),Z3388,Z801⟩,⟨(R u7 Z1145 7),Z2325,Z3757,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1497,(R u101 Z2729 101),Z4142⟩,⟨Z653,(R u64 Z1626 64),(R u57 Z3118 57),Z653⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z2138 u58 58),Z3512,(R u26 (R u20 Z875 20) 26)⟩,⟨(R u20 Z1194 20),Z2366,Z3854,(R u20 Z1194 20)⟩⟩,⟨⟨Z453,(R u26 Z1519 26),Z2806,Z453⟩,⟨(R u7 Z722 7),(R (R (R Z1762 u97 97) u100 100) u114 114),(R (R Z3206 u122 122) u128 128),(R u7 Z722 7)⟩,⟨(R u20 Z973 20),(R Z2221 u123 123),Z3579,(R u20 Z973 20)⟩,⟨(R u121 Z1277 121),Z2409,Z3959,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z87,Z1394,(R Z2487 u128 128),Z4016⟩,⟨Z538,Z1560,(R u57 Z2921 57),Z538⟩,⟨Z777,(R u101 Z1933 101),Z3322,Z777⟩,⟨Z1103,(R Z2271 u100 100),Z3707,Z1103⟩⟩,⟨⟨Z289,Z1462,Z2620,(R (R Z4073 u50 50) u114 114)⟩,⟨Z597,Z1592,(R u57 Z3012 57),Z597⟩,⟨Z805,(R (R Z2059 u100 100) u103 103),Z3433,Z805⟩,⟨(R u71 Z1163 71),Z2336,Z3784,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u26 Z1501 26),Z2748,Z4148⟩,⟨Z682,Z1638,(R u121 Z3136 121),Z682⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z2164 u122 122),Z3531,(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1222,Z2370,Z3875,Z1222⟩⟩,⟨⟨(R u26 Z460 26),Z1534,(R u120 Z2837 120),(R u26 Z460 26)⟩,⟨(R u71 Z740 71),(R u36 Z1822 36),(R u64 Z3219 64),(R u71 Z740 71)⟩,⟨(R u20 Z995 20),(R u36 Z2225 36),Z3610,(R u20 Z995 20)⟩,⟨(R (R u26 Z1310 26) u58 58),Z2420,Z3965,(R (R u26 Z1310 26) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1723561 ok1723561)
