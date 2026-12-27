import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2442044 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 88253503491431971867082756) (lf 15436669062) (lf 3195163)) (node (lf 95668115996806) (lf 102815948431523) (lf 1810643) (lf 3277149)) (node (lf 47832446984211) (lf 12550840499) (lf 13208400242012121219142) (lf 125354526933016)) (node (lf 10805829783) (lf 139101174472861) (lf 1007699) (lf 1736771))) (node (node (lf 11074084997) (lf 125906229436549) (lf 663631) (lf 3244331)) (node (lf 7674638256168252833928) (lf 8707709974640019669132) (lf 139103322218653) (lf 3441003)) (node (lf 18143619768329) (lf 103366241173668) (lf 136904835915945) (lf 100066832859176)) (node (lf 10625612834976808796176) (lf 11732417495893935505438) (lf 2040024) (lf 125358687682646))) (node (node (lf 1630343) (lf 127005338443943) (lf 119311307530437) (lf 3473719)) (node (lf 29138736029715) (lf 16040583343) (lf 123709890961569) (lf 3375485)) (node (lf 972865490711134356) (lf 104465887019174) (lf 8389501005) (lf 126455380754476)) (node (lf 7084274890716363292816) (lf 140200551833759) (lf 17114710206) (lf 17047535718))) (node (node (lf 24740957921293) (lf 128104447402149) (lf 999917878962176150) (lf 3375433)) (node (lf 99516071190661) (lf 106114751783081) (lf 1603340847750594628) (lf 1736839)) (node (lf 51129505521685) (lf 846779546229620890) (lf 140203773452463) (lf 12214460470)) (node (lf 8338730055520019054755) (lf 565315) (lf 3547567) (lf 8338730055520019054755)))) (node (node (node (lf 1204359) (lf 125905424130211) (lf 1477229061658427460) (lf 3391779)) (node (lf 5435957261) (lf 1417261) (lf 122060556353690) (lf 3375461)) (node (lf 118208171548823) (lf 12282388643) (lf 131407277777095) (lf 17046896664)) (node (lf 12819095707) (lf 139100905906333) (lf 679987) (lf 1736783))) (node (node (lf 13221601413) (lf 1368103) (lf 1712209) (lf 3440941)) (node (lf 5570207763) (lf 4228243495) (lf 15101321431) (lf 3408241)) (node (lf 10330320810210796666888) (lf 103366241058964) (lf 136355080077480) (lf 125355600674856)) (node (lf 106113677910169) (lf 106115691405471) (lf 8389615723) (lf 17047404630))) (node (node (lf 22541666230281) (lf 127005875364007) (lf 990910679573217428) (lf 3391803)) (node (lf 29138736029701) (lf 3288719401) (lf 1013431976446263456) (lf 3473789)) (node (lf 1269787) (lf 855784546461073558) (lf 68726792429613) (lf 100067638165556)) (node (lf 1335331) (lf 1441187619047604256) (lf 8658067521) (lf 1335331))) (node (node (lf 9887797112474236461060) (lf 792726454291169416) (lf 5973401625) (lf 3490121)) (node (lf 117108525670533) (lf 106114751733905) (lf 1603340847750348836) (lf 2031751)) (node (lf 103914386186389) (lf 139101174472891) (lf 8657952849) (lf 125356540198966)) (node (lf 29140078338083) (lf 1613893) (lf 3244303) (lf 29140078338083)))) (node (node (node (lf 1089541) (lf 95119098552453) (lf 1477229061658411016) (lf 3227943)) (node (lf 10805715085) (lf 97318390292645) (lf 15101305045) (lf 3506533)) (node (lf 118209782210711) (lf 1482805) (lf 127008828350631) (lf 14228357148)) (node (lf 1318945) (lf 1564735) (lf 1728691) (lf 14363033686))) (node (node (lf 7231862348606289805445) (lf 56628540153895) (lf 1728595) (lf 3391797)) (node (lf 10403094675) (lf 11879702695) (lf 123710025162911) (lf 3359091)) (node (lf 10330573015638421454856) (lf 11437512784544503578662) (lf 7315742821) (lf 98967589650476)) (node (lf 123705863938201) (lf 140200686117047) (lf 1711438235534573676) (lf 16913268860))) (node (node (lf 84122371432581) (lf 1384489) (lf 1761367) (lf 3375425)) (node (lf 99516071190675) (lf 3288703017) (lf 7181475939) (lf 10201653272)) (node (lf 87421711769747) (lf 11585104751532957909018) (lf 16913375460) (lf 15033860148)) (node (lf 87650737709102135901454371) (lf 1441222253865205792) (lf 3227907) (lf 87650737709102135901454371))) (node (node (lf 94568470126724) (lf 1044931881915941000) (lf 123709622509721) (lf 3244363)) (node (lf 7822122132367603810436) (lf 3691421747) (lf 130307766132933) (lf 94568200896536)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 1657395038999380016) (lf 17047142454)) (node (lf 24741763391493) (lf 125908377182341) (lf 3358995) (lf 24741763391493)))) (node (node (node (lf 4630683653) (lf 125905424130181) (lf 6241755205) (lf 3457321)) (node (lf 14026940553) (lf 130304812884133) (lf 14832803997) (lf 3424615)) (node (lf 7896026205551422750854) (lf 1387137825643986964) (lf 1044962122311188646) (lf 16644276252)) (node (lf 35736342732825) (lf 35738356211759) (lf 7986667575) (lf 2031828))) (node (node (lf 581639) (lf 88859811120685952352403462) (lf 14295916691) (lf 3522869)) (node (lf 12013756563) (lf 12819226795) (lf 140202699579551) (lf 3252619)) (node (lf 88520954929289) (lf 105015642841255) (lf 59930565189677) (lf 14228488236)) (node (lf 106113677861009) (lf 140200551866551) (lf 16980476124) (lf 138553766936676))) (node (node (lf 684626317392527492) (lf 1333088032240467976) (lf 103367511405016791359471638) (lf 3522881)) (node (lf 117110136283283) (lf 3288670225) (lf 15369789603) (lf 12080701492)) (node (lf 12550643867) (lf 105015911211163) (lf 7449960551) (lf 138550545711156)) (node (lf 11476983971) (lf 106115624304800) (lf 3350935) (lf 11476983971))) (node (node (lf 1433745) (lf 58827831877675) (lf 136903762026649) (lf 3359063)) (node (lf 47830433718291) (lf 3959873587) (lf 1062975421309026468) (lf 10201096216)) (node (lf 1302559) (lf 106115557138589) (lf 1007735) (lf 14228652096)) (node (lf 29140078338053) (lf 1630279) (lf 3424537) (lf 29140078338053))))) (node (node (node (node (lf 1106053) (lf 88255274378863047984037892) (lf 5436399685) (lf 3244315)) (node (lf 1187857) (lf 95669055742114) (lf 1810587) (lf 3244383)) (node (lf 100615582834835) (lf 12148170915) (lf 13208400242012121219110) (lf 126454038577176)) (node (lf 12819112095) (lf 103915996946589) (lf 1007667) (lf 14362001475))) (node (node (lf 13221568645) (lf 8412526040113757855906) (lf 647239) (lf 3309867)) (node (lf 1204243) (lf 8707709976289488437388) (lf 139103053717661) (lf 3211631)) (node (lf 18143619751945) (lf 103366241173652) (lf 136904835899561) (lf 14228455464)) (node (lf 88521357631641) (lf 11732412989545260630046) (lf 16712007896) (lf 126458199326806))) (node (node (lf 1122313) (lf 127005875314855) (lf 121510599237781) (lf 3506487)) (node (lf 29139004465171) (lf 1450033) (lf 1013431976714764496) (lf 3391869)) (node (lf 972861642219094152) (lf 104465887019158) (lf 8389500973) (lf 16644407340)) (node (lf 8265006124671624773784) (lf 7084410014100092207262) (lf 17114579134) (lf 16913465468))) (node (node (lf 42334217707533) (lf 97318121824393) (lf 972895731106496662) (lf 3408201)) (node (lf 117108257235077) (lf 106114751766697) (lf 1603340847750594596) (lf 1835015)) (node (lf 51129505521677) (lf 855786745484361882) (lf 16040902830) (lf 14228570166)) (node (lf 1351717) (lf 581699) (lf 3178765) (lf 1351717)))) (node (node (node (lf 1335431) (lf 99517413499043) (lf 1477224662940811272) (lf 3178789)) (node (lf 2214731785) (lf 11068532859376786292772) (lf 1810525) (lf 3391845)) (node (lf 118209782161559) (lf 12282388627) (lf 131407277777063) (lf 92369446043676)) (node (lf 12819095703) (lf 7084401006900703232156) (lf 13651140118577370775602) (lf 14362001487))) (node (node (lf 11074183301) (lf 30239321546787) (lf 663629) (lf 3457325)) (node (lf 5570256915) (lf 7449468967) (lf 17114603743) (lf 3441009)) (node (lf 84628054144109948558278664) (lf 1499191) (lf 7315742763) (lf 126455112319016)) (node (lf 123705863954585) (lf 140200686117051) (lf 8389615675) (lf 15302656100))) (node (node (lf 1677860873) (lf 6715398561535624495238) (lf 972894631594852500) (lf 3440955)) (node (lf 29139004465157) (lf 4362477615) (lf 1013430876934635680) (lf 3539325)) (node (lf 32437673631771) (lf 1531963) (lf 59930162339885) (lf 105565196386356)) (node (lf 2617548835) (lf 1441222253865320496) (lf 3162371) (lf 2617548835))) (node (node (lf 95117487743109) (lf 1044931881915957412) (lf 123709622509781) (lf 3539273)) (node (lf 117110136348821) (lf 797232803100295312) (lf 130307766132963) (lf 2080903)) (node (lf 103914654638229) (lf 103916399665325) (lf 8657952817) (lf 126456051843126)) (node (lf 55528357404707) (lf 6778626117) (lf 3260687) (lf 55528357404707)))) (node (node (node (lf 1409359877) (lf 125905692598437) (lf 1486246156383649858) (lf 3375401)) (node (lf 11879456909) (lf 130303739125925) (lf 16980386013) (lf 3539301)) (node (lf 6715326495144419672198) (lf 1387137825643986964) (lf 131407143297191) (lf 117658213859356)) (node (lf 35736342749213) (lf 35738356244535) (lf 15168323762) (lf 1835220))) (node (node (lf 73735) (lf 56628540137507) (lf 5839151123) (lf 3424565)) (node (lf 10403111059) (lf 12819243183) (lf 140202833862815) (lf 3391859)) (node (lf 10330573015638421438472) (lf 11437512784544503578646) (lf 8389501035) (lf 100067101294636)) (node (lf 106113677893777) (lf 140200686117039) (lf 1711438235534573660) (lf 2080992))) (node (node (lf 92918464454789) (lf 26940786663461) (lf 65426780905495) (lf 3408193)) (node (lf 117108257235091) (lf 4362477613) (lf 6778806307) (lf 11275395112)) (node (lf 102815008792731) (lf 11585104749883086422042) (lf 15906668716) (lf 125356405981236)) (node (lf 11208532131) (lf 106115691421873) (lf 3252619) (lf 11208532131))) (node (node (lf 9961593105864873607174) (lf 1400875) (lf 136903762043033) (lf 3260747)) (node (lf 7822230220957683957892) (lf 3959857203) (lf 1062977070778040516) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 1657385143260282928) (lf 14228602938)) (node (lf 55528357437477) (lf 15302557893) (lf 3178773) (lf 55528357437477)))) (node (node (node (lf 4630814725) (lf 99517413499013) (lf 5167947789) (lf 3506473)) (node (lf 11879587985) (lf 130304812884109) (lf 16980353181) (lf 3457383)) (node (lf 1253401) (lf 1387137825643986964) (lf 1071983720075411622) (lf 138548935098396)) (node (lf 35736342732817) (lf 35738356211743) (lf 1684411688424226870) (lf 16913170556))) (node (node (lf 1122439) (lf 100616656707747) (lf 1761491) (lf 3359031)) (node (lf 7748434236364146507923) (lf 16040452267) (lf 123710025179345) (lf 3449251)) (node (lf 119307817394327) (lf 100617327796375) (lf 68726792478765) (lf 117659287601196)) (node (lf 123705863905425) (lf 140200551866543) (lf 16980476092) (lf 17047519332))) (node (node (lf 756683911430455428) (lf 1333091880732508168) (lf 103367511432038939215052822) (lf 3547567)) (node (lf 86321931657349) (lf 4362477585) (lf 15504007331) (lf 12214255623)) (node (lf 837756402579759250) (lf 855787295844221098) (lf 7449960495) (lf 17047126068)) (node (lf 15235080355) (lf 869299194305052832) (lf 3449251) (lf 15235080355))) (node (node (lf 1302663) (lf 10994736874783114616866) (lf 136904298930329) (lf 3473751)) (node (lf 30238650343447) (lf 3691405347) (lf 1062977070777794724) (lf 14228324376)) (node (lf 2214846491) (lf 139101174472885) (lf 974947) (lf 15033958464)) (node (lf 55528894341157) (lf 6912925767) (lf 3473689) (lf 55528894341157))))) (node (node (node (node (lf 1204357) (lf 95119098552483) (lf 4765294601) (lf 3277083)) (node (lf 1140957193) (lf 102266259734699) (lf 1827027) (lf 3318163)) (node (lf 118207768879251) (lf 12148170899) (lf 13208400238163494748198) (lf 16644243480)) (node (lf 14966595743) (lf 139100905971885) (lf 811091) (lf 1835075))) (node (node (lf 10000375941) (lf 8412490009117514285188) (lf 778319) (lf 3326251)) (node (lf 1543675923) (lf 3154468903) (lf 1826911) (lf 3285391)) (node (lf 48930482233365) (lf 99517749035156) (lf 136355080093924) (lf 117659019165736)) (node (lf 106113677910173) (lf 106115691405495) (lf 16712007896) (lf 16644751446))) (node (node (lf 22541666164741) (lf 100617059360931) (lf 121510330671253) (lf 3522871)) (node (lf 15944596496389) (lf 35737416622125) (lf 1013431976714764448) (lf 3416479)) (node (lf 972865490711134344) (lf 100617260679318) (lf 7315497005) (lf 138550008840236)) (node (lf 8265006124671624741008) (lf 1581121) (lf 140203706269886) (lf 2081016))) (node (node (lf 24740957888517) (lf 128104984289447) (lf 999917878962077846) (lf 3424585)) (node (lf 117110136316053) (lf 97318390276241) (lf 1603336999258325028) (lf 1835143)) (node (lf 51129237020685) (lf 106115557187765) (lf 17047609518) (lf 117659958689846)) (node (lf 29139809902627) (lf 680003) (lf 3162383) (lf 29139809902627)))) (node (node (node (lf 1335443) (lf 125906229436579) (lf 1477229060987322376) (lf 3309861)) (node (lf 5436088337) (lf 11068532859376786292748) (lf 68725718491165) (lf 3424613)) (node (lf 100615985488019) (lf 12550824099) (lf 128108608413863) (lf 98966515908636)) (node (lf 14966579351) (lf 9298023808194401632412) (lf 1859795) (lf 1835087))) (node (node (lf 13221666949) (lf 30239724216359) (lf 663569) (lf 3522861)) (node (lf 82814444134824463330082835) (lf 7449600047) (lf 15101321375) (lf 3457393)) (node (lf 10330573015638421454868) (lf 65425170161703) (lf 109412288176133265261609002) (lf 16644374568)) (node (lf 123708011454623) (lf 106115691372719) (lf 8255266875) (lf 15436873830))) (node (node (lf 2751602697) (lf 8486285992611741450374) (lf 990909030104334484) (lf 3277119)) (node (lf 10182728842672787832836) (lf 35737416605737) (lf 1859683) (lf 3383707)) (node (lf 32437539397651) (lf 11584834533905444192282) (lf 68726792233005) (lf 14228553780)) (node (lf 2885984291) (lf 1441222253865320480) (lf 3187075) (lf 2885984291))) (node (node (lf 95118293082253) (lf 1044928033423917192) (lf 136903762043093) (lf 3162443)) (node (lf 117110136283269) (lf 864788446912512144) (lf 130307497681093) (lf 85772107743256)) (node (lf 121508719730837) (lf 103916399665309) (lf 8657936433) (lf 16644489270)) (node (lf 55528894275619) (lf 6778560517) (lf 3326223) (lf 55528894275619)))) (node (node (node (lf 4630585349) (lf 99517145063557) (lf 5436448837) (lf 3408169)) (node (lf 10805715081) (lf 130304812916909) (lf 15101304989) (lf 3359079)) (node (lf 7895918115861830975622) (lf 169328347856932) (lf 1071984270166999238) (lf 15033663516)) (node (lf 35736342749209) (lf 35738356244527) (lf 7986798679) (lf 15302557796))) (node (node (lf 188423) (lf 56628540203047) (lf 14430150867) (lf 3473717)) (node (lf 12013723795) (lf 16040468655) (lf 17114587351) (lf 3506547)) (node (lf 88520954929301) (lf 11437512780695877238806) (lf 7315742765) (lf 11543273516)) (node (lf 123705863938193) (lf 140200686117023) (lf 1711436586065690716) (lf 126459138850916))) (node (node (lf 92919001325701) (lf 1333091880732508196) (lf 103367511432038939215151174) (lf 3440961)) (node (lf 99516339626131) (lf 35737416572945) (lf 7181492323) (lf 11543085063)) (node (lf 102814874558611) (lf 105016045559987) (lf 16913375404) (lf 126455917625396)) (node (lf 11476967587) (lf 106115691421857) (lf 3285391) (lf 11476967587))) (node (node (lf 1187975) (lf 32438747504683) (lf 136904298930389) (lf 3293515)) (node (lf 1237015) (lf 3557187619) (lf 1062977070778040484) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 1657395038999150640) (lf 15033909306)) (node (lf 29139809902597) (lf 14228693124) (lf 3375385) (lf 29139809902597)))) (node (node (node (lf 78582687194285503361908741) (lf 125906229502117) (lf 7315628109) (lf 3522857)) (node (lf 14027071633) (lf 6936768500368374268044) (lf 139103322218709) (lf 3506535)) (node (lf 18143619768341) (lf 169328347742228) (lf 136904835916005) (lf 94569274638376)) (node (lf 35736342700049) (lf 34638576148527) (lf 16712007896) (lf 2080980))) (node (node (lf 1237127) (lf 127004935774371) (lf 14430134419) (lf 3408183)) (node (lf 1220629) (lf 12819226791) (lf 123710025179297) (lf 3187075)) (node (lf 119307280507017) (lf 105015642742935) (lf 8389501029) (lf 15033794604)) (node (lf 123708011454617) (lf 140200551866527) (lf 16980345020) (lf 16644882534))) (node (node (lf 756688309476966532) (lf 1333091880732491784) (lf 122610110881991) (lf 3227973)) (node (lf 99516339658901) (lf 97318524526761) (lf 126459139874978) (lf 12214919222)) (node (lf 1286173) (lf 855787295844221082) (lf 7449927727) (lf 102266795671606)) (node (lf 12013887651) (lf 106115624206496) (lf 3482023) (lf 12013887651))) (node (node (lf 1433735) (lf 10994736881380318601250) (lf 1008925627905638552) (lf 3490135)) (node (lf 47830836387863) (lf 3691405331) (lf 1892455) (lf 117657945423896)) (node (lf 4228128799) (lf 106115557073053) (lf 974899) (lf 125357211287616)) (node (lf 55528357404677) (lf 98531217821735768159698950) (lf 3490073) (lf 55528357404677))))) (node (node (node (node (lf 1335429) (lf 99517145063587) (lf 5973254153) (lf 3178785)) (node (lf 2214731789) (lf 102266259726498) (lf 1826971) (lf 3514795)) (node (lf 100615985504407) (lf 12550856883) (lf 13208400242012120989734) (lf 138548666662936)) (node (lf 10671579287) (lf 139100905971869) (lf 811059) (lf 2031683))) (node (node (lf 11074117765) (lf 8412526040113757855876) (lf 909391) (lf 3391789)) (node (lf 1812111379) (lf 4228243499) (lf 192420910841886) (lf 3342703)) (node (lf 48929945329673) (lf 846776247694688404) (lf 128108541542568) (lf 15033761832)) (node (lf 123705863954589) (lf 106115691405487) (lf 16712007896) (lf 138552827412566))) (node (node (lf 1677795333) (lf 127005875298467) (lf 990910679573217476) (lf 3359035)) (node (lf 29139004497941) (lf 35737416622121) (lf 1013431976714698912) (lf 3441021)) (node (lf 972865490711117960) (lf 104465886920854) (lf 68726792429645) (lf 17047060524)) (node (lf 8265006124671490523280) (lf 35738356162593) (lf 140203706269886) (lf 8265006124671490523280))) (node (node (lf 42334217805837) (lf 128104447385737) (lf 1777753) (lf 3457353)) (node (lf 99516339626117) (lf 106114751766673) (lf 13134568224772871192612) (lf 2031623)) (node (lf 103914654638235) (lf 106115557187757) (lf 7449976913) (lf 15033876534)) (node (lf 55528088969251) (lf 811075) (lf 3211535) (lf 55528088969251)))) (node (node (node (lf 89070240841860) (lf 99517413531813) (lf 1477229061658427400) (lf 3211559)) (node (lf 82209907429036952849055752) (lf 11068532859376786243596) (lf 191321264979996) (lf 3457381)) (node (lf 118209782145171) (lf 12550824083) (lf 131407143526599) (lf 100066027552796)) (node (lf 14966841503) (lf 9298010295745849426076) (lf 1859763) (lf 2031695))) (node (node (lf 13221798021) (lf 56628003282983) (lf 1712272) (lf 3375413)) (node (lf 10134659219) (lf 11879702699) (lf 140202833862871) (lf 3482023)) (node (lf 10330573011789929414664) (lf 11437260579116744491030) (lf 1941613) (lf 138549740404776)) (node (lf 106113677893785) (lf 106115691372703) (lf 2072701) (lf 2031840))) (node (node (lf 2751668233) (lf 8486322024707295297670) (lf 990910679573102740) (lf 3350935)) (node (lf 86321931657363) (lf 26941055115281) (lf 6913040483) (lf 10200743943)) (node (lf 1270031589472165906) (lf 11585104751532957909034) (lf 139104127590573) (lf 117659824472116)) (node (lf 2886000675) (lf 11806492703664705503264) (lf 3195139) (lf 2886000675))) (node (node (lf 95118293049477) (lf 1044931881915957384) (lf 136904298930391) (lf 3195211)) (node (lf 6641530511650192507012) (lf 1466419) (lf 125909316706469) (lf 92369177608216)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 7315529777) (lf 138550679928886)) (node (lf 29140078370853) (lf 11953940561512599404548) (lf 3457297) (lf 29140078370853)))) (node (node (node (lf 2483200005) (lf 125906229469349) (lf 6241787981) (lf 3424553)) (node (lf 11879456905) (lf 103915460010125) (lf 16980353237) (lf 3408231)) (node (lf 7896026205551489900678) (lf 169328347856916) (lf 1071984270166999206) (lf 125354795368476)) (node (lf 18143888220177) (lf 35738356244511) (lf 7986798647) (lf 15436775526))) (node (node (lf 319495) (lf 88858040197222780681601030) (lf 1745107) (lf 3506485)) (node (lf 14161207443) (lf 11745452199) (lf 17114587295) (lf 3228023)) (node (lf 119307280507029) (lf 93696104730988573316399126) (lf 68726792478821) (lf 11543371820)) (node (lf 123708011454621) (lf 105015911309487) (lf 1711438235534458972) (lf 16644866148))) (node (node (lf 92919001391241) (lf 10920688686960707141640) (lf 103367511432038939215151126) (lf 3473729)) (node (lf 117108525670547) (lf 4362477609) (lf 15504023779) (lf 11543830572)) (node (lf 10537361555) (lf 105016045559963) (lf 1957999) (lf 16644472884)) (node (lf 15235063971) (lf 106115624304816) (lf 3293443) (lf 15235063971))) (node (node (lf 1302673) (lf 32438613270563) (lf 123709622493337) (lf 3342667)) (node (lf 30238247673875) (lf 3557187603) (lf 1044961022799544484) (lf 105563317338136)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 1657395038864932912) (lf 16644522042)) (node (lf 55528894308389) (lf 15302434948) (lf 3408153) (lf 55528894308389)))) (node (node (node (lf 10000343173) (lf 125905692565637) (lf 6241755149) (lf 3195179)) (node (lf 14027202705) (lf 8707655931444491223180) (lf 123709890928797) (lf 3539303)) (node (lf 13745439023113) (lf 103915996995749) (lf 128108608659625) (lf 98967321215016)) (node (lf 10625473221738958618640) (lf 34638576148511) (lf 2040040) (lf 15034138710))) (node (node (lf 1368199) (lf 100617059377319) (lf 1728659) (lf 3424567)) (node (lf 15944596496403) (lf 16040452263) (lf 123709890961617) (lf 3219847)) (node (lf 720660063086346376) (lf 855784546461073558) (lf 7315693613) (lf 125355869110316)) (node (lf 123708011454609) (lf 140200551833775) (lf 17114710238) (lf 138553901154406))) (node (node (lf 1155085) (lf 92919941079177) (lf 999917878962176198) (lf 3342663)) (node (lf 117108525703317) (lf 106114751783085) (lf 1876069) (lf 1736711)) (node (lf 51129237069845) (lf 855787295844155546) (lf 13503516619794991923246) (lf 12214362166)) (node (lf 15235113123) (lf 106115489988768) (lf 3522821) (lf 15235113123))) (node (node (lf 1433759) (lf 102816082665643) (lf 1827037) (lf 3539287)) (node (lf 47832447000599) (lf 12282405043) (lf 61029808365607) (lf 15033630744)) (node (lf 6375612447) (lf 139101174472877) (lf 1007715) (lf 16644571200)) (node (lf 55528894275589) (lf 14362927238) (lf 3522841) (lf 55528894275589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140a3e3c2d30795 0x3a281c2350aba 0x2023e4c207042a 0x18c23e5c1b5034e) (w 0x16ac2d847cd8d8a 0x1f462ed86328f9f 0x19c23e9c49d0b71 0x420985d10d72)) (q (w 0x1dc03c83c28fab 0xec41dc838a8faf 0x19662f086588fb3 0x1a3a3edc2f1062d) (w 0x1f7e31a87dd8d5e 0x174c2e847e189c6 0x179a2e9c0010ba3 0x403985cf0d7e))) (q (q (w 0x1f960a6814b0fc7 0x13723f3c6bb0ca9 0x3411247e983ae 0x1b3431d47eb800a) (w 0x1a523f7c6510fdb 0x1fc634486958d9a 0x16823f9c43f0b25 0x1b1436147f588f2)) (q (w 0xf343fbc6530d87 0x1fee17983168ff3 0xc5c3fec7d10d8d 0x7dc18a47ff8b6a) (w 0x6b40df80809003 0x20160fd83149007 0x202403c1ef0629 0x17b2404c1a90372)))) (q (q (q (w 0x197c2ecc0730bb2 0x197e07583268bdb 0x202358c6b10b15 0x10e4224480b8376) (w 0x1b34360480d81a6 0x18c436285f6901f 0x117a318c12f0bef 0x178431c4811886a)) (q (w 0x204e29785ba8c73 0x18fa40ac4370b25 0x3b4007463f8d76 0x884007481781b2) (w 0x6641e84819841a 0x135c28f85169037 0x207621c85928a2f 0x191240fc2ff0685))) (q (q (w 0x1aec34c46458bc2 0xc1406c83228d33 0x208e36186a89043 0x168a412c43508c5) (w 0x1fdc1e8482788f2 0x20ae28e859e9053 0x16f2416c49d0891 0x125c2de482f8946)) (q (w 0x20ce24f84489063 0x11062c6844109ed 0xd041a2818b0229 0x179c35f866e906b) (w 0x17d241bc0730826 0x4b431dc63b0d9a 0x20ee23685a09073 0x164a41ec02f07ed))))) (q (q (q (q (w 0x148c2d3483f89b2 0x210628e859c8b4f 0x1eba421c4af0b7d 0xdec2de4845837a) (w 0x1a3635d868c908f 0x1cfa424c6e10101 0x1afc30f484b841e 0x21363e686528c3f)) (q (w 0xc8a427c54f0b75 0x189a428c30501a2 0x1afc30046278d8a 0x214e25784608c03) (w 0xc8242ac4370891 0xeac1ae48578606 0x216e103832090b3 0x1a2a42ec27306c1))) (q (q (w 0xb84040468b8d8a 0x18ae357862a90bf 0x177431a48618d92 0x8ec184834490c7) (w 0x219e0c1808090cb 0xeb41a342b38566 0xea40404869847e 0x21ae1d885c08753)) (q (w 0x1b22436c2f10631 0x21842d8486f8d5e 0xdfc4184861851e 0x21ce2d585b290e3) (w 0x20c243ac3930ee9 0x17243e1487786e6 0x21ee0c285c290f3 0xc7243ec3850641)))) (q (q (q (w 0x21f243fc3d1109a 0x82c19348818416 0x13ce26b84f29107 0xc72442c37f0b79) (w 0x221e34785dd0c6a 0x202444c84d07a1 0xc34007488b8572 0x12ac262488d861e)) (q (w 0x224611f8080911f 0x224e13781d304e1 0x22561d983b50101 0x6c43bd489787b2) (w 0x226e1c085bc9133 0xe1c2de489d8946 0x22862e4872e913f 0x16f2451c3b90685))) (q (q (w 0x60c44548a586ea 0xea2445c35d06c2 0xa041b043a7874e 0x229e25784c48753) (w 0x170a454c20504d1 0xef404048ab895e 0xbcc18d48ad8776 0x60c2e187b2915f)) (q (w 0x2262458c1ab030a 0x12cc2e141af835e 0x19be33784129133 0x22a2459c28106b5) (w 0x7dc3db48b585c6 0x1f7c18a48b78eae 0x70c03b81c69173 0x71e0c4815a8387)))))) (q (q (q (q (q (w 0xc5245dc4cf09c5 0x19b420948bd85e6 0xad4040466d8b9a 0xec42e148bf8136) (w 0x230e071844a9183 0x111a462c7ed0d81 0x203c32348c7886e 0x23260838080901f)) (q (w 0x232e254843b08bd 0x233610c83f109ed 0x125c467c4370899 0x172c35e85f291a3) (w 0x202066c001019a 0x19320c2c1850136 0xe8c2f9c5eb0d4a 0x13c0cf43a380e6))) (q (q (w 0x1cc2f285cd0c0e 0x23412a825d0552 0x193618083208b9b 0x234e0dc82e907b9) (w 0x88e1118007044d 0x113a113c6cd0cf1 0x96233cc49d08ea 0x15fc2d848d58462)) (q (w 0xf2a46cc4e311af 0x16ac1c985b10fee 0x1d04290871c91b7 0x13a426781fb03ee) (w 0x172446d48dd89c2 0xcc246fc2d30a86 0xd12470c5970462 0x6ac40548e38216)))) (q (q (q (w 0x13dc01183f48357 0xfd6466821904da 0x138a405c2f3100d 0x1a3c472c5b50afe) (w 0x18d42ed85dd0d8e 0x1f9c2fc45db8c66 0x17f634385fc8c67 0x239e15b81d9050d)) (q (w 0x23a6116839d0661 0x1a0420985d50ce5 0x7c60f8825c8bab 0x9a2339c23b0681) (w 0x147c27a41398272 0x23ae08583428d03 0x1682476c47b0b41 0xb4c1e848ef88e6))) (q (q (w 0x133c29f84e291e3 0x23d6085846291e7 0x17ea47bc68b0c29 0x4cc47cc6190d5e) (w 0x23ee16b804f04ba 0x104a47ec1990799 0x43c1a246718ce2 0x1f9e3f3861691ff)) (q (w 0x185a480c21d064d 0x1f9c12e46178d76 0x240e12183408fcf 0x1862482c2af0509) (w 0x18fc47045dd8bba 0x3ac19149078caa 0x242e3ef831a9213 0x1ca486c5f70265))))) (q (q (q (q (w 0x17842ff45e78bce 0x17e635d85f88bc3 0xc822ffc53d0b61 0x21bc347490f86ee) (w 0x21be2d884e10d1f 0x202488c53d09c1 0x1412489c2e705be 0x1664199491587f6)) (q (w 0x8ec41a491781fe 0x16c441185769233 0x247623785a09237 0xd1230cc8630c31) (w 0x7dc43648638452 0x3ec07b87e290db 0x247e178831481ef 0xbe41e487ef122d))) (q (q (w 0x1a3c27149218726 0x160c2c385b51247 0x249e0118058924b 0x24a619285910895) (w 0xd141a182bd10cd 0x24ae24b848890cf 0xc5a496c2f10669 0x24c6099892f8bee)) (q (w 0x18ce098863307a1 0xc9a499c1f704b9 0xf3249ac30106d6 0x4a249bc9170fde) (w 0x104a49cc3170bee 0x31c49846778cee 0x24f621d84629277 0x164a330c2270cc1)))) (q (q (q (w 0x3d422c493f89b6 0x250e07f812e9283 0x232ec6b90cb9 0x5ca2e5c6bd0b96) (w 0xa040f0494582aa 0x251e23f85c28503 0x2024a4c0570141 0x217a4a5c3bf0782)) (q (w 0xbc4403485f85d2 0x7ec0f78728929b 0x24942ed8314929f 0xebc1d6808092a3) (w 0x120423f845e875b 0xd0408388908903 0x41423049538686 0xd9c1d583da92ab))) (q (q (w 0x255e17888e087b7 0x17aa4acc1f70e7d 0x17cc03945eb8d4a 0xe8616482d90742) (w 0x1cc2f286bd0c0d 0x1bbc0fb87008be7 0xec437583ac8c0f 0xf401f833e8d4b)) (q (w 0x256e0858464867f 0x53c00085d10c05 0xd8644683608ba3 0x1ac2301c43f0175) (w 0x5541ae46b18d9a 0x43e087834292bb 0xc1c4afc15906b9 0x161c271496186e2))))))) (q (q (q (q (q (q (w 0x259626c81e092c7 0x191a159c09b0565 0xd4431786478d9a 0x171e25285c692cf) (w 0xa724b4c05304d1 0x173c000496b850e 0x17ae2f580728b9f 0xa0a4b6c3b107b9)) (q (w 0xec02e42838576 0x93e01f824e80bb 0x932125c03f0495 0xf408b424d807e) (w 0x44e01e8112822f 0x45208cc03d0231 0xec02c4115807a 0x16e01d805a80b3))) (q (q (w 0x249a440c3031101 0xe41fe49278076 0xfbe1f083ee87fb 0x157a212c425094d) (w 0xdc11b44a7884e 0x8e601b8238846f 0x140a2afc4371255 0xd407b45038b2e)) (q (w 0xe8616b83a081ef 0x2210c4210b99 0x177c00e40018bae 0x17362f48072803b) (w 0x23a039c5e500e5 0x17c4056408f8bde 0x74630481d0815b 0x14b2209c6750825)))) (q (q (q (w 0x1acc2c5452d8d42 0x162e35a858a8baf 0x2b22cdc6b70b35 0x1abc33340ad8d9a) (w 0x1796357869a8bbf 0x23a2f4c6af0d59 0x1a1c334408f8d5e 0x17c6343867c8bdf)) (q (w 0x742304c6c50c91 0x1b142eb41d18d8a 0x192635d86648baf 0x1872316c65b0c59) (w 0x196c00e461d8cb6 0x1ce35e8072803b 0x19ba2e7c6bf0b9d 0x1ae4308465b8d7e))) (q (q (w 0x166e35c859a8c23 0x104a000c6850001 0x193c31244138d0a 0x108c1f183fc8c4b) (w 0xff6020800e87c7 0x3a327c6d7001d 0x1b8400746658dd6 0x19a636e800e8ccf)) (q (w 0x3a337c6e9001d 0x1b9400746758da2 0x10860be84208cfb 0x182c33885470405) (w 0xcca101c5cb0ba6 0x164422645cb85e2 0xd8624183608c17 0x16c424685a90ce1))))) (q (q (q (q (w 0xbdc2e944838b6e 0xee41b142f585ea 0x1f3431e4685860e 0xbc42e583170d0f) (w 0xbc2a882a28d37 0x15c04046a187e2 0x10dc25584888d5b 0xb2c29988368d5f)) (q (w 0x1e3437187e28d67 0x1eac0f686b58f0a 0xdc4036829c8d6f 0xcc42bc834e8d73) (w 0x1aee17c822d04ea 0x1e4a35ec1f304b9 0xb34490879108de 0x1dc17546bf8332))) (q (q (w 0x108c2f683e28d8b 0x108e168857687c7 0x17b632185f108b1 0x170a115c22b01ed) (w 0x8aa366c391094a 0xe142de422b845a 0x1b5e16683ca8da3 0x14bc26584290aed)) (q (w 0x195c2f482cd0f26 0x1b862dc83930dae 0x1ce437086bf0e21 0x1d3235fc7730df6) (w 0x1afe35f85bd070e 0x1afc2de83850e99 0x4311827a8d7f 0xc1406a832284f7)))) (q (q (q (w 0x16f2375c67d0dc3 0x82c190492b8712 0x1afc3cd496f8606 0x25c616b83ca8d7f) (w 0x25ce1c987cd0ca6 0x25cc38880c7062d 0x24ae17886fb1256 0x24ac4b988070e71)) (q (w 0x1afc3cd877305e2 0x39c06a866e8d7f 0x1afe35f87989257 0x25ce3bc88470e99) (w 0xc4c44d80c70e21 0x11bc453489b8f9a 0xb3c030828e92eb 0x15e43f28350859f))) (q (q (w 0x19413b80f70b96 0x191c147828b00c2 0xc4c31a862b0c5e 0x1aec16882f9018e) (w 0xc4c31e862f0c8e 0x1c440f780c71136 0x1b7c3c087890e72 0x16e41bf83810a5e)) (q (w 0x1aee17c87790b7a 0xa2c03382790ced 0xe7c1ce85d9051e 0x18ac16782d10fcb) (w 0x1c4406383130c6a 0x221439c838103de 0x1b7c3c087890ef2 0x1aec2de85b90a5e)))))) (q (q (q (q (q (w 0xbe435f86fb12e6 0x1aee027825c8627 0x1afe1ef82e7112d 0x1412189c3130ee5) (w 0x13c0974973899e 0x1e6a4bbc6370bfa 0x11bc37f43138626 0xad42b149798b42)) (q (w 0xad61d8896d0b82 0x145428c82bf0ac9 0x25f617f832092f7 0x13d24bfc00701e1) (w 0x9324c0c4d70a3a 0x74c1264983857a 0x17d24c2c345057a 0x66438a4987844e))) (q (q (w 0x262e05781149313 0x26361a083450316 0xd1405e80f5025d 0x96c0f18229064a) (w 0x138a4c7c2ff04ba 0x13c4c7499183e6 0x264e32a85f90c2e 0x263a4cac4ab0b85)) (q (w 0x138a4cbc61d0bc2 0x1a4c27249998fba 0x198e34586629337 0xf324cec40d09ca) (w 0x22243fd499f909a 0x268630c825c9113 0x1aea4acc1ef12b1 0x244a4d1c6350bba)))) (q (q (q (w 0x26961ef83d9075e 0x1a413c866d0bc5 0xf42336c28f0516 0x1de438881991326) (w 0x16f41bd838705a2 0x1b4439c85a108ce 0x66444446d18df6 0x16f41c48711018e)) (q (w 0x18543e6880a9327 0x7bc4d4c6bb134f 0x1d3416b89930e72 0x26ae42683149327) (w 0x264e3b989930df5 0x7bc35d889b0c29 0x1d34442873905a2 0x1d3417989930ef2))) (q (q (w 0x1dcc37d87630da2 0x1dc17643138626 0x134427142ed80fe 0xc4c3cc45318a62) (w 0x3d41c8881e8627 0xd4e0e783528da3 0x2692189c3130f35 0x86c194488586fe)) (q (w 0xc4e18987229137 0xf2a0d0c5f30341 0xf324c9c2c7072a 0x9724d2c195072e) (w 0xc8a4d6c0450036 0x156c33849af85fe 0x156e2e785d30bce 0x17020f3c1e709c5))))) (q (q (q (q (w 0x12ac26349b18722 0x26d61d883429367 0xbfc4dbc3b10681 0x26ee1cf83329373) (w 0x26f612e81cb04b5 0xf624dfc19d0b99 0x8ac19949c18762 0x1140f8422b8662)) (q (w 0x7c6169871c808b 0x123a0f3c4d303cd 0xe0c39e448f8baa 0x6741e845d58e2a) (w 0x243a4e2c2d51387 0x1614282490f843a 0xbe407d89ba938f 0x23a617c88e89377))) (q (q (w 0xd424e4c6c30f9d 0x35433349cb82f6 0x272c1e649cd81ce 0x13444c849cb872e) (w 0x273e1c885c489a3 0x15362a6853b0ced 0xe761cf839d0b99 0x1b1a1cfc2e707bd)) (q (w 0xc0c33749d18c92 0xb5c40d49d3860a 0x275617f83249037 0x19a638780e70cd1) (w 0x275e39e837d0e29 0x1afa4ecc5f10c85 0x11bc2ce46bf86ee 0x92e15f824a93b7)))) (q (q (q (w 0xc8a4eec5190a2a 0x15244c849df86f2 0x16c43fe831493c3 0x279629e81f713c7) (w 0x279e3ee86c90b61 0xc8c4be820b1399 0x15c24f4c2ff0706 0x20a42db48239046)) (q (w 0x23842c484549053 0x1a7c34e86450be2 0x27ae2cb82310a0a 0x161447089d908a9) (w 0x11562cb89eb0b0e 0xbee17d82fd0b9d 0xbf607e80f90fc5 0x1164470c4330fa9))) (q (q (w 0x27ae17f834493b3 0x2322268c53909a1 0xeb41a083430492 0x223e248888e8a73) (w 0x111c224802d07ed 0x19062f286409193 0x207a4f6c1810225 0x13f42934985930a)) (q (w 0xc041b583208a4f 0xc3c4ae49ef841e 0x22ce18688b292bb 0x27c615e82bf0b81) (w 0x195a4f9c46d1021 0x16ac3b749f58bd2 0xfc400749f78eba 0x27ee2c8844893f3)))))))) (q (q (q (q (q (q (q (w 0x14623f3c7e707a1 0xc0c4fc49fd89ae 0x27e61928929060a 0x1aea4ffc39b0fc5) (w 0x23e40984a0185ae 0x280e02788f984ba 0xf22502c4930b79 0x148c2cf4a078caa)) (q (w 0x282e2f8869c9413 0x116222ac3fb08a9 0xc0c48c4a0d930e 0x115c4c3812c941f) (w 0x27d64fa8570930f 0x16e2508c4750b41 0x1ac43174a13892e 0x1a4c30e86ba942b))) (q (q (w 0x16fc1608562942f 0x12ac50dc5c31433 0x287e23a859c943b 0x4ba510c2d10d75) (w 0x16f231dc3350c76 0xba41ef4a238936 0x138c2c38916944b 0xf643f6868b0722)) (q (w 0x9740c886130c2a 0x158a513c0ff11f2 0xbc44004a29877e 0x28ae29f85709003) (w 0x16fa516c84d062d 0x14842cf4a2f894a 0x28ce0fb88ba9463 0xe8a51ac6950a01)))) (q (q (q (w 0xe441e44a37854e 0x28ee2c285009473 0x218a51ec435088d 0x178c034486385de) (w 0x83c43e406980e6 0x178e1fd850680e7 0x117c0c680af0225 0x20e42e5487d88c6)) (q (w 0x69448983d69073 0x116a4e0c9c10762 0x2f42244a0b9416 0xfec2074a3f862e) (w 0x290e29e891a9483 0x25ae108806f12d5 0x291600f802b04d9 0x20dc523c5a90b61))) (q (q (w 0x291a524c2cb0d66 0xbfc4ef45338a66 0x291e0fb825493bf 0x1a2c525c9630629) (w 0x7dc49986150f9a 0x30418b4a4d8a7a 0x179c2e685cf05ea 0x294624f84c4949f)) (q (w 0xc7418a80c905e9 0x2f4245844894a7 0x2436486831c94ab 0x13a252bc3fb08b1) (w 0x17242d84a598a7a 0xcc4129831494b7 0xcc629085a484a7 0x198e27086630811))))) (q (q (q (q (w 0x18e432282530795 0x16c2129c2f10cb2 0x10dc4194a5d8b06 0x29862c4845894bf) (w 0x10f4089818b0b85 0x1196257845f08ca 0x179419a85870a09 0x165c33f867b0c8a)) (q (w 0xcd432085048cf7 0x19ec22c85890b0a 0x165c07f846907f6 0x2d605a85928c83) (w 0x19ee18b8a550b65 0x1dca318c63110d9 0x5f448b4a559422 0x3fc2f086450262))) (q (q (w 0xb6c2a086b28bc3 0x1ace52a87748c8b 0x14ee2d4853b0b61 0x295621a846d0891) (w 0x293a531c1e9149d 0x11b42d14a658c72 0x4844cf831694cf 0x1acc3bb411f823e)) (q (w 0xf5c43d88be8243 0x211a3bbc3b107b2 0x694040499f892e 0x7dc27441a58366) (w 0x29a60f685d28367 0x173c535c0c3062d 0x29b60f681ff05ea 0x51251fc57d147d)))) (q (q (q (w 0xb6c1e84a6f820e 0xecc2e04a718336 0x14bc3e94a738ac2 0x152452e831494eb) (w 0x41c1a34a7783f6 0xb841d6808114f3 0x14dc2d843ad85d2 0xe0c32f45378b52)) (q (w 0x29f6118864094f7 0x10fe21f80b10911 0x232242bc20d10ad 0xff428c4a7f893a) (w 0x2a0626b82190412 0x1bea47fc30b11fd 0x25c1364a83818e 0xc241fe4a8584d6))) (q (q (w 0x2a1e286840087fb 0x2a260a0801f0289 0x452416c46b1059 0x16b41a84187830e) (w 0x17ac3028837029e 0x225443d83dc8bd7 0xe0c19446058102 0x2a2e29e88ba90f7)) (q (w 0x2a363bc82d30e71 0xca2547c2830d09 0x216a548c0e7042a 0x16ac359485b8606) (w 0x2a5610c82709527 0x1162059c0b3030d 0x16342264187938e 0x19ca4e3c8cd01d2)))))) (q (q (q (q (q (w 0x84413846738612 0x246254bc2e500a6 0x8413749198612 0x279c5454a9984d6) (w 0x160422c49e78a7a 0x1b0c2f885b10b03 0x133c28286970d3a 0xd0234ec5950a7a)) (q (w 0xc9254dc23f077e 0xd1206ac30501aa 0x112a54ec03d007e 0x1a3c2db4a9f87ee) (w 0x11241f4848b09c2 0x2a4c2d84aa18896 0xfc424c89c69527 0x1f242c88324938f))) (q (q (w 0x14242df47c98872 0x2a960fd831a9547 0x452553c3910b85 0xfc1a34aa98616) (w 0x158c2e04aab807a 0x3fc5058500955b 0x22ea505c59707f6 0x242e29f81fb1216)) (q (w 0x28be22d8557145d 0x2abe2e1818d1315 0x12ee25e84bb0141 0x9a2558c5630b7d) (w 0x28a42df4ab38046 0xf5c1d981a49453 0x9e429641a587be 0x17c42c5452d8ab2)))) (q (q (q (w 0x74434b458b88b2 0x8cc13b81eb0a0a 0x74617c84cf0b2e 0x1dea282c36d1525) (w 0xee42e04a938b92 0xd140c58340956b 0xfac1f687d4956f 0x245626789149573)) (q (w 0x23ca48cc00d1231 0xedc1a048f383f6 0x9b21dbc307047e 0xffa02cca8500b2) (w 0x2a7441a43ff8082 0x2aee2a187b8906b 0x25a24fec51f13f9 0xc1c1a04abd8422))) (q (q (w 0x7ec3a143a5874a 0x2b06074866e957f 0x27f24b4c2e912d1 0xc2c3374ac38486) (w 0x1a5451d8458958b 0x10d43d24a3b844e 0x10d43cf4ac78f32 0x24bc0964ac988ea)) (q (w 0x1392565c469125f 0x512272c3ed03fe 0x1dc02b8acd8232 0x2b463fe85b6959f) (w 0x1a6a347c68f0b69 0x186418a4ad38726 0x7660ec824c8c33 0x2a1a200c0410801))))) (q (q (q (q (w 0x3ac4e6403f807e 0xe601c83e2939b 0x2af21f1c4910d5d 0x2c48c46af85ca) (w 0x2a0628f8a809233 0x2382433ca9d10cd 0x3450743e587ca 0x27061be89c091c3)) (q (w 0x28ea4b5c00712d5 0xd417e4a0f8b2a 0x282e2348a0a85fb 0x1a8251dc3e11571) (w 0x109c2ad46a18052 0x156e16d8a48884f 0x2382416c4351059 0x17242ad48e18016))) (q (q (w 0x292602b813e8ab7 0x5d2543c1590911 0xdc41ae4ab982b2 0x2a7c0028112957b) (w 0x10d4408887d031a 0x2b5e24c844895ab 0xc3426d82050501 0x2b6630b8a068503)) (q (w 0x13120cfc5f3033d 0x174a2f9c4af08e2 0x255256dc1f503ca 0x225221ec4af087a) (w 0xec25784c90132 0xfce1f980308077 0x16d2264c27f0539 0x22be2d588af0ffa)))) (q (q (q (w 0xa724aac20d064d 0xfc430542b98572 0x26ce24a89b295bb 0x26ca56fc3ab06b5) (w 0x6941ec8895013e 0x1d9c3b886dd036e 0x56444683a88dbb 0x32c17a43a986e2)) (q (w 0x26ce2bc85b08ee3 0x21fe063819910fd 0xea600580070751 0x1c9a570c2f1122d) (w 0x14f43e14ae385ae 0x8f41404ae58f6e 0x2b9e2fb812c8503 0x2362574c2470681))) (q (q (w 0x18d43e887dd0d8e 0x2bb630e825a95d7 0x16ea577c84d0fb5 0x7ec45c4af18aa6) (w 0x2bd61788af391e6 0x2bde10482050aa5 0x2be60fb88b91465 0x24823efc7df1179)) (q (w 0x72c51d4afb8332 0x2bfe0fb825895fb 0xc72580c36f0645 0x40c1a24b0383de) (w 0x29c2a087d4960b 0x16c429981cd03ea 0xd441a788bd062e 0x194c32387cd0d86))))))) (q (q (q (q (q (q (w 0xca2583c9710ca2 0x1dc418e4b0981c2 0x9ee0e6827a8ee3 0x16da585c04304b5) (w 0x2c3e2a08b0d891a 0xcd2588c24703c1 0x19141e541cb8396 0x430682009627)) (q (w 0x80618388ea8003 0x209a306c68b11e5 0x128c3e14b158a42 0x279258bc7990e32) (w 0xf4258cc5790afa 0x28b440d49ab9356 0x972516c57d018e 0x24ea30cc57d0c32))) (q (q (w 0x14fc4c8493b8332 0xfd402c4b1b8af6 0x1122540c4d71502 0x20ba58ec447005a) (w 0x147c5404b1f86ea 0x2c8e26b85929643 0x1c62592c02307ed 0x2c9e05e80c71066)) (q (w 0x2ca62de83b9128d 0x2cae249849b0e29 0xc52596c4b50b85 0x15042474b2f8fc2) (w 0x16ce2d885b30a66 0x1c72598c30f0cf9 0x20ba4a7c94f12b2 0x2b54231482f8712)))) (q (q (q (w 0xe444ca4959886a 0x1e7c2cc876695ab 0x2cd623684751667 0x1e8a59bc5950ec9) (w 0x2cda59cc76b0b32 0x10dc4644b378b2e 0x1e7a59ec49d1677 0x2d063d68b3f8b2a)) (q (w 0x2d0e3b485990f41 0x19ea5a2c4690f45 0x15e42be87cd0d86 0x204e1bf88128cf7) (w 0x186431a856d1331 0x15ec2be81f7062a 0x2ce24ccc04f0adb 0x12d422f4b37966e))) (q (q (w 0x7dc3ca44b5886a 0x2ce416b86189673 0x16543c84b39809e 0x24ea5a4c797168f) (w 0xe24427493b8afa 0x213e3cd87390e22 0x2d2e2578a291155 0xb4427188130e71)) (q (w 0x7dc31a86190fba 0x1d8c3cd87951002 0x2792409c04f0af6 0x15e42be87951332) (w 0x17ac152834e9333 0x15f42e489e4854b 0x165c3b345eb8af2 0x2cc1ae4b4d8f5a))))) (q (q (q (q (w 0x1f042ca87a8969f 0x288e1c48a2296a3 0x31c0fd87110e72 0x15f418b83150f2a) (w 0x1e4c250871096a7 0x13c0fb861896ab 0x2d5e3938ae30f56 0x2d5c5088b390e45)) (q (w 0x2ce62cf85211056 0x2d5e2368a111681 0x2d5c3c9846f1691 0x21aa59cc5a11672) (w 0x63455447778eee 0x170c28583470682 0x2d6e1d8886b16b3 0x9323bec77d1686))) (q (q (w 0x28443ce4b4393e2 0x2d6c3bd4b5d8f66 0xf5a5adcb351422 0x1ce41d882c306fe) (w 0x2c6c02788131266 0x17743ee87230ef2 0x1df45ad8b530c6a 0x2ce42d0811b0b5e)) (q (w 0x167c290882b16ba 0x13c2b68b188efb 0x284439387ab0f62 0x15b62cf85211056) (w 0x15b439189990f35 0x167c290882b0efa 0x1df641d87928adb 0x15b62b68813923a)))) (q (q (q (w 0x16842b68b571691 0x2c6648e87929333 0x16842b68b571332 0x1e442cc87628adb) (w 0x2ce64a589949333 0x15e45a9c5c90bfd 0xf4020846296af 0x118e2b687c48083)) (q (w 0x2b125adc56d0f5d 0x3d40984ac58612 0x201c4b3812096bf 0x1d0c1c8814906ae) (w 0x153c4ca84ab0abe 0x15f424e87d30b7a 0x15b439687990af2 0x1f824b3cb5b08c6))) (q (q (w 0x15f43e983150a5e 0x22dc3f0c7990af6 0x2d6c18889670f6e 0x109a4b3c56d0e5a) (w 0xc5c2b889cb0182 0x196431c85e90242 0x10dc2558a870c8e 0x1b2c364842b085a)) (q (w 0x14bc2d8891b0d82 0x1b9c3c385790afa 0x109e24f856d0b92 0x25c422982a90071) (w 0x1954097840d04b6 0x6542fe85ef0bba 0x18dc31a87d1033a 0x17242be83171262)))))) (q (q (q (q (q (w 0x173201cc04f05ae 0x27141e8817d0552 0x177432a825b12e2 0xb5c2e486350fa2) (w 0x2b1c2358b2688a7 0x20d2593c7990f4a 0x10e40078b61848e 0x1db45628593153a)) (q (w 0xe459384510b32 0x135c27c83e907e2 0x18640f1811b09fa 0x15b43cc82d7009e) (w 0x12bc235845e8073 0x16545b1c7a5158e 0x2d963cc87bd0802 0x7d40f284270072))) (q (q (w 0x28b438c804f0c32 0x15b43cc85c905ae 0x1f0c3968b5b08c6 0xe62b6877f12ce) (w 0x1cb401c85eb0f6d 0x15b43bf89670f86 0x25c4196825a8073 0x114c32986150b36)) (q (w 0x13f45638a3f0cf6 0x127c5b2804f08d2 0x172416b8a2d0e32 0x1e6423386e70f1e) (w 0x1cb45ad84630ada 0x15b43bf89670f86 0x5ac07740398072 0x2c742de84c5015e)))) (q (q (q (w 0x11ac24e882d08c2 0xc52077c4af086a 0xc1c451442795d6 0x1db41d8899488a7) (w 0x223a2cdc56d0b32 0x10445583b31006 0x166c3d28ac708d6 0x2d6c231856d0f32)) (q (w 0xff201cc0390083 0xdd41ae43fd8616 0x60404881c486eb 0x164a0e2c17302ea) (w 0x147c26b88cd158a 0x186625c84608b37 0x19ee12183fd13f9 0xd261dc83070691))) (q (q (w 0xdd2204c4190811 0x5661dc830702b2 0x135c466867b0b25 0x84c3a143758a3e) (w 0x19ee297854309ea 0x90c28c8a9907f9 0x16543de48038b1e 0x35c560482d8f4a)) (q (w 0x259e1c485529147 0xa5414c804304d1 0x259c38c87d91276 0x26541ff846913fa) (w 0xc4424e87d30b7a 0x1e945ad80390486 0x1dfc23187990ada 0x3bc3cc42998ada))))) (q (q (q (q (w 0x15b408d83110532 0x1eda14ccb5b08c6 0x127c467446396ae 0x2f406383e90e32) (w 0x18e4346831709c2 0x2b945ab86cb0d8e 0x1edc5ad857b0afa 0x90c3e183ff13fa)) (q (w 0x166a49dc56d0072 0x1f443638463086a 0x15b42be8b27062e 0x24ec2288b5b0072) (w 0x1dfc3cc856d0f86 0x146a14cc2990ada 0x2d4337446387fe 0x12bc2358461119a))) (q (q (w 0xcba05acac70f4a 0x15f436087ed139e 0x15b42cc87a5095e 0x1edc5ab832f96b6) (w 0x8f42868511016a 0x117c3bf80390452 0xc4408d80ef0f86 0x12bc235846101ea)) (q (w 0x2b1c3e28b5b0f4a 0x15b414c876d0b32 0xb2c0ca8a4e8a1b 0xf2c1e681ed05b6) (w 0x1a34196891f09ca 0x1b1c19786590c72 0x1edc2e48b570d96 0xe42bd850d0a2e)))) (q (q (q (w 0x1dfc37387870f1e 0xc4408d80ef0f86 0x12bc563846101ea 0x1e945ad846b0f8a) (w 0x15b414c876d0b32 0x2a0400680b4865b 0x78c161826a816b 0x18e42f4891f0ae2)) (q (w 0x2b945ab86cb0d92 0x14242e480b50f6e 0xcb42ab85130a1e 0x3bc235845f0f86) (w 0x16643d28ac7095e 0x2d6c01c877f0eda 0xa643e283110236 0x15b43cc40398ada))) (q (q (w 0x2d2c41640398072 0x165c3b68b5b0f8a 0x1042b680390f7a 0xd041858b208073) (w 0xe437f40418486 0x168423d8708816b 0x1f1414cc7b30072 0xcbe2908400865b)) (q (w 0x11cc085893d0b4a 0xacc015826888bf 0x11ce02a8a890286 0x1c021fac51f07e9) (w 0xe437787070bd6 0x143e41185b08a1b 0x1e4a288c051028d 0x15b605a85178fea))))))))) (q (q (q (q (q (q (q (q (w 0x166e37e85950e05 0x16961c885570b8d 0x1f742718a750df5 0x15ec2be83150c6a) (w 0x20ac38086070072 0x14322bdc8ed0072 0x15b4476857b1056 0x143447686f68a1b)) (q (w 0x166a286c56d0072 0x15b401c850d11da 0x254a286c56d123a 0x2d022bdca9d1296) (w 0x28c42cd88ed1462 0xe44bc45c78072 0x14342e3845f0b8e 0xfc4562881488bf))) (q (q (w 0x124446345c789ae 0x1c1423b85c70c0f 0x171e3d7882d0072 0x14bc21485570ae5) (w 0x12ac2dc84c70b7e 0x1bde31a85e90926 0x1eba2e3c5c70f31 0x171c45b87b70fc2)) (q (w 0x1f0a380c3110e5a 0x171c3db87010bd6 0x171e22f877f0e5a 0x12bc238843b08c1) (w 0x171c085832d0f5e 0x10ee01c845f0e0a 0x1abc17288a90cdd 0x17ae2b084628b8f)))) (q (q (q (w 0x90c2bd80810b1e 0xd1c2398ac48e03 0x2cea3f0c6e9068a 0x7ec3db4823892e) (w 0x171c54287430a3e 0x41c081870100ae 0x22a60f182430dd2 0xfd43578abf0f6d)) (q (w 0xd1c2c78ac51296 0x90c37488a9068a 0x22a623b879887eb 0x24ee41682430fc2) (w 0xffc4fe88230f31 0x1c14454882d0486 0x51a411c7af0072 0x18e418d80bd1152))) (q (q (w 0x17242a185b10d96 0x15c0dd85c70e86 0x24ec08381030e02 0xfd43d788230f86) (w 0x15e42be882d0486 0xfd601c87050dd2 0x1f84380c4710f5d 0x2042c886188fc3)) (q (w 0x1eba30cc10b0af6 0x186402b81450376 0x36c067866e8c33 0x1c1438083f4819f) (w 0x1ba411f86190072 0xe438283f50216 0x10ec1fa810b0fc2 0xe422f87050efe))))) (q (q (q (q (w 0xdcc2dd40db865a 0x12bc50c88aa87eb 0x1bcc2cc86fc8877 0x186616583ca88bf) (w 0x42435647e18732 0x1432084c141028e 0x165c381450d9462 0x24745a646ad8de6)) (q (w 0x143606d850d166e 0x19ba379c3930241 0x17ca10cc2190412 0x16fc2b081ab0926) (w 0x1eba2f9c4af0dd2 0x1db42cc87a51086 0x1c0e286832d01b6 0x15840d5888f0f31))) (q (q (w 0x1ef43d786e90e06 0x1c1406d876d0b2e 0x1c04286832d0072 0x1c143b685990f4a) (w 0x36e01c80db0a1a 0x17020d5c023153d 0x117c1d8859f16b2 0xe44bc80390532)) (q (w 0x24c1f9800e88bf 0x22141ee80810446 0x4f409d81070612 0xd0401e8103026e) (w 0xec4435850b068e 0x1684518899914e6 0x1fd441583110b3e 0x104209ec45f0532)))) (q (q (q (w 0x5c41c743f38852 0x244c049847f090e 0x41c3bb83dd0102 0xd1c01e81370276) (w 0x21ac2e1850b074a 0x11ec59983b114e6 0xc4409e859f0b42 0x117c477829908be)) (q (w 0x1c244778b50807b 0xec445580b48127 0xf404986ad0b36 0x6f415a40b58072) (w 0x4ec48e8b368277 0xf404980b50ada 0x2a2201ec0db0072 0xd1c56282491012))) (q (q (w 0x19ba049c6e90686 0x16c205acac515d2 0xeb4137413b9246 0x1bdc3d7413d8486) (w 0x51c0f780bd0636 0x20442f80510e5a 0x24c0818107016a 0x22143a18a730afa)) (q (w 0x1461d883dd0586 0x16643d285f30f5d 0x19c14740938eda 0xac33740678a8a) (w 0x29cc4048050816b 0x1ba401c8705065a 0x1eba028c03d01b6 0x14414cc79908ee)))))) (q (q (q (q (q (w 0x24c01e80390e0a 0xf401c8705065a 0x24e12183ac80a3 0x265415ac03d0f5d) (w 0x16643b683b10637 0xf406d87c50f4a 0x117e4ca87ae865b 0x1f12286c8a70f5d)) (q (w 0x1eba18dc03d0636 0xc6c19685458076 0x15b601e80db0f8a 0xad445384450c0d) (w 0x1f14196856d028e 0xad601e80390e0a 0x36c18d85450289 0xe438287c5065a))) (q (q (w 0x14bc3ff4445807a 0x87c016850909f6 0x5b4079838f1196 0x122c0a385bf017a) (w 0x1ebc25788a70076 0xf7c15a8445020a 0x1c1418885790afa 0xc6c1d5832d0072)) (q (w 0x1443e180db0f8a 0x122c2864105807a 0x7bc2a180bd115e 0x25c3a1872d028e) (w 0x1c14082891310be 0x22541da832d0072 0xc6c1d581210dd2 0x1443e180db0f8a)))) (q (q (q (w 0xe43828701007a 0x1f12082c32d007a 0x2914396421f965a 0x22dc289850901e6) (w 0x22bc465888f092a 0x122c0a385bf017a 0x12bc21e88a70076 0xc6c1d581210f5e)) (q (w 0x1c1406d83110a7a 0x1f1402887c30072 0xf408287b7065a 0xe4382832d0e02) (w 0x1c1406d8845007a 0x20201dc039007a 0x27c412684b911a6 0xd0c1a383090b86))) (q (q (w 0x1f143b683b10216 0xec41687bd0b2e 0x36c01e86e90e0a 0xfc446140398072) (w 0xec455587768077 0x1460068b60807b 0x216c19180b50641 0x81c10a866e816b)) (q (w 0x344070866e81b7 0x16e010805a81e7 0x41603b8183027e 0x2b6c15ac7710629) (w 0x64c0cd85cc8637 0x22e045819e865b 0x7620d1c1a302dd 0x260c4f541d9856e))))) (q (q (q (q (w 0x2aac4488346856f 0x81c10a8666887b 0x173c3078236888b 0x81c10a867c8973) (w 0x13ee11f8268840f 0x9a416e82e50101 0x29422c4205840a 0xff447a40a58866)) (q (w 0xb542e643fd8b22 0x50404a88668a13 0x133c4f040958286 0xc6c17b8a6a8a1b) (w 0x68e0a981a28637 0x144e2c1857f165d 0x116a2a2c0e30cdd 0x1b0c439456d87f6))) (q (q (w 0x15f60fd831c8af3 0x166e54f802f0895 0x146428a81d30495 0x14561808b008497) (w 0x19ba2f9c02907ed 0xf32303c20d0442 0xc3c3f946ad95de 0x1c06070889a8def)) (q (w 0x1322381c30d0b25 0x274c19244c985ba 0x199c2228b088ee3 0xad23bbc85b10a2) (w 0xad62f385cd14da 0x19f23f9c3730b79 0x34419247ff90a2 0x64c15a40d1860a)))) (q (q (q (w 0x20b62c783249047 0x18e41e8831b0a11 0x88419445098cb2 0x1524568484381c2) (w 0x37443d4845900a 0x106420e84e890cf 0x1484121826a883b 0x17962f285fa84d7)) (q (w 0x8aa039c2ff00e5 0xc14327487b85f6 0xca41918215041e 0x2a44375464f90b6) (w 0x9cc14546eb90b6 0x1c641d4892a910b 0xbe409048918e86 0x5540e286029137))) (q (q (w 0x180e06d872c838b 0xe1444080f30645 0x86c105866e9103 0x25cc43186b0914f) (w 0x28aa431c695099e 0x54405d48a985a6 0x7c13440bb821a 0x11c00e899a82a3)) (q (w 0x18ca00ec06503fa 0x5ca461c19d0096 0x138247ac155092a 0x263a1f0c3e107ce) (w 0x8aa1f3c5f90c2e 0x6544df49238b0e 0x5be1ac816e9257 0x208a11bc611046d))))))) (q (q (q (q (q (q (w 0xf2c1e682db0596 0x218a1acc6590c72 0x18461fd82271282 0x5dc411c06f0cdd) (w 0xce019808a90c7 0x22e1b6830112bd 0xf3e0ce82db079d 0xc5a0cdc19b07a1)) (q (w 0xe42e542f785ee 0x24ee0dc8a488b97 0x245236ec3790db9 0xc2c05d49158b2a) (w 0x24f62e489708177 0x1424b3c03915a5 0x2c10240518612 0x23d61b888f4840b))) (q (q (w 0x20e234dc0390d35 0x16b429648398072 0x11ce00184728a5b 0x15b2082c18b0209) (w 0xe4129418b8b2a 0x761f6801c84a7 0x72296c5350a59 0x33c431401d818a)) (q (w 0x15b62c183328a6b 0x22442d6c20f1269 0x7c41e848638e86 0x13820f8c1991036) (w 0xe4436b48918a8e 0x38411083248daf 0x71624c81c492f3 0x15dc24584290985)))) (q (q (q (w 0x3a433a49838b6e 0x213418d467581ae 0x14460718510931f 0x21363e3884d123d) (w 0x1002017c02f001d 0xb540cd49999646 0x34e069854485ab 0xca419083031399)) (q (w 0x83c4cdc3830a8b 0x273e1148914937f 0xfac2a384170cc5 0x2866234879e93c3) (w 0x2422516c46d12b1 0x35c0074a3f86da 0x127c4198a45963a 0xea436c8475086e))) (q (q (w 0x20ce53089168db3 0x292606b80e90cf9 0x290e16d842d1485 0x5da530c3e91479) (w 0x29142244a6b81d2 0x66406386ac948b 0x29b632883cc8d5b 0x18ca53ac0c70d35)) (q (w 0x20ca540c04f0332 0x20ce07f87ed044e 0x1eb226ac4d50a01 0x2a663cf876714fa) (w 0x2a7e07680d90cf9 0x151c20689d10b61 0xdb432f43eb87d6 0x1b40b786b88a8f))))) (q (q (q (q (w 0x2d641080b482df 0x232a32fc307147d 0x1ae623584351332 0xdc40bb88f51045) (w 0x36433748238752 0xc042a348cb81da 0xb3456c86bc8a8f 0x26660fb88bc91eb)) (q (w 0x28124d0c1f71342 0x216c33349d186de 0x28161c38a910dc2 0x1454221c4430b79) (w 0xfec4194a3f86de 0x36a548c7ad0ece 0x3ac2a3817302aa 0x2d617f80b49557))) (q (q (w 0x23d2411c8a31045 0x262c40f48f5809e 0xbfc4c6807f057a 0xbfc3708834857b) (w 0x30406486b6957f 0x1a6c48f87e1032a 0xf3c31e87cd079a 0xf3e2e587ed0ca2)) (q (w 0xc5235bc1fb1099 0x21362e982f503d2 0x28561798a150ff5 0x1e92375c6eb0e4d) (w 0x121c2e14ac19156 0x19a419f800e95a3 0x12142c9466981ce 0x19a410a89d4890b)))) (q (q (q (w 0xbfc19f8673001e 0x142c2b1433f82ba 0xd042e0859f13e2 0x85c26e466985fe) (w 0xcfc05b80d50b26 0x207c17f89030ce6 0x3562ef840e816f 0xcfe41b855b1385)) (q (w 0x984259898b13a9 0x1192130c59f0b86 0x3fc573440f88de 0x16a42e4833e88cb) (w 0x1376363855a867f 0x1e454d8aa90879 0x6540ce8a368bbf 0x270e24386849317))) (q (q (w 0x207a12ac1f304a9 0x126c44f426184c2 0x76e0ed84848937 0x1d9a51bc2bb0ac5) (w 0x251c2de487590ea 0x2b4e1c8845e9553 0x1eac56cca090e4d 0xa0a573c1fb03de)) (q (w 0xdcc3428115001a 0x114c55480b3031a 0x257a554c5c30b82 0xbfc54e495f85fe) (w 0x2c0646f876c95d3 0x245a3fcc7f90b61 0x194c3f686c314ba 0xb4c2a183cb0ca2)))))) (q (q (q (q (q (w 0x1fdc2824a5d8b92 0x172416985430796 0x39c0e9800e8fef 0x25f44d786e1157e) (w 0xee41a040e795d2 0xee41b6895e935f 0xaf615e824c92bf 0xf2255fc69309d1)) (q (w 0x12dc2e14b098ca2 0x28562d58a14896f 0x20ca591c1830785 0x248c4c848338b32) (w 0x1f5c21749239636 0x2c9e2e187d7898e 0x1f5e45584af0fad 0x1d7617882f30eb9))) (q (q (w 0x60c2df82c10785 0x1f5e45584af0fae 0x2cbe4a5809d0985 0x154a554c3b91551) (w 0x16e403988ff1642 0x1ce39682430926 0x276a590c1cd069d 0x103e257840f1546)) (q (w 0x1c0e980f113a9 0xd141df824d001a 0x17fa4edc2ff103e 0x1fb436183330b06) (w 0xbf2551c6510ca6 0x2cce4de825b045e 0x25822b1c4fd0ac5 0x3fc41c49618772)))) (q (q (q (w 0x103e207843a9073 0x5ca21dc47f1435 0x5ba048c1750122 0x5be04087cb05ca) (w 0x1bc4b582bb0539 0x1bc15c896a82eb 0xae40ba85c08573 0xae60ff8a6882eb)) (q (w 0x36c45681550121 0xdb407585470116 0x22e3d7849f0dd2 0xf3407f83911581) (w 0x1f442fe8655025a 0x22c3ab87db0c6e 0x214a045c7af0f32 0x3fc3d28ac708d6))) (q (q (w 0x172a15dc79901ea 0x214e1e6847f8fde 0x36c145815510b9 0xdb4180854703c6) (w 0x9f4042828c8a8f 0xe6c0f486210b9a 0x247c42685330732 0x151c3ab80c110a6)) (q (w 0x4c31387cd0d86 0x150c1e886330ca6 0x1b9c1a5808b05a6 0x1f0c3cc87870f1e) (w 0x1db43d782bb0e86 0x105c031808e8027 0x49c0608a4f0faa 0xe641cd81e903f2))))) (q (q (q (q (w 0x214c48f87db0a66 0x1b0c2a385b70eae 0x194c32b86270f9a 0x4c169854307a2) (w 0x1db43e187af0576 0x1e1c39687990e86 0x1f6a009c6e70f1e 0x2424222406388ca)) (q (w 0xdb418086e10a8a 0x1f5420b85768117 0x14cc06080c903d2 0x1b0c2f487db123e) (w 0x20a432986570f9a 0x2a342a1808f87a2 0x1e0439c879b0e9a 0x49e1e287890dbe))) (q (q (w 0x17fc222c0ff0b01 0x1d543a9874f07f6 0x1b0c32882270eb2 0x2aec2b844658ca6) (w 0x1e822a3c2d31152 0xe4435b857795c2 0x11942a385570b82 0x194432b87ed0bd2)) (q (w 0x282a232c2d307a2 0x17042c0c4a50aae 0x214c310c391154e 0x1cfc39d84cf01fe) (w 0x1d3a42ec7310e82 0x15da454c75914ba 0x17041c888a915ea 0x1fb42f485470aae)))) (q (q (q (w 0xf445a286510cae 0x2cdc42e82d308ca 0x1484291832f12b2 0x119608d8a1f08ea) (w 0x1cf42a182d3011d 0x1d443c2878d0dc6 0x23e09384650f62 0x194c3b5860d0ed1)) (q (w 0x287c1e885210a46 0x1ccc3b3874905a6 0x23e045808f0ec6 0x1c8c093ca110e4d) (w 0x4e009808f08cb 0x1e94563846b0891 0x1d5c3f680eb122e 0x127c1e688530ca2))) (q (q (w 0x1ebc1c982f90576 0x1e42047c7990eda 0x1e4c546891d1242 0x1cf22a3c3c50ec6) (w 0x1ec43b3857791be 0x23c09085471422 0x1e82009c0130242 0x21e4009460d8d6e)) (q (w 0x22a62e4879a90bb 0x1efe3df8af50f71 0xcc429185c90eb2 0x24264548475143e) (w 0x1dba4acc5c90e89 0x17243d8496b8b92 0x25644b589091417 0x217400988a10116)))))))) (q (q (q (q (q (q (q (w 0x151e50885469143 0x287c19885230f7d 0x151c50547bf88ea 0x4c42e88a10242) (w 0x151e1b68aaa8027 0x21341e582c51255 0x11fc3e342c58ca2 0x247c0fc8a4e88ff)) (q (w 0x1d5c569847e90bb 0x6443cc849f0a8e 0x4c3d787430576 0x4822a3c76d0e5a) (w 0x1f0c3a1854711be 0x9dc51d45478eda 0xd4427080ab04f2 0x182434585d7069e))) (q (q (w 0x165c26783330c7a 0x2ae2a485ab05f2 0xcce3e185c90a8d 0xb120e7c1cf04f9) (w 0x1fb406080c90f9a 0x3fc570869b0c7a 0xb1448e8790858b 0x1e2436f87810e9a)) (q (w 0x2974306874e858b 0x127c50f89750a46 0xb160c88ad5058a 0x138648f81e910b9) (w 0xa3414781cd04f9 0x16dc2d8833f083e 0x1954363853b0a86 0x138431a87d10c56)))) (q (q (q (w 0xe641e385e70c3e 0x1e343c2819d032a 0x474577433f8dc6 0x1d4419f847f0f8e) (w 0x22c1a585c9058a 0x19fc1f68a64858b 0x8d429e845b0cc6 0x1cfc1fd84cf0466)) (q (w 0x1d0423480ff0c82 0x1cec25284290a46 0x1314265859d0662 0x127c23a803912ea) (w 0x1cc436a87350e6e 0x64416287390e7a 0xb16045819d032a 0x1da448d81fb0a25))) (q (q (w 0xb4c26585230852 0x127c23a8a1f0a86 0x1ccc3b3874912d6 0x22c0c882c50ec6) (w 0x1ec43df8758858b 0xb143cd87450ede 0x28443cd408b8116 0x23142ff42c591be)) (q (w 0x284439c433f95c2 0x15dc3d842c5858a 0x10a448d42c5858a 0x11d42a182d30996) (w 0x1ccc3b3896b093e 0xb143b1876f13ee 0x11940c8808b0242 0x20ca009c0130666))))) (q (q (q (q (w 0x22e3a7875507f6 0xb1618b80c11099 0xf241a682751255 0x12ac24482d30292) (w 0x3040f485d3086e 0x1b9c4b3891f0192 0x1e6415d87870f1e 0x182432882f90726)) (q (w 0x2b8431e87ed0f9a 0x4843ab87a50726 0xf1458f889f0fae 0x5742d78b170eda) (w 0x7ec48f43338f32 0x1d0c19987ae878f 0x281439143338026 0x2c9a20fc89f0946))) (q (q (w 0x2a3449081910956 0x22943eb81210f22 0x5741e28b550f26 0x287c3a8447f8026) (w 0xd32270c71f0a46 0x7a435a85d104ea 0x259c48f80c90182 0x1b8c3c282f90726)) (q (w 0x6540ce87cd0c12 0x3fc57089210c7a 0x287c236879f05a6 0x111a0f4c3930b3a) (w 0x148c278872708ea 0x138421b85b903d2 0x11a41fd85ec83d3 0x1d5421880ff122e)))) (q (q (q (w 0xcc4464874f166e 0xd3608d847501de 0x138623684351191 0xe4c38f834d0ea1) (w 0x107c25181e905f2 0xcc43d1434d82ba 0x1e7c3d0847515ea 0x10c42348a568a77)) (q (w 0x11d419888c90f6a 0x1f342f883c70f56 0x3fc570863d0c86 0x128c27080390a76) (w 0x1fb457045478726 0xf1c41d862f0e4a 0x7a41a685470e52 0x128c58f81210726))) (q (q (w 0xccc20f815d08fe 0x287c3b341e98026 0x1daa1a6c7630a46 0x1d9c23a88f30662) (w 0x22f431a87dd0ec6 0x4841a6876903f6 0x1d8c3908749163e 0x4c199841f03d2)) (q (w 0x148c50f873c83d3 0xfa446e434d8e72 0x1cf41e3ca1f0cf2 0x259c31e80bd0d16) (w 0x138439d80ff15c2 0x14bc1c9834d0e7e 0x128c58f85b90242 0x1ce4399871d0e62)))))) (q (q (q (q (q (w 0x4c199841f03d2 0x7a63638a5a8027 0x11341f484e70d1a 0x133424c87b703c6) (w 0x1edc2a487990b26 0xc943e485ab042e 0x197c17f80eb0242 0x1402199c7990dd2)) (q (w 0x143c355857f0d32 0x2b0c3de83fb0ae2 0x17242a182d307fe 0x22ac2e087a50aae) (w 0xccc3ab80390772 0xd363d787430f86 0x12bc1ba84011021 0x298a1bac43508d6))) (q (q (w 0x22f40ce83950192 0x272c1e887c70ff6 0x1b2c32386590c72 0x150c16985b10d82) (w 0x4842d582f30b92 0x1e1c3c786e7069a 0x1d0c3e183330eae 0xb1617a82c4869b)) (q (w 0xbd6009834d0e59 0x24aa1a6c2d30e85 0xf441e5828b054e 0x294c36586590c5a) (w 0xa9e0fd854914ee 0xa2c1e8898b0795 0x18d43e8862b0caa 0x1b9c195834d054e)))) (q (q (q (w 0x7ec2a487870f1e 0xd2c3a183330eae 0x7a21a6c7c30b92 0x4842d588bd0fa2) (w 0x1d5c0fd8549069a 0x1edc3a187c30666 0x7a6009872d05ea 0x12ac4ca8ac31451)) (q (w 0x2d217ac37507fe 0xbd43d74333870e 0x2b541e442f58f32 0x10541f68068869b) (w 0x1a9c25384e90ae6 0xd340ca819d0bb2 0xa3c145827904ea 0x17a432a82d31176))) (q (q (w 0x18d43e8862b0fba 0x5642978121117a 0x1e3c373815d0fa6 0x1edc3d781fb0f32) (w 0x1e64199875705ea 0x4c396874303d2 0x986130834083d3 0xbfc07387f70722)) (q (w 0x279a073c91d0e9a 0x1e5c07381fb0a26 0x1e4c2e487951462 0x4c0f48a090236) (w 0xe4405b40e78f36 0x284419586eb0fee 0x7ec57582a6816f 0x172416980b70ea2))))) (q (q (q (q (w 0x1eac3c2878d0dc6 0x39c5048a110f62 0x1e5205bc01303d2 0x1ee2073c79b0a92) (w 0x2dc50485430a7e 0x2de0f4846503d2 0xf3409089c90ca5 0x1cf2153c3910772)) (q (w 0x7a417ac7391422 0x1f7c47940b7816e 0x1d343cb833383f6 0xccc3d6434d8f2a) (w 0xd3450887ab0ea2 0x48450482f51462 0x13c4223433382b2 0x10dc3938475143e))) (q (q (w 0x3a1bac5b90e46 0x3a42c685911622 0x11d41e38a7f01ae 0xa2c395872704e6) (w 0x18ac3ee82d311e6 0x88c4a783150c6a 0x16e429783750e52 0x1c7438f84a305e6)) (q (w 0x48419987230da6 0x7a405b8159083e 0x15b42d840138026 0x194c3f686c31366) (w 0xa3a05bc3cd0ca2 0x179c17d85cf0396 0x230c02380bf02ca 0x19443f68633025a)))) (q (q (q (w 0x19542fc86530c4e 0x1e92023c19907a2 0xc0402384690d72 0xe641cd83930242) (w 0x26cc3d782bb016e 0xf4432986c30b6e 0x1e3c37385c905a6 0x6643b687990f0e)) (q (w 0x1c643e185430e86 0x172447840d78e86 0x31c3ed87d10caa 0x1f0c3b680d70eae) (w 0x1d0c00987190332 0x3a65b1879881af 0x5662e085810b85 0xa3c14681eb04f9))) (q (q (w 0xe641cd85d900c2 0xaec33b8aa30c4a 0x1b0c3d785371366 0x20a4329848d0c4e) (w 0x172416988df07a2 0x6643c3878f0dce 0x1f0c06b87b70a92 0x4c3a1876d0e32)) (q (w 0x1e4c236879e81af 0x1c4450887148397 0x133c3108a5c83d3 0x28243cb87910f2a) (w 0x88e3c98a31123a 0x1e7c50c83fb0889 0x1eac51687ad0bfe 0x46c291832f0a42))))))) (q (q (q (q (q (q (w 0xe641cd804684fb 0x1e7c50c80ff016e 0x1e34371827d14ce 0x19441138a110f0a) (w 0x194c36185b71366 0x17240cc82d307a2 0x11e17a82230a86 0x11c3b18a110ecd)) (q (w 0x88e50887b0808f 0x35c0f480470f36 0x2bec3d240478026 0x1db41e281210fae) (w 0x265206bc799093a 0x12742de83e306ae 0x1ebc169879901ae 0x11c00987430e32))) (q (q (w 0x148c1978a2c81af 0x24ba13ec46d0b3a 0xbc406380ff08ce 0xcbe490812085f7) (w 0x7a2199ca3f0b41 0x2c621abc0d70026 0x11f21bac11b04fa 0x18a1e3c5a113a2)) (q (w 0x1d341f1c0c708d2 0x2a343c8832f078e 0x6641e2811b0ec6 0xcbc0e543c786ea) (w 0x16843b3873d05a6 0x287a199ca110666 0x1d3c3cf853b0a46 0x18840458b08883f)))) (q (q (q (w 0x1d543a98469099e 0x1674198852307c6 0x18a045c2d30332 0x119c23a8751018e) (w 0x22e20f808b0332 0x22c39d83e30e61 0x221a045c3750332 0x1dac3b488f303f6)) (q (w 0xdd62ce83310a46 0x31c1ba84750ecd 0xccc04587330e92 0x35c1ab8199078e) (w 0x1b3422d4047808e 0x22e07f82271066 0x1c9407f89b1016d 0x15c44c18557095e))) (q (q (w 0x1b0c2f4872708ea 0x150c0f886530cae 0x1c8439182d30b92 0x1c2c38e81990e5a) (w 0x1c9a06bc013008e 0x20c20f8c11b081e 0xbec2d0433386de 0xb4c19783330e3e)) (q (w 0x35c39781f10e4a 0x1c84385871d0332 0x4c02387230e5a 0x44404e81c0808f) (w 0x12bc2618461098a 0x16dc24587af08d6 0x150c1e886530d86 0xf1408d82d30b92))))) (q (q (q (q (w 0x10d438c81990e86 0x1fea06bc7c30f32 0x2ac2088c8730ffa 0x1cb454d84af00e6) (w 0x35c08d87af05fe 0x1eba039c013008e 0x46c03980ef81de 0x4c02380d70f32)) (q (w 0x17040598a8e80e7 0x23841c683b908a6 0xb1424140d7816a 0x194c0fc87cd0d86) (w 0xb4c2a183d110fe 0x46c06b87570b92 0x1e3c3738047078a 0x1d0c3cc872d0f0e))) (q (q (w 0x1cc00987190332 0xfdc22640d78f86 0x8543d7849d0383 0x205c3e48325042e) (w 0x1ba408d82ff11c2 0x1f644ca41f18f32 0x7c43d7849d0b7a 0x1cb403980d70f32)) (q (w 0x2c64039c0470026 0x11f4153826081af 0x7c617f85a10b92 0xc7431a87dd1175) (w 0x7c43a680c703f6 0x1ce408d879b01ce 0x28c43cb87110332 0x28243ca80d70026)))) (q (q (q (w 0x39e02380730e46 0x16fc07a84a508b5 0x14041148557068a 0x19441138695122a) (w 0xbfc33483910792 0x119c169834d07f6 0x39c55485a10242 0x46c5048795099e)) (q (w 0x1e5c38881990e72 0x28c406b8b490f22 0x4c03980470e46 0x39e039883b01af) (w 0x27543e487e90b25 0x282417f8ae9102e 0x2b9c44388f283f3 0x1eb43d58751018e))) (q (q (w 0x24640fc873d0e2a 0x46c5188a091422 0x1cc06b80470026 0x49c06b401381ce) (w 0x274a009c01300e6 0x218c1c18a7b02ea 0x11e10782890e32 0x1ce107899b0e31)) (q (w 0x147c26b867b016d 0x3a42578aa70802 0x6643d784510576 0xb0c46d40d780e6) (w 0xa2443180470242 0x12bc55380b6808f 0x11c0cc87af0576 0x1e642e480d715ca)))))) (q (q (q (q (q (w 0x1c62023c7c30eda 0x214c356819114a2 0x11ac2578aa70b92 0x1f6a06bc7990576) (w 0x35c3d740e7818e 0x1cb400980470eae 0x562023c7c30eda 0xea441140d7899e)) (q (w 0x23c09040e9893e 0x27fa047c71910c6 0xf3406280bf0096 0x17d4328812d0262) (w 0x190404582350466 0x1e1c3c786e707f6 0x22e23480ff0b32 0x135c46689d31029))) (q (q (w 0xa0440b40c58a3e 0x2da093c20f126a 0x31457281270de6 0xa24047808b0f7a) (w 0x17243b680ff0dd2 0x6643d287990f86 0x1f2c074407380e6 0x84426487af0dd2)) (q (w 0xea44ae866f00de 0x1e64396801306e2 0x22e1c883930242 0xf443228b0d0ab5) (w 0x1f6c3e886550d8e 0xe6c0458719018e 0x1e1c3c786e710a6 0x16c2047c7c30b92)))) (q (q (q (w 0x1b0c32880c59626 0x48431e87ed0b56 0x1ebc04580e915c2 0x6440cc81950e32) (w 0x1e3c3738013011e 0x172407f87990f0e 0x1e9403987570f86 0x1db43968013008e)) (q (w 0xe1408d80ee808f 0x1a6a039c7991062 0x1cc3d2408b81fe 0x48406383930116) (w 0x20c41c283730eae 0x1db4023882f0e32 0xf32023c7990026 0x4a42fc86550b92))) (q (q (w 0x3d41c882050086 0x8ec4328673156e 0x3b406c81990cde 0xe0c1928719017a) (w 0x1e6405a82ff041e 0x29c064820280e7 0x22f42d881cd0a56 0x1b0c1a783510ff6)) (q (w 0x194432986470f9a 0x23e17985ab079a 0x1f4436386450b61 0xe5c2d587fb1112) (w 0x4841dc845e814f 0x1e3c3738289011e 0x172403987570f0e 0x1cb40238ad30f86))))) (q (q (q (q (w 0x1b1c06240b58026 0x16ac3fd87d10caa 0x194436080c481df 0x2ce2062c5ab0c8e) (w 0xd440a4817100da 0xbcc07780bd018a 0x127c07481210b56 0x6640ca87190f5e)) (q (w 0x172456980b50322 0x4c3e180730eae 0x1e1c3c786e90dce 0x11e02387990e5a) (w 0x1405883f711a1 0x12ac4ca855f038e 0xdcc41787d30a9e 0x4c02387af1062))) (q (q (w 0x123426e40478f32 0xe5c08888890fa2 0x28243ca40738ff6 0x245c31e86c30bfe) (w 0xe4c17c88130f22 0x1e52058c5ab0b92 0x28240f880b58a7a 0x27a438881991632)) (q (w 0x27bc09080b10ec6 0x11a058c11b0e9a 0x26543c940e99632 0x18bc3f68ae10722) (w 0x1d8c07487910fb6 0x11c391879b0162 0x16244c341118026 0x170c07a84a51596)))) (q (w 0x11a401c83b908a6 0x1724053808e824f 0x1e2414481270242 0x4c05887810dbe) (w 0x3a43c880470e46 0x14f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(9,1148512467341869081),(14,3726683680393769721861),(23,887299847174111366),(25,23575750731575332442406921),(28,974901),(29,8449581680390569140357),(30,140200686092471),(31,15637995687),(32,8523427190834367635608),(34,10920688689159931633669),(35,1148554248783724569),(40,1040449173949014168),(44,8560050449808729768068),(45,92370050875529),(46,92369178402948),(49,26599578012717786016718868),(51,11068393247788337758237),(52,1582216129874555527191914881269764),(57,1427417846850732109178036293526185595304574982),(69,3210012722242485690388),(71,11693407001401197438383997436487995685428927864838),(72,8117414155484147122321),(73,69822587350213336656715910),(74,7969817696441138856084),(82,103367511405016790553763859),(83,5172539390820801185486786596642836),(85,20771276772415950912966960439881809926),(86,124824616366432827151122451),(88,5172631007150191851685359470936089),(89,117658147291287),(90,125358553669741),(91,316950432973709795521479311382),(93,7748456757111532191891),(98,52340948791968916219492208034651029510),(102,163418362088262686699541282820),(103,1116981778567078037),(104,99516809420947),(105,1117009816449130645),(106,1914078225513365512),(107,77076031227106912312418329),(109,1116992224732946578),(115,1387138925356883993),(116,9408807868064350928921),(119,174245342633146009421110114998935649157126),(121,1116992224263086229),(123,1582191373794443236556237485244420),(130,7047412931614827815060),(132,534855083154316699033710788742),(135,968378385771675795),(136,631425590184418839958403620884),(137,819742003801809042),(138,963857191877664914),(139,963870386419859607),(140,963870386419851410),(143,316932297389261071507968417801),(144,1523770),(156,53198971810228306418278551),(157,38690238463185095924400164),(158,574474000815766656490729963654),(168,6494015113553259962501),(183,2509093841803673842805686148230605094289309830),(194,1004400035360940166),(195,7261949424761281316156492445171734),(197,12618036868861905264662),(205,11806492703663765823505),(207,193132549993065123368197554182),(208,193137990638882247014594248710),(209,56826413320329801267052684),(210,9408708775685859287174),(213,68916741670855888057041033),(215,88521223381056),(217,13134568224770857803817),(224,8412706206641659478148),(225,1008911880453062808),(226,37222704510649023746098822207757254803),(229,136904231821398),(231,10994736881380318601255),(232,31133566412664003778420771),(236,126455314186407),(237,122607493243043),(243,1603340847750127651),(244,16711385116),(256,968378386040152217),(258,6383334649110935617672),(259,1008905833676054674),(268,1117018613012013202),(271,16644759742),(273,138555176951932),(275,3383639),(277,421969742677092898114105378711087295365124),(283,14646958014196714102818),(284,10847144912193109418018),(293,70126220951332925597876389),(294,1035923583082487970),(295,1035927981531652258),(297,130870942632534542138122281),(298,10920927381589718278182),(309,9187518980838405775524),(317,2150098839976533167856543420432388),(318,9187446939737444917400),(321,131403183644834),(332,16644776089),(338,234973840050231768038148194808786731099924608034406406),(345,105015240040582),(346,51177326554227825285614408649511403526),(347,69520282108335583481053334),(348,119989614136321549866778630),(350,4665484102491733065686049713488021),(359,90673421170501635002310673),(362,11806492703663296061457),(374,105564995911839),(378,16711516204),(379,169328347611155),(382,1764762774112797123438590556241924),(393,544757697216952384430357348476),(397,119997251088368065889673222),(406,119686534126683053747314694),(408,136904701575337),(409,139102516633781),(415,2596457951153199291730308236746777),(420,1148520721598955670),(425,94905178111042243768115226),(428,71947061670375303459125108978225487878),(432,8154307660125314269316),(462,119686534117683002794442758),(463,869298093786661009),(464,23576378033474275484352518),(465,193137688850243785514731831302),(466,106115422937254),(467,869299743993495686),(468,102815948365981),(470,58337423101966889293914246),(475,102816619552937),(487,4624944025458205290674260956880918),(493,9408708775136103604384),(496,195720318328899),(498,262469585527588075253608267780),(499,1042400828112655258590902427656),(501,316950433490380773467059961864),(503,1459221259950268420),(505,1477295582648762376),(506,139104060137645),(510,7969961814379738636420),(511,1753287),(512,1884359),(516,12101482995502692278342),(521,1824016128436437058),(526,1603336998922854436),(528,6003793808009611408121783803674630),(529,13577380158381530390569),(530,23488880670),(531,38690238400130849628897316),(541,17114644701),(542,7010586999660775391376),(543,122060555853971),(544,8560320693827207323812),(545,1139530017032077461),(553,140200283398294),(554,31133308239327158769999913),(561,1071983720075542694),(562,16711483432),(569,65289041676625739242455173),(576,121510532145350),(577,980563363789814059693632929821),(578,15168430258),(583,3911128621277824696348),(589,16980025501),(595,1648378493627318318),(602,1148536666665427142),(603,17114316959),(604,1338772745269375909803418336673796),(605,68010305578557651431817352),(612,56826413392396192471875724),(616,1603340297994346537),(618,13208400242012389695558),(626,1603336999258202117),(633,1062977070912282820),(637,6752301060730723270792),(641,1612345298024587311),(642,940909692462844517304478179436),(644,4828285573015055189520772096381924221338755078),(646,13134644787066249257001),(647,4722929499900658679856),(648,7969952794534355280005),(649,554002134572900388),(650,139100771754132),(651,16711942297),(659,128108406833255),(662,15495746963707577983021),(664,195720251220004),(665,208915800236139),(666,5030582332148796657468059751227538),(667,1711438235534450789),(668,69822587350213885338714246),(674,103366241058973),(678,15053106174029034176557),(685,7707625157974313791026465851293702),(687,139103120826522),(689,16040444007),(700,1878071421747036219),(701,9408663734191557648528),(702,1387164214124453908),(709,2474746155116704740840080767598614),(717,8412688192243150135444),(722,140195182403647),(723,136904567357609),(726,842272647731814548),(729,114852675792889670107938844),(739,74959784150756118626443400),(741,1396149973036736534),(742,14610172612439680614406),(743,14499438098204019703812),(744,163418362162067680691423854596),(745,14647012050793696116740),(746,1008910232526880796),(748,15089787958356128956422),(749,11400650846886330859556),(750,3481897),(751,631414104577480325819448672408),(752,1072082673599152034199323746312),(753,13208400242012121128998),(754,2941209),(755,14462598659850004201478),(756,3481969),(757,9408879933364970578086),(759,3514697),(761,15302434957),(763,2531609),(764,3449113),(766,3514649),(767,1711438235534573669),(768,3219739),(769,1116992224464355368),(770,9408708769088655196294),(771,1117018613817319570),(772,3416379),(773,990909029164671124),(776,8377088289239109728044706005966930),(779,3449129),(780,1441222253865320495),(782,3547433),(787,3416365),(789,3481901),(790,3547437),(792,2048741264040418498981349084528648),(796,3547445),(797,2393542227302386202213211216969736),(799,3449143),(800,463918594066268185),(803,3383611),(804,3449161),(806,103366643851428),(807,846776247090577452),(812,3547457),(813,1769972932907991106),(814,3252549),(816,2810185),(818,139648849559684),(819,116559105376388),(822,3345258794723617902105299819091628498043928580),(823,136350314676356),(824,1783483731790102594),(825,104465886945443),(826,7859042644861767557144),(830,123156175143044),(832,8707903660214080315556),(834,1148520721598988442),(835,2548021),(837,3416421),(838,3449189),(839,1607853794636169308),(842,3383655),(844,3449191),(846,2596457945410801653078164186120214),(848,76170185836009530773053573),(850,106115691372688),(855,779215655408902277),(856,15237560108916392214578),(857,16711630906),(859,38689352762739087250989101),(861,1333091880732491801),(862,10920927381589718278152),(863,9408708771837367287942),(865,3416445),(866,797232803100295327),(872,100617461162007),(875,11806776465076047421481),(876,616562149500627947289085976628),(878,869294795788623926),(880,103366241001619),(891,15168135315),(896,846776247359053957),(897,124258908332195),(942,102266795630643),(952,1116992224397262980),(955,954866487243645081),(958,16711942359),(996,7859263334438789087366),(998,3416373),(999,1711438235534458939),(1000,3449141),(1001,139104060448981),(1002,262466865186185459019685085188),(1005,169328482099220),(1006,3481957),(1008,1441222253865263151),(1009,1582191371073917402547305542893572),(1010,27404360046374216258204658277933384952147637043206),(1011,38688024520593040350642184),(1013,1026915284316102803),(1014,3383607),(1015,2629943),(1016,2941285),(1017,139102986395821),(1018,16711852185),(1020,38690238463185093508186144),(1021,169328750534676),(1023,8264988121268499980420),(1024,1387164214258737193),(1025,8560329682332482404521),(1026,1387164214124494893),(1027,1387137825644060713),(1028,869290396399902854),(1029,1387141124380270633),(1030,990910679572750483),(1031,3121467),(1033,2040023),(1034,15168348338),(1035,959366237305086086),(1036,1031423831544316038),(1037,11806492703663296061465),(1038,124259109585043),(1039,104465887043734),(1040,117110606307475),(1042,972895731307823254),(1043,136904768659609),(1044,38690238400125902631862304),(1045,16711999717),(1046,124806717800596),(1047,139102516519069),(1048,16980287676),(1049,124824837894019089818902553),(1050,7896030720147173081234),(1051,262466865186185465617560240134),(1052,217903743338447538825491324948),(1053,16711868629),(1054,15302434981),(1055,125908175700131),(1056,136904701681880),(1057,1031427680908812421),(1058,38690238368600704434978861),(1059,139102986444981),(1060,116559910781072),(1061,8412530542063915925548),(1063,1031440871222247452),(1064,103366240968851),(1065,38688024583651132856074262),(1066,120960776315028),(1067,125906699329699),(1068,9408708775686597656730),(1069,103366241099939),(1071,869292046204256390),(1072,316950433490412276672071237644),(1075,815246651317002393),(1076,869295345141883030),(1077,140203706032311),(1078,11363649243207575085076),(1079,38690238463185095924400196),(1080,139102516682925),(1081,1711438235534327867),(1082,1008908583326720063),(1083,139102516633773),(1084,138555109154881),(1085,4382518401253944540209882745913572929877098500),(1086,65289927305006456155340949),(1088,9335169493522370109593),(1089,6936791021115491508372),(1090,11068816619138860818468),(1093,56826413405900393277423750),(1094,102816350781572),(1095,1148541614534860960),(1096,13134644785966536564804),(1097,1044931881915932808),(1098,1148524020670529670),(1099,9408708775684785438854),(1100,140202833592479),(1101,12482699315),(1102,139102516682909),(1103,139102986346653),(1105,1117009816449163413),(1106,139102986395805),(1107,1116992225001382034),(1108,138552693235777),(1110,1148522920890466438),(1111,37782916774040687840886804),(1112,10805829785),(1113,855787295844180131),(1114,7121222428107295973512),(1115,1117018063993380901),(1116,196266382737444),(1117,1603340847884836900),(1118,169328750534692),(1119,1076457628526428294),(1120,140202632290487),(1123,120960776315076),(1125,1117009817724272789),(1126,8560320698775009304709),(1127,120960574849172),(1129,869299193029795985),(1130,10920936392636995239944),(1131,1711438235534458979),(1132,114861087521699731826581540),(1133,38690238400111058822291504),(1135,562985691509088301),(1136,7896030721796641939608),(1137,968374537145335961),(1138,114861087508179586625798180),(1139,12483649703),(1140,11437512782895236112425),(1141,968378385771675801),(1142,16711950489),(1143,16711868569),(1145,1603338098971156525),(1146,30527775301246887563362329),(1147,2924841),(1148,217891955536857465156974854152),(1149,26598766292918802164424724),(1150,11806492703664705347609),(1151,118209782268051),(1152,8449455562006669402260),(1153,1040435979809603753),(1154,102266461061291),(1155,11843273600171703156777),(1157,3800484171886946000916),(1158,26598323548540835505274888),(1159,1031430429688086701),(1160,1603350193599430724),(1161,869292046472691846),(1162,1612345298226176038),(1163,11437373172956055093273),(1164,963870936913961112),(1166,16711950551),(1167,169328482099236),(1168,26296534919090384597680153),(1169,32521868193137127772102502253738310481595273969668),(1170,4612172462718655553572),(1171,108312097063049),(1172,7969952814327443783828),(1174,11437512780696078565398),(1176,26598323611591230288461832),(1177,10920927384338698674184),(1179,316938946591989951557789810713),(1180,16020111928430140967780360),(1181,7121204404911619604625),(1182,1441220604597878825),(1183,127007687327907),(1184,103368729025234195102449734),(1185,84628054391824420939399176),(1186,66497856896837421186056339),(1187,17114570942),(1188,62870636635070971071570060),(1189,1148522920622030982),(1190,1387138925357015081),(1192,4612172462718655569956),(1193,57430728741759516167766150),(1194,8449455562006669320340),(1195,11437445230550093045801),(1197,8191327264457341984921),(1198,855787295844049043),(1199,1148520721599078557),(1200,1148520721599013021),(1201,1603340847750209572),(1202,8449410519962276364451),(1203,2398342472200383283220),(1204,7121204412059384684677),(1205,1135007170313068598),(1206,1148524020133920928),(1207,103366241132707),(1208,1441222253865320489),(1209,13208400238163696074790),(1211,11400484176861377773588),(1212,1031423832416788613),(1213,1144041864204927174),(1214,103366375415972),(1215,7822153659764220010642),(1216,1121526065091354788),(1218,69519986951421555606069398),(1220,1008892082800304153),(1222,7896030720147173081237),(1223,119997730703713982338015238),(1224,13134568224772871004201),(1225,11806492703664504168489),(1226,17114603710),(1227,1072111389055504385188481409032),(1228,1387164214527172649),(1230,30528992903463088412721160),(1231,139102516682933),(1232,3726508044407623983112),(1233,1391638675888308249),(1234,11806492703664504037401),(1235,1337601528479195177),(1236,17833611410385117416554521),(1237,38688024543115987095158816),(1238,10920783266401373855749),(1239,1148520721599053990),(1242,1148524020133937302),(1243,1148524020133937318),(1244,1148524020133961894),(1245,11437512782895235981337),(1246,1333091880732483592),(1247,99517413531805),(1248,9408708772936878891142),(1249,1148540513076830378),(1250,11806492703663296028689),(1251,8560320691625230835845),(1254,99516675235989),(1255,1612380482732597335),(1257,136351590015108),(1258,100617461989524),(1259,1008912432087007260),(1260,31240913386209110030563433625758671538044578873348),(1261,5172583965429067996183228631416982),(1262,70126220951332925597876386),(1263,869295345544437908),(1264,37782658546663947718205510),(1265,38690238463185092702781476),(1266,38690238463181244412084265),(1267,4722929499900188860452),(1268,954863738464608413),(1269,100617462005910),(1270,819743653069250706),(1271,102816485318825),(1272,17114194087),(1273,1121518367436087494),(1274,1445725856512966704),(1275,1135009372893569078),(1276,69218973125743600217522310),(1277,990910679572963476),(1278,1040457421292904614),(1280,1333101226581327897),(1281,26598139103620296039669782),(1283,1891547581784653856),(1284,16711983273),(1286,84931392655893696445202454),(1287,124825649622825824359596054),(1288,16711950549),(1289,16980476117),(1290,37783285735956404582653972),(1291,1607811458002092057),(1292,123159664336921),(1293,17114644702),(1294,17114644705),(1295,136904768757973),(1296,1333090231465050137),(1297,16979959965),(1298,869298093518225553),(1299,2152277821944756363252797454091159560551342088),(1301,13577380159482451329069),(1303,846828060246132089979331461142),(1304,16711999657),(1305,13134568225872584024105),(1306,15237542090120171896902),(1307,16040902827),(1308,1441256888481480736),(1309,32040260813409268827045894),(1310,990910679707459780),(1312,12101528031499435769864),(1313,4722929499900054347793),(1314,66498890031626627358892166),(1315,10920927384338698674214),(1316,1008923425392271509),(1317,13135468948546837192740),(1318,4612140911130032021512),(1319,419240837358325359305714266051415610802180),(1322,1121517267924459668),(1324,1603350193599184932),(1327,1013428677709635732),(1328,990910679707459653),(1333,66498779238544706290942085),(1334,1855553419583406112),(1335,7969817686545936883848),(1336,1441222253865050129),(1337,140203236270255),(1338,2287643992258494275606),(1340,855784545655709849),(1342,463918594066292761),(1344,316939248823381797122309562390),(1345,954846687443263509),(1346,1044928033423917201),(1347,999920077649698973),(1348,972865490711134341),(1349,1603350193733672996),(1350,116561118855217),(1352,8377204686432772204751872818921497),(1353,123158188269693),(1354,8560320671284265549957),(1355,1044930232648343685),(1356,8486511197882883055641),(1357,1148518522240229545),(1358,12282380423),(1359,1008923426667380885),(1360,4381527900319562726113042032795746),(1362,11363649242107862163476),(1366,140203169136814),(1367,9408803352375935033493),(1369,7268809891495854506117),(1370,140203705983159),(1372,8117414171977022865548),(1374,7010605019008093888666),(1375,1945614419430506532),(1377,1040457421293019305),(1378,136351724232836),(1380,1121515618522783830),(1381,26296092156687572994801684),(1382,534854781217969167059611959432),(1383,534854781218009700555769921681),(1384,17114316955),(1387,972894631594533012),(1388,136904567423016),(1389,119988322805682997972582406),(1390,8449599694786998206597),(1391,9408708775686597656746),(1392,11437373172956055117849),(1393,123156577132593),(1394,138555109965933),(1395,1121519456074702885),(1398,1950085029682266120),(1400,139103523274924),(1401,463926290513543213),(1403,130303470641315),(1404,3984960646211776692265),(1405,26296534919090384597655577),(1406,262473816583448732981214199814),(1407,10920927384338228887560),(1408,9150404784415958327341),(1409,1387137825308483604),(1410,824256599484997779),(1411,1427417854161729477386802066730277244550586374),(1413,1333140809469730854),(1415,1711438235534204957),(1418,1121523315103834265),(1419,136354273919004),(1421,1603346895064113193),(1422,990910679573217413),(1423,139102516633757),(1424,94905178124557991190765603),(1425,7084410014100092207265),(1426,15302434953),(1428,1148557005818388663),(1429,16980353052),(1430,17114521790),(1431,5172571589052354908117140237459590),(1432,1008909132882002052),(1433,3300650500174640297126871971063377574643171332),(1434,1121515618522546295),(1435,126458199982199),(1438,1139536065151566037),(1439,123159664582759),(1441,1148544360092328098),(1443,117661972226151),(1447,64684541958910216705867927),(1449,1711436586065633345),(1454,2081017),(1455,10330856773201741160456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee42298371169d 0x53c1a94127860e 0xaac2f386010b9e 0x1f7448a850109ca) (w 0x18d421986470d2a 0xbcc3fd8a150c5e 0x1c4409381210b56 0x29c0cc8195033a)) (q (w 0x1e5c3ca83fb099e 0x1e2408d8a311412 0x2c401c87810dbe 0x1e4402387230026) (w 0x29e3cd811101d2 0x23f2058c813008d 0xe4c38889170fde 0x4841c182ef0b92))) (q (q (w 0x83c4f7864f064a 0x2ae2088c2890e9a 0x2574333806f128e 0x4b61b883a90722) (w 0xef40b780751091 0x247c0f189950776 0x2b8431e87cd0f26 0x4441b88791025a)) (q (w 0x23a096c79b0f22 0x17420a7c3930b92 0xd440e6814f032a 0x1f34304891f069e) (w 0x16ac1c98ae10c7a 0xbc4388812d0242 0x44454180c90182 0x46c3b180b10f22)))) (q (q (q (w 0x1b7c3c480130512 0x2f43cd87230f02 0x83c4ea40b1814e 0x43e185810e8223) (w 0x1e5c3ca81ed13cd 0x179c13585230b9e 0x1e2404182e5152e 0x4b610887810dbe)) (q (w 0xc5431786951229 0x20c2f385cf03da 0x1e5c08682291092 0x2a6c48183430682) (w 0x1e0436f87890616 0x4b4424410d8e46 0x4b644c85c90bbe 0x1e4a0a7c5df1091))) (q (q (w 0x1e540868667025a 0xbcc2d580131412 0x1c8c07489190f22 0xe5c1ca80470236) (w 0x15e434b410d8242 0x8a40b889150916 0x4b61a183410166 0x170c33380530975)) (q (w 0x1b4096830b0b42 0x1e5c0a7879505ca 0x1e4c51888991412 0x1724086808f0322) (w 0x1e0436f87890512 0x48407489190f22 0x4443a6871112c2 0x11c08d87230026))))) (q (q (q (q (w 0x314152869c80a7 0x1e5c3ca83fb07d6 0x48c0928a311412 0xa240478195023a) (w 0x16ac3c086df0f12 0x484074879105e6 0x20c1c8871112c2 0x14c1e083bf1092)) (q (w 0x1d3454180c90182 0x4c02387230222 0x2c42e480bd0236 0x1d42029c79b014e) (w 0x1d4a053c9ef123a 0xcc4291875501ae 0x1d443a48a1f08ea 0x4c4f780a70e9e))) (q (q (w 0x9f2053c04700a6 0x2a4453640b18236 0x168459b81cb10ea 0x172450c89891462) (w 0x2c45088751137e 0x14c00980a701d3 0x14f405b40a7808e 0x148c38687530332)) (q (w 0x1d4450f86d90b92 0x1d2413e874f01fe 0x11c009811b13de 0x88c05380e90722) (w 0x29e02380530026 0x24643a88a9f0221 0x46c0538a111076 0x29e02380530026)))) (q (q (q (w 0x1ca074c9c7001d 0x14a039c08f018e 0x712058c0470162 0xea4524867d061e) (w 0x290c527410d86e2 0x2a8431c81ed0afe 0x122c2db86cb084e 0x10dc33e84490022)) (q (w 0xe441cc839b12ba 0xbc407f853d079e 0x1e7c52487ab0b92 0x1d9c3c2878d0dc6) (w 0x4461b883a90f62 0xdc403786a10061 0x169c50881108247 0x2c4053804700a6))) (q (q (w 0x126455c41118026 0x46c086812580de 0x292423a8371078a 0x4c1d4811108ea) (w 0x18a086c053008e 0x26243b3879f1432 0x2844088c715018e 0x434058804700a6)) (q (w 0x1724077410d814e 0x3ec3d3878b0f06 0xe4c4b3803501fe 0x1e2c3c1808e81df) (w 0xe4c429803501fe 0x3bc05e8a5e811f 0x26942ae87e281f7 0x1ac432c85010866)))))) (q (q (q (q (q (w 0x7b436086cb0d2a 0x17fc1fd84cf03fe 0x1dac29e84271486 0x1da44fb876512d6) (w 0x1d7c36d87610ede 0xcfa096c75d0072 0x1c4c38b85ab0b92 0x3bc07d80c70e36)) (q (w 0xcc4291812d0726 0x11c02984750b3a 0x29c08681210162 0x14cc3f0827a81f7) (w 0x1f343618651062a 0x31431e87ed069e 0x1e143c686e30b96 0x65406480c1023a))) (q (q (w 0x16ac2e4808f01de 0x3ec3b383930f62 0x2c408681210eba 0x23e05380130512) (w 0xee41db89031559 0x1ca058c08f060e 0x1c543c2878d0dc6 0x20ec02940739312)) (q (w 0x13b414f40c5808e 0x20422682e500da 0x239c11f85930932 0x164220830b0176) (w 0x148c4e385a701d2 0xe5430c406d8426 0x196431c89a5149e 0x109c36581ff03da)))) (q (q (q (w 0x1eac29e8a430bfe 0x1b8c0398a4900da 0x46c37287850f1a 0x16ac17980130512) (w 0x11c50885c90242 0x240c2c7851880db 0x1b2039c5210486 0xd1a036c11b1232)) (q (w 0x18bc07a8695139e 0x2ee17987fb1596 0x2c4062806d0f61 0x14c053808f1422) (w 0x2844029406d808e 0x14e0368727008e 0xdcc2de84930f25 0x28c421d85bc80db))) (q (q (w 0x15ac1e4408f870a 0x47c34a86550a02 0x2b2c31787d10722 0x2ec49884cf07f6) (w 0x1e543cb80a78ff6 0x18c3b18a091462 0x119c0cc846f0f22 0x46c3888a830072)) (q (w 0x23c3c9874d05e6 0x288c2d0806d0242 0x1684221832880c7 0x1d42036c20f070a) (w 0x1b6031806d1422 0x11d43e9854f1679 0x20bc08d827d0222 0x11c029806d00c6))))) (q (q (q (q (w 0xdcc594408f8026 0x1eb406380a68163 0x262401c87150f56 0x2c4090879f05e6) (w 0x28c4508883b1432 0x20bc036808f1412 0x11c029801300c6 0x119c41c872480c7)) (q (w 0x1c842d0883b0726 0x223a036c71f0e46 0x11d42558995165e 0x1b439386d3093a) (w 0xdcc38f8121018e 0x1c2c0cc8831070a 0x14c0318723105e 0xd8a023c013008e))) (q (q (w 0xd02031c1df090e 0x20ac5a1406d85fe 0x29e0c08114811f 0x227a058c28503c1) (w 0x20f419240bb8932 0xba062c0eb05fe 0x31410684ef103a 0xbfc54e80eb064a)) (q (w 0x3160758499119e 0x2362074c2410bd5 0x46449d40ef8a92 0x812012c005004a) (w 0xb4412a40fb8476 0x1f94032887a821b 0x26ec167828f0bce 0x18543f6862711d2)))) (q (q (q (w 0xaf44c640658c26 0x11c382411185fe 0x47e1798804823b 0xf2c1e681930ab5) (w 0x156426a412d8b92 0xb6c165819e829f 0x5be1d486f082b3 0x20da0b8ca7d0f21)) (q (w 0x220a0bac2d90592 0x169422d41c58606 0x3fc1138833141e 0x77e2f28914838f) (w 0x26120f8c45d07fd 0x42c22941f985fe 0x13416c825a8407 0x15741178506809b))) (q (q (w 0x10c44a08344840b 0x161c09d42158b22 0x268209dc4270a26 0x20ec3e24223809e) (w 0x8ce023879d0f52 0x152c147841b09d1 0x95646d81208483 0x27b212dc48706bd)) (q (w 0x66a09ac135015e 0x14cc58788370ab6 0x66c1cd812c8337 0x24543f888ba84c3) (w 0xf9451d889084d7 0x1524347427b8866 0x20b427c427d8a1a 0x1a02140c3f10442))))))) (q (q (q (q (q (q (w 0x30417b429f89ae 0x1a2c36188e4854b 0x1a2c0f980ee854f 0x1bc53540ef8d86) (w 0xd4440785b08577 0x40c15b8342857b 0x1eb215bc2ff001a 0x2d0a162c7c1143a)) (q (w 0xebc42f42cb801a 0xca216dc3df07b2 0x25c56642f781da 0x11449142fb80ee) (w 0xc0456f404585a2 0xcbe2a18422861f 0xe9a19fc0551529 0xd161ef83d905ce))) (q (q (w 0x20140fd853f12c5 0xd4e1c9893c869b 0x19c21abc6c30b65 0x77414143638636) (w 0x170c243835f06ba 0x1f341b141dd8b82 0x194c1afc533161e 0x1724129893d0d96)) (q (w 0x176c492880684a7 0x284433e43638a92 0x1d403e807b1092 0x1ba400580030012) (w 0x2602788d48007 0x1702005c1610261 0x20ac16240758756 0x1f627e840080f7)))) (q (q (q (w 0xb120b0c4fd0a49 0x1464162437389ae 0xe9e28d82c486eb 0x932127c4fd049d) (w 0x1484162424d89fa 0xf0628f82c4876f 0xb121e3c51d0589 0x136c16242438486)) (q (w 0xf8e2b082c4879f 0xb121f5c50b0589 0x8f41624247848e 0x92612482c4847b) (w 0xb121fbc8410589 0x26041624401927e 0x106e29c82c4881f 0xb1220fc9dd0589))) (q (q (w 0x13cc16244239462 0x10ee4bd82c4884f 0xb12220c4fd1435 0x27f4162444394e6) (w 0xcc619882c4888b 0xb120ecc4fd03b1 0x118c1624447962a 0x4f609e82c488b7)) (q (w 0xb1222ec8030589 0x14416240418082 0x24e04982c480a3 0xb12125c24b0589) (w 0x240c162445f9586 0x11f627e8a9888c7 0x276a039c0730589 0x13f4088447f89fa))))) (q (q (q (q (w 0xa7e14f82c48223 0xb120fcc4fd03f1 0x13f451b40e981d2 0xade27e82b6858b) (w 0x3a165c4fd0595 0xf1c27b400f8006 0x121c42c44a386e6 0x2060018080890f)) (q (w 0x222a257c003112d 0xc0c244bb8006 0x135600188be830b 0x225226bc00312a5) (w 0xc45644db8006 0x1386001894a89bb 0xd82159c0030565 0xc44643618006))) (q (q (w 0x13b6001891289cb 0x106a277c00313f1 0xc35f441b8006 0x13ce00189c089e3) (w 0xeb227ec0030c09 0xc0d243ad8006 0x142e001885e834b 0x4f228cc003102d)) (q (w 0xc084413d8006 0x146e00188088213 0x1f22049c0030125 0xc522451d8006) (w 0xbe001802e8a3f 0xd12290c0031031 0xc16d43458006 0xb6e17489488007)))) (q (q (q (w 0xac40c0809b0101 0x1a540c3409b87b2 0x8a409885f5044e 0xbfc40f834101ea) (w 0x149607c812e830f 0x18e4284831b0659 0x66c4c78670865b 0xcb43658533161e)) (q (w 0x2a4c129839b0732 0x14262a78a1284a7 0x18d4295c5dd1401 0x31c0f78b030a73) (w 0x1fd437f877b0026 0x21dc39e8b1f0e2a 0xda40ee453b8f66 0x1ecc43b853b0756))) (q (q (w 0x1d9c04581ca8a77 0x22e1c883b10b42 0x7bc16889a31605 0x31c50487270a8f) (w 0x152e37f889d0e2a 0x20ec21180d70f3d 0x1bfc3b38a210e4e 0x1ce479807281af)) (q (w 0x1c9c02782d11265 0x35c2d081f100e6 0x201431a85dd0fba 0xbcc2a587ab03f6) (w 0x227438a80c70116 0x31c04540738dfe 0x227403987150b86 0xb344d440738dfe)))))) (q (q (q (q (q (w 0x1cc3bd801303de 0x14ec35986ff0e7a 0x4e3d987b10fea 0x1ce1288ae30445) (w 0x3d423388251431 0x1eaa045c9391262 0x1dec02380730a12 0x14ec359801310e2)) (q (w 0x1ec43d987f50dfe 0x1774168825c8027 0x2b62039c04f0c6a 0x108c39340d783de) (w 0x1d9c43a895683e3 0x4e00987928447 0x2cc2284c1070101 0x136c2e1430d861a))) (q (q (w 0x152e35283dc8a77 0x1eba2acc56310d5 0x293c0cf40138026 0x67e37187850f1a) (w 0x64e1cb81930799 0xf361e783090b25 0x2aca2adc6a509ad 0x81c17b4561805e)) (q (w 0x1ffa103c8210cfa 0x386009875101c2 0x38217bc2ff12f1 0x1ec41b7851510ae) (w 0x164a070c0130ea2 0x125c3d8451586e6 0x1d4442387b08adb 0xa2457845778026)))) (q (q (q (w 0x1e4c2b685768af3 0x15de2cf87ae8adb 0xe142de84970f25 0x16063d880130ea2) (w 0x1ec22cbc251008d 0x23d22cec7931062 0x1ecc2cb872710ea 0x1bfc3d880bb1312)) (q (w 0x1dec00987510fea 0x280a2d2c7af0ada 0x168423388f50da2 0x26242ce836f0b4a) (w 0x165c39381f30176 0xb4c3c987f50dfe 0x4c3a885810e7a 0x15b43bd87b30f62))) (q (q (w 0x27aa2c0c7ab0f5e 0x8340ed89d5026e 0xbfc17b82b70cfa 0x1ec22085a11412) (w 0x160400987510f66 0x21d422a459d8f5e 0x1104252859d0ece 0x1ec3cf872708ce)) (q (w 0x3844778a090b42 0x1ebc2b6877b0f66 0x195451c40e18b02 0xf9c59f83fb030e) (w 0x1acc490876700f6 0x119c23681cb0666 0x1c9c0278ae31312 0x2ec3d985810b2e))))) (q (q (q (q (w 0x1ebc07086ff0f26 0x1dec3d880130ea2 0x4e3d785a10ada 0x2ee18183050cf9) (w 0x29c08a86c507b9 0x1b40478245001a 0x243c3d983b1103e 0xf9c503408f85fe)) (q (w 0x61c1c88ae301c3 0x23c3bd80c51312 0x46c393847d009e 0xfec2368b3f08ce) (w 0x1eca047c5a10396 0x282404742458b2e 0x108c20f408f80f6 0xddc10d829c8667))) (q (q (w 0xb4427e873d00d6 0x78c513406b8586 0x19435e429d8652 0xde439e871503e6) (w 0xa1c035829d06ee 0x1b8c3c2878d0886 0x4c29e87b3009e 0x2a4c57188da80cb)) (q (w 0x1c9c29e80650ef6 0x1acc54f8333076e 0xc0c05d8767166a 0x1eac2c782ff0602) (w 0x72c2338013011e 0x1852032c46d07fe 0x1ae2e48a0101de 0x4aa05dc04f0d79)))) (q (q (q (w 0x5940b1827505fa 0xb3c145828f03ce 0x189c34582a70bfa 0x1c5405d86150c36) (w 0x1dec1b283790d66 0x86c39e82d100d6 0x14f43c2878d0022 0xc940f1804f0026)) (q (w 0x2b8c3f3406b8646 0xe0c3bd8a931312 0x78c035822506ee 0x4c54f83250646) (w 0x1c9c027808f0f56 0x1dec5718afa80d7 0xdac2ea83770d66 0x15ca05dc28912de))) (q (q (w 0x155c0f984e90806 0xcd422c8229074e 0x1aac4c885870b0a 0x185c3f682270d16) (w 0xb4435e86130c2a 0x2cd407f80bb0e7a 0x1ac1e780510ece 0xedc393853d009e)) (q (w 0x4c04787ab0236 0x11b41ff81cb08ce 0x1462d0859f00ca 0x2a7a032c85b040d) (w 0xc8c190883503a6 0x1132035c2ff1042 0xfa41138215131a 0x2674344848b0452)))))))) (q (q (q (q (q (q (q (w 0x7cc286827d04d6 0x1acc39e85ab0a92 0x133c009836506ee 0x1ac17f83fb167e) (w 0x17ec21480d48177 0x3d402e81310142 0x46c0fc82970436 0x4cc11481de80bb)) (q (w 0x17419280bd131a 0xee4070838d0586 0x26240c3839109c2 0x1dec3d980c50386) (w 0x13c17f806b0176 0x4c2d7825108fa 0x11b459f84670236 0x1441fd808f0f56))) (q (q (w 0x4ba02ec5a10396 0x2ac2fa839d0096 0x1b8c3c687b3038e 0x174c07f83fb0026) (w 0x3fc17c858b0866 0x2a7c0e488e10ece 0x46c3718785017a 0xfec2368b3f08ce)) (q (w 0xd9435985ab0396 0x133c1bb873d003a 0x1941bc871500a2 0x17439382450ef6) (w 0x4c04787ab0b42 0x71c2fa813080d7 0xe743d9804b032e 0x162c21985d30156)))) (q (q (q (w 0x1e3407f82f903a2 0x16ac1fd86e30f0a 0x7600984cf003a 0x9ac3d98229136d) (w 0x1d9c17f89d503c6 0x1cf42a4806b003a 0xde41bb86b30e2a 0x914032877b06ca)) (q (w 0x72c59f805d0e4e 0x1442d0846708da 0x1e4c009808f0f56 0x7541488282803b) (w 0xeac18783d70b82 0x1761b280518c9a 0x1bfa032c5ab0242 0x1e4a00ec01d0a2e))) (q (q (w 0xbc225406b88f2 0x2860718792811f 0x1c9a055c5170f5d 0x18d42ee8a091442) (w 0x1bfc17880d7062a 0x22ec51081f08177 0x35631a85dd0fba 0x2ec3d581fb100a)) (q (w 0x150c05586ff0f5e 0x2ae17880130e7a 0x4c2a180d50dfd 0xfac55a40bb83f6) (w 0x16243ba89af0c22 0x144c08f81cb05de 0xe434487b3062a 0x2b9c23380130a86))))) (q (q (q (q (w 0x2ca05dc0bb069a 0x1e4c342845308da 0xa2c40582730eea 0x1ecc30a86270f9a) (w 0x148c39382d10d76 0x150c37f80bb0f56 0x1d9c2bb8ae70026 0x168439e80ab0f5e)) (q (w 0x26ba055c5170f5e 0x7644e140bb860e 0x35618389af0b86 0x1eba055c0ab0f5d) (w 0x4ae3a880d7803a 0x2d4c00940ab8156 0x5961858b0482c7 0xc5c18a80c30571))) (q (q (w 0x70e02b857a830f 0x1e4a0e3c5c90025 0x9ea0e4c6ff104e 0x1a54358868d029e) (w 0x1b1c00b81ed07f6 0x279c267879f0d82 0x148c3d588ef02c6 0x16ac3c686e30392)) (q (w 0x1d4417980130072 0x108c0e38775003a 0x71e3d782450dfe 0x58c3d5806b0b4d) (w 0x16ac3fd87d10d8e 0x4c00e87510eea 0x71c12286ff0f5e 0x1fe40bd815880d7)))) (q (q (q (w 0x5662d588db057a 0x20520b1c10308a5 0x8044f9824f00c6 0xd6448a83910f3e) (w 0x1b8c36086cb0d2a 0x1c54035878d0f0a 0x8a403c844700fa 0x78c05582e504d2)) (q (w 0x1eac29e85c90276 0x1d4441380130a46 0x1bfc02b879301ae 0x29843cf4063848a) (w 0x1a543ee89151222 0x30c18b862f0c6a 0x16dc3ea85830916 0x1b8c2998b0f0b62))) (q (q (w 0x4c29e878d0f0a 0x284550417b899e 0x11e40098591061a 0x9a4114817a8143) (w 0x2ac172805700c6 0x7b40ff84790e2a 0x133c09d81e30142 0x148c3d5853d088e)) (q (w 0x35c3a88793104e 0x1bfc03580130b92 0x19541304063848a 0x8d406183170fa2) (w 0x14cc587817b0faa 0x4c3c687850dc6 0xe6c15a417b85e2 0x18e41ac850314e2)))))) (q (q (q (q (q (w 0x1b0436586950cb2 0x18c2bd876702f6 0x4ec0ff81ed0142 0x148c3d5853d099e) (w 0x1b8c223882708f2 0x1724035878d0f0a 0x91437f87b30026 0x1c543c980d70ea2)) (q (w 0x12ec0b940638f5e 0x19f40aa84990122 0x2ac1b883a9061a 0x132417280808123) (w 0x15403781230346 0x37c1b880910422 0x1bfc035879300c6 0x2ac00985af048a))) (q (q (w 0xb8c0d287b280c7 0x18c3bd80ab06fa 0x19f424c82ba80d7 0xf5c1d587b28143) (w 0x1dec055836705c6 0x2bf4488406380c6 0x1f7448a814f1516 0x18bc31a84330d2a)) (q (w 0x133c1fd87fb142a 0x1fd437f8423018e 0x1c543c686e30f26 0x4c50487ab00d6) (w 0x1ebc00e87510072 0x1e7a031c0630eea 0x1ebc031806b8efa 0x19c4155823680c7)))) (q (q (q (w 0x133c0a789730a02 0x8fc09c886881af 0x15c2a541238a36 0x6bc4eb84ae8273) (w 0x1c5405582890ef6 0x5544eb839e82ab 0x2ac144877b035e 0x257405041558e2a)) (q (w 0xe440c883a906e2 0xd4c4b883d10eea 0x1c5457187930156 0x18c393801304a6) (w 0x1e343c286e3078a 0x236c297840e8143 0x18c39387750446 0x2c2a0bdc0130656))) (q (q (w 0xfc425180310462 0x1ebc0bd809100de 0x200405e81e30f56 0x1f3430b87db123e) (w 0x194432986550fda 0x1b8c12987150142 0x2ac009878d0f0a 0x2b8c1e287930e4e)) (q (w 0xd7a037c12b00c6 0x2b4455e40a18d86 0x5ee1dc83070156 0x291c3d585e307ed) (w 0x80c15482ad0f3e 0x5f437f83a308f2 0x25c41e8881b05aa 0x28432986970c2a))))) (q (q (q (q (w 0x1ecc01c817b0e2a 0xd2c3d7801d0ea2 0x4c3c687850dc6 0x18c57187930e4e) (w 0x66a0bdc06f0ece 0x264c0c9832d0d96 0x1c5409580a10ca6 0x1c9c3c687850dc6)) (q (w 0x4c0bd877500c6 0x31606287928143 0x64e17985ab160d 0x16ac0ae83570ca5) (w 0x1e143c680130142 0xd5a0d1c17b0eea 0x1e3405085ab02ba 0x4c0bd87750f0a))) (q (q (w 0x16ac0ae85b2834b 0x1dd405087850f1a 0x1ac20d7c01302f6 0x2a42ba83f709fe) (w 0x1bfc066804d08f2 0x7940cf89c5011a 0x18e43fd88bd002e 0x1ebc0d786c10d96)) (q (w 0xf440d286150d52 0x64c1ca83970346 0xe417989e50f56 0x2840ae80c50ea2) (w 0x1d9c0bd87750b56 0x1e143718ae300de 0x18c39380130f1a 0x20ec23e404d8f26)))) (q (q (q (w 0x1e4c03187270656 0x23627987b280df 0x23405540a18ece 0x23638a804d0ef6) (w 0x1bc3d981550dfd 0x1be026808d0ece 0x2ac3f688e90141 0x1eba046c0630e4e)) (q (w 0x1fd43d7406f80de 0x1e4c03780c70dfe 0xcd43b3406f8ff6 0x10b411484f305fa) (w 0xffc20883750876 0x23452a84670396 0x13c38a849915ae 0x192441386ff018e))) (q (q (w 0x10dc36086c70fda 0x128c29783e90f9e 0x1e343c283c7081e 0xe4026877b0156) (w 0x7943fd8017017a 0x27943d5806f06e6 0x78c3c985ab05e6 0x18c3938013117a)) (q (w 0xfe41ba406f8f5e 0x9642b782290816 0xfa437f804f0d76 0xf1c0f18427104e) (w 0x14bc3c98373081e 0x2902046c0630e4e 0x20ec3cf40a188d2 0x1e4c35d856f0142))))))) (q (q (q (q (q (q (w 0x18c393804f011a 0x15bc2168b328153 0xfec1f280a108b2 0x7d40f2806b08d2) (w 0x1e14371804f0152 0x4c2a080390f1a 0x1ae04680630e4e 0x1ebc03587f50dfd)) (q (w 0x177436385330b62 0x18d43e882270bde 0x1eac037862f0c6e 0x1c9c2d582f313ca) (w 0x1ae009879300c6 0x17042e182c504b5 0x1dd41b387b30756 0x1343bd80ab00d6))) (q (q (w 0x14f40fb813a809b 0x1eac03d87ae80d7 0x1c9c009804d00d6 0x494048404d80c6) (w 0x2ac3c983a91492 0x136026812a80df 0x4bc0bf80c70341 0xb6417e813108ae)) (q (w 0x13c1f686bb0592 0x79c2188ac908ce 0x1f74226844f0366 0x122c11385fd0bba) (w 0x16d431786370c6a 0x1e343c286e3117a 0x1e4c3fa86ff0b92 0x1ebc00e87510072)))) (q (q (q (w 0x1c9c009853d009a 0x182c243408d80c6 0x24424c87148123 0xeac18c85c3018e) (w 0x22f427187750b0e 0x1b2c36386390d1a 0x1ecc3c987f50dfe 0x1ebc00e87511526)) (q (w 0x246009853d009a 0x103416189ad1665 0x17bc2ee83dd025e 0x18d40c881970bfa) (w 0xbcc3fd808b0c6e 0x35438a8775018e 0x11f41fd84f30762 0x1e343c2879f1432))) (q (q (w 0x13c00e87510156 0x1fd437f80630e4e 0x2a4c3d987930f5e 0x22e03e8013009a) (w 0x22c236848114a9 0x1ec3c987af00fa 0xe8435d40a98f5e 0x18742f08ae1117a)) (q (w 0x1a2434987ed0c72 0x1dd2062c2f1009e 0xfa4048808d00de 0x1c544eb80c50366) (w 0x1b8c07f8631018e 0x144c05582890f1a 0x2a43d581f70a7a 0x1c9c027801d0ea2))))) (q (q (q (q (w 0x1bfc50c879f00c6 0x2a4c3c987af0fea 0x25b2037c013009a 0x293448682c30322) (w 0x13cc38a80c7011b 0x2ac50c806f0ece 0x1d4405487ab03ee 0x18c393804f003a)) (q (w 0x1e4c3d787f50dfe 0x4c0268a930f66 0x1be3c987af1076 0xf1c3d581f70119) (w 0x20ec233808b009e 0x18c39385a10b3e 0x1fd437f801d0ea2 0x2a4c3d987930f5e))) (q (q (w 0x1bc05e8013009a 0xe8424588ae809b 0x119c50c817d147a 0x8ac07b86310252) (w 0x8b416c83e907da 0x2bfc35d81b303ce 0x1fb42fe85dd0fba 0x21b431786370c6a)) (q (w 0x1e14371853d03ee 0x1bc05e80390f1a 0x1d44026876705e2 0x18c393804f003a) (w 0x1e4c3d787f50dfe 0x1ec3d540138026 0x21f2009c7af0026 0x1f4045846d086a)))) (q (q (q (w 0x1bc3c987af0fea 0x23b4009c013009a 0x1362e4806a803b 0xd02031c47b0025) (w 0x2844009406b87d6 0x4a045c78900df 0x22c3c7408d943e 0x24624980128117)) (q (w 0x4a054c1b70025 0x11bc00940ab88ea 0x33624e8012818b 0x4a06ac4770025) (w 0x6d400940f78942 0x4ae0d88012824b 0x4a0aac49f0025 0x12b4009417b8956))) (q (q (w 0x64e259801282ff 0x4a0cbc4b10025 0x11c4009419f897e 0x68e23580128343) (w 0x4a0d2c4bd0025 0x130400941af837a 0x6d624880128363 0x4a0dbc4950025)) (q (w 0x6b400941bd8952 0x69e0d38012835b 0x4a0dfc1bf0025 0x132c00941bb8376) (w 0x7262618012838f 0x4a0e5c4c50025 0x6e416d4013898e 0x76601b84b883a3)))))) (q (q (q (q (q (w 0xd8a0efc5ab0579 0x17240cd41f183de 0x7e604885bc8337 0x7220ffc2c10ac5) (w 0x20204ec1cb013a 0x85c42541c9835a 0x1fe03f86c48403 0x117c12188ff07fd)) (q (w 0x74e0e9824c8407 0x1732103c08b0905 0x22c33842158116 0x89604585e68447) (w 0x196a115c08b0bb1 0x22c209422d8116 0x916045866c846f 0x20da127c08b091d))) (q (q (w 0x22c17e42538116 0x98604589d884b7 0x28ea034c08b00d1 0x22c15a42738116) (w 0xce045803284fb 0x1f52141c08b06b1 0x22c2a642878116 0xa5e0458b328523)) (q (w 0x66a096c08b0259 0x22c0ba419b8116 0x9ee045827a82eb 0x562022c08b0089) (w 0x22c06b41598116 0x35e00e87988117 0x24a214ec0c70a8d 0x3942cd81470356)))) (q (q (q (w 0x50607281408357 0x912154cb2b0b79 0x6cc1208015010a 0x18ac3ee8933051e) (w 0x7dc4cc86350bba 0x1b1c46b84e6802b 0x247c31a87d10fba 0x9161fa879a810b)) (q (w 0xf9a0b8c0c502e1 0x202156c5a108ce 0x1e7215ac1ad037e 0x14f44fa42b982f6) (w 0x1e542e482d7127a 0x16f414983608577 0x87415d879b048a 0xe442df85570436))) (q (q (w 0x27bc39182b90b86 0xc841b580510ef2 0x1463ce830106d6 0x16fa122c5af0aa1) (w 0x206c39142938ac6 0x1c4406b86fb0b2e 0x199a15cc5c913d2 0xaee1bb870110a2)) (q (w 0x168215ec1bf09b5 0xb3e03d817182e2 0x1bea16ac2d711b5 0xb3e16782d981ae) (w 0x170c2df83bf0ac5 0xf1c27584850f3a 0x1c8a16dc2ff0b3e 0x1d8c167c2cf1412))))) (q (q (q (q (w 0x9163cc824505b6 0xb6e10d83050ccd 0x9143cd838503f1 0xbf61c285ba848b) (w 0x16c436586590571 0x1443b9879b0b56 0x1dca15cc24505fa 0xb6216ac05105aa)) (q (w 0xae43b182d500a6 0xae612282fd0f36 0xacc2e285570a1d 0x16ac16182df030a) (w 0x61415e83d6830b 0xae43bc837709e2 0x1443b982fd0f36 0xb6c1914185848a))) (q (q (w 0x1e72159c96f0652 0xbf44544185830a 0xf5a0c2c185048a 0x6b40df84ed09b6) (w 0xddc3ce84f1048b 0x14ea0c2c1850ef2 0x168427881a5037e 0xbf43cd85c90ef2)) (q (w 0xae63ce81850a5e 0xaec27c802d01e1 0xacc2a2858f060a 0x8741bb832112de) (w 0xb141e185c08567 0xa8c15082ed055e 0x13e433385230052 0x163c182830309ea)))) (q (q (q (w 0x25f4159840f00a2 0xbf43cd80b5043a 0xa60c2852f0f3a 0xc82150c9071279) (w 0x1e6c05a821d0052 0xa60c2852f05fa 0xa8617c83930541 0xb640cc804f01c1)) (q (w 0x2a0437d40e185ae 0xe4440f80f5026e 0x16844ea846701c2 0x1c8c16b82a10ec6) (w 0xa41c187111412 0x87420782b30ef2 0xae417e879b016a 0x61429780510ee6))) (q (q (w 0x9e412940298f32 0x2d6154879a80a3 0x1bea070c14d050d 0x6163ce85970eee) (w 0x1fb434586170089 0x20c32886530caa 0xee426e83c90ec6 0x1e040cc81dd0722)) (q (w 0x11639c82d30a7e 0x7cc32a86170d75 0xa8c49e80b48547 0xe440ee40b585a6) (w 0xa40228739016a 0x61439180d70df6 0x3bc32940458f3a 0x1e742cb87231036))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c38882d90b92 0x1ce4022836f06da 0x149c03540458052 0x17043b182ff0b3e) (w 0x1bec2cb83910726 0x1143b9879d01ae 0x1a2035c7950f32 0x23d40ce8199032a)) (q (w 0x13a413a83ed00d6 0x1a2c145828f0482 0x1b7c50086150c4e 0x1143b982d30a7e) (w 0x1e54014873903e6 0x1bec3ce85970e46 0x96c130404581ae 0x1a8a034c0890806))) (q (q (w 0x1a42b984a7045a 0x13440f3827507da 0xa3c1208b1b09d2 0x189c34586ab0516) (w 0x184c30a8617044e 0x149c35d81f30a7e 0x1b7c3c0825103e6 0x26ec11240698f2a)) (q (w 0x284045822d0096 0x15a42ae827713c2 0x14b4280828b0b6a 0x1a5431685ef0d8e) (w 0x1a4c348868d0fda 0x14fc45d89e70d12 0x142a035c3fb099e 0x12c134821502f2)))) (q (q (q (w 0x14b413d404b8086 0x26ec2f0863f0d26 0x282044c2f9099e 0x1094216818b0cc2) (w 0x1a0c0258089042a 0x8a42c584330ba6 0xbe432080ff046a 0xfec26786df0f02)) (q (w 0xec455789d48097 0x12c3b182ff136a 0x12e0f181fd03d6 0x1c8c2118b4700d6) (w 0x1ce436f878100d2 0x119c03287950052 0x168403186fb0b3e 0x1de43cc88130f22))) (q (q (w 0x12c39c4069808a 0x1bec23380650052 0x2d1c2d080630f22 0x28d2025c8130846) (w 0x22ec4f386890ad6 0x133c5a383fb0096 0x1a416887230846 0x1e5429f88130f22)) (q (w 0x1e64022877900ca 0x1dca025c0290e72 0x1143bc804b00ba 0xa4578404b8f3a) (w 0x1de4025879b06f6 0x76c1494045808a 0x4dc40f89eb077e 0xadc333820d13aa))))) (q (q (q (q (w 0x168450482ff05ee 0x12e022859f078e 0x15a42b385050625 0x141c4af816d02d6) (w 0x34003822901e2 0x4444c683fb0142 0x27540628791168e 0x1a7c33582ff12fa)) (q (w 0xb4437d804f132e 0x2d7a003c4670e46 0x1bec388847f0332 0x264c215805080bb) (w 0xcbc14589c5134a 0xe1c3cd85430b92 0x1744af86e10ee6 0x974333861b0bfa))) (q (q (w 0x1c0f1820d0442 0x195436386ab0c52 0x12c37d804f055a 0xf1c36f87810f3a) (w 0x1c8c16885a108ce 0x167c01487391412 0x2732003c799008a 0xa61bc89df10ae)) (q (w 0xafc4b681a50b89 0x25fa025c3b10562 0x74c12689d50596 0x1e741d8806d0096) (w 0x167c50483c70b42 0x1de403180450052 0x1e3cc85a1000e 0xa642888430ccd)))) (q (q (q (w 0x1d8c02282cf0f31 0x215c0144007800e 0x21cc2a0824e8053 0x1343bc40458f9e) (w 0xc2418586648097 0x6c00c831c80a3 0x146028855a8033 0x39402ec0d509dd)) (q (w 0x1a65ae87c480cb 0x1ae1c982f9126d 0x702044c06f000d 0x9ca002c00501b2) (w 0xe4496408b8186 0x2d62ed88008143 0x22062c2430749 0x260f9850d11ee))) (q (q (w 0x3c63a486dd0e1d 0x146a088c37309e9 0x5bc33a413785c2 0x20320b5c6f50dda) (w 0x2020b7c0d5019a 0xb0459141858306 0x16fc2e184e109ba 0x6960dd80808317)) (q (w 0x2020e0c439001d 0x12d20e9c1bb1162 0xa242a941db8346 0x7ae0de846083bb) (w 0x9a409cc1230271 0x24c0d783dc83fb 0x1592120c6a5046b 0x90c22d82350762)))))) (q (q (q (q (q (w 0x1e62c7824100f2 0x42c09f802b001d 0x6e4185830900f2 0xedc3e240798482) (w 0x1e423183b1027a 0x99c22e841a80f3 0x7f4049807900ae 0xeb203cc2430126)) (q (w 0x142049c13904c6 0x242c3a3405185d2 0xb427b875b0f76 0xbbc2c7807900a2) (w 0xeb413282e305fe 0x24c083813f017a 0x142a016c50b0352 0x142c1d7802d096e))) (q (q (w 0x1460698798805b 0x9a4091833907b9 0x142a016c093005a 0xec446940d394de) (w 0xf72016c02d0af6 0x4dc09140d381a6 0xcf446980808247 0xf4c53c4137820e)) (q (w 0x48c00181fd0a16 0xc11f81368007 0x51403187c48007 0x24c091802d0006) (w 0x15c35283468007 0x1f12016c00304be 0xac0318ac5136a 0x21a428d802d027e)))) (q (q (q (w 0x146c01681450006 0x8240b0402d90d2 0x40c03c85a10cde 0x9bc001802b005a) (w 0x41c28580d3067a 0x135a016c147005a 0x99c35285a3158a 0xe001802100ae)) (q (w 0xe00181af0059 0xe001829900c6 0x51a010c3b10f89 0x242a016c1af01aa) (w 0xb7427d407985e6 0x58448289648127 0x48e06a814281a7 0x51209bc0d50075))) (q (q (w 0x743d241398376 0x14f42d5886e827b 0x6920d4c4cf0b92 0x60e2398183047e) (w 0x2a240cb81bb0879 0x16440d083fd08c2 0x65e09e810b11d6 0x65c08581831511)) (q (w 0x4e20c1c13d0342 0x1f44ad413980ae 0x90c09c8081031e 0x60c1fe88e3047e) (w 0x65c09e810b0342 0x161c2bf835080fb 0x4f60a582528217 0x38e06a80e30285))))) (q (q (q (q (w 0x2a5a0a1c01d0ead 0x3ec2d0800f02c2 0x60e09c810300ee 0x60c12186af001d) (w 0x4e4081807701f6 0x9c429180508307 0xb940a381830426 0xa620c1c07701f6)) (q (w 0x60e0c1818f80c6 0x163c1a380e90a11 0x1f4228857b09c2 0x7433740e98486) (w 0x20407d80930422 0x10f2083c103020e 0x18c3e284e1096e 0x60e0c18107028a))) (q (q (w 0x10f427081650cc9 0x84411f80fb020e 0x6ec45880810126 0xbfc04a40938306) (w 0x5ec0488012812b 0x8ec2e3857a81f7 0x24a006c00d0612 0x32083c66f00aa)) (q (w 0x363e283090386 0xc2c2bd80570125 0x3600687c5020e 0x1cb2049c1bb0af5) (w 0x354288400d801a 0x582083c1bb0f32 0x4de02a826d026e 0x1e6409b833b01c5)))) (q (q (q (w 0x41c2bd80e90b22 0x38e39687c500aa 0x19bc02881030245 0x2b142bd80570476) (w 0x2c2083c7990f8a 0x34c13440b1879e 0x15ec02b826d0162 0x19bc3e28a9b0176)) (q (w 0x38c562810702ca 0x1e62058c00d0e5a 0x16e2069c38b1062 0x34e06980f715ee) (w 0x38e2e485ab0a1d 0xb4c07180d30f85 0x1edc29f877f0242 0x114422d85570e86))) (q (q (w 0x75c11d821900fa 0x6ec0a340d38006 0x1e405e80e38532 0x15ec02b812101a6) (w 0x8643db81430f8a 0x24c3e240d38e86 0x24c14c81468127 0x180c069866f0056)) (q (w 0x15ec02b800d0162 0x4e2049c72d0f8a 0x15ec04981030532 0x38a049c72d0f8a) (w 0x34e562802b00aa 0x1e6423381550a3d 0x76406180a50e32 0x9d413b826b07f6))))))) (q (q (q (q (q (q (w 0x1a4c113862d0516 0x3a447980790d12 0xe43db853f01a6 0x2b140a182190022) (w 0x164417f830b0612 0xcac3c381210126 0x1dfc16987c500fa 0x343a1872d0006)) (q (w 0x9aa049c0b103c6 0x8a412187b70a7e 0xc1c0b189af0432 0x1f405881e30126) (w 0x343a1872d0f8a 0x1f602387c4801b 0x1abc56280210681 0x87c05340938486))) (q (q (w 0x118c1a3830b07ba 0x90c17180930d4a 0x1a9410c8a848127 0x90c02083c10406) (w 0x31c0aa87188083 0x122c29f85db154a 0x29424b87c2814b 0x2b14017802b089a)) (q (w 0x1d5c17785910616 0x8403684630ce6 0x1d0c121870503c6 0x1043db87990126) (w 0x4a053c72d001a 0x9a4285818d0302 0x2c64b4842f124e 0x1134451838f0079)))) (q (q (q (w 0x1f0c05287c50162 0xd1c2c88ac51426 0x7ec01084630ce6 0x90c382875705e6) (w 0x1043db80c50242 0xf3201ec0930e86 0x3644c6800f086a 0xf417f89d501da)) (q (w 0x341218799014e 0xac0a8403d8e5a 0xf2015cac50c16 0x3404980410aa6) (w 0x1f43bf403d8e5a 0xf60068705007a 0x1dfc006807d0e09 0xb842ac87c4801b))) (q (q (w 0xf601e872d001a 0x10600689b90f89 0xf741eb80a9071d 0x16bc3e283b10176) (w 0x6c41ee407d8512 0x7c011802b0896 0x1644562821104d2 0x8403e87430682)) (q (w 0x104396800d007a 0x8e0df83dc803f 0x2b142b080cd0055 0x841a0830b0612) (w 0x3401e801f0f86 0xf7200fc7990e5a 0x1f141d880230392 0xf4006801f047e))))) (q (q (q (q (w 0x125c463400d8e5a 0x8617a8742803f 0x1474011c1b50891 0xf617f88148057) (w 0x28f2020c17b0b85 0x14cc111407d8346 0x2302049cb0f0636 0xc2441f40a582f6)) (q (w 0x10d4087808e814f 0x26e04d83d6811f 0x72a058c201053d 0x136438140bb836a) (w 0x1f841cd827c818b 0x18e432c828314e2 0x38e072844e81a7 0x3a621a81a30891))) (q (q (w 0x3de21a81a303d5 0x282083c00d0ed9 0x31c2be410f8452 0x4de1bf80208247) (w 0x16e209cc1e90e31 0xd9c010414383ba 0x854163829682a3 0x58607c85d301fa)) (q (w 0x17d41138a2f141d 0x582098c5950262 0x26f45208017085a 0x17e430b86490266) (w 0x4c43f383d10caa 0x5e1fd8469009e 0x1d5c099c06f0e99 0x58e02386ee82c3)))) (q (q (q (w 0x274a0b2c2130041 0x150c4f141838442 0x65e1448554831b 0x6840d784350355) (w 0x6ae10e8020834b 0x1bea0d8c1dd1425 0xb040c241b98156 0x170c2df81cb013a)) (q (w 0x1c240dc809102f6 0x72c04e818a830b 0x6160c287048317 0x28aa0dcc17b150d) (w 0xe1401041bb85a2 0x72618189548387 0x24a0ebc1850e0d 0x148449440938d86))) (q (q (w 0x1c3a641d981ca 0x514057814683d3 0x7641f8800e815f 0xa6014885110ae) (w 0x72a0a2c27f0041 0xddc01041d98342 0x7f61c1802083d7 0x82100c3710041)) (q (w 0xb9c010420386fa 0x83e10780208413 0x82108c21b0041 0xdac010420b8416) (w 0x8662a780208427 0xa1210dc289071d 0xa24175421d8512 0x88e1718020843f)))))) (q (q (q (q (q (w 0x82113c3890041 0xa6c0104235852a 0x1c614480708477 0x8211fc2df0041) (w 0xf6c0104241916a 0x93627680208487 0x8212fc4f10041 0x240401042619166)) (q (w 0x9961d4802084c7 0x82133c82f0041 0x219c010426b9102 0x9be453802084db) (w 0x82138c5350041 0x288c0104127824e 0x7160e2802084ef 0x8213dc2890fd5))) (q (q (w 0x1fcc010427d868a 0xa164b7802084ff 0x82145c2891519 0x21dc01042938e02) (w 0x1fe144807e852b 0x82144c5ad0041 0x9ec0684021848a 0xa5e0e18830848b)) (q (w 0x702010c02104bd 0x11340e283270422 0x84c19041c58c16 0x269c12e42118602) (w 0xa4212fc1ef059a 0x364131422b8456 0xfa41f94291860a 0x2fe05f85248537)))) (q (q (q (w 0xa8e0f98549054d 0x994067894504e1 0x8bc576869e819f 0x641f74205840a) (w 0x17bc520840d082a 0x6630a861b0f9a 0x3042198a0d025d 0x26f40fa8adb04b6)) (q (w 0x85432e80191402 0x814234819d032a 0x6616b8039009e 0x932060c541050d) (w 0xad42e182430326 0x4be18781450756 0x85c1e081970221 0x64e21b85148223))) (q (q (w 0x65612784170811 0x67621b8303107d 0x4e20fac2c90471 0x126c09c40a98152) (w 0xc8c1428518845f 0xb440f780668473 0x24e3e6809280cf 0x7e2121c1550271)) (q (w 0x80c09c41f9826e 0x66c1cd812c849f 0x195436387e1161e 0x37e06f8138825b) (w 0x66e111813707bd 0x88e02b80af159d 0xbea12dc12b0271 0x52c11540af815e))))) (q (q (q (q (w 0xd3c1a885b504ea 0x52e2d5864b0d8e 0x1cb2115c3030801 0x4e2138c72300de) (w 0x4bc03440eb81d6 0x1060208068825f 0x1a2142c17b00d1 0x9d409e42a78b86)) (q (w 0xf7a09ec34f06a2 0x6840844275835e 0x3a408b410983a6 0x1d3208bc181026a) (w 0x6f40ec4135818e 0x6d40bd818a8303 0x4ac0db80ce8317 0x1e1c06981390402))) (q (q (w 0x4ac06740d38dce 0x1f440c340cf8402 0x33c09c812d040e 0x34c36585b70916) (w 0x172417886e70f0e 0x4742d784df15ca 0x33e3bf8069009a 0x1f3c0ac82830d95)) (q (w 0xa3a069c2f10726 0x10643158253010e 0xe6c1cc89ab0b52 0x21140c680850c6a) (w 0x7ec48f86b705a6 0x14c0698121019e 0x1a42e48ae5009a 0x1b9c3c384df0efe)))) (q (q (q (w 0x1a2029c2f10b5e 0x48c0b0408583b6 0x4e41018172810f 0x181c4b2866e819f) (w 0x5dc09c411d93a6 0x40c14c80948247 0x1a204ac9d504de 0x3943cc41038772)) (q (w 0xc9204ac0950257 0x566181820b0256 0xf040588235067d 0x14c413940b18f6e) (w 0x138a0b9c00109d2 0xd3c0b984d3039a 0x1b1c0a686470d1a 0x14f42ff81df0d82))) (q (q (w 0x1e1c188872d0162 0x462d580110dce 0x1b0c2ff805d0f6d 0x1e64008893d0ca6) (w 0xbbc09085ab0726 0xc9410881390cde 0x1db413680d10652 0x17240ac80f3012a)) (q (w 0xb5c10982548023 0x6ac396885115ca 0x1db4008820f04de 0x1dfc2e485af012a) (w 0x7ac01087c48023 0x274a008c0110043 0x1760e1826b0526 0xa4c4e9826f0641)))))))) (q (q (q (q (q (q (w 0x843bf40b190a2 0x2c8400040218b92 0x6c360814d0c8e 0x6a44f385ff03be) (w 0xc2000c5ab0a7a 0x274c27c80550476 0x1cb410783250b1e 0xbe415080010f6e)) (q (w 0x48404a876d0726 0x4e40f5877f0426 0x4401080b103fa 0x1e1c373805d0f86) (w 0x1dc200dc12b0622 0x6c3cc80e507e2 0x1cb410780010f6e 0x4841c982f90542))) (q (q (w 0x7ac10981390efe 0x4401080b103fa 0x1e1c188805d0f86 0x604a876d0dce) (w 0x39421b80d50045 0x3bc32983ca8023 0x1f6c3b6401b859a 0x1d4034402382c2)) (q (w 0x3240f280c08063 0x22f415285330f9e 0x194c3e686c3062e 0x15617985c9127a) (w 0x14e418881350639 0x1343cd82770272 0x224099816303ee 0x1a408d87990b2e)))) (q (q (q (w 0x1bea02ec2d90f2a 0x108c3914075803a 0xf143cd81e90096 0x482025c7950f32) (w 0x4e400a8b2b114a 0x35c37d8047053a 0x1a43c0804b03d2 0x1e5429f83c50516)) (q (w 0x2804023401580ba 0x7ec00e80690df6 0x1e5447986930c3a 0x7a402e8799002a) (w 0x12e0498652802b 0xd2202ec1710df5 0x1a142b180b313e2 0xee455a8b2d058a))) (q (q (w 0x31c56d88fa8127 0x97c041884f042a 0x3e407e84e10b92 0x4840988041002e) (w 0x11a402e87630126 0xe416b804f040a 0x137c36f83fb0032 0x1a40f48047002a)) (q (w 0x1e043c8801d0df6 0x1e6400a807b1026 0x5e1b68138802b 0x1b6a00cc2010271) (w 0xd601a80370142 0xd0a01bc0a500d1 0x17617f806d0136 0x24e06580c3050d))))) (q (q (q (q (w 0x1eda04ac0ab0f85 0x138a04dc21900de 0x170c0a483910216 0x1f7421b817b0912) (w 0x7dc31786350c8e 0x11c24b809b1332 0x26e297818500d2 0x125c04d827f0241)) (q (w 0x99c09c409b9426 0x5408d809a8143 0x2c621b8014814b 0x62a059c1b50029) (w 0x3061e280690156 0x3263e180c3802a 0x1a4023804b1035 0x49c090404b8b92))) (q (q (w 0xc4401187fb1606 0x8e08d8069008e 0x32e19781ef0841 0x32c13280450241) (w 0x1b1c49e83d10a66 0x1f442ee85e90caa 0x228c03e80230c6a 0x1b9c025813902aa)) (q (w 0xb5c2e480c30f0e 0x2f40348047002a 0x554058844c8047 0x1e1c373804b0272) (w 0x8e01180150182 0x1541c980a70ed9 0x6e40ab8121001e 0x55421b817b0912)))) (q (q (q (w 0x12c3db813907e2 0x543c386e7009a 0x1bc0118069008e 0xa6a011c0c9002a) (w 0x72c07d844d08ce 0x186c0b381690bde 0x13c14e86bb0272 0x10dc41880cd03de)) (q (w 0x294166817b0abe 0x5403480470046 0x11606a80e28047 0x1de2023c37308b5) (w 0x2240004015802a 0x12e07682808003 0x1202ac5c91035 0xc01240058872))) (q (q (w 0x1f62e4812c804b 0x1a2052c3b100d1 0xf8c03440a78756 0x3061d980688163) (w 0x1a2061c3b500d1 0xeec03440c9877a 0x3462e080688197 0x4e2034c5bf00d1)) (q (w 0x37409c40d782a6 0x38e1bc813881bb 0x4e2079c3810271 0x5b409c40f9870e) (w 0x3f6092813881f7 0x4e2085c1a70271 0x7f409c4125844e 0x4ae0ae815a824f)))))) (q (q (q (q (q (w 0x86a038c15d00e1 0x7fc153412d82ba 0x155c068406980d2 0x4ce03780148263) (w 0xa8a00fc3e9003d 0x11a44a141398916 0x37c121844e829b 0x155c08180d082a7)) (q (w 0x5560da88548207 0x2d2034c28500d1 0x22e40d940b583ee 0x4cc3bf415783ee) (w 0x56605282a68267 0x51c09f81a10231 0x30c0608080827f 0x2a407183de82b7))) (q (q (w 0x1f443468a4a82bb 0xa24130851882c7 0x5160a2835a82cf 0x87a0b4c0a507b9) (w 0x5b606883dd0162 0x5820b8c0ab02a9 0x7740e141738046 0x146456e85b90b7a)) (q (w 0xc1400783c5002a 0x520bbc1730606 0x2c7204ac3c5012a 0xc1400785910156) (w 0x5cc18183c5002a 0x5ec580812082f7 0x164458e82ff012a 0x541818305001e)))) (q (q (q (w 0x5dc0b98301078a 0x182c0178328812b 0xc0c1e280150a32 0x1e92017c173060a) (w 0x6643b6806b0346 0x2c7417f802f024e 0xf1400a800f0b22 0x25404483050606)) (q (w 0x5cc180812102e6 0x5de0e185bc805f 0x5dc0b9808910f1 0xbe04a802f02e6) (w 0xba04ac1790225 0x84c0b3402f8166 0x6406b835c8167 0x44e065814481af))) (q (q (w 0x2ca064c0c901ad 0x1bc3ca40b38722 0x6fc51240d78f6e 0xf6411f82b4828b) (w 0x8240ad416787ae 0x29402e417787be 0x5e60bf82a680bb 0x72a02dc09700b5)) (q (w 0x6bc0c0417b850a 0x2c415a40918122 0x72c458812a8303 0x5c606f8170830f) (w 0x59c12780a902ed 0x5e42854177849e 0x62e052817987ba 0x544018818104f9))))) (q (q (q (q (w 0x5460de81588063 0x1cb20bfc17f02b1 0x35c00e877f009a 0x5f415580328303) (w 0xf44086825d0ae2 0x6c32986150d52 0x7cc2a485c901de 0x1dfc3968033859a)) (q (w 0x6040b08001003a 0x16f2086c11b01ae 0x90c0b887c3024a 0x16f2092c10d002a) (w 0x8bc3e140f981f2 0x51a0b8c161003a 0x97405e817d8086 0x7cc31c861d063a))) (q (q (w 0x14fc55f4181859a 0x54c1f481f30302 0x49412d801501aa 0x4cc086817101ae) (w 0x1cbc595814282e3 0x436086812502e2 0x13a2092c04d02c1 0x78c1f482d7142e)) (q (w 0xca40e2870515ca 0x4cc07581270112 0x5c606b80150486 0x584011804d0e0d) (w 0x5c609980d702e2 0x2cac0c280f902e5 0x434099817101f3 0x49e093823882e3)))) (q (q (w 0xd6a019c03301ad 0x75432981210dae 0x218400786270b56 0x17c13d8027051e) (w 0xb340f98123064e 0x9e01780d70a92 0x7cc3e7852b0d91 0x22141ad405f8a92)) (q (w 0x20432980cb0c4e 0x64408580fd07a2 0x17c0908017004e 0x35c2a482cd03e6) (w 0x172401780eb0486 0x5840b880150066 0x9e06b8133009a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12147957804),(1,106115154387097),(2,1026941675615199379),(3,1736885),(4,37782732347130147831619609),(5,693274532771876569179268227080),(6,16644497448),(7,10872832132),(8,14295670937),(9,122060556337312),(10,1736896),(11,103916399665180),(12,103916398542876),(13,38690238368585861631942697),(14,2039961),(15,139102718173253),(16,1116992222048264236),(17,4362510361),(18,529896673720650313291829190789),(19,8412580081107376349212),(20,1031443074541592729),(21,972894629648474260),(22,959372833770864776),(23,12013019161),(24,106115422273580),(26,170436516552711),(27,1581239),(28,974901),(29,8449581680390569140357),(30,124259109626037),(31,15637995687),(32,190),(34,990909029164687513),(35,1071982619758215270),(37,1062975420436488325),(38,563005483121025065),(40,136350314733717),(41,9150449820414647918645),(42,11806479192864413949977),(44,8560050449808729768068),(45,97318054699145),(46,106115490046133),(49,16711884953),(50,1031441424804249753),(51,11068393250537116868637),(52,103),(53,38688836253903374115930137),(54,104465887043750),(55,2040021),(56,77524428496925),(57,1391637026620866585),(58,16711843864),(60,3800484175185682210836),(61,16711983206),(62,126941823042827803957633030),(63,97318054649901),(64,11678236816),(66,14430150854),(67,11364005052866367823897),(68,2039989),(69,262473816251335279311088427014),(70,16712007893),(71,534855084593257325020419735700),(72,139102650900633),(73,262466260354282223436489203718),(74,819738705199775775),(77,9335011851584909254700),(78,122060556402833),(80,139102515462172),(82,12953575607),(83,12953575611),(84,12953329692),(85,16711885013),(86,124824616366432827151122451),(87,534854781218045729352788877448),(88,16040452198),(89,7859155248047731499052),(90,37782916814591226563436585),(91,316950432973709795521479311382),(93,122060287942816),(95,84628054391810127288229896),(96,12953575599),(97,12953575583),(98,125908175773859),(100,842270997523824668),(102,16980353237),(103,66498041242677669202853916),(104,1949886),(105,174245343241704953635752339705796732583942),(106,14564368537),(107,1867876),(109,1116992224732946578),(110,99516071190556),(111,117108257234972),(112,2150123604822501335320604474130436),(113,106115557138460),(115,1387138925356883993),(116,120960709206164),(117,117110136283164),(119,15385161086952324571177),(120,869294787264938012),(121,139101174472732),(123,14430150806),(124,139098421993500),(125,121508719665180),(126,10805714972),(129,12550856815),(130,7047412931614827815060),(131,16643440680),(132,968369588738924692),(134,1026926279432282140),(135,1396207697397194774),(136,9298190436981426405421),(137,846779546229661740),(138,963857191877664914),(139,8117526759219196526743),(140,963870386419851410),(142,74961850240137769990111364),(143,1387164214527172653),(144,1523770),(145,8117414157133011845148),(146,810716659181953065),(147,959366238377967644),(149,837756402512576541),(150,9298010295745848385565),(151,869298094726357036),(152,1556591),(153,1572928),(154,954862078995406869),(155,139101174472748),(156,15385579921717670027305),(157,4722929492203472855076),(158,3501383071578177821898116451357111458084290566),(159,55012028462222078203019400),(160,7969952806079697199254),(161,139103523536941),(162,106115489931409),(165,571695147480755868290649956702293539815430),(166,10330568524683177787400),(167,1612353544966168646),(168,14429986999),(169,972894630654976028),(170,14497259668),(171,3984951620870580092969),(172,14899749047),(173,12953575568),(174,106115020226588),(176,1474612),(177,1896074823529308196),(178,125905424130092),(179,106115624304684),(180,106115154444448),(181,64380908375745644525223960),(182,58337681315846575302164525),(183,139102516355219),(185,12080128025),(186,32039338422151393174601734),(187,12952371228),(188,106115624149152),(189,14765719712),(190,972865490711117833),(191,12953510047),(193,1117018613817434277),(194,16979787800),(195,549711876332618841255457210397),(197,106115154387104),(199,1777817),(201,125908377026662),(202,99135828337026367306088476),(203,16913375277),(205,1139516819939524652),(206,125908377051299),(207,14832836817),(208,14564384921),(209,14564384981),(210,8412683688642382045337),(213,125906229436460),(214,12953329823),(215,12953329817),(216,139103523479597),(218,1810645),(221,13577380159482451304489),(222,1827031),(223,12953329809),(224,117112149655684),(227,120960776274080),(228,1031427680908894356),(229,122060556402848),(231,10994736881380318601255),(232,7674714822310257369228),(235,10201563160),(238,15906668589),(243,1603340847750127651),(244,1736756),(245,106115557138476),(248,4612140932570844340265),(250,88859811120687601754103842),(252,16980123692),(260,106114751537196),(265,103916399665196),(270,102266259726381),(273,65289890285401574774874257),(274,1765436344710070278),(277,115460868956262),(278,216061149020226),(281,47283362398233),(283,222658218786882),(284,959370086871089196),(286,92919941062758),(288,7121204412059317501996),(289,14832803868),(290,8412530541513355190317),(291,100616522457190),(292,100617059360870),(293,70126036357782601903415398),(294,106114751643692),(295,106115556016156),(297,32039338422149743168847878),(301,10805780508),(305,8449455562006669197356),(312,1376296),(313,3911164645124222369798),(314,106115489988761),(317,1026913085091373101),(322,223),(328,8449568155845845475372),(330,139102516633644),(331,139102516584492),(332,16644776089),(334,238715522013962265),(335,1062975417483559014),(337,15385147562958698946601),(339,1818814),(346,12953436321),(408,136903694557286),(441,15369789542),(442,1044959371652808806),(480,128108473950310),(483,136904835899494),(496,195720318328899),(511,1753287),(526,1603336998922854436),(529,16711491686),(543,122060555853971),(546,1031433177661751398),(562,16711483432),(616,1603340297994346537),(618,131403519107230),(626,12550824068),(645,106114751733918),(646,13134644787066249257001),(649,554002134572900388),(650,125908175700070),(664,195720251220004),(667,1711438235534450789),(687,139103120826522),(700,139103523274797),(750,3481897),(756,3481969),(759,3514697),(761,15302434957),(763,2531609),(764,3449113),(766,3514649),(771,1117018613817319570),(772,3416379),(773,990909029164671124),(782,3547433),(787,3416365),(797,2393542227302386202213211216969736),(799,3449143),(823,136350314676356),(835,2548021),(837,3416421),(838,3449189),(844,3449191),(861,1333091880732491801),(862,10920927381589718278152),(865,3416445),(891,15168135315),(942,102266795630643),(998,3416373),(999,1711438235534458939),(1000,3449141),(1006,3481957),(1014,3383607),(1018,16711852185),(1021,169328750534676),(1024,1387164214258737193),(1033,2040023),(1034,15168348338),(1038,124259109585043),(1044,38690238400125902631862304),(1048,16980287676),(1053,16711868629),(1097,1044931881915932808),(1101,12482699315),(1112,10805829785),(1115,1117018063993380901),(1125,1117009817724272789),(1126,8560320698775009304709),(1133,38690238400111058822291504),(1135,562985691509088301),(1140,11437512782895236112425),(1143,16711868569),(1148,217891955536857465156974854152),(1160,1603350193599430724),(1163,11437373172956055093273),(1167,169328482099236),(1190,1387138925357015081),(1192,4612172462718655569956),(1211,11400484176861377773588),(1231,139102516682933),(1245,11437512782895235981337),(1257,136351590015108),(1258,100617461989524),(1277,990910679572963476),(1289,16980476117),(1296,1333090231465050137),(1305,13134568225872584024105),(1318,4612140911130032021512),(1324,1603350193599184932),(1338,2287643992258494275606),(1349,1603350193733672996),(1390,8449599694786998206597),(1392,11437373172956055117849),(1394,138555109965933),(1401,463926290513543213),(1404,3984960646211776692265),(1419,136354273919004),(1426,15302434953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xce3cd806f0f85 0x43409980f9004e 0x6440be402784e2 0x194c30a83d104ba) (w 0x39400081f301de 0xb5c02685c902c2 0x5409980d701aa 0x7e00f8156809b)) (q (w 0x7a02fc7f50f85 0x35414a812105e6 0x284c0ee8a130a5e 0x54026816100be) (w 0x4600a801101ae 0x7e092817303ad 0x13618082130471 0x1aa41c881310375))) (q (q (w 0x48402680ef0036 0x14f416b801f11b6 0x40c090401b8b92 0x1b0c2f487cf0ae2) (w 0x1db402a86530cae 0x1bc2e482d70e0a 0x35c008801b0a7a 0x6e0138133002a)) (q (w 0x9e04482970f85 0x9c03781b10f85 0x6c00a80d7003e 0x1194008c1330022) (w 0xaa008c0110e5a 0x5bc0c3401b81ca 0x1db200fc0cd01aa 0x202015c7c300a6)))) (q (q (q (w 0x13600c80c90226 0x34015801b02c1 0x94406b80d50fea 0x48a00dc0150022) (w 0x27ec2f9804d01fa 0x64121816b089e 0x24440a7808a8033 0x1f443468699062e)) (q (w 0x4ec0f6801900fa 0x34c26783fb0242 0x2ac29e85c90662 0x75c37c86cf0dfa) (w 0xe401182f10056 0x54099801101ae 0x48200cc32b0036 0x172403580b70166))) (q (q (w 0x49c0cc80ff0a7a 0x9c38287a5005e 0x35c00c81610112 0x6c00a81330022) (w 0x20ec11987048033 0x44128801908a2 0x6600d80150266 0x41a026c06f0e09)) (q (w 0x13401181610112 0x4cc00882510032 0xcc200cc01b002a 0xbc40158af30156) (w 0x1406d402b8656 0x5c12180eb064e 0xcd40e7828c802f 0x8dc2c180610c46))))) (q (q (q (q (w 0x1b0c29b85b104a6 0xe6c24686530c4e 0x2dc41483d10732 0x5c03e81990c7e) (w 0x172446f82d30242 0x152401786e70f0e 0x1e9407f859901ae 0x58403787050f86)) (q (w 0x6406b801b0056 0x5e0088133002a 0x1c1400b84510465 0x4cc008825100de) (w 0x41a00bc01b002a 0x44128801700de 0x7c2af4011802a 0xa540b0809b050a))) (q (q (w 0x6c42d780a1004e 0x4600a80110266 0x604480010e09 0x18f439187cd1001) (w 0x5fc126401595c2 0x660bb8010802f 0xf7c0ad8097015d 0x4403188ef07b2)) (q (w 0x101426881948037 0x29342f787dd080e 0xb440ab86370c6a 0x1e04391894d016a) (w 0x35c2a4816105e2 0x4fa00fc0190f36 0xf6413d810500b6 0x2a406e832902ba)))) (q (q (q (w 0x29c020402781c6 0x1e003801e8057 0x7e168804f1499 0x58400c80d70f36) (w 0x1363cc872300ea 0xc44071805d01e1 0x1e0088007009a 0x2a412180ab02f5)) (q (w 0xb2026c011000e 0x35406f8153164a 0xb400f8704805b 0x584026872d0f86) (w 0x1c00c801101ae 0x16341258326803f 0xffc2f9844d0c16 0x1db438280090a52))) (q (q (w 0x48c037872d0f86 0x3ac02e802701d2 0x1c121801f01c6 0x4406b80a90032) (w 0x38408080ac800f 0x24c1f682730f22 0x1bec2c2812111de 0x14c40f3841d0062)) (q (w 0x138c4a8815707c2 0xbc4008853d1516 0xd431a87dd03ee 0x35c400862f0fda) (w 0x2932004c1610656 0x26ec11281750092 0xc4090822d11d2 0x25441f08531083a)))))) (q (q (q (q (q (w 0x7dc01c853d1516 0x1fb401a86350fba 0x2419588010c5e 0x1c8c0b0801101ae) (w 0x5e00b81688013 0x6637d8763035e 0x11a402780bf04e5 0x1d8c0a887910dbe)) (q (w 0x14f452c853103ce 0x18d42fe87dd03ee 0x6409a831d0c6e 0x24391816103ee) (w 0x1c3cd801101ae 0x5b404f83dc8013 0x4b424580a7038e 0x6bc031801b03e2))) (q (q (w 0x15240088af90df6 0x1c8c178832b01ae 0x6414e87228033 0x4401b87628033) (w 0x1c0b080090032 0x4ba004c0890f36 0x243cc401983d6 0x3dc08b81ca8013)) (q (w 0x1bc004401b837a 0xdd4080810e803f 0x35c29483ff04e6 0x6f4013c7a50dce) (w 0x79c266848b0396 0x29642718531016a 0x1fb40088705035e 0x18d43ee8a330c5e)))) (q (q (q (w 0xb639680d71002 0x1cb40008161116e 0x2438280d515ca 0x1db2000c01f0f86) (w 0x1c140d78001002e 0x252000c01f0022 0x9cc07b81750146 0x1b9c3c380270d76)) (q (w 0x1cb40fb832b0236 0x79c266848d01ae 0x29642718531016a 0x177431787ed03ee) (w 0x2be407386350fba 0x2b9439680d705e2 0x43e18009000e 0x11a40054017803e))) (q (q (w 0x6a005c0ff029a 0x1f3a00dc1a3036a 0x7ac0b340218042 0x1b043f689170722) (w 0x1e9400c812105f2 0x8408d832b0036 0x6600880190242 0x3d407f80f70f49)) (q (w 0x58457280188043 0x7c3e18009002e 0x7d412c40178002 0x8b4307804f0d76) (w 0x17743ee81e70a62 0x254418e848d0c6a 0x1e1c0b088b7018e 0x17200cc72d01ae))))) (q (q (q (q (w 0x28cc00c402783d6 0x18d43ee80d70033 0x22dc0b080c7063a 0x1cb4008876d004e) (w 0x1c000801715ca 0xb2000c01f0f86 0x35c2a4872d03e6 0x13a41f48044802f)) (q (w 0x15240f9868b0272 0xb60ad816c804f 0x50403b81a50231 0xb2018c1af01aa) (w 0xb4412b80310462 0x51c02180270c2a 0x5c0b080e5048a 0x35c39681f30656))) (q (q (w 0x1c1406a8011035e 0x5c01b876c802f 0x7c3e180090022 0x17f400540178002) (w 0x13c30a861b0546 0x2c16886bc8017 0x6c3d280d7009e 0x245a005c11b0656)) (q (w 0x9e1c880a71136 0x62005c00b0e59 0x58404386350fba 0x2c06b85490e5a) (w 0x243e18001002e 0x23a00cc01f000e 0x1fc08a402d8346 0x27541ee827b005a)))) (q (q (q (w 0x91c12488cb056a 0x44052834300da 0x13c12b402d85fe 0x1434349861d05a2) (w 0x640368229005a 0x46c005876d014a 0x1f0c00081f3002e 0x1c004801f0e5a)) (q (w 0x2ea000c01101ae 0x9e409e4007850a 0x18a41a780670013 0x7cc0b185130c96) (w 0x122c067400b8a7e 0x16d405e814902be 0x182436187fb06a2 0x88a00bc5ab0f9a))) (q (q (w 0x1bc3c84019831e 0x245c3b1401f8f4a 0x5843ae80170c7a 0xe4403780890a7a) (w 0x29c090815b037e 0x7ec343891e802f 0x1bc3b181e9004e 0x1bc00c86fa804f)) (q (w 0x660ad81bf1026 0x7a013c0270f21 0x9c00c8813002e 0xa9c409806f0032) (w 0xfc120401782b2 0x224c0728085025a 0x27407d80510f32 0x29c06081a10212))))))) (q (q (q (q (q (q (w 0x30c285827500ae 0x4142801702b6 0x88a00cc0d70022 0x3438280190532) (w 0x94406b8285002e 0x440ad81bf0002 0x29d401087988033 0x6c3cc401f82c2)) (q (w 0x46c1288017001a 0x2b84343811e801b 0x9e127815d02c2 0x52c1a7848d0011) (w 0x16ac31e863f0c12 0x1406d82688013 0x8a40da80130132 0x7ac3cc8009066e))) (q (q (w 0x16640a28027003e 0x6400687a501fe 0x142c04181bf05f2 0x29c061815b0242) (w 0x41c37387870722 0x35c0088285002e 0x6020800104a2 0xf641eb81ad09a9)) (q (w 0x2611e88ca800b 0x55421f812b0911 0x1c2006c1b5086e 0xca009c1d1004a) (w 0xa740b040018002 0x15e400040178e5a 0x5843ae800a8033 0x48439687870dce)))) (q (q (q (w 0x64104400b81ae 0x440ad81bf07be 0x1600280d08033 0x1d8a00cc0110032) (w 0x740c28791002a 0x406b806f1026 0x2c00880a50722 0x3cc09b837b02c2)) (q (w 0xe44000801906d2 0x440ad8083014a 0x56c002400b8082 0x67c0094005828a) (w 0x50c00181af0446 0x61407981af0336 0x2c002815b0186 0x61404880110002))) (q (q (w 0x6bc0bc80010022 0x440058001030a 0x1e421187988007 0xda4090813702c2) (w 0x141bd80f3026a 0x4005800301ae 0x8453a40138022 0x3cc1c881610eda)) (q (w 0x62c002837b00de 0x400980030016 0x2c00881790022 0x41ea80408003) (w 0x6008800b000a 0xe2d78b170b79 0x162002c1110001 0x85c4e983250012))))) (q (q (q (q (w 0x58439683c1119a 0x26000811b06e6 0x98c33781b515b9 0x2e00081c90522) (w 0x2c46584370455 0xfc40cb84f88017 0x2c1b9832713a6 0x60c40e40118002)) (q (w 0xdcc00880138c0e 0x2c410e40118002 0x8a402381e1002b 0x232c31d820d0606) (w 0x16640058011017a 0x13c3d282f908d2 0x84015801b0242 0x43b6811b06e6))) (q (q (w 0x274c0cb804a8017 0x4c0f583250002 0x472008c00106e6 0x18ec1148047002a) (w 0x4405e80ed01b2 0x13c3d284690b32 0x48417c80210036 0x1db400581eb06ca)) (q (w 0x408d800902c2 0xc940ce88ca8013 0x181a005c0010356 0x40758325103a) (w 0x17e432a80548023 0x66419280bd0252 0x1cb41b98011009e 0x43bf802f000a)))) (q (q (q (w 0x11a400d87a48027 0x13c00981e311f2 0xb3400881990042 0xbc00580050e5a) (w 0x240b0877f0eda 0x16000811b06e6 0x1f0a004c1930001 0xc7c2c94005800a)) (q (w 0x88410680290382 0xdcc382806501aa 0x160008161000a 0x2005c8cd0001) (w 0xf1c00040118076 0x5622280008027 0x200cc3730001 0xf04000401d853e))) (q (q (w 0x9628a8000803f 0x2013c0c50001 0x594000402980f6 0x58400c803c8003) (w 0x72002c029000a 0x8c3bf401d832e 0x2e4095402b8e0a 0xa9c24480c3005b)) (q (w 0x20540da828509ca 0x6400f800b086e 0x31c4bb872c8063 0x840bb803101ce) (w 0xac00d87a508d2 0x7bc03940318e0a 0xc400e872d129a 0x763b680050e0a)))))) (q (q (q (q (w 0x39c3d285f70299 0x5dc027801b018e 0x1db4382802b0e5a 0x600e80050002) (w 0x1cb200ac3ff0029 0xcd411480151442 0x18d400d87ed0bba 0x247c17880210c5e)) (q (w 0x78c01c876d0e0a 0x16bc00e8001000a 0x1d2c09580f28003 0xbc1aa81890172) (w 0xa1440a82a70abe 0x62401640159062 0x1f0a00dc2a70abe 0xbc004401d933e))) (q (q (w 0x1c140b0801d0efe 0x3cc00140098002 0xa14272801a8007 0x7c0058437004a) (w 0xac0fc8003002e 0x1f0c38280090622 0xaa000c0010032 0xe0028001006e)) (q (w 0x61400c803d0029 0x4ca002c0010006 0x6140028023006e 0x232000c0010006) (w 0x3a000c0010026 0x10dc37b80270022 0x22c4006825a8007 0x35400382850006)))) (w 0xa43cc80010032 0xd2 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h36 h42 h48 h52 h56 h58 h60 h63 h92 h100 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z885,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3443⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1054,(R u109 (R u101 Z2307 101) 109),Z3746⟩,⟨Z509,(R u121 Z1268 121),(R Z2615 u52 52),Z3954⟩,⟨(R u71 Z736 71),Z1542,(R u57 Z2924 57),(R Z4085 u42 42)⟩⟩,⟨⟨(R u65 Z64 65),Z910,(R u37 (R u7 Z1962 7) 37),Z3521⟩,⟨Z386,Z1127,Z2371,Z3805⟩,⟨Z551,(R (R Z1336 u92 92) u122 122),Z2682,Z3982⟩,⟨(R Z782 u48 48),(R Z1577 u63 63),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4141⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z950,Z2145,Z3577⟩,⟨Z443,(R u71 Z1175 71),Z2474,Z3873⟩,⟨(R Z595 u92 92),(R (R Z1389 u92 92) u123 123),(R u56 Z2767 56),Z4012⟩,⟨Z805,Z1598,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4161 u63 63)⟩⟩,⟨⟨Z261,Z1000,(R Z2219 u123 123),Z3652⟩,⟨Z480,Z1213,(R (R Z2562 u52 52) u58 58),(R Z3922 u42 42)⟩,⟨Z665,(R Z1498 u125 125),Z2850,Z4039⟩,⟨Z859,(R u37 (R u1 Z1666 1) 37),Z3339,Z859⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z894,(R (R u36 Z1839 36) u52 52),Z3479⟩,⟨(R u7 Z338 7),Z1076,(R (R u109 Z2325 109) u125 125),Z3775⟩,⟨Z526,(R u121 Z1276 121),Z2626,(R Z3959 u63 63)⟩,⟨(R u71 Z745 71),Z1546,(R u57 Z2928 57),(R Z4114 u42 42)⟩⟩,⟨⟨(R u65 Z68 65),Z917,Z2011,Z3530⟩,⟨(R u1 Z396 1),(R u7 Z1146 7),(R u109 Z2409 109),Z3827⟩,⟨(R Z567 u28 28),(R (R Z1340 u92 92) u122 122),(R (R Z2699 u100 100) u120 120),Z3993⟩,⟨Z790,Z1582,(R u57 Z3110 57),(R Z4146 u63 63)⟩⟩,⟨⟨Z158,Z961,(R Z2166 u122 122),Z3591⟩,⟨Z454,(R u56 Z1189 56),(R Z2486 u128 128),Z3877⟩,⟨Z599,(R Z1393 u123 123),Z2771,Z4017⟩,⟨Z811,(R (R Z1627 u28 28) u30 30),(R u56 Z3279 56),Z811⟩⟩,⟨⟨(R Z269 u5 5),(R Z1017 u92 92),(R u36 Z2232 36),Z3658⟩,⟨Z484,Z1225,(R (R Z2567 u52 52) u58 58),(R Z3934 u60 60)⟩,⟨Z684,Z1530,(R u56 Z2867 56),Z4044⟩,⟨Z869,Z1712,Z3385,Z869⟩⟩⟩,⟨⟨⟨Z35,Z902,(R (R u36 Z1844 36) u52 52),Z3501⟩,⟨(R u71 Z362 71),Z1103,(R u109 Z2356 109),Z3782⟩,⟨Z538,Z1288,Z2636,(R Z3971 u42 42)⟩,⟨Z758,Z1553,(R u121 Z2944 121),(R Z4132 u42 42)⟩⟩,⟨⟨Z87,Z926,Z2064,Z3564⟩,⟨(R u65 Z418 65),(R u71 Z1161 71),Z2415,Z3833⟩,⟨(R Z571 u28 28),(R Z1363 u28 28),(R u56 Z2754 56),Z3999⟩,⟨Z797,Z1586,(R (R Z3180 u30 30) u58 58),(R Z4151 u48 48)⟩⟩,⟨⟨Z178,Z970,Z2170,Z3614⟩,⟨Z469,(R u56 Z1195 56),(R u57 Z2493 57),Z3896⟩,⟨Z626,(R Z1470 u30 30),(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z4027 u48 48)⟩,⟨Z833,(R (R Z1632 u28 28) u30 30),Z3321,Z833⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z1022 u92 92),Z2256,Z3665⟩,⟨Z488,(R u57 Z1239 57),Z2579,Z3941⟩,⟨Z700,Z1534,(R u56 (R Z2881 u52 52) 56),(R Z4049 u63 63)⟩,⟨Z876,Z1758,Z3401,Z876⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z906,(R u37 Z1910 37),Z3512⟩,⟨(R u71 Z367 71),Z1120,(R u109 Z2362 109),Z3787⟩,⟨Z545,(R (R Z1312 u28 28) u58 58),(R Z2644 u123 123),(R Z3977 u60 60)⟩,⟨Z770,Z1558,(R u57 Z3015 57),(R (R Z4137 u42 42) u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z943,(R u121 Z2100 121),Z3570⟩,⟨(R u65 Z430 65),(R u71 Z1169 71),Z2427,Z3854⟩,⟨Z577,Z1378,Z2760,(R Z4008 u42 42)⟩,⟨Z801,Z1592,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4156⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z994 u28 28) u52 52),Z2194,Z3619⟩,⟨Z476,(R u56 Z1201 56),(R u121 Z2523 121),Z3904⟩,⟨(R u109 Z635 109),Z1487,(R u56 Z2807 56),Z4032⟩,⟨(R u65 Z849 65),(R (R Z1655 u92 92) u128 128),Z3328,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 Z321 71),Z1032,Z2265,Z3716⟩,⟨Z497,(R u57 Z1248 57),(R Z2592 u122 122),Z3946⟩,⟨Z705,Z1538,(R u57 Z2919 57),(R Z4070 u42 42)⟩,⟨Z881,Z1765,Z3434,Z881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z887,(R u36 Z1819 36),Z3445⟩,⟨Z334,(R (R Z1072 u69 69) u117 117),(R u109 (R u101 Z2311 101) 109),Z3753⟩,⟨Z522,(R u121 Z1270 121),(R Z2616 u52 52),Z3955⟩,⟨(R u71 Z739 71),Z1543,(R u57 Z2925 57),Z4087⟩⟩,⟨⟨(R u65 Z65 65),Z912,(R u37 (R u7 Z1971 7) 37),Z3524⟩,⟨Z387,Z1128,Z2374,Z3820⟩,⟨Z557,(R (R Z1337 u92 92) u122 122),Z2688,(R Z3990 u42 42)⟩,⟨Z785,(R Z1579 u63 63),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4142⟩⟩,⟨⟨Z141,Z952,Z2156,Z3578⟩,⟨Z446,Z1182,(R Z2482 u128 128),Z3874⟩,⟨(R Z596 u92 92),(R (R Z1390 u92 92) u123 123),(R u56 Z2768 56),(R Z4014 u60 60)⟩,⟨Z807,Z1600,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4165 u60 60)⟩⟩,⟨⟨Z263,Z1002,(R Z2220 u123 123),Z3653⟩,⟨Z481,Z1219,(R (R Z2563 u52 52) u58 58),(R Z3925 u48 48)⟩,⟨Z667,(R Z1499 u125 125),(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4041 u42 42)⟩,⟨Z864,(R u37 (R u1 Z1672 1) 37),Z3372,Z864⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z895,(R (R u36 Z1841 36) u52 52),Z3488⟩,⟨(R u7 Z339 7),(R Z1098 u30 30),Z2329,Z3776⟩,⟨Z529,(R u121 Z1277 121),Z2627,Z3960⟩,⟨(R u71 Z748 71),Z1547,(R (R u57 Z2929 57) u58 58),Z4116⟩⟩,⟨⟨(R u65 Z69 65),Z919,(R u56 (R u36 Z2023 36) 56),Z3531⟩,⟨(R u1 Z405 1),(R u7 Z1148 7),(R u109 Z2411 109),Z3828⟩,⟨Z568,Z1341,(R u37 Z2710 37),Z3994⟩,⟨Z791,Z1583,(R u57 Z3112 57),(R Z4147 u48 48)⟩⟩,⟨⟨(R u36 Z159 36),Z964,(R Z2167 u122 122),Z3593⟩,⟨Z457,(R u56 Z1191 56),(R Z2487 u128 128),Z3879⟩,⟨Z602,Z1447,Z2772,Z4019⟩,⟨(R u1 Z814 1),(R (R Z1628 u28 28) u30 30),Z3317,(R u1 Z814 1)⟩⟩,⟨⟨Z285,(R Z1018 u92 92),Z2250,Z3660⟩,⟨Z485,(R Z1231 u120 120),Z2568,(R Z3938 u63 63)⟩,⟨Z690,Z1531,(R u56 Z2868 56),Z4045⟩,⟨Z871,(R u36 Z1724 36),Z3386,Z871⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z903,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3508⟩,⟨(R u71 Z363 71),Z1109,(R u109 Z2358 109),Z3783⟩,⟨Z540,(R (R Z1309 u28 28) u30 30),Z2639,Z3972⟩,⟨Z761,Z1554,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z4133 u42 42) u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z932,(R u57 Z2080 57),Z3566⟩,⟨(R u65 Z424 65),(R u71 Z1163 71),Z2418,Z3835⟩,⟨(R Z572 u28 28),(R Z1364 u28 28),(R u56 Z2755 56),Z4000⟩,⟨Z798,Z1588,(R (R Z3181 u30 30) u58 58),(R (R Z4152 u48 48) u63 63)⟩⟩,⟨⟨Z179,Z971,Z2190,Z3615⟩,⟨Z470,(R u56 Z1197 56),(R u57 Z2497 57),Z3900⟩,⟨Z628,(R Z1472 u30 30),(R (R (R Z2802 u102 102) u117 117) u120 120),Z4028⟩,⟨(R u65 Z840 65),Z1634,Z3322,(R u65 Z840 65)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1023,Z2259,Z3666⟩,⟨Z491,(R u57 Z1242 57),(R Z2588 u122 122),Z3943⟩,⟨Z701,Z1535,(R u56 (R Z2882 u52 52) 56),(R Z4056 u42 42)⟩,⟨Z877,(R (R (R Z1759 u97 97) u100 100) u102 102),Z3412,Z877⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z907,(R u37 Z1912 37),Z3514⟩,⟨(R u71 Z368 71),Z1122,(R u109 Z2365 109),Z3789⟩,⟨Z546,(R (R Z1313 u30 30) u58 58),(R Z2646 u123 123),Z3978⟩,⟨Z772,Z1559,(R (R Z3024 u60 60) u63 63),(R Z4138 u42 42)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z945,(R u121 (R u109 Z2102 109) 121),Z3572⟩,⟨Z436,(R u71 Z1171 71),Z2466,Z3861⟩,⟨Z579,Z1381,Z2762,Z4009⟩,⟨Z802,Z1594,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4157 u63 63)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z995 u28 28) u52 52),Z2195,Z3620⟩,⟨Z477,(R u56 Z1202 56),(R u121 Z2529 121),Z3905⟩,⟨(R Z646 u69 69),(R Z1495 u125 125),(R u56 Z2810 56),(R Z4033 u63 63)⟩,⟨(R u65 Z853 65),(R Z1656 u128 128),Z3333,(R u65 Z853 65)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1046 u5 5),Z2268,Z3721⟩,⟨Z499,(R u57 Z1250 57),(R Z2593 u122 122),(R Z3951 u42 42)⟩,⟨(R u7 Z707 7),Z1539,(R u57 Z2920 57),(R Z4072 u48 48)⟩,⟨Z882,(R u36 Z1773 36),Z3436,Z882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z891,(R u36 Z1822 36),Z3446⟩,⟨(R u7 Z335 7),(R (R Z1073 u69 69) u117 117),(R u109 (R u101 Z2313 101) 109),Z3756⟩,⟨Z523,(R u121 Z1271 121),(R Z2618 u52 52),(R Z3957 u60 60)⟩,⟨(R u71 Z740 71),Z1544,(R u57 Z2926 57),(R Z4089 u48 48)⟩⟩,⟨⟨(R u65 Z66 65),Z913,(R u37 (R u7 Z1973 7) 37),Z3525⟩,⟨(R u1 Z389 1),(R u7 Z1141 7),Z2382,Z3823⟩,⟨Z559,(R (R Z1338 u92 92) u122 122),(R (R Z2694 u100 100) u120 120),Z3991⟩,⟨Z787,Z1580,(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z4144 u60 60)⟩⟩,⟨⟨Z155,Z954,Z2161,Z3579⟩,⟨Z451,Z1184,(R Z2484 u128 128),Z3875⟩,⟨(R Z597 u92 92),(R (R Z1391 u92 92) u123 123),(R u56 Z2769 56),Z4015⟩,⟨Z809,Z1606,(R (R Z3262 u123 123) u128 128),(R (R Z4166 u60 60) u63 63)⟩⟩,⟨⟨Z264,Z1003,(R Z2221 u123 123),Z3654⟩,⟨Z482,Z1220,(R (R Z2565 u52 52) u58 58),(R Z3926 u48 48)⟩,⟨Z670,Z1527,(R (R (R Z2856 u103 103) u117 117) u120 120),Z4042⟩,⟨Z866,(R u37 (R u1 Z1677 1) 37),Z3382,Z866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z899,(R (R u36 Z1842 36) u52 52),Z3495⟩,⟨(R u7 Z343 7),(R Z1100 u30 30),Z2349,Z3778⟩,⟨Z531,(R u121 Z1279 121),Z2630,Z3962⟩,⟨(R u71 Z749 71),Z1550,(R u121 Z2942 121),(R Z4118 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),Z922,(R u56 (R u36 Z2030 36) 56),Z3534⟩,⟨Z410,(R u7 Z1149 7),(R u109 Z2412 109),Z3829⟩,⟨(R Z569 u28 28),Z1359,Z2722,(R Z3996 u60 60)⟩,⟨Z794,Z1584,(R u57 Z3123 57),(R Z4148 u48 48)⟩⟩,⟨⟨(R u36 Z160 36),Z966,(R Z2168 u122 122),Z3610⟩,⟨(R Z462 u42 42),Z1193,Z2488,Z3881⟩,⟨Z605,(R Z1468 u30 30),Z2773,(R Z4025 u42 42)⟩,⟨(R u1 Z817 1),(R (R Z1629 u28 28) u30 30),Z3318,(R u1 Z817 1)⟩⟩,⟨⟨Z287,(R Z1020 u92 92),Z2252,Z3661⟩,⟨Z486,(R Z1233 u120 120),Z2573,Z3939⟩,⟨Z697,Z1532,(R u56 Z2874 56),(R Z4047 u60 60)⟩,⟨Z873,(R u36 Z1728 36),Z3390,Z873⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z904,(R u37 Z1906 37),Z3509⟩,⟨(R u71 Z365 71),Z1117,(R u109 Z2359 109),Z3784⟩,⟨Z541,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2641 u123 123),(R Z3973 u48 48)⟩,⟨Z764,Z1555,(R u57 Z3013 57),(R Z4134 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z935,(R u121 Z2093 121),Z3568⟩,⟨(R u65 Z427 65),(R u71 Z1165 71),(R u109 Z2420 109),Z3840⟩,⟨Z573,(R Z1365 u28 28),(R u56 Z2757 56),Z4003⟩,⟨Z799,Z1589,(R (R Z3183 u30 30) u58 58),Z4153⟩⟩,⟨⟨Z181,(R (R Z992 u28 28) u52 52),Z2191,Z3616⟩,⟨Z472,Z1199,(R u57 Z2499 57),Z3901⟩,⟨Z631,Z1474,(R (R (R Z2803 u102 102) u117 117) u120 120),Z4029⟩,⟨(R u65 Z843 65),Z1635,Z3324,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 Z319 71),Z1025,Z2261,Z3668⟩,⟨Z493,(R u57 Z1244 57),(R Z2589 u122 122),Z3944⟩,⟨Z703,Z1536,(R u56 (R Z2884 u52 52) 56),(R Z4058 u48 48)⟩,⟨Z878,(R (R (R Z1760 u97 97) u100 100) u102 102),Z3432,Z878⟩⟩⟩,⟨⟨⟨Z61,Z908,(R u37 Z1913 37),Z3515⟩,⟨(R u71 Z369 71),Z1123,Z2367,Z3791⟩,⟨Z547,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2675,Z3980⟩,⟨Z775,Z1564,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z4139 u42 42) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z947,(R u121 Z2106 121),Z3574⟩,⟨Z440,(R u71 Z1172 71),Z2468,Z3866⟩,⟨Z581,Z1384,(R u56 Z2764 56),(R Z4010 u48 48)⟩,⟨Z803,Z1595,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4159 u60 60)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z996 u28 28) u52 52),Z2201,Z3635⟩,⟨Z478,Z1209,(R (R Z2537 u97 97) u117 117),Z3906⟩,⟨Z652,(R Z1496 u125 125),(R u56 Z2813 56),Z4034⟩,⟨(R u65 Z854 65),(R (R Z1657 u92 92) u128 128),Z3335,(R u65 Z854 65)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1049 u5 5),(R Z2271 u100 100),Z3722⟩,⟨Z500,(R u57 Z1251 57),Z2594,Z3952⟩,⟨(R u7 Z713 7),Z1540,(R u57 Z2922 57),Z4073⟩,⟨Z883,Z1791,Z3437,Z883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z892,(R u36 Z1833 36),Z3469⟩,⟨(R u7 Z336 7),(R (R Z1075 u69 69) u117 117),(R u109 (R u101 Z2317 101) 109),Z3763⟩,⟨Z525,(R u121 Z1274 121),(R Z2619 u52 52),Z3958⟩,⟨(R u71 Z742 71),Z1545,(R u57 Z2927 57),(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),Z916,(R u37 (R u7 Z1974 7) 37),Z3528⟩,⟨(R u1 Z392 1),(R u7 Z1143 7),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3825⟩,⟨Z561,(R Z1339 u122 122),(R (R Z2696 u100 100) u120 120),(R Z3992 u48 48)⟩,⟨Z788,Z1581,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4145⟩⟩,⟨⟨(R u36 Z156 36),Z958,(R Z2164 u122 122),Z3589⟩,⟨Z452,Z1187,(R Z2485 u128 128),Z3876⟩,⟨(R Z598 u92 92),(R (R Z1392 u92 92) u123 123),Z2770,(R Z4016 u63 63)⟩,⟨Z810,Z1614,(R (R Z3263 u123 123) u125 125),Z810⟩⟩,⟨⟨Z267,Z1012,Z2223,Z3656⟩,⟨Z483,Z1222,(R Z2566 u58 58),(R Z3933 u60 60)⟩,⟨Z681,Z1528,(R u56 Z2862 56),(R Z4043 u48 48)⟩,⟨Z868,(R u37 (R u1 Z1678 1) 37),Z3384,Z868⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z901,(R (R u36 Z1843 36) u52 52),Z3500⟩,⟨Z360,(R Z1102 u30 30),(R (R (R Z2351 u42 42) u45 45) u48 48),Z3780⟩,⟨Z535,(R u121 Z1280 121),Z2632,Z3963⟩,⟨(R u71 Z751 71),Z1551,(R u121 Z2943 121),(R Z4126 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),Z924,(R (R (R (R Z2060 u100 100) u102 102) u103 103) u120 120),Z3563⟩,⟨(R u65 Z415 65),(R u71 Z1158 71),Z2414,Z3830⟩,⟨(R Z570 u28 28),(R Z1362 u28 28),Z2753,Z3997⟩,⟨Z796,Z1585,Z3158,(R (R Z4150 u48 48) u60 60)⟩⟩,⟨⟨(R u36 Z161 36),Z969,(R Z2169 u122 122),Z3613⟩,⟨Z467,Z1194,(R u57 Z2490 57),Z3895⟩,⟨(R (R Z621 u5 5) u45 45),(R Z1469 u30 30),Z2797,Z4026⟩,⟨(R u1 Z823 1),(R Z1631 u28 28),Z3319,(R u1 Z823 1)⟩⟩,⟨⟨Z290,(R Z1021 u92 92),Z2255,Z3663⟩,⟨Z487,Z1235,Z2577,Z3940⟩,⟨Z699,Z1533,(R u56 Z2875 56),Z4048⟩,⟨Z875,(R Z1737 u42 42),Z3395,Z875⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z905,(R u37 Z1907 37),Z3510⟩,⟨(R u71 Z366 71),Z1119,(R u109 Z2361 109),Z3786⟩,⟨Z544,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2642 u123 123),Z3974⟩,⟨Z769,Z1556,(R u57 Z3014 57),(R Z4135 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z938,(R u121 (R u109 Z2096 109) 121),Z3569⟩,⟨(R u65 Z428 65),(R u71 Z1167 71),(R u109 Z2424 109),Z3853⟩,⟨Z576,Z1367,Z2758,Z4006⟩,⟨Z800,Z1590,(R (R Z3184 u30 30) u58 58),(R Z4155 u60 60)⟩⟩,⟨⟨Z184,(R Z993 u52 52),Z2193,Z3617⟩,⟨Z473,(R u56 Z1200 56),(R u121 Z2516 121),Z3902⟩,⟨(R u109 Z632 109),Z1476,Z2806,(R Z4031 u60 60)⟩,⟨(R u65 Z847 65),(R (R Z1654 u92 92) u128 128),Z3325,(R u65 Z847 65)⟩⟩,⟨⟨(R u71 Z320 71),Z1028,Z2262,Z3670⟩,⟨Z496,(R u57 Z1245 57),(R Z2591 u122 122),Z3945⟩,⟨Z704,Z1537,(R u56 (R Z2885 u52 52) 56),(R Z4062 u60 60)⟩,⟨Z879,(R (R (R Z1761 u97 97) u100 100) u102 102),Z3433,Z879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z909,(R u37 Z1914 37),Z3519⟩,⟨(R u71 Z370 71),Z1125,Z2368,Z3792⟩,⟨Z548,Z1319,Z2677,Z3981⟩,⟨(R Z780 u48 48),Z1565,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4140 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z948,(R u121 (R u109 Z2109 109) 121),Z3575⟩,⟨Z441,(R u71 Z1174 71),Z2472,Z3868⟩,⟨(R Z593 u92 92),(R Z1388 u92 92),(R u56 Z2766 56),Z4011⟩,⟨Z804,Z1597,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4160⟩⟩,⟨⟨Z247,Z999,(R Z2217 u123 123),Z3651⟩,⟨Z479,Z1210,Z2541,(R Z3921 u42 42)⟩,⟨Z659,(R Z1497 u125 125),(R Z2832 u63 63),Z4036⟩,⟨(R u65 Z856 65),(R (R Z1658 u92 92) u128 128),Z3338,(R u65 Z856 65)⟩⟩,⟨⟨(R u71 Z330 71),Z1051,(R u109 (R u101 Z2304 101) 109),Z3724⟩,⟨Z503,(R u121 Z1265 121),Z2607,(R Z3953 u48 48)⟩,⟨(R u7 Z714 7),Z1541,(R u57 Z2923 57),(R Z4076 u60 60)⟩,⟨Z884,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3439,Z884⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
