import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2267038 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 139650862661696) (lf 548883) (lf 548883)) (lf 127005875314855) (lf 1695943) (lf 3285391)) (node (lf 1433759) (lf 12819226791) (lf 14967070875) (lf 3506497)) (node (lf 10330573015638421454868) (lf 12416639129) (lf 23891640418) (lf 3506547)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 1657385143260282928) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 15034081376) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 14430134419) (lf 3391763)) (node (lf 7674638256168252833928) (lf 106114751783085) (lf 1135030266232520908) (lf 3391829)) (node (lf 7969822190145161576584) (lf 104466155389082) (lf 128108608413863) (lf 3473791)) (node (lf 123708011454623) (lf 581699) (lf 1728691) (lf 11274838056))) (node (node (node (lf 22541666164741) (lf 139654889193596) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 122610110881991) (lf 3309863)) (node (lf 237589) (lf 3959873587) (lf 140202699612319) (lf 3375457)) (node (lf 121506572230805) (lf 11658900736126495326236) (lf 1941613) (lf 1105987)) (node (lf 15235063971) (lf 180325813108744) (lf 8389615723) (lf 117659287601196))) (node (node (lf 95117487743109) (lf 1062946280693907620) (lf 794713) (lf 3359031)) (node (lf 47832447049751) (lf 11437512784544503578646) (lf 123710025179297) (lf 3457383)) (node (lf 6375858207) (lf 106115691405471) (lf 8523735087) (lf 92369177608216)) (node (lf 94569074278532) (lf 7315628109) (lf 69827243663423) (lf 105565599039546)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 6510223437) (lf 3449251)) (node (lf 1187857) (lf 1450033) (lf 53332555816989) (lf 3342663)) (node (lf 119307280507029) (lf 12416524441) (lf 23891640356) (lf 3187075)) (node (lf 53328528777233) (lf 4362477601) (lf 974947) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 16913129596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521160357) (lf 186923151458386) (lf 3375385)) (node (lf 14161191059) (lf 106114751766673) (lf 69825498701911) (lf 3539285)) (node (lf 10404369013426501156891) (lf 4362559517) (lf 1044962122311188646) (lf 10201653272)) (node (lf 106113677893777) (lf 1630403) (lf 8523800631) (lf 117659019165736))) (node (node (lf 1677860873) (lf 129205167022243) (lf 999917878962176198) (lf 3424553)) (node (lf 85772108734610) (lf 12282388643) (lf 9371950412022486253726) (lf 3490145)) (node (lf 990879889489084564) (lf 35738356211743) (lf 892973) (lf 1695879)) (node (lf 2751766563) (lf 12175328519692063703106) (lf 8523833435) (lf 139649520484396))) (node (node (lf 112710479093893) (lf 1062946280693858444) (lf 15101272279) (lf 3506487)) (node (lf 100615582834835) (lf 105015642742935) (lf 1013431976714698912) (lf 3285391)) (node (lf 12819112095) (lf 140200686117047) (lf 131407411994799) (lf 105563317338136)) (node (lf 30239321546787) (lf 14832738501) (lf 14093884496544902398014) (lf 123157785346106)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 6510223377) (lf 3260685)) (node (lf 5436088337) (lf 4362477613) (lf 53332555702301) (lf 3457353)) (node (lf 119307280507017) (lf 4228341787) (lf 13208400242012121219142) (lf 3416479)) (node (lf 53330676293657) (lf 106115288670369) (lf 1007699) (lf 123155772080156))) (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 186923151458324) (lf 3490073)) (node (lf 7748434236364146507923) (lf 864788446912544912) (lf 69825364418591) (lf 3473751)) (node (lf 120409073868947) (lf 3959791645) (lf 15638249640) (lf 11275395112)) (node (lf 123708011454617) (lf 13222035588) (lf 15638143161) (lf 139649252048936))) (node (node (lf 92918464454789) (lf 97318390292621) (lf 999917328870719638) (lf 3309867)) (node (lf 1237015) (lf 837769598262853778) (lf 53332690018337) (lf 3391845)) (node (lf 1302559) (lf 69823216705591) (lf 138554371817676) (lf 15033491552)) (node (lf 3020234789) (lf 1925325) (lf 1711436586065690716) (lf 13087719478))) (node (node (lf 647185) (lf 7449485359) (lf 123159866687640) (lf 3277117)) (node (lf 118209782161559) (lf 828762948696850582) (lf 843875) (lf 3457393)) (node (lf 14966579355) (lf 105015911309471) (lf 1076488969238724782) (lf 13892780056)) (node (lf 56628540137507) (lf 15906480269) (lf 17114710206) (lf 12885450816)))) (node (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 1333091880732508196) (lf 712787) (lf 3260687)) (node (lf 10805715081) (lf 3288670225) (lf 139103322218701) (lf 3260747)) (node (lf 6789122479188201341064) (lf 105015911211163) (lf 131407277777123) (lf 3359103)) (node (lf 88521357631641) (lf 106115624206496) (lf 679987) (lf 94569274638376))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 103367511432038939215151126) (lf 3522847)) (node (lf 1946361877) (lf 450611) (lf 140202833862871) (lf 3211615)) (node (lf 88521223397525) (lf 4362444829) (lf 15906726059) (lf 12214919222)) (node (lf 1335331) (lf 963883583311200390) (lf 15571026104) (lf 11543273516))) (node (node (lf 756683911430455428) (lf 130303739125901) (lf 5973401625) (lf 3424565)) (node (lf 30238650343447) (lf 1499191) (lf 12986944728738332016672) (lf 3539301)) (node (lf 2080595991) (lf 69823216672799) (lf 8523735147) (lf 16912539772)) (node (lf 303109) (lf 1925315) (lf 16980476124) (lf 123157516910646))) (node (node (lf 1433745) (lf 16040468655) (lf 14967087323) (lf 3375425)) (node (lf 7895918115861830975622) (lf 106115288719513) (lf 15504007331) (lf 3359091)) (node (lf 1318945) (lf 140200551833775) (lf 7449747505) (lf 138548666662936)) (node (lf 100616656707747) (lf 647239) (lf 3195139) (lf 117660629778496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695811) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 1827023) (lf 3326211)) (node (lf 1695903) (lf 16040452263) (lf 999920078253867162) (lf 3522881)) (node (lf 10330573011789929414664) (lf 106115288604825) (lf 195720318304292) (lf 3539315)) (node (lf 18143888220177) (lf 1581121) (lf 202317522141232) (lf 102265050841116))) (node (node (node (lf 11074117765) (lf 15435874383) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 14698569875) (lf 3211543)) (node (lf 82814444134824463330082835) (lf 106114751783081) (lf 1008927827197264028) (lf 3424597)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 131407143526567) (lf 3506559)) (node (lf 88521223381137) (lf 680003) (lf 15168323762) (lf 13087604776))) (node (node (lf 1677795333) (lf 102816082665643) (lf 122610110881943) (lf 3326247)) (node (lf 172037) (lf 3691405331) (lf 140202699579551) (lf 3408225)) (node (lf 121506572230797) (lf 1564735) (lf 893035) (lf 1597575)) (node (lf 11476983971) (lf 1477229061658427400) (lf 8389615707) (lf 123156845821996))) (node (node (lf 95118293082253) (lf 8707655931444491223180) (lf 6510288921) (lf 3408183)) (node (lf 84023517438318590189256710) (lf 11437512780695877238806) (lf 1013431976714764496) (lf 3506535)) (node (lf 86441664369572614550798358) (lf 140200686117051) (lf 69826438324327) (lf 94568200896536)) (node (lf 94569275629700) (lf 12249124504285802504204) (lf 69826438225983) (lf 13087752250)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 6510223437) (lf 3482023)) (node (lf 2214731785) (lf 3288719401) (lf 6510321741) (lf 3375433)) (node (lf 88520954929289) (lf 864792845495894168) (lf 1892455) (lf 3219847)) (node (lf 53330676293661) (lf 1441187619047604256) (lf 974931) (lf 10469629980))) (node (node (node (lf 1105927) (lf 17046683727) (lf 1105927) (lf 1105927)) (lf 128104447385737) (lf 1531274456747098132) (lf 3408153)) (node (lf 10403111059) (lf 106114751733905) (lf 53332690001951) (lf 3359063)) (node (lf 102815008792731) (lf 483373) (lf 1071984270166769830) (lf 10469212167)) (node (lf 123708011454621) (lf 1728707) (lf 7986798679) (lf 123156577386536))) (node (node (lf 2751602697) (lf 1053937981860438178) (lf 999917878962176150) (lf 3457321)) (node (lf 83572884127876) (lf 12282388627) (lf 1843297) (lf 3514795)) (node (lf 990879889489084556) (lf 69823350956087) (lf 8389501005) (lf 14362001415)) (node (lf 303139) (lf 1695949) (lf 8523833403) (lf 102266795671606))) (node (node (lf 112711552966797) (lf 1433647) (lf 123709622509721) (lf 3522871)) (node (lf 118207768879251) (lf 7010591510958326464662) (lf 1013431976446263456) (lf 3375473)) (node (lf 14966595743) (lf 140200686117039) (lf 140203773485231) (lf 10201096216)) (node (lf 30239724216359) (lf 15906480325) (lf 14093884496544365527102) (lf 126456320278586)))) (node (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 123709085556881) (lf 3162383)) (node (lf 5436219409) (lf 3288702993) (lf 139103322218715) (lf 3490121)) (node (lf 101715094446217) (lf 94905178124557991190806554) (lf 13208400242012121219110) (lf 3441021)) (node (lf 53330676293649) (lf 869299194036617376) (lf 1007667) (lf 126454307012636))) (node (node (node (lf 581639) (lf 138552827412566) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 1761367) (lf 3522841)) (node (lf 1220629) (lf 864788446912512144) (lf 105785658223678075989245982) (lf 3490135)) (node (lf 981871590655615122) (lf 532525) (lf 1925227) (lf 11543085063)) (node (lf 123708011454609) (lf 1630279) (lf 1900760) (lf 100067101294636))) (node (node (lf 92919001325701) (lf 130304007577771) (lf 1777753) (lf 3178801)) (node (lf 17044108140563) (lf 417829) (lf 53332689952801) (lf 3424613)) (node (lf 2214846487) (lf 69823216705583) (lf 130307833036972) (lf 15435874311)) (node (lf 2751766533) (lf 1794255) (lf 16980476124) (lf 12214460470))) (node (node (lf 9961593105864873607174) (lf 4228243495) (lf 1794139) (lf 3326269)) (node (lf 118209782145171) (lf 855785096552431766) (lf 876643) (lf 3482023)) (node (lf 12819095703) (lf 140200551866551) (lf 1144045712696787118) (lf 117657945423896)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 17114579134) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 14362001487) (lf 2483101701) (lf 2483101701)) (lf 1333088032240467976) (lf 745555) (lf 3293455)) (node (lf 11879456905) (lf 4362477585) (lf 123709890863261) (lf 3342667)) (node (lf 7969714099905612644488) (lf 102816351084699) (lf 128108608643239) (lf 3383707)) (node (lf 106113677910173) (lf 869299194036617376) (lf 13651140118577370775602) (lf 100066832859176))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 103367511405016791359471638) (lf 3178785)) (node (lf 1946361877) (lf 483379) (lf 140202833862815) (lf 3277151)) (node (lf 88521223397517) (lf 368669) (lf 16040943787) (lf 12483354682)) (node (lf 2617548835) (lf 1035941177349128326) (lf 15571026104) (lf 13087637548))) (node (node (lf 756688309476966532) (lf 130304007577765) (lf 6510288983) (lf 3473717)) (node (lf 47830836387863) (lf 65425170161703) (lf 12986944727638820388896) (lf 3359079)) (node (lf 6375596059) (lf 96114251527134608856825886) (lf 7449960495) (lf 17046683655)) (node (lf 95119098552483) (lf 1925339) (lf 16980476124) (lf 126456051843126))) (node (node (lf 1695889) (lf 11745452199) (lf 14832853203) (lf 3408193)) (node (lf 7896026205551422750854) (lf 12953526455) (lf 15772442787) (lf 3391859)) (node (lf 53328528793629) (lf 140200551833759) (lf 202317522370640) (lf 139648178307096)) (node (lf 127004935774371) (lf 778319) (lf 3227907) (lf 123158187999296))))) (node (node (node (node (node (lf 1106053) (lf 1695939) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 1958095) (lf 3350935)) (node (lf 1695919) (lf 16040583343) (lf 1810525) (lf 3547567)) (node (lf 10330573015638421454856) (lf 12953526441) (lf 23891558436) (lf 3252619)) (node (lf 35736342732825) (lf 4362592305) (lf 202317387923504) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 15436734566) (lf 11074183301) (lf 11074183301)) (lf 128105521160359) (lf 981902380672499858) (lf 3227927)) (node (lf 10134659219) (lf 106114751766697) (lf 1826911) (lf 3473749)) (node (lf 1269787) (lf 532539) (lf 1071984270166999238) (lf 3539327)) (node (lf 106113677893785) (lf 811075) (lf 8523800679) (lf 11274936360))) (node (node (lf 2751537157) (lf 102815948431523) (lf 119311441649815) (lf 3375401)) (node (lf 86321931657363) (lf 3959840787) (lf 8265145767599913156766) (lf 3440993)) (node (lf 88521223348365) (lf 69823350956091) (lf 1024109) (lf 1695751)) (node (lf 8338730055520019054755) (lf 180325813190664) (lf 8389615675) (lf 126455380754476))) (node (node (lf 112711552868493) (lf 1062946280693907596) (lf 729113) (lf 3424567)) (node (lf 84023517546408279781031942) (lf 11437512784544503480342) (lf 8302034753247350751392) (lf 3539303)) (node (lf 10805829787) (lf 106115691372719) (lf 69826438324271) (lf 100065759117336)) (node (lf 1368103) (lf 14832771277) (lf 14093884496544902529118) (lf 13893058618)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 794705) (lf 3514795)) (node (lf 3288473609) (lf 4362477615) (lf 8389402717) (lf 3408201)) (node (lf 101715631349911) (lf 1531963) (lf 61029808365639) (lf 3375485)) (node (lf 35736342700049) (lf 106115691389105) (lf 974899) (lf 13892812828))) (node (node (node (lf 73735) (lf 17047347326) (lf 73735) (lf 73735)) (lf 128105521225897) (lf 186922882973716) (lf 3424537)) (node (lf 12013723795) (lf 864788446912544936) (lf 69825498701855) (lf 3408215)) (node (lf 102814874558611) (lf 483357) (lf 1071983720075411622) (lf 10470088732)) (node (lf 106113677861009) (lf 1859779) (lf 7986798647) (lf 126455112319016))) (node (node (lf 2751668233) (lf 1417261) (lf 972895731106496662) (lf 3522857)) (node (lf 85771907383428) (lf 12550824099) (lf 53332690051153) (lf 3539297)) (node (lf 990878240020267148) (lf 69823350956079) (lf 139104127639725) (lf 14362402902)) (node (lf 3020234789) (lf 1679555) (lf 2072701) (lf 105565330604086))) (node (node (lf 253969) (lf 3288719399) (lf 14564384921) (lf 3359035)) (node (lf 100615985504407) (lf 855785096552530086) (lf 1013430876934635680) (lf 3408241)) (node (lf 10671579287) (lf 140200686117023) (lf 140203773452463) (lf 13087473688)) (node (lf 56628003282983) (lf 15906611405) (lf 14093884494345342271550) (lf 138550948364346)))) (node (node (node (node (lf 1597603) (lf 16913031292) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 123159329751244) (lf 3211535)) (node (lf 10805715085) (lf 35737416572945) (lf 123709890977949) (lf 3195211)) (node (lf 119307817394313) (lf 105015911276715) (lf 13208400238163494748198) (lf 3473789)) (node (lf 87045020344130017658339344) (lf 106115624272048) (lf 811091) (lf 138548935098396))) (node (node (node (lf 1122439) (lf 139652339056726) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 52232641372183) (lf 3195163)) (node (lf 1677893651) (lf 864788446778294416) (lf 123710025195735) (lf 3359067)) (node (lf 981886983952621714) (lf 532509) (lf 109412288176133265261609002) (lf 11543830572)) (node (lf 8264866511433774596240) (lf 6912925767) (lf 1900728) (lf 102266124582956))) (node (node (lf 92919001391241) (lf 95119232770189) (lf 6510288983) (lf 3375413)) (node (lf 30238247673875) (lf 303125) (lf 12986944728738600517712) (lf 3457381)) (node (lf 4228128799) (lf 69823216705567) (lf 1957999) (lf 15436144742)) (node (lf 335909) (lf 1925327) (lf 2072812) (lf 13893025846))) (node (node (lf 1187975) (lf 7449600047) (lf 6376104027) (lf 3277119)) (node (lf 118209782210711) (lf 855784546461073558) (lf 811043) (lf 3506545)) (node (lf 14966579351) (lf 140200551866543) (lf 1144045712428351662) (lf 123155503644696)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 140203706269886) (lf 12885549120)))) (node (node (node (node (lf 9463472261) (lf 14362992726) (lf 9463472261) (lf 9463472261)) (lf 1333091880732508168) (lf 679955) (lf 3326223)) (node (lf 11879587985) (lf 91880723694654925561987088) (lf 139103322218653) (lf 3457357)) (node (lf 7969822190145161576596) (lf 104466155454634) (lf 131407277777095) (lf 3408255)) (node (lf 106113677910169) (lf 106115221553312) (lf 1859795) (lf 102265856147496))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 122610110882003) (lf 3211559)) (node (lf 1677893637) (lf 417827) (lf 140202699612375) (lf 3318163)) (node (lf 121506840682651) (lf 1024045) (lf 15772442795) (lf 12885426183)) (node (lf 6644097059) (lf 180325813190726) (lf 15571026104) (lf 11543371820))) (node (node (lf 9887652997286160605188) (lf 130303739076749) (lf 53332287348761) (lf 3506485)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 123710025212121) (lf 3408231)) (node (lf 4228112407) (lf 106115691405495) (lf 8523735143) (lf 17046757502)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 2089087) (lf 138550679928886))) (node (node (lf 1302663) (lf 12819226795) (lf 14832853147) (lf 3440961)) (node (lf 1253401) (lf 101717107875993) (lf 1053968771877191842) (lf 3424627)) (node (lf 35736342749209) (lf 9371810785588751483038) (lf 202317522370608) (lf 92369446043676)) (node (lf 100617059377319) (lf 909391) (lf 3252619) (lf 126456722931776))))) (node (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 1712209) (lf 3416479)) (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 6510321755) (lf 3211591)) (node (lf 10330573015638421438472) (lf 12953526425) (lf 195720318304292) (lf 3449251)) (node (lf 53328528777241) (lf 4362592289) (lf 1007735) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 16912449615) (lf 13221798021) (lf 13221798021)) (lf 128104984289445) (lf 6241804309) (lf 3277079)) (node (lf 10403094675) (lf 97318390276241) (lf 69825498701915) (lf 3490133)) (node (lf 10404368998033204142098) (lf 4362559533) (lf 1071984270166999206) (lf 10200743943)) (node (lf 123705863938201) (lf 1614019) (lf 8523800663) (lf 13892911144))) (node (node (lf 22541666230281) (lf 129205167038635) (lf 122609976533143) (lf 3408169)) (node (lf 86321931657349) (lf 12550856883) (lf 9371954918371161129118) (lf 3473761)) (node (lf 720662262378037388) (lf 35738356211759) (lf 893005) (lf 1105999)) (node (lf 1351717) (lf 876621) (lf 8523833451) (lf 138550008840236))) (node (node (lf 95118293049477) (lf 1062944631225090188) (lf 6510288921) (lf 3473719)) (node (lf 87421443301523) (lf 105015642841255) (lf 1013431976714764448) (lf 3391851)) (node (lf 10805829783) (lf 106115691372703) (lf 140203773485287) (lf 102264782405656)) (node (lf 25841275035683) (lf 15906513101) (lf 14093884496544902529086) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 6510223377) (lf 3547567)) (node (lf 5435957257) (lf 3288703017) (lf 6510321693) (lf 3424585)) (node (lf 119307817394327) (lf 4228341803) (lf 61029808136231) (lf 3391869)) (node (lf 53328528744465) (lf 106115691389089) (lf 1007715) (lf 117658213859356))) (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 128105521160329) (lf 186923151409172) (lf 3473689)) (node (lf 14161240211) (lf 797232803100295312) (lf 69825364451415) (lf 3424599)) (node (lf 120409073885339) (lf 1024059) (lf 15638257833) (lf 11274616839)) (node (lf 123705863905425) (lf 13691822274) (lf 7986667575) (lf 138549740404776))) (node (node (lf 84122371432581) (lf 97318390292645) (lf 999917878962077846) (lf 3195179)) (node (lf 85772108734596) (lf 12550824083) (lf 53332690051105) (lf 3375461)) (node (lf 990879889489035404) (lf 69823350956063) (lf 139104127393965) (lf 15033171975)) (node (lf 24741763391493) (lf 1794253) (lf 8389615709) (lf 12214362166))) (node (node (lf 385041) (lf 4228259887) (lf 15101272217) (lf 3244349)) (node (lf 118208171548823) (lf 855785096552530070) (lf 1859683) (lf 3441009)) (node (lf 12819095707) (lf 105015911309487) (lf 1144045712696983758) (lf 10201194520)) (node (lf 56628540153895) (lf 14832738445) (lf 17114710238) (lf 139650460008506)))) (node (node (node (node (lf 873787397950718084) (lf 17046683715) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 1728595) (lf 3244303)) (node (lf 11879456909) (lf 4362477609) (lf 139103053766813) (lf 3244363)) (node (lf 119309428072601) (lf 105015911276699) (lf 13208400242012120989734) (lf 3539325)) (node (lf 87046200935750735069642768) (lf 106115624272032) (lf 811059) (lf 139648446742556))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 103367511432038939215151174) (lf 3277083)) (node (lf 172051) (lf 1466419) (lf 140202833862875) (lf 3490139)) (node (lf 1286173) (lf 1024065) (lf 16040960235) (lf 12214255623)) (node (lf 8265006124671624741008) (lf 98531217821735768159698950) (lf 1769656) (lf 105564659515436))) (node (node (lf 684626317392527492) (lf 130303739125925) (lf 729175) (lf 3391797)) (node (lf 47830433718291) (lf 169328146415636) (lf 12986944728738600517664) (lf 3506533)) (node (lf 6375612447) (lf 69823216672815) (lf 7449960551) (lf 16912449543)) (node (lf 368677) (lf 1794243) (lf 2072796) (lf 117659958689846))) (node (node (lf 1302673) (lf 12819243183) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 6715326495144419672198) (lf 106115288719529) (lf 15772475619) (lf 3539313)) (node (lf 14966841503) (lf 140200551866527) (lf 7449976913) (lf 126454038577176)) (node (lf 88859811120685952352403462) (lf 663631) (lf 140203706269886) (lf 13893107776)))) (node (node (node (node (lf 10000343173) (lf 15033172047) (lf 10000343173) (lf 10000343173)) (lf 1333091880732491784) (lf 14698602707) (lf 3358995)) (node (lf 14027202705) (lf 97318524526761) (lf 139103053652125) (lf 3375445)) (node (lf 7969822186296669536392) (lf 104466155454618) (lf 131407277777063) (lf 3441023)) (node (lf 123705863954585) (lf 1597507) (lf 1859763) (lf 105564391079976))) (node (node (node (lf 1140924421) (lf 139653412798566) (lf 1140924421) (lf 1140924421)) (lf 10994520702001000833058) (lf 119311441748119) (lf 3227943)) (node (lf 204821) (lf 417811) (lf 122610245099679) (lf 3342687)) (node (lf 86322065875085) (lf 1024029) (lf 1071986469458690218) (lf 12886007872)) (node (lf 11208532131) (lf 180325276237832) (lf 8523849851) (lf 13892943916))) (node (node (lf 86321394720901) (lf 792728653582860428) (lf 5973401625) (lf 3522869)) (node (lf 47832446984211) (lf 11437512784544503578662) (lf 123710025212065) (lf 3424615)) (node (lf 6375596055) (lf 106115691405487) (lf 7449927727) (lf 85772107743256)) (node (lf 94569275629730) (lf 1679437) (lf 69827243663455) (lf 139650191573046))) (node (node (lf 1433735) (lf 16040452267) (lf 14967070931) (lf 3473729)) (node (lf 13745439023113) (lf 12416639145) (lf 7315677221) (lf 3473779)) (node (lf 53328528793625) (lf 9371810785588483047582) (lf 1657385143260282928) (lf 94568469331996)) (node (lf 127005338443943) (lf 1712335) (lf 3260675) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p2267038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbba4e9c5030b2e0b5a37cc71b0df1274605b85fc939f091418e49cd8896167429349cb8632097a4e4c4a5089103d607a82ee938f11e42f943ef87da0fbc13249c5806e00e417a492b81660b54495812285d725e404382c7006e00e417549798fca25e24e1c2c71383091c18e49bf83aa1d824dec5370be126ee19f832f0f0526e61b185f4935326a413049b7854a0e724dac41b0cb112c625884af10f11c264ca84288c77012c0ca46138c2601ca0cac073032a184e30987090c7526ce03c8077070126c62ae87ea935f101c2aa8582935b100c1ff84ea9357034433ac03d02350d6e145829906b619d403946198dd218624d4c5410ba1269e2aa852a934b0fb425049a385722412453c47d1342051c03388a6934311f418f499f8fd21fbc25487e6933b018c0a3499b86c60e624ccc8b5010e0a841cc40e7818a039c08e499780ce077413349958b2a14124c9c0eb0895264620c842a931f1014200852a91630bbc17680ed116126364b180b0931705cc043498986ce0d9404349878556224a4c2c37906f6021a4c1c5890a05260620c843a92ff0f6c250497d881a16124bdc0d1089525e639d808692ef0344252844a92eb14ec125497383b6091412f4971848a07124b7c5bf0bd125b603181a3029d25ae13682de92d313e42d14967876a25961de84370d561a2a47cc3ab0bae175423d88f892c705240a3847b07de128244cc2f711312586226844f083e131a4afc83f0b5a1f7a4aec8350b5e1f7a4adc2a50729256642c86448d370cdc40043c98d360f22432c1d5043d195e23180bf091a041c432865692af13c447e89310a0525562a085d88b7b0c142de489585e20bbc140889492a7167429649518832115c216894f913614024a6c48d0855252e2c8842a9293036406a85fc928f07544a2c2b905ad1a860f282f08caf195c350894385ae1664215494188d216da49fc0dd0b5e0b8248ac3b50a29194e15482a1010d0a7614e865300e51b5636a85008e2b174436ac7150da918ce23389148c5b1c1c316460f8c1e18ca30ac61500e524f61da864b89e21442305c60b0c9524ee2a7890a9273080417646498e0e192249bc40d09b524d607982f08d2f1a5c1e4488991122472499c64b0de618ba498c6d10c8d24be2788500925b182c36a8508925700f410f4929817e249e231819102012496184892388da16e248fc0c1123d248628285950859247e247891d88c210c248dc307123311b42db4915830e245248bc465122b013408349138602244623785b6921f0bf4177490d817e10b21f8c1a50bb60fc40a7410b821608c234cc54f0bb5073e0e7821e8c030f243008698921701ac13446318d9618c20d7c24704cd067e0cf81ae921310341e1490781e20bc2482c5ad03de0b7a481c5010a1213c40eb81d50f8a14bc3cc490180f20aa41c0839a91ff00bc01882e291fb07bc10c48fb83de086a355c71b0d55078e163835d063d077e0ef800903c523e61f6853907b923de23e81328ceb18643748674896b12d420f844891eb03b4043410d821a13aa479c09d04f2021a478c55d095217aa477c4f10a0523b638585f891d710442c248e98a6e15cc142827f0639239e2d4834b0aba210a472c08d01160e2a471c1710902131a470c419087117b61e0808f077917ae2f685870bd5237e2c685930bd123760d281a70ff5236e38986a38e0e1a8a463c2a5118d23662d4835105c1235e466808711ab04ac1b8831e919b090c46648d3860e16da468c55d0af5233e44785848d2b1a541e448cd86de0c72303c6070d4210b2465c37506ee021a464c4b90be5231e0ed8230918b091419148c386860c7a44ec35f1139230625485e8914b0c7c1918169114922fe14f8086917b0dcc17748bb83fa0dbc17548b986660c943da48b7872e22d61b5836d010d21f624684da8db721f436d48b386ba0bba458c1fd010d22be431842c915b0cdc3bc48ab866622a619b87c6914f0b3c1668016914b09f404345d38a8212142e947158de61c52451c1f905920bc2450c1b108de048244fc3690be122761b0808691371b5437986a4913307f41b282f2912f09dc44ac169010d07fe0ff808691270a8c04348918b0a1424447c6ed0da31c44368488d883210b2445c4f10ff918d638586349113136c43ac8750d41221e18385bc8c9f1c2c3274885854a08c2369c7070da51f8e3f1873b002d220e38c86c091032154322487f82e204ca43ec71b0dd521ee08086618cc21c6c314487980e60f2430a870b0d2921de34086c98d961b2243ac7110d8521ce38c86ea8dbf1c1c36f466b8c1e19aa38cc71b0e3121c636f87070e3d21be2ae857c90db1c7c332c7070cc921ae21c88698e3e1abe38386ae90cf15042ea465f8c1e197a432c7110c55218e306865c835f06bc04346f98df2166a430c4850ba1217e03182688c3b1a24302c0730c0a187242ec1c3041d2136426842a8d4f1824389460d8c1a1a9a387c7110e1d216e36788598e361b6a42bc67910ab1c6c33045fd800601cc2fc870b0c2917ee00185fd0bf5214e28188518cb6213e37986d48d07183c341484d8cf6212e38886a08cb3000c1e485fb0e0a1a5a304c6090cb1212638886568ca7184c3848652908f0c64132484583560e621ecc3d9002d210e0f785130b2e0b7a2afc1f30abe144a255c0e109560d2421c859905c1) (ReplayFast.packedGroup 6 0x29f652985090a8e1a1253dc5470a860f24301841d016a10b253cc829002a002c00986fc8d4312942f4418381a21a82023c0470306041a47dc58511f617a253bc289073129d61a185f094e70a3c14b87b694e3062426d48c18b0a230420886148ab717e42fd86150ab61a5a537c48709ad29b61fb83fd0b0529ae1d583ad0b4529a61fb83fb09b1299e205848b09a929961d1842c82fb05f40af810088eb106c23a842a88ef106c24384a708ed188e20c841d0c4603920abc15502ae17a2531c3fd07f61792525c5cb095a292a460c5850afa102c4604a618b960d4c2b085e694bf1e9c52f46218c421c7a52fc00b002a004c35e4a2f83aa28ba52ec40d1111296e19287fe946b28d416b4a598aba16942f24a57814e032a52ac4d90af217aa529c54309e6140a528c41b090e10aa527c58309a617aa526c5590a8615f2525c3550bd1292620383f2948f020403b82b2948b21cc2be4a4388221362520c5050db21b5c32f860d147f0b5c51ec599121928ee17d8a39873a0e5c1b38652946f034417a4a358cb6182c5034a3385f616d2501c7f7140528c63fd84690ff128be232892093df002c4f7492d925a196a516c65d0cb61834427892094570d341a785fe94531b443464a278a8e1612512c5cb068a1942511c1d10a05288629b84c6830b06440c28790943f1f5400a800b00261bca4fbc297032227da50ec6ab0c51286e447857c943310942244a178502082a50ac5cb0ca1284e2e58636942319443eb4a0f816e030c32c4a0d8bca21a421b49f3851e1524448c40d1121245e243848b079123ee252840709d123062ac86848ca3169c46046378b4a15742f34313817e0b5c32d860b009a23ec05f82d70cba196c31886930c16118c504804d122e086c484817f03d61872120c00b13e5049e03986190ca218dc12081270625282e25384ad10f12826023818f020d281e026821e92a7254c22840a3883a035405149df88d2277a4fcc00b13f1281620e842a94070054009800b0de1280624584da93ff16a40f5856105be21b42f349fd8a9214224fdc40b10f127e600980150d2927de1c5867d0d1e118c026840d078927d62a0858493e7005400987e293e3013448449ef802a004c37049ed809a119c48449eb89de1be24f4c1eb03d2252230ec3f90c3a0eda4f3c2910b090ce62a0850286530ca43bf83270f050ca619483390f6927962d482de91db159c292481982da02ac07d481580c6097a408c1cb101b202c40f874f0bf9202630286be900b159c27b853e85d70a9c14f82ea8fe70d7417c83930ca603b447947d1859e270400947bb859e0b341eb47a384b2095c0144789857a0afc2fd476d82560dc41904749858e0dcc18e474380a20282396c2a105521c6e44e808702560c82388c47d026304c4385c2cd06451c1e0ea877c8e0b0ae4170470385720b7a098c3d702621c061678322826304c41eb46ff8b5e23b200bc751002d1bf63ac86fc8df71ca437d46f38e721bca378c73f0de11ba63a686e88dcf1d5437346e18e5a1b82365c75d0d951af639886bc8d2b1cd434a43dd8e920f721d4c03b07510e7e3a0839e8ae300e42b843b988020ee21ddc401077519de3a48676876f0fe41d083b687bb1d0c1ee4015802a0f72005c00b07b9004e00983dc802f203400b46fd902a005a37dc76d002d1bce3e880168de31fcc00b46e99012005a373c811002d1b863c480168d97206400b46bd8f46005a34ac7bb002d19de402801687af0f5c00b43a98752005a1cfc39f002d0eae1d58016879b0f3400b43ad875a005a301c6770c0519ce33b86728c8719dc32140738d7a01ca001c6e90005184637486108c7f1c1431f46258e0a1892342c70b0d2917e638585f882c71a140b1464d8d0a1932310c7070c411a3e383868e8c3f1c4430f45358e2214d230bc7110c2d186e365861a8d671b2c35946938d961a4a1f1c6f307c51ade37986f08d6b1bcc37046918de61a4223bc71b08ed028e38d80a28b371bfc2cd469d8e02166a31cc7030b35188637e859a8c3f1bec2cd45358dce14d223bc6b508ed186e35b847687c71a741f141638c72058a051c61f0145185e31080a280e7186c03945ff8c2e01ca001c5ff0005180e3018002935f14dc2b948a787ae229a1adc29706b522c617e88b092cf16ac4b34949805e2522480c0771201235e16388d6895716bc25548e9880a23a2476c45911d90fc624f83f091e70b1c177455f8b5a157a073c19901cd06be2a681ae919b0b1c46648bb858e22ea46cc2c111b1228618388a083ef00c40fb41f5806207d2259c3fb09650ede01983b681cb00bc07240e3805e038a42ec40511e5016601a805880af00d402b441587fe105207cc03701f103ee01b80fa81ef00dc07b457184f62172105c0390415131e2028570841300e4104420f8072083a212c403098d0ebe1d58424874f0e9c1d743b1874e0ec22b7c4050add15ce20285728aeb10142ba44fd875a13f2264c4030991131620184c487730ea41dc420d807208321ddc3a90775016e01a805a92eb09fc4ba48e38806238a2fac8b5097617d44d784e893c715744f0c4f10a25277e25c84e691db106406e84388c3318640394623800623b431145f98bf2000a4eec0510461276e2bd85850ab20a6443c49d9822602824ebc4a50bed19b638d866c912f027444b49d581e6)) (q (ReplayFast.packedGroup 6 0x179a5adc71d0da214025acc21d11020b925abc4b908d2113a5aac6370aba29125a9c6b70af926de0ea89568b9f1d9c2e789b70f3928a62808a2907792d4607f85450fd92d3e40c8148936f0c2407f89b70fd926c629789b0969b14bc2dc49b7866e0cf44dd87e10f6a06944db45cf8ece03fc3f685cf060e2cb25a0c84b085123ee14b82188beb151428445cf8ece173c48c87e68b9f2d143e580ff0fda1f9439d85af1682106422b854503aa142436786d90dae1b4c38c865f0c1a1bbc4a3833d0852173c19b89bb01661ed4242896d0fc2069c2fa88fb0fdd2d063f4845b01fe1fb420c8b40969700f40bc8118956b129455a4b498a8a2bfa5a3c16b0be52d1607f87ed0fca1cec19b89bb067a1f843da82fb14762ca60d4819b13122ca25a1c2ff06512d062a28b3f891a10a435286a3109e1c4c280858f0ba12cf62f9844305dd2cee2a285029673075410c4b378ac2156443c494d883202fc4a64b35881a2342599c52f0a552a9655283c492cf259c3614b31817e29da43ec545081a24bc43e86c90dad192e2d2855d0c952cbe0ea8508927b169c2ae893c965b0cdc3f04b2b85f62a7c1b4819b1653194c1ca487b90f61c12593c5eb10e62b9a592c4d30b052c8e2bc89fb0b8e179a1f0c67d0d8a1bbc38f838b0bd619440c081930ac215642e48879118227ec1f084d495fb19a433286b30e3e2bf2590c6490c5a041c16a821e963f113c22689610b4205dc07a486b85da0bc41a180d110d617aa58ec38b15c61602556c34d0ac20a3455685ea9637122c5338b1990ea10a2585c5c716152c5e20c8436962b0ef42888b1390b21a2a588c34d051a0e2a587c04b10c92c362ae86370bd6171c5054b0b8b9221e2584c71d0e461c8436886930d6e14141e28583038e2c1e01e828904612c16392866b0e092c0e27b85a2960317242f249fb882227ea283c5950a0d2bfe0ea88ee95fb10e42c8865095f7121c2458a0e865314bc2da40ff81fe1f8419a88b90f0617542a6832890af0e2c42b870490ef17bc2f884a50686136443b838a95f312942f74ae7881a160a194c7e50bae153c1944967909610aa449c191071503fe44980ff12ce2b9c3ce830508e216da579c36b098d259e4b3879d15cf2b9c352884f03aa219c2844ae791261f9c573899f890a175a4b3c8930fce234c20c8af308a603fc3f4852f0fd613c420685ab076a0ef44b3868b094a267c42c8ab49483144437186df0d661c7c21b88b78b222aca449c89312361d9a449caf301fe1fa43f2873b14821e7429783050fd610342788abb0f062bdc2ea85410a021b4c37788d10fde22dc45a8892819f02ec067488985ae218c48e40cf830e123c44440c98192001c0674a9d860a2bdc54e89891127066c449839495ef06a457ac2ab0739290657a87cb017e2b0c2298a4095eb02fc07f87e9128e103402684670cba1a4c1e24af38b6a0c1c1828af30ecd2bbe3158849128d240e18285b48653125c12040ff865216d419489410fce2bbc237876701fe240c2a487b495df0ca42db49038fca175c24c849315de1752194c329060e1d9c182879d05f61f2c57a865b109e197430680bf0fca17542eb8541090a12642498aa304821f9c2a6890315612bd605f894681ff03fc3f5852f15e72bac3ce4af1850a131a07fc4f10832115c07f84850a02254644d842881ff115c1da85ab083213c44a885010d9e1b5c3558693087610dc1de83c1094a101c07f84e308de1d9a194c5d70baa1f843f28499093a124c120854d06512bbe2a6824095db142436c864d140d2bae2328ae9817e2902573c41908ae10a2572c191052e013420681070c5e18b435b867d0d8a160c1c585e309b1287621c8a1d02012ad655a85ee95c71adc33f4ae1865e1f8256fc85505bd2b7648e889b0a112b2e13d8aca817b02f45608adb820e18ac56cc84b12192b5e0ec82d69583006c5604ad595a61bf44e7c2cd139d2b4e167812d063d2b461c58681159f1b24566c40d09b12abe49f8aaf0dfd2b2e0e1824a95870bec2db4abd81762af456187af0a5e20f4553883312820c145624ac985720d2c1704ac788d212e4224844f0842250446482ff02e603da553c4f108ca16ac1da8951154e1a7c35288590d2214442bb83bc958b0cd43ff48b3858e22ca561c0bb08ca29060ea8a410b2e1654560c8af05ad2afe2858530948307545204abd90722aee24781870176118c52e48f583de241428b86b50ccd02b605680fa81b70be44c482ed05de081c47a40d781b6035c2fe4aa1881a119402685451542163c2808a2907892ae6439857a8ad715ac2f84ab78d6e161255ac5550a212ace2d384a90bc90a0e294852505060822558c4690b652abe3598668955b21cc2c14aab85f62502554c837128220c2553c459111929de231848d14ee1742552c6910d492a8e22c89909543118c2a2804d091a10342e883c50d1e1c4a54fc2fb06d20e5a54ec2fb13120e5a54dc463129923ee1cb839d06860a2447d4a99867a1ed253bc7130d4610c22fac8b514ee17d254bc2a910bd2a5620e842c9527054c0af84d6858b0b1420e861e952313cc2804a8f8d2e13d42fd4a8d8e561e1c43c4a8b86a2179a544c17f01b20412543c39301ea194a542c3a308512a0e1fb83fd0af52a0620f85a294ff012408341cf8082073a4f4c2df13d20b822fac5f51331) (q (ReplayFast.packedGroup 6 0x28125f3c36306392f961af832097c7157450d4be1893a175a5efc0f708992f76124870a97b72bac3b24bd9825e052a5ebc06704d109d62f482750bc92d16425870f16892f56425894297a7090c12f4bd1825e0c7a5e7c53906392f3602f814e97970e9c0144bc9892e175a4c5c035073a0e5c13b809b1315264e25c842113252f1e30c862701c9139e25c846b09cd184e0a981eb032f184c0cb4bc5926214225e1c5a112e317bc28e84488cc30b3427c81db12e10416082866105c92f060ea84f1057216b40f782e30cc61b442824b938cd61b62564c5a915912c8e097814c945b28b44a34483825e120a572c3f716451b8e22a86e293e707444f94a8388c22e4a311c46715c911161d18622856b14bc22240a3816a028a156c2ad00f20ad21f0c4a907c1276e54189da90d7169c435455b87fa156a189c2b9062510ee2d5843a8c43169c31046a18b161a820ffc3db03fd2cde1fe8b3693f70fdc4fd4b6580622d92421c5ad10852c6e2308b1a81af00bc06b48f58b5a23d2560c0c3158112c61fd84b094170fec50542ab85ee0aaa067c465019d188e0178622951b1e2c5464895968e2252222c2ff08892536231894c81470b0c05149dd854e27725dfc2ff16992b8619b8ae088ef172423b461d80661872476c4f711d927e63df89f884831f9412043bb80760eea5dec14f0292019c09686ca88ff20b4005847e9777070c1054bb9927e19ac31c443b88ae0ed420c84f10a0a1b3c36b86ab0d26183421d83c1085a034401e80b3023d2ede5a0868c976b091c1914bb38a9a17525d8c40d07792ebe03b805501f604825d6c1d90a0911fe416801500261b2a013c061000e009c010824f04ae0c7c05083f3027a04ca0bbc17708fe1092557c4a9155d2eae1ae82c705d92ae655c85ea93bb07744ee4ba98dbe1c7c5094af383962bca5d3c54917422e9644788d083c70d740f140f5931203d40434ab7858e07f41b782ec954b2a9421448f18a822ada0f1c2c703c623c41774ba3893e176a5d0c1d70a9223ba584ca1309e21c8458486b516a92e7e1ca839705461cea506c55d14192e7624784da973710840798450973313c42824445888a16e2207c40f0326136a48ac4f112292e5e178817305d92e562df85e497271034552891c97230ebc2d146b38d661b5a57cc55515f102ee05d8aa6971f00dc5c6c03905e503e616580f8888311042f74b8b80be051a5c4c5f10bde05dc2624b47806e00e417842b184662d1c1584b8783fa0de41764b758466008411c46db8db615f2478c0ab16e90aae163835d05de0bb40fe88f10556021c0b681e296ab07944f045818a8216024b3c18b091e259a559c5bf0a8a2d522bbc455091a12a42df87130d8a1c7c2e884d50aee2aca5c2c35114292e0e44785028c43172c51282c10c412e063fc82910f811b8e20c85ab09521b8c2ae81e510d52dfe3fe82910f8923c639d83928dc715742d389e10dc61b7c068871f05de0d0c4784b7d87260a1c39d4b7b8a8a23ba4b3c96709ad1c362a285bf0e192de62d289e28e1b17442d2870c96ef101420185ee916f1234214470d8aba1c3442c89e08dc712a42ae89e10dc61b7c359871f116e10e25bac16d01f12dce25b85f296e301640904b6d823a007c0904b6b85920ea25b1c77516a32bac3d54b478466026c11b43b980760ee2562c33f158924d61658934888b08042978b330a4e11142cf82f093df1e344f74a4196321352506c3b50b4e116c2548a410b1e165450646a1882e16443508482850309f414081c485a3005416844238846029c24142d18026002c1ee82d114d52d164a585d0965b10b42ca850095e729ec20d842c958f103426a4a8f89e62a3a54cc30305560a8c4c4808701da0bca244c4891363129c26a49a98ada0dac2f841678246059c08f487d839617ea39dc1a90336021a1c0c369072e0e545a3885c83ff11e44e38af30bdd023e047808b09b103fe5b1879d01fe1fb45b58381007a2d8c3ce80ff0fda1f9439d83370fc221f43f5852f067a26ec3da8af7054a0e7411c819b03fd21f607f87ed16c61e7419b87e1067a26ec3da82a513520e745b7817910fa1fa21c0c0ff0fda0e04596465788d22b1c2d9852f0775173e3648936870303fc3f68b630f3a0e041528a9887032dc43f489a916c61e7418286570b9e2d143e580ff0fda1f9439d8395073a0d0c0bc8169070222d457b80990f0602ec08386290c56215442586d1153616642c582df03ca2db411c438186862d8c3ce85cf01fa2d143f7838100f20a044d882330472008402b49b1968a1f2c2d480ff0fda16fc5b1879d16a226c45224b7196c61e7418286570fca1cec1ca839d068606cc45a87ef01fe1fb42df8b630f3a0c1419487eb16a22d524d4cb630f3a0c142e789a90fd2117c4a087e69353118c2e7465796c61e742e780ff0fda0a2419b87e1060a26ec5b787e908c603fc3f6828916c61e7419b87e1060a26ec5b787e9091a0cf43da85cf017e1f9439d8395073a2bdc0bc819b116a041c32b80870fde18ac0e3827d0b7e1c3c4d44b6f83560e725b6cb630f3a14bc5a8892f0fd52dae1828b2c96d3161437b864d10c92d9e317869107892d960f581e90bf92d8e57585ce96c316fc2e8451590aa2164171851501a20ecc2264b5f909602fc54d4b5d88c6123426b48838bd2220c26b4a45948a) (ReplayFast.packedGroup 6 0x1a9c4a28bda900b0b341228281001e027c330872d03860ec412d85f48e1f1b4c28445f58166053c242825f038e09942a083bf8ba21c4c36985f487632f9c2c785bf063a1ec41ae87df18421b6432f8947017e1dec1838b6e8387096c0078009118a0914396866105020b345f3809f0b9a00441d8814f0166032c3f981c30b1e16fc3d887df128e214461041c384b6003c0048011048a0a0439688c5013e17341d8814f019609940e183e707320e744ec889c8387096c007800900220914140872d04be231404f85cd0762053c06587f3059a2f9c33081c704ca15040e184f9002a273c29b8343113a0efc2e1c41501410efe059803d0a5a0ecc2e183bf0f56123454143bf900a1c3c1df48058c961f621dfc68d100a15e41df46a78d4e1742402c647043d170e2e1870f0dda1c5e206857a8e1f1c3c24685d08b871eac41d87d9184616a42e0c71d0bcd0ec61f784a084b7003c39d835f139d080e05f848d08c6174438b87130cbe1a8c4a141c18502027c0e381c1001e002446282450406096c2e185410b9a0b34402831d119621ac1d881c70346053c05985c113be0cdc3fd848d15b9170600885c090d70fbc25080150a6e25da402c3b1066e20043e685bf0a121b64369865f0e26251c2e880b3090a123446e814e8b870914166874910de0ec4180890705da0ee41b789af0a590ec619b8c2e8407003c1228281013e099439683b1048a1d240e381c104ca0a240ed85cd059a170c618852d0772241c19b82028b871d242a289c30a7e0d0c2aa869b0afa16fc3768a450da2260a1d8c1db048a0a04132800f0e5a291c1d884c9848a0a04132800f0012231400a89cf100a2bb21d8c245001e0a04132872d051200240e3809f03720f7c26483b08b830ebc4b444c98a8a163c2e185c10a061b6419b865f0e7a1fd43f887cd141e251a1d8c3b10a8a142436987130dde17442c284851491027e0078009118a0a0404f8bfd099225cc3d7886b09620c1c0d2839c90df0bec5d5486b859a0914435831d001e0024462809f17fa0a04264825f038e25cc2a0817906861ebc3ff82970a121b64341838a90d70b341228323063a05bc0078009118a027c5fe8281099225cc3d7825f038206fc0e3854110de0fbc0a08015094214dc435874912ae25de2f7852d09720ee2435c7af0ffe0a5c4208977107a272429687dd06fe21ac03c80bf00b20ee43bc850908da1b3c08d8aff90aa034456449c98a5a0ee457589070ef125de5f18afe90df0b3412282810992097c0e081bf038e25cc0078009118a027c5fe85410022053c05980cb172221ae3d787dd0c9724b44a344c98012003c46282450502027c5fe8541059a096c26487af117e04ac19144e587da052a264c289048a0b340ea82b309ca086461481e50da6071437784f9107a1324437884089cb0754322864710aa1b4457f8503107a13bc2c481c503ca081438187dc85670d0c4e7409f801e091414082cd04ce09940e381bf03b60a2439685d50f5e1ffc159883d10d6132442089770fba027c1a182ed060212c6575877883db216438c864b14b20ecc4e4409f848a0a0413381c709e2027c3678504813f0a041228267038e0994144800f001223140ed87af0e5a1ffc16684c9108225dc3ee85a50aba204c3ab81c110b21c644f086370bd607b42e384a5063a235c29f88970112027c00a83df0962282c419883908d2126c2724977869630aa435c83d051209e42ba84c98e920c743ee834318550fce431894685670a04122826703b6003c132872d07e6027c1598277139d111e4bb85e887e71754140824504ce076c3d7800f001223145758779076209940e081bf059a111c1f98015139e1c2c29f8805112e05bc2aa8aed1082053c180890705e2132441981090832115c2728c2710d5111e22389ce986309e42b94447890a1754140824504ce076c3d7800f00122314575877904ca1cb414481c1037e071c1668011112e09dc159807701362e445768805064600540a0849b10721184223855515ce1bb4384c84b0da21c22223c5ef0a5a13142238bef02352e464838b90985f2bac3b44c2d95d61dea483c301120d2a1654280b70bf1293e33e86ef149e0e2a615c8fd1102268a614c2190a06079427781c4984f12a441c4c25816e180a611c8490e1e251c2e880b3090a053a140c281139d19860fd8660917f003c4b982a7117d3086132825f0a82071c2814c1f8d362dee2df86370e3a1b445bd4c1d8ffa2fc63e68bf11691255e3ff829712ad306e4a387da95671ec455987ac98330cdc3d74c17866e20f260ac5bf0c6d255e3d787dd12ae20f2609c5310b65304619b87dc981f0cdc4194c0d852e1eaa605c5bf0ca1302619b8838980330041c54c079072301619b87fa98070ae449f4c01832222b2140c245001e002446282cd00d6018c00a889d119613ec385816f11ae0dfc140828504ba14fa5f9cbf310652ffe3fd8801141a1ff25fec54f0a9a00525fdc7af17f30cdc3cf4bf7866e1ff25fac3370f992fae3d587a917d61eb2508ca110fb12fce19b87f895db09dc5764bf185722e4c4824aed8e5a0dfa101c7690ffe1e7c2a28aec838706fc0e18203102a1c6a5f7c46d07712fb62ea83ed0bad2fae50687b092ff0f444bf48c5825e1eec46249998296018c4cc4af3817e2b5c57982d697d302fc21540b5816a)))) (q (q (ReplayFast.packedGroup 6 0xca40038057064602bc172c3d500f713f42d14057848220a43878305065225a410785d5104a0894042807b07aa092c12b82530462015c49e82e4836b091412088290e1e0c141948969041e1754412822507a60214041807b07aa19dc09983230496095c129839d0462014c0da893d12822072122c24110521c3c1e585d507a6020c1ea8011001204cc19182450aa5083e120870f07a60214041820f0ae2004400482cd02660c8a4c1c7d5044a109c3fb49778a8e282a4b4c70f044721bc1ae85b504460e524abc3b5176120b62088a708f4f180c34442418e1e0cdc3fb8305048220b44108941103a1e9c2a2893d10b7216c4974241866e1fdc1978240905b16fc3d384e98a8a13a23d3c70f066e1fdc182832910490906120882c8e1f1c3c3d3493380ae08c247ec8e90fa910de1da843691d31c3c3d382010a5e263a46dc46d089d0b0e033814c84830f541e983cb05860902467c1ef13c5188e05f8622918b023c43c40f781ee112245fc5450852236c2e840f78802020c20180f68e1f231438787f7123622fa462c81d118a208411284a9081a116c20c8a41090a12342eb8828918b1c3c3fb864b117f2bac3b8489195c6160a387c3370e1d21ae1d387a28e1f20a41e983d507961c3c410833517c227ba430c603100b151c1e4470f905217542a081d50e1e0a5c377897c81ef113c21080f68c9711bc325476d81d20bc238ac1930c09095612a83228dc707745eb464b836226b210dc1d5043513a62468715125d109e15c834b13c90b9648d881c84670bfc11942c3880610144dc41c5858603541714143835612742744009859a002421381c502860f2c1ea87f7060a17542eb8553048a0a94191813d0739050e00782e50c96050c400464b801e0b943fe8be10ff60a043db8575881a2e9a272cbff0ff10716213800904520712124c497090508a62ee8be1059a13942ec8485093e192c11484fb049214fc2ba831c8c9717741c182cd0106021441288210c9607e417f86e3103a241c3b8819108c61c4605f8a5c89cb2f842a084e5104a2084385c92f081a2e92325c37f139e0ccc3df4575850a15d2272c54105020e0c272855d0c960a4449786d30dde2cd43e1464b8afa15a637686d1125d13963e28b7f106e075c448443d881a233a116c55d045a1f0c117c29109c908b62ae822d09ca28343e0422d870628345c042298502005424b85530bb1071611282810389050e11282cd001e00445f685d50bae127424b801509f609245e785370e16168c46585ef027a050c1d7843d0b6616dc116822f0b85089620284030bde20b20e2c427059a00442938bed0baa175c2a9849709f62f3c29b85a3038a17bc1d7843d0b6608942db41c5884e0b342d1801106661efc3e48bed0ad217542eb88f90aa6125c0e28537075e08a42f7843d0b6515a616685a3001e2fb45bb88cb0bae23e42da849d064607141158227027a050c2e1452786661f22272c5490a4d109e21384e50ffd109e4148281084d149e50d8ba089cb20a400782e5860a0ace57b889d173d002627c866103f614bc4c7852705ca0ca417f80090f8e0ccc3ff400989f20b3400780090b460acc5f685670bae23e4388801485670b3447482b289932e5c55b808688f711a41dc442786661f1a1d8c5090da61bbc38b42e5860a0ca2159c4f9059a176423d849f002a0924385853f0ad20c74095837e8503070408941bf82ba0402089c2b3050209140df876d117e1d2417283d1013e15bc08983b1038e097c0ea84c887630cdc1d8411386ba044a1d8cc1f0ff906fe17283d1013e003c1228281059a0ec43968be712e6099412f83ef0a82071c2b78113068622740d4814f01662014325842682270914140800f0e5a097c0df82e504ca0f9c1f7800900222df4143871b0e7602840a781130195109e3d887ad0f3616fc2d284f111de0ae436786d90da61be432f87130ba2109c4a243b185ca027c007824505020ec4430886b112e23140ed88bf04ce04ac27248c5813e0ec45fc486b92e62fe2430c3b1013e17341228281064204ac45f8bfa89930a2455943b1813e273c1a1886085cb027c0078009118a09141408015139e13ec1a182e504ca14fc3968277076213242ba874910c30cdc60e45f5910223f2264c2e5048a1c2c095825b09910ec6122800f0e1604ac14082e504ca1cb445f83b085cb0a04122800f0e1604ac45f89cf0686027c16682e50bea1e7c3968be70386097c3d887ad038e2dea2fac1d505ca273c1a1809f048a17d40e087fd183e1d245f845f5801e15041408245139e0d0c04f82cd0e5a2f9c0e1835d0bea2272402c7db16f61f7a2fac1a90a121b6432f86cf100a20fc60d85bf0be9201638c8855134630543ef42e5866e027a16ec2e50b1a0b72353c84b0da22cb210ec04d08ca0874499810283831a9c0ea86a7048a0a0440282890382097a402c2450d4e027c2a284f9059a07040e281e5178a2ce20e0c1bf03811a9e0e1866107632fe404f425b8cc2027c0e18bf9059a091427c8205038a07060e081c383860d744e741c3859a0914140800f0012027c330872d04be070c1d8825b038e09942a08011100a1a9c3cd8b6f060e25140658609029e1c4c430485194a61802353c805059a0914140800f0012027c330872d04be070c1d8825b038e09942a0801116de0c1c065814f090a) (q (ReplayFast.packedGroup 6 0x1cec3ca80b915de18ca4d0c01d0fa203f4448830b05060aac3d888410eba1f7c19f85af0f2e01ac4d082430e760e64329812b028e02cc1ff49a1803a01ac3ae875b0f621cb412f8845038e0c4c41d499980d6097c1f78955804a053a3e8c0fd11220c2c14182ab09820d8c3d144c1939e25542f987d1090212f44e384c106420c7c12182cf12d20cfc4c78999000a1ce42d786e89333007439d8998931f1e042d7878e92d31f742d788328fa300742f889cf0fa225a419f89a1131e001439c83dd0b5a159c37349a18f0227bc2d685670f25263e00e87d10be6273c4c1800b00ce091c4de872d04c9260e00e86f30b5a16bc37386e91352130c39d8653133525a63ee8a790b5a159c41e495585561ec4429884091fb22ac3ff833d0f6d23a607f8ae114b5224614182fb104a1e7c3ff8853817e0ffa412c3370f7f2bac3d7469b958a1e5419b87848b631a6c42042838bae12142d8828301fe0cac3cc81d50ced0a0e2d880fd0f7e0c2c2ea8bed0bae20941b1801d137a271c00a8282904b0aac2eb84850f621f240e686768b63007407e87bf061617545f685d70a9a16c441280ff05a20cb424b882995d61df2412c01d06c6271c4e782838026002c1ee83ab075a0a0a2d8c2ab08fe124c4124283803a17cc4e38a1f001616b42d786e707521ba414184c30b622f7a412c2ab0f621d6c41d87df0b5e20760ea83128f7f0aac17d87bf103920862eb8bed0baa2f8424989ef0a9a1dfa40ec8010fef2fb42eb85d50fee280c2a685390f6e1d24401c32b01fd1fde4e3849706e610143c247bf85560ccc19280ff0f7e1f242eb8bed0baa0dcc3a489c70a7227e23dfc2ab064a03fc3ce83730f472bac3d8479d864a03fc16389c5139e0ccc19280ff063a175c4d08bed08ba25d42f887c888bb00744e187d1001629aa155c5a9055611743df87dc88bb16a4155845d0b4e1f5c05f84690fb2162c2c387a28e8b213c2804403933e1d12155caeb0b4a1e743d682ff0556100c41e42ab803a169419b833f065e1ff43c980ff058e2d1c15544038b4a1e7422e85a7106211a441b880f1046114c2c58589121a103435286a30d22213c36283bd0a020edc2a085470a861a1c20185da8fcb0bfc2da479d968600743df8aeb0b4e1ea43d78337067e0cbc19e879f0efa1e743cc82fb058e21bc1ae8b47040e1cec54347d58a8621e23dfc45d08a6162c2c4890d0c971a9442788670a01117657585a70b52169422e87db0fae1e6c2978ab10b52117405f858b0b0e1f6432587dd0f47123454d86a30e2615142e8464b8b5211743ec84630b4a1f6c575879b0a5e162c2c485bd0f9a1d14242864a8f1b11942ce445d8b4a117457587ad0ee30bfc2db46778b1a02fc1fa858b08ca2fa2310c58b0b121ebc23285450b3b253c486445d8b4a16a42d38aeb08ba16745df8aab0f3e1dc433b849d0c411dc65758bbf0b4a16a42d3845d0b3a2aac5fd467788ca19da2cecaeb177e1eac2ce84850e8a2b0c3cf474588c6162c5f486a30d8a064449b459d95d62efc3d584630b16162448686a5109e14042a0859c8e1f118c33bc58b0b12192e48686a5109e25542804621866a1df22e7c52f0b6516762a285db0f5d15a6192879c88bb1ea44188bbf0fad101619680fe88071a1424289b088030cbc07f43ff8b1216340ea854510a60b5a1fac86305ad0f562c4854914450f4e19280fe87970c943f443c788d21274122c3350f1d090641c84691065089619a8792810b0cd43c840838b9e1a0202bc2c705e1007600e82250b4a16a447e8824803b015c410801d0fee0904414833517c21e3202bc057044a00743fb85dd048220a43878401010a020c1ea83cb080a12a4122882511d22ccc29785250faa0dfc0fd84ef0b3e0f1c3b883090b720e9c229840d083229043108485091e1f943c68ad30bb20c7433b855300a6031c3d143c7848a209447487d500ae117406e801d0fee0894122882511d21f541a5870f0802101459981e500ae260c172c4a915f9091602b8a0d0449083e17f85b880af1c3c40e805701ef0c2448c4057903a0894387840500ae03dc15a82ff104a083c4a08820841f15742a0840d020b15a42bd40f780ae15043b8881d044a00743fb88030e8a0fd43ea834b01ee114c234882103221034082855d0af62ae458e86eb0dea12b414d828d0e321b243028b0d09b60f1c48b40f78802100c07b41b5858e0c720a1c8910715041620687710802100c40e8463003a1fdc0c882250e1e101441288e9166614bc3ea81e50a4a0d2c2ce845101a20b7408286670cd2215402486910d9219e41de8acd162212b430e405784821754414401d844a1c3c1828329104a015c40e8941123620843b88463081a00741a1895b174e1efa02bc70f060a0ca441282250286192c02b4143848220a438783050652209411283ff08061dc45068821028602ec3c64057941a208200ec01d0fca08943878305065220942ae894110421034584401d803a015c3678241105217542a0870f060a0ca44978824803b0904414870f060a0ca44b4820f079617541ea82cd059e19dc2a982a512b607741188315003a097a02bc859048220a43878305065225a410783cb0baa175c24283d507fe100c12280570cee06d40a188210b6e154c22982e5054a077420b8231081a02be01e8aa480af091442c870f060a) (ReplayFast.packedGroup 6 0x197c326892b05ad2a964b683cc953f2a942d285a710612a763bd85a50eed2a1e2b384f70a5926e600680050dcd214e0068005001e1d6419b86f0903b0c943f147ed892e127c50f45878b3e08042948b750b0d1f4609784e08d730dcc16382f48cef07f404346218a8228a22c3c2cb16d513a60058013002a1ba2270c0130016005400b42b38026005400586e6855716244294225858e22f204ec337064a22443f682c70b45016e155805b0b6e089404e8621056613844a087fb106e16b41c087d889c3016c2db82ab013a18841598a47044a29c451c8369153e13842f944c18bf21ae4259409d8c42132c112805b055619dc4dc8a5b013a132c52d85b70b0e13041c08a87065e0cfc19e80ff0fa20d8c569801d072a001400782a50d2913063ff84e90ff90276155805b044a26e42db881d0702016c11282ab13722074543832f01fe0d8c1cb8395013a17c413c82af098e0f44260438186d2227c2f9838108862e3240ec81d11d20b1c1b9874905da17c413f8bba94b729c4507832f067e03fc52d83630be617c41ca839704f2066c26383db098926e63ae8801108220fc0e1833f0b5a1e5c3ef89619372258254cc92f113629123c6c5f30a3e0bcc176817501f1188602d85b50a5e19dc57586208cef17542a0858b0b121e32201c7590ffe25a41e3c381113d0ace41d883f08d22a62112c4030706016c2db85b505560cdc1128841048210cc5078ab30b39089602d8403066a0c9407f85b708a6162c2ea8bed0bae15042428be90cee1a9442782b3065221dc1e3849d0b56089243bc92f106d0ace4fc8707050215345f0849700160aca387c83b093a1e5a201c05b0b6e132c07e847110ee1c3c19b832501fe100c54382c706e62cf23cec3730f3921de02d870f0b6e114c155858b107e10344c78a9d108114c629885b48e1f016c2db85b50a5e2aac229833706660cd443b87af0f321df43878bed0baa2b8624b854d14bd21de2068191052e013443b8b210aaa1bbc5734ab3864a03fc163837305da147c2f84aab85561e8a552ca99107d2a760c88463148a1a94351884f0d8a24bc2e984da95371b0c5664a998b5620d2544c5d712d12a1e41e85ad0fb92916232890c947328e45224a718ff216ac3fe4a5b8f1e16ac3c94a4980260f740058a6a948f20dc2d5882e947316b451c4a458fb616bc4184a0f941e20ca51dc7c10b561f1251cc5ab0fad286e41785af0fb1283e2d5883c93f3075c0ea87988567004c00b401d803a0aca264c01d09910a0600e82808227007408941c1803a070212dc01d04b5262e00e898a930f00744c349e5803a2ff24efc01d15d9027e00e809e93b3007454c49c9803a2e7a168c01d05a103d600e80f4938b007454e49b9803a2ca24c4c01d163d261600e8b2a8e77007439d4961803a28ea06dc01d01b523e600e8a38801700740054013803a004a329c01d0ca50bae00e82ea8e5b0074396471b803a1c6a00ac01d00291fce00e87f291db00744c44897803a225a46bc01d1309232e00e88ca916b007445a48b1803a22c244ac01d1129229600e8960913b007447c419f803a067a220c01d11490f3600e88d6871f007444e4087803a021a02dc05b05fe0c141c783cd11fa26c45f685d713721f343db85ad06761ff43c2852f092e16cc5018567088223b24dcc5d717da0ccc19a87b30efe16b424b87c513f214bc2b388ed088216ca4d8c9b106660ffa4d8c7b30b5e1f021e6c05b060a0bfc1e688910b5a2684297859d0b16161c55885b308a626c419b89830ff526c62d684330b1616343ab88130ffe20e40c880bf017a103448686a90d4a197c307869105ae24a41de81cb01aa1e9e3d383b6935f1a8c4d6c6c5126d26865fb883c931f162c2c38983891a22fa448cbf50fb916764b4833707fd0f3600e8bed0bae17542a6859d092e0f34168459d8b3a1f4419a881d8f9a16b43fe47d18f0216b43c9459d8baa15042c585890a5e16cc229859c8c67263c19a83ff8f9a16bc3fc43cd803a17542a685410bae12142c5828117c2125c0058013143e0f741d483ad002e16b423186e717d214bc29286a50aaa1adc38b438f80b60c1415588010b620a0e19983350f921e5c2eb8bed0baa125c2a6847e80b70aac07e828311220c2c02d81c30f7e0cbc19e80ff0f660d8c2d785f30f8212e43e187330f3220743d941c38f920cf4420405b8506016c07f832f0f7d04d60a3814f08fa04d202dc01d01fa2244185828305561f441ff8363071e0e34420875d0fbe0cfc44e85ad0f2e018c41f81c300b6266418c814b028e0fb40128a9680b70f3402d812d01420f940a543ff8fa203f4448830b0506273c4d085f3094a18cc19f83ff131e1df43c084331192130c2d687910f2626a44c1800d000a1b824c1c01d08ce01343298087073202240bc8acd0d9a1b14307868f16422a244f88845851618721ffc0fd061617cc25285f10aaa273c2c5858915a60ffc00287390d7a16bc37488c9002e1034422899b0512160c37686d110a7075459d484588ce05e45668b5f0d850ffe00e806b15a617cc2f889cf13062114121873b1336194c261812b028e02cc42985af07fe1ea2422c01d00d6161c396825f04ca266442281c70a821cec2b688530b5a080c41b485390a61e6a319c01d0be61f743d7875912d216b446484c3107a20e432989a90732))) (q (ReplayFast.packedGroup 6 0xc2e005801506150e0624f800a8557031c02781a30235096e1ee845c83bf18741e141c184022762086c20113b208e204ec3e90941025e0d6819d010d016e04e81c100b60c1c488405b813a0704183805b012e04341c181df08da296c0ef8097038211b45238589133e192c4d341df91a6070602d809711e60ffc17d810d0702016c04b8ac307fd043608689071539025e12d83071232070412d858b03be14bc273845308de025c20188bd05561b5c3068429091a286a201c30706d2227c28f82f3006e0f1a04bc25b012e0c1c0e083830805139e469825a83bf096c18385b4812f096c18381c10b1617342da85b70652114c2378097117a07542c686d70c1a10a42428a88812f26a41b4889f0be6147c17982ed006e03a40848111021e03b416488f90736021c26281df012e0f3c5e583d684b7016c12d84e70b6a14bc4df858d0dae183427587790b1616dc4a08453116e1dd2275c58b0b6e114c3b344e784b6016c0e083050ec2139c3bc854505561b4c377832f01fe0d8c46485f10eea155438b44e780b60bec3b28305137e1d842c686d90dae197c30685d7128e121406089a70ebe2f843ba425b80b6070412d82fb06d216d43c685f08383016c0e084e708d211b43ba877109d61de424689a70d4a213c5a189bf0b1913ae02d810d0382139c23684530b160ca445844e780b604342db41c180b62bbc27584e708de0702273cac312b907060e0895f09cd13ae02d8aef021a16dc194846f09ce13ac2d3851c89d7162427587b08a3b16243d484eb83aa141436b860d133e269a273c83b0b4e20ba0e0c8410b4e20ca086c30705f61dc207bc4bd0bdd027604e805b021a070451c80f707ff1d942d687768383043404e805b0a5e07043b4830912460ffa185c0130df50b6e0d1808684b71d942d7877283830434297809d00b60cdc0e0825b124a1de212dc05b0b1216d455885d50bae0c242a084850eea253c4d341c18b3a26c45d98632821b0274086825b0616235c2368c12821b043412d809d0f3e0c2c46b846d05b61a6c47e88e9038214743fd88dd0972264c27584e70bde1bc41f284950ace002a28ec95f0ffd0b6e236858905b62fb42ea85d714061504242856703aa17bc28184b90dae1fec30689a688271adc45342db8b6612f420f8970821b096c04e83370616235c19a8333064a03fc08687590d3611b416d8839097223240d384eb0bde232c27384130ace125453c42db866e0c2c46b8335066604343d788910a1610cc20681d5052e163423086d90dae1a0c3268693167221941de82db03d6012c489861c821b11b42db85b317da17542eb810d0a331df45708798821b15042c4829703aa140c36986ef126227945e185ef0aaa159c28c851d0afe2a042278407021a13824f2c4b9097a26263e1854d09c124c614b897c922706041c548d791ae28e41dc8a870b3a18ce3198bed0bae1fb424b85af09d1235e1ff81e5117a0a5c0ea8b391262163245ec79b0b5e1ea2185c05b061616dc229892b00b6162c458c9bf0b1a1b5c3068767933e10a2298c0c714d5027612d809d0a621fdc02d8769066e1d9c3bc479d8a9a2794009800b0df514c65a18a71066e283c2ee8333064a28ec3ce80fe8a472d1c46b88b0813b027402d852312261da2291c09d12262b8c4898522813b016c04e8531117a26224ebc3010b6d22f629887f715c622f4298498f8aaa275a298c05b11e60c0429848f38ee616ac3bb409d80b6027447989898fee1da24afc461131d23ce04e88bd0fee2b8a45ec5230fef0c0448c409d84b602743fd87f908b61fdc4c787fe813b027412d88f3117a2b8a479c09d04b6148c45ec3011565148e02d8766813b027402d8769060216d204ec25b12be2b8c18085b9060223a434d833706e60b1c45e875905da0c7c076809d025e148c26285f6914f0a5c573409d86020b64474869b11fa02744798ad3079a043c08483af114e25b24afc05b0b6a0c043b3425b84b6257c4ae805b0ee211b44c483091699269e2c58461085126264d3898915fa16c419a8be10f2d2bf64d389890b520cdc3ee833517c21e024afc95f0b4a16a43ed49a7900216a43e64989934e1ec441d858b03aa0a5c19b840d131221024d3c5a90f3616a43ec858b03aa0cdc14b840d0fba2626230858d0dae1b4c30686ef0852174c2c2495d92ba16a42d387d68ee31dec2d4876484b7096c4c48afd08de1dc24c4c2ff134e2bf423680f11312083c58fc52f07752bf602d8b4315392aae0468a0a934f0bfc1948a9e8b1b1624282452183ca0ecc4d3425b8a4216345558ae308de2bf440085a50b4e1ff43fc80f111d21a6c47e825b034e04745b68b09818a1bc257ec5210b1a2aac571846f0b6223a434d88fd066e169c0d38281106603c408e8b6d018a1bf2577c77b0b4e1dca290c58d15561484571490792322a7a290c5b111d216942d382c713422fcc23680f1120e16ec290898895c7016c4954aab80b61634180892a8b1b2aac2db8ae308da16342d38aed85062002571c05b14912aae02d830114931da43b3c33506660c943af87630ece0a0416385d717da175424b854d149124ae45687688b1b162c2c4858d0f521fe419a8333064a07543c787c101fe0b1c5a383cd034624ac22985050db21b5c32f860d05ae10a4059848512d924ae0ea87f9052e16242c685050db2) (q (ReplayFast.packedGroup 6 0x163c3a24607866e1f742eb85d506661fb42a687b284ab04b412a81468bbf0b7c17080df16c91476033851c842f0ef41e084d3099a0e2c10b8708813b019c0a78147005211f404e459b86960d143e544038842100a135c26b010d08be2ae822e8a3f00d408f437d806e00e403e807f171e015c1be40b18162275a21cc4a908c210641ff8767052e103458d868d0d861bb452083c5155a13645268487011e0604546420b82561e320dec0f1023e047404c8894833305e433a4109894e29ba058c0b1037a082c41d883f08da20d417e880108a610e43cb81990212031c06288a30d9506661da8453033203444c086b109d71a445d844398832062c060848f045b26bc215419985fa228c1da8453033200f402986cb05960bc40f2891516260f020ccc2fd0b82228c3ae8453023213ac33b8199059607f428886cb112e13c42068231145207742a487c88453076c118829f054e021a105c20b016220dc236882f08a608a405984388453082c0588837045a11b4417845304521e440608439883224f430386dc845b11b441783b508a603444c086b10d6a24f2114c1bd041611b44178419016220dc2ef87e90b960aec278893d0d6a166a105c46d037a0bf4058820b0212228c11487fd141a1fe2114c46d08a608a4418841909520ffc3c980c7018a1b9a114ca0d08da162c479420b88da02c4272846d0162114c10588b70a3d082e105810f01da03a401b80d108da06f417e80b108a608b44188419134212a421c86ab0d5e1b0438f8a2501fe2adc0438ac7045212145e686e6845b2834236840d0aba04142a085450baa20ca105c46d0162139423681bd05fa02c4229822d05960bbc1a1881d117220c410587929173207445bc46d141a091240ec2fd05960bbc17881fd001a1704043837107a508b60de82fd114611b40588453103a22dc029822d0a3f20c428f8792916f1ba428f86e0845b0f4c0de82fd02322074451846d08a60b1c5a382ef112a0d0c44b8095045a1ba4370820b8952082a116c46d116e00a41d383eb04d208b245bc46d03ba08b240ec1bd05fa228c2ef82fd103a22e40028053116e0a7c0ee81fd0461177e17e85c1058e22ec2ef8371168e021a45ec0c7117919de2e08676917b031400b48b780a6031c2e081190cef066404345df858e243a2e0c0550346046216dc19905b514465c7867705e5139e2c785df0a25082e247818b110616441ff41bd816206f423684e4837b02c40de883b041630221d7c61f0b81082e1e982c70b9a20dc236882f076a0c043a88453066a0ccc3c887c309ce027c1e6852700c6034407481090aba051c4c0812f0d620ebc35a85a309de14420dec0b1037a082c2d84527858e015c50b82ee841726842368a0d181d06f605888b7060211b441a83d3037a149c45e836f058e1ec441f83b51056205c3ad84530226082c17880d1130213d435648b7816222dc2368bea916f02c445b88f2920f28343c948f3866a1e4c23688d7941a1e3a45ec2c7063a0bb413dc27b177522de19280ff066602c423688b7058e235422987c510620c0408988cd095210645a3820b010e0bc4068810911c225b43568485168122de058846d064a03fc1998a0d058e0c045a384530f82044c46683cd0416018c178810912da121424b849f09d206bc0e387090dda157445348b184ea135c26a8157113f02440ca486b870e135a3c6c199028d0e0624b83808ee7127c23f4771801a04b44ce80868ecf1e1c395878b09e91c5e19a877e82df125c0a44135826a05bc0a3463f891e03044c841898312290a319c4a9162d13d6368884b03aa13d2034c49f00d2053a27ac5050e12248427984f515f507de0c084d6826712a450a886911c102c605882fd065102c623680b108a604cc40087f90ff61e1425484190182123c21586a30d8a2b1a099c133037b0cd43cb4133810a0cdc22981331066147c3ca413385b2114c298832501fe0754285863302660d0c19a878f0f0e1cac3c584a908320a5c2068b2707c22c6c5568a410ab2192436984870d2e0864282863f037a07da099c301058e2d1c4e782ef063a0c7c07480ed0212044409988f714d60f3c43585da8c670cd4199877e8a631ea43be851f8952147a058c0b1107620043d885b10eba27cc3e4853107a502c605887fb18120c0419280ff058e2d1c19985310f8502c622980b10ff21e7c20c85a70ffe16fc4c145af88322d0438e45a7883212a439e87f108a6103458d81d51482121424385db0a820ec428485610d9e1b5c36986ab0d921bbc4708acd02a6276a058c0b118320c041e982c7168e14c419987988b13156448b40b187a60c041638b47066e0ccc05888330a621f02058c333066e0c041638b4708a612a405885310f721ccc3de8589052e10641a183e10c921a8c35788e101a2015c0f2821905aa10b2058c301058e139c22987c70502163405886fd00ce053c242859d009e046406888e10d56103436084d48b3b0b1c5a383cc89cf043c2734531858e0a041e6859d018a14c22cec06303460a044b68147092e127c09683af14d62c0c005458d818a031c37e458b818a031c3744589858e2b4c18f82ed063a04bc56583af160502c616380e9025a02c427589628a3f10641ff451d829e00a424f83a689d7045c273c1a31129117601e8118880704b405843ff8182259a1e1c54f04d1) (ReplayFast.packedGroup 6 0x1abe10b88f28c43118456343e1806202c431083e10f3e1f3439e87f10fea103423083c10cc61a34361871d078a1c145638a670bd6012c0a9889e8c431e7c3e6873d0fe21fd410b8521881a118425484ad078222dc34683bd05322112172c2e50e09134622a88550d561c6429043e180621e7c230873d0fe21fd456682dd87821b0a018c3350062306401880b108720b7425284a90f520f8426884cf09a61884331866710961a4435783b307791abe2248417085118863cd8ac901a2113c22583b3082e17b65db83bc87c31e6c1a584a509521ea425684a70e5e1e843d283e10cd2215433286c90cf21c7c057838b1622122c14d8569966e2c2c2f343e18f360d2c39787a10f4a0f84392871d0e461a0c36886c907162c44057829b0c0a12142ec89170a822a421f0c79b1592034422783b306961034230872f0f421e942b483bd07c21a3c24589ac8ad30a6c1c5867d0d1e17b21f0c34b166e179c585828d02850b76018877d01621e6c16e8181032611841f044f58bd617a42e48b3687c30d2c39787a10f4a10341f087230d92299c56384870825139e0f2842688272cdc55687d515710f862f585e90ac2164458d8b0a85bb00c421c80b108c21e6c1a5872f0f422b3436086cd0d86215438c86830da22b242f585e906660e2c068858f0b2217243cc856905120a6c58d82810ece2cdc35e8151000a019c1558087048630820efc0b7140902be230893680630cd437a803103be02ba10bc21707c2164c48241df8f0e1cac20981de815f00c437a87870f161cac057878f08aa1c1c35740af866e1e5407e843308c21882018c0af05ba00c21f0c55d0c6e085c438884285bb0cdc25484ad07f60b720efc4a9095a0fec1a58461078219ec331868d0d861c74564870303d6077a16ec29710261d5c45b4031815e1bd401881d5066e204c3ab882710661154357403188660a5c1a58031052e0d2c16e86790cf619fc38c86b712de29b440983c188c213d216ec29706960cdc1c58813104e060445b42178cca1c7c33386b503de139c31b40af87c21bd405783d283bf077c1e040af895212b41fd8297015e1d2c40388b6815f10e42098297095212b41fd84a50696118405786630cce215433286910cf21c7c527838b0ac2064c30e8216815f10342308409052e0d2c19982dd15920a54068844f089600ec20b88c5050229ac06380670556239c0a7811b090a02ba473c17908820e2c09e867f11e21762462c4610f72231245bc46111890f861f086f4913f121c59b4897869615742f587250e4219ac35a88e687c311841f045218e0618cc29085ea8ecf0314167812d15a60c8c12382430ece051c0a4806b092e004a434c3f907fa206c31988690bd5169e45b874a87c303f414b82b90696227c31085a7081a2c9c20c88b7112e0f840c08193155a156458d86650d46177c43c80c314a11abe20c82b906960a5c45c83e10c92182433286af167221944a384ab03d607a4560808f13a123fe167812d176a004a436c067029e051c24f849711c604ac005854d048e13dc132853f13be155418e85eb10da0a52310c34b052e1884018c02f005a00c45ac462188260d2c2d3819303021034556861d052e2c9c2ac889f11fe1c5424289170bb20e9431048f391e6268a47fc34b113e0d2c2d3840d158e06040c98aad0d821b0c30c88551096189c564891d016e038a479c55d0cca1c7c2f546f581621e0437a80b108c212a425687d30f9e1cdc14b88c589ea103434686ed078a160c1de804b0ac2157430e46f588c21bd245dc6d10bd21bde2c785048deb02c445d8891052e0d341a787d30f9e1cdc0ea88f3090a122c24385d90a82230437b86ed0dea193436886c910ca294c46248f383aa2b1c38486c29177224439c87d30f9e1cdc19981d5064a1ecc07f8281052e22e456384850bb2153c2a68a1f025e0b0c37987bb018a2b4c191814904fa1d9a45cc6c10d9a1b0c38c86830da217a42f5838b0b9215840c98a7d03021852458c1ef13c118fe0ea8947016e030c5478504852b0adc2d0897b05c1077e26784cd07160a5410a81de8587031c1614409818a10222d3c29715a110e62d38439010a1fea21cc5a708a602c421c878508da1fe4298c79f0f9a18fc06083f28873169c229843908da14c221cc5a70871225622987810f2a1e3c1a586b088730cd423684388e2b060438a443988721e3a16ec02f00620b7233ac40d13b5169e2d387fb181211b441784190f56114c3a245a788da02c42d3879f0f36114c3d4834b0d621ebc303c40d095210644cf8a408a57149429584ef03ca14045c987028b4f11b409b8453016203f430387f50e7a1fe420c84a90b4e1ffc2df848d0b5e2c6445845a78162181c23685a70ff1181e23684530c0e19d4607841909520d2c15c8337116e204c41384f50cc61ab4323871d0e0612ac3288297163621940f5804b161519d6303846d0cea225245bc02f05ca23fa44fc3fd052e2c9a44bc3a1081a259233ac34b08a619d244ac8070e96206c2298297081a13d42ea86ed13e9104e1a589a30aba104c333481d89ae227c26a478d818e2c22204c2cf01d6100a1e0c40f152618741e083bd042a10241c58b0b09a617a23b3c16906fd1d162ea85d70a8212144a88b2e82df04bc0b746b1891a16bc60546758832175c2ea84850a8216bc21486510d4a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9441980ff05ca03444558759013e163408f811d00a619dc37e8243059e04b4191409d81be02c401880e706121e5445588e90eb2102404f858d0dfa014c03381dd013a059c01481a3010e0e9c14f83eb121504460588c1081df1b4c35185070851039e19a846d112a304419b834b08da114c184875910660c9417288fd01fe034404f858d0b82039c07781190cee0a7c506823b0a5e2682077c58d022a014c37e82cf025a2632073c09f0eb2077437e82cf025a110412a40df81be114c08840df81be00c41848b4d09ca037c0188309169a1ff42ae873d0fe2039c206810509e22e9c2a185470f6e03bc3c2848f0182247c541869f0d4a1a8c42c86b70d8a157c2c18aab0c4103be0188309169a1ff4278813305721cfc39e87f10fea03bc1cf87e10de2172c1a881b90c6e1c7436882c507fd044606f803101ce0ae4058846d17de1fe4254841917fe10342978a41090a17642a0811106a21f840bb848f0f6e1e143b38661022e1bc20bbc1d7076227f42aa85e10d9e27ac2924117818e177c0878116822312a42068ab90aaa14aa070c549081a279a06fc461066a039c01880b101c200c41848b4d022205dc06f83d282ef241c3c740df8062039c058833306120d2c06f86630cd2212c364817709520b94068840e82ef17343e0817700121d9c01b839f0dd1037e1dc834b0b9a2b2421380d103ca05dc06f809f0ece12a418483c30d3e1b04207c439016622321e1c4a90d561c6431985eb076a155459989b9073e1b9a0bbc3090b9a1f0400487670b161ba4029811e82230f4c01883090b722c7c29780e706960444395878b0f0e1e4c206855d09e204142a085470bb212140bb80d10e0a199c33486650d6a1b2438f855f081e2c320bbc44d089e105c2528a4082230c242dc8b1f0a5e0ae41a5811101a21c1407783330e6605da077c3090b722c7c08880ef006e04cc2e6809f073e0eac1eb8a18873f07741e141778cca1c7c1488663109621543e282dd0c6e16443574111889a113c2d088e302ee0c7a070c3d306960c2408884a905ca034419980e1141a1e4c206852f09a21a2c34f86c1111a13641e280b3169503861a582e501c2034423684a910d2106415c85a717de173406f809f0ece139c3608117073e103458d8447159a121c0c9841289cf173404f834b05ca03442548bef10aa1aac38c84270c6617ac0f285550a1e2ccc3738117818e045a06fc34b05ca037c254886908320ae42d386af10aa139c28e46af8f72195434f86cf087a10a4242848b090e176454785410a01147625486ab0e3218cc2f583b50aaa2ccc3e2411188da1e3c37b85cd013e1d9c357858b0dd2043c088851c8def0ccc3e046af8b9a027c3b3858b022e1ba2161c12f092e0b0a33ac1bb03e914fe1c5853f09b518ee06188af087907de25681f68bbf014c28ec1dd0a3909c61c584db04e22b922cdc0c3087a218c218453f84da2b92049c1930716024c26d443d81862b5a08bc1dd00a6019c0148005022e147216ec0b71529045e08b8677074e0a7c49d429187fa0fec2f540e781621f3407387b303ae1524148843d13f9039e05887cd01ce1e040c5c18b091e247c43a80ae82670c2421080eb0b722c7c22640e7816200c418482dd0f9a1ce42e680e702660f0c37981b9001203fc2cd853e83f707ec294453f8576172c3e987cf0e6e16e4297840d0fb6157450984f1020a1c7416285430a8e1b441ffc61f175a26d21e1c30900a6031c0338167024600a40d18087053e0f0c1d3413383ba076c37940e7816200c418487cd01ce1d9c06280ff0b36172c1ff87d7142212a422a81330e4603443648439823a05e456643ff861203ac2dc8b1f11490b763e687d30f9e1cdc229846d0fae12a420c83ff0f020b7421c80ff0b960aec512871d0b5e212c30f848b090e223406180b7151d10e62e6809f0ece1bcc02980c700ce06bc01487ed0d320e9a16ec7cd08da1f5c20c845309520ffc3c081dd03b61bcc3b383d2852b0a7c5e9403180620a5460342178696085a14ac031052a20bc2e687fb0f5602c43ec834b1016207c21c82b906661f0c6068325066a1fa43c8809f0ece005c00c82dd02f20e2c42b86790cfa038442a8649161e177a16ec0670b9a027c45e8147029e2064097849f0236138401081ae852b00c43fd80b1087217343d587d906961d440ea83330f861abc41b8c0d064a0cd43f48791013e102445e801700ce19d416e817910da051c0a784a5025e127c31d84e10b3e0a5418d854d0cc6199429f86d10e3e1554282858f0bcd0b761a5838b0cf219ec16e86d10ded19d62e6809f0812005c03388bd0fb20d2c3a885a1083e18ec0bc81a30716110433d813d0da218fe2ec85410a1118ee3a88147029e04ac24f84e10a9a091c13289df0639085e10b88968a631b24223c4a908b62b1a16ec8550e32111c382403180620b743ff879f091a0f862df83bf83aa15141df42dd80620b743fc84a907c202c43e6835706b203f43cf87f908aa1cf43f887f5081a0f04298868d0d860f1431d8acc8a43121c31f42dd806202c421c82dd094a1e7c3e6873d0fe21fd4290850b0776113c0688bc085bb00c41f080b10f9a1e7c1ab83590e7a1fc43fa82dd090a122c24385d90a8219d41e086ec85bb1e7c39e87f10fea0b7431046f58cc61c7438287030bce03440f285551399) (q (ReplayFast.packedGroup 6 0x1aa435186ab0d06183c362863316220e2c4938a55095a2f1a0ccc2910322118c0cc83ff8cf61b0c1ff43c3884e0df6245840b09b50666424884b033100b6019802d023e18bc34889088333118c05f832501fe0b1c16c8151050206040e380d303320bfc1be83cd00c60a9c0d7823309fa168c20b890c846714bc10082328333118c05f8a51052202c40c88431090a122c2ec85410a9a0ac452f84ad028b04bc17240d388c602fc528829103220a5c0e981c9112619f433f86810c5a1adc36489270332121424585d90a820ac42be80d30289054619987bd0f72064423180bf0c4605443d982b910f60f0c424843905ae1c94341860f0cd6087e588838b020e0b7c046821e87870644231867b0c560f0c2074439817e118c0c8887b057203643de87330f72212442582d714a22474242848b0bb21504158806f053610441c58b1d0cf215742ac8855122e0b7c321867485632cdc2b4843909e905463cc8191064a03fc23180bf058e0bfc46a837d156e021c044840f10960e240e382b10f8a15740a887250e421a0c30786b516aa09520a8c7bd0e661ee40c8846302a2121424585d90a821332158c2ff0a5e080415844cd8aba2c342f58439851a133458e442796220e2c2b484ad14a905462158aa30b221f0431b85e702a21f12207c7bd0e661ee433d86c30e3a0ffe588838b02122954256856915ca28021c4c46305ab02fc424884b147d06660fb84450855060652882d71286164c46f848b0bce05de2568b3682cf127c24b830a82a3155415a41458c061622041c5cd00620cd419983250ebe1d8c07f809f0162020c1a1834b15a61d9437d82c713862f44005408380620cd43af83330ec60c9407f80b101060b544df81670bb2103c0c085410a9a051409c830b08c211cc0bc81d90396071c3b187270ed61dbc0bb848b03320a2414d828d04be08f40a8871d0e461b240f384ad1599079e5858879166e13cc29a4151851a0a6c14481790e4e1dac3b78b0d0eee14bc2b48151095a06dc52a80990d8208ec11a885505fe07942138764833305e41c586790cf61c6442581938d4210b20bbc17716220e2c14d81930e3a1c8c42586c903be07dc2fe419388e61a8421586a30d8a0ffa0bbc6790cf61c6442586a1085502c624f8698810705dc01883350ebe0ccc3b1832501fe020c0bc8181090a118405841818b9a027c2ec854f0a9a0c2c097814b00ce096438086fa81630e240c981810e4e1dac1e986c30dda1c740cc80b109ea2cdc592408388c2020a0bbc031064a03fc0f3846102ed079e01883350ebe0ccc3b1832501fe02cc20781670ec20a5c05b80c30e4e1dac3b7838b0cf219ec38c86d11176142428284a70a8e2a3a0bbc389032606040bc85cd066a1d7c1998763013e1c9c3b5876f0166030c05b840f02de121424f8167061623fc3b085330df6019c0a3812503ce1b0436388b908ee1adc2698a2702ed079e393876b0ede06640bb85c9094e02c420d861b0e4505de43c83c902ee180c39281e70c9a2ce20ccc40b0a8e1614077c0ef0ddd05de27a84a9116d020e018832501fe1c9c3b5876f02ee1d9415c8083128a195432e860910aa1c6430686c90cfa0b7c5288b1107160a6c52a8199095a104e245856881070ccc3b183350ebe02cc20784850105103e2ec854f0a9a0c2c097816f029a018c12c81b702d20c820bbc031064a03fc4cf817688130a5c1c5867b10921b444e941778e4e1dac0bb83d30cf61b0c38e8b11071604241ffc1f715ca136a1e9c84917a905de19a875f06661d8c05981770107059c041876082ef233416388d50b9a027c2ec81770a9e15340db830b00c62c8a041c29701060e2a1e5c0bf086109c605f8a5103222fa40fb859104e10f0e47281068747171c42a871905be179c2b181f4873f171c1a585650bce1c94341866b12d60e2a136c34b0caa197430488550e3218c433e82df020e0e2c13688e50ad10b960c8846305ca2b3c39142e588c61a84486427184e2179a13ac591085909560838b070715087e00d81fb837625220ccc1f70a7d05de3b8814f00ce1bea0b3c5cd013e127c24b88ff06161bec2a68247132d04ce1d1890d0ed5047e01789290e4d02c62e484a710d617a2018c0b1006216c2073c52f09f207ea06fc1ef11f502c601880b1100217343ae833506660c943cb87c90fde027c3b386cb01be0e7c07341178bea2412073c83b08c21ec40ea82970fbe037c00c80e70692047c08b80b71459047e3d8883b1056205c3ad83c10c8d045e4158817043e086408ac04b16c9039e0ea8297018e039c32a865b0c122154305867d0e0a087c1c580d10331039e14b883b003220ac40b875b128e02dc07386a90db207544ca85090852151c29040e78d0619ac1c587030302064c5b240df88a611b408b88350f62027620c8744806302743fd8c09013a1fec1e5809d016200c406f85cd0ea21fec19a83330f221f0c0048767073e005a06fc0b1013a1fec01883250fd21fec19a833301be1e443b387c281bf173419a8333064a1e443e187e9013e045c00b409d8062037c04e80b10f9a039c088c3090b6d039e15c87ff091a16fc39e87f501fa114c2368bef0ff212a420c86b10b5e2e5413a8ac506b2155440e86c10d561be431984ef0a1a1ff42978524813b118419a833701be02c401880e702220d2c1848795013a) (ReplayFast.packedGroup 6 0x251456b81cb0bf2180c31e8083005e19e433d885510960b7c0fa839f007d00be31e8191162200bc30a4083881a157431b81430b22171c2e4828d053621e4245822c805b02fc0c8846310f6036415c865d0c121834364867d14a209c4245826c803700c449589f7183223f442980bf058e0bfc5a189a10aba13c400d87250e42183c35a89270306144a00dc337104e1d5c409819108c602fc31b8591081e0f34153801b038e205442f82470a8215441ef8b0d099a2134588401b8c6e164c2ae82d70c12006c1468a4e8037157431b8b0d0816171c2c785eb12ee2e0c2bd40018002006c1a1834b068a1f6407f833506661e440a287c2803700c40008775066a0ccc19287c301fe006c33d86630dba18ac38e84650f2202c43a880830fb20ae456480d501b2023c0bc818d005a125c09780ab01a61762016c2810ea2202c40f84e111fe00b41ec87ab003227a2047c2b9017e2c441c58c0d053600b424b812f0d4210b405e88110d52197c4a2402d85021d4427088ff005a07741ec40838f2202c414080bf0ea20b1c1e68063011e05e405584e111fe00b41ec81dd15d21eaa00dc00100621dd4232801a805b0a043a884e111fe06bc03383d88037212c424800106661f0c19a8791064a03fc05880310eea02fc3a8880b103e020c3ec82b9128a00b439286830c1e19ac49f8ac905be20bc06a80d90376006c0bc818d086212142ec854d09c20764055841f0906203403184bf04d5006e588838b020e0a6c00d8948805b02fc425879101621d44016887b02f20f2c24285d90a9a138409780ab01a7019c12c8130805b02fc42587910162034406e882f005a12142ec854d09c204bc0c9402d90960a04215802d0b22019c2f48017094a0b3c47f8403092e108a041c00106661f0c19a8791064a03fc05880310eea02fc3a882c7079a018c04187250e421a0c30786b5011e05e405584e10a9a06bc2ec81c7016b12141e940ab892e2f62047c38b0202303406882ff05e2079410089e3106d020e19987c3066a1e443a8832501fe0f34031884b016202fc01684850bb21534270812f0d422912016c84b07a610ac0e384170b2206bc2f484e1094a0922000c02d0106064423180bf00620004392871d0e461c84307884b0d921adc08f810702660e14055407181ae1a5a000c02d070a0d3c1a580830322118c05f803100e21ab431586c30dda047c493810714d2023c515862501560e84000863301c902ae2318191011e29a4084834d069e02aa047c411011e02d426d40ab8c0a2304526880480e300b4199833506960d0c041807101561e0205ac4850bc616042ec40ab864a03fc163831f0c461df417f82ef02da02ac47b85d680e300b41a58343064a03fc0388737028a1cca038c083064a03fc016834315a600c4231884b02660d2c05f80b500e2022420880d3050202c40a286f30032019c0a881c7035e1fb450f812f063e052c2d081b702d6120a0a8c84b14a221241e982d7090a122c15b85930b2e1e242ec831d0d2e150411e80d78ab214d2069c84b08c602fc3d982c7063a0b5406984850bb22f3c56582ed05fe27e2069c19108c610ac26d84170d9a168c307853d124e2b2c51b40b5864a03fc1a18ad308c602fc4258a51069a0d3c1a580d30502035c0a286f30032072c3e9884b069a0d3c2318a2b0c2a193c53d823f0bf6079c24580b4828b02c414082c713860c7c097825a81af212c528884907a60b5c242848b056e164c2cb85d9166e0c745318541047a14d443c40d3864a03fc42580bf0b9a1ef43d98605058e0c74311879900120bfc55b824b0a6600fe48b891c805b020c0c88463017e0cd4016878b0f0e00fc392871d0e421a0c307866b0d6a2c441c58927020e0a6c1c481c705a6006c06981fb0f01034e1c582970efa0bfc5a182550f2601be0f289e2807f06443c3878b0e56118c01f867b0d860e2c084829b078500fe0c887870f161cac23180bf1092212c52880d30f020ae443d80d5128a035c037829b08220e2c33c867d0d02215431686c905be041c50484db037600fc24585fb0bf21a5c31e83a281af02fc231819110f6036406a82b90331034e0c88463017e051416c8463017e212c42487870e560604069877d16861e4c046c2750c6d00be037819108c6239408386290c5a0e8c3628917012500b60418191064a03fc0a880b108c602fc018802d005e1c9438e87230d06183c335884b0d922c441c58927020e04cc534808d07120b4c00d80d703f707ec16f40d78322118c05f8107003629a44938427090a17642a681cb143e035c09782e50fad00be04180bf08c60644016832501fe0544058802f028b0a6c1c5867d0c5a29fa017c0bf08c606440178291028900be017887b0e6d0a4623180bf0742299427586a4828b0a440c8846307fe0a440c88463017e2124425818105a6051443d80d501b206660cc86790cfa1a0442a862d0d920b7c08381bb0036180c4a4839f122e02ba0ccc463017e294414881911622104c213414588c602fc52882910322109c242848b0bb215042a682b1095a051450f402d81060c9407f815108c602fc018802d081e066438e884b133e109a172c2e5083e1294241442788c60f2a207c2c705020644044829b079a0e2c0068005168e19f417f862d14121af20ccc29105b2064423180bf03320e840008a650d3e))) (q (ReplayFast.packedGroup 6 0x1c143318849128e10f4612406d85721914323885510921c0c4a3843d03d23092001c0010996023c2a382970716075415c809100da239443286450c8e215438c88490da21c0c38285e9128e10f44ca81e9016e1be40018a8f0c4e12bc07140d78cf219f442a86490e0a26ac432408f83aa0a5c1c5808f0122163c28186cf10aa1c0c309870481230ae44ff819702ae054c582408f852e0e2c472809116d1020e04f858d034e11bc3ac83010106048c04786fd009e0f32069c46f0eb20d0c1a2834b01fe1f7418082c705da0bbc103820501da03a40cf86fd010e013c0918335018e1e5205ec12d011e0522046c337011a1ebc41e82170fba0c04412877881572f4453c408f892a126c47f408d983202341c189a10706085c448408d98320e0c4d0808f052e0c9407f82c7066e02fc232804d01560ccc3e3809f0a4e034410e810303ca18a431582ed0e32212c1a1808c81570e0c34d408f98320e0c00083370ef220f423781d5064a03fc163808f037a10ec5f9408f845e1f1c1c1869b05021632041c96d0b3901c642789fc80bb106422b8436800317741c18000805f0fac0144009884203cc2254001800200c43b487fb00121ffc2df80bf0a8a29da00dc54b166d0026017801b006200043fd80090fc20d443e6835503aa1e7c17f82bb0b960d0c3b484630e7a1fc43fa805d090a122c24385d90a82020c18780708107121c24581d903961e7c3e68463017e1cf43f8862b0e3a023c080808301a2111434f82f30df20804445408f831e133c59b85e4810718ac0ec81cb08c602fc0808445148901c60ec81cb0b96212c16e85fb151e01c202ec1d703b2072c1aa83530576172c23180bf0e7a1fc43fa891d0d3e1a9442586b700ba063c30a829d0bf2107437c84ff062211dc46040098ff61da423180090f0a061c247871080bb1b0c49b4009861a1fec1a185cd0ed2118c05f873d0fe21fd409b8ad303aa1e7c004808f0de2072c0ec81d70bb21edc2a6854f028a019c50187cd08e604bc05582b906b20d5c18f81790b42120c0b581b7011218544a486350bf20404094841d0c2e18aa023c54f140500be00080310ff600bc2478785090a006c1a18769017e011c3cf805d0fc20aec16b865b109e18fa02ec5cd0ed202fc00485d90a8224b416b8945056e1f3418e8bcf028a0bfc55b824a808f00043fd80310ed2118c574402f8002006c01887fb0ed202fc23183d30d8630bc3cf80470ed20d0c05f802f0fc20aec444402f8ed204dc05f85cd0e7a1fc41868ad300121bc400c891d0d521a9432f884f05ae251415b87890f9a19bc17f82ed068208045d087fc803700043fd803100361da402e81d50f3e020c3f085cb03960764017871d10961e7c2e581cb03b200bc38e86d1090e122c231873d0fe21fd453d82dd151e1402017c463017e1cf43f887f50bce00bc2f485590f9a133c48b887b01aa180a041c7fb00ba123c243848b05a6173439e87f10fea0c340e581d903ae0d0433786710bf6180420e85c709e615641d7405d85a61fec018876908c61cf43f887f503aa1e7c02e87e10b960cac19684270d3e1a8c42a866d0e321b145258a610bce00bc2f485590f9a129c4fd88d905be035426d81bb031e049a02ec0310ed21fec0ea879f08c6020c35186c5008e183418682d30ff6173439e87f10fea00c43b481370012023c2ec8541039607640eb87b7068202c42a6866f0ce219cc50185fb0c220174239841d0792171c279869c80bb1a8c36286a508c6102c26d83e3031e0172047c1c7093e125c02081d70f6e06bc47f80670de1020e0188769084e1fea023c785030e24da020c49f092e280a00dc00100361e7c01887690ff6010432a865d0cb6197c38c86310c1a213c04187cd057200c43b487fb017e2474247848b090a118c52880470fc227f404740478e7a1fc42e585e9008e133c53f408f8f6e1e142e687f10fea0c342ec8341016215343388a030c0204bc2e384f30d4218e2041c71908c600bc2c8890c80831e7c01887690ff6118c05f82d7128a164c3e6802f0e3a212c51e402f8ca2179c31b87f90aaa0ad43fe401b800200c43b480bf005e006c14780411469011e2f381770bd10106000828f00621da43fd8463017e165c01f86d107a6121419c85d8807f191c503402f80621da43fd873d0f9a0ae45578312803700c43b487fb08c602fc00d87e105760b5c32a865d0e3218c43498a4b14c2284c50a8a090c3a27c200dc463017e0c3400d82d70cba196c306884f14a210c42e687f10fea123c245834110a219c200dc2c70f6e118c05f873f005e0f343c28187091e006c1e9862b008d00be18687b70b9a1cfc39e87f10112006c0bc81870f0a0d04058828100c619bc055878911fe0064535401b861a1734231873d0fe200bc2478341003619ba017c2bf057a164c23180bf07a6220c31586c30e3a129c256810709b6179c020840b0ab500b633c867d10aa18b416f810703ca00f411a401b817e16643c4804115b5000600088e90002302400d834b00020d0c01683370fba0b1c41282ff16860bbc17689a101a207942ae892913c21ad4317402d806224aa00dc00118121a6c0188001125602fc19b84630322204c41389f70036224415c887b005a1c94341865f0c1e19ac10f8944805b0cdc15c80bf0322118c43d80d901aa209c3ab8813005a) (q (ReplayFast.packedGroup 6 0x150433d80b50bb100660ab8003070616c419a879717c220ec0c880bf00a200b435486830716000c0ab83830b620ccc3e480190fbe1ec417f83250fde0cd43cb8be1107602fc01686a90c1e24a40688057040220fc34f885903ca016c4f085570d461b143ae83cd0112118c0c8881710561d6c146857909b6136448b817d0c0900b65f0883b133e247200cc00302ae0e0c2d883350f2e2f8441d8463032202fc40b875b00a20ae408f802d01aa036400c838b0cf6212421e807a8033000c0ab83830b620cd43cb8be11076118c05f819100a200b440b882b0eb60a6c032400380062fb42eb8485066a0c9404680ff005e1e1c395878b0f2206142518463138e0dcc00c8780805f023419985d50bae2fb424b898908c606442eb80bf090a297200cc0af05720064361402d81ba047a00cc0bf10961b440718b2c80070cdc41288ab00060cd43ca80bf00a205dc41c819108c600b43ee811f01ba0064419402d8eb20c341638373079a035c5e889c315aa0c7c0178a78803310cc028815702ee20e42318191017e1d5c409882701fa047c06c80d5005a006403d8c0100de019203dc6790cf61a0442a884910961b2404f894514a22b340dd84c0805b01440bb88390322118c05f82b9086622ac00183350f2a0a0402d87570eb2204c41380fd15aa1bf44658089054e01ec2978065180219ec0168849038e2512032c19108c602fc028811f01aa036415c828d00ca17fc4a2843d10f905de05f875901fa195c0bb88330fba106422c80dd017a2b64331407b859e01ea0f3c41f097a112a03dc281025a10845da807a83b3125c4c4419985720aec3e5406d87aa01b451141778eb203f432b81fb1065010e024804302ed04961b982ec80a3055c028833705062102028c34300a217cc25285f10aaa11941c28387011a2fb42eb85d5090a271c2a089bd09c2135c5a986c68147075c4fe4051866e02fc02d8343070607d4028838711d20b1c3ee80a30832037450e84a50be5028e19b815700a20e0c4748343058e1f740cc8349068e0e1c15b81f5104e1d5c05f80a305ae1974318860d0d92041c5288acd00920762051c38311d223f434d833706862b5402882c70fba06641a38019070e0e140fa80bf014618b4362862f0d6e10340f340a38202041c40988270092072c4a44051866e1d641a183830d3623a419288fd17a20c7418f8ad5048e090c0958a79010e028c412802f80a204e401740a3866e1d641c1869b11d20d0c18f812b11fa0c74121808701122b54092838703ea209c3ab81570fba0d1c1a48615014607ca0fdcb43154e20f20fac46308b206620f9c7dd017e040406e81f2814700643ee88130eae02fc314862b014621240fa85f883e7022456a80190fba204c41380bf020225240f986cd0cbe07d60e5894483e7066441387570112181435f82b9159a072c25982d710c62942032c1910cba1b2430680bf02ae01920f3c583131e13620ecc809096506fe29d827f098d06f6377857e836f074410c41af8f2a126c41c419f80c2098a0ccc833119220e2032c6190d7629442598acc80a3019417f82eb0dc60f9c3a1402f80c6014417f82eb03ba00bc48540f980f20bfc5c380f90a21065e0aa81be83272bac3d4418d890221fa0a6c14d0292018c220418385021b9a0c0c00d000a1bea0bbc2df05c207cc0f8894882db2834419411583ca2de2022c0450229056e237805b0061056609683190196009440a415780b600020a9c15302ae164c17041518e3221540ad815911be0b82013c3cf004d05160618a84828711843844129858e04a2099c5ad1161009e03b8026821b0bdc0864131874a2a3a094cb470991049e1408bbc823f016c43d411b801e08a2089c2fd0a4504261f6851881cb1694467405d8b56017206bc2c711a9034e2d58914817b016c382409f80b61c0a037c18d05360e2a004c63709e22d6a001c38311d10006000808d070623a4001809f066e1d5c409882701a6002441e8b430fba01bc2c785910b8e172415c80bf08ca291431d869f0d521a9442a865f109e0b8416b850101aa072c430406f800614bc00082b9017e209c409875708ca02f42f385e90aaa129403780d701c6198c37a893f1065038e424884b15e5035e265847b0482149420c84ef177101be295847b07721a9c37a400981a6209c4098757000600042ae822f0f8e00243ee806f01ae02f42f540d78b22142c00084cb094a035c1208833077629142278aff0d3d035e15c80bf08b224fc331884b04e901be41388130eae02f431b40098aba142c05f8759104e204c3ab84cb05fe119455382411066083c55e8795022602f431b85eb094a09d41e680090d3e1bf442c806f13b902f623280bf0e4a1c7432f884b0da2291405e8b2c81a7209c409875700060d0c1a587dd05fe0b1c17681e5040220f44f186e50dba197c42586d108ca291449780bd8b322bca04fc003013e0c24456409f800600041c183370ef211bc5a6883d045e1f1c34d81130b1a069c0918053017a1bf2048c4571119023e24c869880070004001808d866a0ccc4104083809e0282001c3370f5e2bac001406d8b2e27a2001c3370f5e209c4098757011a00041c1877908de034c19a88ab0d3623a40d3809f0b1a020c3ee82b9052e000426580d7011e151c2a180030b920f240368b3910ca07a401e811b01a2) (ReplayFast.packedGroup 6 0x71c4428694808701d40078005001a065c03f83d1098e043c3f182c1007e16b406a8017081a118c3a087470d9e1b5c42a8693078a29d40214197811e1cc400780d507a201fc03e803b007200dc3ae8573114a2ccc236803f030215740078005001a035400b840d019e0414370854517461d6206ac08f0e62065c06a875d02ae1cfc1828940832f023c398874d00ea1d1c015800f02f6114c2378181031b02fc039809082f7003c01a803700ae1cfc45085bd030214bc01f80cd817e2a9a02bc00d000a00d401b80030e520c240908057034e0332047c103011e2bac394818908da05ea0c4c307030f00d40028037001a060e0908057034a03320bdc037006a22841e7807d098a1d340078005001a005c2f983630fc605ec5f6875882f7106422a848d0b8a22fa087c3630be1023e1e883cf00fe003c2b9810f0eaa023c0b2caeb0301023e3ae807d006a003c0028037001a228400b8425081a023c3a684a908b610645208485091a176c3ac410f821e1d720a4c75d00fa00ec01a800f000a00dc00688a1002e109450688db0e99043e03a81ef16f21b7436885d516921d62081cbed10a5038e007800d000a1bc4046885281ab00ec01b8b56811f00ec01c803712a501d603a808f001e0014006832b065a1a5437080b10bae2ecc24b83dc817302cc0608119034a1b82053c96515f22c52047c075065e1d6203ac73900fe01f403a8039001e001401b800d12f20b1c35c875d05ea0d740ab86f0807f02e43fe80a7007e20dc3aa808f107a060c19e833f065e1f143c987eb0292082c183865316dd023e2eb803f106e12743c9833b011e1f1205cc0b9182d00462f885f3002225d418e8321059e0632008c011059a063418f40b9807e20dc19987c502ae20fc5f6816507b6038a047c03f106e2ecc04780b8814f1ddc053883d01aa1eb400187fd060a040a080c5950201040e3aa833f065e1e4c00e87ea81ab2bac3bb40a7807e20dc053808d0ff902e60e785d6814f1ddc0538aeb0f59029e3bb8465017e00fc4118753060a2aa405387db00e6267c55140a7807e0c1441b89410eaa27140f18793065a1faa036c5310e4500fe01f877700da268441e8183014e0cfc3c981a5065e1fac19e87c50292051c23e84cb04160a0409686e7134a1d543298149014e132c13282690942090c01083e50142021a036c03f0eee029c2ea8bed017201b43fe82b3066a125c3c940b9860e07ec21985d517da02e441f81fb0952029c24285b708a610642068a408173029c26581ff171214dc159406d8ffa2684199854d0f8901361ae81b4807f02e43c9803f014e1214407875308c6000c05f87fd060a0bec3d687db00da20f410b804d0626074c21886a90d4a183c348810301aa0722036c03f00061ff417d87db05720c143d680bf08c602e43c980a7090a208c407817b0f8a17540e68541128a0f4c32e865b0cc618ac323859b00f618344278a0900da077c0cb8b64817300fc053848510461d4c19f833b066a02e40c3883d0f8a1ff42ea830505f615041f6854d0f5a1f6c15981d5128e0ae4239865d0cb61834364884f08c6077c1be859b0262140a01fc03f00061ff201fc03f15761e4a01fc10f107a029c242875508c602fc0bd87c506561fac00e87ad051e07341e9803e82f7029c24f849702cb2ecc159410f814e1d542e689a1067e0cbc19e87930fd61f14114813d0235029e2eb883d021e1ddc23080a70eaa268419f832f067a1e4c3f587c5043e0a040a4819f029e05940bc81a90e76194c1c78243040e0e542a08305041a0a1c29b856f0be612945ae80bf091a2d14361414985021d5410740f9810203e2087c10f042504fe437835d058e09ec18e410f814e043c1838755067e0cbc19e87930fd61f140d2896d02920e3c09586530725043e5fb82128197077414a406f881a122422384a9092213640c4817b166e01bc2c140c9812e043c44c40a7842608743bb80030ffa03243aa832f067a1fac3e280a7033e018c033838f15a6032a053c0c90272029c095813f0196194c01289cb073104e609c811a84530e741cb82a9071d087e17d8960842f0cf43e280030ffa118c41187550ea6253410b8073107e26143ed421d8bae20f40c1c32f067a0cfc3f587c50f2603140638182839307243d389ec842f15dc351894c8427175c41e420f80c6019c1c78ad30dcd081e39d811b048604ec132420581f60aaa0fdc9191061073e24982b2815f02bc4fe406d851e073c03641f5873a0e5c1b38986833f046c0a541018a8a140206ec8e911fa0a043c68281029e0524033812d0de1022e02d841f089212d425e803080e7037405f82b900b61a7c35488550d56197c3078c0305c6260416b81030202065c139808b00e60ed4320819e83e7016c15d85cb0df103ae21080eb089906ee1ce8395035a0e3a0dbcb6d16e1011e02387b6833f084c33a41918b962a2a0c2c5550761011e2a6804682fb1b542e8417785320a2c43c40e381c62bc45b9411f848e1cb4132411b8e76090c5f240e3896e17ba06bc157016b000c3bd40af9136024203dc28f036d01be2f285eb04de2c2a032c1f90235015e01b851e80a30dcc1ae884102ae1ffa017c15f0179008e0128023028d00b616589d4803307740cf400382ae000c19a8797070616c405f805117c220ec0c884630032075414b84090716)))) (q (q (ReplayFast.packedGroup 6 0xd7c1ca42358112051c08f87d084470da41cd41ad854e0a7c01a410b812e07f408588988203040421740cb867e1e4200dc01b0f220cfc038401b811206b43fd82a5026e04d43f480cb060a006c1c940cb81120a040be811b025a04ec065801684030c141ce4135865e01c2003c007018e019c09a41ad866e01c2074c2fd01d208920afc2cb0ed905660958034815306b406d408980e20cf43e1401b8f2200dc0d4836106be0a0403181590036051c3b88319002e20541f780210b85006e0ac84850f220a040388363107600dc044835d0fb20d0c2e688bd0eea25fc00d8a9707da154200dc2b9016601c42df85a910161d3c0e3802505ae005c32a865d0c12029405488550e32183438982e1127e25bc2f385d102be20bc252801b0896114c23a41598f2200dc03182810352053c0cf88bd02b107ce04380e304a204ac0cf41d183a227f20ecc2f70445021601b831e80e320e403881f3010a1f0c05885d703b217520f9c33300e320e43fd81f31076080418385b71232114c4178419046a1f0c4cf8070846b2ecc2eb8bed09c2074c11a4201840220e20f9c7fb03e608063ba80bf0ff611945a882330bae121421886a5109e219c10041f38bae121403887c3060e07d407f8919105e106422b84290d3e07cc278823584661d143d54071860e2464417841903ae115c21480710d4908ce18281ce826307bc482888111f5030e16e80c3026107d611481bb033a038a002c00503e9032600280c88273001409c4229800a08a210fc005043d081e0028206833f00140cf411f800a047a08dc005023508be00282da837700140dd414d800a05320e0c005038108b60028aa4812f001404b421d800a0f1a086c00502190076002801c83cf00144c34197800a272207ac00501e9061e00289c482fb001439d40db800a036a081c00511f103de00287ba81c7001432940d5800a0eb205cc00507ad02de00283d8814f00141d54087800a1cb203ec0050e3501d600287f280af00144764045800a232a021c005116900ee002885c807300141e64037800a0e3a01ac005010d00ae1838940801f00141f283ed00ce04ac09e8653133209a442382430636009c043400d891a151406a85910b2a05f2002c00d000a003c01580370df6000c37883050b6e003c006800500ae005c20680350072157401d81048073003c0068005007200ee2a085450baa1bf201cc00f000a0034365803900ae005c2068105006900e60078005001a015c01b84710df6000c378801708ce103401a84f100ea16b4021855501ee043c1ee80ff058217c41a18039125e28a4367850f15bd00e6007800d000a15142a486fd17661a5201bc00f000a003402b8017081a00d427880750b5a00dc229846d0dd228341da8419014e1b2a01bc111005500d6015800f000a00340c4807d0de2065c018c0030df500ae0068005001e038c37d8035060e1bc435e80310dd2003c002800d00ae005c23080750e821d1c14b802b0cc61ab432384ab02062ce443280b7008900ae002800d001e015c00b87410e8e00ac1e0403180b6015c0188043007600e401b846d03ce16cc1ee8abf03c500d6007800d000a038c37d80350172246437440b9801e003400286f10832003c002800d00ae005c23086bd066e1d1437e4035801e001400680e30df61af40078005001a061c23686e900ea00d40078005006e003405c810387e60242071c00f001a001410e4057801e0034002805708de1bec23486e90832114c03a8747005601cc5224057801e001400680e30206015c37841038206038e007800d000a00dc01a80e311421bec10ecaeb0d7904fe285813e837f142c0df42178a16288201fc5cf007d084e49c803e841f2d3401f420d846600fa073c0e7007d07060e0803e8403142c43b41ff8b0e00fa0fdc50b153d078e543803e821b043401f41e18cc200fa0efc9a9007d074e28581fe839f0ca401f41cd968600fa06dc0db007d07262b6803e836b159c01f418d840200fa0c4c52f007d060e28585708303142c263417b8a5a00fa0b2c529007d052628d803e811f13dc01f407f8a160eea021c07f00ea1d1c015800f0086114c2378469030206343a6404380fe010c1f383ed001e0014006808f0de213b403f800f000a00340018729034e0cd4370408f80fe023c3988103860a25040bd874c811f01fc0078037006a22840b2407f80fe003c002800d002e010c1f6808f0bae1d62047c54101aa1644598407f801e001400680170e5201fc3988103011e11b43a68419008615040078005001a03543ac854f0e6a074405789fd01661b5c1f8860d123e1b8206ac461167d023e3948005001a040c1838035006e060a03fc3d1079e01fc01d8039011e0524047830907a20f3c03f8189065211b42638b88811f003c002800d06120f441e7807f0de2065c0ab852f036a1b2a021c3d1079e01fc0078005001a023c39880d500861bc40ab86cb00061ca418481970a5e06d626385b708da2e220cbc3090b6901f601c8035060a08e41528237001e00140f0404381aa0f3c03e8043098a1d340478731060a003c002800d002e0f4403f81970652131c2f7419780fe00ec01c875d0ae628340cb41498ae605240cbcb330ea9010e0478731060a0ca4021872908da0622021c08f0e620c14007800d000a00e401a803f09e2010c49785050a92) (q (ReplayFast.packedGroup 6 0x73208dc11b060a04960778aeb0f31047e57580ee823704b408f40ef82720524230876302361e640be8125027217542a08a7313f203bc4be417d8ec6049448d87c108320c1c2db845302361d143cc415f8bae17541f6827c8293267c092413d842e175209cc76300e204942db8307025b1edc2eb80890e2d049e43389b6802f07bc2a285bf01ca1c3442c86df090a1bac38f8016824b1d8c09280711152234c3db4125801a1f1a08fc8ab0f6d046e18481cf09e20c2448c85b70f82114c038800d076a106420687c70bda044e2e98a2881db073c11983090f6e000c3b140e9846a0e6a064c65d0cb618344278b2c810f00140ad40658fee00143fc833301920bf400287f9064a1f9c11280ed00ca03a437482c702260dcc3e089c305d601840ee824504d2162c5e8822d07da13a2032c0c9000a1fe417e82c903f2049403287e7064e1f02032c0c905fa057c0438113172e277403286e881c303844478ba081b701c44eb40c9800a1fe40ab8834810f014c02a86e90592044a002c2fd000a03c444c811f012e021a002c11b01da049c06480db03ce088c0fd845301a200140e3812d076a26043598b98825b049c0388005038e036c27885050dae183448f81870f1d049e17e85b682370bf444c8097023e048408f811b00e1047e00282fd0442015402b82f28237226404b82fd0232001444c80970236088c1138a3282370bf445980ff1146036c08d832d0215046e14d8a0d0b15042e46b8796810f11b40904005800a021c08540fb88f208fa06dc1c1041a070417e80fb00aa08ac0ff80da821b030405740fb8312043204cc0c515a601141ba837703461dc204ac6ff091a1de2043c2a3012d01be03781951599021617b8005052206840f38394804310641da85ec80371734197833f03861fbc00d8796803f08a415281d912b600dc04a809904be08c411d889d062a060c0a485a280370a0400f83d107b6091c47f801b0d96019c08f80870a9a009401080850236049c3bd824f060e03ea093c281003e0f441ed88ff0d96091c033808703ba1e8a08dc13d02350216140801f07a20f6c47f86cb048e019c04381dd0f62047c2a68841004a049c0d2802315421dea00fc23903e605f409c801f08fe04bc0cf806300ce03dc042401f850201ac0a5812d02561b2c0128999003e09a412183e7014200d20bec23903e60a0409381a50236008c103813b0ef604b4097817d0d9611fc0ee854f0f622a84420423984720fb423f829d051908e6155811b053a21041408239152e00dc14f8321054a09443d8814705361dec158847f154208f2158ca97006e0a7c15287b11542044211cc2ab023612140e38239006e0d7403187df028e02cc4a2865d0c1a0ac423f891d02210ac6242891d04790aae09782ab08fd08e611c820707310aae140812d001e1b2a14fc28104d2019c56986ca8407118c24680bf0406164c1fa894a84370ae410d89ab05c50a7624b87728537031c06286ca843300ac22440178aba29642bd84a5080e005a069c1ef04322564069429991a221cc509429180ae06cc002427d8aa60f6c129416984d2098404a816904f90a361e783db0aa10a2e11b85d6846b06840d9803481f704640918235072e0d7407d4287805616ca13ec27d00690a0e09a85f284ff08a41ca81b3006d09ee18380c380e216da000c001018501be000806e80e700040394177800205da13ac0010cb109ce0008714832b00040ca427180022bca137c001122d09b6000887884d70004342426580021812131c00106b509764eb85b7060e1f3212dc69f0d4a1c643488a1504b32984525840d077a0f14025861c84af00ac2db4155826a17ba0a9c15502a5095600083c082a316a40a8410b8606042a07cc37901f1088e17d8222832316a40c8400585ee0012129c4cb0945093e26584a08497132c20a42498996109211fc4cb0989005e2718016836706cc00b41a18342005a11ec495002d08de2498016836306c400b423588d6005a0d5c4df002d069e25d8016826b12e400b41118936005a065c499002d02360d380168113127400b407d89ba005a038c46f002d00ae2348016804706ac00b401b810201dc03e400180021e9400d8aeb0edd006e1fd83f907ee016c01185b71232114c00d4023860e1fd40118337104d008e18387f500021e941fe802b07f20fdc1de8461004500ae34786ef114e008e04680168037206c20c8964800300040c485b506121dbc18280030fe9000600d800108ca1dba000c01b08a6000408887a48003008c00d8457103600ac00040238036118400b401b80b60ff41fc83f709e22c52000c3fd07f2016c3fa8001000620ac3b787f70fa60ae40f788f50a2e0d0c42c88c90dd6229c00bc071180a01c406581350fd208dc41d808906c6273c00d8ad3002e019c011817d010e090c11a8a97006a04ac0a388bd16c508d609a87e9011208dc41d8363139e2b4c00b80670046021c0be82531335021e043825e82fb066c0be80e317a5008e09a87e9046e20ec0448363139e2b4c00b838300361eac011823d11ba2bac3ba40238112009411c8067040e053c011800f046908e61278086846f01c406581350fd2055c3fd8089047208da11ec089026a1fa414080710b9a095c12e8321025a04bc00b89a512a908e60ab87fb060e1dd400d8b50846f08a40cd817d01c6) (ReplayFast.packedGroup 6 0x1e7a06bc5bf02ae0c24183879f067e004404680dd090a0efa056c33d015903360468010816b234c3ff40af928e02cc091898b023902b6001815704f61ffa052c43302da27cc04a87ae810f01540528bae803f011c2ea401b90320c8c19081730159000e001877b003e01c400d88410b6e0c1c576401f8036000c3bd8841003e2bb2042c29703d60d1c04f88811671007e1838919106a103420c85b708a6175c24280210e8a073c3d84003810a0ae405f80030022007c231801b108217542eb8541053a07040eb80c905ad007e001801b10821c3c2eb40038006200405f801f0cba196c427860d010d02a618280a8810f000c05f801b108228bc3d8880110ce24bc119401f810a0cec4a3894500360cb43d881c710821fbc182801e810b049405787b10fbe0bfc2db8085010e1dea042c7df015e1ec417f81cf01fa035c0428800815f02bc05a80af070603343ef40af815e00443ef8121024b006c4204121900205a42eb89f3011102be05787de821f116c4ab40af818202bc40080d7019b056c4eb40af83aa30b448d805d015e20d2011c023002102760718398812f0d8c1cb405d85f2057c04b836503a60e52008c05d0f2a03342db845300221df4575875f123202743c7405d8b9a1a6c02e80cd048503a6226844f083e054412440cd80ba0c1c3c280110efa0a5c3c3872b019a03a4433897d04aa1bb2074c05d060e1a6a066c05d060e1a6c02e83070f0a17342eb85d5046e057419981c080bb1d7c414801180220c24182875f00061e12008c1cf00221e1402e80030ebe103400684610f2a2464092405d80221e1400180c30ebd00460e780cd0f060044054805d0a9224bc3678859127a04b2054c1af047d017600880cd0f061e5c1b180e902420a0c08782790f1e08fc2a4805c802303343c1800d0f2a08cc433870b00221e5a03ac075058e02a2121c33d03ea26ea0b3c7790eae1f7400a88328273000c3bc404381961de2018c72f0f521d8402187ae802b117c20c813880270054009800b006100760b3801c8133026400e423f84fe007200fc01f003900e601c801c83eb07d400e41ad835a0072003c007003908ee4e0801c83c3078400e423997660072114c2290039003e007801c8033006400e4235852a00720a6c14d003908b65da801c816302c400e422b85860072113c24d115508963b8801c844723fc00e4221849a23f210fc22d003908764cc801c841b0a0400e4027804e0072103c9dd003907fe12682ac83f72b5400e40e381c6007203ac075003907e64b9801c83e709344ba41df92da00720eec9010039076e463801c80c7018c00e406180c200720ecc2510039074e150801c8387091c00e41c18a9a00720dbc24d0aa5019e033801c835f0a9400e419f849a0aba0cec267003901ae035801c832f153c00e419584c200720c5c2690039061e0ee801c8303076c00e417f854e00720b0c2a9003904860ef80e882070a140c040fb97522de207cc243003900be0b0802e81c3097c00e40658f9a01943cf401b8b9a006c2d840a582420294091408194920bec2db8081137e114c3b088670196103417d850913e61b5c00e86c9043e040c3af81791739020617f817f0ef6073c040837901c204f42f740e182fe1dec040837b0196038407d85d681c30bfc3bd81cf043a1da425e80cb01c2062c00e875f01621e742ea408185fe05fc3bd81cf0b6e17c42f9813d00f2020407c84430a2105fe06581570ed208cc0bec55d081a219c082417580ae0e5202ec4f100b9032e2eb808901961d7c5d9833b00390176497805d0d9d032e11b80cb061505c629b85d482df08f40ae4167811a23a406e8281047a044447f86f081cf059c3af40d18b5a145204ac40d08660ee407384a908b60c140b789690fba10645208485091e1e5404a884b012202cc0b881a5169e03420b8c0bf0ef103460d2845b0b82046401e8053078a1bf43458719170a03fc01b8ad2812b123c3ca845b0d5a1a344708095078a03440d2858d08b905be2da80050ef2061c55e879482d3087c00e415d82ba032c0d7415d94f202244f740e981d205742f94163808a17da0afc103003901762d583b50d56216455a805c82bb069c0f3415180ee06740ba81b682930dd418e413386ea17c42aa81c90db604ca008c36312b60042085c397073a26cc0b9827700690336182832f0f2a08cc08587970b6e03342ea85d717da057c2a681d313dd04963c78113876a13c40898020819b01c4015875f019a1e3a085c32f0f2a08cc15d83050b96042c092812d84ae1e3a092c4f100b624f436e84190c3d042e119855d0bba016c182810b081a24645d3875f003a119c05f8105054a256c2a0839d0686176c0b485e7090a071c1e9871c810b0bdc10e81870f2e0214278864b123d047e2538b008237121c2144115852623aa06cc17f06b2036207bc48102e208fa06cc0d902a212b40b140ef82de031c07b40ed82ba098a039c213022a0bb2021c46300e6253200ec01d0f8e0034076401d81de007400187b6803b03b408d877f024a0c14119801d032e2bdc3da834300861f2420688670531046e09b815f01db046c07681248237047c3e385d50a82046c01587c108322a64077411b823616da08fc11b0b6e00ac3e0841908a603bc3998545023e1e6409687b3027301cc522412d80561f0420c80ef1532))) (q (ReplayFast.packedGroup 6 0x460a580108113022400840b182220042056c23d002102ae0cd801080c7018c008406780ce0042052c141002102860638010813306a40084097834a0042049c0c5002102160958010810704ec00840038bde000a03cc5f3000501de0d3800280d706d4001406986da000a02fc36b000501561bc8002809f0dec0014045897a000a020c4c3000500e61b1800280530da4001402786e6000a00ec005027d006606e869a8027106c08d400f82fe0062005c3090185001e0058007066a004419985d50382065c5e480128017001c1998239015a0ccc19283350022001c07f809900160834007838101aa029c2d1400f8bae001e19a8011066e0ccc1c188e90106007401c87dd004e003c014800b000e011402f8159063d00a6106858d00c601540ef81a302fe051c050812f07ca29e2013c00b041a16341a1834b118602ac001812b00d6017c18e81fb045e00d40a7804f004d003e19b838311d20cd4008808300160ccc106858d001e077c0a6812b006a017c003400f98320cdc14b8333066a0e0c4748083003a00e43ee82b90022002c106858d0eae121400781570006017c04c822f0dfa019c1058147006a04bc0278a7907d200a40e38085022e11840a1840d0cf6198c34686c300d202f41de84d50d1210d41db40398022055c106858d00ee1bf4033800b000600e410f874906e6013c055802787ca009c1f48028803b0e0c47483350022020c0058337066608ec00e80510fb900761c18333066a0044474820d066e0f441ed82230dfa019c0e18083001608b4095804118320754049858d03be01e411d834305b20ae41bf82090262093c0f1801d0771024e19a801106660e0c4748083001608ec022800681070cdc09c407795a60dbc1b8822f0449018603b81ad00c2061c0c5406980ce024c005827304ca136c1c581f7080e0a24001805f045e020c01a405f81f2052202cc135000500f60a780108043125c008401d836a0552005c2cf059a002c00e803d0de20cdc05b80b9026e1bf40ae85d6803b0b3c166800b007a1bc400e86bd06121184206800d0dfa175c2428919039e0084374403d800e06941838096803b0cdc00582cd059e0b1c2cf86fd0baa1504003829704220ea437981d5024e04cc104818502f5003e09b816e8017031c01e8007003a003c16685f103e60c8402c8007018e00f400e85f10016003c095803504f20e641104059800e031c01e801d0be6003c16782c700ee013c02f80d300d203dc0a7891b00b101a6063803d1715016648c830903fe02841f2824a8017001c01e80c701de01a400585d5137a007602283171715003e00782390161003e03380c7041600f40a3831b058e007401a8059059e071c0a7847d062e0294069824f001e0342069c0d3000d02960ab8003006a0294069c07105060812052c0670082031c0a7848501a6155405288a702861bb2069c157016b17c4001401d80ce031c01e814f028e11f418d8317003a002c10e82790be2001a046cbc10f99016603380c7007a053c0a3847d063606741f6800b00b2007603c801c80b3031c033820b006a013c014803d028e0c6c0ce814f07da0e9a020c1ad030e038201ec22f008200f40d2822100b20e042eb404180b202340588333008102c611580b10015010604681a500b201042eb408d834a023405a80d1801a1ffa05ac1a5011a08bc0d180ad008a0b1c0bc822701f20c844488c19066e075414b80b501ee20cc0b180d3039102d60ea846d016a0724409875702c612942308255153502d62d082b701be07bc27880d10c8902b60ab8002807b019c01e40a5801a1eba02cc22f0346007600e8003008a15aa01ec187046900762ee80078006007401e80b501ae02b418389f303ea03fc05280b5060e000c00e803d01ae02b44f981f501fe017448d84610466016c0d281dd072e042c1a1800704b6016408c80b3012229943a5802f0fad035e056891b08c208cc30387a8816b007401e8003015a055c3f8873d02b6097401f802f0f3d02b60ab80710b6e0c1c04fc06f00a7175c11b801e807b014c07f801d007a027c04480a5865a004204fc5d70039014e00e803d0006055c029806f8bae022419d801080a7175c2ea8237008e012e18381f4807b000c0be801d803a0034001801d007a012c4f987ae809715d40ab87ff060e0294037403d8006055c3ff830710261d5c00e805b0096027c278855d016a02b458f816d08c2103408280eb0a82150c2a380d7007a014c1e286fd0d161a340dc871910961b4408f82dd01d32eb413a40d7835e0014074818701ae08c2074c1af000a1bf40c081db01af060c0ca40b588da05b2056c157110e1ffa04fc1570ffe0c1c04a806f906611b4107404b8f5e204c3ab801d0006095436e804b0fba0394017404b803a000c3ab88130f5e09543468461081a0ef41d9871d0dda1b0c0ab87ff060e016c025816d08da03c4074404b881a0f14025815701fa01d407f825914c2292c037402f84aa1a34230840d078a012c1de871d0d86198c04f85610ab200bc132861d04de111a017c05b005e054c566409f84aa1a34230840d078a1c74376866303aa016c1d88ae7023e150c2a3821502ee0d6404f406f895201ba00ec00302ae01c405a80ad0006035c00e81f50801007600180ad01ae16fc03881570d36023400e80dd018e12140918053077e) (q (ReplayFast.packedGroup 6 0x7c0c440158eae006c2dd8043002a090200fc00302ae0024182893d048216da008c33b000610345d3801f0022200a00fc003081a2e9c0ab800903ae152440987af012a028c1d884610dae1b4c2b085590d26183436486ef077a004c08a802a8023000c0ab800905b217542eb823300a614e4008801f0ec100c6036865080570edc30e8687095a299c135400785f6001a00fc0bf08c6007a013c395073a026402b401b80e2221a008c3071232006c013400380720cfc0014007860a1e6a001c02b000e00e45508002800f00ec003803100220e5c05580e30729004603480e3002100c601d8007005603f401c80030a8a021402280ff006202ac04c8391006a03e4190808301c2071c10140318076001c17d80390b9a000c045879b073201e407180410061011619780388057011401c800700060cbc07f802b0aaa15140ea83b0808b00e419f803b000e011c0228011035e1d82023c307060a1d82022c011012e011201cc03b000e011c01c807b0ef2001c3df8779157a240a01cc047000e00ec00185d5032e175c05c847900f200e420240478076001c0358065008e12c2032c03b00ca17540cb81c10bae0084575830a80cb00ec032406b800e00ec043806b0f5d021e00b806b835e0c14008403b80d6075c0038003010e00ec19580ff005615542a4833d051e1de4503840d0c9206f201dc007060e00ea045c305000d00461ca839d01320042035c08b00d6021e00380870056200a045c007060a00ee4018039005601e41cb839502d600ea044c00d0fb9019e18481ce80b3062c0ca806300ce060c499402d832e016200bc5d50212175a001c02d000e000c04580b4800700b4003801103660e740b0802d002e175c043800280ef003c52b803c805b001c17d8077002e00b404380b480ef005c003802d0bae01e403b81ab0139021e0b880538baa2fb40db402d800e005c02a803901fe0cc401c828b047200a65f682d0802f001c0168017060a095c419802900a600140e680bb0ef100a6014830504ae20cc043805f060a008c1cb4087860a06bc1cd81b102cd00a6182825710661d5c01480110fba021c00a8778802f00b40038089002d022e1cb8395034200ea00bc079060a005c0084089811200b2043c1b300e20c0c0434089800e01dc0f38089067e01f2044c007010b00e4200407d80460e62016c02d0f5e01f4575804280fb09ec003402d867e00b203dc04b080901ce38986a30da60402035c33d0f5d013e02180db0fb900b602787bf067a00b2027c02d000e0cf40218307009e200a016c06b0f7e001c011802c80d7001c01180650ef200b6016840080cb011c003405f83ae043202cc1c114bd015604485d6800f001c0044053804600a417b839b03ce01dc03c404f804600e41cb401985f60062023c097060e0e74022c39700d2038a01fc1af05ee0e4a005c085001500b601c8079073201dc071402b807202d2013c307012e06ec1cb8277033e026c08c80a1012602945ee80b68033057c055809901c605d200bc1b315e9000e001807d0b6d0046034805f0069003e0318010801700440ec83208013003c005876900121e7c0ea87f10e7a003412a8461081a1ffc323868d077a0ecc00b85d50bae1d142a084850b2a106456e85030ff20edc36b846d01161a1c306825d008e05140f4807a802f2afc08785b308da1fe2007c09f0ffe00243cf800f0a8a002c3b480710e7a2afc2dd8301065e1f345f8808d002e03b44db400f80161da403885b700161da4004879f013e01c418087cd0ffe15140ea833f019a016c28486cf0db21b4c42a865f0c9a1c4c4a380b30032086c24280b1015a07945018b61011e01ac001817b00b20ee2005c00915d61e7a004c00900160c243b480bf08ca007c00780270a8a014c3ff40278e7a002400583090ed200543fc800f0056009c36786d70c1a291420b8591050e00fc58f81ed018d009e004800b06121da439e80150ff2003c015892f007d003e00687ff081a1cf4004800b06121da400a8465017e0ae402d87f10bae121448e859b0d3e1aa435288550cbe1a444278945077a072c43383b3125e14040c483b709de1a1c0b285f903ca0712005c00b123200243b480bf08ca003c00fc54903ae03244a2400f801e00343ff81cf0016007c2ea804703820114068401f801a05f43ff400f84ae002e004873d0ff200540058768801308443e682ff00121da4032800b88ae003c3ff800b039e1034089400f801a002a004c2ff017e00243fc8aa7039d002617f800f004e0d0c00f87ff067a15142df8009031a23a4094893503c2034a013c00f05fe009c3ff854511d20b1c109885b00e5009e17f800f003f16dc0e7802b018a103406780bc801f0bfc027800d0ffe16dc0e780a70082110c451801f05de0bcc01680b50a220b1c0fe86f1037e085c3f0832b001d007e17f804f001a1ffc2db81cf014e110c4518041004e01543f08035003e0cac17382cb01a7081c37840a780f2000c02a813c809f0bfc12b401f85fe1f942db81cf163e0cac069804f00aa00d406a88a3014e011400f40a7800611445cd81bf042e003c05340d581a6013c02a803501e60ba421f8443040e168c06884fb0de1034e177844300f10346001810300f1031e02c8218818b152449786cf0da62164377893d166a28c205ec5d70042007a05cc13704a5) (ReplayFast.packedGroup 5 0x22000c0ab8009000e0004002805d010100160008007001e002c001815700121de4202801d00e90006006800f01820014247800b000207544338adc801f000c003815700120064002800b00022bac0074011800a002c5758000801f001c001815700120034007830d0472175c0108028801f08e407f85d70096039a006c005001600043ab88130fba00140018255005e1b74072400b801a00160018157001209ec00181570026002400380050046004400a800b090a003c1f08002801f000c2df85450ec202fc03985d08017008c114800b071a00dc031800f00ee00f418c802501c1002e011800b00f9005620080128017002c07140138086001c001815700120014011801115d6005c3d74011835e0802002c33f00861014575800302ae0024003800501521ebc145802c800b000c0ab8009000e02a42ea87ae8003000400380050f5e1d8455d8016800b000c0ab8009060a073c0018157000200443bc8abb000e1de405f800308c6204c3ab855d00120c140d7840d020a05b42a3854300261f7400a800501fe014455b82c7007e026407a400588c6016c00182bb0036292c5308004802b01240c7801e80271034001855d020a150405f8463000e0b6400a801300b2071c00383b10682150c339826e803f2d9c083401b817e1c9438e865f10961b441388b2c8027000c1a88012802b000c2ae840d020a150c2a384f108c616a42188a830d3e1aa402488590e3203642af8005823e09b2000c00d000e016c001815700121184002872f0096017448d80ff03321e6c3d485cb06a210642548b8500622c6c38e84871096187c0008090800b019c03f84f10006055c004800508c2016c183840d0aba041458a85470a8600cc1d08011011205b423680eb002a123c48f869f0d462164362855f105a282c26a40158006157420681050a82001c0d7809707260d0c00980ff006e018c03081f90df9004e278805b000615742068b15074200cc08285430a8e172c07d819103e21c7442586d1058a004c074401182fa000a003c33d00360044003801515d6013a00dc00302ae0024008800715d6010c0e881b100e20c1c36c865f015d0056037801193e6001e19e8011002a001c3d787dd014607343678859003d001e00181570012001c02a82570186032c00d823300be064a00dc1d70006055c004854911de0cac36780ff10b21754029893d0a7201343eb4015802a028c44d891e802b000c0ab80090022001c2a4840d174e08cc3cd80a30da61bbc2c28289004d004600181570012004403787af01460c143678859002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267038 : (runProg 6 (evenMask 217) (s2267038,get4 s2267038 0) p2267038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h42 h50 h56 h58 h64 h90 h100 h122 h123 h124 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267038 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4078,(R u1 Z16 1),(R u1 Z16 1)⟩,Z952,(R u101 (R u71 Z1997 71) 101),Z3324⟩,⟨(R u71 Z330 71),(R u71 Z1172 71),(R u101 Z2317 101),Z3618⟩,⟨(R Z569 u28 28),(R u124 Z1430 124),(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z3840⟩,⟨Z768,Z1605,(R (R u56 Z2883 56) u64 64),Z3963⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,Z999,(R u121 Z2106 121),Z3403⟩,⟨Z386,Z1210,(R Z2376 u106 106),Z3708⟩,⟨Z597,(R (R Z1497 u94 94) u125 125),Z2630,Z3884⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),Z3985⟩⟩,⟨⟨⟨Z155,Z4167,Z155,Z155⟩,(R Z1046 u5 5),Z2201,Z3505⟩,⟨(R u42 (R u26 Z459 26) 42),(R u57 Z1248 57),Z2424,Z3758⟩,⟨Z685,(R u30 Z1524 30),Z2753,Z3913⟩,⟨(R u65 Z847 65),(R (R u36 (R Z1842 u34 34) 36) u52 52),(R u57 Z3110 57),Z4009⟩⟩,⟨⟨Z285,(R Z1124 u94 94),(R u42 (R u36 Z2234 36) 42),Z3572⟩,⟨Z512,(R Z1364 u28 28),Z2468,Z3789⟩,⟨(R u7 Z725 7),Z1582,(R u56 Z2815 56),Z3940⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 Z1913 37),Z3226,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,(R u36 Z2022 36),Z3333⟩,⟨Z334,Z1182,Z2333,Z3651⟩,⟨Z576,(R u124 Z1440 124),(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3866⟩,⟨Z773,(R u30 Z1620 30),(R u57 Z2920 57),Z3967⟩⟩,⟨⟨⟨Z87,Z4129,Z87,Z87⟩,Z1011,(R (R u42 (R Z2138 u34 34) 42) u58 58),Z3432⟩,⟨(R u65 Z422 65),Z1222,Z2388,Z3715⟩,⟨(R Z623 u5 5),(R u30 Z1503 30),(R Z2644 u123 123),Z3896⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),(R u57 Z3012 57),Z3991⟩⟩,⟨⟨(R u36 Z159 36),Z1067,(R Z2217 u123 123),Z3510⟩,⟨(R (R Z489 u90 90) u106 106),(R u121 Z1276 121),Z2434,Z3762⟩,⟨(R Z701 u94 94),Z1559,(R u56 (R u50 Z2766 50) 56),Z3920⟩,⟨(R u26 Z866 26),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4016⟩⟩,⟨⟨Z291,(R Z1128 u94 94),(R u124 Z2255 124),Z3578⟩,⟨Z522,Z1384,(R Z2485 u128 128),Z3823⟩,⟨(R u71 Z739 71),Z1586,Z2845,Z3945⟩,⟨Z919,(R u101 Z1936 101),(R Z3234 u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u56 Z2031 56),Z3376⟩,⟨(R u7 Z343 7),(R u56 Z1197 56),Z2344,Z3656⟩,⟨Z581,(R u30 Z1450 30),(R Z2615 u52 52),Z3875⟩,⟨Z777,Z1649,(R u57 Z2924 57),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4142,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1017,(R (R u42 (R Z2143 u34 34) 42) u58 58),Z3437⟩,⟨Z436,(R Z1232 u120 120),Z2401,Z3721⟩,⟨Z644,(R u30 Z1508 30),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3900⟩,⟨Z803,(R (R (R Z1762 u100 100) u106 106) u114 114),(R u124 Z3098 124),Z3998⟩⟩,⟨⟨Z179,Z1105,(R Z2222 u123 123),Z3524⟩,⟨Z493,(R Z1282 u90 90),Z2442,Z3776⟩,⟨Z705,Z1566,(R (R Z2800 u114 114) u120 120),Z3926⟩,⟨(R u50 Z877 50),(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64),Z4037⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1139 7),(R (R Z2271 u100 100) u106 106),Z3602⟩,⟨Z529,(R Z1391 u123 123),(R u57 (R u50 Z2490 50) 57),Z3829⟩,⟨(R u71 Z746 71),Z1591,(R Z2855 u120 120),Z3950⟩,⟨Z932,(R u101 Z1941 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4065⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,(R (R Z992 u28 28) u52 52),(R u57 (R u42 Z2067 42) 57),Z3386⟩,⟨(R u71 Z365 71),(R u56 Z1201 56),Z2369,Z3666⟩,⟨Z593,Z1487,Z2621,Z3880⟩,⟨Z785,(R (R Z1656 u94 94) u128 128),(R u57 Z2928 57),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4151,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1021,Z2193,Z3467⟩,⟨(R u26 Z452 26),(R u57 (R u26 Z1239 26) 57),Z2414,Z3752⟩,⟨Z679,(R u30 Z1514 30),(R u101 Z2736 101),Z3906⟩,⟨Z811,(R Z1813 u100 100),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4003⟩⟩,⟨⟨(R Z190 u100 100),Z1112,(R u42 Z2227 42),Z3566⟩,⟨Z499,Z1341,(R Z2460 u64 64),Z3783⟩,⟨(R u7 Z716 7),Z1572,(R u56 Z2808 56),Z3936⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 Z1899 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4043⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1165 71),(R u101 Z2304 101),Z3614⟩,⟨Z541,Z1426,(R u121 Z2529 121),Z3833⟩,⟨Z758,Z1597,(R u56 Z2869 56),Z3958⟩,⟨Z945,(R u37 (R u7 Z1971 7) 37),Z3319,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4082,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,(R u101 (R u71 Z1999 71) 101),Z3327⟩,⟨(R u71 Z331 71),(R u71 Z1174 71),(R Z2325 u125 125),Z3619⟩,⟨(R Z570 u28 28),Z1437,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3841⟩,⟨Z769,Z1606,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1003,(R u121 Z2109 121),Z3424⟩,⟨Z410,Z1213,(R Z2377 u106 106),Z3710⟩,⟨Z598,(R (R Z1498 u94 94) u125 125),Z2633,Z3885⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3986⟩⟩,⟨⟨(R u36 Z156 36),Z1051,Z2203,Z3506⟩,⟨(R u42 (R u26 Z460 26) 42),(R u57 Z1251 57),Z2427,Z3759⟩,⟨Z687,Z1553,(R u56 (R u50 Z2754 50) 56),Z3914⟩,⟨(R u65 Z849 65),(R (R u36 Z1843 36) u52 52),(R u57 Z3111 57),Z4010⟩⟩,⟨⟨Z287,Z1125,(R u42 Z2236 42),Z3574⟩,⟨Z515,(R Z1365 u28 28),(R Z2482 u128 128),Z3791⟩,⟨Z728,Z1583,Z2817,Z3941⟩,⟨(R (R Z916 u90 90) u114 114),(R Z1931 u34 34),Z3231,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,Z966,(R u56 Z2025 56),Z3335⟩,⟨(R u7 Z339 7),(R u56 Z1189 56),(R u42 Z2340 42),Z3652⟩,⟨Z577,(R Z1441 u90 90),Z2594,Z3868⟩,⟨Z774,(R (R Z1631 u28 28) u64 64),(R u57 Z2921 57),Z3969⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,Z1012,(R (R u42 Z2140 42) u58 58),Z3433⟩,⟨(R u65 Z424 65),Z1225,Z2389,Z3716⟩,⟨Z628,(R u30 (R u26 Z1505 26) 30),(R Z2645 u123 123),Z3897⟩,⟨Z800,(R u101 (R u65 Z1703 65) 101),(R u57 Z3013 57),Z3992⟩⟩,⟨⟨(R u36 Z160 36),(R Z1072 u69 69),(R Z2219 u123 123),Z3512⟩,⟨(R (R Z490 u90 90) u106 106),(R u121 Z1277 121),Z2435,Z3763⟩,⟨(R Z702 u94 94),Z1560,(R u56 Z2767 56),Z3923⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 Z1889 101),(R u57 Z3118 57),Z4034⟩⟩,⟨⟨Z293,Z1129,Z2256,Z3579⟩,⟨Z523,Z1388,(R Z2486 u128 128),Z3826⟩,⟨(R u71 Z740 71),Z1588,Z2847,Z3946⟩,⟨Z922,(R u101 Z1937 101),(R Z3235 u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,Z973,Z2052,Z3382⟩,⟨(R u7 Z344 7),(R u56 Z1198 56),Z2358,Z3658⟩,⟨Z586,Z1473,(R Z2616 u52 52),Z3876⟩,⟨Z778,(R Z1653 u94 94),(R u57 Z2925 57),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4145,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1018,Z2170,Z3439⟩,⟨Z440,(R Z1233 u120 120),Z2408,Z3722⟩,⟨(R Z647 u69 69),(R u30 (R u26 Z1511 26) 30),Z2700,Z3901⟩,⟨Z804,Z1765,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4000⟩⟩,⟨⟨Z181,Z1106,Z2223,Z3545⟩,⟨Z494,(R u30 (R u26 Z1293 26) 30),Z2444,Z3778⟩,⟨(R u7 Z710 7),Z1568,(R (R Z2802 u114 114) u120 120),Z3929⟩,⟨(R u26 Z878 26),(R u101 Z1895 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4039⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1146 7),Z2276,Z3604⟩,⟨Z535,(R Z1392 u123 123),(R u57 (R u50 Z2493 50) 57),Z3830⟩,⟨(R u71 Z748 71),Z1592,(R Z2856 u120 120),Z3952⟩,⟨Z935,Z1957,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z994 u28 28) u52 52),(R u57 (R u42 Z2070 42) 57),Z3388⟩,⟨(R u71 Z366 71),(R u56 Z1202 56),Z2370,Z3670⟩,⟨Z594,Z1490,Z2624,Z3881⟩,⟨Z787,(R Z1657 u128 128),(R (R u57 Z2929 57) u58 58),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1022,Z2194,Z3469⟩,⟨(R u42 Z453 42),(R u57 (R u26 Z1242 26) 57),Z2418,Z3754⟩,⟨Z680,(R u30 (R u26 Z1517 26) 30),(R u101 Z2742 101),Z3908⟩,⟨(R u1 Z814 1),(R Z1814 u100 100),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4004⟩⟩,⟨⟨(R Z191 u100 100),Z1115,(R u36 Z2228 36),Z3568⟩,⟨Z500,Z1359,(R Z2461 u64 64),Z3784⟩,⟨(R u7 Z720 7),Z1577,(R u56 Z2810 56),Z3937⟩,⟨Z891,(R u101 Z1901 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4045⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1167 71),(R u101 Z2307 101),Z3615⟩,⟨Z545,(R u124 Z1427 124),(R u121 Z2532 121),Z3835⟩,⟨Z762,Z1598,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3959⟩,⟨Z947,(R u37 (R u7 Z1973 7) 37),Z3321,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u101 (R u71 Z2000 71) 101),Z3328⟩,⟨(R u71 Z332 71),(R u71 Z1175 71),Z2329,Z3620⟩,⟨(R Z571 u28 28),(R u124 Z1438 124),(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),Z3854⟩,⟨Z770,(R u30 Z1608 30),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3965⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1005,(R Z2112 u106 106),Z3425⟩,⟨(R u65 Z415 65),Z1219,Z2382,Z3712⟩,⟨Z599,(R u30 (R u26 Z1501 26) 30),(R Z2641 u123 123),Z3886⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),(R u57 Z3010 57),Z3988⟩⟩,⟨⟨(R u36 Z157 36),Z1054,Z2205,Z3508⟩,⟨Z467,(R u57 Z1254 57),Z2430,Z3760⟩,⟨Z689,Z1557,(R u56 (R u50 Z2764 50) 56),Z3918⟩,⟨Z859,(R (R u36 (R Z1844 u34 34) 36) u52 52),(R u57 Z3112 57),Z4012⟩⟩,⟨⟨Z289,(R Z1126 u94 94),(R u42 (R u36 Z2238 36) 42),Z3575⟩,⟨Z519,(R Z1366 u28 28),Z2483,Z3792⟩,⟨(R u71 Z733 71),Z1584,Z2821,Z3943⟩,⟨Z917,(R u101 Z1933 101),(R Z3232 u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u56 (R u36 Z2028 36) 56),Z3337⟩,⟨(R u7 Z340 7),(R u56 Z1191 56),(R u42 Z2341 42),Z3653⟩,⟨Z578,Z1447,Z2606,Z3873⟩,⟨Z775,Z1637,(R u57 Z2922 57),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4131,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1014,(R (R u42 (R Z2141 u34 34) 42) u58 58),Z3434⟩,⟨(R u65 Z427 65),(R Z1230 u120 120),Z2392,Z3718⟩,⟨Z631,(R u30 (R u26 Z1506 26) 30),(R Z2646 u123 123),Z3898⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),(R u57 Z3014 57),Z3994⟩⟩,⟨⟨(R u36 Z161 36),Z1076,(R Z2220 u123 123),Z3515⟩,⟨(R (R Z491 u90 90) u106 106),(R u121 Z1279 121),Z2437,Z3764⟩,⟨(R Z703 u94 94),Z1562,Z2788,Z3924⟩,⟨(R u26 Z875 26),(R u101 Z1890 101),Z3158,Z4035⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1135 7),(R u124 Z2259 124),Z3589⟩,⟨Z525,(R Z1389 u123 123),(R Z2487 u128 128),Z3827⟩,⟨(R u71 Z742 71),Z1589,Z2850,Z3947⟩,⟨Z924,(R u101 Z1939 101),(R Z3236 u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,Z976,(R (R Z2058 u100 100) u120 120),Z3384⟩,⟨(R u71 Z362 71),Z1199,Z2359,Z3663⟩,⟨Z590,Z1484,(R Z2618 u52 52),Z3877⟩,⟨Z779,(R (R Z1654 u94 94) u128 128),(R u57 Z2926 57),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4146,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,Z2188,Z3443⟩,⟨(R u42 Z444 42),(R Z1234 u120 120),Z2409,Z3733⟩,⟨(R Z651 u69 69),(R u30 (R u26 Z1512 26) 30),Z2722,Z3902⟩,⟨Z806,(R u36 Z1773 36),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4001⟩⟩,⟨⟨Z184,Z1108,(R u42 Z2224 42),Z3563⟩,⟨Z496,(R u30 (R u26 Z1305 26) 30),(R Z2456 u64 64),Z3780⟩,⟨(R u7 Z713 7),Z1569,Z2806,Z3930⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1896 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4040⟩⟩,⟨⟨(R u71 Z319 71),(R u7 Z1149 7),(R u37 Z2278 37),Z3610⟩,⟨Z538,(R Z1393 u123 123),(R u57 (R u50 Z2497 50) 57),Z3831⟩,⟨(R u71 Z749 71),Z1594,(R Z2857 u120 120),Z3953⟩,⟨Z940,Z1958,(R (R Z3262 u123 123) u128 128),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4117,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z995 u28 28) u52 52),(R u57 (R u42 Z2074 42) 57),Z3390⟩,⟨(R u71 Z368 71),Z1203,Z2371,Z3675⟩,⟨Z595,(R (R Z1495 u94 94) u125 125),Z2626,Z3882⟩,⟨Z790,(R (R Z1658 u94 94) u128 128),(R u121 Z2942 121),Z3983⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,Z1023,Z2197,Z3500⟩,⟨(R u26 Z454 26),(R u57 (R u26 Z1244 26) 57),Z2420,Z3756⟩,⟨Z682,(R u30 (R u26 Z1518 26) 30),(R u101 Z2745 101),Z3909⟩,⟨(R u1 Z827 1),(R (R u36 (R Z1839 u34 34) 36) u52 52),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4006⟩⟩,⟨⟨(R Z268 u5 5),Z1121,Z2230,Z3569⟩,⟨Z503,(R Z1362 u28 28),Z2462,Z3786⟩,⟨(R u7 Z722 7),Z1580,(R u56 Z2811 56),Z3938⟩,⟨Z902,(R u101 (R Z1904 u69 69) 101),Z3211,Z4048⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1169 71),(R u101 Z2311 101),Z3616⟩,⟨Z546,Z1428,(R Z2537 u114 114),Z3837⟩,⟨Z764,Z1603,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3960⟩,⟨Z948,(R u37 (R u7 Z1974 7) 37),Z3322,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4087,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,Z2011,Z3331⟩,⟨(R u71 (R Z333 u69 69) 71),Z1177,(R u42 Z2330 42),Z3644⟩,⟨(R Z572 u28 28),(R u124 Z1439 124),(R (R u50 (R Z2566 u34 34) 50) u58 58),Z3861⟩,⟨Z771,(R u30 Z1609 30),(R u57 Z2919 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1009,(R u42 Z2124 42),Z3427⟩,⟨(R u65 Z418 65),Z1220,Z2385,Z3713⟩,⟨(R Z621 u5 5),(R u30 Z1502 30),(R Z2642 u123 123),Z3895⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),(R u57 Z3011 57),Z3989⟩⟩,⟨⟨Z158,Z1058,Z2214,Z3509⟩,⟨Z477,(R u121 Z1274 121),Z2432,Z3761⟩,⟨(R Z699 u94 94),Z1558,(R u56 (R u50 Z2765 50) 56),Z3919⟩,⟨Z864,(R u37 Z1876 37),(R u57 Z3116 57),Z4015⟩⟩,⟨⟨Z290,(R Z1127 u94 94),(R u36 Z2241 36),Z3577⟩,⟨Z520,Z1378,(R Z2484 u128 128),Z3803⟩,⟨(R u71 Z736 71),Z1585,Z2843,Z3944⟩,⟨Z918,(R u101 Z1934 101),(R Z3233 u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u36 Z2029 36),Z3339⟩,⟨(R u7 Z341 7),(R u56 Z1195 56),(R u42 Z2342 42),Z3654⟩,⟨Z579,(R u30 Z1449 30),Z2613,Z3874⟩,⟨Z776,Z1638,(R u57 Z2923 57),Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1016,(R (R u42 (R Z2142 u34 34) 42) u58 58),Z3436⟩,⟨(R u65 Z431 65),(R Z1231 u120 120),Z2394,Z3719⟩,⟨Z635,(R u30 (R u26 Z1507 26) 30),(R u124 Z2682 124),Z3899⟩,⟨Z802,(R (R (R Z1759 u100 100) u106 106) u114 114),(R u57 Z3015 57),Z3997⟩⟩,⟨⟨Z178,Z1103,(R Z2221 u123 123),Z3519⟩,⟨(R (R Z492 u90 90) u106 106),(R u121 Z1280 121),Z2439,Z3775⟩,⟨(R Z704 u94 94),Z1563,Z2799,Z3925⟩,⟨Z876,(R u101 Z1891 101),(R u30 Z3168 30),Z4036⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1137 7),(R u124 Z2268 124),Z3601⟩,⟨Z526,(R Z1390 u123 123),Z2488,Z3828⟩,⟨(R u71 Z745 71),Z1590,(R Z2853 u120 120),Z3949⟩,⟨Z926,(R u101 Z1940 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,Z2064,Z3385⟩,⟨(R u71 Z363 71),(R u56 Z1200 56),Z2365,Z3665⟩,⟨Z591,Z1485,(R Z2619 u52 52),Z3879⟩,⟨Z780,(R (R Z1655 u94 94) u128 128),(R u57 Z2927 57),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1020,Z2191,Z3446⟩,⟨(R u42 (R u26 Z450 26) 42),Z1235,Z2411,Z3739⟩,⟨Z652,(R u30 (R u26 Z1513 26) 30),(R u101 Z2729 101),Z3905⟩,⟨Z809,Z1791,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4002⟩⟩,⟨⟨(R Z189 u100 100),Z1109,(R u42 (R u36 Z2225 36) 42),Z3564⟩,⟨Z497,(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2458 u64 64),Z3782⟩,⟨(R u7 Z714 7),Z1571,(R u56 Z2807 56),Z3935⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1898 101),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4042⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1163 71),Z2299,Z3613⟩,⟨Z540,Z1425,(R u121 Z2525 121),Z3832⟩,⟨(R u71 Z751 71),Z1595,(R u56 Z2862 56),Z3955⟩,⟨Z943,(R u37 (R u7 Z1962 7) 37),(R (R Z3263 u123 123) u125 125),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z996 u28 28) u52 52),(R u121 Z2102 121),Z3401⟩,⟨(R u71 Z370 71),Z1209,Z2375,Z3707⟩,⟨Z596,(R (R Z1496 u94 94) u125 125),Z2627,Z3883⟩,⟨Z791,Z1659,(R u121 Z2943 121),Z3984⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4161,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1044 u5 5),Z2200,Z3501⟩,⟨(R u42 (R u26 Z456 26) 42),(R u57 (R u26 Z1245 26) 57),Z2421,Z3757⟩,⟨Z683,(R u30 (R u26 Z1519 26) 30),(R Z2748 u125 125),Z3910⟩,⟨(R u65 Z840 65),(R (R u36 (R Z1841 u34 34) 36) u52 52),(R u57 Z3106 57),Z4007⟩⟩,⟨⟨Z284,(R Z1123 u94 94),(R u36 Z2232 36),Z3570⟩,⟨Z509,(R Z1363 u28 28),Z2465,Z3787⟩,⟨(R u7 Z723 7),Z1581,(R u56 Z2813 56),Z3939⟩,⟨(R (R Z912 u90 90) u114 114),Z1905,Z3225,Z4049⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1171 71),(R u101 Z2313 101),Z3617⟩,⟨Z548,(R u124 Z1429 124),(R u50 Z2548 50),Z3839⟩,⟨Z765,Z1604,(R u56 (R Z2882 u52 52) 56),Z3961⟩,⟨Z950,(R u101 (R u71 Z1988 71) 101),Z3323,Z4077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267038 ok2267038)
