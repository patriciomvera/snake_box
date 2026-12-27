import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2359377 : Store4 := (node (node (node (node (node (lf 155653) (lf 8265006124671624773776) (lf 114912791199888) (lf 572024230805094494)) (node (lf 385041) (lf 97318390243469) (lf 14832853203) (lf 3227975)) (node (lf 99516339626131) (lf 106115288703129) (lf 1843297) (lf 94568200896536)) (node (lf 51129505521685) (lf 14295801989) (lf 17114718383) (lf 589891))) (node (node (lf 1409359877) (lf 801734203301724323) (lf 8043744303020015894674) (lf 141304291885280)) (node (lf 5435957257) (lf 7449600047) (lf 53332555767837) (lf 3211615)) (node (lf 1677910035) (lf 8523358271) (lf 9445746396616225063072) (lf 105563585773596)) (node (lf 4228112407) (lf 12175328519692063703106) (lf 2056439) (lf 17047249022))) (node (node (lf 7231862348606289805445) (lf 810742502000967812) (lf 990910679573217428) (lf 3211535)) (node (lf 1812127763) (lf 401453) (lf 123709890928845) (lf 3219847)) (node (lf 17593863946260) (lf 4362584096) (lf 7449960547) (lf 11543314476)) (node (lf 35736342749209) (lf 7315497029) (lf 2023639) (lf 16912449615))) (node (node (lf 4899151881) (lf 3020251171) (lf 9076798001593970114710) (lf 3211553)) (node (lf 46731190509587) (lf 434196) (lf 69825498701911) (lf 1695751)) (node (lf 7969822190145161576584) (lf 565315) (lf 16980484331) (lf 117659824472116)) (node (lf 87046201075363972919820304) (lf 909391) (lf 2072701) (lf 16912449656)))) (node (node (node (lf 9518817198302440767492) (lf 2885984291) (lf 6107603027) (lf 572022031244836926)) (node (lf 1302673) (lf 1062946280693907596) (lf 14698569883) (lf 3195211)) (node (lf 99516339658901) (lf 4161093658) (lf 53332622934096) (lf 13087473688)) (node (lf 121506572181645) (lf 12027664488512300269574) (lf 7449747505) (lf 1695939))) (node (node (lf 4630683653) (lf 3557138469) (lf 46734814781461) (lf 3187075)) (node (lf 10805715085) (lf 16040468655) (lf 68725718556749) (lf 3342687)) (node (lf 5838659603) (lf 516127) (lf 1613989) (lf 10469629980)) (node (lf 10805829787) (lf 1925325) (lf 2056371) (lf 14362001480))) (node (node (lf 319495) (lf 385063) (lf 1761367) (lf 3326223)) (node (lf 10403094675) (lf 532529) (lf 123709890863261) (lf 10470088732)) (node (lf 88520954929301) (lf 106115691389089) (lf 16040960235) (lf 117659287601196)) (node (lf 35736342732825) (lf 15906513101) (lf 8389615707) (lf 117661971955796))) (node (node (lf 42334217707533) (lf 96218878664867) (lf 123709622493337) (lf 3178789)) (node (lf 46731190542357) (lf 101716973625493) (lf 69825364418591) (lf 14228185172)) (node (lf 1946378259) (lf 1614019) (lf 16980484269) (lf 139650057355316)) (node (lf 106113677910169) (lf 1958095) (lf 8389492828) (lf 106113677910169)))) (node (node (node (lf 1597573) (lf 6644129827) (lf 6107586579) (lf 9445881521099733975230)) (node (lf 1433735) (lf 3288719399) (lf 53332555817045) (lf 3342667)) (node (lf 117110136316053) (lf 67074370387994) (lf 123710025212121) (lf 116558433779736)) (node (lf 990878240020267148) (lf 44535120437257) (lf 7382630448) (lf 14362894422))) (node (node (lf 11074084997) (lf 10773132750418740527108) (lf 46734747664404) (lf 3252619)) (node (lf 14026940553) (lf 1450033) (lf 105180088500219139439820828) (lf 3178861)) (node (lf 118208171548823) (lf 8523341871) (lf 1958055) (lf 123155772080156)) (node (lf 14966579355) (lf 1925315) (lf 8523817079) (lf 17046683720))) (node (node (lf 1368199) (lf 3288653833) (lf 531472590289027094) (lf 3227927)) (node (lf 12013756563) (lf 106114751766673) (lf 139103053717661) (lf 12080701492)) (node (lf 119309428007063) (lf 141300197695649) (lf 8389501035) (lf 139649520484396)) (node (lf 53330676293661) (lf 15906611405) (lf 1040507) (lf 139652204838996))) (node (node (lf 9887797121271134789636) (lf 128654538793122) (lf 123159866671256) (lf 3309867)) (node (lf 46731190509573) (lf 99517749035156) (lf 140202833862875) (lf 15033491552)) (node (lf 87421711769747) (lf 46734412161093) (lf 1957999) (lf 12885549120)) (node (lf 123705863938201) (lf 6510223437) (lf 141304224653533) (lf 123705863938201)))) (node (node (node (lf 1597587) (lf 12013838499) (lf 14295916691) (lf 141304359002337)) (node (lf 927837191354318982) (lf 4228243499) (lf 51133398294557) (lf 3342675)) (node (lf 117110136283269) (lf 4362592287) (lf 8302034753247350751392) (lf 138548666662936)) (node (lf 2214846487) (lf 43985364615176) (lf 974931) (lf 1597560))) (node (node (lf 13221601413) (lf 99517413499013) (lf 117112149942421) (lf 3326211)) (node (lf 1204243) (lf 401455) (lf 123709890977949) (lf 3285391)) (node (lf 1253401) (lf 139650795946142) (lf 7449976939) (lf 98967589650476)) (node (lf 1318945) (lf 5436448837) (lf 1040503) (lf 15033172047))) (node (node (lf 4899020805) (lf 3221536776) (lf 8191327264458147414166) (lf 3244315)) (node (lf 15944596496403) (lf 12148170899) (lf 9298154428528259072156) (lf 1105987)) (node (lf 6789122479188201341064) (lf 1153027620231053472) (lf 8389500973) (lf 12080185396)) (node (lf 53330676293649) (lf 1695823) (lf 16980599019) (lf 139652339056726))) (node (node (lf 918820095555379332) (lf 3984712917445207425036) (lf 6241869851) (lf 3195205)) (node (lf 83418980732527781374738436) (lf 7919353894) (lf 140202699612319) (lf 16912539772)) (node (lf 119857371898002) (lf 11953868503918561476612) (lf 69826438324271) (lf 123158187999296)) (node (lf 123705863905425) (lf 5436416017) (lf 139105000063196) (lf 123705863905425))))) (node (node (node (node (lf 286725) (lf 8265006124671624741008) (lf 123159329751184) (lf 572024230805094462)) (node (lf 647199) (lf 130303739076749) (lf 16846135515) (lf 3260743)) (node (lf 117108525670547) (lf 12886417588) (lf 53332690051105) (lf 98966247473176)) (node (lf 414348759850500116) (lf 954875284410613892) (lf 1144045712696787118) (lf 1597512))) (node (node (lf 2483101701) (lf 1351717) (lf 1744981) (lf 141304291655872)) (node (lf 3288604689) (lf 11879702699) (lf 68725987057741) (lf 3244383)) (node (lf 47830433718291) (lf 69823350956079) (lf 1594332548849745954) (lf 10469531676)) (node (lf 6375596055) (lf 1695949) (lf 2023635) (lf 647240))) (node (node (lf 1105927) (lf 1368103) (lf 972894631594852500) (lf 3244303)) (node (lf 5570256915) (lf 4362477613) (lf 139103322218709) (lf 10200743943)) (node (lf 13745371906056) (lf 35738289045536) (lf 8255299691) (lf 11543371820)) (node (lf 53328528793625) (lf 7315628109) (lf 2056315) (lf 16913129596))) (node (node (lf 79174032212100) (lf 7181017131) (lf 123709622509781) (lf 3244321)) (node (lf 46732801122323) (lf 3557064724) (lf 53332690001951) (lf 1105999)) (node (lf 7969822190145161560200) (lf 581699) (lf 15906726061) (lf 123157382692916)) (node (lf 88521357631641) (lf 1712335) (lf 68727664902236) (lf 17046683768)))) (node (node (node (lf 1106053) (lf 6644080675) (lf 5704933395) (lf 4686022498755334094910)) (node (lf 1433745) (lf 1062944631225090188) (lf 16846119067) (lf 3244363)) (node (lf 117108525703317) (lf 8187789354) (lf 53332622934048) (lf 10201137176)) (node (lf 720662262378037388) (lf 963883583311200390) (lf 7382859856) (lf 14227767363))) (node (node (lf 4630814725) (lf 3020201989) (lf 51132995510293) (lf 3195139)) (node (lf 14026940557) (lf 11745452199) (lf 51132995575837) (lf 3228003)) (node (lf 5838725143) (lf 1040447) (lf 15906414757) (lf 13892812828)) (node (lf 10805829783) (lf 1794255) (lf 1728691) (lf 15033172040))) (node (node (lf 581639) (lf 95668720124038) (lf 52232641372183) (lf 3178773)) (node (lf 12013707411) (lf 401425) (lf 139103322218653) (lf 11543085063)) (node (lf 101715094462613) (lf 141300197744801) (lf 15906726059) (lf 123156845821996)) (node (lf 53328528777241) (lf 14027432077) (lf 1024123) (lf 123159530176596))) (node (node (lf 24740957888517) (lf 129204361732267) (lf 123159866687700) (lf 3227941)) (node (lf 29138736029701) (lf 101167217918116) (lf 105784551419033653416149022) (lf 14362001415)) (node (lf 6107144219) (lf 1630403) (lf 15906480301) (lf 12885450816)) (node (lf 123705863954585) (lf 1712209) (lf 141304224768237) (lf 123705863954585)))) (node (node (node (lf 1204359) (lf 441375855776923683) (lf 102157552558725185994768402) (lf 9445881521099197104318)) (node (lf 1433759) (lf 4228259887) (lf 68725987057755) (lf 3178833)) (node (lf 99516339626117) (lf 1564735) (lf 141302345474265) (lf 117657945423896)) (node (lf 990879889489035404) (lf 43985364631620) (lf 7248412720) (lf 15033172035))) (node (node (lf 13221568645) (lf 99517413499043) (lf 50583239688212) (lf 3260675)) (node (lf 11879587985) (lf 3288719405) (lf 105181121531399715726917660) (lf 3195245)) (node (lf 711652314142883974) (lf 8523341855) (lf 1630375) (lf 10469965852)) (node (lf 12819095703) (lf 1925339) (lf 8121147479) (lf 14227767375))) (node (node (lf 1630343) (lf 3288637449) (lf 122610110881991) (lf 3277079)) (node (lf 14161240211) (lf 97318457409680) (lf 139103053652125) (lf 12885426183)) (node (lf 119307817394325) (lf 141300197630113) (lf 7315742765) (lf 105565196386356)) (node (lf 35736342700049) (lf 14832738445) (lf 1007723) (lf 123159664394326))) (node (node (lf 95118293082253) (lf 1417261) (lf 1794139) (lf 3326251)) (node (lf 46732801187861) (lf 101167217803412) (lf 140202833862871) (lf 983047)) (node (lf 120407194837147) (lf 46734143692805) (lf 8523735147) (lf 13893107776)) (node (lf 106113677893777) (lf 5436448785) (lf 1153060609606910172) (lf 106113677893777)))) (node (node (node (lf 1597603) (lf 11476983971) (lf 14698602707) (lf 141304359002305)) (node (lf 1187857) (lf 7449468971) (lf 68725718605853) (lf 3178845)) (node (lf 7822122132367603810436) (lf 8523358271) (lf 9445746397716005191840) (lf 139648178307096)) (node (lf 4228128799) (lf 745549) (lf 1007699) (lf 16912449603))) (node (node (lf 11074183301) (lf 12148121765) (lf 121510599237829) (lf 3350935)) (node (lf 1543675923) (lf 4362477615) (lf 139103053766869) (lf 3309935)) (node (lf 18143619768341) (lf 1581121) (lf 7315742819) (lf 105564659515436)) (node (lf 18144022470681) (lf 6241787981) (lf 974935) (lf 15034081376))) (node (node (lf 1677860873) (lf 3221520392) (lf 9076798002144061571222) (lf 3277083)) (node (lf 29138736029715) (lf 98968060313746) (lf 1826911) (lf 1597575)) (node (lf 7969714099905612644488) (lf 9445602264933327044768) (lf 7315497005) (lf 12080242740)) (node (lf 87045020344130017658339344) (lf 663631) (lf 16980599003) (lf 15033368672))) (node (node (lf 918828891648401540) (lf 486415151055273996) (lf 6376087579) (lf 3227973)) (node (lf 86321931657363) (lf 7919353878) (lf 140202699579551) (lf 17046683655)) (node (lf 1286173) (lf 14295867589) (lf 13503584176538449985582) (lf 12885884992)) (node (lf 123708011454617) (lf 6510223377) (lf 140754468831452) (lf 123708011454617))))) (node (node (node (node (lf 286727) (lf 1335331) (lf 1728595) (lf 572024230804963390)) (node (lf 9961593105864873607174) (lf 792728653582860428) (lf 14832853147) (lf 3342663)) (node (lf 117110136283283) (lf 12416614552) (lf 53332689952801) (lf 105563317338136)) (node (lf 414348759850450956) (lf 1630279) (lf 7449976913) (lf 1695811))) (node (node (lf 4630585349) (lf 3020202019) (lf 51132995625029) (lf 141304157438144)) (node (lf 5436088337) (lf 11879702695) (lf 53332555702301) (lf 3277151)) (node (lf 2080579607) (lf 69823350956063) (lf 1941701) (lf 13087506460)) (node (lf 6375858207) (lf 1679555) (lf 2023603) (lf 1695816))) (node (node (lf 73735) (lf 3154436131) (lf 990909030104334484) (lf 3260687)) (node (lf 369309464572100627) (lf 3288702993) (lf 123709890928797) (lf 10201653272)) (node (lf 17593863946248) (lf 4362469408) (lf 7449960491) (lf 13892943916)) (node (lf 53330676293663) (lf 3984911095072614285324) (lf 8523849851) (lf 17046683727))) (node (node (lf 1155085) (lf 7181000739) (lf 119311441764505) (lf 3277089)) (node (lf 15944596496389) (lf 101716973740197) (lf 69825498701855) (lf 1695879)) (node (lf 1269787) (lf 680003) (lf 139104127639725) (lf 12080578612)) (node (lf 106113677910173) (lf 1695943) (lf 8389607532) (lf 139654889193596)))) (node (node (node (lf 1204357) (lf 2886000675) (lf 6107619411) (lf 9445881521099734106334)) (node (lf 1695889) (lf 1062946280693858444) (lf 9224371956933029675162) (lf 3260747)) (node (lf 99516071190661) (lf 8187789338) (lf 53332622835744) (lf 10201194520)) (node (lf 990879889489084564) (lf 44535120453701) (lf 7382859824) (lf 14228676692))) (node (node (lf 2508919334607006007301) (lf 3557072901) (lf 50583239802948) (lf 3219847)) (node (lf 10805715081) (lf 12819226795) (lf 68725718556701) (lf 3309923)) (node (lf 84023517438318590189256710) (lf 8523341871) (lf 15839297700) (lf 116558702215196)) (node (lf 12819112095) (lf 1925327) (lf 137455463973042) (lf 983112))) (node (node (lf 1122439) (lf 3288653861) (lf 531476438915366982) (lf 3277077)) (node (lf 10403111059) (lf 4362477585) (lf 139103053717709) (lf 11543830572)) (node (lf 119307280507029) (lf 106115288670369) (lf 1126030764565946538) (lf 11543707692)) (node (lf 35736342732817) (lf 14832738501) (lf 8523833451) (lf 14228062292))) (node (node (lf 42333143932933) (lf 129204227498147) (lf 119311374647448) (lf 3309861)) (node (lf 46730922074117) (lf 101167217918100) (lf 105785658223678075989245982) (lf 14362402902)) (node (lf 6107160603) (lf 1728707) (lf 139104127393965) (lf 13087801408)) (node (lf 123708011454623) (lf 53331750395977) (lf 141304224768221) (lf 123708011454623)))) (node (node (node (lf 1335431) (lf 11208532131) (lf 14430150867) (lf 9445881518900173848766)) (node (lf 1695903) (lf 7449485359) (lf 53332555816989) (lf 3342673)) (node (lf 117108525670533) (lf 532543) (lf 141302345474209) (lf 123155503644696)) (node (lf 1302559) (lf 40136872591368) (lf 1007735) (lf 15033983072))) (node (node (lf 10000375941) (lf 11611185315) (lf 119311307530437) (lf 3285391)) (node (lf 14027071633) (lf 3288719405) (lf 123709890978005) (lf 3211631)) (node (lf 963857191877664902) (lf 140200686117039) (lf 135255903748262) (lf 138548935098396)) (node (lf 14966579351) (lf 1053962173398220994) (lf 991351) (lf 14228774996))) (node (node (lf 1122313) (lf 3221536804) (lf 119311441649815) (lf 3326231)) (node (lf 7748434236364146507923) (lf 105564995960976) (lf 9298167940976811344076) (lf 12886007872)) (node (lf 119309428007061) (lf 1153027620231119024) (lf 68726792478765) (lf 12080144436)) (node (lf 53328528744465) (lf 15906480269) (lf 1007707) (lf 14362280022))) (node (node (lf 95118293049477) (lf 59926403964965) (lf 6376104027) (lf 3350935)) (node (lf 46732801122309) (lf 4228177943) (lf 140202833862815) (lf 1106040)) (node (lf 120407060603027) (lf 46734412128261) (lf 7449960495) (lf 116561118134336)) (node (lf 123708011454621) (lf 6510223433) (lf 140754468946156) (lf 123708011454621)))) (node (node (node (lf 873787397950718084) (lf 12013854883) (lf 14430134419) (lf 141304358772929)) (node (lf 2214731785) (lf 4228243495) (lf 53332555767885) (lf 3277149)) (node (lf 7822230220957683957892) (lf 4362592303) (lf 9445746397716005126304) (lf 94568469331996)) (node (lf 6375612447) (lf 876621) (lf 811091) (lf 16913031292))) (node (node (lf 13221666949) (lf 11611185285) (lf 121510330671253) (lf 3244301)) (node (lf 1812111379) (lf 4362477613) (lf 121510733455517) (lf 3252619)) (node (lf 13745439023113) (lf 35738356162593) (lf 8255283307) (lf 11543273516)) (node (lf 35736342749213) (lf 7315529805) (lf 2089207) (lf 983119))) (node (node (lf 40133852274697) (lf 1400875) (lf 9076770979996205891734) (lf 3326235)) (node (lf 46730922074131) (lf 1482805) (lf 53332690034775) (lf 589831)) (node (lf 7969822190145161576596) (lf 1153027619828400288) (lf 68726792233005) (lf 13893009460)) (node (lf 87046200935750735069642768) (lf 647239) (lf 17114816747) (lf 138553498501216))) (node (node (lf 139271) (lf 95119232770189) (lf 4501428942933745877018) (lf 3342661)) (node (lf 99516071190675) (lf 7919157270) (lf 8265145767599913156766) (lf 17046757502)) (node (lf 18143888236565) (lf 117111747289221) (lf 17114718443) (lf 138551351017536)) (node (lf 123708011454609) (lf 101553310987325458780586000) (lf 2089087) (lf 123708011454609))))) (node (node (node (node (lf 286739) (lf 2617548835) (lf 5839167571) (lf 572024230268092478)) (node (lf 1187975) (lf 1062946280693907620) (lf 14967070875) (lf 3162443)) (node (lf 86321931657349) (lf 12886417560) (lf 53332555735073) (lf 10201096216)) (node (lf 88521223348365) (lf 12027628456416746422278) (lf 7449976881) (lf 1597519))) (node (node (lf 2483200005) (lf 3557072931) (lf 51132995624981) (lf 3162371)) (node (lf 2951695242168969035784) (lf 12819243183) (lf 68725987057693) (lf 3318163)) (node (lf 5838675991) (lf 516143) (lf 1941669) (lf 10469572636)) (node (lf 3468267126628559306774) (lf 1794253) (lf 2056403) (lf 14227767368))) (node (node (lf 188423) (lf 319523) (lf 990910679573102740) (lf 3293455)) (node (lf 10134659219) (lf 4362477585) (lf 139103322218701) (lf 10469212167)) (node (lf 17593863929864) (lf 106115691389105) (lf 7181459499) (lf 116559775957036)) (node (lf 18143888220177) (lf 14027432133) (lf 8389615723) (lf 17047347326))) (node (node (lf 24740957921293) (lf 10994736874783114616866) (lf 123709622509721) (lf 3326241)) (node (lf 29139004497941) (lf 101716973740181) (lf 69825364451415) (lf 14227767303)) (node (lf 2080612379) (lf 811075) (lf 16980484301) (lf 138550545711156)) (node (lf 123705863954589) (lf 1827023) (lf 8389607516) (lf 123705863954589)))) (node (node (node (lf 1335429) (lf 6644097059) (lf 5839151123) (lf 9445881521099734106302)) (node (lf 1302663) (lf 3288719403) (lf 1810525) (lf 3293515)) (node (lf 117108257235077) (lf 8187625498) (lf 53332488618016) (lf 13892780056)) (node (lf 990879889489084556) (lf 40136939708425) (lf 60480387940400) (lf 14362001475))) (node (node (lf 10000343173) (lf 29140078338053) (lf 50583239802900) (lf 3227907)) (node (lf 11879456905) (lf 8781505959783715651750) (lf 68725718491165) (lf 3342691)) (node (lf 118207768879251) (lf 8523341855) (lf 1958087) (lf 117658213859356)) (node (lf 10671579287) (lf 1794243) (lf 2023543) (lf 16912449608))) (node (node (lf 1237127) (lf 2617548809) (lf 531476438915366934) (lf 3211543)) (node (lf 12013723795) (lf 106114751783085) (lf 121510330736797) (lf 12080021511)) (node (lf 119307817394327) (lf 141300197695665) (lf 1941613) (lf 138550008840236)) (node (lf 53328528777233) (lf 13758931085) (lf 8523833435) (lf 138552693194836))) (node (node (lf 42334217674757) (lf 128654538801323) (lf 123159866687640) (lf 3326245)) (node (lf 46732801155093) (lf 828761849185206420) (lf 123710025195735) (lf 15033171975)) (node (lf 10404368998033204142098) (lf 1613893) (lf 1135037413930401964) (lf 12885491776)) (node (lf 106113677893785) (lf 5436448841) (lf 139105067180253) (lf 106113677893785)))) (node (node (node (lf 1335443) (lf 11476967587) (lf 14698586323) (lf 9408965512754617893054)) (node (lf 1695919) (lf 3154468903) (lf 68725718605909) (lf 3195219)) (node (lf 117110136348821) (lf 4362592303) (lf 9445746397716005191888) (lf 10201530392)) (node (lf 2214846491) (lf 43985364631560) (lf 974947) (lf 983107))) (node (node (lf 11074117765) (lf 12148056227) (lf 121510330785989) (lf 3293443)) (node (lf 14027202705) (lf 4362477615) (lf 139103322218715) (lf 3244399)) (node (lf 963857191810515078) (lf 140200686117023) (lf 1925227) (lf 139648446742556)) (node (lf 14966841503) (lf 1679437) (lf 8523800663) (lf 14362992726))) (node (node (lf 1677795333) (lf 2550431752) (lf 9076798002144061571270) (lf 3195163)) (node (lf 1220629) (lf 12148170915) (lf 8265136760400524181660) (lf 1597447)) (node (lf 119309428072601) (lf 1153027620231119008) (lf 8389501005) (lf 13087703092)) (node (lf 53330676293657) (lf 8707854109071898083468) (lf 17114833147) (lf 138552827412566))) (node (node (lf 112711552966797) (lf 59926672416805) (lf 6241869907) (lf 3178821)) (node (lf 83417800140907063963435012) (lf 4161060886) (lf 140202699612375) (lf 16912449543)) (node (lf 86871888846994) (lf 11953832472922519257092) (lf 8523735087) (lf 117660629778496)) (node (lf 106113677861009) (lf 53331750363153) (lf 140754468946140) (lf 106113677861009)))) (node (node (node (lf 1089541) (lf 12013887651) (lf 14698569875) (lf 141304224555201)) (node (lf 3288473609) (lf 7449468967) (lf 68725987057749) (lf 3162463)) (node (lf 1237015) (lf 4362592287) (lf 9445746397715736690848) (lf 98966515908636)) (node (lf 2080595991) (lf 876635) (lf 67078128943186) (lf 17046683715))) (node (node (lf 13221798021) (lf 12148056197) (lf 990910679573217476) (lf 3162383)) (node (lf 5570207763) (lf 3288702993) (lf 139103053766813) (lf 3187075)) (node (lf 18143619751945) (lf 4362584112) (lf 7315742763) (lf 13087637548)) (node (lf 53328528793629) (lf 6241755205) (lf 17114783959) (lf 1695864))) (node (node (lf 4899086345) (lf 3154485291) (lf 9076798002144061472918) (lf 3178785)) (node (lf 29139004465171) (lf 434212) (lf 69825498701915) (lf 1105992)) (node (lf 7969822186296669536392) (lf 1597507) (lf 13429788191944845393964) (lf 116560312827956)) (node (lf 87046201075363972919820312) (lf 778319) (lf 17114816731) (lf 139653010145376))) (node (node (lf 253969) (lf 130303739125901) (lf 14967087323) (lf 3211591)) (node (lf 117108257235091) (lf 64875347099670) (lf 9371954918371161129118) (lf 85772107743256)) (node (lf 51129505521691) (lf 13758931077) (lf 140203773485231) (lf 139650862661696)) (node (lf 8264866511433774596240) (lf 123709085556881) (lf 69826438225983) (lf 8264866511433774596240))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc543f3c2c3067d 0xfc4252850e8fd3 0x4ac18f82fa8fd7 0x12fc26983b48fdb) (w 0xec61d8801c8fdf 0x1a2a3f8c5cb0bc9 0x241d0862f0d7a 0x12dc26383b48fe7)) (q (w 0x12ec26683b48feb 0x1fe620d84608fef 0x24317c6310c5d 0x18ac36086408c63) (w 0x59c3fdc009010a 0x6140c1806b02d2 0xa2410b82708307 0xdbc2184217851a))) (q (q (w 0x1ff611482de8513 0x18ee042863b0c91 0x45c17846498d0a 0x7e60fc80988fff) (w 0x1102400c4ad0bcd 0x1792401c0ff0832 0x105422b48058a9e 0x202626885f8900f)) (q (w 0x202e11b823f0039 0x4ca406c1c90689 0x16b2407c1af019a 0xe0429648118b82) (w 0x12840e8850a9027 0xcec2fe8622902b 0x41417648178a02 0x105422e481985b2)))) (q (q (q (w 0x20762eb85f49037 0x110240fc4d10bed 0x1b043444821898a 0x208e04283a10c82) (w 0xbb2412c32b0c09 0x1de2413c1110b4a 0x1ed404c48298c32 0x1e3400e482b8dd2)) (q (w 0x20b62d485f88f1b 0xbb2417c5690be9 0x20ce16c883181fa 0x193c32bc6c10cad) (w 0x20de2508432906b 0x202a41cc5bf08b5 0x20ee17582ed01fa 0x1fda41ec4070861))) (q (q (w 0x20fe2fa85fb0bb2 0xbaa420c4170881 0x12840c2484385ae 0xa9c0d68098830b) (w 0x211e2e585e6908b 0xbaa341c6b90d05 0x8cc17848498466 0x213624f850e9097)) (q (w 0x213e19a83370131 0x21462ec85db0769 0x56a429c4e10c09 0x1054220485583e2) (w 0x216608584d110af 0x216e27985bf0c21 0x1a241d0485d8c32 0x207630d881c8d13))))) (q (q (q (q (w 0x217e2dc832b05f5 0x181a430c5d10615 0xe4a303c6090b2a 0x113a304c3950142) (w 0x121c27f4863880e 0x17142f248658362 0xb341fd859290cf 0x21ae360862a90d3)) (q (w 0x21b631486870741 0xddc34386bf0ced 0x21be08784428d0f 0x1112438c417087d) (w 0xdec21f4873882e 0x189c35f864a90eb 0x26207cc00901f2 0x1841fe464b8166))) (q (q (w 0x18a432f869303ba 0x96c14e80850c7e 0x21ca314c0a504aa 0x10e41c148738976) (w 0x11c02482fc90ef 0x21ee2ac87f090f3 0x17ec2fa85d90fe9 0x21f61fa83968feb)) (q (w 0x14d20fcc1eb03f1 0xe4c2b8887f870a 0xc5419f48818b22 0x221603081429107) (w 0x1ec20d7c1af02f1 0x86c1384887910a 0xc9c17c48898556 0x1904042888b8492)))) (q (q (q (w 0x16d4004862b0c5a 0xa32316c121024a 0x18d4346488d80ee 0x1a3634e86358742) (w 0x14b2447c22b04b5 0x35c170489186f6 0x64a44ac7691127 0x225e0f785fb07aa)) (q (w 0x1d4416181b90689 0x21441ea856d0326 0x1e842ec87c70fde 0x1ff43a848998bae) (w 0x1dfc44c85fa9137 0x1cdc38d87ef112e 0xb8406b80f301de 0x1e843e388510bb2))) (q (q (w 0xf3c29648978bae 0xb7c0c98223113b 0x3bc38d81f1113f 0x228619d862305c2) (w 0x3bc38d81ef113d 0x227e450877f05c2 0xa2c0b2825d061d 0x228e03b81911143)) (q (w 0x1e843e3889f10a1 0x225c2f685eb0bae 0x229607782e2913f 0x229e111836f0a59) (w 0x227c06b82e3107a 0xb8244bc8970bd6 0x22a639b889f81e6 0x1da244bc5d7112e)))))) (q (q (q (q (q (w 0x85a454c5d71152 0x22e201808b016e 0xa3406b83530325 0xf5c1b785290862) (w 0x1ff43a880770116 0x3bc218408b8f8e 0x100e03b819287af 0x226a455c0d70325)) (q (w 0x88c06b88991146 0x21442e182df05c2 0x1e842ec87c70fde 0x5e40c648998bae) (w 0x5340a7812f1137 0x13fc22b846108e2 0x176c2eb85a70b42 0x11840988470829b))) (q (q (w 0x53e2d385a108ae 0x228e06b822305c5 0x53c43288950319 0x17ec30f814d03ca) (w 0x1e843e385d90fde 0x10a4171414d8bae 0xdbc296808b0446 0xfd40a683850726)) (q (w 0x21442fd861f0fbe 0x1fbc44c877f0846 0x1f643d087c70bb2 0x1ec43b488a9112e) (w 0x1f1c42885670bae 0x64a045c5d70f42 0x1840a3414d83de 0x6ba44ac1cb029f)))) (q (q (q (w 0x75c0a040cd819a 0x225e02a825a835f 0xd0244cc5030281 0x1a2c1d048a98392) (w 0x22be1fa850e915b 0x1c6a41dc5a91075 0xbb441d80d7112a 0x22c637e87a10b52)) (q (w 0x1dfa459c0e91129 0x22cc38d83010fd2 0x14b411d87511162 0x1fbc1e687df0e6e) (w 0x22c2ec85fb0fea 0x1e843e388510ace 0xaf41a247ef8bae 0x8ec44e828c8feb))) (q (q (w 0x22c615882bd0ea2 0x220a45ac23b05e1 0x21442b3808b1162 0x22c62eb87a10f8e) (w 0xc041cc80610e35 0x16a429682eb06de 0x1c6c180883a916f 0x1d44160825b00c2)) (q (w 0xfd445b82230476 0x22c43bf861f0fbe 0x21442b3808b0dfa 0x1fbc2eb87a10f8e) (w 0x1fbe203842e8117 0x1ec241dc05b0c59 0xd12045c5d70116 0x1afc31f48b183a2))))) (q (q (q (q (w 0xa2a45bc0850d26 0x6c40bc48b980ee 0x22ee1bd84448363 0x20fa45ec11105d9) (w 0x22c3e888510ace 0x20fe2eb87c70f42 0x202a320c6410109 0xb843b4480b820a)) (q (w 0x111406b880b117f 0x1bf42d3837b0a5a 0x22c3e887f710a2 0x175c3e385d90f42) (w 0x143a3fbc83f0bd6 0xb3c04c480b8396 0x16ec17d485185a2 0x1182461c1271183))) (q (q (w 0x153c29648c589b6 0x10cc2f1836f118f 0x232e1fa83989193 0x4843fd48cd80c2) (w 0x166c21748cf824a 0x234e24f842e91a3 0x235617785ab0885 0x235e22185ab05e1)) (q (w 0x123246cc3f7072d 0x153c2fc48db8976 0x1a4634883a091bb 0x179a46fc0e7028d) (w 0x238e2e588e1894e 0x1114223841508dd 0x117c20d84fe91cb 0x4840a148e788ba)))) (q (q (q (w 0x23ae093814291d3 0x2233dc6bd0cf5 0x1812313c6bf0c4e 0x136c22d48ed8b8a) (w 0x47c22d48ef823e 0x23ce2e285e691e3 0x114247ac3f50b25 0x166421748f7880e)) (q (w 0x179c2cd842c91f3 0x18542d0861291f7 0x18562ac85e88c27 0x23f6240847f08ad) (w 0xd6247fc4070859 0x24064278099059e 0x135226cc17b09b1 0x153c2f1490387a2))) (q (q (w 0xfec1658590920b 0x191635c8644920f 0x117a343c6870741 0x147a22cc4590b46) (w 0x164222fc3e707c6 0x183a28fc3eb0ae2 0x1afc32f49098afa 0x2140ed890b8c7e)) (q (w 0x243e2478846921b 0x14d2488c5a508c1 0x14d2489c5c10ae2 0x136c22c49158b82) (w 0xe3422649178dda 0x242c042438d8a12 0x246626d85089217 0x208a48dc2431229))))))) (q (q (q (q (q (q (w 0x116a273c4e909ce 0x8742d6491d8b82 0x248607782e0923f 0x1842491c5c50bc5) (w 0x1962241c48308fe 0x18be0b780090c5e 0x19662b585630769 0x882492c49f108d)) (q (w 0x38c3fd492784da 0x18e433a86ae9253 0xbf2495c0090a46 0x5bc187492d8486) (w 0x1dcc3b68658925f 0x82c29d87f28cb3 0x172c2cf85e505be 0xb8407a80e3084e))) (q (q (w 0x1c12498c4a9092e 0x24c447949339242 0x22840c749318b62 0x211605988449143) (w 0xa1a49ac49f0bc5 0x1af4355493784da 0x1a2e1d085230d16 0x164c2b982cb1045)) (q (w 0x35c17149398b16 0x24f61b3859e9277 0x24d2315c62b0011 0x166c1b7893f918e) (w 0x234e24f88d30866 0x95a4a0c40b0b3d 0x21ac32749438056 0x212435c12d0012)))) (q (q (q (w 0x14e430046458c8a 0x101c093844e928b 0x184c28f851c928f 0x147e427861d09ea) (w 0x2192407c04f101d 0xdac1c5486587ce 0x13f61f384fc8717 0x10822c1c3e90b05)) (q (w 0xf9c27f442186da 0x92e028824a89ff 0x4ca09ac04f0269 0x13c09b4133809e) (w 0x10061f18400826f 0xe0a031c04d00c5 0xb5c424438386d2 0x4b6023812c9093))) (q (q (w 0xe1a1fec3db07f9 0x12c1c443878096 0xde61b083788713 0x13b2275c3df09d5) (w 0xf842bd44ed87be 0xdde1b083768af7 0x104a1b3c3670a45 0xb5c425441386ca)) (q (w 0x212e1b488768a47 0x1fb243bc41711b5 0x3cc0c247ed8b76 0x233e02388ce830b) (w 0x22314c3db0c51 0x18cc00446398c72 0x2631b80088c67 0x21231bc6430109))))) (q (q (q (q (w 0x191c042463f8c7e 0xe8634783a0810b 0x104a321c6970825 0x1abc1b344138d32) (w 0x1a3e35583668c8f 0x1a7a1b3c6ad06cd 0x1afc31f46978d7e 0x19e636086788c7f)) (q (w 0x18aa34cc6c10d65 0x1b04344462b8d82 0x190e36086428d13 0x1942340c6bd0d01) (w 0x1af433546518d7a 0x1a3e35e868e8cd7 0x22319c6b90c65 0x1a9c04240098d4e))) (q (q (w 0xe8635383a0810b 0x197232ac6750ca9 0x19d4333465d8cea 0x19be33a866e8ccf) (w 0x18e2339c6750ce5 0xda400e46398cea 0xe961d2801c86d3 0x721b6c36d0039)) (q (w 0xdac00e435f86be 0xebe1d7801c86d7 0x7233ac6d70039 0x1e2400e469f8f0e) (w 0x1aae3c1801c8d4f 0x72356c73f0039 0x1c9400e46af8f42 0x1ae63c8801c8d67)))) (q (q (q (w 0x7235ec7570039 0x1e6400e46bf8eda 0x1b5e384801c8d83 0x72384c79d0039) (w 0x641da401d8f2a 0x4600883b48033 0xed200dc01b0769 0xd8c1c343b58db6)) (q (w 0xe261b18388870f 0xe221c3c3dd070d 0x1b94353438987ba 0xe2e1f2838a8d4f) (w 0xdaa1afc6d906bd 0x10c33a436b80a6 0x1a7e371869e8ceb 0x212a1dac6e50769))) (q (q (w 0x176c43b46db807a 0x1aae36f86aa8e4b 0x1aba356c6cd0d59 0x1b2435946af8dfa) (w 0x1ae637686b88d67 0x1af2364c6e90f19 0x1b5435f46bd8da2 0x1b0637a86c08d7f)) (q (w 0x1c2236bc6c50dad 0x1bc400e47098df2 0x1bc62dd8946803b 0x18a2316c0470c59) (w 0x6435f46298336 0x1d5e01c80788e7f 0x1b223b6c3690889 0x16ac22247838032)))))) (q (q (q (q (q (w 0x56423281368f0f 0xf3c222478982c6 0xd7c34f87fa8f1b 0x1e462be854c8d3f) (w 0x1e5615d85511045 0xc2a3ccc5a70881 0x92412f82f90b2a 0x1e862dc82f88f3b)) (q (w 0xe22425c08905a5 0x95a324c3dd0c92 0x96243bc247044a 0x236e46782490566) (w 0x10ca4a3c2c10b25 0x91c467494986e6 0x15c17c879d1297 0x97c3fd479d80b6))) (q (q (w 0x6c00c86c084bf 0x253e23d862e929b 0x2184186860504c2 0x13aa4a8c5b90ba2) (w 0x136c28549538d4a 0x252e124894a92ab 0xdcc02c822b0059 0x1e0a016c0f100d6)) (q (w 0x18443e47838036 0x1f7c4a587a090fb 0xbe24abc7930f72 0xf6c1b0894b11f2) (w 0x255c250850f0866 0x51c0a0805700b6 0x6435948f981d2 0x6436b49578036)))) (q (q (q (w 0xc5445449598036 0x257638b873312b7 0x217c4afc94b05f1 0x164a4b0c32b0b72) (w 0x20d409649638a9e 0x1ab241ac0c102de 0x424b2c0190036 0x17ec2ec85db0ada)) (q (w 0x19c413349678bee 0x25ae2a289698012 0xbb24b6c3f11045 0xe624b7c2d90202) (w 0xb5c384497186e6 0x254403f896092e7 0x44c08086c092a3 0x16a414185f892eb))) (q (q (w 0x25d417682f30326 0xc1c4ae89779092 0x25763f087650676 0x25764ae87e90e99) (w 0x25724bcc2c9067d 0x25763e687171242 0x25ee2dc824905f1 0x1dcc4b3801b0e7d)) (q (w 0x176c2fd856d0aca 0x4435f49678bee 0x1af24bec01b0032 0x25fe00d80190022) (w 0x96a4c0c40b085d 0x444b249838596 0x14040e588f892cb 0x102c09080c491f3))))) (q (q (q (q (w 0x26162b4874c818b 0xbc4446801b12e9 0x1dc4a649878f7e 0x261c17482390326) (w 0x16a43df8977069e 0x25de2fc85db0bb2 0x25dc39988b30f59 0x187c3ed874d130a)) (q (w 0x96a4bbc77b0eca 0xdd41e2498580c2 0x1a441f8849d00de 0x217c09289610c76) (w 0x16c0ea814680df 0x29a037c06f06eb 0x2584032898787f6 0x3b409d813d0326))) (q (q (w 0x137c2b9806f01ae 0x1e5c42f86050c06 0x25ec2dc87bd0de6 0x51a037c2c10ba2) (w 0x3a40e581410f3a 0x1394411479d8b72 0x11c422d498989be 0x1f5408f84db1317)) (q (w 0x1684461885f0c0a 0x1bc2a785f90b4e 0x1e5c4bb879d0e66 0x1f8c2e885b90f7a) (w 0x1dec30f87db0c36 0xc42037c7cd0e2e 0x196c3cec26702de 0x25de04286450ce2)))) (q (q (q (w 0x25dc03681cb0309 0x4842e889611312 0xbe4123885f024a 0x15cc1ba84df0b72) (w 0x1bcc3cb86050c06 0x17444bd85b90f7a 0x1f6c03787fd01de 0x1dec30d861f0fc6)) (q (w 0x2532036c7170f9a 0x6162b3806f8022 0x17dc2fd85d90bb6 0x17da036c06d0f7e) (w 0x2636045894d8c36 0x1f34036832b0fc6 0xe1a036c95d0ef6 0x1f824aec6370d02))) (q (q (w 0x16dc429406d80da 0x263e1c2839290a7 0x15cc344499186de 0xfdc1f689889327) (w 0x89c116892887db 0x265624e86909253 0x174442949978922 0x3a4250842e9333)) (q (w 0x25fe3ae897e9337 0x26762e8831b10a5 0x267e2b3856112fd 0xc9619183250c6d) (w 0x50a4d0c2291309 0x255a4d1c047008a 0x1dcc4be49578022 0x269618d88a892fb)))))))) (q (q (q (q (q (q (q (w 0x17e23c1c0110f05 0xb524d3c5d90ac2 0x12324d4c0930112 0xd124d5c16509b6) (w 0x159c2fd49ad8592 0x26c61978604935f 0x26ce2048491085d 0xb244dac1d70689)) (q (w 0x26e611c82f2936f 0x180a4ddc50108e1 0x1744196c32d0aee 0x16341f88992937b) (w 0x156c34449938b26 0x26fe16089930aa6 0x27062e884e51361 0x261e02d82cb130d))) (q (q (w 0x180249ec3651279 0x18ba4e1c3e107be 0x242c0f049c58182 0x66c0ce8604938f) (w 0x10c41df83769393 0x19dc315840b085e 0x26c24e5c63f0c82 0x27124d8c5d10346)) (q (w 0x82418749c588f6 0x273e0ea8986939b 0x17f44e8c5010c45 0x102423a842e93a7) (w 0x1fbc1df883c93ab 0x191434486a509d6 0x205c4de85730c82 0x1d5436786031386)))) (q (q (q (w 0xc6c30289d51242 0x50240bc5b10ba2 0xd0a4ebc1c10346 0x205a4ecc2c703a6) (w 0x27642e8860513ae 0xd0a40bc5b10636 0x26fc32043438592 0x15cc12488f912ee)) (q (w 0x484001876313aa 0x187c302860305f2 0x1d4c195885f12c2 0x270c2fe82e10eaa) (w 0xe2d889a30ba2 0x17444e489b10281 0x23e440b800291f3 0x1a8427540038b62))) (q (q (w 0x89c11688c30c56 0x1d8a40bc2e3127a 0x275440b87530c3e 0x74c19581210c0a) (w 0x16c1ba8143028e 0x17444d188f90006 0x1944c340038b62 0x1d4c30f87630326)) (q (w 0x217c4b089d90276 0x3b43aa871f0656 0xc06b80ef01d2 0x1b42d885d11386) (w 0xe5c09183888007 0x1a04030888507ea 0x190431b89cb0c56 0x17e2091c93d1346))))) (q (q (q (q (w 0x261e3a888178ad2 0x261c30d88170e75 0x186c3a949878ffa 0x261e4c389bf8ed2) (w 0x275e15b8317067d 0x7060e083190681 0x276630c89b70ec5 0x22c4c382e10ed2)) (q (w 0x1da44ec89be930f 0xe001898701de 0xd8449c89450d11 0x10c424e85070a06) (w 0x24e64d989c3085e 0x5bc4a2c32b0619 0x195c0e589390816 0x17444e189bd0c82))) (q (q (w 0x16c44d989a311f2 0x51c02b89609273 0xd941b08430930f 0x24e649c8986937f) (w 0x16c44df85d11386 0x27664ea84ea930f 0x174419588c30c0a 0x277611d874a93b7)) (q (w 0x5ac24c89d508f9 0x151c187447d8812 0x23e44ed44998d12 0x26f432286a50b62) (w 0x23e42e889c31346 0x272a2a3c9870b62 0x26524c3c9bf000e 0x1a844ed49958c72)))) (q (q (q (w 0x10cc1e1855e93b7 0x1a64315802b0456 0x81c4df812113b6 0x9642c8825b0a72) (w 0xdd447c89a30b26 0x51c05280a30286 0x151c34cc5b100b6 0x18d434e84b28a8f)) (q (w 0x10bc1df843093bf 0x1c000812293c3 0x27840b784988247 0x26cc4df899b0b3e) (w 0x127428444998cae 0x91c109499b87e2 0x20da109c16f139a 0x99410988b306ee))) (q (q (w 0x268c4d989bf0c56 0x250c21942138cae 0x162c186850705ea 0x5bc187853f0a8a) (w 0x15c0a181470396 0x13b44cd86890426 0x26cc24c859d080e 0x19dc09189bf0cae)) (q (w 0x191435286410c7e 0x278434441239346 0x48c2cd85d30427 0x268c4d989bf0c82) (w 0x1f1430d87708247 0x150429d858c84cb 0x82c12a44998d16 0x96a4a1c2450b3b)))))) (q (q (q (q (q (w 0x1262015c0570056 0x27842cf82b91286 0x273224cc9b3137e 0x1841bb883702de) (w 0x18e4122825904aa 0x91632e89b3137e 0x9124a1c24904b1 0x26fc348886d0cee)) (q (w 0x23742c642459366 0x9124f1c575139b 0x13b44a1899b00ae 0x26cc24c84070816) (w 0x91635082b91346 0xfd412c829f0b21 0xdda24cc2b900c2 0xac343499b8cee))) (q (q (w 0x9142cd843113c2 0x126415c89b3137e 0x164c1e08432848b 0x91434483f1093a) (w 0x99409182b913c6 0x9164d989bf0116 0x26fc4afc31512bd 0xf6c1ef850c93c7)) (q (w 0x15c4f181ae93cb 0x9140eb89e5028e 0x174c343843083af 0x12744df830d0b36) (w 0x68c0cf80570a16 0x53c0a081470342 0x26cc0eb80830386 0xdb42d640838b6a)))) (q (q (q (w 0x9160cf830c83af 0x1a4c2a783fd0b25 0xd0c18b863f0bf2 0x1a1e4d182c9029e) (w 0x164431482750abd 0x11e42bd830f0b1a 0x1ac435d84b3073e 0xc5c31f80850d36)) (q (w 0x15d431a46298592 0x12ce259869d0c8a 0xa6c04286bb0af5 0xe7c23c869b8622) (w 0x17e42a7858d0966 0x278434381c90c52 0x22c2ca8599085e 0x18a64d182c9137e))) (q (q (w 0x12ce16484b31399 0x17e42a7869b0b19 0xe7c2ea8479062a 0x26fc045842f0966) (w 0x221234dc1c90592 0x268c31f899b12be 0x5ba34ec2c90056 0xa6c34883110cba)) (q (w 0x17e42a7858d0aea 0x12cc219869d062e 0x1a6c2cd84090816 0x26fc04586870392) (w 0x72631489a30592 0x10ca259c20d04a9 0x164c314c3bb0772 0x7242fc854f0d0f))))) (q (q (q (q (w 0x16420e4c2c90116 0x72434dc3db07c2 0x1dfa0e4c2c90382 0x187c3ef469d9052) (w 0x72434e48298c36 0x51a041c0831052 0xdd4414869d03a6 0x1b42a3808300b6)) (q (w 0x72618382f28107 0x194141827b0e75 0x1c840e481930446 0xb6417845478a9e) (w 0x148c14180750d5e 0x151c30d87b092bf 0x164c1fa808b0bf2 0x26dc2fc854f01ae))) (q (q (w 0x64a2a3c08b01d2 0x72439d899b8506 0x257c0c949cd8e42 0x273430d87370ea2) (w 0x257c160854692bf 0x35c04589b70bf2 0x1244285454781d2 0x24f44e1896092bf)) (q (w 0x15cc4ca49e38ba2 0x1644287820709be 0xfec12d82590a1a 0x1f402d81d50596) (w 0x17444e1893d13c6 0x18412b49958b62 0x17642ed873e93c7 0xdc2fc852300ee)))) (q (q (q (w 0x7244e6873b0326 0x151a39fc7210ee6 0x151e07680dd132a 0x1aec1fe839d0af5) (w 0x11431f80850d26 0x96c12a83db053e 0x88c2c9858d130a 0x2162fc81c90a9e)) (q (w 0x265639886190e6d 0xf5401b809b00f5 0x17e40e480850506 0xb240e089950326) (w 0xde04588290d3a 0xd0c111813f04b5 0xcec18d82c90392 0x26143b7408581ae))) (q (q (w 0x27360e48223132b 0x279630f879312c1 0x279439f82c11399 0x17444e180d7010a) (w 0xc6c3f340858b62 0x164c1fc87aa8e7f 0x16a430f85f90a9e 0x96c11182f10392)) (q (w 0x35c042805b0596 0x3a40768547006e 0x1b4001808301ae 0xc5c18c89868007) (w 0x102c21785070686 0x164c1fa88690002 0x7141a140378592 0x237401b40838632))))))) (q (q (q (q (q (q (w 0x22b201bc70d0d86 0x18ac31886410aea 0x40408986d6810b 0x1c0410682788687) (w 0x88c032828304aa 0x153c1a181c90326 0x8c12c4279840a 0xc54188450784aa)) (q (w 0x1a240b785d30a8a 0x141c14f86410cae 0x164c2c683f1010a 0x17e42a7827910d2) (w 0xb844d98703006e 0x20c38686c30e0e 0x1c1416488b10dfe 0xa0c13d8700806f))) (q (q (w 0x64c2a7822300ca 0x1902042c5f90392 0xd14113862b03b2 0xb7c07180f513ae) (w 0xdc06b80850e06 0xb2404188b10dfe 0x186c30c87050e2a 0x1b0c383871b0116)) (q (w 0x27844ef40378e1a 0x9e618d8978810b 0x223400d427b806e 0x7441a045478466) (w 0x264c1fd86408aeb 0x182438548698b26 0xe2411b852d06de 0xedc45689890d02)))) (q (q (q (w 0x1c3436187070036 0x176430f87150e1e 0x261e2a785f90bb6 0xd0c0c680cd1315) (w 0x17e42d385db130e 0x170426d861f0a9e 0x76c28749878e26 0x18fc4c4865f093a)) (q (w 0x261c43482cb0b12 0x181430189990ae6 0x1b0c38386ff0656 0x27044de85d10e1a) (w 0x1c1430f87150b62 0x261e0e7850e8cbf 0x180c2b985851312 0x21a41e0832b0c0a))) (q (q (w 0x174438686c30e0e 0x14b24c5c9c1137a 0x1c0411d89938ad2 0x12841b7898b0582) (w 0x16c44d9865f106e 0x262e382861f0e2a 0x1a443208573120d 0x102c24e862b0c72)) (q (w 0x14b41b784310866 0x88c113822d0ad2 0x1c0c3fe82e30e02 0x1b0c38389b31316) (w 0x16c44e089bd0e1a 0xdc382861f0e2a 0x193c078862a9317 0x2ec26f812d0cbe))))) (q (q (q (q (w 0xbe412386051332 0x1b0c383832b10be 0x1c542d889c10ba2 0x2562078c7050c3e) (w 0x197e38785d90bb6 0x64c03a8077102e 0x1ff407987010dfe 0x262c06b80f10e06)) (q (w 0x1b4001827b006e 0xde0d081408007 0x91c17e813d04b1 0xccc198864081e3) (w 0xb04164873a84f7 0x262e04585f692b3 0x24e24e6c9670e75 0x17444e18699137e))) (q (q (w 0x11f44e349df8b62 0xff42b9814f0d12 0x17442c9858d0c52 0x18ec34a8641137e) (w 0x259c4ac46959346 0x15cc203821292cf 0x181430189d509d6 0x259a109c9bf1386)) (q (w 0x153c34a82b106b2 0x84c189831b0bf6 0x18ec354864113be 0x23e44d189bd0d32) (w 0x259e2d885d11386 0x260a4efc2b106b1 0x24f442f8961027a 0x17dc2d482f10446)))) (q (q (q (w 0x35c2d885d11386 0x17642ed897e9307 0x17ec0c983d50bee 0x3a407689830e3e) (w 0x262c4b380d701de 0x16c0e3814692cf 0x262e15f825a9307 0x27962ec85db12f9)) (q (w 0x259e001896700d9 0x176438780110cbd 0x17dc2b3865f8bb6 0xe00189670bf6) (w 0x18643ba89b70f95 0x1ed43c149678c36 0x26f44e088688f07 0x1cfc3ba861f0f96))) (q (q (w 0x1d1c3c182c108e6 0x153c4d385690ace 0x16c43d9878b0dce 0x151a4f3c9670fa2) (w 0x1b24049808905aa 0x63c080811302f2 0x1e0c3da80770326 0x151c454872c8a8f)) (q (w 0xa322a3c33b0636 0xbac1e789e9869e 0x151c3ba823b0a5a 0x17642ed87830b52) (w 0x1cfc3e845478bf2 0xdbc46687a693d7 0x88c4c287a693db 0x187c3e589ed0a5a)))))) (q (q (q (q (q (w 0x1d1c16089eb0eea 0x259c4f387d10a8e 0x1ff42b487468a8f 0x39c201872c93cf) (w 0x27b4296440381ae 0x1e0c20182e30446 0x1f2c2fc85d90bb6 0x279c13c87750c3e)) (q (w 0x1d7c3e887fd0e8e 0x213a201c9670a8e 0x159c3c1454780e6 0x17ec2fb85d90bb6) (w 0x279e07382e092cf 0xc388840312cd 0x64384400380da 0x100e3e1801b0022))) (q (q (w 0xff24b3c5710a99 0xc1c17548b7916e 0x40438489eb85ae 0x27b611d81c90226) (w 0xcec164880d0e6a 0x15ea4f7c0030e32 0x26c442f49f18d6a 0x27d619482fa93e7)) (q (w 0x48a4fbc1250b6a 0x1eba4fcc3750b6a 0x12663e089f90932 0x1d438449f98bfa) (w 0x1cd416c82d70326 0x27ee06b80e905e2 0x1df430e89f90fb9 0x84e195821293f3)))) (q (q (q (w 0x140432286410d4a 0x16c42e889bd0d32 0x27ec4fc87e50c42 0x1f0437b89f70476) (w 0xc38c87cf13de 0x156c34349ef80da 0x27ee111825a8d0f 0x271c015814f06ed)) (q (w 0x1a44204847d0862 0x18ec34a86770aa6 0x26f434c85010c7e 0x1f9431085b10ba2) (w 0x1f04160868713f2 0xbf234ac6f70f36 0x18dc31689f98492 0xcac4a8462d8b6a))) (q (q (w 0x273c3ee861d0fca 0x3c403286310c5a 0x3b439a81930b6a 0x1a5406b80e901ba) (w 0xb043e0879b0dee 0x1d3c3f489f70efa 0xc38c87cf13de 0x24843b3469580da)) (q (w 0xc38c87cf0d2a 0x23e62d888f88d2b 0x254612d820704b1 0x174c2ea89e10d21) (w 0x27b43a745d38b36 0x24843b3833b0fd2 0x1c64164880d0e6a 0x2786279851c901b))))) (q (q (q (q (w 0x2036001880d0f9d 0x1eba480c51f1201 0x192402b802b072a 0xbec17c82491296) (w 0xb441ac83131186 0x1e6c37b89010136 0x27b637c87c30f82 0x154c21884090d11)) (q (w 0xff402b859306ee 0x27be343814f028e 0x147429084f308d9 0x1a242a9859307d6) (w 0x174c4f789c708fa 0x18fc31d867b0d26 0x174e34386370c82 0xaa43eb84f30c25))) (q (q (w 0x50c04c8359024e 0x26c02d851f109e 0x174a28fc6f90f86 0x27b43a7851f1116) (w 0x1f043cd86f70f9e 0x12643ee877d0e32 0x1f3c38c87e50b6a 0x1ebc1f589708933)) (q (w 0x1f5c4a584f30a3a 0xbe446182fb04a2 0x48c1ac87dd0626 0x1f942da87c10f36) (w 0xb2c15c82b10efa 0x48e38c87cf0932 0x4940a0819b05f5 0x48e38c85b50246)))) (q (q (q (w 0x183c24cc5a905e1 0x240416982a90b7a 0x96c3ee83590446 0x26c02d89cf109e) (w 0x1bdc07886310c5a 0x1be43e187c10f36 0x19407680dd0b6a 0x3a439a80d70326)) (q (w 0x1d3a28fc0ef0ece 0xac416083590a8e 0x27d22a3c6f90f86 0x151c28f85d3824a) (w 0x35c07487350326 0x1f3c3f285b50246 0x24e2091c77d0e32 0x84c3e086990f36))) (q (q (w 0x191435286410ba2 0x1bdc2d889bd0d32 0x19a411842138f82 0x5942e889448a3f) (w 0x35c0748735031a 0x1843d742138426 0x84c4d889c9028a 0x1f3c09185b10ba2)) (q (w 0x252c17d41238e32 0x91c12a421385f2 0x15c4474547844a 0xc40681228cd3) (w 0x16b2001c69500da 0x35c144406d8836 0x208a091c1c90a5a 0x8c2144c9a3137e))))))))) (q (q (q (q (q (q (q (q (w 0x12410386370cd6 0x3b409f825904b6 0x154424b869b0512 0x17942f385590aae) (w 0x7041a281d313ae 0x220a144c2c90b96 0xf842c5466b8592 0x1a4c1fe468787b6)) (q (w 0x1a4e015837687fb 0x1a561b283610859 0x1ee44e1861d0f89 0xb2c0d088228d33) (w 0x3c417c82fd0572 0x1a4431c85b5048e 0x4f609e825681e3 0x18742da89c30f89))) (q (q (w 0x94417f480d8f72 0x271c0cd81990286 0x220e4d182518572 0x223e16580a50b25) (w 0x78434981991109 0x178a349c5b51106 0x251625489398aae 0x84c19486310c59)) (q (w 0x27ac35f462d8b6a 0x25c60e481010226 0x27ae39d87210476 0x1cc408081130039) (w 0xca4193882293db 0x27be02d80570426 0x19dc1bb84310b32 0x27de02b89bf10da)))) (q (q (q (w 0x268c0a781470f46 0xddc165898493fb 0x102c11884310d26 0xb2c4414007800e) (w 0x27bc4a846938b6a 0x268c00386389107 0x1e3378667137e 0x6640b782f50619)) (q (w 0x402b85070286 0x16d43498883000e 0x1a4432e82dd1346 0x20344df886d0cee) (w 0x3c2000c9eb13fa 0x16d449e869910f2 0x406e80ed13d6 0x1544256849f092e))) (q (q (w 0x25142f285e70ab2 0x1a3425840018b96 0x12c62b98602800f 0x208c283c2b91285) (w 0x1841ca466f93de 0x70c09281448d1b 0x27bc0e181468d27 0x16d44e784930cde)) (q (w 0x1f4419588ec8d33 0x1f2c003861d08ea 0x16d445080650d32 0x1ecc3c586e70e5a) (w 0x15442ab854f0bce 0x17942ac87470476 0x23e431d40658b96 0x1f442d889bd1306))))) (q (q (q (q (w 0x129c34887cb0c3a 0x1e2c37380650936 0x15442ab85e70f66 0x1b22032c5cb0bca) (w 0xb5c146852d0072 0xbcc178834f05b2 0x1d1c11d806501ae 0x1dd42f2854f0ab2)) (q (w 0xc2e5866b0002 0xb1c0e983448003 0x1bbc3c9882280cb 0x1bec3cf882283a7) (w 0x15e62bc86028d33 0x14b2406c4090859 0xb5c35748838476 0x8ec03a82f105b2))) (q (q (w 0x250e39b87510326 0x180a4f5c32b0621 0xa243a949ef8656 0x161c25949fd9242) (w 0x2542259c6030622 0x18ec2c3c05b0596 0xa1c11184b3065e 0x64428809904d6)) (q (w 0x81435e817502e2 0x1d6c3aa86cf0c72 0x26f42a7875d0da2 0x23e44ed417182ca) (w 0x5c2135c5b10d12 0x634039807500ee 0x35c06e80ed0326 0x1da40b8c5b104d6)))) (q (q (q (w 0x1c7c3b186910c3a 0x12b424f84970e72 0x1d543ad85590aa2 0x27f449085e50bce) (w 0x18aa135c5cb128a 0x15442f2432f844e 0x3ac19744b38b96 0xb8416f864101b6)) (q (w 0x1dd44eb81c100ca 0xc3414c826680cb 0x19c44568479061e 0x89c1e180090c62) (w 0x211c2f280db01d6 0x172c3fe82e105be 0x1e2c3d9875f0966 0x413581c18dce))) (q (q (w 0x19ac38240018006 0x18e42a8869084d7 0x3d411383c3092e 0xb7c42385e501c6) (w 0x1b5a197c70305c2 0xbc403a82d905ae 0x99c18548f98326 0x26f419589db840a)) (q (w 0x23e438d85b50686 0x1a4411d861d0ce6 0x125c38086ff0e2a 0x15642a884ad093e) (w 0x172c4a285e50bce 0xbca4ffc70d0e0e 0x27fc1354a01847e 0x24c430e871a93ff)))))) (q (q (q (q (q (w 0x1c0c423849f0e2a 0x1b0c386826b13fe 0xc00087110e0e 0xadc191833e8003) (w 0xade24f892284d7 0x23ca191c2f504b1 0x1fc40014931893e 0x25c64b8872093ff)) (q (w 0x156439d823b095a 0x172c2f382dd0512 0x24be205892e8513 0x280e36387231045) (w 0x27de0a3814f13ed 0xa26001828913fd 0x147e12d86270a3d 0x16c165862792a2))) (q (q (w 0x28162da893c93ff 0x66c0cbc1970619 0x1a244fb866103c2 0xe0a330c9bf1346) (w 0x228444689f78072 0x1d0c158823b0a5a 0x10c2450c7290d36 0x99c118892f0056)) (q (w 0x16c165895104b6 0x19b432d808100fe 0xe8431a86610ce2 0x12b424f84971142) (w 0x153c19d82dd0b96 0x26fc2ab85590aa2 0x3c203fc5cb0bce 0x8c412b40f1940a)))) (q (q (q (w 0x3c40228049000a 0x1616e83a10cda 0x153c24b88a1140a 0x3b406e85570aa2) (w 0x172c03f855901d2 0x3b406e800481e3 0x5b41884005940a 0xd6433b83130c7e)) (q (w 0x18415882b906ee 0x844105825704aa 0x21e4316859f041e 0x14204842d0b6a) (w 0x1650280ed01ba 0x250a03ec07d13fd 0x1cc1ac89c3109e 0x1d0c0c982b10b6a))) (q (q (w 0xf6437187290d36 0x2814078807d000a 0x35c07480dd01da 0x15442ac855700fe) (w 0x2002002c2dd0b96 0xa5412a407d8b96 0x143f8407f853e 0x1600180010512)) (q (w 0x3c608981010d91 0x140b6c66b0ee9 0xc4c02b82128417 0xac41288359028e) (w 0x252c2ce42118676 0x50402b81210c5a 0xdd43374231828e 0x271a128c5d30926))))) (q (q (q (q (w 0x167c1868231064e 0x126c23b84790422 0x174c19d85cb0cde 0x23b2108c5b504a2) (w 0x1c3e882f508ea 0x260c480814304b2 0x84404d805b0596 0x1e2c37382510f96)) (q (w 0x15443d986e90f6a 0x16d42ac87470aae 0x189a108c5cb0bce 0x1cb4158806101b2) (w 0x7c0c9828d0f4e 0xb5c29686c90072 0x84406b82f105b2 0x153c2ac87470476))) (q (q (w 0x1e2c37382dd0fe2 0x400180050416 0x2544133892e800b 0x19cc31d809d0246) (w 0x1c0418c823b0cba 0x15641a2833f0d22 0x1c1c2e582c90aa2 0x1c144eb870d0d86)) (q (w 0x65c1a041238a9e 0x48c2f241978632 0x179c254849700fa 0x2402091c7110b96) (w 0xd6438d82b105a2 0x1c3c36283130656 0x6640d1850a8417 0x82c33889da8423)))) (q (q (q (w 0x23e438a83a10686 0x179c37f849f092e 0x8ec2da888b00fa 0x155c2a885590e02) (w 0x1c3438385cb0bca 0x400281230e22 0x1943af40058006 0x27f4373878b0f66)) (q (w 0x1d540b8869080cb 0x48e38f87390eb6 0xd5c1ae82d1109d 0x1ce40918769060a) (w 0x1b442f285510ab2 0x12a424b807d0eba 0x24842e585e7093e 0xc000800500ca))) (q (q (w 0x600280030382 0x1c1c361870d065d 0x172c00280010e22 0x1ee40e940018006) (w 0x19624f85e6800b 0x16b2091c4ad11e5 0x18da0b8c41f05b2 0x26620e0c329064e)) (q (w 0x18744f041d38656 0x8c62a0859e8417 0x9461fd81d51099 0xa2616c82d70d81) (w 0x1ab2197c10105e1 0xb5c11d8343847e 0x167617682f305b2 0x179a313c5590bc9))))))) (q (q (q (q (q (q (w 0x1974348462d892e 0xc2c186853f02de 0x198618680c10cbb 0x19b62db84e10c01) (w 0x1fca17fc12705fd 0x51a337c40d081e 0x1102374c05701ca 0x11a42d584c50216)) (q (w 0x22860d581329003 0x23be0a088ef0a15 0x14b447cc38106d1 0x240617882d905ae) (w 0x2472497c5ab0881 0x276e08f894389b6 0x235416c82d711f1 0x8f41d848f985de))) (q (q (w 0x72c0a049e1846a 0x27fe160898493fb 0x28162ed84bb0bed 0x84a503c3f50b21) (w 0x39c44a4a098b32 0x25b61fd896c9417 0x1102506c5cf0c01 0x173c4114a0f8976)) (q (w 0x284e20a843e9423 0x96a508c5cd1421 0x31c0994a158452 0x285e22e8457036a) (w 0x179a50cc3f50a19 0x15cc4114a1b891e 0x171c2f24a1d8aee 0xaee15d87951046)))) (q (q (q (w 0x11023cac0db05c1 0x208a50fc0d7091e 0xd12510c4e309ba 0x208a511c2c703b2) (w 0xd14041831d03b2 0x93416f4a25867e 0x124c4564a2785f2 0x28a62f385e50786)) (q (w 0x124c515c5c90bcd 0x289e513833e945b 0x18aa191c3230289 0x50c517c0dd01da) (w 0xb8450f85e69463 0x28ce0da8132943f 0x1fea51ac24f0285 0x1a2251bc249048e))) (q (q (w 0x179251cc4930946 0x12322aac5c70aaa 0x2842c94a3b82e6 0xf4c03d4a3d813e) (w 0x2621e9c18d0316 0xb8251fc1f303ca 0x37c3184a4181be 0x160419a860e81bf)) (q (w 0xe3626e838c9487 0x291624a84df0a11 0x290a24dc49b1455 0xfd42844a2b8b7a) (w 0x125426f850a9487 0x292646885e2948f 0x1fba51aca3505f9 0xb6c0eb4a4b81e6))))) (q (q (q (q (w 0xb6e00c8011076a 0x107e20f80c90919 0x1fe216dc01b05b5 0x1ae41b5804f0b7e) (w 0xc0441847f9875e 0x8dc421483185b2 0xf561ea889c9087 0x1b62ef85bf00d9)) (q (w 0xce244ec5691039 0x192a526c095012e 0x15840c241a98352 0xc8430241858f7e) (w 0x1cac4ab464b8b62 0x255e2e288e08e57 0x293e07980e70e21 0x582528c4ad0fdd))) (q (q (w 0x1842017c15d005e 0x1fea529c4f10bbe 0xcf41858209051e 0xf9c30641d983b2) (w 0xb64357428f87d2 0x19042728604867b 0xda252ac5b904f6 0x295e220843f020a)) (q (w 0x143a52cc55910cd 0x13f252dc1cb094e 0x6de307860d036e 0x16b252ec3f514b5) (w 0xf41c144218842 0x29861fb839894bf 0xe2a1fbc3f70a19 0x15842fa438b80a6)))) (q (q (q (w 0x45408186bc94c7 0x299e266897e94cb 0xa32534c2b10b25 0x40c3994a6b8ad2) (w 0x1f3420a87d48207 0x29be1e3840094db 0x1f1c00d80190d5d 0x57c056806294e3)) (q (w 0xfd41c940ad82ba 0x27f609389fc82bb 0x10b2539c5650be9 0x445384a75891e) (w 0x8d449b4a718f8e 0x1d5e1e78756926f 0x2592037c7bf00dd 0x17743c849658e8a))) (q (q (w 0x1a76414869c8f23 0x1922078c11701e1 0xb6419746498096 0x20a62b18936865f) (w 0x280a316c5c90c59 0x1f1434c49378e52 0x19be1b2866e8d33 0x1a7a4c4c3df1311)) (q (w 0x175423e469f8cea 0x139e1ef84e688fb 0x282217fc5bb05fd 0x12451b45d586ca) (w 0x28261ef8a209407 0x28724b6c3db12d9 0xf7c1f64a1d87c2 0xe36206838c87db)))))) (q (q (q (q (q (w 0xaea4e5c9bf1395 0x37406242bb859a 0x20fc25d85f2818b 0x18342978456859b) (w 0x772510c5a90b56 0x119c28d41dd9216 0x89c318490b89e6 0x4241764a37845a)) (q (w 0x29e6030814494ef 0x111253dc4a30bd1 0x16c0a24a7d822e 0x1802540c1d514ff) (w 0xbc2541c6050542 0x9d42f24a85846e 0x28a2543c30f05be 0xe043c34a898c62))) (q (q (w 0x9a613482849517 0x2546c405085d 0x16142844a8f86a2 0x2a462e784df0c02) (w 0x10ba549c0dd1301 0x176c2fc4a9581de 0xcac3d04a978ad2 0x644054807a8f43)) (q (w 0x17c46c4a99831a 0x2a6e2ca85e491b3 0x17da416c82d05e1 0x6a54ec5f507a2) (w 0x159400d4a9f8ad6 0x49c53c4aa18ada 0x2a7e2b18a9e94f3 0x2242551c5c510a5)))) (q (q (q (w 0xff2448c2350ad6 0x3bc38b43fd90da 0xaa61548582954b 0xa3a2c1c3f50b15) (w 0x186c3094aa78c36 0x7d4265851c9553 0x12fc00d4aab8c3e 0x129c3954aad89a6)) (q (w 0xe8c0fd81ef0f76 0xa3a557c3ab075a 0x44447c428f8b7a 0x2ace05d82fc9563) (w 0x117a06fc0df1159 0x29e4387445f83f6 0x118c23481b90f6e 0xf8c1f385170a3a))) (q (q (w 0x246c17c4a798986 0x14d248dc3e507d2 0x16841f283e90486 0x26d615e89b4956b) (w 0x2ade11e82350d4d 0x15d20d7c0ef035d 0x72c46f4ab9862a 0x246c46187b691bf)) (q (w 0x2af610d824a9577 0x22b255fc10905e5 0x16f429a4ac1946e 0xf941f482f90486) (w 0x2b0e2eb828e87cb 0xc543df85b507c9 0x16a40aa82ea87cb 0xf9413c87c6958b))))) (q (q (q (q (w 0x2b1e07182e087cb 0x1432564c623105d 0x16f45534acb839e 0x2b0a553cab50f8e) (w 0xf943b987c30c36 0x1cac44f87b49587 0x187c555845f08d2 0x1c3c3db84e10f76)) (q (w 0x174455d891b0c0a 0xe8c56187c70656 0xeac1d683e307ce 0x16d41f287730f86) (w 0xc0445e43e38f7e 0x187c53c87a488bf 0x1e963e183e50ee6 0x1f0c55a87a10115))) (q (q (w 0xd5c180870e917b 0x16d41958a4d1576 0x1dcc1f1875d0c3e 0x17f43df87c307ca) (w 0x7ec55d870e87c7 0xa3c3e383e30656 0x187c3d287b5117a 0x1f0c1f287730b6a)) (q (w 0x2aa43e3428f8f7e 0xf9c1f483130656 0x1edc4cc8aa687c7 0x16d41f182f91236) (w 0xf943b9828f0f76 0xbf2147c7bf0f86 0x8244b443e39406 0xc3c16f84b301d6)))) (q (q (q (w 0x1e143708a8705c2 0xc321f2c28f0b96 0x1d741f2830f0532 0x17942ac8745116a) (w 0x344064828f0b96 0xeac04a81790172 0x25a21f2c70f02ca 0x9c10482998532)) (q (w 0xc3c18684b305be 0x1e143708a8705c2 0x1dca104c28f0b96 0x1d7441887738cd6) (w 0x2540bc80b90412 0x2561f281650756 0xf962ab84af0bd1 0xa2a257c7f1051d))) (q (q (w 0x22d411d810100f2 0x3404683a305b2 0xb7c23c8ac080f3 0x179c03c875d0412) (w 0x25c1d682710b96 0x5c3c286e107b2 0x155c2a784b30172 0xa3c25785590e8a)) (q (w 0x8261c1852c80f3 0x1b841ec849b01bd 0x2a2206fc28f0f0a 0x7d438787bb01b6) (w 0x37c395818d155e 0x35c113822d091e 0x154417082df108e 0xeb41d185e50aae)))))))) (q (q (q (q (q (q (q (w 0x1e1437083d90756 0xa3c2e58095051e 0x5a4133830e812b 0x22b434886310ce6) (w 0x1e1437083d90936 0x15642ab84b31116 0x172c3df85b50bca 0xd9c2cf40df851e)) (q (w 0x99c18780c3095f 0xf6434883a10ce6 0x155c259888b0f0a 0x1efc2da85e50ab2) (w 0x2402061c28f0b96 0x30c3184673822e 0x19cc3da8497115a 0xeb41d180df0e56))) (q (q (w 0x1b9437083d90756 0x12cc04a875d0f0a 0x2adc2ab854f0bce 0x17942ac874500f2) (w 0x1672061c28f0b96 0xd430980df869e 0xa1c14587c70626 0x1a9c13887a105f2)) (q (w 0xf9c1f48205048e 0x1efc2da8097075a 0x2adc2a780950eba 0xa3c2ac874500f2) (w 0x85c3ff8756806b 0x1f1c309834f151e 0x1c3c55d83130656 0xb5c42183010a5a)))) (q (q (q (w 0xd4061801f0d4e 0x15642478745156e 0xfa42f285e70a9e 0x25c04683ad07ce) (w 0x1d743df85b500f2 0x1dcc14785cb012a 0x1e62ab8a7a806b 0xaea046c2070ff5)) (q (w 0xcfc0cb85e708f2 0x11945584095861a 0x36c0758638812f 0x85e1fd89868187) (w 0x207a147c31b0681 0x133439543a38c46 0x100a1d5c4d10976 0x1f3c39a84cf097a))) (q (q (w 0x1ccc26887e0875b 0x188c2fd43d98f9a 0xfa649087cc87cf 0x19ce17080d70881) (w 0xe0a1f4c5b107d1 0xa34353c03907aa 0x72c0a346e18a5a 0x1c3e160825a8dcb)) (q (w 0xdec22288a30a59 0x205c4d385db00de 0x8a438747458ad2 0x1eb403087450e9a) (w 0x16dc1f4842314da 0x176c037470f8b62 0x279c1ec47458bb2 0xfa421187e10e1e))))) (q (q (q (q (w 0x40c36043d98b62 0x35c11a823d0dca 0xe62081c4450a5a 0x153c08186e586de) (w 0xfd4313874d1536 0x1eb403083d90b2a 0xfa42db842314da 0x118c339470f8b62)) (q (w 0x29b43ea870f0fb6 0x16c41f485b70846 0x123c42383d887d3 0xf422043d987d2) (w 0x2084399403d887e 0x5e21f4c0d701ce 0x16de0c58193090a 0x7e204cc0350131))) (q (q (w 0xd447341f9806a 0x1c3e01a884e8ce7 0x6a3aec0351089 0xd4428401b806a) (w 0x6601a80188ee7 0x28fa008c0350021 0xd416d4785806a 0x6a601a81a885b7)) (q (w 0x2a823d2c035153d 0xd455647b5806a 0x143c23a84ec806b 0x1eee51984568f6f) (w 0x25f23dfc595143d 0x132c39b47c3899a 0x15241da47c78fbe 0x13c029845c8ff7)))) (q (q (q (w 0xf642da87e29043 0x1dec4db87da908b 0x35c222484f8b6a 0x88c296485185c2) (w 0x239e00d86aa917b 0x1d32480c9210f95 0x12dc037491b8ffa 0x16544024987898e)) (q (w 0x29b423183e8936f 0xb842dd87cd0faa 0xfa62da8921109e 0x1efa427c4c30bed) (w 0x12ec03747bf882a 0x1f52519c5f7153a 0x237c3994a3f8b76 0x1f8c30d85d7103e))) (q (q (w 0x15ac0814a4d87b2 0x1b943c3410386f6 0x1841fa82e101ae 0x286c2d784150b5a) (w 0x18452687e10b2a 0xfa43e68a3f0f5a 0x133c0814a1b8fb6 0x237c31387330e9a)) (q (w 0x286c2ee85df00de 0x10541ec87e30b2a 0x1eb40308a4d0fc2 0xfa43ed87cd147e) (w 0x186c40f41039242 0x6400d836887b3 0x207e1c0837b076a 0xde41e084a30bc5)))))) (q (q (q (q (q (w 0x286e008824091bf 0x27fa081c5b50205 0x6c00e4a4d8452 0x1ae253cc0190022) (w 0x29ee00880190036 0xcdc09980cf0b59 0x13cc41c861d10b6 0x13045094a8788c6)) (q (w 0x17742ef806f103e 0x1f545368463150e 0x4e42d787cd0b76 0xfa408188451242) (w 0xe241c941038b6a 0x211620e85ac87d3 0x1334543c4bb14e1 0x108c1d583ac9513))) (q (q (w 0x2a7e2668a789537 0x14b2550c5dd0b59 0x134c0374aa78ac2 0x15f429a4aa9897e) (w 0x175c30c860c9557 0x11040858732955b 0x1f8a557c48f094e 0xf1c2964ab184f2)) (q (w 0x2c42f284010a9e 0xcc1c14ab58b2a 0x2ac43bd4ab78a5a 0x2aee2dc871a9563) (w 0x762560c5b90efd 0x29d440b41c5838a 0x8a4417874c83b3 0x2aba53ac5d705be)))) (q (q (q (w 0x127c3e68a6d08ca 0x16542f38aaf8892 0x2b3608187171587 0x19210dc21b0a99) (w 0x159453c4acf8b2a 0x2435d4ad18e96 0x2b4e00c86d68d77 0x1c5c42c88b10e65)) (q (w 0x16ec3ea877b0206 0x175c2cc81d89163 0x119445841d99562 0x14b41b781d90f9a) (w 0x88c114874d0ad2 0x1f54081871705be 0x7663bd82c90b76 0x166655886190fb6))) (q (q (w 0x16ec3ea84670f7d 0x1ba3dfc1030e2e 0x2ada458c56b0ac6 0x2ad428c84c9136e) (w 0x7c417080d702c6 0x1efc3e6889f0e66 0x1f542338ab109e6 0x88c08187170b76)) (q (w 0xc0c31287bf85be 0x16662cc87e105ba 0x1f524dbcaa90e65 0x7643f085bb159a) (w 0x7e44c3890a83b3 0x1bd4556857d0b02 0xc0c3df41f989e6 0x1f6c0fc87e105ba))))) (q (q (q (q (w 0x16ec3ea859903b2 0x16bc55881030e2e 0x7dc0f4809883b3 0x7de2dc87e283d3) (w 0x1ba0fcc5950c4d 0x14b22ccc8911052 0x13523dfc381047a 0xf340c9490b879a)) (q (w 0x1f6a4c3c38300ee 0x186c3f0861d159a 0x2aa651f81d903ee 0x1d320fbc1f714ea) (w 0x29d637a87730c2a 0x1f845548aaf06b2 0x13cc3ed84fb03ee 0x1f8c2d78a6d08b6))) (q (q (w 0x1c5c2dd87d50b72 0x2422556c1d90206 0x120c40f49098bba 0x52c48484430882) (w 0x1f8c55485af155a 0x16ec53687cd0b72 0x1f6a556c1030e2e 0x16ec3ea84f31586)) (q (w 0x16e43f181030e2e 0x1b2557c1f70fc2 0x1ff43a685991442 0x52c221838106d2) (w 0x16bc5578839025e 0x1f343ea8aa90dea 0x40c38b85bb14da 0x16e43f18aad068e)))) (q (q (q (w 0x2b3c3ed406d83b2 0x29d2510c4f30b33 0x13ec536c7db093e 0x2aa42d7861110b6) (w 0x16e43f181f70fc2 0x216e0ec85bb0faa 0x116c27d84f314d9 0x1f841ac885b0b4e)) (q (w 0x7642dd87d503ee 0x2aa42dc87e300da 0x2aa41ac44fb8b5e 0x1dcc48d485b83b2) (w 0x13ec098885b1237 0x1c5c2dd87d50dea 0x183227dc1d90206 0x116441c85a70a5e))) (q (q (w 0x1f8c2dd87d51552 0x1b451085af0b72 0x16ec3ea81f70fc2 0x16da2d7c5b90fc6) (w 0x7e4399874d00e6 0x16bc097814b113e 0x16ec3ea81f70fc2 0xcdc03681030e2e)) (q (w 0x16e43f184fb0e1e 0x1662036c6f503b2 0x1f340fb87e108ce 0x16ec3ea806d08ca) (w 0x18a036c1030e2e 0xd6c0b0802f015e 0xbc098891a805f 0xd6c08187170dea))))))) (q (q (q (q (q (q (w 0x2aa451f81d900da 0x119c2cc87cc805f 0x40c38b802f08ca 0xbe51f81f70fc2) (w 0x7640368aa906b9 0x58c114893a83f3 0x7e43b980af0e9a 0xcdc03681030e2e)) (q (w 0x1f8c01786f50e1e 0x1f6a017c1d90b72 0x119423387cd00ca 0x40c38b8595005e) (w 0xbe51f81f70fc2 0x7ec39988e30fb5 0x7dc3f0802f03de 0xbe081871703b2))) (q (q (w 0xba032c38110dd 0x158c296402f8b6a 0x29402f839680db 0x15a44ac85928207) (w 0x19241c941d98a9e 0x4400d8ad283ef 0xd6e449815883f3 0x19820e2c0bd0389)) (q (w 0x7443fa4245848a 0x165618d857489f7 0x166607e810d0d81 0x6b40ac803100c5) (w 0x261c4c940318112 0x158431185f48b5f 0x20e611682de8cc3 0xc3419f822d0389)))) (q (q (q (w 0xc6c14782df05c2 0x188c2fb41c58ba2 0x21be4ce872e90b7 0x1baa48dc9310e69) (w 0x1bae023804b11ee 0x18c247bc3dd12b9 0x28dc16f493b81ea 0x6f40e6863692bb)) (q (w 0xd041638324930f 0x281a192c987068a 0x73c1fb499d8ae2 0x288608386bc87ef) (w 0x1c2251fc4a11495 0x8fc35f4a4b847e 0x74448d872c94db 0x8e400e491b8682))) (q (q (w 0x1df2119c23314eb 0x8dc5364aa991c6 0x2abe2698a70955b 0x77418d80a3067d) (w 0x174414789d7032e 0x1e3c270844c851f 0x772558c36306ca 0x77619f8341058e)) (q (w 0x29e255ac0a51219 0xdb43b64ab7897e 0x257e26f895e8edb 0x1df2163c2c70c6d) (w 0x1e6442d4ac39262 0x9ac1924acd89a2 0xc96520895c84d7 0x1ca40e2426b84d6))))) (q (q (q (q (w 0x15d438f87230d8e 0x25760858acc8e53 0x1f0a566c25d0441 0x14942fc47c38976) (w 0x57e026815e959f 0x1902569c8470fc9 0x2ae439b4a399472 0x2ab655682f095ab)) (q (w 0x102c17d80bb085d 0x242a56bc6950c56 0x64c0c58041090a 0x136c325404180ea) (w 0x16941b585d108c2 0x192e16b82d90b56 0xbe417d81291405 0x2b66224846a9217))) (q (q (w 0x16b40b285c30619 0x1704556841d01aa 0x15044cb40d58656 0x280c52a894115ae) (w 0x14d41c288d90c76 0x180c12182470ae2 0x1e8444589c1003e 0xb5c35f85d10656)) (q (w 0x17043b780d505b2 0x1dac3b8815102aa 0x9e423587750da6 0x149c2fa40d58606) (w 0x22d42d48ac882a3 0x265e13c87788a83 0x193407b40d581aa 0x84409640f78c66)))) (q (q (q (w 0x25f426983e68c9b 0x15a456485db0bb2 0x24321f3c7fd0e76 0x2454287838511b2) (w 0x84429c857107da 0x127c49a88ed0c06 0x1dbc1f3877d0b8a 0x1dac3b8817b08d6)) (q (w 0x90c17d87750da6 0x25e43a982f90492 0x8fc32543ed8272 0xbb417982fb023e) (w 0xa22325c46b0212 0xbcc1768a55847e 0x3541f6864b0212 0xb5c536464b8636))) (q (q (w 0x424179896f05da 0x35632580d507da 0xfb62858ab50a11 0xa3a06ac32b01a9) (w 0x1de437787b902f6 0x7206ac0d50272 0x1112147c2d7047e 0x192e2d385db103e)) (q (w 0x29b6268885b134e 0xde255ac0d50216 0x2a8a56bc2e10052 0x2ad43be8aa38656) (w 0x354232866b0eee 0x13a444581dc95b7 0xc8455a87dd11da 0x1ee437787790fa6)))))) (q (q (q (w 0x5ec06a846515b6 0xc8439440d58272 0x43442486b283bb 0x1c742a0815501fa) (w 0x3542ca81dd0e7e 0x3f4190891a81fb 0x227c39040fd81aa 0x128445741dd8eea)) (q (w 0x2872274c7750ede 0x256450385930ab6 0x1ca6369876b0e76 0x14b408683cd0705) (w 0x1ca411d85410bf6 0x290c26f862303b2 0x6fc52185050ede 0x7743a984e9039e))) (q (q (w 0x1dd439084a10ede 0x10bc2058a3683b3 0x1df20eec0f305c6 0x7663ba81d900fa) (w 0x3f606a80fd0e42 0x2b2411d8ac50a81 0x1f9c3a5826b0ec6 0x1bbc3c987b90642)) (w 0x1f2c09187dd0ef2 0x3f607e80d50e62 0x119406a859510dd 0x26b81fa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,990908476992716921),(1,990908476992716924),(2,554629177676250378731163729936),(3,2150173130585465956269840052797468),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(21,37936372588549),(22,382846103521042437),(23,974901),(24,57732997031599028166639764),(26,1139539363417579677),(27,283744370790965268),(30,990910679573217413),(32,41875225651914936720597174290861850757),(49,9664798852),(50,972894631594500229),(54,129205771018404),(55,128657491853432),(60,8389402701),(62,8389304349),(63,7449468964),(65,6510092319),(66,168797668211071234014984479319514989953044),(69,139105066270805),(70,12961311711839042777250506621497425924),(74,309521884936877700273226104838),(75,64987621946023566655037574),(76,95668115996806),(86,7969822186296669536388),(97,123615100264523036400721926),(98,46730989215763),(102,14631002263),(106,628941247809623304322870665334),(111,9482495748132473831468),(120,815240603533221972),(123,1338767789881998520019520950681604),(124,1703885825068828578298268649308164),(126,628941247809713395556871561334),(129,40136872304657),(145,69827377668125),(150,10256777031044749778962),(153,86871620378770),(154,117658348617879),(155,117658348609682),(158,171156578727288853),(166,8117436673482216865932),(167,40134322102292),(168,140754468946085),(174,53331213467716),(175,7969822186296669536391),(182,14228652116),(184,1126035161471164563),(193,125236872338617195410577164012260541202438),(194,139104127500408),(203,8187813919),(212,797232802361991302),(215,3579051192005664382998),(216,122610177499282),(219,633902378359595186578265948374),(224,1783468337620189190),(226,38386973792431835131060230),(228,864790645264547988),(233,8523620439),(235,75566940325728392431321220),(236,42207532650866907791286848671669813277),(238,119989282180503763914301446),(244,869290396399902854),(251,25994856929566480065085456),(252,1053962173263577112),(260,1062966073983533188),(261,77077323026175908667465888),(264,53332488216599),(265,35666189667978721288650756),(267,53332488200209),(269,9224444023324234014883),(280,549504033175199826),(281,8264956591673263145056),(290,2474723869777776980336007511769111),(293,11678310562),(296,563003285439717393),(303,12961311709364371513818896258616573956),(306,1157564200911495232),(308,6494042138999314997388),(309,5152286702056434090984263725621313),(316,1040449),(317,14462819353826145992710),(324,99517815881848),(327,8264956594971798028384),(332,2150098845114467901217068145491972),(340,139654017663153),(347,572025879401341013),(349,2535524053240387856300673834663942),(355,119686534126684703887179782),(358,9445872506202085826686),(365,9224480051020600803508),(383,47832916869145),(401,283753166951096328),(402,1787965339506810886),(406,69827176611887),(407,99516809453715),(414,9371761239394169684094),(417,6678496064539347533868),(429,6789122479188201242677),(431,89070240825411),(435,222108463161378),(436,887298196832829572),(437,109412279795844),(438,950348591616016516),(442,53327991832593),(443,1459208065542299652),(444,1459212463857246212),(449,116561924366468),(451,21878079559),(452,21878194247),(453,1753287),(454,35666890761363059643064389),(464,14942340130748496445506),(465,76776124724053316067655837),(466,923326993851793540),(469,1139539363417989148),(470,9298212976966775767068),(471,986377388634980484),(472,1058434982672908420),(474,128657491853447),(489,51989713908682455394680964),(490,13758660749),(491,382851052867067929),(492,9408979025750845300893),(497,292177425759937567959418011652),(498,8389238813),(499,76776124606942129810833461),(500,1468220762892083268),(502,16118796223199391859361391010101002246),(507,436900845800628241),(510,2150173129678439523142843855552528),(512,14027423888),(513,1135035763589218428),(521,15052948535398095282194),(527,9224371956933029175443),(528,75566940505900969258008722),(556,999917878962077846),(559,959372835650158745),(574,50033483554836),(577,9445881518899032973502),(588,138000857333908),(589,8389353501),(599,14905518715590157156386),(600,572024230805069886),(601,1024107),(620,9298154428528259072029),(627,2576128491667288936085706539925510),(629,12913153249393756520478),(630,12913288357382577635358),(637,53330676391965),(638,1008928926708973726),(639,1144037465621479582),(643,385032),(655,1338767794113829229515428102979588),(657,99517413482644),(675,3221594147),(682,8389484589),(698,53330676531229),(700,4686022498755132506159),(701,1648386740300103726),(705,60480388079689),(707,2349015057),(716,815240603264786552),(718,101167217672236),(727,626461739330154122259077431428),(731,5903669758649777143948),(745,7919099929),(746,3062510831093258780676),(771,69826371108926),(772,40136872591377),(777,1153061708313116862),(778,8389361709),(787,8389607469),(788,46734680629268),(789,14499438098204019703812),(790,8389353557),(791,1825580282690812405835944039596036),(792,14647012050793696116740),(793,14794586003383372529668),(794,14794766178158820032578),(795,14610172612439680614406),(796,15089733908562725355524),(797,15089787958356128956422),(799,14351918195407746891782),(800,14462598659850004201478),(801,14499546213186808733714),(802,14794640053176776130566),(803,224307486416930),(804,387348603703902224),(805,9335183033461129257108),(806,84023923545945473623973906),(808,3252503),(810,3350807),(811,3219739),(812,1067472971340554304),(814,20272937941219549022912573536546816018),(815,1139548708125474840),(816,9372085537604902846656),(819,3350817),(820,26391299170309),(821,65),(822,572024230268117079),(823,262469585527588075253608267780),(825,628947897159993720095179522198),(826,89070240825351),(828,3219781),(829,3252549),(832,3252551),(833,3285319),(835,884815),(836,14499618272979467206722),(837,32040187080481120138575906),(838,40136872591385),(839,218260172464162),(840,15053020595190753755202),(841,53328394526728),(842,6174711875),(843,3187039),(844,628911625031406149845175746576),(845,647216),(846,1157564200911634496),(847,3286111874179291240596150509764612),(851,116561454334093),(853,89070240825416),(854,774708206148550700),(855,1144003375592931454),(857,729668911339962396),(860,963859390498111574),(861,13540207406371123019780),(862,810737003167514676),(863,864780198695960640),(864,89070240825464),(868,954852191243370580),(875,729666712316706840),(877,116012168552597),(880,1062966072104558756),(882,108307264643080),(884,17594132406277),(885,117655663714311),(888,51682885672985),(900,1134996176338190460),(903,1148524020670529670),(914,1139532766214004890),(917,1053962173263609884),(927,8523358253),(930,139105066909816),(939,108312365498509),(942,105015240040582),(950,66498779121444518171295876),(953,869292046472691846),(961,1053962173800874068),(962,869290396399935622),(963,990909029164671124),(964,527418073226944026499817291912),(966,8117526774615312072845),(968,140203572158634),(970,3556974611),(972,1130524467246309524),(974,3323194893363826760661509966900893069489700882),(976,1040422),(978,130306759041187),(986,1139541012483776675),(987,866596112242180292797012377630),(989,609131789255712101704511185042),(991,129756667682949),(993,9335106465120168443968),(995,9372085521654668328988),(1011,4362584109),(1012,532525),(1013,53331481591837),(1014,5839003679),(1015,50583374045204),(1016,1024108),(1017,2150158270771006118228631549427716),(1018,4362444832),(1019,16980598910),(1020,77077212341178725563400278),(1021,1076490617700843655),(1022,434221),(1023,959366238378950813),(1024,1013427026160492697),(1025,990910679572750483),(1026,15905824890),(1027,9076798002144061595846),(1028,1139548160517644445),(1029,436899746758762521),(1030,50583642480708),(1031,10403119255),(1032,137453383598258),(1033,129756667609221),(1034,436900846606229533),(1035,139104999932077),(1036,117110337872019),(1037,9076770979996407218326),(1038,140204713017537),(1039,128657491927237),(1040,1108004270019068039),(1041,2150158270771006118235229424582662),(1042,69827176611934),(1043,1112506218298384537),(1044,129204428841123),(1045,954858789118541908),(1046,9335115471767519658132),(1047,140754468946093),(1048,106115020038291),(1049,101167217713299),(1050,27204003916433218269806615),(1051,436895897662758932),(1052,434181),(1053,2454364700636511155461530973159428),(1054,47834460618772),(1055,140754468954238),(1056,990912329042010260),(1057,12349513891),(1058,1126035161202704531),(1059,1024092),(1060,101167217877155),(1061,97318457409695),(1062,563003285440167968),(1063,1153060609606820053),(1064,990909030104334389),(1065,572024229395619902),(1066,68010047053911997807755400),(1067,990910679707459732),(1068,9335025397028340605081),(1069,9372085537604164616384),(1070,9408979025751650787518),(1071,1040406),(1072,8523333674),(1073,531476438915391510),(1074,139653010940059),(1075,8523849836),(1076,21103685173510305193048165337413173254),(1077,1744450644276205706123557501714436),(1078,14352044320389790793794),(1080,990912329042010308),(1081,1139531116543770772),(1082,990910679573217485),(1083,3020185608),(1084,966663),(1085,1024045),(1086,53331213467673),(1087,135255903486023),(1088,9076545725788607512624),(1089,129755526897837),(1090,40133852315668),(1091,1143983576262557716),(1092,15704875175),(1093,966703),(1094,8707786537483153735837),(1095,7248027665),(1096,117111747092643),(1097,1220661),(1098,436889297975713812),(1099,9194307620),(1100,3579096243393221804052),(1101,66498963579883554308522130),(1102,140204712665261),(1103,5704687645),(1104,88520887820434),(1105,11074183221),(1106,46732801245209),(1107,15838257189),(1108,35738288889881),(1109,990879889488969749),(1110,14610298737421724516418),(1111,53332488560672),(1112,130306759041144),(1113,436895897998303257),(1114,99517749108884),(1115,1947311891813782304172406491709446),(1116,8707786535833684967581),(1117,990909030104408212),(1118,15839297573),(1119,139650057355284),(1120,5838979094),(1121,5838979097),(1122,9076766473646993752159),(1123,13154680941),(1124,6051095073206538248212),(1125,53331213451272),(1126,53331213451289),(1127,193138595101796555179694358532),(1128,67626139820052),(1129,738659064875753492),(1130,65289853454972069885542548),(1131,7969952814327443783828),(1132,53331213467665),(1133,1582191370771685925128398891450372),(1134,139104999932013),(1135,97927603624295877029961732),(1136,68727664812061),(1137,8389402653),(1138,8265132254051043573908),(1139,8634058123374821933128),(1140,13745237680136),(1141,47830433693704),(1142,572025880072405054),(1143,4990007617582793082266799927664660),(1144,9076798002144061571095),(1145,8523849820),(1146,59380138057776),(1147,2656650927478499573766),(1148,65289853400927223948673158),(1149,68725651447876),(1150,9076793500193768792262),(1151,50583374045252),(1152,1008922871206420505),(1153,9298226489421435977940),(1154,130300517498972),(1155,7382769681),(1156,1153061708850094270),(1157,292180146285915710221713539076),(1158,1582186419313723367543556622385158),(1159,1810557),(1160,8191322758108935512214),(1161,118210788900975),(1162,130856313733286),(1163,7969885235041178214486),(1164,122602056810576),(1166,999917878962176150),(1167,1126035160867070115),(1168,5704687641),(1169,69827377856604),(1170,8389402709),(1171,8670771450496058425507),(1172,14124629646587921129943212485903515654),(1173,32040186972370535933067268),(1174,11208146966),(1175,990910679572963476),(1176,69827377766485),(1177,864774697043623989),(1178,563017030879158357),(1179,386269332112014665571836854288),(1180,68727664771149),(1181,982950083301467676342885695494),(1182,8188248131),(1183,7231862335960697806933),(1184,549504032302604307),(1185,972895731106103391),(1186,68727664713805),(1187,7248412717),(1188,414377899861377029),(1189,23576488628357129474015236),(1190,1148557009979408577),(1191,1926992330709070757955680296026116),(1192,3221512200),(1193,14757827656764711682078),(1194,122602056810528),(1195,69827377766429),(1196,12886310961),(1197,4362313753),(1198,628950012780178044596320968857),(1199,572010485097603104),(1200,4685824311778722578436),(1201,15905456176),(1202,1053962173263740972),(1203,1126029664986677359),(1204,2150098839976533167854894152990724),(1205,2251510887994791519974630409420804),(1206,262472608100405034160608231430),(1207,101167217746067),(1208,7084364966007176429596),(1209,9297974263098257735804),(1210,815240603533222008),(1211,11145132046658270196449647228562129933647254519814),(1212,532542),(1213,8523333679),(1214,1053962173263904832),(1215,1053962173263806516),(1216,50583239294995),(1217,15944596488209),(1218,40135395934233),(1219,119686534126683053747314694),(1220,2576128492272046993798200480104454),(1221,24741427683336),(1222,9408979009256828158037),(1223,109406776270916),(1224,109414628065353),(1225,139101375668388),(1226,864726316048744473),(1227,123158188253280),(1228,69825498636350),(1229,71636972158772666787143828),(1230,131398149677104),(1231,1139541012483833908),(1232,328791913077776409),(1233,1677885447),(1234,69823350677529),(1235,16980467932),(1236,12886352031),(1237,9224362949183414198299),(1238,532512),(1239,140754468700365),(1240,69826907463703),(1241,53332421550100),(1242,53330676391961),(1243,1139539363417227292),(1244,828761848849531013),(1245,119311239938145),(1246,8523792431),(1247,5704802324),(1248,69826908004383),(1249,69827176611919),(1250,1926992330709070757955680631570436),(1251,1947304459941199242945950717706246),(1252,572024230804463647),(1253,14124629661441085538430061719322673156),(1254,9445872497404179644460),(1255,53327991808012),(1256,141304291393633),(1257,141300130111585),(1258,52232909922324),(1259,532527),(1260,105784551419031454325391380),(1261,972895731105652759),(1262,1008905833407053868),(1263,1153027620230922289),(1264,1058441031262027910),(1265,40134724845593),(1266,1139548708125802560),(1267,3557007385),(1268,77682191642739159902486668),(1269,69827175989274),(1270,8264956585624875040796),(1271,69827176611950),(1272,1765480330611736622),(1273,8523792415),(1274,7919099926),(1275,116561924366477),(1276,7919230998),(1277,11073355784),(1278,436896994557108244),(1279,40135194607641),(1280,101167217672325),(1281,23576488628359877917540356),(1282,140754468692181),(1283,60479649685552),(1284,2150175607069896720337866078683142),(1285,436889299586359321),(1286,572022031244836955),(1287,9335038908376978964628),(1288,2576170576490284032236265043787782),(1289,990910679707459780),(1290,29140279730184),(1291,74356907868128918665101461),(1292,53332622778400),(1293,70730204146705235658973346),(1294,314470320990737138909272211462),(1295,7969952822020266737717),(1296,54407639334887458893611060),(1297,6510092305),(1298,2150175605558407404426254113701894),(1299,64875548622901),(1300,119688268377364150849486914),(1301,1153061709118185647),(1302,8389402715),(1303,118780098020886115820675078),(1304,973046562987099060803037364230),(1305,9445872513899673854072),(1306,531445098672734228),(1307,14647012061240331747334),(1308,20771337609745775615846075549136060422),(1309,75566055071195379098968221),(1310,7247896585),(1311,436896998315434013),(1312,3557007379),(1313,53332622934089),(1314,572010485097562141),(1315,572010485097168925),(1316,563009333223923732),(1317,9297974255402750197884),(1318,40135731552281),(1319,954846687443263509),(1320,562997787881611284),(1321,9445881518899301408958),(1322,99517816152184),(1323,544758907139085341769740632196),(1324,8523849773),(1325,563003285104205849),(1326,563003284634443801),(1327,116561924366485),(1328,436889300592893960),(1329,140754468946155),(1330,7859123712404174839860),(1331,76473192162267170082291764),(1332,11879153744),(1333,1139507474359156876),(1334,76776124606953677032497300),(1335,14027366544),(1336,1144042962843959422),(1337,1153060609606901933),(1338,67706524398987372758450272),(1339,828761849185149081),(1340,1053965472738410592),(1341,1053962173935091798),(1342,8117526774614708363421),(1343,17593863946257),(1344,53327991848977),(1345,572024230804963375),(1346,99517749026964),(1347,76776124651994072762384510),(1348,9372085528807870210174),(1349,990909028023566469),(1350,116004651442196),(1351,77681601432501592968593529),(1352,4686004479408149856347),(1353,50583239335955),(1354,414377900465627161),(1355,139102986657965),(1356,66498447125092136012382340),(1357,1053963823134769180),(1358,140754468946125),(1359,76473192175779618567659616),(1360,1148553160681996466),(1361,69827377766487),(1362,684613119762669589),(1363,139103993102500),(1364,1135012665723715613),(1365,1148553160681898150),(1366,7084364973703490060352),(1367,76776124651994073097543806),(1368,963840147165290563),(1369,64873736347667),(1371,76473192175779617627676768),(1372,6510092317),(1373,139648178249752),(1374,11678343335),(1375,828761848245624985),(1376,139650862604352),(1377,9298023774103567769664),(1379,5704687635),(1381,436900846270390289),(1382,801732004144242731),(1383,139104999932101),(1384,76473302856242410617045036),(1385,139654889193564),(1386,1144000075715584065),(1387,1459212463857246261),(1388,123159866671191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2359377,get4 s2359377 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2359377 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe414f84a51421 0x214c3038a430256 0xc8627083f71182 0x1c843bb876f0656) (w 0x9ac3b8876b0da6 0x35607e846501aa 0x265a07ec4bb153d 0x8e417840d581aa)) (q (w 0x16ac47882fa84d7 0x8dc11f86c087ef 0xfde2d283f6894b 0x13a6219836f1325) (w 0x216c247821107d9 0x170c17c82fb0492 0x1dc447686050efa 0x4bc48e43ed8da6))) (q (q (w 0x4245564505883a 0x14141fb83e70ea6 0x2b0c26d84e10eee 0x1c843ba813907da) (w 0xf9e13c80d50656 0x9e41f3817b03b1 0xf9e08689b883b3 0x4b21f6c0e31301)) (q (w 0x180a282c4070816 0x23622a0ca1d1422 0x276c3024595870a 0xbec4ed88ec8c47) (w 0x105c29b881e8e53 0x1e6c2e2893c90df 0x1df4195872891e3 0x2a8c3bb4729882a)))) (q (q (q (w 0x3544ae877d0e52 0x1932394c27903b2 0x89c31582fb0c9e 0x290417082df004e) (w 0x1b4c3b58441091e 0x224c20a84490e42 0x9e406a832b0272 0x2042326c1d90e52)) (q (w 0x1dbc52184db07ee 0x25f42ec848f082a 0x44422084bb099a 0x19343a9832b082a) (w 0x3560ec827901aa 0x11344b68acb11ed 0x17342e7812b0492 0x230417c83210b36))) (q (q (w 0x1dc419584e110a6 0x1ca439086d30ed6 0x35613c80d50eee 0x1c820ecc5290885) (w 0x9e439480d51552 0xc862708a4281ab 0xbca06ac0d5132d 0x1cc44f6896f14ea)) (q (w 0xf841ef8606889b 0x193620b8a0e87bf 0x24a2394c8330039 0xb8404182df063a) (w 0x1bec3e88a271446 0x1dfc3ef87c50f3e 0xe8c39b491b81aa 0xc7431b87f7064a))))) (q (q (q (q (w 0x1f643f68a271446 0x1f143cf86fb08ca 0x246c06a877f0fbe 0xd1419282c68747) (w 0x289c18f831d058f 0x1bec42c873703a2 0x1cda42cc7c50f3e 0xc7431b895d064a)) (q (w 0x1f645118a270fda 0x1bec48d83a310b2 0x1dfc3ef87c50f3e 0xa4404643a381aa) (w 0xcfc1a082f90146 0x1fb602f8a02811b 0x12fc269866114e1 0x3543e8808b10b6))) (q (q (w 0x3543bf87df15aa 0x2b540888a6c8cc3 0x1f7c1d187690cc2 0x28021d1c0d50efe) (w 0x210c3578661821a 0x1f9449287d090b3 0x216e06a87df0746 0x171c2e485570d11)) (q (w 0xc742f385e90c82 0x1bec5118a270106 0x246e3ef87c50f3e 0x2fc2cf853b0bc9) (w 0x8b434c80f90b8e 0x20c16f831d044e 0x1bec1708a23144e 0x124c25184a70f3e)))) (q (q (q (w 0x246c21187df0272 0xbec05d808c863b 0xc743f2408d804e 0x216c06a877f0746) (w 0x3541d18ad2863b 0x155415e8a249237 0x1e1c1c086ae857b 0x8ec45a832f05ae)) (q (w 0x1e7c37d82bd0ea2 0x124c39b81110f8a 0x246c24784a70946 0x1f9442d831d0ed2) (w 0x3543ef877f0746 0x1b9c0d786c281ab 0xf5c38341af808e 0xaf61b283610f16))) (q (q (w 0xc762e784df0c09 0x248406a870d0389 0xe8c3d981c48747 0x6be06a81af057a) (w 0x1c520e2c4750c09 0x6be06a81af1202 0x134c1d1c56d0bf1 0x12741f8850e87af)) (q (w 0x15562b385f887e3 0x25f2386c9330ee9 0x35438647b38ada 0x17b400141af835e) (w 0x216e16c86ac8bdb 0x2342226c8490899 0x8fc1784085810a 0x155626985549203)))))) (q (q (q (q (q (w 0xa2a48dc9750e65 0x12fc01a87b504da 0xe1422840358312 0x3ec51041898a6a) (w 0x16c03088b68f6b 0x6400888e6916f 0x24a62b3896491cf 0x24ce2b5856312fd)) (q (w 0x2124aec48f0001 0x2162e685cf0b36 0xd124bac54f0b19 0xb2412c41cd839a) (w 0x7e24c0c0450092 0x267c2fc49978ace 0x43442186b29373 0x2af2507c83313b7))) (q (q (w 0xc0455f42ab8556 0x28962de8aaa9443 0x3f2484c5bd1211 0x4243da40fd8986) (w 0x289e01782f88f6b 0x2a5a536c02f05f5 0x12c47b4a75897e 0xc60d980308097)) (q (w 0x22da47bc33112f5 0x17140424045808a 0x22de2dd890a810b 0x6220eec69503b9) (w 0xf7c2a041898b66 0xf662eb83d887bf 0x1122a0c2351325 0x67c17d404587b6)))) (q (q (q (w 0x242e0cc82fa833f 0x75e008801b03ad 0x217a4bdc38b0a69 0x174449e4993824e) (w 0x19761e1865c952f 0x2a7e08c81050dad 0x10fa3f6c0590fd9 0xfc1b44aa3903e)) (q (w 0xe040878446807f 0x2ad609b815a9557 0x295a55ec1190d65 0x188c42f403d807a) (w 0x1e5451b46238ba2 0x190c3504ac385be 0x41400e464389d6 0x4143604ac58232))) (q (q (w 0x203c2464ac98232 0x176c5514acb88c2 0x64a551c5a70bb2 0x203c48e40398072) (w 0x4c00586d6901f 0x203624b880c95a7 0x53a4fbc3cf13ed 0xdcc1ca4ad58372)) (q (w 0x986130886095b7 0x165e2cb820f05f9 0x12a6254855d0bd1 0x1ec22aec1131201) (w 0x44c1354901915e 0x22c6458874c84d7 0x167a56ec1b91359 0x1fca2cbca2f0b2e))))) (q (q (q (q (w 0x66c01b4adf8c5a 0x1cd426487dc806f 0x75e00c81d695c3 0x16fc54e848309ad) (w 0x1024217448390ba 0x108600b842090bb 0x15240ebc3b503ad 0x1d622a4ca9d0bea)) (q (w 0x17da571c59307ea 0x12843f744838906 0x13e43084ae581d2 0x106c27b8aca95cf) (w 0x2ba60748a509597 0x2312575c48f1491 0x1e942964aed880a 0x13e627c8a3a8f4b))) (q (q (w 0x28ee08981010d5d 0x28622b7c3d10add 0x207c29648c5918a 0x2bc618a88c295df) (w 0x2bce1b1836508a1 0xf7a57ac0bf0b3d 0x29b257bc3ef07f2 0x58a194c3290346)) (q (w 0x25257cc11108d2 0x105c0bc40958b96 0x177c2d64afb8832 0x2bfe11b836c95fb) (w 0x11145508afd103d 0x2bfe11f8afe9603 0x14a408b878705d9 0x2c162eb85f89607)))) (q (q (q (w 0x2c0e08b8b0305e5 0x2bca0afc04f02bd 0xa4c5084af3824e 0x1afa149c6010c0e) (w 0x180601d8105046e 0x180630088a30ea5 0x228e39d89591341 0xbc41f85d7035d)) (q (w 0xd040de82ba835f 0x2b320dec49b067e 0x268617c830b0486 0xf2508c1170325) (w 0x170420a85ad05ae 0xb2c15c8822807b 0x2b0656080d4959b 0x2c1e4b788430d7d))) (q (q (w 0xf8a4a4c0ed1291 0x28c433f4b098ba6 0x694025838700b6 0xbf446182470492) (w 0x49c20384510de2 0x1ece2b287b2834b 0x28c602e81d50289 0x45608a8381088d)) (q (w 0x27ba585c22904a9 0xcac31149ef8ba2 0x2c3e1658258961b 0x10fa588c5a303ad) (w 0x4400c836906da 0x164a21fc3b50036 0x1ecc39d42c38586 0x52406388a08f67))))))) (q (q (q (q (q (q (w 0x208c15d81cc818f 0x526259849b07ca 0xf940a4831f0379 0x81c4b5414993ae) (w 0x1e8443086030176 0x9c19581bd90be 0x9c0de41cd865a 0x68409641bd865a)) (q (w 0x97a0d0c2fd05f2 0xc34430816702d2 0x8fc29641678ba2 0x121c0d8425f8702) (w 0x89411587f28363 0x5540a5845c844b 0x8ae492877c8297 0x153215dcac715bd))) (q (q (w 0x25f412e89270a62 0x1e641bd86bf061e 0x2e405e8473022a 0x1c2348801088e) (w 0x35c15d877501f2 0x155c2a882e10bce 0x1cec2e585e50a9e 0x88c114822d044e)) (q (w 0x1dc43b5870505be 0x243c280817b0da6 0xa6418640bd8efa 0x155c0038479061e) (w 0x172c25987950bca 0x1dc43b58115908e 0xa663be817b0da6 0x111420b86590a59)))) (q (q (q (w 0x14043fe8298861f 0x89c16f4299817a 0xc7c41c8298863f 0x1cea05ec0bd1242) (w 0x14ec2cf42998ffa 0x18e43f98413065b 0x110423287050f2a 0x1dc43b58449082a)) (q (w 0x104e211802f0da6 0x11bc3f9886f143d 0x1a2a400c1390f2a 0x3e405f859f0a76) (w 0x124c18784131002 0x179406b848f0946 0x211c111822d044e 0x1dac16f85cb05c2))) (q (q (w 0xbc3be86d30ee2 0xc3e0bd84230ef2 0xc3c115c22b0ee9 0x2f614c80bd0ef2) (w 0xb6416b83810d7d 0x14045608aa10533 0x12f44be85c10886 0x45c2328441099e)) (q (w 0x110a187c0bd0ea6 0x2a8214cc1170532 0x12f44be82990b7a 0x1d4c08b8441099e) (w 0x16f457e4299817a 0x45c26788ba8827 0x15f431281b68d17 0x18962de897d0bba))))) (q (q (q (q (w 0xb5c0ab80390d7d 0x104c2228b0305b2 0xa643458625097a 0xc3c3bb85b301aa) (w 0x2f43a981170a02 0x16ac08b8aac8073 0xdec22341578832 0x2f40ab87528533)) (q (w 0xc1c58340398072 0xe408b81c9047e 0xe611580bd0ea6 0x24d205ec02906ed) (w 0x1e941b641578b96 0x21dc46d422b8832 0x287423e89c6861f 0x2940cc857707de))) (q (q (w 0x51c0a1858d0b26 0x21cc00844138cd6 0xcb223ec9a70702 0xf0c01782bb084e) (w 0x197215dc2e10bce 0x179c060847902fe 0xc340cb83410bca 0x172c18a85b505f6)) (q (w 0x105c21c822a82ff 0x8ae30f884e832f 0x202a196c5e10bd9 0x46417944278942) (w 0x13b419885788873 0x19dc34b863f10da 0x49401283b906ee 0x142c21383910142)))) (q (q (q (w 0x50441b89b311a2 0x12842da80e9028e 0xcc614886488143 0xdde09281bb0281) (w 0xf8a025c9f90095 0x15c0258451081e 0x260c1bb88850286 0x29fa025c1270b6a)) (q (w 0xdc4604391838e 0x17fc4f84037824a 0x164c2c88a2f0aa2 0xb2c02d80a50286) (w 0xbf414e8247138e 0x5a406243b98de2 0xf8e2e88824818b 0x251a213c2c10cd1))) (q (q (w 0x124c2f145778ab2 0x2ec43545798b92 0x105423284408b67 0x17b607a82e08b93) (w 0xc6418b8a39108d 0x128c34489f0862f 0x15e425988670bd2 0x17fe324887c8633)) (q (w 0x18962e983751116 0xfee1fd82cb0b25 0x7320dec5d10379 0xc9445641cd8ba2) (w 0x18fe24d84b307ca 0xb7c2f282270575 0x3240d842bb8b96 0xb8407a82ba8cbb)))))) (q (q (q (q (q (w 0x158425d83b48cef 0x186c40e85f7153a 0x5400580130d5e 0x28941da468b8fee) (w 0x13c2e0881a8d2f 0x7bc181477180a6 0x35c0ad815f1003 0x1be2405c04d009e)) (q (w 0x1ff4356889d11c6 0x21c40586b30402 0x2c009801d011e 0x35c0ad86d1002a) (w 0xed2405c04d009e 0xb82412c4bb14e6 0xf8a405c6d11016 0x1bf427088398b6a))) (q (q (w 0x2c009801d1016 0x202e3b886ed002a 0x16ac45a87f50d99 0x12f434b484f8882) (w 0x804427886f899e 0xc040dc86bf01aa 0x202c088815f02b6 0x54005804f0026)) (q (w 0x21c0298051009a 0x1afa100c5b5011e 0x4c005880b935a 0x1bb2427c1b9002a) (w 0x128426d87ef08b2 0x35c3da86b3102a 0x13c35f884f02b6 0x1b2400e8053009a)))) (q (q (q (w 0x54009800b0402 0x245c285487785ba 0x2286029804f0fde 0x7bc06b86b30942) (w 0xc040b0815f0372 0x74026804f10ee 0x4c00582010d92 0x224c3684877802a)) (q (w 0x1aca46dc8771177 0x7425088019002 0x4c00582010d92 0x236c0af8877002a) (w 0x22840798800922f 0x6e446d815f122e 0x1b2443b86d1003a 0x54009800b0402))) (q (q (w 0x2724541890c82bf 0x142437e80a504f2 0x11640a584db0b7e 0x10bc46886ed080a) (w 0x1b8c02188a10fde 0x4e400e85b500a6 0x35c0b080150d92 0x57c0ad811d02f6)) (q (w 0x21dc009804d009e 0xed20a5c00b0402 0x29d42b482711172 0x4c11486ad134e) (w 0x88c04880150016 0x123c24f86f91003 0x35c08e82e30296 0x21dc368815f02b6))))) (q (q (q (q (w 0x13402782010d92 0x540058013003a 0x1bc40938898823b 0x169c4a686728297) (w 0x23c029804f0b46 0x8c103869e82bf 0x110407886d105c6 0x101420782fd053a)) (q (w 0x274281844f1182 0x50c0a086b31056 0x49c4fe80370296 0x21c00a800b0026) (w 0x123c2da8091011e 0x57c2e088208047 0x19ac24f86d50df2 0x4c00e87710d92))) (q (q (w 0xde24780150016 0x14dc10780db0fe5 0x22d416d859f0da2 0x1ab41e785ab080a) (w 0x20ac31384470882 0x127c25184930b96 0x184430d86f90322 0x5e442f82fd0d5e)) (q (w 0x80c0ff81450042 0x1b6437180430372 0x49c2478091010e 0x74376802301ae) (w 0x13f4189800b0026 0x4745698037011e 0x1aca0a5c5b5002a 0x186c37c88e3031a)))) (q (q (q (w 0x217c36a86af0c22 0x2c0098179062a 0x52c189808f002a 0x49c247808f09fa) (w 0xdc376802301ae 0x4c00e811d15a6 0x1aba0a5c0150016 0x13842fb815f8c36)) (q (w 0x127c37886d50df2 0x21040ffc6c90cd6 0x8c06b848f0296 0x47456980370dda) (w 0x540058013003a 0x1be4270808a8297 0x1e64364849f0de2 0x123c00a800b0026))) (q (q (w 0x80e46186ec8403 0x52c2d1844103fd 0x8c06b82010406 0x7424780370dda) (w 0x474569800b0026 0x165c3204023802a 0x1b8c02183270b96 0x1be42da80378db2)) (q (w 0x2c00986af129a 0x230c33586d5002a 0x138c203812704a2 0x1384357894d0df2) (w 0x5400580130de2 0x52e33586d50fde 0xde17d8251006d 0x12fc0ffc5610769)))))))) (q (q (q (q (q (q (q (w 0xdc37c881d09a6 0x138427186af0296 0x1bc420386b30daa 0x74572866b0fde) (w 0x8c2da800b0026 0x5408e8ad3024e 0x52e2fe868a806f 0x11042d5852905e1)) (q (w 0x238c359886f088e 0x14c028814b0df2 0x540058013003a 0x24404780371056) (w 0x74c37e414b810e 0x2c009801d0296 0x15cc4b6414b802a 0x113c2cd840d0cda))) (q (q (w 0x10c27083330a12 0x49c17e829d0db2 0x1102100c5b51186 0x105c4f386b3097a) (w 0x80e00a800b0026 0x279c35984cf0531 0x1445128203076a 0x23c01b882b00a6)) (q (w 0x80435780870122 0x2b4c011814b0da2 0x2c009801d023a 0xbea01bc6d5002a) (w 0x2b4c0938037062a 0xde2da8015023a 0x219427f847f0319 0x4fc50182568297)))) (q (q (q (w 0x10b421782230052 0x16ac2028a9305e2 0x16fc40d845d0d92 0x23c36c86e30296) (w 0x1acc0e181d50372 0x116426d850b0396 0x2b4c0118053009e 0x4c00a801d023a)) (q (w 0x101454a42018016 0x4c40d845d0d92 0x14c00a800b009e 0x80c2df814a8407) (w 0x72c35982010da2 0x116426d850b0372 0x14c02780370dda 0x2c009801d011e))) (q (q (w 0x8c00a811d15a6 0x1fbc07886b2806f 0x54005801313fa 0x2a3436440f181ae) (w 0x13c009881b142e 0x35c02980150016 0x16fc41c86fc8297 0x1bb422c84db0296)) (q (w 0x14c02788bb01e2 0x2b4c0058013003a 0x3c60118015023a 0x168422e81d30dd9) (w 0x47602985a7009e 0x4743fb85e70df1 0x8c07880370b86 0x540058013003a))))) (q (q (q (q (w 0x8c224846e8047 0x70c0ea85fe806f 0x2c0098015003a 0xbec17e829d0dbe) (w 0x5456980370b6a 0x3c409d82e081e3 0x2392078c01515a6 0x45c2678a11079e)) (q (w 0x23c009889a823b 0x8ec036414b822e 0x2c043807b00db 0xed40a5843b0b6e) (w 0x11c408e8117011e 0x740e586b30046 0x54569800b0026 0x244445a414b8372))) (q (q (w 0x28440c6807b090e 0x45c08e814b097a 0x3c43688471082a 0x13c0dc81cb0d66) (w 0x4c00e808700a6 0x5456980230016 0x95a078c0370dda 0x47603089850662)) (q (w 0x14c02785c11189 0x540058013003a 0x1bb436f80f1082a 0x16fc2304037806e) (w 0x4c4c686ae81e3 0x15220a5c0150016 0x1fe4230860d0b56 0x1abc04585bf0c36)))) (q (q (q (w 0x54005804f0026 0x11c2100c6ed00a6 0x6da01bc023006e 0x186c40e84cd0ff6) (w 0x13841f141b7929a 0x253425d81b68407 0x238c37c82030d5e 0x16d441382ed0b52)) (q (w 0x8c23286ed003a 0xc040ac81ef0d66 0xdc088804d009e 0x6de0058013002a) (w 0x153c1fa82c90b25 0x1be454d85d70bf2 0x1b8c18a817f0aea 0x4c00586bf0db2))) (q (q (w 0x14c0288a25002a 0x7401b80d50dbe 0x6dc00a800b0026 0x2b740ac41b78b6a) (w 0x13402782e101ae 0x1afc0db86d10606 0xdc00a80130016 0x83e3fe86cc840f)) (q (w 0x1b8c02183e50fe5 0x129c2f385c70db2 0xb84013849b1482 0x4c00e822705be) (w 0x1b4416f80150016 0x26740c44299836e 0x93427086af0b7a 0x2fc05d82fd089e)))))) (q (q (q (q (q (w 0x9c14c822701f2 0x1b6402182e105be 0x2c009801d00a2 0x1b7c2118139002a) (w 0x8c01b84650dda 0x2fe2da81b70da2 0x186c2fb8a9d1049 0x4c10186af0bae)) (q (w 0x7410780150016 0x1bb400a800b0026 0x81c011803708ca 0x1b442da80bf0df2) (w 0x27c12b40bf836e 0x2b64011409f84aa 0xc040ac4189817e 0x5402786d10f6a))) (q (q (w 0x8220dbc1ef009a 0x8a426986ad0ad2 0x4c00580bf1002 0x35c1718223002a) (w 0x13c0ac8037036e 0x80e01b81ef009a 0x1b341608913140d 0x7bc02980510b5e)) (q (w 0x2fc00e820302aa 0x1b7c00a80130016 0x27ba101c0370046 0x14c02889150ae2) (w 0x90444e86fd040f 0xb740c486ed0406 0x1acc01b85b5036e 0x80e0058013002a)))) (q (q (q (w 0xed425f899b1609 0x14c02883d7144a 0x12fc34b42098bae 0x8242aa807b0326) (w 0x2c043805300a2 0xdc2da80d50bae 0xb244ba828680f7 0x14d416a82710ae2)) (q (w 0xc543f386ad144a 0x1ec18182f10b4a 0x144026804f02b2 0x354048808700a6) (w 0x2c00986bf006e 0x1acc42785b5002a 0x80c00a800b0026 0xdc44987b480f7))) (q (q (w 0x54359807b002a 0x1b2203dc00b0026 0x1ec37c80bf124a 0x540058013003a) (w 0x6e44aa846080f7 0xc0417681590b4a 0x35c07984050da2 0x23fc3768837085a)) (q (w 0xdc029804d009e 0x1b2400e807b0942 0x54009800b017e 0x10b457688148407) (w 0x35447f86ed0b7e 0x14c02782030d7e 0x1ec25080370b6a 0x2c05f86c9003a))))) (q (q (q (q (w 0x1bb2101c0150026 0x13c202840701e2 0x16ac45a40f180a6 0x14c02785bf08c2) (w 0x35c3fa86ad08d6 0x205426d80f1085e 0x35444f81d10da2 0xdc01185b50d7e)) (q (w 0x1b2400e807b0942 0x54009800b017e 0x194c12381a081ab 0x1b8c02186350fe6) (w 0x57c1ab42098db2 0x98c18583130656 0xdcc11d82090d9a 0x234420586df06e2))) (q (q (w 0x54c4d987ef085e 0x1be417682eb01ae 0x128409c802311c6 0x80c05f86c900f6) (w 0x16d406a80370602 0x540058013003a 0x13dc1e884d68047 0xf8c357814b103a)) (q (w 0x14c027846109b6 0x54009800b0d92 0xdc0c486ec806f 0x16942d588e30df2) (w 0x7403d817b0046 0x54009800b017e 0x1b42011c5b501aa 0x1b2403d8023113e)))) (q (q (q (w 0x54009800b017e 0x123c42f814a8047 0x3a4574842f0df2 0xd5a01bc407024e) (w 0x52c30f85fd0672 0x10bc528848f0df2 0x35c2038091011e 0x134027830102b2)) (q (w 0xdc362802303f6 0x6741dc88c2806f 0x10c36f838f028a 0x1bc428086d90dc6) (w 0x1be4203812708a2 0x2b4c24788ff0996 0x2c00986b3036e 0xb7419d8037002a))) (q (q (w 0x221203dc5b50046 0x146420083cb1156 0x108c04386df08da 0x1bc426d81f50892) (w 0x6dc569812700f6 0x5401b86b305ba 0xde011800b0026 0x5fa03dc3cb0801)) (q (w 0x2c35f86d90dc6 0x2fe01b80150026 0x17dc54e84b703fd 0x1abc04586190bea) (w 0x54009800b0046 0x1afc13c80bf0df2 0x540058013006e 0x1abc2798200806f))))))) (q (q (q (q (q (q (w 0x1bb400a800b0026 0x1a944c18644817f 0x174c3d0829f13b2 0x10c00a8ad301d2) (w 0xf8c4f785010dc6 0xdc03e86f9017e 0x116206ac5b50046 0xf8c26d80d508ce)) (q (w 0x13c03e86f9017e 0x1bb401185b500a6 0xc040b040bf806e 0x134027846703f6) (w 0x2941b8839881ab 0x1742a281470d12 0x19140b786df0622 0xa7c35086a50cae))) (q (q (w 0x27bc4ec812113aa 0x217c3d083e30656 0x2142da80430ba6 0x8c28086e30db2) (w 0xdc37680d515a6 0x1b5400a80bf0046 0x63c03d820a810b 0x1fe42178179091e)) (q (w 0x21435784f301e2 0xdc376808f010e 0x2fc359802303ea 0x1b540058013002a) (w 0x16ac45a83d2810b 0x16fc3fc846102f2 0x13c00986af09e6 0x21c02980150016)))) (q (q (q (w 0x81c0fa86ed011e 0x2fc359808501ae 0x1b5400a800b0026 0x16d401180370dda) (w 0xf8c37e40378cd6 0x208422c85bf09b6 0x14c027841508c6 0xdc41580230b6a)) (q (w 0x2160438091011e 0x2fe0fd830115f1 0x189c356823b15dd 0x4c51285bd14a6) (w 0x187402980510016 0xc4c2e585e50a9e 0x20ac05f8ad31186 0x21c048808f006e))) (q (q (w 0x1bb400a804d0046 0x4c42f86af010a 0x21437681270016 0xdc41580bf15a6) (w 0x1340438091011e 0x51206ac023002a 0x35436a40f18302 0x8ac42f883e81ab)) (q (w 0x49c06a86f90c3e 0x5436a80bf15a6 0xdc4158023009a 0x1bb40438091011e) (w 0x2bc437640bf810a 0x56a042c0bf010a 0x1b14234811115ba 0xdc41580bf010a))))) (q (q (q (q (w 0x23c043804d009e 0x202a01bc0230122 0x35c0ad81b903f6 0x279c36282e108d2) (w 0x54005804f0026 0xdc3688023009a 0x1340278854810b 0x146c0d8818c809b)) (q (w 0x1b5435781f50c3a 0x2b4c0938af110be 0x131442b86ed009a 0x4c00a80850d66) (w 0x2bba026c0230016 0x28942de854f14a6 0x172c16f85e50446 0x1abc1ec861d0df2))) (q (q (w 0x230c42f86d50626 0x2b4c376812715e2 0x14c028846908c6 0x1acc01b86d10046) (w 0x2c0098015010a 0x8c449804c8047 0x1aba011c0370da2 0x1ab40e686f9113a)) (q (w 0x17b416f87fd0576 0x1b64371804305c2 0x1b242da80370da2 0x54009800b0046) (w 0x29b40cc83408017 0x4e16f82e1011a 0x1b643718043062a 0x562da80370da2)))) (q (q (q (w 0x2e00a800b0da9 0x1bd200ac49710b9 0x136c305400b8016 0x14d435c84610ae2) (w 0x217c4618243023e 0xcac1b6836b0f42 0x1172011c00b0ba2 0x19ac35f40378f76)) (q (w 0x8c36b40438676 0x1afc2d882eb0602 0x1362d085a904f2 0x13e27289c90a15) (w 0x260c030830f0285 0x14e005809880a3 0x1d72042c00b0e1d 0x2c1d240878016))) (q (q (w 0x23e005836c811b 0xeba048c00b0761 0x2c1b440998016 0x3560058772817f) (w 0x27820a5c00b11f1 0x2c3c241538016 0x5860058a5682bf 0x25a0c0c00b0351)) (q (w 0x2c0f440978016 0x6a6005876c8313 0xf201fc00b007d 0x2c57f403d8016) (w 0x2e0058196836f 0x261a0cbc4151021 0x2c2a0f4c2c7064a 0x253c18841ff8582)))))) (q (q (q (q (q (w 0x3d407980e312d2 0x15cc19482e10403 0x27bc19583e3048e 0x174437787930f42) (w 0x80e3fe802f137a 0x1f2c3ee866b0d3a 0x155455b85f6840f 0x227410187de8413)) (q (w 0x1f7416f82290e96 0xa8c0c042038f96 0x6cc0d583588303 0x298c10441b38266) (w 0x1f2c17080f30e62 0x1f741038203035e 0x3f43258816835f 0x1cc44eb81e88407))) (q (q (w 0x15a410185d91012 0xd140cd82e101ae 0x1bbc3c987b912f2 0x1f7416487fd0e96) (w 0x73417041af835e 0x20743ef81e985be 0xbc37787930ad2 0x71c467420384e6)) (q (w 0x1f720e3c1470286 0x6be0d787790406 0x6be0d787fd0e95 0x80e38a89850f55) (w 0x81e0428ae700a5 0x1ca2104c3130905 0x82e0d78763021a 0x2a9c53c85670a59)))) (q (q (q (w 0x1d8c11f838110e6 0x1f4a107c7dd035e 0x1e4c3dc81970096 0xb5c08b873101ae) (w 0x1d8c0888715158a 0x158407e404b835e 0x1f74115c5f70bea 0x117c14782f284c7)) (q (w 0x1d8c02583011062 0xa3e3358779035e 0xb5c16c820f0039 0x12e0d787630096) (w 0x1a740cb89930fa5 0x1f74025828f0e2a 0x210a025c66b04c6 0x6bc3b18ac505d2))) (q (q (w 0x12c2ec80fd0c96 0x3f44d7420f8fba 0x1f742ec85db14f2 0x17ac57740fd8096) (w 0x176c2ec820f01fa 0x2a3a025c7dd0096 0xb0410140fd8602 0xbb442189dd0416)) (q (w 0x17ec07e82eb0446 0x1de42fc85a90096 0x1f740d787630cd6 0x1f744c687de8407) (w 0x12c3e5866b0ef2 0x1f742b38202841f 0x176c07e85f68407 0x741058a0084c7))))) (q (q (q (q (w 0x1d8c18088311086 0x184209420b835e 0xa3e37787930f72 0x260c147862907f9) (w 0x164c3c987b901d2 0x72147c58d0ae6 0x210c4b789ed1402 0x1c54147873104c6)) (q (w 0x153c3a582c10416 0x11cc2ed85f9102e 0x19ac3bc89a714f2 0x1f2c3ee81af0ec6) (w 0x80e101820f0096 0x82e335820b0ef1 0x84c3ef869d0411 0x16a42da898312c2))) (q (q (w 0x8e43f782eb0fa6 0x740bd80e9003e 0x1e4c3dc8849089a 0x1f740d787630cd6) (w 0x12c3e58203091e 0x120a104c20b0e2a 0x19ac3ef808b0d3a 0x83e02587cb0fba)) (q (w 0x1f4c2ea831312c2 0x3a43f78983085e 0x123c3c987b90e62 0x1c5402587cb0406) (w 0x29ca131c01f0416 0x29e456885a913d2 0x134c25f826b00ea 0x1d8c335877904c6)))) (q (q (q (w 0x1d2c10187dd035e 0x148c01a811a84c7 0x6bc3b18263003a 0x82c101804b0fba) (w 0x1d8c119874b0412 0x1d8a01ac74b035e 0x13a2104c1af13ba 0xb6410482f101ae)) (q (w 0x6bc3b1874b006a 0x1f2c101848f0fba 0x252c58440358096 0x16d412a825b00b6) (w 0xfcc4b041af8cd2 0x10243f9855b0b26 0xdbc40e842d0fbe 0x6bc1118aa70ac2))) (q (q (w 0x1ee42a386691526 0x19ac3bc86ef0f26 0x1c5402587cb091e 0x14dc01a82c10416) (w 0x1f7426984bf14f2 0x9ec10741af8406 0x10bc2ea862b0626 0x260c2a386691526)) (q (w 0x1cc407487ef0fa6 0x1c5401a82c1035e 0x1ee4101848f0416 0x12c3e586ef0f26) (w 0xb6400e40358fb6 0x3fc221401d85ae 0x18b425482448097 0xcac091885f10ce))))))))) (q (q (q (q (q (q (q (q (w 0x21ec01a41238b8a 0x12b452441af8e96 0x4e01780128407 0x61e0af818704d1) (w 0xc2c121825d055d 0x177c103420985f2 0x1ee43c9817e840f 0x6ba105c7db006a)) (q (w 0xd340c3420f889a 0x424788c8830f 0x172c06b89ed030e 0x1f2c03e820f0e62) (w 0x61e0d780350fb6 0xcc24289030a59 0x178402080010316 0x1060d78075006a))) (q (q (w 0x1040af83511455 0x61c45a85a9003a 0x1de413989dd041e 0x1f439881af0416) (w 0x10601a87db0f96 0x10418089dd157d 0x82c3bc807d0e62 0xd43e581af04e6)) (q (w 0x1e4c37786768083 0x1d8c01a87cb0f72 0xfdc45a40418082 0x230c26d81870fa6) (w 0x1d8c11d832b07c6 0x1bbc33b85b108e2 0xd40d787b90f26 0x1043ef82790ef2)))) (q (q (q (w 0x61e3ed87cb0272 0x1f400e8a770e61 0x19dc3b1830107ce 0x9e43bc81870e2a) (w 0x1e4c37780410fbe 0xd43e581af0f72 0x61e18083e68083 0x11d405d844f0fa5)) (q (w 0x1c5407c85c90822 0x179c08a848f000e 0x17942ab85510c7e 0xb7c06b8027044e) (w 0x1ee43c986ef05c2 0xbc21181af04e6 0x45602080350b96 0x174c24d89830009))) (q (q (w 0x17942ab85511116 0x44439887150b6a 0x1f6c02080d7022e 0xd42e581150ec6) (w 0x14b42478904800b 0x74105c3810f0e 0x10400285cb05e2 0x277401a81150ec6)) (q (w 0x6bc13981150ec6 0x7619589a0800b 0x2a742fb8565150d 0x1060308396806b) (w 0xf6c296854f0b1d 0xb7c111825307c2 0xf741cb839306de 0x187c002411587b6))))) (q (q (q (q (w 0x7d60fa8004835f 0x12107c61d0009 0x130c00242338c32 0x94e2348004848b) (w 0x12131c5130009 0x132c00242698a22 0x7c60f8800484d7 0x12147c4c50009)) (q (w 0x13240024299898e 0xabe2608004853b 0x1215dc4f30009 0x13d400242c789e2) (w 0xc3e1ff800485db 0x12193c4670009 0x7ec002433188c6 0xd0625a800483f7))) (q (q (w 0x121a2c5150009 0x12e40024369896e 0xe96277800486db 0x120f6c1ed0009) (w 0x79c00241eb83d6 0x7f60fe800483cf 0x121d7c5210009 0x146c00243b18a2e)) (q (w 0xee628e8004876b 0x13fa002c5190009 0x140423743cb8a02 0xf4628084d4879f) (w 0x11aa1e9c50109ad 0x140431043d78a02 0xf8e2dc83e287c3 0x67a1f9c5b913dd)))) (q (q (q (w 0x66c485419f8b72 0xff62dc862287ef 0x282011c5b90045 0x16e40e640a18396) (w 0xb26164869a839b 0x17444e185b10f79 0x17d42a7868687ff 0x10361ff87c50bae)) (q (w 0xffc20682c904c9 0xb2614c85fa84cb 0x2d61da80b50761 0xdbc3a1854f1105) (w 0xf6c1c985770d0e 0x1d6c13287c107ba 0x1cea08ac7a3022a 0x122c2d642658cd6))) (q (q (w 0x2bac00043b18912 0x2b6c3a043db8846 0x286a1eec2490c92 0x159c47343ff8036) (w 0xb7a206c5d90bb6 0x104e29684118446 0x17642ed881f081a 0x11142f7852c889b)) (q (w 0xb8416f80d70446 0x17642ed881f0b4e 0x118e13c897c88b3 0x133422244678ace) (w 0x17642d3803b0022 0x11343ac44698bb6 0x207c2968237089b 0x11ae20685d90bb6)))))) (q (q (q (q (q (w 0x133422281050899 0x11a423586ab0032 0x207c2d3840d0a5a 0x197a206c5d90bb6) (w 0x8ec22f896513fe 0x9e435f845912fe 0x1fdc2d480190036 0x207c2348223081a)) (q (w 0x1c0a226c5d90bb6 0x299407f871f134a 0x1cfc39c8541011a 0x169c22284690fee) (w 0x13342ec85db103e 0x180411182df089a 0x176c40f85a7088a 0x11ae22684cd0bb2))) (q (q (w 0x11be11b81050119 0x13842b8832b0c0d 0x11941c587610a6a 0x1ce416089850e06) (w 0x1fdc2d08541042a 0x6bc5518223081a 0x11ac22c85270bf6 0x169c266844508de)) (q (w 0x176c40f8469089a 0x225438142158bb2 0x23453280ff0e3e 0x11ac22c81af042a) (w 0x111423780d7081a 0x176c40f84690b4e 0x113426685fb0bb2 0x8c54f42158a4e)))) (q (q (q (w 0x25f422c899f08be 0x6c008844504f2 0x14b42b385ef0032 0x169c2d4881f042a) (w 0x1fdc2ed85d90b42 0x6c008804c8047 0x1fdc2ed85d90032 0x8562d482ea809b)) (q (w 0x1d1c14682b1067d 0xf543ba831b0fce 0x8c10a85fb01fa 0x159c29683cd0fee) (w 0x554586431b809a 0x1c1456a832c867f 0x9e43b78777067e 0x17ec07e831b107a))) (q (q (w 0xdbc2d885a7042a 0x159c29683cd01ae 0x3f63fb8023009a 0x159c29683cd1059) (w 0x1fda026c0fd009a 0x6040c940fd84f2 0x1c8444688b90322 0x1cec17080d701e6)) (q (w 0xf5429683cd0ffa 0x25f43a987750ace 0x1342ed85d901fa 0x4c41ad41818046) (w 0x18c00185350716 0xd4c1a782a91112 0xa3414580d505a2 0x17642d085e10bf6))))) (q (q (q (q (w 0xf540c080230bae 0x159c296837f079a 0x24e049884a842b 0xa941eb84550a69) (w 0x18c169816302b2 0x1154496891480c7 0x58c0ac83d7023e 0xaa40018063015e)) (q (w 0x1bfa031c353069e 0xfca057c72d1242 0xa9612185350ae2 0xf2c22d838b0f42) (w 0x2bc0c881e5019a 0x2be06b89bb149e 0xcac1f985710411 0x16c41a580af0312))) (q (q (w 0x9844cc85b2815f 0x27cc0e6885f0656 0x2bc001813910f2 0x24f416f802700c6) (w 0x169c2f085fb035e 0x176c2ec85c30b42 0x8c3fb85b10bae 0xdfc1e683d50302)) (q (w 0x35c10a85670a5a 0x1ff44b2406385c2 0x4405f852d0ad2 0x176403180190036) (w 0xfd444040638bb6 0xe6402f8648815f 0x2704066c3f50726 0xc9c3814181937a)))) (q (q (q (w 0xe5458683f500c2 0x14d41c2838b0726 0x1e841f982430ae2 0x1fdc2d885a10b4e) (w 0x267c296875906de 0x13602680630bb6 0x1fdc031c2790ef5 0xd441964189809a)) (q (w 0x1d1429683cd0bf6 0x6241758301030a 0x13401185db0b52 0x6020c4c04d0eca) (w 0x8262188407005e 0x3cc38b814d0e65 0x6bc10480d701de 0x9e43bd87cd0bf6))) (q (q (w 0xf540c480230fee 0x14b43d683cd06de 0x1343a285db030a 0x6260798836809b) (w 0x27fa104c5270099 0x8ec3a382158446 0x8dc36488310e22 0x1e9c0268023047e)) (q (w 0x20ec12d42a98046 0xcac17d87a1048e 0x1b743a082c10cd2 0x16c454b81150b62) (w 0xc6e11d82230e16 0x8fc18d88310d55 0x1eb402687f7046e 0x20c44ff87168637))))))) (q (q (q (q (q (q (w 0x8ec11184a50e9a 0x952196c31b009a 0x8fc111836b054a 0x68c3f642a5846e) (w 0x95430282fb04b6 0x16c44ff87070656 0xa9405c8831022a 0x88c2e185a10582)) (q (w 0xc6c19687f7009a 0xb2c1ee8a02854b 0x95c19585d31186 0x20c43808061130a) (w 0xa9439e86ad0172 0x8ec11b823f0446 0xcb43fb85b1009a 0xa9608a82a90636))) (q (q (w 0x902154c1af0591 0x21aa164c00d002e 0x1e8442f81d3048e 0xcb6208804c8637) (w 0x137c230859507bd 0xf8c08f876109b6 0x222c42f89c103a6 0x1b3c3ac85b10656)) (q (w 0xaa419687650eaa 0x1fdc2d085a7076e 0x802104c2a50412 0xf8c12389b10ae6) (w 0xb8c3d0885f07e6 0x16c4139832b11ee 0x25fc1ff867506be 0x6400d80110e8a)))) (q (q (q (w 0x17642e182090f06 0x13411187f70bb6 0x1f32011c023054a 0x4540c14201954a) (w 0x82608a88ce8307 0x2582152c11512ed 0x45431b42a9822a 0xcfe08a88ac865b)) (q (w 0x19021a5c1151295 0x454322435b822a 0xf5608a863a876f 0x1a221ebc1150d21) (w 0x45431a43dd822a 0x103608a886c87bf 0x1a1d0c1150741 0x4544114007822a))) (q (q (w 0x9ee08a827a8863 0x84a226c1151395 0x4544e34213822a 0x70608a81c088ab) (w 0x19ba22cc11510d1 0x4545014469822a 0x11c608a8a2888d7 0x22da241c1151219)) (q (w 0x4543f64485822a 0x122608a87f2890f 0x89204ac1150129 0x4540b34225822a) (w 0xa4e08a829282cf 0x2b32245c1151611 0x45418b44a9822a 0x5fe08a817e862f))))) (q (q (q (q (w 0x142050c1150141 0x45418c4051822a 0x52608a81488633 0x48a0e3c115038d) (w 0x4540094123822a 0x12d608a86768027 0x1d4a08ac1150c7d 0x12e611184b785be)) (q (w 0x96c42f89b1090d 0x12e411d895904aa 0x1dac05c804d0446 0x1dbc3bd808d0b62) (w 0x17642ed87f708c6 0x12da07ec0fd0046 0x134111823f04f2 0x1d4a12ac7f70046))) (q (q (w 0x9e439d84638ffa 0x95407e8237046a 0x8e02687f70046 0x248a026c09d08a9) (w 0xfd44c740fd8ab2 0x12de088852284ab 0xcfa25cc5d71299 0xa40a144c18cf6)) (q (w 0xb2c08e846b024e 0x21f434982570732 0x1cf405c8061130a 0x22d411182150d5a) (w 0x8fc11b82e505d2 0x155400c411d87ea 0x642172c023134e 0x1a920c8ca990f1a)))) (q (q (q (w 0xda43c144c38d06 0x12241b38af4898b 0xbc17084c78742 0xab615680528993) (w 0x1312265c1f506b1 0x175c11985f7153a 0x135641f882e898b 0x135e0f681fd00a5)) (q (w 0x13863f885690f9d 0x1384274c0230be9 0xab60d682ac89c3 0x288414081090299) (w 0x536167815f0002 0x57e27087f10f9d 0xa3414380a90559 0x35404283548153))) (q (q (w 0xe82042c1ed03fa 0x19c42ab85e708f2 0x83414b853f04ce 0x172c139830b061a) (w 0x16d43c5815f05f2 0x1a9c29641ed8f9a 0x57c2a786e0841b 0x148c180811a8503)) (q (w 0x9c40a680171092 0x14b4145837f079a 0xb441038783041a 0x57c2a78281059e) (w 0x8ec48485bd0f9a 0x7b4189832b0fa2 0x1f343c5817f0eea 0x5c27487ce802f)))))) (q (q (q (q (q (w 0x122200bc15f0a9e 0x21fa08dc16902d6 0xa642f9414d8486 0x20cc33086c882bf) (w 0x23d43d341ed9086 0xb0401185f50a9e 0x23d2103c0170e8e 0xa5e2ac82818582)) (q (w 0x1d1c10387cf0f4e 0xda42fb4207802e 0x8c27485610f06 0x11e601185f6855b) (w 0x81c23c82990559 0xab452c87ce855b 0x57a156c0170e8e 0x1584262415f8ace))) (q (q (w 0x21ec3a344c589d2 0x13143e74017802e 0x81c15687d1002e 0x81e18081ec802f) (w 0x4a156c5590b19 0x191c2cf4013862a 0x138612285f2898b 0x2c3a277c4bf155d)) (q (w 0xbc17e44f180b6 0x22d4291833c89e7 0x17e4544806d087a 0x8ec01185691026) (w 0xf9c42486ae80db 0xd42fa433d9066 0x6ec2354035907e 0x71c1a580d9028a)))) (q (q (q (w 0x280435740d9848e 0x6ee421896f1476 0x71e11680eb05c5 0x10e21a5c2d91089) (w 0x10e640c86b30472 0x15cc27ac3df0d49 0xf8c1f988c309d6 0x254a27ec5d30656)) (q (w 0xbec2b981a307be 0x68e2e288ed0c06 0x1360a0804d0285 0x142221cc8490871) (w 0x11f227fc50b014a 0xe439045018232 0x157411b86d68073 0x13fc241850a8a07))) (q (q (w 0x103c094844e8a17 0x1b1c39181cc8a23 0x144e3fe82df05c2 0x145636387230969) (w 0xc042ac8a0f0b39 0x219c13c87210e3e 0xce228bc7350a26 0xa9c4ed82f30062)) (q (w 0x6bc419835706ba 0x74c2fe830103f6 0xc6289871f0a2e 0x144e12982451005) (w 0xc601882790e41 0x17dc1b485610e55 0x1bfa28bca9d0bea 0x512018c0311326))))) (q (q (q (q (w 0x18415982bf08aa 0x35c51a42b3930a 0xace159822305e2 0x18340d6857f00a5) (w 0x16fc15d83b5016a 0xafe20c808e835b 0x14661e083bd0725 0x56c40185c9026d)) (q (w 0x111c53780890162 0x59e1308166826f 0x58e0fd825302c5 0xf228dc3b10919) (w 0x19c0b3403d8662 0x12ec438406780d6 0x59e2b0892880d7 0x8c2fa85f7097e))) (q (q (w 0x148606d846a8a3b 0x120a29fc1d50411 0x257c54184ff009e 0xd0a2a4c4df0b9e) (w 0xcc45094343846e 0x17942a784128abb 0x6bc11544138b96 0xf041de83988aeb)) (q (w 0xb7c0de82e0877b 0xf0601185ac837b 0x254409082f50f39 0x94402d84f1009a) (w 0x1f444584a90862 0x19ac36585cb0ba6 0xf7c32d83a10ce2 0x155c3a685b50e7a)))) (q (q (q (w 0x1c72026c551002a 0x1cea128ca2100fa 0x9921efc66b1062 0x9461ef834304a2) (w 0x13438082e10e72 0x94425a8738809b 0xf6a128c73d0d96 0x1c74128826503ea)) (q (w 0x134524849f095a 0x1cf40bf404d8e9a 0x95a128c73b0e9a 0x14b212bc021004e) (w 0x15442574265920a 0x1cf436580090bc6 0xa4215874d0b6a 0x1c02004c04d0852))) (q (q (w 0x88c3a089e31062 0x2412382510686 0xdbc026842b04ca 0xdbc13283430172) (w 0x2004c04d0856 0x1d34247849f03ea 0x1922132c71d0846 0xe541cc840707f2)) (q (w 0x18444585d3085a 0x243a685b50e82 0x167418087010b96 0x99402680d704a2) (w 0x1674180870101d2 0x26128804d01ae 0x1ce439e86cb0969 0x73416f40098012)))))))) (q (q (q (q (q (q (w 0xabc1a08964809b 0x996170873884a3 0x17241edc0d70222 0x10a60118ace87bf) (w 0x17e40b383db10e5 0xb7c39c442b8046 0x10aa257c2230686 0xa5418c44298852)) (q (w 0x14b42a788f50b16 0x94c20c83f5095e 0xf6c39e8447088a 0xbc218cc4290e9e) (w 0x7343a8442b836e 0x3e2257c73d0d96 0x83c288873b0292 0x1b2c00283af09b6))) (q (q (w 0x15fe3a685b50e7a 0x100404480b11569 0x4e421184af0afe 0x9c35682050e92) (w 0x1cec0a4871c8113 0xb8404481fb03e2 0xf6c39e86cb05be 0x86a044c7390e9e)) (q (w 0x1d442be8a250a4a 0x207c215808903a6 0x1104420837b0d5a 0x111c3cc892f1006) (w 0xf7c1c587491556 0x1e42044c42907b6 0xc6451285250556 0x94c0e987510716)))) (q (q (q (w 0x2c61ef87490112 0xb842598557098d 0x81439c80590bca 0x3443c486ad0602) (w 0x1c740c881ef09f2 0x172c0bf88e30e76 0x177c02a85bd1602 0x10d440f839908e6)) (q (w 0x2c418c836f0702 0x94c0e983f50ea2 0x10a43a783db0112 0x1cf436583df0e92) (w 0x2b2a02ac74d0b6a 0x1541e785bf04aa 0x1842044c5df06de 0x2bc4189873b041e))) (q (q (w 0xb1c02a87011186 0x210419887490bbe 0x22642080890b7a 0x32c35682d704c9) (w 0x22406b85bd0b5a 0x22620b83810bbe 0x1a32058c2d710b5 0x1d242308191870a)) (q (w 0xf8c461811f09b6 0x154380832b10be 0xdbc20b80890ea2 0x17044c987488437) (w 0x207c04487510436 0x10aa044c0550e02 0x49c442421b8832 0x10640db852c84cb))))) (q (q (q (q (w 0x99440280d7088a 0x1c74470855d0e92 0x172c04480550e02 0x86c22243198e9e) (w 0x22418c81170f0e 0x1c7420a8a7c8437 0xc5446188a90e92 0x1c0410d84b90e76)) (q (w 0x1cea10dc08900aa 0x279c38e83d90026 0x154380873d0d96 0xc54209874e862b) (w 0x86e044821b0e72 0x157422280d70c49 0xcac4618749082a 0x16d4044821b0ea2))) (q (q (w 0x2263a680550e02 0xbf422a80e501b1 0x5140a185d31116 0x3964b1852c81b3) (w 0x211c3a7421b87ea 0x1d0402a848f09a2 0xc664d38088862b 0x69a1edc0090e8d)) (q (w 0xf7e092819f09ca 0x10060b3836908f1 0x1102118c5430461 0x732209c4150662) (w 0xb7c170873d0d96 0x18341fa8918839b 0x1cec30d85bd0afa 0x91424785d70cd6)))) (q (q (q (w 0x10a425d84cd12ca 0x1c7417080e70e02 0x1d44335873b07b2 0x11c21ecc741039a) (w 0xb7c39e86cb146e 0x172c1ec874f0966 0xb8402a870101b6 0x36e3a083d90e9e)) (q (w 0x183446182bb0e91 0x1774484857d0626 0x1c0406d820f0112 0x1d04335873b00aa) (w 0x243c0e687510b7a 0x230a06dc3d90e9e 0x94404443d98626 0x9142ec85f68113))) (q (q (w 0x11d427e4251835e 0x1d44214c55707c6 0x170c2ee85e70bca 0x10d63a685b50e7a) (w 0x1cf4479842910cd 0x1d3c02a87010b6a 0x224335873b04a2 0x2422214c7410e9a)) (q (w 0x11c6335873b041e 0xf643a483310359 0x10a43a8820f08e2 0x1d3c02a8701086a) (w 0x1cec3a0808904a2 0x9443a7890f0cd6 0x1d04335873b0112 0xc54471871c80ab)))))) (q (q (q (q (w 0x1ffc10580b08113 0x1c7408b859d023a 0xfd4044870114b6 0x36c39c874100aa) (w 0xc643a740898b96 0x16720d6c7410112 0x22ba128c3010222 0x94438043158396)) (q (w 0x123c268871d062a 0x154044874f035a 0x1cec06d87390e82 0x43405840558cd6) (w 0x1cec18082f305d6 0x1c0441883430cd6 0x13a2044c66b0e76 0x19ac39d81af0802))) (q (q (w 0x3a44fe80a08163 0x1b2c28e871d01b7 0x2c43a687470e7a 0xf8a086c0550112) (w 0xcac2e8830d1356 0x1d242f881670836 0x186c3a881d30046 0x2c4335873b021a)) (q (w 0xfcc12e896682cf 0x259419585d10616 0x15540b385f9097e 0x1b2c05080230e3a) (w 0x186c3a881d30e7a 0x2c4086866b0e76 0x1543a3874d0112 0x70c19983de8113)))) (q (q (q (w 0x224004874e8163 0xf6a004c0550e8e 0x227c38e408980aa 0x1d1c00487390a3a) (w 0x2243a7861b00aa 0x1563a8866b0e76 0x15400481cd0e71 0x15623582fc8013)) (q (w 0x23a044c3f90b25 0x21cc22282e50036 0x436268847d134e 0x5d43ff82d70351) (w 0x43454c881f0a56 0x269c2aa81170a02 0x436011880909a2 0x18ba0b3c1d30ec1))) (q (q (w 0xb7c060847b045e 0xc3413086051382 0x6b62e8802f10be 0x1f220e1c5d914c5) (w 0x74c38941cd83a6 0x164a172c71b045f 0x174400e42eb95ee 0x7060e08a26803b)) (w 0xc66011826b102d 0x174418682610235 0x237 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,990908476992716921),(1,990908476992716924),(2,8191345279406278180960),(3,262472305979671137239836409884),(4,1409068),(5,7859263330040407040132),(8,128657491853445),(9,36288246226950),(10,68725584338964),(11,140751716917332),(12,128657491853459),(13,128657491853475),(14,801730904565211254),(17,2072827),(21,37936372588549),(22,382846103521042437),(23,974901),(24,85770430504988),(26,9445877019147159052414),(27,74356907868128918665101458),(28,9298023770805032714268),(30,9224362946984592973920),(31,108312969625746),(32,43985364631577),(33,89070240825409),(34,29017208385589903601377289),(37,7969952822025031721107),(38,4685770261437643661318),(39,4686022498754461663263),(40,22065331380862639927361540),(41,11678236816),(42,35665746783969374971756548),(49,12885942392),(50,972894631594500229),(51,38385830022230123812593670),(53,1139531116745236676),(54,9372085517260313436286),(55,128657491853432),(60,8389402701),(61,14026932365),(62,8389304349),(63,7449468964),(65,6510092319),(66,77380661164109753815933024),(67,12819243169),(68,59378527240209),(69,139105066270805),(70,112710814679172),(71,116009349562500),(72,129203489095812),(73,11879678111),(74,4612028328287314362374),(75,7933059319582954913945),(76,120407396073604),(79,2550431761),(80,299610809131410504215274135558),(84,8707723487088370548897),(86,7969822186296669536388),(87,9076545735134456348720),(88,69825498177561),(90,9445732885817342435424),(94,1459208065542299669),(95,108312768168068),(97,123615100264523036400721926),(98,46731190542355),(99,10805764245),(102,3579055700004345069598),(106,106114751766686),(108,2393562037668077222523458874834950),(109,36573585094535086344445958),(111,9482495748132473831468),(114,107763146031152),(120,3431225015844542259208),(123,1338767789881998520019520950681604),(124,1703885825068828578298268649308164),(126,69827377725485),(129,40136872304657),(134,1139527815861207197),(138,562986240862035974),(141,2576128485924116466603181362692100),(142,6826110549521307607065),(145,572025877857583149),(150,10256777031044749778962),(153,86871620378770),(154,117658348617879),(155,66498890031626077468827796),(158,171156578727288853),(164,562986241667342342),(165,7969952807730374017172),(166,135255902707751),(167,40134322102292),(168,140754468946085),(169,129204227448978),(171,68726725288021),(174,53331213467716),(175,1153060609606656096),(176,66498890031626628634001540),(177,64382421166437909448949856),(179,963869284827406388),(182,14228652116),(184,1126035161471164563),(191,68727597449281),(192,4686004472810341736516),(193,15287460704464458832890139725329989638),(194,139104127500408),(195,869294245495906437),(196,436895897662955549),(200,109406306467865),(203,137453383622834),(207,69823149367323),(208,10256921177020090744850),(209,2576175540340437347774989146275902),(210,35666521794945941290295302),(212,8117526748223207784580),(214,314466088864861714628500226054),(215,141304224292960),(216,14966546578),(217,9445602257234597961874),(219,116010624786578),(221,1144015472569852030),(222,38387748501637535575146502),(224,1783454592047120390),(225,17181941995),(226,4686022498754193219646),(227,3556974597),(228,864790645264547988),(230,963886877013450836),(233,8523620439),(235,9224480051020600803506),(236,972894631594598548),(238,14647129172423903256582),(243,88521357631584),(244,4686004455765696675846),(245,88521357598816),(246,954864288220258388),(248,88521223381088),(250,106113677893728),(251,25994856929566480065085456),(252,1053962173263577112),(253,106113677860960),(254,106113677795424),(255,3557138470),(256,954846691939754005),(257,563009332753702932),(259,954869236022583380),(260,19948973277232295430979588),(261,64381904567529103248302202),(262,129756600500365),(263,141304358510688),(264,53332488216599),(265,4353728873057398947844),(266,90714608607257),(267,53332488200209),(269,882795693428252720),(274,262470491963644308955798323206),(277,1153060609606721632),(279,963853891664617496),(280,64878635999314),(281,141304359002208),(290,139103053717600),(293,11678310562),(296,959372835649953836),(297,119311307055200),(298,109407917121604),(299,2550308869),(303,129756667748485),(305,141302077005920),(306,47833654960148),(308,122610379333728),(309,139103053258848),(316,1040449),(317,1765480877145587718),(320,59380138057773),(324,99517815881848),(327,121510330343520),(329,21103888029793991583204930840321720326),(331,68725986893869),(332,139103053652064),(334,121509793472608),(338,1360489751789015065421700311983681886402772998),(340,571993438237622276),(341,1400999),(342,68726859104301),(343,121510330736736),(345,2018459741120329332403018321208465430105210886),(347,572025879401341013),(349,140202699579488),(350,116558433640501),(351,117112149655684),(353,59378997141549),(355,140202699612256),(356,98967590576275),(358,9445872506202085826686),(365,9224480051020600803508),(370,1144031963297619992),(373,172883050699497655415302863399542730244102),(374,140202699120736),(383,47832916869145),(391,114912723607648),(394,436899746289000473),(395,309517049934530480011326128134),(396,139099832033376),(397,314466088864717583495693647876),(398,572022030372397118),(399,434211),(400,572010485164728393),(401,283753166951096328),(402,1787965339506810886),(403,119311441272928),(404,6375776287),(406,1783450743219552262),(407,99516809453715),(408,119311441764448),(414,9371774751293301792894),(415,1783483732595408962),(416,121510733455456),(418,141302076547168),(421,1126035161202729107),(429,1765436344710070278),(431,89070240825411),(435,222108463161378),(436,139103053766752),(437,109412279795844),(438,121510732996704),(442,53327991832593),(443,17044376592404),(444,1459212463857246212),(449,116561924366468),(451,21878079559),(452,21878194247),(453,1753287),(454,35666890761363059643064389),(456,15944596504593),(464,1824016129241743426),(465,1139548159443837101),(466,122610245099616),(469,1139539363417989148),(470,9298212976966775767068),(471,9445723876418527690848),(472,135254628515995),(474,9445732885817342558304),(475,1805968741356404742),(476,9445732885816805687392),(478,59928551694344),(480,139104731414706),(485,1144036915529629793),(487,119311374155873),(488,9298154428528259072097),(489,8154442781860312612961),(490,1841997538375368710),(491,1837526928123854914),(494,1769972933713297474),(496,141304291885153),(497,1040478),(498,8389238813),(499,828761848849571973),(500,1468220762892083268),(502,50583239565331),(504,53332018831392),(505,1040494),(507,7919116319),(509,7248551953),(510,972895731105914942),(511,8634058123377103962277),(513,1135035763589218428),(518,1751958535203815490),(520,1351733),(521,990910129816895584),(527,9224371956933029175443),(528,75566940505900969258008739),(531,3020103685),(533,950359039124078738),(536,262470491963644309505084358662),(540,7859141737249118584860),(543,8634067138275356352716),(550,1724183093579950520079334603014148),(554,237703832053155936910962720774),(556,2576133444032019622832671102844934),(559,959372835650158745),(561,105565196386349),(563,9335119983066211680383),(564,32039744327097051387052036),(565,2435145874609010769924),(567,7859236312840756437124),(572,17181941980),(577,158470228893074475671022075910),(578,3210030740487742291972),(579,2693521893779491143689),(580,262470491963644302907209203716),(581,35665746761451376834904068),(588,138000857333908),(589,8389353501),(594,99516876472440),(596,32039854976030799701458950),(600,572024230805069886),(601,1024107),(602,562996687095111686),(603,959366238043398297),(604,140204712886465),(608,1463728159052103746),(609,2875719),(610,15053092668179833569314),(611,20273120522523689922537386352337534980),(612,2474716442137467436034918300303364),(613,9445602264932790018144),(618,140754468315262),(619,106114550341728),(620,9298154428528259072029),(624,9445872513899808071776),(627,2576128491667288936085706539925510),(628,17181941996),(629,12913153249393756520478),(630,12913288357382577635358),(631,9372085528807869751422),(632,2550341649),(633,3557081110),(634,1580821749363736642),(637,53330676391965),(639,53332622934033),(640,9335043410326734676101),(641,54710461121632471136485400),(642,10256772556582583205911),(643,385032),(645,1967626492089252924174547663650822),(648,64877494984723),(649,1139527813981954144),(650,702630267051221020),(651,9445872513894438404124),(652,59928551694406),(653,75566940523918666772398258),(655,1338767794113829229515428102979588),(656,163424104891761249606720159748),(657,99517413482644),(671,240180316594641010024041865220),(672,139101375668387),(675,3221594147),(676,21103887997606946652363135228766781446),(686,990910129817288800),(695,1135037413930541228),(698,1139548158973976672),(699,8389263405),(700,68726725288027),(701,1648386740300103726),(705,60480388079689),(707,2349015057),(716,815240603264786552),(718,101167217672236),(731,5903669758649777143948),(740,990910129816936596),(745,7919099929),(767,29319624294423499108458512),(771,69826371108926),(772,40136872591377),(777,1153061708313116862),(778,8389361709),(789,14499438098204019703812),(791,1825580282690812405835944039596036),(792,14647012050793696116740),(793,14794586003383372529668),(796,15089733908562725355524),(801,237713202851810149244262924306),(803,224307486416930),(804,387348603703902224),(806,1139531116745236628),(808,3252503),(810,3350807),(811,3219739),(812,1067472971340554304),(814,14966546581),(816,101167217713285),(819,3350817),(820,26391299170309),(821,65),(826,89070240825351),(828,3219781),(829,3252549),(832,3252551),(838,40136872591385),(839,218260172464162),(841,53328394526728),(842,6174711875),(844,628911625031406149845175746576),(853,89070240825416),(855,1144003375592931454),(857,729668911339962396),(860,963859390498111574),(861,13540207406371123019780),(862,810737003167514676),(863,864780198695960640),(864,89070240825464),(875,729666712316706840),(877,116012168552597),(882,108307264643080),(884,17594132406277),(885,117655663714311),(900,1134996176338190460),(902,954868684319883317),(914,1139532766214004890),(917,1053962173263609884),(927,8523358253),(939,108312365498509),(961,1053962173800874068),(963,990909029164671124),(970,3556974611),(972,1130524467246309524),(976,1040422),(978,981892482517467299),(985,9335119974268372779052),(987,866596112242180292797012377630),(991,129756667682949),(993,9335106465120168443968),(995,9372085521654668328988),(1011,4362584109),(1012,532525),(1013,53331481591837),(1015,50583374045204),(1016,1024108),(1019,16980598910),(1022,434221),(1025,990910679572750483),(1026,15905824890),(1027,9076798002144061595846),(1028,1139548160517644445),(1030,68725584339012),(1031,8191327264458147061912),(1033,129756667609221),(1035,139104999932077),(1037,9076770979996407218326),(1038,140204713017537),(1039,128657491927237),(1044,129204428841123),(1047,140754468946093),(1048,106115020038291),(1049,101167217713299),(1050,27204003916433218269806615),(1056,990912329042010260),(1057,12349513891),(1059,1024092),(1060,101167217877155),(1062,563003285440167968),(1064,990909030104334389),(1065,572024229395619902),(1068,9371774751291959558270),(1071,1040406),(1072,8523333674),(1073,531476438915391510),(1075,8523849836),(1081,1139531116543770772),(1082,990910679573217485),(1084,966663),(1085,1024045),(1086,53331213467673),(1088,9076545725788607512624),(1090,40133852315668),(1091,1143983576262557716),(1093,966703),(1095,7248027665),(1096,117111747092643),(1097,1220661),(1098,436889297975713812),(1099,9194307620),(1102,140204712665261),(1103,5704687645),(1105,7084324383576845361177),(1106,46732801245209),(1107,15838257189),(1111,53332488560672),(1112,130306758606892),(1113,436895897998303257),(1114,99517749108884),(1118,15839297573),(1119,139650057355284),(1120,5838979094),(1121,5838979097),(1123,13154680941),(1125,53331213451272),(1126,53331213451289),(1129,738659064875753492),(1130,65289853454972069885542548),(1131,7969952814327443783828),(1132,53331213467665),(1134,139104999932013),(1135,97927603624295877029961732),(1136,68727664812061),(1137,8389402653),(1139,128657491853384),(1140,13745237680136),(1141,47830433693704),(1142,572025880072405054),(1143,4990007617582793082266799927664660),(1144,138546988892227),(1145,8523849820),(1146,59380138057776),(1147,1040431),(1149,68725651447876),(1150,9076793500193768792262),(1151,50583374045252),(1152,1143983581094969376),(1155,7382769681),(1159,1810557),(1162,130856313733286),(1165,815240602996113436),(1166,999917878962176150),(1167,1126035160867070115),(1168,5704687641),(1169,69827377856604),(1170,8389402709),(1171,8670771450496058425507),(1173,32040186972370535933067268),(1175,990910679572963476),(1176,69827377766485),(1177,1067472970535247924),(1178,563017030879158357),(1179,386269332112014665571836854288),(1180,68727664771149),(1181,982950083301467676342885695494),(1182,8188248131),(1183,7231862335960697806933),(1184,549504032302604307),(1185,972895731106103391),(1186,68727664713805),(1188,414377899861417989),(1192,3221512200),(1195,69827377766429),(1196,12886310961),(1197,4362313753),(1198,954851092134305885),(1201,15905456176),(1205,2251510887994791519974630409420804),(1206,262472608100405034160608231430),(1208,7084364966007176429596),(1209,9297974263098257735804),(1213,135255903879334),(1214,1053962173263904832),(1215,1053962173263806516),(1216,532487),(1217,15944596488209),(1218,40135395934233),(1220,2576128492272046993798200480104454),(1221,24741427683336),(1224,109414628065353),(1225,8523538457),(1226,864726316048744473),(1227,9335119983066211352600),(1233,1677885447),(1234,69823350677529),(1235,16980467932),(1236,12886352031),(1240,69826907463703),(1241,53332421550100),(1242,53330676391961),(1243,1139539363417227292),(1244,9335178522164786004020),(1245,119311239938145),(1246,8523792431),(1247,5704802324),(1248,69826908004383),(1250,1926992330709070757955680631570436),(1254,9445872497404179644460),(1255,53327991808012),(1256,141304291393633),(1257,141300130111585),(1259,532527),(1260,105784551419031454325391380),(1263,1153027620230922289),(1265,40134724845593),(1266,1139548708125802560),(1267,3557007385),(1269,69827175989274),(1273,8523792415),(1274,7919099926),(1275,14228693133),(1277,11073355784),(1279,40135194607641),(1282,140754468692181),(1283,60479649685552),(1284,2150175607069896720337866078683142),(1285,436889299586359321),(1286,572022031244836955),(1289,990910679707459780),(1290,29140279730184),(1292,53332622778400),(1297,6510092305),(1298,140203504746662),(1299,4161183782),(1301,1153061709118185647),(1302,8389402715),(1304,436889297707253777),(1305,9445872513899673854072),(1307,14647012061240331747334),(1309,9371761230047985442942),(1310,7247896585),(1311,436896998315434013),(1312,3557007379),(1313,53332622934089),(1314,572010485097562141),(1315,572010485097168925),(1316,563009333223923732),(1317,9297974255402750197884),(1318,40135731552281),(1322,99517816152184),(1324,8523849773),(1326,563003284634443801),(1327,116561924366485),(1328,436889300592893960),(1331,76473192162267170082291764),(1332,11879153744),(1333,1139507474359156876),(1335,14027366544),(1336,1144042962843959422),(1341,1053962173935091798),(1344,53327991848977),(1345,572024230804963375),(1346,99517749026964),(1349,990909028023566469),(1352,4686004479408149856347),(1353,50583239335955),(1355,8523792451),(1357,1053963823134769180),(1358,140754468946125),(1359,7859128216003466666008),(1363,139103993102500),(1364,1135012665723715613),(1365,990910679572750469),(1368,963840147165290563),(1369,64873736347667),(1372,6510092317),(1373,139648178249752),(1374,64381978345502597952192540),(1377,1787965339506778118),(1380,959366237305086072),(1387,1459212463857246261),(1392,9298154421375527026716),(1393,810707313064575024),(1394,436896998315237401),(1396,562997787881611289),(1401,64877025058841),(1405,117112149622939),(1414,972895731105914998),(1416,9224425999028509573298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2359377 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1222130c3311619 0xd0e216840b0812 0x28321ecc4910859 0xcc440343db89be) (w 0x18c4095832c87bf 0xe5c05281448257 0x13041bc405d80ba 0x105413040a586c2)) (q (w 0x7ec0d78356828b 0x22bc3d442618602 0x1006266878686f3 0x10a654184ff06b5) (w 0x276221ac32b10c1 0x292238c01509ea 0xe5c012809d109a 0x10c433f83890c12))) (q (q (w 0x24e2012c3f507ba 0x2a442bc447d8946 0x9ac39544a38926 0xa6457044af8806) (w 0x8c41744af895e 0x13d625282f28983 0xc0442188330b32 0x4400c836a89f3)) (q (w 0x8d400444fd8036 0x13fe1b684ae846b 0x147627288d907a9 0x8440cf83f7034d) (w 0x18aa0cfc4e50666 0x4b41cc864f0052 0x12405d813b090e 0xa542c5413b848e)))) (q (q (q (w 0x9142fc41a78b26 0x34c0648444852b 0x1396259843081a7 0x22295c8170011) (w 0x158423345439092 0x8ee11d800888cf 0x15562a785590a5a 0xa640fc457986de)) (q (w 0x11e623c81c306d2 0x1c122bfc5690011 0x6bc38d858f84f2 0x76a23cc4790466) (w 0x10c43328a19148a 0xede1fa83b71312 0x1c2a2cac0f305c5 0x153c30685710b06))) (q (q (w 0x7e423f84790bea 0x8c2fb8a9d0386 0x116c53481b28b07 0x5c438589bb07ea) (w 0x120423f85f50a9e 0x17dc54e81c303f2 0x11e42c182e50046 0x26ec58641b38976)) (q (w 0x186c38d8abb05ca 0x11e425d84810366 0xdc451e83b68367 0x27041c983970ae6) (w 0xdc1c283f3137a 0x1b5c28087111376 0xfd42d6817105ae 0x11e436187070e16))))) (q (q (q (q (w 0x106c2fc854f074e 0x11e41728abb0e36 0x8c19d81b30972 0x17e42b08996806f) (w 0x2a9a0d9c0370046 0x16b4281842b0db6 0xf4c01182e50696 0x7e42b0881d08f2)) (q (w 0xff21dbc0370366 0xb941db85ab1376 0x207438d832b08f2 0xede01b81f90ac2) (w 0x16b416b825f0dad 0xb941a583b7082a 0x11e40fc8561103a 0x1b5a01bc0370046))) (q (q (w 0x14b41a58237047e 0x159c1e6881d05ca 0x8c23c81b3006e 0x6ce1608008806f) (w 0x3e20fcc2d71509 0x6a212bc2571566 0x20c4421811104be 0x1632172c301040e)) (q (w 0x6ce2a785690366 0x1c221dbc0bf0a59 0x21241db442b8cc2 0x12e61808831030e) (w 0x110a280c7b70a19 0xc0408888d5036e 0x14363d280088a07 0xf5a2b4c0170ebd)))) (q (q (q (w 0x141620485050caa 0x160e37f81270e5d 0xaec17680d50996 0x10c2265c20f0c26) (w 0x6bc01a458d87ca 0x96201ac7e50fa2 0x276241809d0146 0x12dc051c8310e11)) (q (w 0x2fa1f3c30107ce 0x20c442185030702 0x12c20f6c30103da 0x1ac42af44b18b9a) (w 0x19e405e440d881a 0x10a44d983d91486 0x173c1cd85b1009e 0x110a05ec40909be))) (q (q (w 0xa14004439b817e 0xf662608008850b 0xed20d6c32b0359 0x3744744327864e) (w 0x1026540848a81bb 0x16d419982f50565 0x96413b85e48567 0x262a13bc06113c6)) (q (w 0xe2408142f580b6 0x10a603088eb029e 0x22168c2d10011 0x8e4004423d847a) (w 0xa3614680088473 0x22143c2870011 0x15ac00444b78ada 0x1de03b80088983)))))) (q (q (q (q (q (w 0x9ba145c28b0011 0x9cc169426f84e6 0x906139824085a7 0x2203ac0750011) (w 0x159400445038ac6 0xa0e14180088abf 0x22136c26d0011 0x9f400442cf859e)) (q (w 0x9fe13f800884fb 0x22039c0730011 0x35400445238a46 0x158e139895881ab) (w 0x220a9c1530011 0x22440044565913a 0x15b641480088ad7 0x222cbc8b50011))) (q (q (w 0x249c00445418a82 0x168613988a28b37 0x15ba2d1c6590011 0x2c004456f84e6) (w 0xb2613982c88017 0x221ffc27307fd 0x9cc0494187830e 0x2a605480088127)) (q (w 0x22036c06d0011 0xcf400445a58f7e 0x10e621c8008867b 0x2226ac4d50011) (w 0x21400443a38746 0x436139810c810b 0x22139c3190011 0x24cc004431994d6)))) (q (q (q (w 0x12e625c80088b5f 0x22265c4cb0011 0xf9c0044035806a 0x8e611c82be8013) (w 0xbc21f3c111153d 0x111411cc5230472 0x15fc29645b38f0e 0x38421745cd8476)) (q (w 0x8444fa40e18816 0x9b6136854c8817 0x165a217c1f50325 0x14322e7c2d9020a) (w 0x1984359450d846a 0x12ba2eac8431062 0x6ca257c3690386 0x11fc30681b38ae2))) (q (q (w 0x175c2de842307a6 0x186c2f084af0c36 0x186c40e85f7153a 0xdc41eb44af8bae) (w 0x1c9c1c2851d0302 0x16c439186c7122a 0x15c4399872f0e6e 0xc741f984b10486)) (q (w 0xc447b82f907c6 0x1ccc39b85b10656 0x8c28b44af895e 0x19ac39084af035e) (w 0x192443e8482895f 0x175e018872e8a2f 0x17ae2de85c10e6e 0x171e2e385511269))))) (q (q (q (q (w 0x145625785150e69 0x1cd22eac3010ba9 0x24da2f6c4af10f6 0x222c030880d14c2) (w 0xdbc37f85b50ba6 0x8ec29684b90e4e 0x1c7c49a854f0aa2 0x172c4a285ed0a2a)) (q (w 0x17be25787350e66 0x10c42f8c3f90731 0x174c4458061101a 0x1c9c1b786ff0b6a) (w 0x154411d852d0972 0x1c7c39186c70a9e 0x172c4a285ed0a2a 0x12e625787350e66))) (q (q (w 0x16a40a080d70b2d 0xd242c08a2b0996 0x83c0dc84d7010a 0x108c09c80010272) (w 0x1c7c2f685ef0e66 0x175437f40858a2a 0x123c28a871f010a 0x1cd42e584b90bc6)) (q (w 0x1c8c0bf4085895e 0x1c8439984af0e6a 0x248a042c737010a 0xcac0d184970972) (w 0x25142d887230062 0x17bc39a87330b8a 0x12bc04282790e42 0x5063358720810b)))) (q (q (q (w 0x11ba0d1c2df0e3d 0x123c2968445047e 0x179c40f872b0a9e 0x170c2ef85dd0bca) (w 0xd26042872d0b4e 0x181439a85c30ae9 0x504042872d11da 0x2af2237c7330b62)) (q (w 0x125e042872d020a 0x1c9a257c2d70b59 0x156425cc2c111ea 0x88c11d81a28997) (w 0x154426341a38996 0x28b418f802708fa 0xb842e582df0fe2 0x232a28ac7230d8e))) (q (q (w 0x14b403085c386de 0x10e418086ff0bab 0x1cb40a085150e3e 0x68c39384cb010a) (w 0x1cca0d1c5cb100a 0x2ec49544cb8b6a 0x11a423a859f089e 0x1cbc2598227000e)) (q (w 0x9c1e1848f0826 0xb7c3f8884701ae 0x1c8c36385cb05c2 0x132c0d180850e5a) (w 0x11cc512872a804f 0xbf4003837b0486 0xe2c2c184b30aaa 0x153c1e1803d05ca))))))) (q (q (q (q (q (q (w 0x179c2f28349091e 0x9c38f85cb0e46 0x68c042872d0282 0xe14081403d8996) (w 0x47c19884551036 0x51c442872f07ee 0x165c06b803111ee 0x1cdc2f5833b0d8e)) (q (w 0x117c37f8061007a 0x21439687270282 0x250a018c4cb0346 0xacc2c1846f0662) (w 0x1b1c06b8885023e 0x117c37f85a70676 0x5042d480850e5a 0xbc2081c7270e66))) (q (q (w 0xc413b8103042a 0x50422f87270dfe 0x132c0d180850e5a 0x16a401e87370b8a) (w 0x9e013871e8063 0x8fc10540318062 0xb5c16c84970d66 0x175a081c0850e5a)) (q (w 0xc40138103032e 0x1cdc2e280850e5a 0x145c4574027807a 0x27044de809b0642) (w 0x2a9c14687570e4e 0x123c0d7833b0d8e 0x159439b85b107b2 0x15fc011852b1536)))) (q (q (q (w 0x9c39a80850e5a 0x1e82018c7330282 0x22bc1fa885f0276 0xb8c39187270642) (w 0x123c0d789c1007b 0x159439b85b107b2 0x15b435985cf0e3e 0x8c2958a9b0b4a)) (q (w 0x1cd4042872d0afe 0x88c3998141004e 0xc840c040318062 0x6bc553836f0e4e) (w 0x159439b85b1091e 0x14ac54d83d90e66 0x8c0a080850e5a 0xf2081c0270e6a))) (q (q (w 0x10e438f81030446 0xc406a834f032a 0x14ac0d78737091e 0x21439683d90aca) (w 0x9c39a80230282 0xf60d784e08063 0x24dc50c819b0c0d 0x1cdc2d883db1312)) (q (w 0xb1415a85f50c36 0xfd42c585910ab6 0xf439987230d8e 0x1c9c042872d0282) (w 0x14dc018854d0ae2 0x9c39a80230ac2 0x18bc01588348207 0xb040c084df0182))))) (q (q (q (q (w 0x217c3d089eb048e 0xc844e085d107c6 0x269c39b85b5091e 0x1ccc39186c7103a) (w 0x8c2b0803d0062 0x1cb40a080270e6a 0x1c9c081825d010a 0xc425c85748057)) (q (w 0xeac0a085f90a9e 0xac01387350046 0x1162013c0850e5a 0x230c3eb402b8582) (w 0x8c54e40318e32 0x30614c83a2810b 0x1f4081c1f5004d 0x4ee3f187d10002))) (q (q (w 0x6ba0a0c3010679 0x72c48041479196 0x13bc538802706d2 0x17dc04281c3091e) (w 0x1dfa042c71b0046 0x14e405241818cd6 0x281c46584950b26 0x1ec403088af07ea)) (q (w 0x9c33481cb0fd6 0x1f44036810d0582 0x21438d8181035e 0x2a9c277800280db) (w 0xdbc0dd8351023a 0x18445988cb004e 0x1c6c0c081af0bc2 0x1ec40368423010a)))) (q (q (q (w 0xc04418885880db 0x9a036c06d010b 0x1b40c0410d84e6 0x47646987d080db) (w 0x1f4403085c3127d 0x172c357820b0f62 0x148c2cb871b05b2 0x1b43f2823b0282)) (q (w 0x1f920a0c66b0efe 0x5060a0806d10f6 0x65633580850efd 0x1f940dd88e3004d) (w 0x22543d8419b80da 0x65438d814101ae 0x9c08b811c832b 0x35c0cd82e9032a))) (q (q (w 0x47603687e50282 0x1a14332842903c1 0x4ea0a0c6390c66 0x4940a08949091e) (w 0x184442814f01ba 0x28ec3e882050f62 0x4743cf86fb022e 0x1c6c03687e5004e)) (q (w 0x243c09d41258676 0x4ee08e806d0fca 0x104c3ec8127110d 0x474092813b051e) (w 0xd0a092c71b004e 0xa341b782b112a2 0x178c2a785510aaa 0x1ec4247894500c2)))))) (q (q (q (q (q (w 0x1d4105842f0fa2 0x165c35785cb003e 0x1e7c37d823b065e 0x1c6c03687e5023a) (w 0x49406b887b03f2 0x1b43f280270302 0x1f943cf817e823b 0x6ea092c7e300da)) (q (w 0x474092877f0602 0xdbc2f8411d804e 0x1a642aa805b0f62 0x1fc424d83e50966) (w 0x1f9408e85d31116 0x16d4042871b00da 0x1bec0a440858fc6 0x1f94042877f0f3e))) (q (q (w 0x1da2036c11d00da 0x26ca042c06d0ffa 0x11dc262411d81e6 0x155c113833f0c72) (w 0x1fc416f8ac3108e 0x1e5407584b30b96 0xb84017879f0df6 0x14aa075c06d0ed2)) (q (w 0x11a42cf41258fee 0x8c268852a8277 0x60614780268283 0x24bc357859b103d) (w 0xa3c55584471082 0x155c052419584a6 0x65451688f51196 0x2e4121824d049e)))) (q (q (q (w 0x12cc01380f904ae 0xbc3cf86fb022a 0x8b411187fd0272 0xb8406b82df044e) (w 0x1ec4211806d0ed2 0x29425a87d0814b 0x1b43b4879f0df6 0x3e6445832c814b)) (q (w 0xd445781bf039e 0xbc3cf86fb064a 0x9c211806d0ed2 0x1dfc295848f0282) (w 0x2943f280230cd6 0x1b43b487fd0f62 0x2941ec87e4806b 0x1f1c0924195810a))) (q (q (w 0x1f4405287e5113e 0x1b43b48085006a 0xcb42bd8906824b 0xfc4504419b8d6e) (w 0x27604e81a1013e 0x27417182471275 0x142c0cd8651146e 0x13bc29b888b0816)) (q (w 0xbc3cf86fb004e 0x123c1f6833b0272 0x22c4e880850a56 0x1da40ca80a50fca) (w 0xd43e8812500da 0x62445382e28117 0x4942bf808b01e6 0x1f9401a87d1010a))))) (q (q (q (q (w 0xd60368769014a 0x8a40a080eb0fc9 0xb8c09e84f2810b 0x14aa045c227048e) (w 0x1b445f409d8046 0x39c0428026813f 0xd438d80ef0fa2 0x27c16f806d0ed2)) (q (w 0x9a01ac06d0ed2 0x7c4013406d8216 0xca41fb8a18810b 0x1ecc2fa409f805e) (w 0x273414c836913ca 0x3ae1d08670814b 0x542085c5bd0069 0x15144f541258046))) (q (q (w 0x1a8432b83dd02de 0x45c013413d89d6 0x5062b0854c822f 0x1eba0a8c0390ef5) (w 0x28543b3416f87ea 0x6560bd84fe8313 0x5be2c882ad02dd 0x6861228253087d)) (q (w 0x6ac06384130269 0x4d61d28326818f 0xc34133816b01d5 0x60420940eb8616) (w 0xff20d1c0d701ce 0xabc43a41ab8656 0xe94407848c8377 0x13602682e083c3)))) (q (q (q (w 0x13842b385610341 0x7d625e802683e3 0x9a0cac195004d 0x74c3eb4205897e) (w 0x2b609780ac842b 0x44412983010295 0x99e155854c8297 0x1b02139c5030b49)) (q (w 0x9de14484a50442 0x16720c9c193004d 0x1dea147c5430b32 0xa3c18082b38cd6) (w 0xecc2db83d2851f 0xb5413880b30752 0x2ce14689a90546 0x105c12983410881))) (q (q (w 0x110449782388547 0xab62b982ac8473 0xd205ec4910179 0x172c49e42b58576) (w 0x10c2162c02f0577 0x12427942318462 0xbc0de4047808e 0x6bc2ed85f6837b)) (q (w 0x8ce119803485ab 0x4a172c9e7004d 0xb92174c6c30e0e 0xb96174857f1012) (w 0xd2174c3410805 0x26143d642c7858e 0xc8614d896a8617 0xe2a025c2bf0095)))))))) (q (q (q (q (q (q (q (w 0xa6416d43278892 0x2ac03d42998be6 0xb561b482d480f7 0x5820a0c5d90281) (w 0x21c0544161857e 0x2a6103816c810f 0x26e2103c5bb0a21 0xd94282432f8046)) (q (w 0x7c601181f0867b 0x10821a4c5b907ed 0x19ac2d0421d843a 0x762dc801c86a3) (w 0x6920a2c5b90289 0x1a541a141a58b76 0x67e2dc819e8687 0x11521b2c9bf08e1))) (q (q (w 0x16fc01a437b8a2e 0xeae2ee80348747 0xd21e1c5df0069 0x160401a43db8c36) (w 0xfde27b803487e3 0xd219ac3350069 0x15f401a4337866e 0x83e107803487fb)) (q (w 0xd2176c2ed0069 0x183c01a44218c26 0x10be30880348853 0xd221cc60d0069) (w 0x17f41e540358c2e 0xce62fe83388797 0x9a1f0c5fd07c1 0x5cc013417582ea)))) (q (q (q (w 0x10fe269802682e7 0x9a227c4cf004d 0x424013407780ee 0x40608080268213) (w 0x9a07dc0fb004d 0x7bc013445f89a2 0x7ce0f9802683df 0x9a089c113004d)) (q (w 0x1d40134107820e 0x1ce039802680eb 0x9a0f2c1e5004d 0xdb401341e383c6) (w 0xa7614e802686db 0x9a135c26b004d 0x63401341e783ce 0x63e0c78026831b))) (q (q (w 0x5da013c18b004d 0x5ec1e9417782f6 0x62e49e84c682f7 0x14a1e9c07b0325) (w 0x2d61da80b503ce 0xe2a0f3c20512f9 0xff421c8535056a 0x79e21f81e688d3)) (q (w 0x6d622e81b50795 0xf2e2b884db0871 0x11be247831508bd 0x111a238c54b0519) (w 0x210223ac06d0302 0xd04420447783ea 0x125e03685c8892b 0x207a25cc2290139))))) (q (q (q (q (w 0x111c32684bd934e 0x35c1228253097f 0x14c42cd44c585c2 0x168c35f815304da) (w 0x24bc3cc8aab103e 0x60423a84771006 0x13143be87fd022a 0x35c3b586d304a6)) (q (w 0x45401c447585c2 0x1dec3b586d30efa 0xa8414d8308898b 0x5f419682b9140e) (w 0x1dbc4578217037e 0xb8406b84bf091e 0x1dac3698325098a 0x12e416f417d88ea))) (q (q (w 0x13140be845f0537 0x84465417d88ea 0x10ec04e40218052 0x88c114857f0a5a) (w 0x11d4262817d05be 0xfd447f83e882fb 0x123c296876f06de 0x88c114809d0afe)) (q (w 0xc7c31c868505be 0x3d43b586d3098a 0xb840be816d01c6 0x1df4135829a8613) (w 0x5b40798309096a 0x1dac36982e102fa 0x117c01185f881e7 0x1dec3b78a0b0072)))) (q (q (q (w 0x5f4490816c82fb 0x1c120bec0f30e0a 0x265214dc0f313ce 0xe42bf85630452) (w 0x3cc382877b0536 0xd44382417d82fa 0x1df214dc76f01e6 0x153c14d857f0fe2)) (q (w 0xd46079870c8613 0xfbc25986470275 0x14b43bb836f0732 0x88c11680c30346) (w 0x1b4c2e582df05c2 0x184017831f0ed6 0x5f418483510ede 0x1df2061c0f30e0a))) (q (q (w 0xa6c4f380c3021a 0x30e0be80f30e0a 0x63a079c0bd08b1 0xad448e410d80e6) (w 0x181209dc4150662 0x5f62e88311138a 0x21ca0d1c8dd05d5 0x120448e429b81fe)) (q (w 0x14a175c4fd0716 0xd72029c337066a 0x23c1cd43098206 0x444008801b0032) (w 0x14d2047c34104a6 0xe8c1ef431189fa 0xe8c21c4351856a 0x10f452f43df856a)))))) (q (q (q (q (q (w 0x10ae421842a87d3 0x8e608b81810471 0x64a23ac45f0bed 0x207a083c075020e) (w 0xdbc0c844b58756 0xeac13385348323 0x1dda25cc10b07fa 0x5fc3b244bf8cd6)) (q (w 0x117c04e44c78eaa 0x133e19887d48997 0xa12268c3fd0a99 0xb644b9428588e2) (w 0x134e08482f288e3 0x139c28c83bf1245 0xe4e1cb839300be 0x4041dc81b1031d))) (q (q (w 0x49c17e44e78206 0xc840be44eb8b6a 0x484258836501da 0xfcc2e983e3048e) (w 0x1e844c9885f0656 0x1f42e289450246 0x91c28f40ed8b6a 0x12221b2c4f10596)) (q (w 0x16c02a44ef848e 0x16e03b819280ab 0x4845404077889e 0xdea278c4310912) (w 0xdc428481d51412 0x13ce46683f5115e 0x113622682091109 0x69607782650349)))) (q (q (q (w 0x4d61b481fb0269 0x5da0d5c4650355 0x352132c3b503d6 0x13de1ae8357066e) (w 0x142435181bf09d9 0x42c1d5846889fb 0x10e089804288d3 0x12e227fc4790e31)) (q (w 0x9ac2fb45058716 0x23e157808e8a17 0x914129851304c9 0x14461fe843884cb) (w 0x68416382650e49 0x8cc27084b70abe 0xa3c38b41a18fee 0x12de1d5806e84cb))) (q (q (w 0xad409d80c70769 0x49c07888ea818f 0x138619880c681e3 0x1bc1d583fd07bd) (w 0xcc406382af0682 0x49c09d87d48a27 0x23c3cc4515823e 0x23e08882530756)) (q (w 0x3ec0aa81b10169 0x2d60398193021a 0x83c0fd830109ed 0xf0c1d5840281f7) (w 0xeac1fe842889ef 0x40c1ac44298216 0x6e4374848a8a2f 0xc4c28b83590722))))) (q (q (q (q (w 0x1f5c09388c1040e 0x136c17682b501aa 0x81e2da879b041e 0x31e19882af018d) (w 0x125420f81770919 0x107e1e18341082e 0x434245c65d0325 0x2a7416d407380e6)) (q (w 0x10e0808042821b 0xfd450c83cb0b15 0x84427188628a33 0x78c0b9818c8423) (w 0x138e08585ac83c7 0x21cc3c38b110889 0xd740f980528a3f 0x7941ab41f386aa))) (q (q (w 0x109c10941e580a6 0xd5e1ed87e086ab 0x1c5a23ac7f708e9 0x8143c1430b8616) (w 0xc042a180a28a57 0x43c35e40a3830e 0x79406a453181fe 0x10ba0f2c1f305a2)) (q (w 0x7ce1d183c307ee 0x16ca1d1c3c3096d 0xdf608b844f06fa 0x10d41f985450235) (w 0x17442cf411b8656 0x24c1538338886b 0x7ec180826106ba 0xfbc1e24093835e)))) (q (q (q (w 0x5143bb42a78956 0x51401843399326 0x10fc29540318656 0x23f40da845686bb) (w 0x5a40b58642836b 0x167c4f9830d0c0a 0x5ae4d2833882d3 0x16c42e2832b02d1)) (q (w 0x4a6094812a82d3 0x4f2044c2cb0111 0x217c1f183f30242 0x4ae2d889930ba6) (w 0xf8c095847b13d5 0xcac4d8817c8257 0x91c075413d90be 0x9ec1248a2681d7))) (q (q (w 0x17dc102810c84f7 0x38e07182e2821b 0xe52186c1f500dd 0x161c278439580b2) (w 0x243b343c58862 0x19242a880888013 0x11f43ac887d004a 0x128c47b81d30162)) (q (w 0x1402218c6cf0b8a 0x192434081d50d46 0x169435e444f8712 0x110c28685af0832) (w 0x23ac1e780d708ee 0xdbc283844f0892 0x233443e83f50d26 0x10c43ac829700c2))))))) (q (q (q (q (q (q (w 0x1d8214bc5b50272 0x792218c1451326 0xa5c218820f10f6 0x1d6214bc139060a) (w 0x23ca218c4a7062a 0x5143b0445781e2 0x115e3ac806108ae 0xe1408f805d01b1)) (q (w 0x18436783510276 0x49c1c880d880bb 0x1743b040d980c2 0x10c422b875901b2) (w 0xcec36785b5052e 0x123c2aa85e280bb 0x172c10581a9017e 0x7e411d85cf0b2e))) (q (q (w 0x21ec105c1170277 0x1244478454852f 0xccc02282590646 0x1261f4850c808b) (w 0x15c02a840f08a1 0x49c4428143070e 0x222c259858c80ab 0x268c4c183770936)) (q (w 0x16d443d813b01ae 0xc3202bc05d052e 0x1b041398a8b06fa 0x45c0fc85cf0b2e) (w 0xa5e111830a80bb 0x156416088f50f59 0x1f52191c05d061b 0xc8c0c084131326)))) (q (q (q (w 0x12d42d64323822e 0x6c457d82d901a6 0x1ec1dc82ed058e 0x40c1078193031a) (w 0xc8c085830d0302 0x1eb202ec11700ba 0x22bc3d640d394ba 0x2a2c1a088b0861b)) (q (w 0x173c2cb86c10b4a 0x133c46b432383f2 0xbc414483811326 0xc8c16089850446) (w 0x8dc00e43338f5a 0x34c1998ac905ae 0x15ac1d1401d80ba 0x46400582d709c6))) (q (q (w 0xc8e11d83231592 0x9a613485110add 0xe0454588d70a5a 0x42c24c82f10512) (w 0xabc22243338646 0x16b429483a3055f 0xccc2528a550832 0xfc413743338216)) (q (w 0x11a4110c97b0442 0xbf411b82d70486 0x16ec19183331592 0x145410785130faa) (w 0x74085813901a6 0x7602b876500ba 0x72202bc4c70ea5 0x5aa02ec23b022e))))) (q (q (q (q (w 0x4e402e80d392ae 0x9be4da803882d7 0x34c137873f0671 0x34e00e805702d6) (w 0x17643d813900b9 0x3c43bb819106a1 0x172c2f285e70aaa 0x256c471876f00c2)) (q (w 0x7402b80d300ba 0xa9200ec01d0566 0x484123801f06ca 0xc4384831d0962) (w 0x217c3d085d30ba2 0x4e408b85230656 0x1d9c2e785b50dee 0x15e3d788f700c2))) (q (q (w 0xdbc24780d70b65 0x1764668315112a 0x1ebc09c80570062 0xeb454540578ece) (w 0x148c2cb870904e6 0x34e2e78423022e 0x169454584c105d1 0x148c2cb870904e6)) (q (w 0x15ac27b40f18b9e 0x2c38484710b5a 0x34c02e80f10232 0x173c3d780570216) (w 0x962005c7670476 0x18443e8571029a 0x15e16087af02de 0x1760e987d70b82)))) (q (q (q (w 0xc602e81390061 0x146a069c10b00ad 0xf0c1638341082e 0xc4c17f87d681e3) (w 0x11a421481970486 0x90c11041178756 0x31c3eb812705fa 0x41438481170806)) (q (w 0x16d407882f10232 0x31e0858139041e 0x14b43c382690885 0x16ac23883810232) (w 0x83c08580c70b52 0x4141578402818f 0x1c2415f80f1022e 0x8fc11b852908e2))) (q (q (w 0x42c069820f018e 0x2e3b3800b0062 0x2c018c66b0ef9 0x6aa005c01d0fc2) (w 0x74c3b0801d882a 0x6c409b8004818f 0x1b40c0818d1006 0x3aa002c1fb04a6)) (q (w 0xcac3d085570aa2 0x23dc00280d390ce 0x12d2002c5c5018e 0x11940cb844308ee) (w 0x6a075c06d082a 0x105c15f85af0972 0xf0c1d5897e820b 0x4141398010822f)))))) (q (q (q (q (q (w 0xe2c08b85ad082e 0x1b40f7807701d6 0x1af2075c8e30216 0x14940ba8287043e) (w 0x2a2c3c3818d01aa 0x7bc03681f503c6 0x14b44c884b8820b 0x1dc08285af12fe)) (q (w 0x4163ac806d03de 0xa0c13e84d112fd 0x3440c6802703ea 0x1dc11a823d0d7a) (w 0x238c03681ef020a 0x1d641fa80eb0b52 0x3ae299846880db 0x416296881f0972))) (q (q (w 0x16b40dd83ab0031 0x41411a82bf0d7a 0x42c07885af0b4a 0xb1c11a81048233) (w 0x123c49783b50a62 0x4643f888470a9e 0x1b412981fb041e 0x1d4a002c87b000a)) (q (w 0x1c0c002806d82fe 0x92002c00b0eca 0x248c02788f70aa2 0x128c105847d094e) (w 0x1b0c2d885c503a6 0xe4a027c2650e16 0x12cc389844b0b0a 0x1fc442f83f307c6)))) (q (q (q (w 0x23dc38586c3028a 0x1ae2027c251009e 0x7e41798465047e 0x444211883303da) (w 0x20cc27a41198602 0x2b623280ac826f 0x140058a59009d 0xf9c16b80f0809f)) (q (w 0x153c107813b020a 0x8ec10587f111c6 0x7b2078c87b0216 0x13c078413b84a6) (w 0x1c12027c0050016 0xe2078c71702fe 0x1714470806304f2 0x8e444580d28073))) (q (q (w 0x2c078803904a6 0x18c2d885c5000a 0x82a01cca59009e 0x123c0b040d391c6) (w 0x207c1fe884704da 0x8ec2d185a50a5a 0x5144c08148828b 0x94c15180d30472)) (q (w 0x3c408880d3011e 0xe4002800b009e 0x207c29284b8800b 0x1643d80048073) (w 0x105423281d9012d 0x13e08881d30fae 0x52c0b18223112d 0x13e1808111009e))))) (q (q (q (q (w 0x1642bd80b90d75 0x8dc12d807f0e12 0x97c23882ef0446 0x281c2c9854f0aa6) (w 0xb0437b83f50a8e 0xc04160804f0276 0x1ebc08884230012 0x12e440f40098ece)) (q (w 0x24018404f8a5a 0x1600580050e32 0x1d4a004c2c115c5 0x9e43be400b84f2) (w 0x14023804c80b3 0x84170407f94b2 0x11f4259831f0992 0x1437b804c811f))) (q (q (w 0x136002807f0ffa 0xa1a03fc2790185 0x5cc05f80d5043e 0x1234545852501a2) (w 0x7d41fb8197088a 0x63204bc4150786 0x6a401a80d1010e 0x12e42d6826d08a6)) (q (w 0x207c29283ab07fa 0x105408584450702 0x10ec46385e8806b 0xf3c04b8035091e) (w 0x149420a8504806b 0x243c2238441103e 0x45401a8477010f 0x1343fe8893008e)))) (q (q (q (w 0xd60028411000a 0x139204bc6e50a59 0x20c5118a2d00f2 0x11c00284c513ae) (w 0x79201ac005006a 0x452041c20f060a 0x20c17080e70d86 0x19ac06140d385ba)) (q (w 0x13401a80d301e3 0x1ff40024035800a 0x279c0414035806a 0x178401a408385ba) (w 0xd8c3468780806b 0xd601a870706c2 0x34e38188cd0eb1 0x17e405f843d0a45))) (q (q (w 0x4ee2bf80230b9e 0x72c1bc85c111dd 0x10ec21b845f01ce 0x85c0fb4145891e) (w 0x67c38583f511ee 0x274247845f028a 0x169409d80d303a6 0x15fc296857f06de)) (q (w 0x5162bf8023052a 0x261414882cb0bfd 0x1d640e980b113c6 0x274073845e8293) (w 0x1c0a073c14905c6 0x88c073814985be 0x8c14a81450476 0xb0410d40e78afe))))))))) (q (q (q (q (q (q (q (q (w 0x516069875906de 0xbd44e780690449 0xaa418e84b10242 0x1b74213832b10be) (w 0xb041b780e480d3 0x1a4072c3f5119a 0x1a602680e70b62 0x170401b87fd0289)) (q (w 0x1a42c781d30e26 0x9ea034c04d01ce 0x1fac4b6875907ba 0x291c2878315042e) (w 0x72c29b80b110f2 0x21cc247845f07fe 0xfc01d84010f0e 0xb242d882190482))) (q (q (w 0x65c16f87608077 0x74c11180230076 0x1a407382230292 0xb640cb403b809a) (w 0x74c4ff86ab0f52 0x8fc11b82230046 0x170401b403f81ce 0xec01f858f045e)) (q (w 0x78201dc04d00d2 0x12fa01fc4170662 0x12f2034c0230aea 0x914011855d007e) (w 0xfc4c98068807f 0x13401d803f88f2 0x8a4160830a8077 0xec02680e70eca)))) (q (q (q (w 0x204c439818480d3 0x12bc1448ac90702 0x8c2e08415032e 0x4840e987d48243) (w 0x39c03482c1052e 0x18c2ba803b009a 0xee02680230076 0x13ac4758a310a41)) (q (w 0x1a4c283844f024e 0xfd40e3887d00c2 0x1c6401d87af000a 0x20c3be4069806a) (w 0x293401a87190cd6 0x1c6400280690f5e 0x1732034c03b006a 0x20e2bf85a50276))) (q (q (w 0x272073c3db07b1 0x19ac073876f08de 0x72c28c88e68243 0x70c54e8a050a9e) (w 0x8c1ed85f508ea 0x4ec072876e8277 0x19ac3b740e58cd6 0x39411182c1130a)) (q (w 0x396090810b0276 0x13ec161845f11b9 0x20c385870507ea 0x8c0858703006e) (w 0xb94382412181ca 0x4843fe802301ce 0x8cc11540e581ca 0xec034802301ca))))) (q (q (q (q (w 0xd5c0e18a3280d3 0xec15987e10046 0x1e0201dc03500d2 0xec1b0836302ba) (w 0xec01a879b007e 0x1384579878e807f 0xfc07282450466 0x1e5c3cd87070b6a)) (q (w 0x27fa01ac0350076 0x2a5a01dc36f117a 0xfe02687970b62 0x1e5c3cd85b50575) (w 0x172c0c54005800a 0x8b411384b300f2 0x11c51682df05c2 0x88c082404d805e))) (q (q (w 0x35c2a782a305be 0xd42e582e10bca 0xb1c1a083b480d3 0x134107806881cb) (w 0xb1418b8094809b 0x11c51184b300f2 0x1401f804d098a 0x35c1518086809b)) (q (w 0xd4026825305c2 0x2202026c005007e 0x90c126844506de 0x4e4211825703ea) (w 0x1a620b80d7006a 0x1e602f824f0381 0xe741df840b0335 0x19f403c88cb15ae)))) (q (q (q (w 0x222c1928a410c72 0xb84010831f05be 0xe1425c4079805e 0x93c20183970a06) (w 0x7bc12b806900ee 0xb7c18f80d700f2 0xd409c842305c2 0x1ebc1fa802f0216)) (q (w 0x1bdc3cd80130efa 0xbe002804d007e 0x1a626085030805 0x8d4294804b0e11) (w 0x39403485a5020a 0x4c3be820f03f6 0x1bdc3cd802f04a6 0x1401f8035009a))) (q (q (w 0xd2002c0050ffa 0x15fc011803d018e 0x7a2009c08301ce 0xfe54b802f808e) (w 0x1400980e70b72 0x144e983d88027 0x15fc01182950026 0x19ac3a9404b800a)) (q (w 0x13455c80c2809b 0x12c0d080830996 0x1426580350026 0x7600e80348027) (w 0x59a025c1d30231 0xd400e804b0ffa 0x1494035401d8026 0x94c0d7803d03e2)))))) (q (q (q (q (q (w 0x140118035003a 0xf62748004803b 0x125c392833702ed 0x12ec1fb81f31006) (w 0xf42b3856105b6 0xd422484650232 0x741ed810b0046 0x12e4533404b800a)) (q (w 0x164c2a785f3059a 0x1d641c583f50582 0x141ed80130046 0x2142025c01d0096) (w 0xb6c20b84bb0a4a 0x12c01e85670ac2 0x7408583db0046 0x494179403d800a))) (q (q (w 0xd401e81110602 0xf6002801d07b6 0x94c0fd80e503e1 0xd400e83db007a) (w 0x119c2fa401d800a 0x1401189d3140a 0x4c40bb403d803a 0xb84005404b88b6)) (q (w 0xd4129849501ae 0xa52026c01d007a 0x74011804d08ce 0x582026c005007a) (w 0x2aac026811103f2 0xd401e824504a6 0x12c392403d800a 0x12ec1fb84971006)))) (q (q (q (w 0x284a025c41508ca 0x3fc056404d897a 0x12e410f830306d6 0xb6c2b083fd0a9a) (w 0x65c00e804d099a 0x119420a80650046 0x1401e810b0096 0x12bc1cd404b806a)) (q (w 0x19402581110696 0x8c01a8465082a 0x12e01e810b000a 0x14d2026c10f1515) (w 0xa6c04c891f0366 0xf0402685f90a4a 0x8c01a84170976 0x14025838b0216))) (q (q (w 0xb84197404d807a 0xe2c01c844501ae 0x13401e80050096 0x269c2b381d68073) (w 0xe42d580230bf2 0x13401e80050216 0x1962b084b88073 0x13401c84cd05b6)) (q (w 0x42c00280230716 0x26201cc04b007a 0x5c41e084af1516 0x44401184170976) (w 0x159c027404d806a 0x111428f8419036e 0x13440f81110046 0x13601a80650216))))) (q (q (q (q (w 0x13422f84fb0f85 0x12c01c838b00ca 0xf400e8013000a 0x7ac20f80848027) (w 0x8cc0f880e5058e 0xd401e801304a6 0x22cc3ac4005800a 0x9c2009c75f0e06)) (q (w 0xa34145800f059e 0xecc1d389f70706 0x1d62007c0050a5a 0x1d9a00ec70310fa) (w 0x9201ac75f056e 0x1d6414f853908fa 0x1e8401a840b07e6 0x1b3c3aa84490b62))) (q (q (w 0x1714002875f093e 0x16c401f40258ece 0x7344988214806b 0xf624381888073) (w 0xd401284df07c5 0x24d2012c0050072 0x1714002875f0ab2 0x27c01e40358ffa)) (q (w 0x1d9c3cd82c103fe 0x1d9c11480e30f5e 0x9400280350f9e 0xd61f08568804b) (w 0xf6002802505ba 0x3c1d483d10001 0x148c1a682cf04e2 0x35c146828b0b3a)))) (q (q (q (w 0x1411d88d3041a 0x9401e89350ab2 0x1401a403d8b8a 0x61c1db403f85ba) (w 0x20c442185590476 0xf4180803f126a 0x1eba01ec0250b8a 0xfe02e823b0baa)) (q (w 0x14741ad83491431 0xf74340838911b2 0x15cc2ad833f07ae 0x2f4025c5910b26) (w 0x1ebc1fa82c111ee 0x1e6c01f87190146 0x1401e87cf0dee 0xd201ec449004a))) (q (q (w 0xb7400285c5126a 0xd601e854f004a 0x233425483bf09e5 0x69c2c585930ae6) (w 0x2c405e87af07ea 0x153c224833b0142 0x143e7879b0dee 0x28c14087ae807f)) (q (w 0x153c01a803f0e32 0xe2012c025007a 0x562012c025000a 0x24c40b640358262) (w 0x960128059000a 0x103201cc1d506f5 0x14dc02f83fb077a 0x1e2c2f0835d06f6))))))) (q (q (q (q (q (q (w 0xcb201ec0050dce 0xf201fc217064a 0x142426f803f0ffa 0x23dc2fc848f115e) (w 0x8c3d383f5013e 0x74c373878b0676 0x1ff42bf403d800a 0x143af803d009b)) (q (w 0x10fc29b897e807b 0xdc42fc88fd078a 0x2c41c288f706e6 0x4c00e80d3017a) (w 0x1d5436787030eb2 0x2bc385404f8046 0xa2c07782b10556 0xdbc4fb84330632))) (q (q (w 0x27424780050a5a 0xf04067845a80bb 0x1b5c521841d09b6 0x8d411e88a50e16) (w 0x274247805d0446 0x954385405d8b82 0x10cc20280ef036a 0x7fa034c48f085a)) (q (w 0x152407a837109de 0x229417185370e16 0xdbc296822307fe 0x81421f83ed00d2) (w 0x17444f85f9091e 0x26ec0278047057a 0xf419d80230b82 0x13e01280050b62)))) (q (q (q (w 0x3bc05883750899 0x2ac40e388f70116 0x13c0b3822f0dd6 0x13e01285b1007a) (w 0x8f435e80b90635 0xdbc1b9852d0a82 0x274247819f019a 0x23dc367875503a6)) (q (w 0x174160804a80bb 0x1d6405e83f511ee 0x12e0e987550d9e 0xd3c1a9803501a9) (w 0xe0c1f483190066 0x1429689f7079a 0xd601185f50bf2 0x17617180f50635))) (q (q (w 0x14bc013827d0281 0x1a61e0846101a2 0x1a541f6819f00b9 0x27401a848f0446) (w 0x11c0d6405d8272 0x17e42478695113e 0x12c023805d0046 0x14b2023c139007a)) (q (w 0xdbc02f82cb13f6 0xde4066803f06f6 0x17e4247819f0f52 0x59c3758ab111ee) (w 0xcec01181d3008e 0x1a201ec5b1007a 0x17040a9841d025e 0x9401e804e807f))))) (q (q (q (q (w 0x15fc2a78008807b 0x26012803d009a 0x1e9c45783150071 0x1b9c01185f9091e) (w 0x11cc22c4039800a 0x15842bf87830582 0x2c401c854f0ace 0x1e2c373871111ee)) (q (w 0xc6201cc1d3000a 0x8341e683e901be 0x17d4002823b0b9a 0x116201ec0230bf2) (w 0x14dc2a384890ab6 0x23dc1608427017a 0x11e05886dd11ce 0xec219813f028d))) (q (q (w 0x17e424785f5115e 0x10fc023403b8046 0xec36e80db040a 0x123c34a8a93007a) (w 0x3ca01dc0230bf2 0x1b743c088f70582 0xec2a7857f0502 0xe42e080370162)) (q (w 0x13cc3d4403b8676 0x81421f8a7b0a6e 0x11e37580a1091e 0x11c04e88dd0055) (w 0x2ac405888f7017a 0xe401d822f0dd6 0xcec01185b103a6 0xe62bf803c8057)))) (q (q (q (w 0xae012802b0011 0xc4201dc3010cc1 0x281c3d085710486 0x23404c85c10d56) (w 0x74c35c88430122 0x20c4160803b1086 0x2401c802b0602 0x67c22c4009804a)) (q (w 0x123c2b188f708e6 0x1dac369854f08ce 0x9e41ec85f50bee 0x24012802313a6) (w 0xe3c28384f28013 0x34c009801d0e06 0x1b3c3aa80050ebe 0xa8417c40138eb2))) (q (q (w 0xdec12482b9140e 0x2040ed401d91b2 0x1a1434086670336 0x238c012c01d0712) (w 0x14240ce80130272 0x1d6445783f50b8e 0x1b3c2da833b0892 0x4e002875f093e)) (q (w 0x15ec04082a10909 0xf7425486b5140e 0xa43ac838d06e2 0x1d843f788ff0422) (w 0x1d542da80130b8e 0x143af849f0d9e 0x141c22740138ece 0xfd4030887d0d26)))))) (q (q (q (q (q (w 0x1e2c2e5808e8057 0x211c24980050dce 0x2400280130f4e 0x8c42c5403d924a) (w 0x14f42cf404787f6 0x12e023840d0a76 0x222c04f80cd084a 0x12441fa879b0dee)) (q (w 0x13600287cf093a 0x101c445809f0095 0x1bdc248849d009a 0xfd400287cf0f36) (w 0xe2426184ec8097 0xac012801d073e 0x103429c8a06803b 0x222c24180470596))) (q (q (w 0x69447f84dd06e2 0x1424194801d080e 0x1bdc19d804b115e 0xfd400287cf0f36) (w 0x47427e88ae804b 0x9451f84a103ba 0x143e786f707ea 0x4c01e87af0ffa)) (q (w 0x25fa009c5b50012 0x8c0e185f7040a 0x1422012c023153a 0x1d641fa8a070796) (w 0x39c011810b0582 0x1d7c1ed80250942 0x960048013000a 0xf6c01181c30219)))) (q (q (q (w 0x39c3fe8024807b 0x237a009c0090026 0x8419685cb0cf6 0xac2aa88eb07f6) (w 0x2334349850706de 0x1e9c054871100c2 0x8600286e70f9e 0xd1c1bf84290021)) (q (w 0xa3400780bf069e 0x142a78555041a 0xb640ab80258476 0x35c2ce859703f2) (w 0x1022023c23b11a6 0x23ac09380dd0052 0x1c640158061119a 0x11c3cd80a30f5e))) (q (q (w 0xbca014c0210b6a 0x20c408488431496 0x15c38c802b8602 0x42c0108029124a) (w 0x1c62014c0130012 0x238c37b80a301b6 0x55a023c4a10d2a 0x4b417b404b8ab2)) (q (w 0xf5c1a182a1071a 0x156c2a9832d0c9e 0x18c4315863908d6 0x151c070816f0b26) (w 0x22bc0df81cf005a 0x1ebc45982c107ea 0x11c02586f70f36 0xa42da80210942))))) (q (q (q (q (w 0x239a010c0130012 0xde2014c2050502 0xbac22e81cb15ca 0xec09980371376) (w 0x12bc2178099066e 0x5ec0b8848108fe 0x2a742a7848f0052 0x5c2fa85f70386)) (q (w 0x8401180e707b6 0x2408580050026 0x76193801c8027 0x4c33580c30ea5) (w 0x4c33581508043 0xa43358aa88053 0x3405940298026 0xfa41c1828b0a46))) (q (q (w 0x173404e820d079a 0x36002857f0476 0x142425c819d0039 0x237424781e7115e) (w 0x1dbc1fa85930a9e 0x8c369800d0ac6 0x2400980210052 0x8400687e90b6a)) (q (w 0x3e2004c0130052 0xb42a380e10c62 0x158c45781bf039e 0x12843b586d30ede) (w 0x16d4006800502da 0x4c004800d09f6 0x1c5a004c0290042 0x3600287cd1242)))) (q (q (q (w 0x1f8400289250f99 0x89c29f40138012 0x22944578143045a 0x1e5c38b820100c2) (w 0xfa00ec8f70f9a 0x32c04e89b703de 0x1b042e0841d0782 0x136c2ca8235047a)) (q (w 0x7401a82231486 0xcac2e888530faa 0x15fc04e848f0f5a 0x1d9400980630f9a) (w 0x1d943fe80050012 0x258c04b401d8012 0x1f542e0834b094a 0x1eb41fa806103a6))) (q (q (w 0x13e401c87170582 0x8c0048063003a 0xf4159401d8026 0x24009801d0216) (w 0x143e68765113e 0x70c4db40218012 0xacc01183db0bee 0xa600e80130012)) (q (w 0x1b0400f80510f59 0x12040748171095e 0x17d42fb8717030a 0x1e5c07383db09f2) (w 0x42c01180050f9a 0x1dec0e8830c806b 0x8401484a1006a 0x243e68013003a)))))))) (q (q (q (q (q (q (w 0x1d540764009800a 0x1c0c002875f0d9e 0xe52009c7670012 0x2ec07b401d86e6) (w 0xe84406801506e6 0xcf4123843506ce 0x217c3d084b11362 0x1b3c3aa89450656)) (q (w 0x4e4002875f0b8a 0x16d43b387590026 0x29c2ab80708027 0x17c1fc82cb0112) (w 0x18f4331832d03be 0x4c478802e802b 0x4e00987fd0b6a 0x11a2005c07f0015))) (q (q (w 0x25fc1fe802184ce 0xdb414e85af022e 0x35402985168053 0x40c10782ed00e6) (w 0xee40aa83d2805f 0xa401ac02f076a 0x40c10781e5060a 0x1d9c036887b0012)) (q (w 0xed2014c0130eaa 0xbe081820f005e 0xff41d585030041 0xd448781948043) (w 0x83c0f283050042 0x4c3fe80090206 0x4e01480f10052 0x1d9c002807d0ebd)))) (q (q (q (w 0x1b9c08a40298026 0xd644f80050f16 0xd4002889f0f9d 0x248a009c0130052) (w 0x2a4081855512ba 0x4aa014c00502da 0xe6414583ef04ba 0xa41b7852513ee)) (q (w 0x1843c585c50476 0x1405487110f4e 0x1c02281c48053 0x3f42bb82ad0776) (w 0x23dc01482c10ab2 0x1e2c13c80a90e22 0x1e2e285b1000a 0xa611d830109a5))) (q (q (w 0x97401ac16513d5 0x8341f4828b004e 0xa74491854f0aaa 0x8ec0148001091e) (w 0x21ec2e28103000a 0x5434789408053 0x26c40be83210ede 0xfcc00f84b1048e)) (q (w 0x1afc19587a110be 0x424291859705b2 0x1b4c47b89710272 0x16c411d82790ed6) (w 0x2401480070b8a 0x1dac09140158026 0x4c003802904f2 0xd9a003c0150012))))) (q (q (q (q (w 0x12c41f283a1048e 0x264c24d87a102d2 0x1e2c05487110656 0x1c03e80050b62) (w 0x5b2003c0090026 0xaa200ac00500fa 0xc247894906ca 0xb743d7806101ba)) (q (w 0x1f3c27f879b0dee 0x222001c103000a 0x27fc154813d04ea 0x1e6c37b85b10f5e) (w 0xc1608547084e 0x1624149400389fe 0x7410483ef12a2 0x1ebc03088850082))) (q (q (w 0x1aa402a838913b2 0x260c1bb83d50d0a 0x13fc00180e911ee 0x1f3c3cd86f70b62) (w 0x156c1534003800a 0xcac08d806706e2 0xac3d7801f805a 0x1e6c37b80030146)) (q (w 0x1c02c80050f9e 0x165a001c0130012 0x178a003c2d90202 0x94000848f0b96) (w 0x83c0f28103000a 0xa740244025800e 0x94291800106da 0x643d80050206)))) (q (q (q (w 0x14107807d002d 0x10c4b840018002 0xc1c11d85430392 0x4c001800110f6) (w 0x15e447d40258012 0x140b684ad0bd2 0x240018001004a 0x12b430a40018026)) (q (w 0xa643d80fa804b 0xae1af817f0d7d 0x5e400889a90509 0x41c013836d053a) (w 0x148c015808500ea 0x21ec084823b000e 0x2400180010052 0x401480150026))) (q (q (w 0x600480130006 0xe64324837306c9 0x184020844901ba 0xbc3d783eb08da) (w 0xb7408181950772 0x83c010879b0dee 0x13fc44585d3040e 0x16d400287cf0146)) (q (w 0x400480130006 0xc4c4ef8258802b 0x192400e821308d6 0x53c03080d90372) (w 0x3a406289830f5e 0x13fc2e9888b002a 0x1f3c19d820f0146 0x16d4002879b0dee)))))) (q (q (q (q (w 0x400480130006 0x14d200ac0010062 0xd641c282d307e2 0x26c1fc80530082) (w 0x96412185d308d6 0x40c3d7806101ba 0x83c160879b0216 0x143e785b5084e)) (q (w 0x3a402887ae803b 0x1f3c3cd8427003a 0x20c4215401d800a 0x7600e87190602) (w 0x5400e87e90ef9 0x2400980030002 0x2c0d783d88003 0x2e011850a8007))) (q (q (w 0x1ff43af4013835e 0x227c00f8758802b 0x16d400a8a9710f2 0x400180050026) (w 0x9e423140158012 0x240008003002a 0x10a416382da8007 0x8cc0858023085e)) (q (w 0x11a409a82da802b 0x26c09482430ec2 0xc4c02982fb05f2 0x8cc0858023002a) (w 0x7644586cf0eaa 0x72014c02302bd 0xd5401684ff0a8e 0x1d7c3aa87590582)))) (q (q (q (w 0x39c2da85e1000a 0x14c04d83130026 0x761198029002a 0xc00e87fd01cd) (w 0xa6200ec0090002 0x15fc01085f306d2 0xae119810b0046 0x2a018c7e70ea5)) (q (w 0xc444f80090466 0x5b400a83130056 0xc1198029003a 0xe0048001000a) (w 0x260c2a384270899 0x11e407488f706ee 0xd7c33a80130126 0xb0400880190036))) (q (q (w 0xb540d780290386 0x5607480508017 0x35c23581990305 0xbcc17d82f90136) (w 0x984180831300a6 0x151c070801509fe 0x149c473802d1116 0xd7c16085b50016)) (q (w 0x6400d848f0cea 0x17dc01481c30022 0x4c16a80170bea 0x8c2f081af0072) (w 0xb800a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2064505),(1,1474681),(2,213),(3,99515667677212),(4,97),(5,1139516820744511584),(6,10201530421),(7,1062969921536032812),(15,38386531048056066622595078),(16,1153050705679613996),(17,2072827),(18,68725181358109),(19,720660612707876892),(20,140754468577376),(23,66498889941508450893004828),(26,85220674977834),(41,106115691053182),(45,8117490718326676357148),(49,12885942392),(50,139103993118846),(55,128657491853432),(58,77524495597596),(61,1712269),(78,16980344876),(82,9445872482004574404652),(90,42539758453320520012806266457109659676),(96,1139548158436311084),(117,1153050710578806880),(129,106113677393948),(132,99516071190556),(133,2023550),(137,99515802624028),(153,86871620378770),(155,828761847507353720),(182,14228652116),(184,1126035161471164563),(194,139104127500408),(199,990879889287643164),(201,990879888884989980),(209,23112782532914305500394576272662244680073514041350),(215,141304224292960),(217,16980500717),(222,4685770266386050154502),(228,864790645264547988),(242,9445602261630898765852),(253,106113677860960),(254,106113677795424),(257,563009332753702932),(262,129756600500365),(263,141300197212256),(270,75566940505900969257918627),(281,141304223744096),(285,12148056108),(293,11678310562),(305,141302077005920),(309,139103052759068),(315,6678487057888774750328),(316,1040449),(319,130303604662316),(324,99517815881848),(325,1062942981554798636),(326,1062946280089681964),(327,99516070953004),(334,121509792972828),(345,1572984),(346,122609975935072),(355,122610244370528),(360,106114751537196),(362,139102919336032),(388,9445602261634254635036),(391,114912723607648),(410,106115691307134),(411,106115691176062),(418,141302076547168),(436,139103053766752),(438,121510732496924),(449,116561924366468),(465,138002400526456),(466,122610245099616),(471,9445723876418527690848),(472,135254628515995),(476,9445732885816805687392),(481,16846119038),(495,9445858996502446194784),(500,121509726691477),(504,16040452222),(510,16040943742),(528,1153052361390276734),(532,140753260494974),(535,9445859000900962992254),(540,9445859000902036996222),(563,1139541012483932287),(564,1153050708364214368),(581,8228238736763814772764),(594,99516876472440),(618,140754467930156),(619,106114550341728),(620,9298154428528259072029),(627,5192841615023377074258076481880092),(673,101167217795116),(682,107764287250541),(715,99517748903980),(742,139101375733804),(1012,532525),(1022,434221),(1071,1040406),(1085,1024045),(1103,5704687645),(1112,130306758606892),(1121,5838979097),(1141,47830433693704),(1147,1040431),(1165,815240602996113436),(1169,69827377856604),(1214,1053962173263904832),(1240,69826907463703),(1316,563009333223923732),(1335,14027366544),(1396,562997787881611289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2359377 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x98c019815b0391 0x2741c183e9068a 0x8ec2e680a50182 0x68a008c023000a) (w 0xcac011847306d2 0x9ac2fc40138582 0x440098467003e 0x1dbc42f811f1362)) (q (w 0x9e43b586d311ee 0x140b680230b62 0x2400080030016 0x17cc0d984388023) (w 0x8cc0118369058e 0x4e119802912fa 0x5611980eb00c9 0x135400a87e90025))) (q (q (w 0x2c008810b0466 0x600480010006 0x1d9419587fd0379 0xe00087970de6) (w 0x10ca005c4ad1245 0x8ec007401181d2 0x4e43d87e0801f 0x165c0c980750511)) (q (w 0x14cc13f8276802b 0x106c1d88461031e 0x44c00385c1074a 0xdb400a891b05ae) (w 0x1f52003c0010012 0x50c08f800711d6 0xdb4007801501ae 0xc03180090206)))) (q (q (q (w 0x1c5c3d6801300c2 0x153c00540078002 0x18c0098007001e 0xc00287cd0fc2) (w 0xd3c2a140078002 0x40c00a891b09ce 0xfa401a80268017 0x974537800b053a)) (q (w 0x14b4146828b05a2 0x171411d88b1041a 0x40c00380050fc2 0xc00080630012) (w 0x12b41b780108017 0x8ec458800b0a5a 0x1f8438b80070026 0x400180050f9a))) (q (q (w 0xc040848136800f 0x1c43d828e8017 0xe00087e10006 0x8c16a81850be9) (w 0x18c0018007835e 0x1ba001c0010012 0x3e1fe8053061e 0x36000800d0ec9)) (q (w 0x7ec10780b503c9 0x10bc1f880530ffa 0xf0c163836d0872 0x1d94001820f0216) (w 0x460008009001a 0x10e4217800f0771 0x24107810b0002 0x16c037400f8006))))) (q (q (q (q (w 0x794010802f02aa 0x7ec001820f0002 0x343b287fd0012 0x92a006c0110002) (w 0x10a41ef8335043a 0xe8c03783fd08d2 0x440068013853a 0x83c0858001000a)) (q (w 0x1d9444f80030012 0x3600280010f9a 0x64c18482e70761 0x14c05580b7031e) (w 0xb1c1b6842f0772 0x46081820f0786 0xf1c06484a50a59 0xe8c0c781930792))) (q (q (w 0x41dc800f00f6 0x42c0088103041e 0x63a00ac0090006 0x11b41d7807b0916) (w 0x83c0028015056a 0x4c00480030206 0x83c08580050022 0x40048003001a)) (q (w 0x106c29784608023 0xcdc09988c30faa 0x5c421c842f0626 0x83c08583c3058e) (w 0x24001800d0e2e 0xfc421040138002 0x560fe84d700a6 0x5e15a8ae90fa9)))) (q (q (w 0xe8c1e385551491 0x12b4107800f0772 0x24001801701d2 0x3e00280010f9a) (w 0x80a00ac20f0029 0x3c26c83cd0aaa 0x3a40098017002a 0x143e687170022)) (q (w 0x24001800d0fc2 0x9400540038002 0x1f840068003051e 0xacc00280010f9a) (w 0x1c15940038002 0x480010006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h29 h30 h44 h56 h58 h64 h84 h93 h94 h100 h116 h120 h122 h124 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2359377 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z808,(R (R Z2060 u100 100) u120 120),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z305 7),Z1114,(R u101 Z2307 101),Z3645⟩,⟨Z472,Z1432,Z2435,Z3941⟩,⟨Z665,(R u114 Z1758 114),(R u115 Z2850 115),(R Z4079 u100 100)⟩⟩,⟨⟨(R u1 Z37 1),(R Z859 u113 113),Z2112,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z341 7),(R u7 Z1149 7),Z2342,Z3752⟩,⟨(R u27 Z496 27),(R u27 Z1560 27),Z2487,Z3965⟩,⟨(R u7 Z722 7),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z4102⟩⟩,⟨⟨Z87,(R Z911 u84 84),(R Z2166 u122 122),Z3384⟩,⟨(R u1 Z398 1),(R u56 (R u20 Z1195 20) 56),Z2366,Z3868⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2712 37),(R Z4005 u100 100)⟩,⟨Z764,(R u37 Z1911 37),(R u121 (R u115 Z3039 115) 121),Z4128⟩⟩,⟨⟨(R u20 Z161 20),(R u29 Z1028 29),Z2222,Z3470⟩,⟨Z447,(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),Z2388,Z3918⟩,⟨Z597,(R u37 (R u1 Z1666 1) 37),(R u114 Z2784 114),Z4026⟩,⟨Z782,(R u37 (R u7 Z1974 7) 37),Z3158,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u1 Z817 1),(R u57 Z2070 57),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z320 71),(R Z1126 u94 94),(R u101 Z2320 101),Z3663⟩,⟨Z478,(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3947⟩,⟨Z696,(R Z1791 u51 51),(R u56 Z2869 56),Z4084⟩⟩,⟨⟨(R u1 Z44 1),(R u20 Z875 20),Z2126,Z3318⟩,⟨(R u71 Z362 71),(R u71 Z1165 71),Z2346,Z3757⟩,⟨(R u27 Z509 27),(R u29 (R u27 Z1565 27) 29),(R u116 (R u114 Z2583 114) 116),Z3969⟩,⟨(R u71 Z733 71),(R u101 Z1892 101),(R u121 Z2941 121),(R Z4106 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u27 (R u20 Z922 20) 27),Z2170,Z3390⟩,⟨(R u65 Z418 65),(R u56 (R u20 Z1200 20) 56),Z2370,Z3898⟩,⟨Z573,Z1638,(R u101 Z2729 101),Z4009⟩,⟨Z770,(R u101 Z1934 101),(R u57 Z3111 57),Z4132⟩⟩,⟨⟨Z263,Z1050,Z2262,Z3488⟩,⟨Z453,Z1328,Z2401,Z3922⟩,⟨(R u29 Z605 29),(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114),Z4033⟩,⟨Z790,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z790⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u1 Z830 1),(R u57 Z2083 57),Z3260⟩,⟨(R u71 Z328 71),(R u7 Z1135 7),Z2330,Z3670⟩,⟨Z482,(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2462,Z3951⟩,⟨(R Z703 u94 94),Z1831,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4088⟩⟩,⟨⟨(R u65 Z64 65),(R Z889 u50 50),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u71 Z367 71),Z1182,Z2351,Z3810⟩,⟨Z526,(R u27 Z1571 27),(R u116 (R u115 Z2627 115) 116),Z3973⟩,⟨(R u71 Z746 71),(R u101 Z1899 101),(R u57 Z3000 57),(R Z4113 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u20 Z976 20),(R (R Z2194 u44 44) u171 171),Z3425⟩,⟨(R u65 Z430 65),Z1222,Z2374,Z3904⟩,⟨Z582,Z1651,(R u56 Z2755 56),Z4016⟩,⟨Z774,(R u101 Z1939 101),(R u57 (R u29 Z3118 29) 57),Z4139⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1075 u69 69) u93 93),(R (R Z2275 u100 100) u124 124),Z3524⟩,⟨Z458,(R (R Z1339 u94 94) u122 122),Z2411,Z3926⟩,⟨Z626,Z1723,Z2806,Z4068⟩,⟨Z797,(R u56 Z2025 56),Z3198,Z797⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z845 65),(R u121 Z2100 121),Z3293⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1143 7),Z2336,Z3706⟩,⟨Z486,(R u29 Z1556 29),Z2483,Z3958⟩,⟨(R u7 Z710 7),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2921 57),(R Z4098 u124 124)⟩⟩,⟨⟨(R u65 Z68 65),Z907,Z2152,Z3327⟩,⟨Z387,(R u56 (R u20 Z1189 20) 56),Z2359,Z3823⟩,⟨Z546,(R (R Z1605 u91 91) u93 93),(R u37 Z2703 37),Z3999⟩,⟨Z758,(R u37 Z1906 37),(R u57 (R u27 Z3012 27) 57),Z4118⟩⟩,⟨⟨(R u20 Z157 20),(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148),Z2218,Z3445⟩,⟨Z441,(R u121 Z1271 121),Z2380,Z3913⟩,⟨Z593,(R Z1656 u94 94),(R u56 Z2768 56),(R Z4022 u100 100)⟩,⟨Z778,Z1958,(R u121 Z3136 121),Z4146⟩⟩,⟨⟨(R Z295 u69 69),(R Z1099 u150 150),(R u37 Z2285 37),Z3633⟩,⟨Z462,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u155 155),Z2424,Z3936⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1737 u50 50),Z2821,Z4072⟩,⟨Z802,(R u56 Z2030 56),(R (R Z3209 u94 94) u122 122),Z802⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z809,(R (R Z2062 u100 100) u120 120),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z315 7),Z1121,(R u101 Z2310 101),Z3647⟩,⟨Z473,(R (R (R Z1442 u84 84) u91 91) u124 124),Z2439,Z3942⟩,⟨(R (R Z675 u30 30) u142 142),(R Z1760 u100 100),(R Z2856 u120 120),(R Z4080 u100 100)⟩⟩,⟨⟨(R u1 Z38 1),Z864,Z2117,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z342 7),(R u71 Z1158 71),Z2343,Z3753⟩,⟨Z497,Z1562,(R (R Z2511 u50 50) u51 51),Z3966⟩,⟨(R u7 Z723 7),(R u101 Z1889 101),(R u121 Z2937 121),(R Z4103 u100 100)⟩⟩,⟨⟨Z88,Z917,(R Z2167 u122 122),Z3385⟩,⟨(R u1 Z405 1),(R u56 Z1197 56),Z2367,Z3895⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2714 37),Z4006⟩,⟨Z765,(R u37 Z1913 37),Z3105,Z4129⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u29 Z1032 29),Z2250,Z3471⟩,⟨Z450,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2389,Z3919⟩,⟨Z598,(R u37 (R u1 Z1672 1) 37),(R u114 Z2786 114),Z4027⟩,⟨Z785,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4166 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u1 Z821 1),(R u57 Z2074 57),(R Z3237 u191 191)⟩,⟨(R u71 Z321 71),(R Z1127 u94 94),(R u101 Z2322 101),Z3665⟩,⟨Z479,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3948 u100 100)⟩,⟨(R Z699 u94 94),(R Z1813 u100 100),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4085⟩⟩,⟨⟨(R u1 Z45 1),(R u20 Z876 20),Z2135,Z3319⟩,⟨(R u71 Z364 71),(R u71 Z1167 71),Z2347,Z3769⟩,⟨(R u27 Z512 27),(R u29 (R u27 Z1566 27) 29),(R u114 Z2586 114),Z3970⟩,⟨(R u71 Z736 71),(R u101 Z1895 101),(R u121 Z2944 121),(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z964 u84 84) u91 91),Z2188,Z3412⟩,⟨(R u65 Z421 65),(R u56 (R u20 Z1201 20) 56),Z2371,Z3901⟩,⟨Z575,Z1642,(R u101 Z2736 101),Z4010⟩,⟨Z771,(R u101 Z1935 101),(R u57 (R u29 Z3112 29) 57),Z4133⟩⟩,⟨⟨Z264,Z1053,(R (R Z2270 u100 100) u124 124),Z3491⟩,⟨Z454,(R (R Z1336 u94 94) u122 122),Z2404,Z3923⟩,⟨(R u29 Z609 29),(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114),Z4065⟩,⟨Z791,Z2011,Z3186,Z791⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z833 u25 25) u145 145),Z2086,Z3261⟩,⟨(R u71 Z330 71),(R u7 Z1137 7),Z2332,Z3689⟩,⟨Z483,Z1553,Z2473,Z3952⟩,⟨(R Z704 u94 94),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u65 Z65 65),Z895,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u71 Z368 71),(R u20 Z1183 20),Z2353,Z3811⟩,⟨(R Z540 u91 91),(R u27 Z1572 27),(R u116 (R u115 Z2630 115) 116),(R Z3977 u124 124)⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),(R u57 Z3002 57),Z4114⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u20 Z982 20),Z2201,Z3427⟩,⟨(R u65 Z431 65),(R (R Z1231 u84 84) u120 120),Z2375,Z3909⟩,⟨Z585,Z1652,(R u56 Z2757 56),Z4019⟩,⟨Z775,(R u101 Z1940 101),(R u57 (R u29 Z3123 29) 57),Z4140⟩⟩,⟨⟨Z287,Z1076,Z2276,Z3525⟩,⟨Z459,(R (R Z1340 u94 94) u122 122),Z2414,(R Z3933 u124 124)⟩,⟨Z629,Z1727,(R u56 Z2808 56),Z4069⟩,⟨Z798,(R u56 Z2027 56),(R Z3205 u122 122),Z798⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z849 65),(R u121 Z2102 121),Z3294⟩,⟨Z334,(R u7 Z1145 7),Z2339,Z3742⟩,⟨Z488,(R u29 Z1557 29),Z2484,Z3959⟩,⟨(R u7 Z713 7),(R u37 Z1875 37),(R u57 Z2924 57),Z4099⟩⟩,⟨⟨(R u65 Z69 65),(R u114 Z908 114),Z2154,Z3328⟩,⟨(R u1 Z389 1),(R u56 Z1191 56),Z2361,Z3824⟩,⟨Z547,Z1606,(R u37 Z2706 37),Z4002⟩,⟨Z759,(R u37 Z1907 37),(R u57 (R u27 Z3015 27) 57),Z4119⟩⟩,⟨⟨(R u20 Z158 20),(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148),Z2219,Z3446⟩,⟨Z443,(R (R Z1282 u91 91) u93 93),Z2382,Z3914⟩,⟨Z594,Z1657,(R u56 Z2769 56),Z4023⟩,⟨Z779,(R u37 (R u7 Z1962 7) 37),(R u121 Z3137 121),(R Z4150 u124 124)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1102 u30 30) u150 150),(R u37 Z2291 37),Z3635⟩,⟨Z467,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u155 155),Z2427,Z3937⟩,⟨Z652,(R u114 Z1755 114),(R Z2832 u51 51),(R Z4076 u124 124)⟩,⟨Z803,(R u56 Z2031 56),(R (R Z3210 u94 94) u122 122),Z803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z811,Z2064,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 (R Z317 u5 5) 7),(R Z1123 u94 94),(R u101 Z2311 101),Z3651⟩,⟨Z476,(R (R (R Z1444 u84 84) u91 91) u124 124),Z2444,Z3945⟩,⟨(R (R Z678 u30 30) u142 142),Z1765,(R u56 Z2862 56),Z4082⟩⟩,⟨⟨(R u1 Z39 1),(R u20 Z865 20),Z2122,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z343 7),(R u71 Z1161 71),Z2344,Z3754⟩,⟨(R u27 Z499 27),Z1563,(R u116 (R u114 Z2579 114) 116),Z3967⟩,⟨(R u7 Z725 7),(R u101 Z1890 101),(R u121 Z2938 121),(R Z4104 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u20 Z918 20),(R Z2168 u122 122),Z3386⟩,⟨(R (R Z410 u25 25) u137 137),(R u56 Z1198 56),Z2368,Z3896⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2716 37),Z4007⟩,⟨Z768,(R Z1931 u166 166),(R u57 Z3106 57),Z4130⟩⟩,⟨⟨Z247,(R u29 Z1041 29),Z2253,Z3472⟩,⟨Z451,Z1316,Z2392,Z3920⟩,⟨Z599,(R u37 (R u1 Z1677 1) 37),Z2788,(R Z4031 u124 124)⟩,⟨Z787,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u1 Z823 1),(R u57 Z2076 57),Z3258⟩,⟨(R u71 Z322 71),(R Z1128 u94 94),Z2325,Z3666⟩,⟨Z480,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3949⟩,⟨(R Z701 u94 94),Z1819,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4086⟩⟩,⟨⟨(R Z61 u130 130),(R u20 Z878 20),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3320⟩,⟨(R u71 Z365 71),(R u71 Z1169 71),Z2348,Z3773⟩,⟨Z515,(R u29 Z1568 29),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3971⟩,⟨(R u71 Z739 71),(R u101 Z1896 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z4111 u100 100) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u20 Z971 20),(R (R Z2191 u44 44) u171 171),Z3417⟩,⟨(R u65 Z424 65),(R u56 Z1202 56),Z2372,Z3902⟩,⟨Z576,Z1649,(R Z2748 u113 113),(R Z4014 u124 124)⟩,⟨Z772,(R u101 Z1936 101),(R u57 Z3116 57),(R Z4137 u124 124)⟩⟩,⟨⟨Z265,Z1056,(R (R Z2273 u100 100) u124 124),Z3495⟩,⟨Z455,(R (R Z1337 u94 94) u122 122),Z2408,Z3924⟩,⟨(R u29 Z615 29),(R u101 (R u65 Z1703 65) 101),Z2799,Z4066⟩,⟨Z794,Z2022,Z3187,Z794⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u65 Z840 65),(R u121 Z2093 121),Z3262⟩,⟨(R u71 Z331 71),(R u7 Z1139 7),Z2333,Z3696⟩,⟨Z484,(R u29 (R u27 Z1554 27) 29),Z2477,Z3953⟩,⟨Z705,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2919 57),Z4090⟩⟩,⟨⟨(R u65 Z66 65),(R u114 Z897 114),Z2145,Z3324⟩,⟨(R u71 Z369 71),(R u56 Z1186 56),Z2356,Z3820⟩,⟨(R Z544 u91 91),Z1588,(R u115 (R Z2646 u113 113) 115),Z3978⟩,⟨(R u71 Z749 71),(R u101 (R Z1904 u69 69) 101),(R u57 (R u27 Z3003 27) 57),Z4115⟩⟩,⟨⟨Z141,(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148),Z2205,Z3430⟩,⟨Z436,(R (R Z1233 u84 84) u120 120),Z2376,Z3910⟩,⟨Z588,(R Z1654 u94 94),Z2762,Z4020⟩,⟨Z776,(R u101 Z1941 101),(R u57 (R u29 Z3124 29) 57),(R Z4144 u124 124)⟩⟩,⟨⟨Z290,Z1083,(R u37 Z2278 37),Z3613⟩,⟨Z460,(R u27 Z1358 27),Z2418,(R Z3934 u124 124)⟩,⟨Z632,Z1730,(R u56 Z2810 56),Z4070⟩,⟨Z800,(R u56 Z2028 56),(R (R Z3206 u94 94) u122 122),Z800⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u65 Z851 65),(R u121 Z2106 121),Z3300⟩,⟨(R u7 Z339 7),(R u7 Z1146 7),Z2340,Z3746⟩,⟨Z491,(R u27 Z1558 27),Z2485,Z3961⟩,⟨(R u7 Z714 7),(R u37 Z1876 37),(R u57 Z2926 57),Z4100⟩⟩,⟨⟨(R u65 Z70 65),(R u114 Z909 114),Z2161,Z3375⟩,⟨(R u1 Z392 1),(R u20 Z1193 20),Z2362,Z3854⟩,⟨Z548,Z1614,(R u37 Z2708 37),Z4003⟩,⟨Z761,(R u37 Z1908 37),(R u121 (R u115 Z3036 115) 121),(R Z4126 u124 124)⟩⟩,⟨⟨Z159,Z1023,Z2220,Z3449⟩,⟨Z444,Z1288,Z2383,(R Z3915 u100 100)⟩,⟨Z595,(R Z1658 u94 94),Z2773,Z4024⟩,⟨Z780,(R u37 (R u7 Z1971 7) 37),(R u121 Z3142 121),Z4151⟩⟩,⟨⟨(R u7 Z303 7),Z1108,(R Z2299 u173 173),Z3641⟩,⟨Z469,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u155 155),Z2430,Z3938⟩,⟨Z653,Z1756,(R u115 Z2843 115),Z4077⟩,⟨Z804,Z2033,Z3211,Z804⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u1 Z814 1),(R u57 Z2067 57),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z319 71),(R Z1124 u94 94),(R u101 Z2317 101),Z3661⟩,⟨Z477,(R (R (R Z1445 u84 84) u91 91) u124 124),Z2450,Z3946⟩,⟨Z689,(R Z1788 u51 51),(R u56 Z2863 56),Z4083⟩⟩,⟨⟨(R u1 Z43 1),(R u20 Z866 20),Z2124,Z3317⟩,⟨(R Z360 u136 136),(R u71 Z1163 71),Z2345,Z3756⟩,⟨(R u27 Z503 27),(R u29 (R u27 Z1564 27) 29),(R u116 (R u114 Z2580 114) 116),(R Z3968 u100 100)⟩,⟨(R Z728 u143 143),(R u101 Z1891 101),(R u121 Z2940 121),(R Z4105 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u27 (R u20 Z919 20) 27),(R Z2169 u122 122),Z3388⟩,⟨(R u65 Z415 65),(R u20 Z1199 20),Z2369,Z3897⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1637,(R u37 Z2719 37),Z4008⟩,⟨Z769,(R u101 Z1932 101),(R u57 Z3110 57),Z4131⟩⟩,⟨⟨Z261,(R Z1046 u5 5),Z2256,Z3475⟩,⟨Z452,Z1317,Z2394,Z3921⟩,⟨(R u29 Z602 29),(R u37 (R u1 Z1678 1) 37),(R u114 Z2796 114),Z4032⟩,⟨Z788,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z788⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u1 Z827 1),(R u57 Z2080 57),Z3259⟩,⟨(R u71 Z327 71),(R u7 Z1132 7),Z2329,Z3668⟩,⟨Z481,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3950⟩,⟨(R Z702 u94 94),Z1822,(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4087⟩⟩,⟨⟨(R u65 Z63 65),Z881,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u71 Z366 71),Z1177,Z2349,Z3774⟩,⟨Z523,(R u29 Z1569 29),(R u116 (R u115 Z2626 115) 116),Z3972⟩,⟨(R u71 Z742 71),(R u101 Z1898 101),Z2999,(R Z4112 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u20 Z973 20),(R (R Z2193 u44 44) u171 171),Z3424⟩,⟨(R u65 Z427 65),Z1210,Z2373,Z3903⟩,⟨Z579,Z1650,Z2753,Z4015⟩,⟨Z773,(R u101 Z1938 101),(R u57 Z3117 57),Z4138⟩⟩,⟨⟨Z266,(R (R Z1073 u69 69) u93 93),(R (R Z2274 u100 100) u124 124),Z3496⟩,⟨Z456,(R Z1338 u122 122),Z2409,Z3925⟩,⟨(R Z621 u5 5),Z1712,(R Z2803 u120 120),(R Z4067 u100 100)⟩,⟨Z796,(R u56 Z2023 56),Z3192,Z796⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z843 65),(R u121 Z2096 121),Z3263⟩,⟨(R u71 Z332 71),(R u7 Z1141 7),Z2335,Z3699⟩,⟨Z485,(R u29 Z1555 29),Z2482,(R Z3957 u124 124)⟩,⟨(R u7 Z707 7),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2920 57),(R Z4097 u124 124)⟩⟩,⟨⟨(R u65 Z67 65),(R u114 Z899 114),Z2148,Z3325⟩,⟨(R u71 Z370 71),(R u20 Z1187 20),Z2358,Z3821⟩,⟨(R Z545 u91 91),Z1589,Z2700,Z3979⟩,⟨(R u71 Z751 71),Z1905,(R u57 Z3011 57),Z4117⟩⟩,⟨⟨(R u20 Z155 20),(R (R (R (R u20 Z994 20) u28 28) u52 52) u148 148),Z2217,Z3443⟩,⟨Z440,(R u121 Z1270 121),Z2377,Z3912⟩,⟨Z591,(R Z1655 u94 94),(R u56 Z2767 56),Z4021⟩,⟨Z777,Z1957,(R u121 Z3132 121),Z4145⟩⟩,⟨⟨Z293,Z1089,(R u37 Z2281 37),Z3632⟩,⟨Z461,(R (R (R u27 (R Z1362 u25 25) 27) u28 28) u155 155),Z2420,Z3935⟩,⟨(R (R Z646 u69 69) u93 93),(R Z1735 u50 50),(R u56 Z2815 56),Z4071⟩,⟨Z801,Z2029,(R (R Z3207 u94 94) u122 122),Z801⟩⟩⟩,⟨⟨⟨Z35,(R u65 Z854 65),(R u121 Z2109 121),Z3306⟩,⟨(R u7 Z340 7),(R u7 Z1148 7),Z2341,Z3750⟩,⟨Z493,(R u27 Z1559 27),Z2486,Z3962⟩,⟨(R u7 Z716 7),(R u37 Z1885 37),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4101⟩⟩,⟨⟨(R u65 Z71 65),(R u114 Z910 114),(R Z2164 u122 122),Z3382⟩,⟨(R u1 Z396 1),(R u20 Z1194 20),Z2365,Z3866⟩,⟨Z557,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u37 Z2710 37),Z4004⟩,⟨Z762,(R u37 Z1910 37),(R u121 Z3037 121),(R Z4127 u124 124)⟩⟩,⟨⟨(R u20 Z160 20),(R u29 Z1025 29),Z2221,Z3469⟩,⟨Z446,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),Z2385,(R Z3916 u100 100)⟩,⟨Z596,Z1659,(R Z2778 u50 50),Z4025⟩,⟨Z781,(R u37 (R u7 Z1973 7) 37),(R u121 Z3143 121),Z4152⟩⟩,⟨⟨(R u7 Z304 7),Z1112,(R u101 Z2304 101),Z3644⟩,⟨Z470,(R (R (R u27 Z1366 27) u28 28) u155 155),Z2432,Z3939⟩,⟨Z656,(R u114 Z1757 114),Z2847,Z4078⟩,⟨Z806,Z2052,Z3231,Z806⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
