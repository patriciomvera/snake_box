import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080242740) (lf 57349) (lf 57349)) (lf 88858040197222780681601030) (lf 1794253) (lf 69826438324327)) (node (node (lf 253969) (lf 126458870415456) (lf 253969) (lf 253969)) (lf 4362477585) (lf 414379549934632980) (lf 2023607)) (node (lf 10671546515) (lf 16845889691) (lf 6510321741) (lf 3227925)) (node (lf 53330676293649) (lf 811075) (lf 468429893160960036) (lf 1105987))) (node (node (node (lf 872488965) (lf 126456051843126) (lf 872488965) (lf 872488965)) (lf 3837138962656239321096) (lf 3984911095072614285324) (lf 16040960177)) (node (lf 1695919) (lf 1499315) (lf 1108004269683425430) (lf 8188035132)) (node (lf 972878685320454294) (lf 69823350956063) (lf 12913153249393756454942) (lf 3309867)) (node (lf 106113677861009) (lf 117111747322053) (lf 4353900032388126785574) (lf 17046757502))) (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 7315365925) (lf 1712335) (lf 974931)) (node (lf 14026940553) (lf 12148162724) (lf 14564368537) (lf 9445881521099734106302)) (node (lf 990879889489084556) (lf 12819292319) (lf 436900847076180048) (lf 3260747)) (node (lf 12013854883) (lf 8486430125394151096454) (lf 57731273269289) (lf 1277992))) (node (node (node (lf 79791760533807327459983364) (lf 139651399532616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702699) (lf 14027399313) (lf 1859795)) (node (lf 46732801122309) (lf 7010591510958326464662) (lf 14967087323) (lf 3285391)) (node (lf 10805829783) (lf 106115691389089) (lf 1859683) (lf 3187075)) (node (lf 3557072901) (lf 128107132035269) (lf 16846266603) (lf 12885426216)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 1794243) (lf 16040943847)) (node (node (lf 385031) (lf 139653412798566) (lf 385031) (lf 385031)) (lf 105564995960976) (lf 121510330785989) (lf 1007707)) (node (lf 1253401) (lf 137451705548954) (lf 123709890977949) (lf 3277079)) (node (lf 88521357631641) (lf 1859779) (lf 128108474179749) (lf 1695751))) (node (node (node (lf 1409392645) (lf 109964048269376) (lf 1409392645) (lf 1409392645)) (lf 1400875) (lf 14027432077) (lf 15906709681)) (node (lf 2214731785) (lf 1466515) (lf 53332287332425) (lf 69827243532351)) (node (lf 155033153003538) (lf 11732696719620923834398) (lf 123710025195679) (lf 3277119)) (node (lf 8265006124671624773776) (lf 117111478853765) (lf 9076870068535266394310) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 15301640259) (lf 1237127) (lf 1237127)) (lf 486415150853947404) (lf 1712209) (lf 1007667)) (node (lf 7674638256168252833928) (lf 34638307680279) (lf 123709622493385) (lf 9408965512754617893054)) (node (lf 120957017759884) (lf 140200551833775) (lf 123710025212121) (lf 3211601)) (node (lf 2751766563) (lf 57729259970569) (lf 7047028777) (lf 1278019))) (node (node (node (lf 110511187435657) (lf 15034081376) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 5704933395) (lf 2023543)) (node (lf 10182981059645284720644) (lf 9076653869361651826838) (lf 14967070931) (lf 3211529)) (node (lf 12819095707) (lf 141300197695649) (lf 7181492323) (lf 1277959)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 9224444023324234498218) (lf 647208)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 1035923583015338118) (lf 1679437) (lf 16040911023)) (node (lf 9961593105864873607174) (lf 3557187603) (lf 120960574963908) (lf 2089211)) (node (lf 18143619751945) (lf 4362575925) (lf 123709890863261) (lf 3211553)) (node (lf 123705863954585) (lf 55531042054213) (lf 1044961022799544484) (lf 14228185172))) (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 15771984035) (lf 15906611405) (lf 1153052362330144976)) (node (lf 5436088337) (lf 32988906012708) (lf 48933972287513) (lf 572024230804963390)) (node (lf 10537361555) (lf 12953575583) (lf 17114587355) (lf 3195205)) (node (lf 2886000675) (lf 8412670172896167502018) (lf 9076870068535266164902) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 17046683715) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 12396576851988690042896) (lf 549504032302579762)) (node (lf 10403111059) (lf 531458844581576742) (lf 1008925627771322520) (lf 17248821441)) (node (lf 6375612447) (lf 35738356260913) (lf 123709890961617) (lf 3277151)) (node (lf 6778298403) (lf 3837319128084159971336) (lf 15638241481) (lf 1695900))) (node (node (node (lf 1155085) (lf 15436734566) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 1794259) (lf 8523800679)) (node (lf 10256524826167014998022) (lf 106115288719513) (lf 16846119067) (lf 3326221)) (node (lf 14966841503) (lf 1153027620231119008) (lf 15369789603) (lf 12080021511)) (node (lf 125355399856260) (lf 8560262142083443753096) (lf 893035) (lf 15301640232)))) (node (node (node (node (lf 1597587) (lf 13893025846) (lf 1597587) (lf 1597587)) (lf 57727649128487) (lf 6241755205) (lf 9372022478413690945710)) (node (lf 1695889) (lf 12282405043) (lf 14967005383) (lf 8255283261)) (node (lf 396334361072533512) (lf 35738356211759) (lf 1008927826794610844) (lf 3309863)) (node (lf 123705863938201) (lf 55531042021381) (lf 61029942616103) (lf 15301927012))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (lf 4094042149) (lf 663631) (lf 1153052362061512880)) (node (lf 11879456909) (lf 101716973740197) (lf 6510288921) (lf 140204578824415)) (node (lf 14698111123) (lf 140200686117047) (lf 53332690051153) (lf 3342663)) (node (lf 11208532131) (lf 1630279) (lf 57731273498697) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (lf 7449468971) (lf 15101206733) (lf 2023603)) (node (lf 46732801122323) (lf 101717107957927) (lf 8255152219) (lf 3195139)) (node (lf 6375596055) (lf 35738289143840) (lf 9445746397716005191840) (lf 3285391)) (node (lf 6778331173) (lf 110514274869385) (lf 7315742763) (lf 15436316774))) (node (node (node (lf 112710479093893) (lf 125358553464916) (lf 112710479093893) (lf 112710479093893)) (lf 4362477615) (lf 46734814781461) (lf 2089207)) (node (lf 10268893331) (lf 105565532897432) (lf 6510321755) (lf 3260687)) (node (lf 53330676293663) (lf 1597507) (lf 1876069) (lf 12885426183)) (node (lf 56627600613411) (lf 876623) (lf 15906726117) (lf 105565196386356))))) (node (node (node (node (node (lf 286725) (lf 13893009460) (lf 286725) (lf 286725)) (lf 88859811120685952419553286) (lf 1925325) (lf 69826438291503)) (node (node (lf 385041) (lf 139653010145376) (lf 385041) (lf 385041)) (lf 35737416572945) (lf 396363501956268052) (lf 2056315)) (node (lf 12282159251) (lf 104465551409306) (lf 6241820749) (lf 3277077)) (node (lf 10625612834976808763408) (lf 1614019) (lf 486444291670442020) (lf 1597575))) (node (node (node (lf 1409359877) (lf 139650191573046) (lf 1409359877) (lf 1409359877)) (lf 468396903785332744) (lf 14027432133) (lf 16040927441)) (node (lf 927837191354318982) (lf 12282388643) (lf 1108007568620961942) (lf 67077457805372)) (node (lf 972878684850667656) (lf 69823216672815) (lf 12913288357382577569822) (lf 3326251)) (node (lf 123705863905425) (lf 125907840344261) (lf 4353927054535982366758) (lf 10470227992))) (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 7315169293) (lf 1695943) (lf 974899)) (node (lf 11879587985) (lf 12349513892) (lf 15101272265) (lf 9445881521099733975230)) (node (lf 120957017759898) (lf 17114325175) (lf 436900847076180000) (lf 3293515)) (node (lf 15235113123) (lf 1646665) (lf 7047258185) (lf 12080873524))) (node (node (node (lf 84122371432581) (lf 14227767375) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 15101206673) (lf 1859763)) (node (lf 10182836929063844724740) (lf 9076653869361651925158) (lf 14832853203) (lf 3326211)) (node (lf 12819112095) (lf 141300197744825) (lf 6913040483) (lf 3219847)) (node (lf 6778429477) (lf 128107668906181) (lf 15906726059) (lf 548904)))) (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 1925315) (lf 17114718443)) (node (lf 385055) (lf 1466419) (lf 990910679573217476) (lf 8523833435)) (node (lf 18143619768341) (lf 137450900242586) (lf 121510733455517) (lf 3326231)) (node (lf 106113677910173) (lf 1613893) (lf 130307497435301) (lf 1105999))) (node (node (node (lf 2483134469) (lf 12885549120) (lf 2483134469) (lf 2483134469)) (lf 1342130966160039970) (lf 14832738501) (lf 17248919761)) (node (lf 3288473609) (lf 1482805) (lf 6510288981) (lf 69826438225983)) (node (lf 155037179559963) (lf 11732696719070564040734) (lf 17114603743) (lf 3309887)) (node (lf 8265006124671624741008) (lf 125907571875973) (lf 9076870068535266394278) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 15302418532) (lf 1368199) (lf 1368199)) (lf 486421748326416396) (lf 53331750395977) (lf 811091)) (node (lf 1204243) (lf 30239992635415) (lf 123709622493337) (lf 17249067233)) (node (lf 1302559) (lf 140200551833759) (lf 123710025212113) (lf 3342673)) (node (lf 29139809902627) (lf 3837319128084159971396) (lf 15638257893) (lf 1597596))) (node (node (node (lf 684626317392527492) (lf 15301640271) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819226795) (lf 1745107) (lf 1040503)) (node (lf 1237015) (lf 9076653868811560468630) (lf 16846151899) (lf 3227913)) (node (lf 14966579355) (lf 141300197630113) (lf 6913024035) (lf 1278087)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 1941613) (lf 1695784)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 5436448837) (lf 17114718383)) (node (lf 1187975) (lf 3691405347) (lf 120960776315076) (lf 2056427)) (node (lf 396334361072549908) (lf 532541) (lf 121510330736797) (lf 3326241)) (node (lf 123708011454623) (lf 46734143692805) (lf 1062975421309026468) (lf 15033171975))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 128654538793122) (lf 14832738445) (lf 1153052362330144944)) (node (lf 5436219409) (lf 32988906012692) (lf 5973385241) (lf 572024230268092478)) (node (lf 120407060603027) (lf 17114341567) (lf 17114587295) (lf 3227973)) (node (lf 3422871587) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 10201194520))) (node (node (node (lf 40133852209157) (lf 17047249022) (lf 40133852209157) (lf 40133852209157)) (lf 4228259887) (lf 12396644407632502292496) (lf 2056439)) (node (lf 945853788618670227) (lf 531458844581576726) (lf 1794139) (lf 141304291655872)) (node (lf 2080595991) (lf 35738356260897) (lf 141302345474257) (lf 3318163)) (node (lf 55528894275619) (lf 3837319128084159954952) (lf 128108541542600) (lf 14228357204))) (node (node (node (lf 1207006482650996740) (lf 17046683727) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 16040583343) (lf 1728659) (lf 8523800631)) (node (lf 10256632915856673923078) (lf 106115288703129) (lf 9224371956933029675162) (lf 3162383)) (node (lf 1318945) (lf 1153027620231053472) (lf 15772475619) (lf 12080701492)) (node (lf 125356406513796) (lf 647245) (lf 7315693645) (lf 15435874344)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 57727112241161) (lf 7315497029) (lf 16040960233)) (node (lf 1302663) (lf 1482931) (lf 1108007568621060294) (lf 7315628093)) (node (lf 119309428007063) (lf 35738356211743) (lf 1826911) (lf 3326247)) (node (lf 106113677893777) (lf 97926090784102505085681668) (lf 61029808136231) (lf 15435874311))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 7315267621) (lf 647239) (lf 1153051262549885104)) (node (lf 14026940557) (lf 101167217918116) (lf 5973286937) (lf 140204578693311)) (node (lf 981871590655615122) (lf 140200686117039) (lf 53332690051105) (lf 3162443)) (node (lf 11476967587) (lf 12027628456416746422278) (lf 57731273498665) (lf 125354526933016))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 123709085556881) (lf 2056419)) (node (lf 29138736029701) (lf 105015777091735) (lf 6376087635) (lf 3227907)) (node (lf 6375858207) (lf 35738289045536) (lf 9445746397716005126304) (lf 3309935)) (node (lf 29139809902597) (lf 114912455614601) (lf 4501501009324950700074) (lf 17046929534))) (node (node (node (lf 112159850864772) (lf 126458065109076) (lf 112159850864772) (lf 112159850864772)) (lf 35737416622121) (lf 51133264076821) (lf 17114783927)) (node (lf 100615985504407) (lf 105565532881048) (lf 6241869909) (lf 3293455)) (node (lf 35736342700049) (lf 565315) (lf 59930162274341) (lf 12886007872)) (node (lf 30239724216359) (lf 12175328519692063703106) (lf 15906676941) (lf 12080144436))))) (node (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (lf 88859811120685952352403462) (lf 1794255) (lf 13503516619794991923246)) (node (node (lf 647185) (lf 126459138850916) (lf 647185) (lf 647185)) (lf 12953460911) (lf 414379549934518292) (lf 1040507)) (node (lf 12282224791) (lf 137451705614506) (lf 12839366271999406669900) (lf 3211543)) (node (lf 10625756950164884619280) (lf 1630403) (lf 486445941139210276) (lf 13422362631))) (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (lf 468400752277372936) (lf 14832771277) (lf 16040927409)) (node (lf 1187857) (lf 12282388627) (lf 1108007568218308758) (lf 7248511036)) (node (lf 7969822190145161576584) (lf 69823216672799) (lf 15101321435) (lf 3277107)) (node (lf 123708011454617) (lf 112713432342661) (lf 128108608413863) (lf 10200875032))) (node (node (node (lf 581639) (lf 15033172035) (lf 581639) (lf 581639)) (lf 270242368740163596) (lf 1827023) (lf 1007715)) (node (lf 14027071633) (lf 1499191) (lf 15101272217) (lf 9445881521099197104318)) (node (lf 990879889489084556) (lf 17114325167) (lf 436900846807679008) (lf 3342667)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 7047258153) (lf 12215091254))) (node (node (node (lf 110510650499205) (lf 14228774996) (lf 110510650499205) (lf 110510650499205)) (lf 12819243183) (lf 1728595) (lf 1728691)) (node (lf 10182981044251920580612) (lf 9076653869361651925142) (lf 16846135515) (lf 3350935)) (node (lf 14966595743) (lf 106115288670369) (lf 7181475939) (lf 10200743943)) (node (lf 6778298373) (lf 128107668971721) (lf 16040943787) (lf 1597480)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 1925339) (lf 16040943791)) (node (lf 647199) (lf 3691421747) (lf 120960776315090) (lf 17114816747)) (node (lf 13745439023113) (lf 1126004372394033306) (lf 123709890928845) (lf 3277083)) (node (lf 123705863954589) (lf 46734412161093) (lf 1062977070778040516) (lf 1695879))) (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 11745452195) (lf 15906480325) (lf 17248919729)) (node (lf 5435957257) (lf 29140480991253) (lf 53332287332377) (lf 572024230805094494)) (node (lf 10671595675) (lf 12953575607) (lf 15101321375) (lf 3350935)) (node (lf 1335331) (lf 125908377247941) (lf 8781695141208057757862) (lf 10201096216))) (node (node (node (lf 1630343) (lf 15435874371) (lf 1630343) (lf 1630343)) (lf 486421748326367244) (lf 53331750395921) (lf 811059)) (node (lf 1543675923) (lf 34638307581975) (lf 119311307448473) (lf 17249067201)) (node (lf 2214846487) (lf 9371810785588483047582) (lf 123710025212065) (lf 3277149)) (node (lf 55528088969251) (lf 3246987285079943315464) (lf 128108608659657) (lf 13423050824))) (node (node (node (lf 900799099506311300) (lf 15302516836) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040452267) (lf 14698586323) (lf 974951)) (node (lf 30238247673875) (lf 106115288719541) (lf 14967070875) (lf 3178765)) (node (lf 12819095703) (lf 869299194036617376) (lf 15504023779) (lf 327687)) (node (lf 98967120789636) (lf 8560262138234951729288) (lf 7315742821) (lf 14227767336)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (lf 57727112241189) (lf 6241787981) (lf 140203773485287)) (node (lf 1302673) (lf 3691405331) (lf 14967054547) (lf 2056411)) (node (lf 396330512580509704) (lf 499765) (lf 1008927827197329612) (lf 3211559)) (node (lf 88521223381137) (lf 55530236715013) (lf 1062977070777794724) (lf 15033491552))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 7315267627) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (lf 2951695242168969035784) (lf 29140413874196) (lf 6510288969) (lf 572022031244836926)) (node (lf 14698127515) (lf 106115691372719) (lf 9371954918371161129118) (lf 3211591)) (node (lf 6644097059) (lf 8412634141899923931268) (lf 1908841) (lf 13892780056))) (node (node (node (lf 40134925950981) (lf 13422420040) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 14027432137) (lf 2023651)) (node (lf 29138736029715) (lf 531454995955236886) (lf 6376104027) (lf 3162371)) (node (lf 6375596059) (lf 35738356162593) (lf 9445746397716005191888) (lf 3342687)) (node (lf 3557105701) (lf 114912455614661) (lf 1925227) (lf 15033663584))) (node (node (node (lf 86321394720901) (lf 17047347326) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 14698569875) (lf 7986798647)) (node (lf 10256632915856606773254) (lf 105565532897460) (lf 1810525) (lf 3211535)) (node (lf 35736342749209) (lf 9445602264933327044768) (lf 15504007331) (lf 12214255623)) (node (lf 1368103) (lf 630851) (lf 893029) (lf 17046683688)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 216195324652584968) (lf 7315628109) (lf 17248936173)) (node (lf 1433735) (lf 12148170915) (lf 999917878626533526) (lf 8188166236)) (node (lf 828750302635278472) (lf 69823350956087) (lf 69825498701915) (lf 3195179)) (node (lf 123705863938193) (lf 97926681079912863791333380) (lf 4353927054535982596166) (lf 15436144742))) (node (node (node (lf 1105927) (lf 1695811) (lf 1105927) (lf 1105927)) (lf 4094042125) (lf 778319) (lf 1007735)) (node (lf 10805715081) (lf 12349513906) (lf 15101272277) (lf 140203773386943)) (node (lf 121506840682651) (lf 140200686117023) (lf 53332555800609) (lf 3195211)) (node (lf 15235063971) (lf 12027736546106338197510) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 40134926082057) (lf 125357748158536) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 15101206729) (lf 2056403)) (node (lf 46730922074117) (lf 135802505339063) (lf 8255168603) (lf 3252619)) (node (lf 3468267126628559306774) (lf 35738154827808) (lf 9445746397715736690848) (lf 3342703)) (node (lf 55528894308389) (lf 128107668906183) (lf 16040960235) (lf 12080021544))) (node (node (node (lf 112160656171140) (lf 139652204838996) (lf 112160656171140) (lf 112160656171140)) (lf 4362477609) (lf 51132995510293) (lf 2023655)) (node (lf 10671562903) (lf 12819259547) (lf 53332555767885) (lf 3326223)) (node (lf 53328528744465) (lf 581699) (lf 486445941139456068) (lf 548871)) (node (lf 56628003282983) (lf 1695949) (lf 130307833233612) (lf 13087703092))))) (node (node (node (node (node (lf 548899) (lf 123157382692916) (lf 548899) (lf 548899)) (lf 100617059360931) (lf 1925327) (lf 13503584176538449985582)) (node (node (lf 253959) (lf 139653278580836) (lf 253959) (lf 253959)) (lf 12953460881) (lf 119311307530437) (lf 1007723)) (node (lf 6715326495144419672198) (lf 137451705614490) (lf 123709890978005) (lf 3227927)) (node (lf 10625756967207516225552) (lf 1728707) (lf 130307766132901) (lf 13422878792))) (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 468400752277356552) (lf 15906513101) (lf 17248919785)) (node (lf 2214731789) (lf 1466531) (lf 1777753) (lf 2089087)) (node (lf 1269787) (lf 11732417495893667069982) (lf 140202833862875) (lf 3211583)) (node (lf 123708011454609) (lf 125908377215173) (lf 131407143297191) (lf 98966247473176))) (node (node (node (lf 1122439) (lf 15033983072) (lf 1122439) (lf 1122439)) (lf 486421748326416420) (lf 1958095) (lf 1007699)) (node (lf 14027202705) (lf 34638307680295) (lf 14564270233) (lf 9445881518900173848766)) (node (lf 120956816408716) (lf 17114325151) (lf 436899747296051232) (lf 3178833)) (node (lf 1351717) (lf 40136939708425) (lf 57731139051561) (lf 12886179904))) (node (node (node (lf 110511187370117) (lf 15033172047) (lf 110511187370117) (lf 110511187370117)) (lf 16040468655) (lf 6107603027) (lf 1126035161941164210)) (node (lf 10182981059645083369476) (lf 9076626847213796245654) (lf 14832853147) (lf 3178761)) (node (lf 10671579287) (lf 141300197695665) (lf 6778806307) (lf 10201653272)) (node (lf 55528894275589) (lf 8560262142083443769540) (lf 15772442795) (lf 13422362664)))) (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 819750800901554310) (lf 1053962173398220994) (lf 17114718439)) (node (lf 647215) (lf 3557187619) (lf 118761551708356) (lf 17114816731)) (node (lf 18143619768329) (lf 4362575925) (lf 123709890928797) (lf 3178785)) (node (lf 106113677910169) (lf 55530505183301) (lf 1062977070778040484) (lf 14227767303))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 15772016811) (lf 13758931085) (lf 15638077617)) (node (lf 3288604689) (lf 33538661720085) (lf 5973385289) (lf 572024230805094462)) (node (lf 120407194837147) (lf 12953575599) (lf 140202833862815) (lf 3178821)) (node (lf 2617548835) (lf 125908377182341) (lf 9076843046387410583718) (lf 13087473688))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 53331750363153) (lf 679987)) (node (lf 3025491222364862709779) (lf 279253416822489110) (lf 123709622395033) (lf 141304358772929)) (node (lf 4228128799) (lf 1581121) (lf 141302345490593) (lf 3211615)) (node (lf 3557072931) (lf 3837319124235667931144) (lf 15638257865) (lf 1278031))) (node (node (node (lf 900803497552822404) (lf 15435874383) (lf 900803497552822404) (lf 900803497552822404)) (lf 12819226791) (lf 14295916691) (lf 974903)) (node (lf 30238650343447) (lf 101717107974297) (lf 14698569883) (lf 3195149)) (node (lf 14966579351) (lf 1153027620231119024) (lf 15772459235) (lf 1105960)) (node (lf 125356406513826) (lf 8560262142083443769480) (lf 7315742821) (lf 15033172008)))) (node (node (node (node (lf 1335443) (lf 12214460470) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 7315529805) (lf 140203773452463)) (node (lf 1433745) (lf 11289650596080848748562) (lf 14967054535) (lf 8255283293)) (node (lf 396334361072549896) (lf 1564735) (lf 1008927827197329564) (lf 3227943)) (node (lf 106113677893785) (lf 55531042086981) (lf 1892455) (lf 15301640199))) (node (node (node (lf 11074117765) (lf 139650862661696) (lf 11074117765) (lf 11074117765)) (lf 4093992997) (lf 1695823) (lf 1153052362329948336)) (node (lf 10805715085) (lf 32988905898004) (lf 53332287234073) (lf 141304358985951)) (node (lf 10671579283) (lf 106115691372703) (lf 1843297) (lf 3227975)) (node (lf 3615787041520735256611) (lf 8412670172895966150788) (lf 7047274597) (lf 116558433779736))) (node (node (node (lf 22541666230281) (lf 13893173320) (lf 22541666230281) (lf 22541666230281)) (lf 4228243499) (lf 114912724066449) (lf 2023635)) (node (lf 46730922074131) (lf 531458844581478422) (lf 6241869907) (lf 3187075)) (node (lf 4228112407) (lf 35738289143856) (lf 8302034753247350751392) (lf 3211631)) (node (lf 2751766533) (lf 128106595147973) (lf 7449976939) (lf 15302099044))) (node (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 3288719401) (lf 1744981) (lf 17114783975)) (node (lf 100615582834835) (lf 101717040857240) (lf 53332555817045) (lf 3244303)) (node (lf 53328528793625) (lf 1153027619828400288) (lf 15772442787) (lf 12214919222)) (node (lf 30239321546787) (lf 745551) (lf 893005) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 468400752277372964) (lf 7315496973) (lf 16040960209)) (node (lf 1433759) (lf 12148170899) (lf 1108007568621060246) (lf 8188166204)) (node (lf 972865490711134344) (lf 69823350956079) (lf 69825498701855) (lf 3244331)) (node (lf 123708011454621) (lf 97926681115943859833552900) (lf 4353927054535982596134) (lf 17046683655))) (node (node (node (lf 73735) (lf 1597519) (lf 73735) (lf 73735)) (lf 7315365937) (lf 909391) (lf 974947)) (node (lf 11879456905) (lf 101167217918116) (lf 14564368585) (lf 9445881521099734106334)) (node (lf 87971467575436) (lf 12819292335) (lf 53332555735073) (lf 3244363)) (node (lf 11476983971) (lf 15503794375) (lf 7047274537) (lf 139648178307096))) (node (node (node (lf 79790579942186610048679940) (lf 126457259802696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 123709085524113) (lf 2056371)) (node (lf 46732801155093) (lf 105015642742935) (lf 4501428942933745877018) (lf 3260675)) (node (lf 10805829787) (lf 106115691389105) (lf 9445746396616225063072) (lf 3252619)) (node (lf 55528088969221) (lf 128106595147913) (lf 15906726115) (lf 12214255656))) (node (node (node (lf 139271) (lf 125359358771296) (lf 139271) (lf 139271)) (lf 3288670225) (lf 414379549934633028) (lf 16577781943)) (node (lf 12282175639) (lf 12819194011) (lf 6510321749) (lf 3178773)) (node (lf 53330676293657) (lf 680003) (lf 486445941139456036) (lf 1597447)) (node (lf 56628540153895) (lf 1679555) (lf 1957999) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb42445c3a70915 0x22360ff859f0c9a 0x8cc205c40b0039 0x634051488f8376) (w 0x1a3c2074891833a 0x13d424848938d1a 0x225e1a380a2912b 0x226600486e50dc5)) (q (w 0x1cfa44dc5eb0d3d 0x241fd86db0ebe 0xaca44fc397113b 0x11c425248a1851a) (w 0x2436e86da9147 0x1b643b186f48db7 0x7c236ec0090122 0x15fa452c00d002e))) (q (q (w 0x22a62b188a783b2 0x156a455c4750ccd 0x5fc1ac48ad88c6 0x22c60ee82b0915f) (w 0x18ea446c6751119 0x7fc16848b384ea 0x22de2f586a2916b 0x22e60c981a70145)) (q (w 0x22ee18a81e30561 0x1bf245ec1d50561 0x1ce4372c0910dca 0x22fe2fa869e8dfb) (w 0x1a92460c4f50d39 0x23162f588c389ea 0x19d42cf864d05a9 0x23262df885e918f)))) (q (q (q (w 0x1232465c29b0575 0x11ac24d48cd88de 0x1444284840e919f 0x234e0ff859e91a3) (w 0x41a46ac51b0d59 0x87a068c16701a2 0xaf246bc1ff0b7e 0x11ac25048d9853e)) (q (w 0x237618e835691b7 0x164246fc50f0919 0x1cf2243c661090e 0xfec470c6f50ec6) (w 0x5ac09d48e38122 0x239e2bb866691cb 0x23a63f081a50fdd 0x34a475c5d11011))) (q (q (w 0x219405148ed88de 0x210c00e48ef8f22 0x1c763b1871c9087 0x123a478c679093d) (w 0x69408f48f38cc2 0x23de236848c91eb 0xc1a47cc29d0575 0x58c05148fb8666)) (q (w 0xba247fc26511fb 0xcc405149018cb2 0x241614682b49207 0x241e19c867b0d81) (w 0x24262b185b70b01 0xc1a485c3a70b21 0x243e172890d8ca6 0x128245fc685117d))))) (q (q (q (q (w 0x1632488c3bf0cfa 0x19e425049138ada 0x9ac051491588d6 0x246619682e4922f) (w 0x246e19d833d0145 0x8aa48ec6610919 0x8ae122824d0bb2 0x93618985f50d49)) (q (w 0x16022ecc34305c9 0x58c48b491f8ac2 0x240a48bc3070616 0x11ac2464903865e) (w 0x248e32e849e9243 0x249629586790d85 0x155a493c023056d 0xd1444b492988ba))) (q (q (w 0x24ae33d82e4912f 0x163a496c73d07f5 0x4c4476492f8ae2 0x24ce1d3858c9263) (w 0x20c249ac6490d41 0x1ac249bc1970332 0x1aca49cc6430c92 0x120a359c6b50c7a)) (q (w 0x12c435ac2b30c9e 0x2b41e5493b81be 0x13b429a493d879e 0x19842d7493f82d6) (w 0x1a7a4a0c3bf1222 0x158c2bf49438d0a 0x3fc1df84a0928b 0x1b5c39d83fa928f)))) (q (q (q (w 0x30c13380a28daf 0xa1c14280a28e77 0x17e42b7858c9293 0x2536189869e9297) (w 0x253e36881a50abd 0x1b1a4a8c0fb0145 0x18e44a4833d0a5e 0x1afa4a9c60f0cee)) (q (w 0x183c33b88930a56 0xe9c2e685909127 0xeb424549558ada 0x1b543b086fe92af) (w 0x28a4acc00901ca 0x1ca24adc1650186 0xcac4aec6f90eb2 0xbcc465495f8122))) (q (q (w 0x13e42f883fa92c3 0x258e350869f083a 0x7ca4b2c3150561 0xc1a0f7c1ef001e) (w 0xada0f9c2a1065a 0x1704111496781be 0x59c09d496983fe 0x4ee333830d08da)) (q (w 0x59e2dd81ff043d 0x25ae2bf86450d3d 0x25b6020804305a9 0x16ba45ac6751169) (w 0x15b433e83bf0b9a 0x25c607f812092df 0x16424b9c6450afd 0x12ec08a49758756)))))) (q (q (q (q (q (w 0x12fc245497780ba 0x1d024bcc65d0742 0x1d34370c3fb0dc2 0x1d360eb82268e83) (w 0x22224bdc0df0905 0x17408c497d8cda 0xb924c0c4b112ff 0xe44242498381fe)) (q (w 0x192c24149858952 0x3fc25049878b02 0x262e2b1857c9313 0x208a39fc73f07f5) (w 0x197c160498d8cde 0x26462e5858e931f 0x16324c9c27d044d 0x122a4cac3a30ba2))) (q (q (w 0x265e32e855f0846 0x2424ccc27d06b9 0x7d411246f58dea 0x267632784809337) (w 0x24124c5c3911315 0x3b436e499f83ba 0xa344b249a181de 0x269632384809347)) (q (w 0x22724d3c4ff0901 0x1a8a4d4c5690ad6 0x199424749ab8c92 0x19842d949ad857e) (w 0x26c634981f2935f 0xb9c172826f11f9 0x26ce22783d091fb 0x26d623584bf0919)))) (q (q (q (w 0xbaa4dbc28d05a9 0xa6c16049b983ea 0x26f63a283fa9377 0x12424dfc311106d) (w 0x238404849c188d6 0x128c238853491c3 0x15d433349c38942 0x183c2d449c58cee)) (q (w 0x1d7c37549c78cee 0x272607681148dd7 0x23861fd814f11c1 0x22399c75f0e65) (w 0xfea36ac7610daa 0x1ac24e5c6890d0e 0x192434e49cd8d0a 0x274649a82b2939f))) (q (q (w 0x8ca4e9c1310285 0x267415949d58bca 0xc544cec4b301be 0x15b44e349d789ea) (w 0x276e075849e93b3 0xaca4eec6850d41 0x100428b49df8c86 0x1b341b845178a32)) (q (w 0xccc23b8517032e 0xbc44d1881c8a2f 0x1ee43f781d50a2e 0x22f228bc9d71062) (w 0x278618a8519926a 0x14524f1c9350561 0x191c23f49e5881a 0xdca4f4c6a113cf))))) (q (q (q (q (w 0x110431c49eb8666 0x17dc4e549ed888e 0x1cb43a289630d4a 0x3640e780090dc6) (w 0xc544e889e301c2 0x27843b687e90fc6 0x163a28bc51709ea 0x1b12371c5f90ade)) (q (w 0x103a362c6c70ca6 0x28a363c4310c16 0xdca3a2c3490696 0x15344b1c52f1292) (w 0x272e36787b50ece 0x272c4f1c6910d85 0x275c3d586cf0672 0xdc24e5c67b0a2e))) (q (q (w 0x1b3c0d282f10672 0x103c28887c693df 0x138441688270c16 0x1a4433d86c30d82) (w 0xd0c28b89cb13de 0xac24e5c5170d96 0x27c60ea89ef851a 0x272c18a87e1101e)) (q (w 0x11c02683ee93e7 0x133c2ae852f1292 0x1e1a4fac1a50d9e 0x1b124fbc76f0b92) (w 0x246c36249f98a5e 0x232646487e693f7 0x27f61c1838507cd 0x23242e485bd0fe5)))) (q (q (q (w 0x1f9446887c09193 0x4d4288840e91a3 0x1f141998691060e 0x22f44d1828b1026) (w 0x27fe18a88d103aa 0x1afa500c4470c16 0x152c4fd4a038cba 0x1fc42fc863108c6)) (q (w 0x22ec3f5876f11a2 0x27ee3678315117a 0xccc318854b0d89 0x27ec32486a30bd6) (w 0x1a8e367831509ea 0xc1c1b9812d1291 0x22f4346828b0666 0x1ddc3ef87c513fe))) (q (q (w 0x27ee36783151032 0x152c29789490c6d 0xccc362454b8d9e 0x23442fc854b13ff) (w 0xc5445e87eb0ede 0x6944fd454b8d9e 0x174c2a5828d0f52 0x224a2a5ca010d46)) (q (w 0xe14221895308b2 0x15b42d589c70096 0x183c33b86cf0b96 0x78c0ea87f08d47) (w 0x23464d582b09127 0x224c4d1881f0bea 0xc5427a854b0d46 0x18ec27086c68a97))))))) (q (q (q (q (q (q (w 0x133c4fa855d0c72 0x1e943f288e90ba2 0x14dc0ea88930fd6 0x1572351c45d0d9e) (w 0x694267833312c6 0xa343d488190eee 0x152c22e86a312ca 0x27cc36789cb13ae)) (q (w 0xcd405145178a2e 0x3ac174454b866e 0x17fc46a42e9862e 0x10ac21283e68d47) (w 0x23a6335897c8d8f 0x138e27184e10935 0x103a4a9c5ff0d5d 0x18e431d84310bba))) (q (q (w 0x25f607b811c92c7 0x1a8434288bd0fe9 0x26ae18a84f5126a 0x25c626382f112e1) (w 0x272e178832d06e1 0x18e24ebc4f513b9 0x145c4d549f38bfe 0x26ae07c849e8a2f)) (q (w 0x11e632584790b01 0x1b0a4fac3170609 0x19e429584c31246 0x28060b9837293f7) (w 0x28162e7860f0c71 0xeda503c31706e5 0x240c1b943b78706 0x258e4fe89629413)))) (q (q (q (w 0xc5c4e687a11205 0x282e14682d093fb 0x139e27284e7060d 0x4fa506c28d1169) (w 0x12cc3dc4a0f825a 0x19ac4c64a118956 0xc2432f8302931b 0xc263ac86f88607)) (q (w 0xca437cc95d0121 0x284e027811e92bb 0x128a50ac6d70e5d 0x128a50bc67d077e) (w 0x1b0224ec49d0cae 0x172c41a44a38c2a 0x1bcc3b0870e9433 0x60e04881831437))) (q (q (w 0x16ca50ec5c30fcd 0x1b2250fc56d0cfa 0x1272510c6910cf2 0x286c0484a238a36) (w 0x1b3430786329437 0xa9c4ea86c0944b 0x4b418183070cb2 0xccc14286cd1292)) (q (w 0x11e423f4a278d22 0x17fc2f586369453 0x28b606f88a09457 0x27aa517c6590609) (w 0x118c31b49eb944e 0x28bc3604a31850e 0x28be34985dd0bc6 0x18da519c0df0225))))) (q (q (q (q (w 0x127251ac4250862 0x19ec1754a3781fe 0x28e6024804b0f42 0x139627284e10d85) (w 0x28ee340810505c9 0x1d5a494c4cf1251 0xfec302873d0ec6 0x28f634983048e7b)) (q (w 0xad251fc5cb0b29 0x1a1434e4a418c9a 0x2916326857e9487 0x23fa523c0df0565) (w 0xe442c248ff8186 0x292e1c883ca9493 0x88a526c4ff0d39 0xe441e74a4f83fe))) (q (q (w 0x294e3428a4c94a3 0x2252ac5eb1499 0x1be419346d98db2 0xa3c0ed86da864f) (w 0x1a4436446f98522 0xc240484a578cf6 0x19f41df85a88613 0x296e4d286a094b3)) (q (w 0x34252ec5630b3d 0x111449f40d18092 0x275613689d4927f 0xf02037c04700dd) (w 0x111c30c43c1870a 0xed61c183b48c33 0x14d21d8c3830761 0x12c1074535888a)))) (q (q (q (w 0x8460258210841f 0x1aa083c049020d 0x11c036406b808e 0xece1c183b280db) (w 0x1cea4adc44512b5 0xd0c52b473b888e 0x3c602080f094af 0x3d2079c04101e5)) (q (w 0x10e422940f58082 0xeee02283ba88a7 0x17a1dec0450779 0xfc030405f807e) (w 0xe6e1bd839a80c3 0x14821cfc37b073d 0x10f42914521887a 0x181621f86048a47))) (q (q (w 0x11421cec37b0739 0x10fc30344518872 0x80e02182028c0f 0x812100c0430401) (w 0x16dc4a242058086 0x243e150890e928b 0x265a4a0c67d1281 0x16ec45449978a1a)) (q (w 0x26a61c089a89153 0x268239ec43f0e79 0x27b44b149a18082 0x2636f800892c7) (w 0x24236fc6f70121 0x1bec04846f38de6 0xa5e39282968123 0x1bca1fdc74307f5)))))) (q (q (q (q (q (w 0x1d8c37746f38ec2 0x1bde3b187308ddf 0x24b236cc7630db1 0x1d7c39b46fb8ec6) (w 0x1c063af87008e4b 0x1c5a383c75f0e0d 0x1d6400447178ebe 0x2463a980908013)) (q (w 0x1bc21fdc75307f5 0x1cb438546f18e5a 0x1c4e39687128e17 0x1c8a38dc72d0e35) (w 0xe2400e47238e5a 0xe0e1c1801c8713 0x721ffc3ff0039 0xde400e4387870e))) (q (q (w 0xe161c2801c86f3 0x72204c4090039 0x20fc00e472d8efe 0x1cde41d801c8e63) (w 0x723a1c7e50039 0x212c00e475390a6 0x1d7e3e5801c8eb3 0x723b0c84f0039)) (q (w 0x209c00e47638ffa 0x1f2e409801c8eff 0x723d7c7af0039 0x64207401d908e) (w 0x46008840e8033 0x103a00dc01b081d 0xdf41dd440f8f06 0xef61be83bc8777)))) (q (q (q (w 0xef21ddc43b0775 0x110c1e043bd8876 0xde63c083788783 0x1cb21c2c04d0709) (w 0x1e2c398472d807a 0x103e3c6840e8e63 0x1d0a39bc7870e6d 0x1e843a947438ede)) (q (w 0x1d663cc87588ea7 0x1d823afc76b0ebd 0x1e4442147618f3a 0x1d8e3b987628ed7) (w 0x1f2a3bfc77b0efd 0x1d9c3d747838eee 0x763ca801c8f1b 0x12423c8c6cd13d5))) (q (q (w 0x199415387af8706 0x1f9600c876a8f97 0x16c23fec1390811 0xb4a2d6c5ad0caa) (w 0x199424845b1851a 0x209e32e848e9027 0x240c051812d0605 0x20fe32c890c9077)) (q (w 0xd0c421c6910609 0x1ff418348478542 0x10b424847fd8d2a 0x10bc248484b8862) (w 0xa3c14886da909f 0x4d434a81f290a7 0xaa41538408921b 0x27ae2b78666925b))))) (q (q (q (q (w 0x127424f867d0781 0x12e425a87b094bf 0x1ee425d885a94c3 0x12ec4304a6394c2) (w 0x1a542794a658f7e 0x7425c878c89e7 0x1efc25c888294cf 0x207425c87a894d3)) (q (w 0xccc198853494d7 0x64349830694db 0xaa427385130262 0x21a425c87b494df) (w 0xde439886dc94e3 0x2bc372875494e7 0x1a840a884d50a42 0x1a144e6835906ae))) (q (q (w 0x219c3c986dc8eab 0x19742464a75908a 0x1fa43f186dc94ef 0x21fc2e287ee94f3) (w 0x19dc30a85a894f7 0x29fe0ec822694fb 0x16442c7842d0765 0x10ec37e83bc9503)) (q (w 0x7dc0e482228dfb 0x7ec13b82249507 0xe4c2424a859342 0x2a260fb89a0950f) (w 0x2a22545c51b0a85 0x6c3f24a8983f6 0x6c00c875e8fcb 0x2a3e330849a951b)))) (q (q (q (w 0x2942548c3b90939 0x6c1c34a518b8e 0x127c026847108e6 0x443bf4a93893a) (w 0x1d8a54ac01b0032 0x2a5e00d80190022 0x33a54cc4690901 0x129254dc46901da)) (q (w 0x5f408c49af935e 0x147c4714a9d80ae 0xe444c34a9f8a3a 0x112c54f4aa18b8e) (w 0x38444e4aa3889e 0x1602553c0d9154b 0x9bc1084aa98716 0x41429a849a9557))) (q (q (w 0x4400c8782955b 0x1f52557c8190036 0x200c54b4ab182fe 0x114436b8746952f) (w 0xc7c19086de9567 0x2ab655684a0956b 0x2ade020803f0229 0x21c2546c0111519)) (q (w 0x20b454a4ab98b66 0x7d407582ea952b 0x1f9600887e49577 0x87c2b081f50b55) (w 0x17342c64abd8afe 0x13dc2404abf8746 0x1c5c1024ac188ce 0x2b0e19b8948840b)))))))) (q (q (q (q (q (q (q (w 0x4400d80190e85 0xe043284ac58fd6 0x10f43564ac786fe 0x286c0c34ac9887e) (w 0x53c0a886b0830f 0x13dc28e84de9597 0x1d3c29044df88ce 0xdfc1bd84828a43)) (q (w 0x120420c84828e9f 0x10f42a24acd8df6 0xe243334acf8872 0x14408c4ad1870e) (w 0xb0c14c82f895a7 0xbb415e4ad58582 0xfc08b4ad78532 0x15ac2d04ad98082))) (q (q (w 0x2b7627b854295b7 0x89256fc05d0445 0x26e2570c21f004a 0x2b9610f8ae3862e) (w 0xaea573c1570225 0x15fa574c29905da 0x214c39f4aeb839a 0xc9419186f495db)) (q (w 0x2bc633787f695df 0xdca579c17f06b9 0x11642ad4af584ea 0x2be613f822695ef) (w 0x8923f2c8650fc9 0xce417149b99372 0x2bee33d829905da 0x14ac45687450d89)))) (q (q (q (w 0x2bfe2e883b295fb 0xb4a580c17b0dbd 0x87a581c2d11512 0x1d32582c1c903ee) (w 0x2c1436d874d80a2 0xddc5618370960f 0x11c43334ac385da 0x21243cb88e29613)) (q (w 0x1d3c4714b0b90d6 0x17342c74b0d956e 0x159c5754b0f8ada 0x1214028839c95d7) (w 0x1dd2242c9810232 0x2854242498192da 0x11fa242c74f1582 0x1e0a50ac37f06f6))) (q (q (w 0x4341114b11853e 0x1502589c2d5021b 0xf4258ac439087a 0xce44954b1780ba) (w 0x14163a085049257 0xf3a3a0c4bb10b1 0x3bc08b4b1980ba 0x1b2c4434b1b82ee)) (q (w 0x5ec1ae4b1d90fe 0x238a590c283163f 0x238a591c793108a 0x11fa592c79f10a2) (w 0x2bc08c4b2788ce 0xe640ef89869653 0x15d410585aa9657 0x2cbe2e78b2d8cfe))))) (q (q (q (q (w 0x2cc613d831f06ad 0x238c0ba832106b1 0x9f45794b339662 0x2cde1668224966b) (w 0x238a59cc4ff13b9 0x1b6a59dc7690f92 0x1afa59ec73f0ace 0x1cf259fc60b0d1a)) (q (w 0x95410f4b4184aa 0x13544e64b4384ba 0x5340ac8542968b 0x2d1e28d89cc82b3) (w 0x229a44fcaeb113d 0x1745414b498aca 0x26f43978899073a 0x2c845994b4b8dae))) (q (q (w 0x2bf63658afc9667 0x216a5a6c4ff0d41 0x130c2af4b4f877e 0x2d46441886108ba) (w 0x1ab2591c8671645 0x1a8c3184b538bfe 0x1ec0a44b558cd6 0x2d66217814896af)) (q (w 0x17dc2f884fb1379 0x12b44d34b5b8dca 0x40c239891096bb 0x2d8627d86a096bf) (w 0x2d8e2be864b08fd 0x229a5b2c271041d 0x19cc3584b678bea 0x2dae3428b69863a)))) (q (q (q (w 0x16425b6c52b119d 0x1b625b7c3a711e6 0xe0a5b8c293052a 0x7125b9c2a3054a) (w 0x3fc46d4b758462 0xbbc1734b778d02 0x17bc5a44b798532 0xb9410689509693)) (q (w 0x2546178854b05c6 0x83a5bdc6490d5d 0x11741f84b7d8382 0x29040ee858096ff) (w 0xa8448c4a4183ba 0x2e060df82329233 0x2e0e1548131060d 0xeea5c0c2691701))) (q (q (w 0x2e1e36c8b858e6a 0x240ab870901e1 0xd625c4c2d505a2 0x2e3618d8b8b82f2) (w 0xa742c983af0705 0x2e3e1608663053e 0x12325c8c05d07a5 0x37c5204b938cca)) (q (w 0x2e560bf835a9483 0x2a9a5cbc03b0765 0x1862553c4f709fa 0x99e31d863104ce) (w 0x1ab25ccc3a9091d 0xd40914b9b8d16 0x15cc3334b9d891e 0x2e86075849c973f)))))) (q (q (q (q (q (w 0x1ca5d1c46b0915 0x1632376c6f30dda 0x5c451d4b97972e 0x127425089c30cca) (w 0x2e9e0e382c0974b 0xa8c33f820b05d5 0x2eae18983569753 0x195633086551311)) (q (w 0x1a825d6c6450d39 0x35c07a4baf89ea 0x45a5d8c119022e 0xaca174c35905d2) (w 0x124237cc2b70df2 0xc844714bb38716 0xe9c2494bb5863e 0x29061c88a40976f))) (q (q (w 0xaca5dcca450561 0x1b7c36c885301aa 0x36c4294bbb8dea 0x2efe15b82b1177b) (w 0x15f25e0c4f50919 0x6041ae4bc38c8a 0x6044714bc58506 0xd5c1ae8b8d0632)) (q (w 0x2f2626a873c978f 0x10745e5c4f90e7d 0x1a825e6c6a10d3e 0x2f4627c8bcf8d12) (w 0x2f1a5e9c657091d 0x7d45054bcf979e 0x238a5eac6730b5e 0x2cdc08b4bd78826)))) (q (q (q (w 0x35c06e86d8966f 0x17b40e6889c97b3 0x2f765b886f497b7 0x2f7e25684ff0a85) (w 0x2f043504be182fe 0x2f960b7810697c7 0x1b725f3c4f51765 0x238a5f4c1fb03ee)) (q (w 0x1a9434386890bee 0x17c434f4beb8d42 0x14044de8bed8d0e 0xc6c3728beb09f2) (w 0x5cc08c4beb8632 0x2fc60ff85a297df 0x2fce05680a90a89 0x2fd627c8501178d))) (q (q (w 0x1a9434385f7179d 0x2f3e5f68bf50d42 0x2fd629586cb0d7d 0x1a7a5bbc3bf16ed) (w 0x172c4ec4bc39786 0x2fde21783b293b3 0x15b44b78b6514b1 0x2fee0c580a297f3)) (q (w 0x2ff630485730b55 0x2ffe304857314b1 0x1b6a5fdc19b17f5 0x193445841d383a6) (w 0x2cc0ad86de9803 0x300e12985470a86 0x1b025b6c3bf16d9 0xe6a30bc6170676))))) (q (q (q (q (w 0x2542602c6d50e5e 0x192434f49518cfe 0x78c2fa8965180f 0x185e33b86169813) (w 0x3fc34084c111b5 0x2cf62b28b3c9817 0x3036241864b0af9 0x303e0f18a4512c9)) (q (w 0x17b434f4c118bea 0x269434e4c138d0e 0x126c2628106982b 0xe142958679094a) (w 0x103c00c801b070e 0x12433c88a2982f 0xaf260cc409070a 0x307614f8c1b85e6))) (q (q (w 0x129247cc1e911f1 0x111422386791406 0x19e45844a038886 0x19fc1084b098d1e) (w 0x24041704c1f841e 0x1f463e88a8c85c3 0xe12480c5c71481 0xd41db4a418546)) (q (w 0x2a360078210806b 0x3086151820b05cd 0x308e293868f0d85 0x309606d80530231) (w 0x309e22384450d7d 0x2bbc37a851f0d61 0x184c3604c298ce6 0xdba616c33b1857)))) (q (q (q (w 0x9ac1194c2f865a 0x30ce18988be9863 0x1aba61ac9d50d91 0x30de338831f0c06) (w 0xefc52c86a30935 0x12402582e68d47 0x123421583b485cf 0xcec5fd4c39891e)) (q (w 0x1b0261dc37706de 0x1ab261ec6910686 0x304c5e64c3f8d0a 0x310609881469827) (w 0x151a621c44f0a89 0x1292622c44f0302 0x28a623c4730206 0xf2a51dc54b1476))) (q (q (w 0xf7424f4c498716 0xcbc11943dd894a 0x30c41854c4b8616 0x5c006840d0ffa) (w 0x8ca09cc1390552 0xcbc18587fd8376 0x5c427485349863 0x13fc188899c989b)) (q (w 0x6c00c8752989f 0x79c2c04c5190ea 0x143400d41e7872a 0x15436e4c538a0e) (w 0xe9c2474c5580b6 0x3166011895898af 0x2f7262dc0bd00d9 0x2dfa5eec05700a2))))))) (q (q (q (q (q (q (w 0x446284b7f899e 0x4c43a94c5190ea 0xf0602683c098bb 0x2ffa53ec57314f9) (w 0x1a046234bff8b9e 0x1bf602286fc988f 0x2afa4cac5fb1329 0x1a2c26f4abf8ada)) (q (w 0x2dd61538b7489bf 0x26224c8c56d1321 0x19e45fa49898d02 0x30b63668c2c97eb) (w 0x4e22dcc5b91315 0xaa43e541398d2a 0x262e14a8a9a8f97 0x2fe254dc68916c1))) (q (q (w 0x131c4a34b618b9a 0xb9e17388fc928f 0x2ab247ec76d14f1 0x1f3c59d4a798d02) (w 0x2c964398b24955b 0x2a7a59dc37b1809 0x1cb45394a9f887a 0x2fa60218be894e7)) (q (w 0x2f72551c43d1545 0x2b3c6014bdd807e 0x1a8e33e86a297f3 0x2d2a1a8c35117d5) (w 0x111c2d64b4b86f6 0x15dc5ba4beb8886 0x4e600981388aef 0x251a4c5c0d71315)))) (q (q (q (w 0x133447949478d02 0x2dd649988f3874e 0x51a279c13509e5 0x7fc16a4c03826a) (w 0x29fa602c28d0cea 0x24e445a4a7f8b8e 0x286e50d818498bf 0x318629584c50ab1)) (q (w 0x83a631c2f105c9 0x196c2ba89070c2e 0x185e33b85ad0b52 0x31960ed81cb0db5) (w 0xadc1588bbd1825 0x14043524bbd8622 0x31a61888bbe98cf 0x207a635c5bb16cd))) (q (q (w 0x274a636c887063a 0x11cc4d54c6f8332 0x31c614e82bc9357 0x139a639c4f51485) (w 0x103434a81351896 0x31d61b182bc9897 0x66c03ac0750291 0x28f62f18a3c98ef)) (q (w 0x207452689c11035 0x31ee33c8c2c98f3 0x31e434186851046 0x1e40a4819f17f6) (w 0x28f42f58aaf085a 0x20643bb8c771206 0x31f618a87f70536 0x31fe34a8135060d))))) (q (q (q (q (w 0xa6c63b890318fa 0x1ddc40c83150fee 0x23062f588c098fb 0x2aba640c5171035) (w 0x3204641c5130a16 0x163c2158afe9903 0x14445574aff8b26 0xd3c6404c858a12)) (q (w 0xc1411887829903 0x8bc1814c879706 0x66c6408c899206 0x1ddc40c8bfb027a) (w 0x13d418a89dc9903 0x1ddc40c87911046 0x2e4440a4c819902 0x11242da838b07c2))) (q (q (w 0x238c0e38b4287c3 0xf4c14d841b0582 0x123c1f2881500ba 0x11242a3817d07c2) (w 0x11ac31986370b6a 0x1abc28e851f0bfe 0x1f7c52185eb139a 0xddc17987a914d6)) (q (w 0x1a1440b87751022 0xc5c4c6881d1046 0x4fc01b807a9723 0x322e1af81690586) (w 0x20645c88949050e 0x32043fb84f50eee 0x320c2ea85130a1e 0x321c0f58b8e991b)))) (q (q (q (w 0x17d440f829b0d26 0x1ddc6468a430bd6 0x320c64087f709ea 0xa1c48d4b8f9046) (w 0x2e3a646c37706e2 0x2e3e3bb88190f22 0x2fec0cd813d1911 0x320c3bb8819171e)) (q (w 0xcbc1178304827b 0x207a647c693171f 0x321c52181eb0bea 0x1a4c15e82c106c6) (w 0x2443ad4c918536 0x1b3464888229927 0x1fdc27a8c83027a 0x17d434e413d9902))) (q (q (w 0x13d44dd81eb103e 0x1a14641cc810fee 0xb043318afe9923 0x5f402b811695ff) (w 0x32044dd87f6992b 0x4fc0988782992f 0x145440f843303d2 0x290c3fb84e70bea)) (q (w 0x97c3564c9989ea 0x5f44704c9b8d62 0x3262470c5430d62 0x320464b813d1922) (w 0x2c4614e8b10992f 0x32445888c75192d 0x2ec263acc810fee 0x2a7c39f80ad0e0e)))))) (q (q (q (q (q (w 0x1ea4127851d0a3e 0x65c5fd85470a86 0x17c42fb8c7502e6 0x205c3ba88111486) (w 0x12ac27a87771032 0x2ec640e813d1036 0x31d627a85f51485 0xd8431b826d0605)) (q (w 0x40409f894917f6 0x14540698433084a 0x1e0c625813108e6 0x207c57f82bd03d2) (w 0x17ac6418b1118ea 0x13d43bb88191486 0x2ec409e8c810fee 0x62c4a441018d0a))) (q (q (w 0x2bfe3668c3b191a 0x2ec63bb8819144d 0x1b142708a350a29 0x1b341b98bfb0c26) (w 0x4044118bb10666 0x40609e87771032 0x67c3bb88190f21 0x28c4481413d8202)) (q (w 0x290c2f586af0bfe 0x4f4411898d0d0a 0x1ddc40c8373062e 0x4040cf86d109ea) (w 0x320c03d8a0e827b 0x20643bb8949050e 0x4040cf8511027a 0x27e2507c8230d0a)))) (q (q (q (w 0xa1c6458a0f0c16 0x67c642813d1292 0x1fdc08086d10a22 0x4063bb88191902) (w 0x4f6080812d0285 0x17a440d8c7d1699 0x8bc18286631026 0xe430689030d26)) (q (w 0x1ddc05181010292 0x1a14368881d1032 0x2aba4fcc6cd1046 0x4040a189f9026a) (w 0x1ec09e89491412 0x4040a487771032 0x27e60f489ba827b 0xc542fa87f7103e))) (q (q (w 0x124440d8b4d149a 0x1b44182881d0cba 0x1a141b982a7045a 0x208c4a480a30f06) (w 0x1e44481812d0262 0x10bc0a187771032 0x4f4080814900f2 0xe442578c0c80f3)) (q (w 0x17ac4a1413d8b86 0x1abc33486669413 0x17a440d85ff08d6 0x207c2f584ff0ade) (w 0x1a1445f869f13ba 0x146c18b89cc941f 0xa1c36888ad06e6 0x2ec63c88822946b))))) (q (q (q (q (w 0x283a606c5f51499 0x2abc15e87f7062a 0x4d417f830105fa 0x2aba17ec36d062e) (w 0x4d417f8301141e 0x1a4c64342ff862e 0xbfc180c135155e 0xc545a6881b0f96)) (q (w 0x1a140808c770eee 0x2d0c47142ff903a 0x147428f85010b8a 0x1abc4e68b91103e) (w 0xc5c1b185d503d2 0x4c41808aaf0f06 0x205c3ba8811026a 0x71c3ef898d014a))) (q (q (w 0xbfc3fb8b110582 0x1a1440e828705fa 0x50c0a480770d4e 0x283e03c810118ee) (w 0x206c3578a2b1499 0xc04507831706c6 0xbf417f87f71622 0x1dc63b8287131a)) (q (w 0x50c03c81490176 0x207434286a70202 0xbf44c68a3485fb 0x2ec435380790202) (w 0xc0203cc7771032 0xc544a142fd8f96 0x30b43fb882305ff 0x1a4c51e86590536)))) (q (q (q (w 0x184441043018bd6 0x1f2e2da85b70c72 0x1f7c5b3864518f1 0xaf23e5c3690f96) (w 0x207c3e58a0f8536 0x17ac21684270bf6 0x67c1808aaf0202 0x1e45fd818b1292)) (q (w 0x28ae09a87771032 0x1fdc51ac315117d 0x1f2c57f88231456 0x17ec2168427103e) (w 0x4042f58301155e 0x2fec0c58949033e 0x1e409a87771032 0xeb41d782fc8603))) (q (q (w 0x206c604881f1382 0x20743bb8315169a 0x283c3fb42fd8d0a 0x2bfc41182fd0f97) (w 0x1ddc40c819f0202 0x3d464a4a2b80f2 0x35c28f8a9f0e12 0x137c24288e10dc2)) (q (w 0x19ac2fa85f70be2 0x3d627f8a430d0a 0x2702242c69118f5 0x1ea431b863307c2) (w 0xf0425243e194d6 0x197432989790e13 0x9b43088aaf060a 0x3d440d83e10c1a))))))))) (q (q (q (q (q (q (q (q (w 0xbf43fb829b0fbe 0x205c3ba881114d6 0x93c40e87a902e6 0x65c06881271292) (w 0x4d42428823127e 0x67c3bb881917f6 0x1e451583690316 0x18ca07ac1010602)) (q (w 0x30b2093c639084e 0xe440942fd8d22 0x1a145a6881b028e 0xa6c3c187f7062a) (w 0x1ddc40c89171706 0x206c42583e08603 0x17ac214863687c3 0x1f7c1f08a4d028e))) (q (q (w 0x19743418695155e 0x65c08083690602 0x66c644819f103a 0x2524181822d13aa) (w 0x20fc17e88230316 0x206403c8bfb01ea 0xe403d43018eee 0x302440f89c1075a)) (q (w 0xc545a681471036 0xc043428a0f0fee 0x3d441f82fd1046 0x1ddc0cd8bfb0202) (w 0x1e40cf881d1032 0x4061d7881281eb 0x1e40cd890301e9 0xc0a03cc7771032)))) (q (q (q (w 0xccc42140f5865e 0xcbe06b8a988603 0x12021f0c0dd1655 0x100c4f2448581be) (w 0x210e05b807a8c1b 0x26ca470c143028e 0x18f434f497980b6 0x279627a88d09367)) (q (w 0x28ae1d085130915 0x2ad2535c311101d 0x18fc1684205840a 0x9541104a998c9a) (w 0x171443c422184ba 0xc4459c4aff8fda 0xb5c32182ce9623 0x22140ee880a859f))) (q (q (w 0x21e406f87ba85af 0x20242e287dc9657 0x2ec627f86a49723 0x250c43a4c3b8626) (w 0x31d633084a49897 0x309a4d7c67d135d 0xb044014c798cee 0xa5407682d498f7)) (q (w 0x111422389fe98fb 0x250c18a8c7a93ff 0x156a640c87518f7 0x1a7427a87d1033e) (w 0x101c220844507fa 0x3202641c685080a 0xc5c1ab4c8193fe 0xd36353834c990b))))) (q (q (q (q (w 0x21d2613c67b184d 0xd5c4a183170d8a 0x321e1898445088e 0x322643488af0f69) (w 0x238a645c5eb05fd 0x33416a4c918502 0x326634088ce992f 0x21d264ec3390d89)) (q (w 0x1114223868514ae 0x327e32d830a94af 0x250a650c6cd13fd 0xc4c46e4ca38622) (w 0x31ea653c27d194b 0x200c14d821f038e 0x1a140ff869f062a 0x2b5c4014ca98b7e))) (q (q (w 0x206434f8cab862a 0x31ea654c6851952 0x16a460f86590372 0x32a4438856d17d6) (w 0x1104223863904ea 0x2d5a5f5c4430142 0xb0415e81eb06d2 0x13d440187d10536)) (q (w 0xff434f869d062a 0x2fac2028099080e 0x328443a4beb8d0a 0x2f3c40c4beb97d6) (w 0x1b2c434869f14ae 0x9f441e8789086e 0xc4c4f68c4b0626 0x2645f5882d0512)))) (q (q (q (w 0x17f43f585eb0142 0x32724f6c40707fa 0x200a5f5c445088e 0x71c4dd4c1f95d2) (w 0x27fe4ff88749897 0x31ee20383fd0bf9 0x280c32d82df0b65 0x21c440c86c5184e)) (q (w 0x19ac336866f10ea 0x110c22284470cd2 0x280e13e8c8685bf 0x32024ffc94313fd) (w 0x27fc18a88030536 0x31ec2c38a03105a 0x17ac3f589ed0c4e 0x189e07f89188b0f))) (q (q (w 0x307a4f6c2f10d02 0x17411381c703aa 0x17d443685d110ae 0x2fac43a82751906) (w 0x27b43da85b50da2 0x161c22386d10c6e 0x140457649ff8882 0x278445e8bed09f2)) (q (w 0x20f43c48437062a 0x2b5c40180db1407 0x12fc075885712ee 0x111423588cf094a) (w 0x2fae340882d0886 0x295c27f8cab0d41 0x27fc4348beb10ca 0x27fe41689ed0f6a)))))) (q (q (q (q (q (w 0xc5450180db056d 0x3ac4d74beb83aa 0xb44169887103ea 0x110c2228447116a) (w 0x215c02e87b4983f 0x21b440185d112c2 0x8940e381d903aa 0x309e13a85b5043e)) (q (w 0x19f42d9856116cd 0x172c4368443088e 0x16d40fa81ff10e2 0x278263dc9ff1032) (w 0x13044328c8189fe 0xa3416a80eb093a 0x321e3378443088a 0x200c64ec2f3141d))) (q (q (w 0x20b44ff8819190e 0x88c0168114990f 0xc946148bdd16e2 0xb541678c950646) (w 0x32a641e8789086e 0x20f421b81c91341 0x15c13f8b369957 0xc8c0eb8cab02fa)) (q (w 0x328443a86851952 0x251259bc5b5105a 0x21c44368cab8bea 0x17442b85cf0ba2) (w 0x14dc5388b370446 0x27fc40c85b50cde 0x88a59bcc870f6a 0x20f421b8bdd174e)))) (q (q (q (w 0x32b614580ef0b6a 0x8942e7805d10ad 0x32b4301825510e2 0x1abc60f8a0b1006) (w 0x14dc5388ca9166e 0x21d43428c870f6a 0x27fc40c866f1942 0x29c663d85b5105a)) (q (w 0x172c43881ff184d 0x320c43a4b379032 0x7640b3887118f2 0x206459b886d0bea) (w 0x2ae20b3c2750da2 0x110c22381f503fe 0x59c61386530cb6 0x21a436886371032))) (q (q (w 0x110422389ff14e2 0x59e3f5882d0b0e 0xa6c4ffc2ef0579 0x28404c828894e3) (w 0x7fc1674ab9869e 0x1b4c55c8636966f 0x161c22084470d4e 0x2ae629b8167069e)) (q (w 0x307e27f839113d1 0x162401d83e30769 0xd5a1f1c491091a 0x1b2418b8c2784fa) (w 0x111c1f186570cba 0x31e63f5844507fa 0x238c4ec85f310d9 0x22d40c0827b10e2))))) (q (q (q (q (w 0x110c21b835906ae 0x21c65c6883d0f12 0x21c418b87fd0609 0x1a0c34486870536) (w 0x13d435286a1126a 0x1fac050840718f2 0x206455c88750626 0x60437247fd82ce)) (q (w 0x1ff63fe89ba98f3 0x26f418c82830dc9 0x1a1c20d8871178e 0x27a435289350d12) (w 0x219425584ff169a 0x10dc40c8b8d0ffa 0xc4c3f5883d0f12 0x1ff60b38ab910ea))) (q (q (w 0x1a8427a83e30581 0xa641fe8b4d10ca 0x32221f1c65d14ae 0xf8c364831713fe) (w 0xc4c3fe82990cf6 0x111c29b8ab910ea 0x32121f1c167088a 0x1b2c31b86c504ea)) (q (w 0x161c2208445088e 0x1745d382268ffb 0x132c26487b510ae 0x11141ae81730aae) (w 0xa64434827d0882 0x16d452b86a109ea 0x2ccc4ff87b490e3 0x21c443284fb17da)))) (q (q (q (w 0x1a8420e87fd10ea 0x20f43c484370d3e 0x21c652b829910d2 0x19ac16f86cb10e9) (w 0x21c643887ea85bf 0x4c45c182db01a5 0x59c189887085b7 0x2bc471487187c6)) (q (w 0x95420e84d51596 0x250c4ee83590bae 0xc7446e86b10d5e 0x10dc3fe88750d0a) (w 0x16ca4ffc83d0f12 0xc4c4ff4a8f951e 0x21a416f88711032 0x2ef216fc16707c6))) (q (q (w 0x214c15843e383ba 0x27fe18b88ae90e3 0x110c22284bd1931 0x46401282b69573) (w 0xc8462a4b3381b6 0xa3c1488bab044e 0x2cc40ea88bd04fa 0x21b42e887eb10ae)) (q (w 0x10dc3fe8c0910ea 0xc442da883d0f12 0x280c02a82268ffb 0x1fac42b81d504fa) (w 0x16d4604886d0ba2 0x200c3fe88690622 0xb020b3c16705be 0x260a16fc2330376))))))) (q (q (q (q (q (q (w 0x19142cf47fd8d02 0x21b60ea82b690af 0x280c1b5801f16ad 0x28404c83fd0512) (w 0x1a8427a87d10fd6 0x21a4202840707fa 0x200a04cc31514ae 0x2f3a04cc09914e2)) (q (w 0x20f43c484370626 0x200a050c86904ea 0xdae27f89e1057a 0x233c24d88650cca) (w 0x200a1fec443088a 0x101e4f08405941e 0xff4260886509fe 0x2f0420343fd90d2))) (q (q (w 0x195c1b588650982 0xd9c3f583fd0cb2 0x26440c80a1105a 0x59c318863510d2) (w 0x26622384410b0e 0x28614c82ef057d 0xd7427a81730aad 0xc4c220844513ba)) (q (w 0x131443a882d04ea 0x18d404c86d10d96 0x11042c381670c62 0x2ae44324099888e) (w 0x20642fb88e309f6 0x23744a18bed063e 0xd740bd81751756 0x20b443a831313ba)))) (q (q (q (w 0x1e2421b86d10d96 0x18c431a8275107a 0x111c220858702ce 0xd721b5c0990f6a) (w 0xff613a817f0626 0xd9c3f58beb0809 0x21a43da83fd105a 0x59c318863506d6)) (q (w 0x26422384410b0e 0x59e0df820e8133 0x7a40f5846f070d 0xff6235848e86d7) (w 0xdb6178819706d9 0x232a202cc31060d 0x1c0c073440786c6 0xe2c2c244378012))) (q (q (w 0x6be0d786dc8883 0x1672221c4ff1339 0x1c941dd4445878e 0x150c20a8544888f) (w 0x173c22e83e6882b 0x1b7623884f28b0f 0xe2c1e947898a12 0x222a3f5c58d0f6b)) (q (w 0x13ac3334803897e 0x20661c5849289d7 0x115c1f8482d8b06 0x127a032c065074a) (w 0xa9c4e243a5927e 0xc4441a44578d22 0x219604c8890907b 0x240a051c0990145))))) (q (q (q (q (w 0x26448b48698132 0x224604c88b890eb 0x270a45cc0991291 0x26417348cb8132) (w 0x240e04c89fc85cf 0x289a3c8c0990f21 0x26448d49178132 0x225e04c88969237)) (q (w 0x23fa3a2c0990e89 0x2642a548ff8132 0x6e04c801a8a97 0x2a4a41dc0991075) (w 0x26453749498132 0x6604c80189307 0x2b0a008c0990021 0x26457e49c38132))) (q (q (w 0x254604c8950938b 0x2e924fec09917f5 0x26451d4a038132 0x28ee04c8c16944f) (w 0x323252bc09918a5 0x11ac40140998132 0x163a549c50f14df 0x13542914ab98bd6)) (q (w 0x2f9424d4ac38a8e 0x2e9631e8be295fb 0x16aa5e0c4f50925 0x7544c94bcf8c1e) (w 0x9d4224863a97cb 0x2fee0dc820e97d7 0x45a60bc2531775 0x240443e4c3182ae)))) (q (q (q (w 0x314e43087f5110e 0x1b0429986130145 0x128262ac7450d86 0x123263dc049009a) (w 0x11ac4678a7909c2 0x23a41df898d0cd2 0x29e4519887c94f3 0x19a41df8a0301d6)) (q (w 0x42453488e9131a 0x19ac41b888302fe 0x16942d386389467 0xd74174844904ea) (w 0xee436989bf07a2 0x17408b80eb1406 0x19a451988610b92 0x42453488e9131a))) (q (q (w 0x19ac41b888302fe 0x12fc627887c85d3 0x55c5dd45a58cd6 0x2c841ac827b0396) (w 0x30944df835d0562 0x1694430805d022e 0x220c534817f05d2 0x21443cf81090c86)) (q (w 0xba6335883710e6 0x21f406f89bf0565 0x12f44df8ba48b4b 0x169433582e908d6) (w 0xbec33586430fea 0x315a174c1090556 0x169e25f85a588d6 0x2662501c3a90925)))))) (q (q (q (q (q (w 0xa843334a33861e 0x29e637e83ce94d3 0x28ca641c01b0e6d 0x1a445344c8582fe) (w 0x71c2f5899094d3 0x26ce15889b3190f 0x32262b6846b14d1 0x19a46428835101e)) (q (w 0x3236337866d05d2 0x32344408c891039 0x19bc33682e90cd2 0x11ac25f8ba49913) (w 0x271e2e789c6991b 0xf8a646c30f1919 0x21743c2883910aa 0x55c4248bba87c7))) (q (q (w 0x45c56781dd0396 0x9ec1ac82b115b2 0xf8c02e835d0506 0x323418889df01b6) (w 0x18f432184b902fe 0x21fc18888b087c7 0xf8e644864307c6 0xf8c41981dd12c9)) (q (w 0x26ca1f1c6431912 0x1fcc3f083110c86 0x74c60948b18cda 0xacc06d80d5177a) (w 0x1fbc18888b10fe2 0x1f843f487e30eda 0x74e31e864307c6 0x74c6428c4f0fd9)))) (q (q (q (w 0x190c0ea82b487c7 0xf8c41787e101be 0xc3c52342b583a6 0x20c443b864307c7) (w 0x18c20e9c1d3056a 0x21ea15ac60f0b9e 0x1745f248b18c1e 0x2ebc2aa49b38b92)) (q (w 0x1b2c22e852b0986 0x2e924efc3110c7a 0x21625d2c46b097a 0x277c1888ba51366) (w 0x190c1f181d305d2 0x143c40c83ce9367 0x206602e85c90f8e 0x116e22d850d0aa9))) (q (q (w 0xee41df88191051 0x20d433484bd119e 0x1d1240cc52b0cda 0x1b2c2aa86c308be) (w 0x126c24e865d0092 0x20d433483bf0986 0x14ac337880f0cda 0x277e40c882f0a2e)) (q (w 0x27122ecc2a10bb1 0x2764307804d17de 0x20a402e89011066 0x20bc06f851713be) (w 0x26cc41a880f1032 0x19bc33681d305d2 0x20bc5b688289033 0x12cc25d89b3106a))))) (q (q (q (q (w 0xba43348819094e 0x2b1240cc66d03a6 0x1a34347874508b6 0x1b2c3078bf50d8a) (w 0x19a423584bd18f6 0x19bc3ef866d0fe6 0x74c17488190a56 0xba63078bf483a7)) (q (w 0x1f840e983e30fd9 0x258a0e9c6431032 0x185a1f1c28708c2 0x1b341df860f0b9e) (w 0x16ac4838b7c88b7 0x15b430785cb0cce 0x199a30bcc2d0d9a 0x321c34f47458ae2))) (q (q (w 0x18f432183150562 0x1714608481991d2 0x19ac40c88871203 0x185e23586169033) (w 0x6400d80110ec1 0x1b3430789069367 0x74c3348616938b 0x6400d83828c2f)) (q (w 0xebc1d6840f13bf 0x270428989b296db 0x1b0c305853116da 0x208419c86cd120e) (w 0x19b40e986690c2e 0x207230bc8190cde 0x1f12483c881138a 0x19bc33687d9138a)))) (q (q (q (w 0x185e40c81d30c2e 0x74a228c4510a81 0x74c03c8b7d938a 0x22125d2c8190cde) (w 0x185c3368ba51202 0x19bc5be87c48c2f 0x185c3ec86171032 0x271440d46178cda)) (q (w 0x19b40e9861710f6 0x7b230bc8190cde 0x171442e4b7d8022 0x1a4430b4ba58b92) (w 0x2d7444146179032 0x206606f866b0c82 0x19b4483864116b9 0x1a4440c80df0cde))) (q (q (w 0x185e0e986171032 0x64008801b0039 0x241e19989249033 0xefc261838b0b0d) (w 0x314c06f84b3130e 0x130c2ae458790fa 0x265e25e8996930f 0x1d4c5aec3af091d)) (q (w 0x12f433382a50546 0x15b44c6866908d6 0x28a5dec66b11d2 0x2f964b7845f041a) (w 0x1742e585f90fd5 0x31445f288610b92 0x1564224852d0a4a 0x15b44c687a10abe)))))))) (q (q (q (q (q (q (q (w 0x291a3f5c66b11d2 0x21f43218be5862a 0x2ef63358617177a 0x143c4cb8a650fd5) (w 0x1b44084819f1526 0x19ac3ed866b097a 0x1fac5f2887c8fd7 0x74c3358643177a)) (q (w 0x1b3c48347eb8c2e 0x265e3678924920f 0x74c30b89070fd5 0x124a3f5c7eb0d22) (w 0x17140ee863f1552 0x161c30b4907897a 0x221c2e281dd11d2 0x1f6a2c3c66b0fd6))) (q (q (w 0x221c2c389070a1e 0x161e3f586170cd6 0x1fae36786911249 0x241e0e986170b0e) (w 0x14ac44888ad1235 0xce419d866f0eee 0x185c2c386cf120e 0xe14467489183a6)) (q (w 0x12f452b80110032 0x1a3445889078a1a 0x308c29589250d8a 0x145c33686cf0cd2) (w 0x185435f48b1869e 0x14ac28389070d1a 0x22c419c88211036 0x2244336866f0a2e)))) (q (q (q (w 0x19a430b85870d9e 0x27122c3c1d3069e 0x1f7c33687f30d22 0x161c3fa81d30cde) (w 0xa9452041d38cd6 0x185634a8b6c8b0f 0x28aa30bc4730ccd 0x1642448c46b097e)) (q (w 0xa8417548b196da 0x12fc62b49078686 0x290634689ea9457 0x1f124e2c65f1389) (w 0xc44417407980f2 0x1d06259874094af 0x872554c5d71681 0x203a571c35715c6))) (q (q (w 0x11fa5dec8370ce6 0x190632083910952 0x1902034c0690145 0x82c2d7464189fe) (w 0x18c4063863297cb 0x11740d1855c818f 0xf0424f865d18aa 0x3fc262852b093a)) (q (w 0x308e31e8b4c97df 0x2db251dc0111475 0x6c3ac4c2d8a16 0x1e32629c0110032) (w 0x14c436e4c858032 0x1a3c29886be8dbb 0x6840c780a2990f 0x32363488b829913))))) (q (q (q (q (w 0x2db2251c68d0945 0x1396247848d09ca 0x190c64cc30f1179 0x19ac3fa866b106e) (w 0x32a618782b09943 0x19a465082f11231 0x74c3df898d01fe 0x1aec2724ca18cd6)) (q (w 0x161c333868d0d6e 0x15b407f8c0b093e 0x47a272c46b16ba 0x18e0318587832a) (w 0xe1c05180650021 0x12c106820b0a66 0x25bc50b8a7d08e2 0xefc4a38b5f0b9a))) (q (q (w 0x190c45e406581fe 0x197417446b7862a 0x1a3c00d46bb91e2 0x6c64248f18d1a) (w 0x1dc0a44c858022 0x139626084e480ef 0x1924e2c9c518c5 0x161c3e04065898e)) (q (w 0xbac033820d0146 0x19943a185331472 0x131c4a38b5f142e 0x1adc650866b0cd2) (w 0xe12631c0ff1752 0x3fc2608c0b173a 0x139461187ec973b 0x74c3d283110cd2)))) (q (q (q (w 0x17a272c6b71942 0x15ec37583cf127a 0xac40f3869f1826 0x170c3f68c0b0772) (w 0x12d427287f10c82 0x18f43218c630fce 0x1fa40e987a50c7e 0xd0c18886b70fc6)) (q (w 0xce44e2405f9942 0x1fbc07f805f0fc2 0x32840e986690f4a 0x4c4069405f8d6e) (w 0x19bc02f87de83cf 0x131435d405f8d6e 0x74c3d280ff0a56 0x1f7c02f86b71942))) (q (q (w 0xf0202fc66f0d6e 0x13042358c0b18ae 0x17c41081d30f7a 0x2d32272c66d0cde) (w 0x18f4272887b107a 0x32a2272c05f0cda 0x190c3f984e505ae 0x19b402f88350556)) (q (w 0xb5c178862685af 0x20840e987bd0cd2 0xb5e02f866d0cde 0x127402686cb17dd) (w 0x19bc41080ff0a56 0x19a40e987bd098a 0x19b416b888111d2 0xec1f5405f80be)))))) (q (q (q (q (q (w 0x15d45f241d38066 0x40c1d280d285af 0xbaa1d2c2a508e6 0x139633f820d067e) (w 0x189e15080f71261 0x1ab2320c46d09e5 0x1b2321cc9b0e7a 0x2540b1811d0066)) (q (w 0xe4451489848cd3 0x15942b38aa68d6f 0xe442c086b71542 0xc443ee456783ba) (w 0x23a61898b388d77 0x1fd2498c67f1841 0x24f6474880d1902 0x1c04048800101c9))) (q (q (w 0x1c4115871f0e42 0x5e40c08ac90292 0x1924147829102e6 0x75445e835d056e) (w 0xc4c59889d704fa 0x96c4af40018212 0xd5c10f81790302 0x9f4048c1d51332)) (q (w 0x21cc43089bf0b92 0x616280010f3e 0x4072c4c10fd9 0x13044024001927a) (w 0x812000c93d0002 0xd5c10f828f0302 0x75445e89991662 0x1f3c2e4830f04fa)))) (q (q (q (w 0x165c3e687c10ed2 0x1c7e13e821e840b 0xb143e182050fb5 0xc845c540018002) (w 0x1b9c030821c840b 0x257c07086d504b6 0xd5c15b828f0522 0x60413e81d5117a)) (q (w 0x131c00046e782f2 0x1c8618788068003 0xadc14782911549 0x24f60ea88bd17da) (w 0x219c4ee850309f6 0x1fbc4e2c793108a 0x1c864418721100e 0x7741c58a3f10fd))) (q (q (w 0x2c411383d3038e 0x17ac50d828300b6 0x219c3428ca31596 0x2cc442d85c90f26) (w 0x1fbc08489991106 0x1c8443b84cd061e 0x62538001100e 0x16e00083150ff1)) (q (w 0x20c402d8b39106d 0x1304417405b8002 0x29c4000805b0507 0x16e0e3871e8003) (w 0x1c7e0f481eb0efd 0xbac18282690421 0x28a61878c268e43 0x6fe17581bf0609))))) (q (q (q (q (w 0x32251fc27d0449 0x1a2315c62d0c56 0xc3c4054069808e 0x6fe0df87208c5b) (w 0x5e40c081fd12bd 0x28a40ea8999043e 0x1c862df830f04fa 0x89c550c0a91435)) (q (w 0x7544cc8b310642 0x2a9e187827d1452 0x16fc3c988670212 0x201c3f788811717) (w 0x7545724be59106 0x1a04150827d1452 0x426388c901fe 0x1aec59c80e495cb))) (q (q (w 0x2012072cae50fea 0x39440684c111d2 0x60a000c00117ca 0x150456580e58162) (w 0xa0a572cc9b0a86 0x20dc41883151672 0x653880010ff2 0x2de2141c53b06b1)) (q (w 0x7a400e4aab9556 0xe1c3d74be583d6 0x2fbe3ab86068f5f 0x47c1758a8d00d9) (w 0x27c04a8189189a 0x2624465849d0cca 0x1b607f86810782 0x424c4c5d103dd)))) (q (q (q (w 0x7bc2c684270bf2 0x146c24f866108e2 0xec1f884490a8a 0x13840a144278d02) (w 0x2b72546c93f0a6a 0x13c4c94add8a3a 0xbac10387629827 0x28c340833f084e)) (q (w 0x47c0b981951312 0xa841d281c71826 0x232c026859700da 0x3fc3ee85bf0d02) (w 0x18e2213c2ef0002 0xbac13282730da6 0xf6c0338763040e 0x99608f83df00d2))) (q (q (w 0x158c47589751011 0x81c2d083850ac2 0x28c19f82eb03ea 0x1342138265032a) (w 0x1a041d288cb0772 0x3fc15087dd0b7e 0x42cb806d05de 0xbac0fa8a3e832b)) (q (w 0x62408f804f0682 0x1f742df8681032a 0xbbc07f8b110542 0xbbc58887c30002) (w 0x6562f588a88313 0xcfc05180690b0d 0xa840df42078682 0x6262558188837f))))))) (q (q (q (q (q (q (w 0x165c000820700d9 0x6fa103c7c70ef6 0x13fc572851b1246 0x1de441586810d0a) (w 0x408482070956 0x62607f81890b2e 0x2b8c0dfc1731425 0x81e13e81d51466)) (q (w 0x75451981bf044d 0x6fe00085bf04fa 0xa3c148803f18b1 0x75445e8227056e) (w 0x3fc0df426584fa 0x13d440187f0837f 0x1b423589dd1866 0xbbc00086bb0b2e))) (q (q (w 0x1f040c481bf0fda 0x315c404406d837e 0xbac0fa85a10ac6 0x127c28d89cd062e) (w 0x236c23583b90782 0xa8400085970d02 0x1f742df8189100a 0x1b607f82ef00da)) (q (w 0xf6429a8165023d 0x127c246848f09c2 0x1a0446d846b0782 0x106c59d41bf81fe) (w 0xe962e88b7484e7 0x20bc2cb8001037d 0xb9a036c06d0312 0x3fc0918121017a)))) (q (q (q (w 0x29c440240bd8d02 0x6fe187886c8313 0x2f2173c30f0f85 0x1b6000806d0542) (w 0xf661d385d107cd 0x201a1edc56318d5 0x20c43f78b8b14e2 0xc4c103406d80da)) (q (w 0xa84000868101fe 0xf7e27a8920840f 0xc4c5a689dd100a 0x81e00082070d0a) (w 0x2d72213cc4d060d 0x29c4103458788d6 0x27741ef87ec840f 0x1f7400086bb1622))) (q (q (w 0x2ce2103ca71040e 0x81c3fc86d3862a 0x28a401c207105e 0x2ea40a5838500c6) (w 0x326c4bc8317064e 0x146c25a85c90d62 0x13941dc849f1052 0x3fc46d846b16ee)) (q (w 0x1dec3bc882b058a 0x1a1431382a10cfe 0x200c3e388350002 0x29c4103806d0fc2) (w 0x1b618889c480c7 0x172453d8bb710b5 0x4244ee84f5154e 0xc443f7879310ce))))) (q (q (q (q (w 0x4403806d10ee 0x29c403188310fde 0x1b623083ee80c7 0x20dc3cf88730e41) (w 0x220c16287f51112 0xc3c048420780c6 0xb1443085c904fa 0x28ca048c8730f3e)) (q (w 0x2441e1830f0dce 0x21443cf82c50212 0x20dc44187f510e6 0x29c4406409180c6) (w 0x18c43e80630122 0x4244df82648123 0x172441b847710a2 0x996031809110c2))) (q (q (w 0x17345db88c516e9 0xa440178272864f 0xadc2c0857f051e 0x17140ee8c010562) (w 0x9941e18327110e 0x11dc3cf8001137e 0x1fd410380630122 0x29c4031880d00c6)) (q (w 0x30e401d848e8003 0x24623981e680c7 0x1e0a0f3c71f0581 0x7a43a1420783d6) (w 0x2ce440d426583d6 0xc9e27f86b684e7 0x309a272c1fb0e79 0xe642c046e78626)))) (q (q (q (w 0xc7418982728e3f 0x1fb2139c0010dce 0x9ce139872191d2 0x191454c84e50d5d) (w 0x1adc2c084fd09ee 0x13961c881d91692 0x79c41981d9064d 0x172441784a70122)) (q (w 0x46c26388290536 0x417a82730fc2 0xbd60588a1a8237 0x16a4193c1b916c9) (w 0x10742c244f78b5e 0x1fbc653883089fb 0x46c0008803903a 0x2438180e28237))) (q (q (w 0x7340ef84690013 0xe4435b898508fe 0x231615480908d6f 0x232e4748a291009) (w 0x151c1dc89790305 0x175c2ff8aa3143e 0x29344e686af02b2 0x159c419868509fe)) (q (w 0x209441588290b92 0x20d42d8882f0ef2 0x282c0fd81f5141a 0x203c3fc84c7094e) (w 0x159e00081091196 0x159a048c0f90121 0x206a2b3c11b141e 0x1f2c000831d1622)))))) (q (q (q (q (q (w 0x46c0008567063a 0x24615480908acf 0x15023e5c6d3105d 0x1fe2072c54301ca) (w 0x46c2b387cb141e 0x159c39087e08acf 0x1c8618e8a288acf 0x201c4188001103a)) (q (w 0x159c3f7811b141e 0x159e01c83b48237 0x81a3e5cb6d0921 0x30cc40f420783d2) (w 0x46e260811a9197 0x248e0208043059d 0x46c0008ca70f89 0x26260bc8c78930b))) (q (q (w 0x1f1c08d89850f81 0x81c160411b8236 0x13da4c2c29b0122 0x126c16086610b9e) (w 0x2b60568546938b 0x244449f8665084d 0x17fc5474427942e 0x192449c86af0a36)) (q (w 0x19f416782d303ea 0x7a40f587609427 0x284a547c2c1147f 0x284e1df8a1701d6) (w 0xb4a553c31d1399 0x276e145866513b6 0x16820efc1df0e3d 0x1c7e075849d0772)))) (q (q (q (w 0x158c2dd81ff166e 0x276e32c89da95c7 0x1fe2572cb7b05a1 0x276c04886d303ce) (w 0x440789cd0a36 0x20a2588c7c7105e 0x209421384e589ca 0x317c41a86830b8a)) (q (w 0x1ac449c82d301d6 0x1392213c82f0956 0x146c57188351426 0x2c4441985c5084e) (w 0x4255880f104a 0xa6c0f34427905e 0x20bc04886d30ff2 0x2cf2272c2730f8e))) (q (q (w 0x11e423f8651072e 0x7744cf80d901c2 0x7fc52e4479851a 0x19f41df89c4933f) (w 0xa6c414899f106a 0x1aa423c87f90d6e 0x39428d851d0d56 0x139441985c509fe)) (q (w 0x42421383250646 0x1de4412882b0236 0x43f084ab101e 0x1c7a072c273105e) (w 0x7fc2df8b371532 0x231c1dc8ba084e7 0x109e0ff85bf0b46 0x123223cc2a91155))))) (q (q (q (q (w 0x1c8453584e593ae 0xa0c5b446a988d6 0xa0e342831d13ba 0x46c35487df0d76) (w 0x1aa600082ab01ca 0x1ade27a831313b9 0x2212141c3130505 0x1134372471f9866)) (q (w 0x1136302873d0eba 0xc4c103846f09c9 0x1fdc465829b0582 0x46c00086a90506) (w 0xa44ac428381ca 0x13963428ac68053 0x1a14235831517c5 0x20d450980628d53))) (q (q (w 0x276c13981e70582 0x11ac4e6851b0122 0xec117888e80c7 0xa6c34982c1060a) (w 0x2a5403183170122 0x123424785130a16 0x203c23586a90ff2 0x39408d87e10ef6)) (q (w 0xa0c3e380010506 0x1aca031c0011006 0x151a072c43f087a 0x1304354411b8166) (w 0x9ce23d89dc845f 0x3262141c663057d 0x9440d746a9851a 0xd5c1ac8a0b015e)))) (q (q (q (w 0xa6c02d82c0835f 0xdac247405b83fe 0xb0a1b5c3a712aa 0x200e3a9872183d6) (w 0xb42d880cd035d 0x2fb46488bc6835f 0x1a4c3e548ab971a 0x22ea3e5c65d0d2a)) (q (w 0x9e445548bb851a 0x1a242fb88cb978e 0x1e7c35086a50d0e 0x208c441887310a2) (w 0x18c41b83130002 0x2fb413e8bc6938b 0x21cc428879f0fea 0x271428084f90626))) (q (q (w 0x220c41b80011046 0x28443db400180c6 0x106427e49c58972 0x21044bd87ac89fb) (w 0x1ac21bfc37f06f6 0x1cfa4ebc68b0a3a 0x25ec018885317da 0x193c27d8503056e)) (w 0x4bdc2b3133a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037463540572278),(4,163423802475811881415342080004),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(20,207993875130454222513822081030),(26,1026937276964839561),(45,6678189785673315573801),(47,974901),(48,9740205143287027277828),(49,9371954901324368175222),(50,9408879935013365670041),(52,905319193217540233),(53,83572548509828),(54,8560262138234951311496),(55,109961364447364),(58,990879889489010821),(59,990904628702060689),(60,12953501750),(72,10537345171),(76,9445881489759491326086),(80,100617461989529),(81,95668115996806),(86,3579082729846030344201),(94,972878686864162969),(99,1153052362330144913),(104,100065961246871),(114,8523472958),(120,1252017190694215698),(121,1252030385236410391),(122,106114617524378),(128,1031445275242553477),(131,819742003801809042),(134,31433584114150981452881941),(141,3579082729847171317777),(147,1153052362061488304),(156,1794195),(157,41543364900654399406619107127794524306),(158,486444290798067732),(172,436899747295649815),(179,100067236470951),(193,193137990638882247014325813254),(195,237708063957665923211175526406),(196,954863736584831028),(202,130299040931881),(215,1315850145779235573523702049059669615573114886),(223,35737685008404),(233,8560226109437932511365),(239,3837377684775725506565),(243,8449473576405178662976),(247,15302295717),(249,137451906982042),(256,10846928735012546469922),(257,10847144912193109426215),(258,572010483352567839),(259,8449428540408032542774),(263,100067236438178),(264,126455515504802),(272,4095645584566042001416),(277,90067187386776791959224332),(279,117108257054773),(294,6778748993),(306,1031423831544315944),(307,77380624464303882124443856),(313,572006086648234005),(321,124806919266468),(331,14757638481938244452370),(346,9445881513402145833161),(359,34088551759894),(363,9076843046385531412643),(365,75565612191691829754962067),(367,1053941830553813163),(368,855785096552431766),(371,98966516015165),(372,140204511650017),(378,237708971168539468246924066822),(382,140204242903215),(383,8523710517),(384,140200686010538),(385,12752076954),(388,14794640053176776130566),(403,131403854700709),(407,414379549934166035),(422,7084410011900531949695),(424,1967586870150014934573747645054982),(437,69823915664425224804671622),(438,7121298996998213705881),(444,89070240825411),(447,954846689792385077),(449,887298196832829572),(450,109412279795844),(451,950348591616016516),(452,1022406185653944452),(461,11953868503918762827780),(462,11953940561512800755716),(463,11953940565911115702276),(466,1062975420436652185),(472,1026937276964864197),(473,954875284611965060),(474,1026932878649892996),(475,1026937276964839556),(477,21878079559),(478,21878325319),(480,15436677319),(492,8449581680390435315910),(493,6913040425),(494,9076847545038161911958),(495,14497259613),(496,31435797948646747076239365),(497,633895425966095133299619405969),(509,14942340130748496445506),(510,14497259716),(511,923326993851793540),(514,9224425985282399314074),(515,1157531219925573796),(516,986377388634980484),(517,1058434982672908420),(519,128657491853447),(522,436900846807654432),(531,67103352513536997804400681),(539,207993875794582045163639586820),(544,887268507200036900),(545,436895897126084633),(546,292187098568775839152672907273),(547,26642808903),(550,151102985252886795056965713345359145844742),(552,831925026319303464896424378384),(553,1513262256791060496),(555,140203236409507),(557,140203236335809),(572,1126035161941237907),(578,3394597273064513642521),(579,8560320693827207323812),(590,122060287819926),(593,9445881518899972595902),(623,572010485097603098),(625,1108007019066622150),(626,69826907758642),(627,121510733267122),(629,9076816020391130185906),(633,999920078253867165),(635,74357498236005667501949093),(638,468429892825489444),(642,262472305979671137239970709570),(651,121501739647029),(652,50581561843753),(656,1765463836863447070),(657,1576329145188302878),(666,1144037465621479582),(677,869299743725060230),(691,1026932878649893005),(699,129203757678755),(707,125908578640005),(722,125908578640073),(723,15369674953),(726,1071984270166769830),(728,531458844581601302),(732,486445391383535689),(748,1148553157259223190),(770,1648378493627318318),(771,1648386740300103726),(774,129207650459860),(778,1130532164700119237),(779,1126035161940902035),(780,1144045712696983726),(787,959367336481202323),(789,9482693894969058492552),(790,1035926877187350589),(800,999920078253891741),(801,2576168112700570624422408457125954),(810,1022435875957956761),(820,60453338465720667601051798),(849,4706091024657616131575587781165174),(852,35737819324457),(857,69826371108926),(858,3247009800328629886996),(859,14832099393),(861,98960409075752),(866,1153061708313116862),(867,8560284664479895593158),(873,69825498619957),(874,14351864145614343290884),(875,14352044320389790793794),(876,14499438098204019703812),(877,14647012050793696116740),(878,140202498285725),(879,14610172612439680614406),(880,14794766178158820032578),(881,129208187396260),(882,15089787958356128956422),(883,4362584105),(885,3252489),(886,193141617416327572405648146436),(887,3219725),(888,3350797),(889,14351918195407746891782),(890,14462598659850004201478),(891,3219781),(892,119988322837214792702394374),(893,14499618272979467206722),(894,459406197741830160),(896,3252501),(899,3252503),(900,9076834034239279792278),(901,3350807),(905,3350817),(907,3252519),(909,3350823),(910,3219755),(911,1035953267144441921),(912,125906430894213),(913,3350827),(914,3252551),(918,89070240825351),(920,89070240825423),(921,3252549),(923,900808995714924616),(925,1076457628526428294),(926,33551602663466231138893870),(927,14610298737421724516418),(928,116561655046169),(929,89070240825384),(930,9224480048271284650147),(934,468400752277266437),(935,48384216424468),(937,1144003375592931454),(938,2576158202530131149180840656093190),(940,1026909785281298532),(943,89070912028804),(944,1035916984536039526),(945,810737003167514676),(949,954852191243370580),(959,864780198695960640),(961,819744202422255670),(964,123709958086813),(966,729666712316706840),(968,1148524018590261382),(983,8117526748223073468548),(986,7268485587786690797576),(997,138004079018197),(1000,128657491853468),(1010,1053962173800874068),(1013,140202833617086),(1022,855785096552530073),(1025,76775238983076559679799422),(1033,120960574849203),(1036,1053965472738410592),(1043,138003206545604),(1046,66498890031570548171751460),(1053,7121226932256075022470),(1054,1035933474257084469),(1055,16577446042),(1057,112160991715460),(1059,17114259626),(1061,130306423800013),(1063,990909030104408205),(1065,14647012061241271173124),(1067,4538430527368699109414),(1074,1013405584475791494),(1076,106115691053190),(1078,32988905938964),(1080,119988322837214792366735364),(1082,9224173766109469737094),(1093,8449599696438547857609),(1094,4058752127206357917737),(1095,6420237143906712600708),(1096,117111747322013),(1097,15301255205),(1098,117112082825309),(1099,140200551514246),(1100,15089733908562725355524),(1101,15905800252),(1102,2150158270771006118228631549427716),(1103,9866318133053364789085897089490891231131871526916),(1104,32989040254996),(1105,1108007568822288534),(1106,15302172819),(1107,486445941139456041),(1108,59380540940329),(1109,16118715058898051763651801391577808902),(1110,9445746397716004733073),(1111,436884902144081945),(1112,70730720768154582065520804),(1113,1153051262549884977),(1114,463904850171019305),(1115,130300315926588),(1116,106114751643782),(1117,6778445877),(1118,32988906012713),(1119,8523653180),(1120,15906611322),(1121,14831943740),(1122,10537320595),(1123,4058752127205888016406),(1124,15436677225),(1125,17614238560734473457059873700251623430),(1126,120960776315027),(1127,1108007568621084870),(1128,486439341317857316),(1129,35667370430758769427669033),(1130,1004372544080232558),(1131,463901001410486308),(1132,12349513875),(1133,1108004269884752022),(1134,571992890830938160),(1135,1013428677710069917),(1136,990904078744895620),(1137,2150158270771006118235229424582662),(1138,1004422574141300882),(1139,9224480051569819533475),(1140,69825498619969),(1141,1049449226176331828),(1142,959364587500781715),(1143,954858789118541908),(1144,140204578537635),(1145,1031449123533430937),(1146,8302007716801951219848),(1147,120960977666261),(1148,125906430894243),(1149,1148555356886417562),(1150,13904122818233013486354436),(1151,105015240040582),(1152,6778429481),(1153,9371815289185559822430),(1154,30240126828564),(1155,1148553157191975062),(1156,56631627382820),(1157,8560320698775009566884),(1158,120409476751517),(1159,855785096552333462),(1160,1040450275272892566),(1161,1062977070912282820),(1162,1148536666531086486),(1163,1148524019731112070),(1164,1107991623554752662),(1165,1148524020670529670),(1166,124809335472341),(1167,1022374296796299300),(1168,14765719765),(1169,4161200135),(1170,1153061709118447806),(1171,270245117116358661),(1172,8302034753246343725209),(1173,9408708773487305965718),(1174,120408536825988),(1175,1062977070777532579),(1176,1040432681274597526),(1177,8707908163813708046537),(1178,6174507059),(1179,725165861937872960),(1180,69825297104947),(1181,3136275292690844131353),(1182,1825627337712186537657022537867270),(1183,139653010940059),(1184,8560329700475900575894),(1185,8523710524),(1186,59380540940324),(1187,1040446976133882009),(1188,74357571982444068538073220),(1189,129208187396292),(1190,8188166209),(1191,8302025743848535761049),(1192,69822587350213885338714246),(1193,1076430138118160446),(1194,1040457422299799716),(1195,8449599696438547857613),(1196,207993875130454222513822023684),(1197,1004400035360940166),(1198,311984466314865308045613858822),(1199,311984466277931287501548421126),(1200,106115020128409),(1201,633895425966095133300089233584),(1202,3557179428),(1203,382838957232390169),(1204,3800358072196287201288),(1205,486445941139144740),(1206,64874877435911),(1207,127008962584742),(1208,905329640255783065),(1209,554002134774620196),(1210,8560320698774203957381),(1211,328785314464317460),(1212,31435650374687562276347921),(1213,1785062518504514234902205910122502),(1214,6789226065828122878088),(1215,3246955742287815188500),(1216,100063477383175),(1217,995412628389208211),(1218,8449428540407495729206),(1219,9445746397715199762592),(1220,123616244075262640916799494),(1221,382836206641291283),(1222,17047142519),(1223,16845807780),(1224,129757876101284),(1225,468410098126192648),(1226,125909249663177),(1227,1148555359034024126),(1228,35738154770464),(1229,752158315597078536),(1230,414377898989232153),(1231,35667370430758769628995625),(1232,1582191373794443236556237485244420),(1233,3691421732),(1234,553993337607725076),(1235,436897548071485460),(1236,255045572327589054522597621764),(1237,1108007568620593299),(1238,7969952814327645249700),(1239,8781690632658748752022),(1240,129205569773722),(1241,1053968771273293926),(1242,14765695177),(1243,531454996156563478),(1244,4989943235028163332652132758528008),(1245,1482916),(1246,15053020595190753755202),(1247,1144019866924589109),(1248,14765695172),(1249,9445602261084834889862),(1250,1008922874964877401),(1251,1148544913740734662),(1252,3246874668697624141832),(1253,1153027619761160345),(1254,69826907979838),(1255,7248511027),(1256,50581561843732),(1257,120957017759891),(1258,16040419490),(1259,572022030372397118),(1260,140203236565190),(1262,8523579452),(1263,8634058123378244501636),(1264,6174449705),(1265,1153061708849987774),(1266,995354895303745572),(1267,553993337607725124),(1268,414379549934518332),(1269,9224480051571094864050),(1270,12953510041),(1271,32989040255012),(1272,32989040255017),(1273,1153049061915754607),(1274,137450900242495),(1275,13422878825),(1276,15369412771),(1277,9445881507352818466966),(1278,869290396399935622),(1279,860240859504279577),(1280,1153027620231053345),(1281,990910679573143685),(1282,9445881510651823202480),(1283,1153027619291398207),(1284,15905841212),(1285,531458844581601318),(1286,463904850171043881),(1287,1507509),(1290,50583441154115),(1291,1040453574210429078),(1292,1049464620144443456),(1293,237708063293524588112805756934),(1294,109958210035752),(1295,1071983720276738214),(1296,140203706269886),(1297,118760544583775),(1298,9408902454662783312048),(1299,58337460022481582816362630),(1300,35738289086505),(1301,125908377288905),(1302,382838957366747161),(1303,1153061708246114494),(1304,9445804952208077758609),(1305,35737685008416),(1306,8523653173),(1307,999917877821104281),(1308,855784546460819582),(1309,77077655090088882575163550),(1310,130307900031154),(1311,8486533697737938059366),(1312,9408947492308190380210),(1313,8523710556),(1314,486445941139071012),(1315,382838957232504857),(1316,3984965149813551734820),(1317,31435797948646749693878342),(1318,67077457846357),(1319,3837386668332527419400),(1320,30528623955072464741277704),(1321,69826236915797),(1322,130300315967573),(1323,954868679756455989),(1324,1071984270166999241),(1325,414379549934452756),(1327,8191327261708696862854),(1328,109961364119641),(1329,123158725328985),(1330,1144024266716463193),(1331,8264871011734195830873),(1332,1148553160078016695),(1334,1008928926708801727),(1335,125908847075529),(1336,12282405017),(1337,3286111874179291240596150509764612),(1338,554626153516774707917492453380),(1339,138003475005653),(1340,2109623165146849504093262435188744),(1341,125359358812256),(1342,1148547113166889158),(1343,454903697760395272),(1344,70126147164364328548991108),(1345,468404600568045576),(1346,141570425950844523368600430870808229904388),(1347,3394597273063909392389),(1348,1582191373794258791633498526580740),(1349,1004356049392304160),(1350,9371954918367268421789),(1351,8486533697738810474598),(1352,122060287426631),(1353,1031448024021803165),(1354,1053962173263904832),(1355,1053962173263806516),(1356,54429986775078),(1357,6107603004),(1358,3579064689608527872017),(1359,2576128492272046993798200480104454),(1360,237708063293524588112805699590),(1361,2576128492272047016320048250077190),(1362,144294679113628446740587288344055836196870),(1363,572022030170857527),(1364,33551713343930673396203569),(1365,609136019610515430833447444630),(1366,47152018080079915230937104),(1367,1053962173263822902),(1368,1008892082800304153),(1369,262470492148165809933201719312),(1370,119688341966159519812812806),(1371,48380189507591),(1372,1044961022799282285),(1373,9076653868811559428119),(1374,40878588658345829868817308748528033828),(1375,1062976521022054601),(1376,436899197540278292),(1377,866596112242180293896524005406),(1378,128657491853352),(1379,67078128689202),(1380,69827176611919),(1381,572024230804463647),(1382,7971249444727512928366731219976212),(1383,53332220174368),(1384,75566940325728392431321220),(1385,3246811622151467204613),(1386,105565264314520),(1387,12953510069),(1388,48380659310599),(1389,4353900032386247475235),(1390,4685909893919766388768),(1391,3837251552646923583513),(1392,468400752277372933),(1394,4686004479955556556838),(1395,3246910701343672049684),(1396,106115154485412),(1397,486445941138989091),(1398,2150158270771006118239079124484100),(1399,118479416146543790589607942),(1400,100067638698036),(1401,436884902009765913),(1402,1153027620230922289),(1403,9445746397716005101728),(1404,468396903650959368),(1405,1148524020133961894),(1406,609131789071190608975794200722),(1407,125358553505876),(1408,980472087565787576298069237766),(1409,19607695129203419520865495694713159684),(1410,468404601037856803),(1411,8052374124127189899089050991738886),(1412,140202900938930),(1413,564532698138107373520033136656),(1414,144294679174493007316924108101138809782288),(1415,1062976521022021796),(1417,2393581841383643347899954636202005),(1418,53332488683599),(1419,31435318297265438485454873),(1420,31435318265738591692202009),(1421,3579064697305511960584),(1422,1157550457016320096),(1423,292766964349345809),(1424,292766963879583761),(1425,554629177676250378731163729936),(1426,628911625031406149845175746576),(1427,414381199403425860),(1428,3246847647099859902472),(1429,8412670144302153113621),(1430,1071984270166646947),(1431,1071983718397567139),(1432,571992890830872617),(1433,3246897202089729138693),(1434,436884902009708569),(1435,463904850170945558),(1436,69825498619964),(1438,2048768509300306193827614299308036),(1439,1153061708850094302),(1440,33551602663466231138893873),(1441,499956736397221924),(1442,572022030103961662),(1443,122604070289470),(1444,58830852235305),(1445,9683608122195457591046874389816949253615709634564),(1446,67076719550524),(1447,1040454672580345928),(1448,77380624392205599041650760),(1449,1076430138118160478),(1450,77379960363496781145694330),(1451,8117486214727653785732),(1452,990904631185113245),(1453,2211012929337890813090616467128326),(1454,1031443076219551877),(1455,1040450274668765331),(1456,1040457421494337698),(1457,32644834507276465109377092),(1459,57181383442473),(1461,69825297129527),(1462,1053968221517553861),(1463,8560320693277451428004),(1464,14499438109751106387972),(1465,887309743919513732),(1467,8523368656684803612825),(1468,9076622342513851834518),(1470,8634058123377103904930),(1471,8560302670631463493768),(1472,15704875175),(1473,137451705442451),(1474,26307264583),(1475,21763284487978060213174276),(1476,19607451713049867431821832945911513092),(1478,436884902009823263),(1479,1126029112412356783),(1480,125356406022196),(1481,120960776315059),(1482,436884902143983641),(1483,584377824689863854081204355237),(1484,972894631594893445),(1485,572022031244836955),(1486,64383048355752909187784850),(1487,9224480051571229081778),(1489,120960776315076),(1490,125357748199465),(1491,12148162597),(1492,1040435979809480854),(1493,4362584112),(1494,7248568412),(1495,14832058428),(1496,59380138156092),(1497,120960574963781),(1498,21103644591356310488466182758950109190),(1499,1031445275444158665),(1500,3984965149811873849380),(1501,106179065827373837923690248959914928029700),(1502,1144019870683160640),(1503,119988322837214792366891014),(1504,118761551593565),(1505,486445941139210300),(1506,436884902009708561),(1507,144295842289536806560234485352461299482630),(1508,274854729019137892834475524142),(1509,119687567288492211101597762),(1510,119688157624837165476757564),(1511,9408947490659057287334),(1512,6510305340),(1513,135804183290052),(1514,4990047236500344243587277935534133),(1515,17614096561584326929975633642000613382),(1516,118780098020886115820675078),(1517,148379895306585960579731324446134734209028),(1518,1582191373794627758048966672064521),(1519,436900846605959193),(1520,436900846606229529),(1522,8449617691592382103648),(1523,117112081981509),(1524,1582191373794258791636246970105860),(1525,1153051262548844593),(1526,876604),(1527,1765480330611736622),(1528,35667370430758767548620841),(1529,436900846807162889),(1530,140204511707361),(1531,954873085386924164),(1532,980477830959744093445263982598),(1533,100067236438181),(1534,1108014716520554662),(1535,15772475593),(1537,120960977182860),(1538,463901001746030614),(1539,7248248883),(1540,6778486837),(1541,117111277412505),(1542,67076988084309),(1543,59380608049205),(1544,6980149301),(1546,486439343197167636),(1547,869818907756448972893133702926872613063016452),(1548,9408839397116543647876),(1549,106115020243097),(1550,106115020038291),(1551,3726679200437400838204),(1553,65427452108860),(1554,3246955748884884955141),(1555,35738289143849),(1556,7951019038277249810684646955024390),(1557,9445881521099733713071),(1558,8634107672321068671133),(1559,1153027619828457648),(1560,3246910701343672049672),(1561,8523653185),(1562,77078245480477031539237026),(1563,572024229798092847),(1565,59380138156097),(1566,1153061708850118839),(1567,69826908110942),(1568,120956816351372),(1569,3579091737048036671505),(1570,3579082729848782200849),(1571,122059079737491),(1572,7268485587786690797638),(1573,1482789),(1575,436895897461628953),(1576,1144042962843959422),(1577,1053967671761666148),(1578,77380661420849018107461766),(1579,1031443076219551945),(1581,109961968427140),(1582,9371675658906151977086),(1583,4685936917165052977193),(1584,9445881507354093289625),(1586,119988322805682997972582406),(1587,59380138090556),(1588,119988322859732790503743494),(1590,9371972910221762240575),(1591,1013430872974762131),(1592,12349513891),(1593,14832099436),(1594,1108010317802684566),(1595,990898031430869125),(1597,135254427451527),(1598,531454995149824019),(1599,120409275383965),(1600,53332018634793),(1601,70730204146716229030150216),(1602,1053962173263577112),(1603,1153061708850118875),(1604,869290396399902854),(1605,15905841205),(1606,140200484511891),(1607,129205569732783),(1608,17614096554156082120668578286475132934),(1609,13540261456164526620678),(1610,3579064689608527888401),(1611,4353679326865300561939),(1612,35737685082153),(1613,572024230804963375),(1614,12953493657),(1615,124806516523162),(1618,69823350890544),(1619,69823350890537),(1621,6913040420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274415984fb15d9 0x284627d8b2293b7 0x45a4edcbed13b5 0x2fb46484a1397e6) (w 0x29ae12d859e94bb 0x1b9454f874b08a1 0x1866136861888a3 0x29fa3a5c4ad15b1)) (q (w 0x160c4244a7f84fa 0xef22c1c38106f6 0xf361e683d30b7a 0x18d2571c29b0609) (w 0x2bb64ea823304c2 0x151a588c2f9141d 0xc4c4574b3b882e 0x2da62f9869c96cb))) (q (q (w 0x89a2f6c5ed0d39 0x127a5bac05d0b92 0x2b4a24fc4730206 0xe41d94ad381ba) (w 0x2fb42818a1096f7 0xc7c18989dd1642 0xd3c00087b90642 0x201a508c8e90d4e)) (q (w 0x7a44974b8b9376 0x2e860e38ad4925f 0x1bd2508ca110dcd 0x28443f74be382f6) (w 0x5d452e48e991d2 0x13ec5d5835904f2 0xe042ce4a118a06 0x6f41c44bf386fa)))) (q (q (q (w 0x300602e8224837b 0x892609c1f50439 0x210a610c03f0086 0x210e0a38143085e) (w 0x286a580c1751601 0x9d4319415182a2 0x640088c829873 0x2f8e0ba8be2989b)) (q (w 0x2a825b4c50316d1 0x2aec08b4aa1807e 0x1f144c287f69577 0x316633f82e2930b) (w 0xd5c3aac2550ea9 0x1a1435788e90a6e 0x12408280a298c7 0x31ae14882b2820b))) (q (q (w 0x9a40b340d981b2 0x159e217856682cf 0x128a16bc67f05ad 0x19ec2ec44a38cee) (w 0x241e33d89068bb3 0x271263cc679190d 0x1a0424f49c58a6e 0x282e02f8a0a893f)) (q (w 0x28c22d8c05f0b61 0x19ec5344a318da2 0x2dde25f8b7694d3 0x23625ccc4cd1731) (w 0x1b3404c4c8385de 0x26de02f89b68133 0x307a2ddc5bb133d 0x19ec62a44a98952))))) (q (q (q (q (w 0x2e762358b9c933f 0x2cf2334c16d0cd1 0x10e417a4b3d8702 0xb6e15282da85eb) (w 0x22aa226c43f0899 0xc4c52e48ab8626 0x114658a845094bb 0x30222ddc6750b75)) (q (w 0x170c5244c09862a 0x109e33a8426983f 0x29724edc31513b5 0xc5449e4a5d84f2) (w 0x6be15781ae927b 0xd641ab80af02a1 0x54c49c82d282a3 0x1924169415382aa))) (q (q (w 0x2312157c14d1596 0x6c56849398206 0x6b43a14c558022 0x50c47e80370262) (w 0x23f60b981750292 0x15f2643c12d0289 0x10c2d045f38be6 0x2a841134045808a)) (q (w 0x2a8460982e29923 0x266459883170642 0x304e189827d0dce 0x122a15fc1eb057d) (w 0x1974349869516da 0x32860e7889c8917 0x174403383ab16fd 0xc84648835c96ff)))) (q (q (q (w 0xec1c14c91863e 0x26442c682d71947 0x124a654c56d0b96 0x159c2494cad875e) (w 0x319406a86f8995f 0x199a37cc31118d2 0x17ec2c64c658d2a 0x1bcc3a384529963)) (q (w 0x159e2b384908de7 0x26f23a3c69313d5 0x14124f5c5f70be2 0x250c4ee8bed083a) (w 0x24ec1c989da9967 0x13e44f54cb581be 0x107426a8aa8996f 0x1652554c94313ba))) (q (q (w 0x178c1854cb98bf6 0x146c0758c749977 0xe601c814898eb 0x304035803316dd) (w 0x3061d383ed07ce 0x25221f6c93505a5 0xbbc3fe49498a4a 0x171450e47fd8532)) (q (w 0x1bec290864296df 0x29c43dd4cbd9592 0x24f43f84cbf903e 0x13ec43588490f2e) (w 0x202418889dd0a06 0xc746198879197e 0x447487b6927b 0x23a633586a7069e)))))) (q (q (q (q (q (w 0x32fe009800b0f19 0x318a660cc330f75 0x330e1888c638cd6 0x318a660ca711981) (w 0x330440087710626 0xc4445f4cc1927a 0x9540a84cc59982 0x21ac6618cc082a3)) (q (w 0x330649e8cc50f2e 0x2c9a661ca0f0f4d 0xabc5504b2789f6 0x87c1ad822703f6) (w 0x171433581d904fa 0x5441ab435b81ca 0x248c07289cd0d5e 0xc4c29b86850cd6))) (q (q (w 0x202a072c93d11d2 0x39440f4151877e 0x206a072cc331982 0x28a41ad880514e2) (w 0x1edc49e88e90a6e 0x3943f680e510f2 0xd6e5d0822681cb 0x2afc0a481eb00f5)) (q (w 0x16fc3d887bd1322 0x13d4052835b0b92 0x5cc5508a1b0bd6 0xd3c4cc894313ba) (w 0x1d9407288e90a6e 0xc7c19087a30f66 0x19fc609435b84fa 0x75464885bf0f7a)))) (q (q (q (w 0x9f41ad87a705f6 0x1ecc4748537069e 0xd6e18e87a90542 0x276a49ec3a31971) (w 0x17dc23d82b703c2 0x259223dc94313ba 0x276e36d8853039e 0x276c00181e10455)) (q (w 0x238c39f8723014e 0x250c5f6835d13d6 0x13ec2818a5d01b2 0xd6c3d2400393ba) (w 0x1c8e0f082b686b7 0x318a514c9db01c2 0xc4c3d9876506b6 0x2e86118830486b7))) (q (q (w 0x1c443bec77d0df5 0x9e456581851436 0xd5c1ac8bed0502 0x19ac4ee84fb0a06) (w 0x25bc42647118d0a 0x89c35681f50b32 0x24a4550851b043a 0x664156827d1466)) (q (w 0x1f2456387e30e9e 0xd6c07288e90a6e 0x19ac564831f0642 0x1c4c0c28a32855b) (w 0xc4f5807f0eda 0xc844748537055a 0x277427d84f5063e 0x19ac4a186851592))))) (q (q (q (q (w 0x3fc34089b880ff 0x266465e8aa10b7e 0x29c43ee87fb04fa 0xc8418b85370542) (w 0x277428184fb063e 0x19ac5f686851592 0x31bc4978782855b 0x1fc15687c50fee)) (q (w 0x277427a89430bd6 0x23a40728b7f0ba2 0x2b1203fc31d06b6 0x163c2fd85f91292) (w 0xbac3a185710372 0x1f0407f86810122 0xa845bf85d1099e 0x75413982b6855b))) (q (q (w 0x3941ad88e9055a 0x11ea139c07f062e 0xc7413987751022 0x19ac564407f80fe) (w 0x2ae203fc68500fe 0xbac34f85710372 0x24407f86810ec6 0x1a141508a710f86)) (q (w 0x23a40728b7f0ba2 0x3944c2831706b6 0x1fe03f831d06b6 0x1a143358ac90e21) (w 0x23a429b807f0123 0xc53887dc80ff 0xc74190831f0fbe 0x1fa43b687e30e22)))) (q (q (q (w 0x20e465e40038a6e 0x2a8411385c90b7e 0x13ec2818ac917da 0x1a1433589dd06ba) (w 0x75418f832104fa 0xbac2e4899a84e7 0x29c407f86810ffe 0x20044cc8aa10542)) (q (w 0xc7c139898514e2 0x14dc18b831d0642 0x1fc001827d01ca 0x14dc04888e906b6) (w 0x2e5c2c7400391d2 0x2462178b7a80ff 0x15f2139c51b0c85 0x2c9c59e858117b6))) (q (q (w 0x11ee3498cba855b 0x250a2ccc1d512cd 0x1fa43f189dd16b6 0xd7456c89990502) (w 0xc7c19083130966 0x9140d88a728e23 0x23f40388131043a 0x50c0e381eb03d2)) (q (w 0x37408882c10292 0x2ab45858b0d01ae 0x30cc27a84fb0a06 0xc4c25989dd17da) (w 0x5cc18f83210536 0x6c6388835502f6 0x6c4388c6851591 0x259c3fd41b18cd6))))))) (q (q (q (q (q (q (w 0xd7456c823b14ba 0x13ec33589430e22 0x12cc18989dd0a06 0x1dc43fd8bb48e27) (w 0x1c4c0bd8b0d01be 0x277427d850317da 0x19ac25987110626 0x6c60d8831f0642)) (q (w 0x37413e88fd15a9 0x175c5868aad01ae 0x13d427d850304aa 0x1a144ee89430d5e) (w 0x2bc388834f0212 0x6c41ac817506ae 0x1c4e189866b0966 0x37c3b887fb14b9))) (q (q (w 0x140c12a85d7161a 0x27744a186af09f6 0xd5c05787110d0a 0x12cc0d8835902ea) (w 0x6c638983130cd6 0x1a44389c6cb1249 0x1a1c20d86e08e9f 0x1a8435289e9142a)) (q (w 0x6dc44e48e99536 0xd720dbca9b126a 0x1d3c59248fd84a6 0x6c427f85031646) (w 0x106c52e49298502 0x24a44f48a150d4a 0xc6c56c8a9b17da 0x1c9a494c4b3062e)))) (q (q (q (w 0x1df6195895f0efa 0x2526422871310a1 0x27543fa8bf50fdd 0x252439f86db035a) (w 0x3745f6829b060a 0x140c27f8a9b01ae 0x1fd24c2c4b30226 0x55c4c2499b8d22)) (q (w 0xc5c281877d010e 0x26164cd8bed1536 0x80c30383c90889 0x1c643ad8733073a) (w 0xfec39f8023036e 0xdec08b8113065e 0x1df44f4808702ae 0x17dc2fa823b046a))) (q (q (w 0x1a84352863d0c8a 0x12cc54d8bed130a 0x6c4140827d1252 0xb520dbc8fd06ba) (w 0x1a920dac63f036a 0xac03942038bee 0x28a015c24b048e 0x28ec00a851100ee)) (q (w 0x1b2413685e513aa 0x80a03bc6790a56 0x4b403b42358a06 0x2c9463f8307060a) (w 0x2fb411a8b23155a 0x6c416283191536 0x5d40b9829b062e 0x1de0db817f02f6))))) (q (q (q (q (w 0x8cc00e860d00e9 0x1d40dd8ad480eb 0x1e4c4af824f0146 0x11dc08487130f2a) (w 0xc1c0968b83060a 0x2ac203ac29b062e 0x6c41a780750e26 0x5fc0bd817502e6)) (q (w 0x1d618b8077036e 0x2b52125c1eb0581 0x17d4443824b111e 0x8d44de86f10056) (w 0x2e0c1278a9b17da 0x1e8442887db12be 0xc1411480750f3e 0xc5c0d8834f0212))) (q (q (w 0xd540bd81750536 0x1bea015c077036e 0xc6437a8a9b17da 0x1de2e48c0080eb) (w 0x17d4443899510c2 0x257c12d899b0d3e 0x2144628841100ea 0x1a4434986950f3e)) (q (w 0x6c4015865b0d06 0x6dc1aa817b02ea 0x1d628d8be08057 0x2392015c3130055) (w 0x1d3c43941b789da 0x5fc567426d8362 0x12cc13683c990ce 0x238a015c02b062e)))) (q (q (q (w 0x11165f68a5d163e 0x27a4059868717ad 0x151c5798a9b0d42 0x17960bf84ff0966) (w 0x1ca231ec60f0d91 0x12cc0d8832b11d2 0x56c5ef471989fe 0x5fc57982530e32)) (q (w 0x19744fd87088e33 0x22b2384c52b0ca6 0x21923bec8650a22 0x1444362855b0c26) (w 0x124384488f88b2 0x14ac362888f0c1e 0x313c40e47098d96 0xc5c3a7488f8fee))) (q (q (w 0x1fec2f288068e9f 0xc6c51688010ee2 0xac3a7888f0632 0x2a6c44e45e58626) (w 0x1c4e18b87128e9f 0x1a3c3468709152d 0xac18b87130f86 0x1c4e0a78ae68e13)) (q (w 0xcac1ce808f1969 0x1b6436a87270e5e 0x1ad434f80310af6 0x259c3898ab706fe) (w 0x192414782910a06 0x42425982b313a2 0x179416281b108ee 0x1c26384831101be)))))) (q (q (q (q (q (w 0x179416283130e31 0xac38488071002 0x1c66259897a8bcb 0x2114433831101be) (w 0x1794397cc4f0f26 0x1e7c38c45e58e12 0xd3c4df885110e6 0xac40681b101be)) (q (w 0x1d2a015c1b10bca 0x87a2f2c79302fe 0x6462a470983b2 0x2a6c52e4719881e) (w 0x9b4222474b846a 0x8d454d8bed1646 0x248c0d882791292 0xd5c0ba817b02fe))) (q (q (w 0x2072136c02b06b2 0x19e449286c300ea 0x1d4365881c80eb 0x1d6015826d115e) (w 0x1df4136c60b1475 0x111643288ad0a12 0x1c643bec51115ed 0x1e24472c6bf0c16)) (q (w 0x5cc14d86790a56 0x1d2a47ec02b06b2 0x248c47e83c9108a 0xd5c1ac817f02ea) (w 0x111435f48fd8056 0x1f3c3a544458a56 0xd5c0ba88fd0f92 0x1f3e015892306b2)))) (q (q (q (w 0x19e43e287770889 0x1114457881c888b 0xac3e78777112e 0x22ba222c345068e) (w 0x5d43a547cf8056 0x21140bac35906ae 0xac2f283c90f9e 0x1d425984450d96)) (q (w 0xac1ac40758d22 0x19ec29589e28793 0x1b9a222c6cb0686 0x1f3c22287ef0056) (w 0x1424456407580ea 0x1744318444591ca 0xd0c17145e58bf6 0x225c43284448e97))) (q (q (w 0x111635f86c30c26 0x24945fa834704d9 0x14ac36586910f12 0x14ac1e481730efa) (w 0x28b43e2426d8d96 0x223a136c26d0f86 0x9b43e78807145a 0xf26348844484db)) (q (w 0x5d2136c07504d9 0xac40087710ff6 0xac508899c888b 0x291c14583c88efb) (w 0xf2636587cd0f0e 0xf43c4c691133d 0x1e2c3c448658d96 0x13d445688650efa))))) (q (q (q (q (w 0xac1ac899d02e6 0x24ea3bec52b0d96 0x14ac1e4877d06f6 0x261a1e4c4450cf6) (w 0x1116365845d0a56 0xf24015835902e6 0x8ee11d869e8793 0x9b613680750791)) (q (w 0x9b43e7872f100d 0xf741e0407580ea 0x225c615426d894a 0xac0ba43c98146) (w 0x6c442888730f3e 0xd0c17c402b80ea 0x5d65d6857e80eb 0x50a0d8c3130055))) (q (q (w 0xc2a05bc147016e 0x276a1eec3450466 0x1cfc397c2b301aa 0x1a7c35286490a02) (w 0x1df634f868917da 0x192439f84f90d41 0x1e26189896518d2 0x2f32397c8530e5d)) (q (w 0x20623e7c73f0d12 0x32c2429c5130a16 0x30b4246486596da 0x142c601488f891e) (w 0xa041a888ae91fb 0xd46189817f06ba 0x3282491c5fb0c75 0x1e2406d80d509f2)))) (q (q (q (w 0x56c38984150a86 0x22bc5f6895f02fe 0xc4c1ae828104f2 0x2eaa140c4b902fe) (w 0x31a23c4c31904f2 0x1ffa492c72f03c2 0x324c303492982a2 0x18f41e0493b887e)) (q (w 0x237a31ec679092e 0x30c24a4c46b097a 0xbb4171497b829e 0x322400042e38532) (w 0x174403649858346 0xd5c4578754930f 0x1a14188805f0d5e 0x22be3468b9e8eab))) (q (q (w 0xe12423c5e7108d 0x266e4aa81e903d6 0x1a4438c88470ccd 0x19ec289846b0a16) (w 0xec0de48478532 0x26ec5348b831472 0xa6435383430d22 0x6f623588470922)) (q (w 0x764423c5f512d5 0xe1a4cfc5c5133b 0x1b9c3f949b983d2 0x7ac4dc49bf906a) (w 0x278e33b84f69373 0x1f824fdc60f0b65 0x27ea508c83303b2 0x4c41ee49fb8cee)))))))) (q (q (q (q (q (q (q (w 0x237a1eec6911706 0x2fb45e64a2d8996 0x100420685fc9473 0x8cc13583069477) (w 0x2f3a135c65b0ade 0x4c44214a478cee 0x21a451e48438922 0x1a94280873e9563)) (q (w 0x7544d14ab797da 0x2b1e0a78aa09573 0x31623a5c67b0e95 0xd6c3db4ac98542) (w 0x190c29d835c86b7 0x8143358bed14ba 0x277427c85010d0a 0x1eb43b2831315cf))) (q (q (w 0x2bde2cb87b90f66 0x2bdc23588df0f45 0xd5a46fc4a706b6 0x19ac4e686af1552) (w 0x19344164aa98d0a 0x1a4c333482d8562 0x17b634385ec95ef 0x18a586c2990179)) (q (w 0x2031c8370ce2 0x1a4c30a4b1f977a 0x236447c877e8c2b 0x2d6e2e08c009647) (w 0x2c8a543c0dd150d 0x15b45234b7b8496 0x2dfe0fa81ff106a 0xf425cbcc730921)))) (q (q (q (w 0x5f408b4b9f8a72 0x183c61e4bbd80b2 0x20d44548832979f 0xc443b94bd78fc2) (w 0xe844ef4bdb8ef6 0x237c3de43a98752 0xb440ab80f091bf 0x68443440f185aa)) (q (w 0x164a4efc37706de 0xa0e1d781eb0506 0x3e623980f90941 0x2f860e481d71139) (w 0x2a6c06c828f1549 0x25945f682b7046a 0x8d454d873e954b 0x30064ed8bf597da))) (q (q (w 0x2a92601c0d901c2 0xc543bc882b104a 0x2a940f08c00954b 0x1de4415882501b2) (w 0xa744734c13862a 0x123c1eb80f90706 0x23c42358b990982 0x3e4298877f0752)) (q (w 0x2e643bd8679119e 0x130424783a107ae 0x28b43e343a188d6 0xf5c60583a1163e) (w 0xe86260846b091e 0xf5e28b850f105d 0x3182473c5f51771 0x14dc49b83d70d96))))) (q (q (q (q (w 0x13545a985e891e3 0x1dfc5b6823113ba 0x29dc6568493123a 0x203c2f584cb0c4e) (w 0x268c4a1882f09a6 0x1a1418a8aa51966 0x20ac41288f1106e 0x20cc29b83d700be)) (q (w 0x3643a743d79812 0x1eac0ea83d68e9f 0x23c606a8c6a87af 0x20dc4ee8b451965) (w 0x7d45dd874b12f6 0x2dd4111827f04a2 0x20ac41284bb00ba 0x42417d805f0ef2))) (q (q (w 0xa2c4d1880f0556 0x20a42e481d512ca 0x302441983151526 0x1d2e41783d70a6e) (w 0x28b60e5828f12c9 0x76c06d8315056d 0x304c1eb8a2d0e96 0x15c42358a6887af)) (q (w 0x1eac00086270efe 0xa4444e801f01b6 0xadc5f6880f051e 0x140427c89a30562) (w 0x1de4415882513c2 0x320441781d500be 0x1694414474b9062 0x1d2a516c4a7096a)))) (q (q (q (w 0xf5c6048833062a 0x251c53e8b1e87af 0x2844484474b877e 0xe2c1d4874b106a) (w 0x1234247850b0742 0x1eac414883308d6 0x129c25c84b5145a 0xf5c3fc85370ef6)) (q (w 0x1d2c1ed8834945b 0x14dc1d383a11066 0x144c2858a95091e 0xf5c3fc84c1091a) (w 0x97c0a7893a8743 0x150446382cf0162 0x7fc28d80eb0a86 0x19e440788cf0942))) (q (q (w 0xf040318c0b0d4e 0x130429b8779106a 0x22ba031c8290b92 0x19f429b8b1f0536) (w 0x2a542ea83a100c6 0x123427a85130a16 0x28b41eb87f90982 0x18c1778b0c80c7)) (q (w 0x18e1eb87f90982 0x18a1d0c677115d 0x2f9c2c2406388d6 0x20cc50885f502ea) (w 0x29de0de88368e97 0x2c6c4bd880f139a 0x203c3358a7694fb 0xb6a53bcb1b14fa)))))) (q (q (q (q (q (w 0x20dc52184f50f96 0x1dfc59182f9037a 0xb6e56a81e903d6 0x2a7c27c8a7711c5) (w 0xbe40de883713ba 0x2c8c11f827f04ee 0x2b540e381eb16ea 0x1743bc882b104a)) (q (w 0x1d2c16d85f70be2 0x18c23585c90f56 0x20a41eb87f9145a 0xb6e2e8893280c7) (w 0x28ac41985c50e95 0x290a031c46b00c6 0x89a3a5c58517ce 0x5f402b85470166))) (q (q (w 0x8fc1208b748167 0xd0c64681e6945b 0x2d2c41b880f0532 0x28b454d8b3913d2) (w 0x20ac3d5832f150e 0x12ac1eb87f90ef2 0x17c4031882f09fe 0x17242fa88330bee)) (q (w 0x79c06580e294ef 0x23a4017829b0e06 0x191c34c89a508fe 0x1a663fc81091056) (w 0x2c7c0ff8a1916fd 0x904538821f101e 0x14dc34c86a1047e 0x18c41784ff0956)))) (q (q (q (w 0x29dc2e485f51066 0x238234cc3d70ff2 0xf7409884030c1a 0xa6c58f81e70496) (w 0x18c29b83dd94e2 0x1a6441485d1125e 0x17d441983d70ff2 0x24e417c460d8bd6)) (q (w 0xa6c1258b7b0efe 0x20a42e8892f0c1a 0x17ac2fa88330d32 0x3232306c3d70ff2) (w 0xa6c0f38b7b00ea 0x20cc2e2889e80eb 0xcbc23f80dd00ea 0x191c3438689182a))) (q (q (w 0x1eac5218837149a 0x1fe43bc882b104a 0x20bc27f84ab07ae 0x2d9a03ac60d00c6) (w 0x227e2e28699975a 0x18c41784ff0c1a 0xb040f483dc8c1b 0x1d430688330536)) (q (w 0xf5c3fc853700c6 0x53c12d8aa080c7 0x1d61ab821f044e 0xf5e3508cb70d3d) (w 0x12d443d83a510bd 0x5dc22943dd8956 0xb040e3822317d2 0x213408b80b10536))))) (q (q (q (q (w 0x2a12229c05d10de 0x17ec008460d9506 0x1d8429289398bf2 0xa742c8859304da) (w 0x198c32c8665053e 0x220411381c70582 0x3ac306897904fe 0x22141c5838d08a6)) (q (w 0xef452883cf07a2 0x2f6406b87350e92 0x21bc426879b01ba 0x23242598a831016) (w 0x9b63f9885f00ba 0xe3634a86931365 0xe32015c02b0005 0x143c3ec4453932a))) (q (q (w 0x1d265c681ae8c1b 0x5c07b8aab05c9 0x221250cc2ef0532 0x1f6253bc99f147e) (w 0x267c4424a7d837a 0x26ec51f87f30626 0x2a164a487d8947f 0x1ef251fca3f1069)) (q (w 0xc43d4a9394e2 0x28fc64187bc8007 0x20d438f8888954b 0x217c5d38b748e3f) (w 0x1f643e58b829557 0xc4c18b89dd09ea 0x20d40d8887b137e 0x222451f8aa50e3e)))) (q (q (q (w 0x6c4549471f94fa 0x1c7e41a871f10f6 0x28fe18985f51785 0x1c7a53ecb470949) (w 0x984119471f95ae 0x2a4e3c8888884c3 0x1b02552c28506dd 0x67c3ec4b0d8cf2)) (q (w 0x1a141998888963f 0x94612886fc9647 0x1a1459189971111 0xccc3f549978d06) (w 0x2d16542887a8fd7 0x2084155826d12ed 0x1ef43f9885f0e3e 0xdca136ca0f05e6))) (q (q (w 0xb341128275163e 0x217c464805d04da 0x1b443f982f30f7a 0xc5c507871f1042) (w 0x157429688b884db 0x130c22e86d106e6 0x1e741368b1f12ef 0x2aaa136cb45062e)) (q (w 0x1e741b9897704ea 0x1b443f982f30f7a 0x290a4bbca0f0536 0x25da555c4f50bd6) (w 0x2aac5184977963e 0x25dc1b08869115a 0x2734357851b0bfe 0x265c3f5888904da))))))) (q (q (q (q (q (q (w 0x1c7c410866f0f3a 0x26ca136c6d1141e 0x222414d8a2f09ce 0x13d434e8a431646) (w 0x31fc3ec44e78bd6 0x17ac34e8b230536 0xa6c09a88fa8fd7 0xb042c58a3a915b)) (q (w 0x21ec23684910536 0x9b444087eb09fe 0x22222c5c9b309ce 0x1a745218b23145e) (w 0xa6c18047eb8bd6 0x25de038824891f7 0x524357825904ee 0x66c18b81c71852))) (q (q (w 0x2ac418289bb014a 0x23ec44486850536 0x1fac28084f90df6 0x17542f085e30fb2) (w 0x1e743cd84e70b16 0x22043f9886f109a 0x1c7c410866f04da 0x11ac42542598bd6)) (q (w 0x9b444084ff10f6 0x227c547888489cf 0x2c8c34187f31706 0x17ac273869d0536) (w 0x2aca12cc2590fb2 0x17c451682410166 0x27742da84e78972 0x112429c82671486)))) (q (q (q (w 0x1044201886f109a 0x238a2c5c8890a3a 0x17c4120821f03f6 0x27742a3817d047e) (w 0x21bc426879b1486 0x9b444084b90fe6 0x208450782f30f7a 0x174a2f1c4110e3e)) (q (w 0x11ac4488491075a 0x178c27a84ff10f6 0x1f6413688810b6a 0x13fc4e0887a8fd7) (w 0x115421188c90bc6 0x162c3f58267084a 0x22043f9851f0a3a 0x283c17987bd04da))) (q (q (w 0x162e444840304b2 0x10a41b28c871171 0x100c1338633084a 0x18bc500854484cf) (w 0xb7c41d44298892 0x10a431b8285050e 0xc5c2ff829b04ce 0x1e742c589cd187e)) (q (w 0x1ef413688810972 0x2084507866f05e6 0x1f6420182590e3e 0x19e41e442679112) (w 0x1e44348818b0336 0x10a628d842885bf 0x1e743ec82df04cd 0x18dc21486c484cf))))) (q (q (q (q (w 0xdcc4fe86130c66 0xc1c09688b885bf 0xa6c507879d06be 0x882214c267071a) (w 0xe2c37e8593038e 0x1741e9856f07a2 0x1124230885f0ba6 0x17fc31986370b6a)) (q (w 0x2944e686af0a3e 0x2c8c19988691112 0x2e3c4fe8373062e 0x220425c87f30f3a) (w 0x19bc17987bd04da 0x96438f8821141e 0x10a4133838d0536 0x1184516885e8443))) (q (q (w 0x13d452189dd0c6e 0x273428d847109e6 0x222418b88690c32 0x4d44568c7f0616) (w 0xe3421482211366 0x1ef43f9879d0536 0x2084507866f05e6 0x1f6413382590e3e)) (q (w 0x9662fa86988443 0x221427a82678b8a 0x1d84051824b18ee 0x8c43ec8b83025a) (w 0xe341838b8f060a 0xd8c3f9879d0536 0xe3650784030442 0x14042a3817d0dc9)))) (q (q (q (w 0x147428f844d0e7a 0x1a72214c6050eba 0x139a226c68909f2 0x151c2a184170a3a) (w 0x27743f9886f109a 0x12e411086cd1112 0xbcc3de826d1102 0x28b422844f3941e)) (q (w 0x31fc4d984110be2 0x13cc0be81770fb2 0xd8c3f9884d0f36 0x22244ee829b071a) (w 0x220425c82210d9a 0x283c17987bd04da 0x22740878b3a89e7 0x3b41498ae1044a))) (q (q (w 0xb4428e85d704aa 0x7ec64d86af059e 0x21343cd84f30646 0x222434287f310de) (w 0x220425c82210d9a 0x19bc17987bd04da 0x95638f8821141e 0x1f62229c65b08a5)) (q (w 0x18d422a89b3026a 0x114c18283070c32 0x16d42e288c9110a 0xd9c1b187f304aa) (w 0x283c11086cd071a 0x29da12ac5eb0536 0x1a6c3ec89bb13a6 0xda43f9825509ea)))))) (q (q (q (q (q (w 0xc1212ac221141e 0x1d8424881bb0cba 0x50c4d98131085e 0x26ec0a48c7f006e) (w 0x293427a887b0fb2 0x220414d82551486 0x283c1b4836304da 0x1b344448685071a)) (q (w 0xa7c47642218442 0x884189883484ab 0x1a244f5824684db 0x1b9418283d70452) (w 0x2e343c48bc5062e 0x26ec0e3827d0dce 0x1e6c00086910fe6 0x20d414d886f109a))) (q (q (w 0x1c7c410866f0442 0x1ef2136c26d0a6e 0x21343cd826d06a2 0x20d438f882110de) (w 0x1c7c588426d8442 0x233453b43678442 0x132c28789bb0fe6 0xd9c3ec826d1102)) (q (w 0x2e0c18b89be84db 0x1a443ec87f314ee 0x42413680031112 0x9b6110883506ce) (w 0xb021b3c5f5183d 0x20d4189829b04da 0xdc47042218442 0x9b620088fd026a)))) (q (q (q (w 0xe3611089ef1015 0xe34229c1d50fe5 0x13ce110880b071b 0x266445e853d1269) (w 0x14f63f982211016 0x55c0558025182d 0x44c08c835906ba 0xacc14782b702fe)) (q (w 0x884229880a804b 0x1fcc46489928227 0x17ac6048885074a 0x256401186490d3e) (w 0x424426879b0522 0xadc23b82b1051e 0x44e110880b0226 0xb420d81cf0e9d))) (q (q (w 0x26944f486a50562 0x2d3427f86490d0e 0x21343cd811310f6 0x14f4110880b10de) (w 0x21343cd82808227 0x1ef4110880b10de 0x2b9a089c4f30226 0x44c3cd884d10de)) (q (w 0x44c110862c8227 0x73e48b82de8227 0x222459185eb0d9a 0x1e744ee86a10d4a) (w 0x73a140c113106a 0xccc08988350f3a 0x73e3ec8113106a 0x1cbc16fc0db0e45))))) (q (q (q (q (w 0x1a1429eca3909e7 0x1e6c0e7858b9112 0x884405886f109a 0x162a0e7c7bd0972) (w 0x21343cd81cf0d9a 0x1ef4110880b10de 0x2ada0e7c113106a 0x13e40e785eb09e6)) (q (w 0x21343cd84b90502 0x1f64110880b10de 0x11ac44741cf8f7a 0xf761ee85f90b17) (w 0x13041ee83df0501 0x11ac260848c8503 0x221414081ce87bb 0x2ce454941cf8fb2))) (q (q (w 0x44c41a879d032e 0x44c22187bc8227 0x202c3ec81cf10f6 0xc5440541138442) (w 0xcb41b641cf8442 0x44e0e781128503 0xdb62fa85c512d5 0x202c08989010fe5)) (q (w 0xa1c43441138442 0x2a921efc37106ee 0xf7c0cd89fd10d2 0x1ad401882b68887) (w 0xa84182403181c2 0x1e7422140e1865a 0x1f6408988810da2 0x44c54288808bc7)))) (q (q (q (w 0x6c42f188348c0b 0x178e3de860510f6 0x202c18a845312cd 0x21a2229c7bd0442) (w 0x1e7425e855f08c6 0x2204229887b0da2 0x22e41b946058226 0x1e7425e85590a5a)) (q (w 0x2204229887b0da2 0x2202302c6050226 0x114c43d81130c1a 0x114c58f860488a7) (w 0x178a229c1131102 0x114e110845305f6 0xa9c2f1c1b7060d 0xaa40db4605802e))) (q (q (w 0x18144ea83050606 0x181634886c10d86 0x2322306c07506b9 0x424437860d088a) (w 0x1f640cc834f107a 0x9f4089888108a6 0x1fcc110880b03aa 0x22244a48002888b)) (q (w 0x202c41e8109088a 0x2204229834f0442 0xaca001c7d90226 0x36460044459806) (w 0x21bc426879b0c33 0x2204265887b0062 0x202c25384530226 0x1fca316c1cf0442))))))))) (q (q (q (q (q (q (q (q (w 0x18be110880b117a 0xa3409082f11041 0x1e7445c862f02de 0x15640e782211016) (w 0xc41a81a50da2 0x44c440862d08a6 0xbc41c688208c5f 0x118c434862f06ea)) (q (w 0x6943ce894f0da2 0x44c4408453106a 0x202c28b81cf0c5a 0x1462001c0030442) (w 0x13d4110880b039e 0xf7443d41138fe6 0xe22981130006 0x1a14089c3150a79))) (q (q (w 0x8863408776839f 0x32fa1c6c3130efd 0xf400a8c0b0eaa 0x1daa229c04d0f16) (w 0x1dcc5ed84530056 0x54009800b0efe 0x23bc2358a7c88a7 0x114c5bc8cbf0362)) (q (w 0xc5c196877f0cd6 0x241c3d0822105d6 0x2c02480130542 0x24c026804b002a) (w 0x8863bb809d0136 0x273418e88f50ef5 0x127428d852b0f42 0x12ac25987950ece)))) (q (q (q (w 0x2c02480130ed6 0x19bc0268047002a 0x178a229c4a70442 0x1e844e683171292) (w 0x196432986790a36 0x12400988db093a 0x129c110866f009a 0x13841ee451988a6)) (q (w 0x236c24e86790a6a 0x114c28c8a670a7b 0x2c0248013094e 0x114e04d804d002a) (w 0x26c02680490a79 0x14f618989988a33 0x1340248a230a85 0x13fc00e45e388a6))) (q (q (w 0x4c00585190ed6 0x740b985e3002a 0x47c00a80130016 0x20fa08fc0470092) (w 0x1e8449f89cd062e 0x127428d88db0cf2 0x1daa28cc04d0092 0x4c00e851909fe)) (q (w 0x1b0a28cc0150016 0x19bc28c45e38d9a 0x27dc11145198442 0x4443b783e917d2) (w 0x12040e3838b005e 0x119419782c108fe 0x236c250876b0cca 0x1e043c58a8d0cf2))))) (q (q (q (q (w 0x5f40b9809b008e 0x1d7c2a0844902ee 0x12424e851b0a86 0x8842298519009a) (w 0x5400e811f197e 0x12121f4c00b0026 0x236c250876b08ca 0x5400580490026)) (q (w 0x19e45464485809a 0x1d7c1f48773090a 0x127428d854302e6 0x7404d804d0092) (w 0x47c65f800b0026 0x47e28c8453002a 0x27aa1f4c17d1425 0x25740948a4309be))) (q (q (w 0x1c34372817f0f02 0x5f401e825b0612 0x13fc19781770f16 0x47c25f876b08a6) (w 0x2c009801d197e 0x196c5864129802a 0x2a3430786cd13f6 0x7fc3ce867d094a)) (q (w 0x13402580490ede 0x1dec0b982210136 0x5400e875f02fe 0x1216235800b0026) (w 0x4a418b811f09a2 0x88433782d305aa 0x2282094c015197e 0x4a40858221062a)))) (q (q (q (w 0x1e7226fc015197e 0x1e6228cc79912de 0x2a243ce83e112de 0x1e043c5822303fe) (w 0x1462316c2210096 0x146602585c50b7e 0x168432585691599 0x1b9437a87390776)) (q (w 0x22d40ff822504a6 0x8843c0878b007a 0x268412982248c5f 0xf840e68be91606) (w 0x18bc3ce896f0f32 0x2b043b785190c5a 0x1e2c1e184bf0ed6 0x114c08f804b0f02))) (q (q (w 0x740bb817d0cde 0x884076800b0026 0x32fc094810f0216 0x10bc4e041cd802a) (w 0x1292316c5130292 0x1e74242867d14da 0x26ec0e389690446 0x11ac3c3804d0092)) (q (w 0x134411089f70ede 0x740bf877b023e 0x5465f800b0026 0x12142858b56890b) (w 0x1dcc0e684d10c5a 0x1d7c094810f09be 0x2c009809302e6 0x43e00a8cbf023e)))))) (q (q (q (q (q (w 0x2dd44b482510445 0x113c625812980ba 0x17458d83d3079e 0x27041c5876f13ee) (w 0x32fc0058013003a 0x1e1c1108453002a 0x1e620e6c11f097e 0x17242e1825184ca)) (q (w 0x142c3af444f8026 0x540058013039a 0x121602e8a4e839b 0xc0e3844f0ede) (w 0x137e32c867d0582 0x13d42a1851b094a 0x1e1c235804d0092 0x114c65f811f097e))) (q (q (w 0x2c009801d0442 0x32ac3cc462f802a 0x19f4001848504ca 0x113c0e382210026) (w 0x121448482508d33 0x113c0e382210026 0x16cc48f879884a3 0x9443ce860f13b2)) (q (w 0x129429a89c10716 0x1240e3844f0d32 0x11ac04d804d0096 0x32fc08f84bf0f0e) (w 0x26ec2d9c62f002a 0x2d920e6c1cd021e 0x129433c87a1063a 0x12427a85430a36)))) (q (q (q (w 0x11ac65f8221009a 0x54009800b0efe 0x2704217807a8c5f 0x74317875f0292) (w 0x114c00a800b0026 0x6ae04d80930356 0x1df2217c3150ee5 0x18be3c0878b007a)) (q (w 0x146c3a986790949 0x124009854313ba 0x114c02680150016 0x1a6434b81128d33) (w 0x1e2c01e842f0c5e 0x2c009801d0f02 0x7343b98c2508d6 0x47c25f878708a6))) (q (q (w 0x44e0878015197e 0x1a0c32b83330bc5 0x2d3434c851b0ea6 0x4c27f8bdf1672) (w 0x6c43bd80150016 0x10be5f48b12839b 0x44c3b5810f0399 0x2c009801d197e)) (q (w 0x146427341cd802a 0x290c28e84170ede 0x139e27f87810f16 0x2cc581815b085d) (w 0xfac0e385b50ede 0x11fc06e838b0582 0x129433284650902 0x112427387530cf2))))) (q (q (q (q (w 0x2f7c2a3832f0a36 0x1e2c02481cd09fe 0x43c02680470f02 0x44c3b5811f09a2) (w 0x32fc110866f08a6 0x540058013003a 0x24140ea876e821f 0x43c3b9822101be)) (q (w 0x2c00981130ed6 0x269a087c015197e 0x2d0c357411388a6 0x13fc0598a7315de) (w 0xb040e3876f0a32 0x134408980dd17b2 0x1e043c5803d08ee 0x19bc2298cbf023e))) (q (q (w 0xa4c32786490516 0x43c1468773052a 0x4c00e851f0442 0x26ea089c0150016) (w 0x1e1a0adc02f04a2 0x11ac25f84a509be 0x12428d811311de 0x5465f811f009a)) (q (w 0x884087828d0ee6 0x44e04d8093013a 0x1e1c24184bf11dd 0x24c08a8053004e) (w 0x29e2029c09d0136 0x26ec3c3844f04a2 0x8c01788ef097e 0xfa4539805301ba)))) (q (q (q (w 0x326c35883250592 0x2c009801d0226 0x114c00a8cbf023e 0xa4c32786490cde) (w 0x43c1468773052a 0x26c049809d0442 0x113c2c0879880a7 0x56c3ce89bb0ada)) (q (w 0x199c21b802d005e 0x1e1c268847708d6 0x32fc08f8781007a 0xa54149864d0516) (w 0x1a4433c828d0ee6 0x2c00980530ea6 0x44e110810f002a 0x27433385e70465))) (q (q (w 0x30d20adc28b002a 0x23ec199815b092a 0x12fc3b581b10ef6 0x1dcc65f811f0226) (w 0x1d4c3488679051a 0x54005801300a6 0x6aa089c221021e 0x269c477877f02fe)) (q (w 0x7465f864f0226 0x114c00a800b0026 0x26c049809d021e 0x5cc316840e82b7) (w 0x56c47d85b30bce 0x199c298875f1376 0x269c477846b094a 0x1d4c33c86910226))))))) (q (q (q (q (q (q (w 0x193c146877300a6 0x134024810f0516 0x88404e809b0126 0x2c009801d08a6) (w 0x47c2608053802a 0x87c0558222821f 0x1dcc179811c8157 0x44e0cb80470092)) (q (w 0xc4415987490561 0x1e043c5803d051a 0x54009800b0efe 0x2208ec2210cde) (w 0xa54240847f005e 0x1e0401e864f0526 0xc4c474411f8442 0x1e2c06680e30e06))) (q (q (w 0xc4c52d415b8212 0x56e27f815b0357 0x114c27f831313d1 0x74087876b0efe) (w 0x73600a800b0026 0x7340ad802f0355 0x42408e811f05a6 0x43c3b584ff00a6)) (q (w 0x4c00e84530efe 0x88433780150016 0x19e454584a4823b 0x11fc4f4846506a6) (w 0x1dac27f804d0092 0x4c00e8453021e 0xe3208fc0150016 0x56e00a80130016)))) (q (q (q (w 0x2f1c47183550235 0x2a6c35286870836 0xc6c08f815b169a 0x1dfc000811d0632) (w 0x19bc3c0878b007a 0x13fc02984530442 0x4c00e810f0ed6 0x186208dc0150016)) (q (w 0x1e043c5803d0062 0x14c3af811b0226 0x4c005810f0ed6 0x44c18a8453002a) (w 0x2c029875f0236 0x492018c013002a 0x12426281a505e6 0x1974472403d808e))) (q (q (w 0x1b3c60c84a50cca 0x4c3a9852b0cf2 0x13400a800b0092 0x1244d74047833e) (w 0x1aba029c04d0096 0x17fc4ea865d13ea 0x1e7433e8053094a 0x130c3c389f7090a)) (q (w 0x71c0268049093a 0xa6c3b786850582 0xc401e8cbf008e 0x543af82210cde) (w 0xf63bd800b0026 0x540058a1f03e1 0x2bd2025c04d0096 0x7fc2df821f0da2))))) (q (q (q (q (w 0x240c2ff804b0006 0x1dbc01e851b0d5a 0x24c16081c70d0a 0x67c023829b0d4e) (w 0x5400580130ebe 0x88433780310ef6 0x14ac55387a08017 0x1d9c262849d0a36)) (q (w 0x134024800b0362 0x2e01882210cde 0x127428d8b6b0441 0x19e43d0804d0092) (w 0x23bc25e846b18f6 0x24c04e809b0016 0x240c41f40158062 0x146c0db80150ef6))) (q (q (w 0x12f463d849d0cf2 0x124009894908d6 0xc4110866f009a 0x27404d800b11de) (w 0x5341ac400b8126 0xa3445e876e8027 0xc54110800b0ee6 0x18c2005c00b0ee6)) (q (w 0x1a4458640158bf2 0x172c00140318666 0x11e2cb83c0807b 0xa024c56d0005) (w 0x183c001404b8ae6 0x14e2d48002809b 0xa049c5af0005 0x16b4001409b8b56)))) (q (q (q (w 0x43e2cb8210813b 0xa089c5cf0005 0x19fc001411b8b9a 0x47e2cb85d2823b) (w 0xa0a6c67d0005 0x15d4001415b8cee 0x6de30480028357 0xa0e6c6110005)) (q (w 0x82c00141f1877e 0x83610680028417 0xa104c2090005 0x25bc00142119222) (w 0x9464a080028443 0xa164c9550005 0x165c4644353940a 0xe3655e800286ab))) (q (q (w 0xa1dfcb2d0005 0x289400143c1965e 0x103e587800287d3 0xa217cabf0005) (w 0x2d7c0014437969e 0x114e4a88002889f 0xa232c9d90005 0x2ff400144959322)) (q (w 0x139e5ff800289bf 0xa28ccb610005 0x244c001456d9752 0x15d652c80028ae7) (w 0xa2c0cbd50005 0x1a8c00145a9928e 0x115e22b80028b57 0xa2d6ca170005)))))) (q (q (q (q (q (w 0xba400142d785ae 0x116e22d800285d3 0xa2d7c9c70005 0x128c00142b5856a) (w 0x19603280028947 0xa2d9c9310005 0x13dc00145cb96ee 0xdae1b5800289ef)) (q (w 0xa2e6cca90005 0x22bc00145cf948e 0x178e4cd80028ba7 0xa2f3c59717ad) (w 0x278c00143a18742 0x183e5e780028c13 0x2862001cac90005 0xcec36245978b2e))) (q (q (w 0x2bf425046118c26 0x1dac35b87ae8c33 0x3152316c00b0362 0x1024348829b0cf2) (w 0xffe005840b07fe 0x17ac2c985f50eb1 0xc444f786a5038e 0x13d43c183ff0ec6)) (q (w 0xe241c187af14d2 0x1d4c0d8876b070e 0x3021ffc62d0016 0x12fc24d462d897e) (w 0x147c56585428c5f 0x195e03c880e8c9f 0x268433bc3bb15b5 0x2f7436f82d50e4a)))) (q (q (q (w 0x7fc10f822304ee 0x307a33ec6750b7e 0x98c107467f83b2 0x28e00580a28d2f) (w 0x21d234cc00b10d1 0x2c4ad469b8016 0x1ad600588b88d47 0x1e4235bc00b0e75)) (q (w 0x2c48d47038016 0x1c8e00588968e3f 0x152a397c00b11fd 0x2c52f454b8016) (w 0x1cf6005883a8e77 0x102a1c3c00b070d 0x2c204440b8016 0xe2600583888813))) (q (q (w 0x24b21c1c00b0705 0x2c4e147498016 0x1d560058ad08e9f 0x2dca229c00b08a5) (w 0x2c4fe475d8016 0x1d9e0058a268ec3 0x322204cc00b0131 0x2c3d7476f8016)) (q (w 0xdae005836a8ee7 0x31522e6c00b0b99 0x2c1e447778016 0x1dee00589de8793) (w 0xea23bec00b1945 0x2c4dc43a98016 0x1e1e00589848f03 0x110a1efc00b07bd))))) (q (q (q (q (w 0x534333400b8016 0x474175444388d6 0x88c11c822485d7 0x58406180a28473) (w 0x6ba061c37104c6 0x75403a40138026 0x1ba20d7c30f06ba 0x1ba603080730dde)) (q (w 0x272c1b783350edd 0x1bbe34c8306866b 0x1e2e36080c70e45 0x1afa3c8c4bf0421) (w 0x130405e4795809a 0xbbc14c82be8f33 0x1e6e3c082c0857f 0x19ec2cb479d88e6))) (q (q (w 0x1e860c786b48b2f 0xa7c00e4335866a 0x1e04243401d853a 0xc5c3fe448788de) (w 0x56c02686c08f5f 0x2db428989c08f7b 0x1242e747d99032 0x2c245b645cf807a)) (q (w 0x1fce55c87ee8fd7 0x181a222c3150889 0x142c3ec480b84be 0x20d60e389a29043) (w 0x44441dc25b0439 0x1b9c27982b71602 0x21143c9827d06ba 0xade0ea831510ce)))) (q (q (q (w 0xebc118c2310815 0x270409887d9060a 0x1f2c3ea81f3121a 0x24d443b84f5065a) (w 0x21fc45e89670516 0x20c40ea8315133e 0x1c0a15bc7b9056e 0xadc3f7440b8ec2)) (q (w 0x22f215bc7f3103a 0x9f40d744f3980e 0x219c17888310fde 0x16dc4b5483d8212) (w 0x212e18a85f503c6 0x1fba2ecc83d0bb1 0x207407f85d90b7e 0x16ba41ec2b70fe6))) (q (q (w 0x19560f884c70caa 0x195442d85c30bb1 0x17242ec465581fe 0x21fc032885b0fde) (w 0x207441e80ff0caa 0x1f522ecc2b70fe6 0x20f635a86558502 0x20f440e484d81f6)) (q (w 0x246241ec05f0002 0x29d242fc2f1023a 0x2ac13b80550522 0x87c11188bd035a) (w 0xc543f7810f03aa 0xb840fa885f0b7a 0x52c19b82f1109a 0x17c000883d013e)))))))) (q (q (q (q (q (q (w 0x20f20a5c85b103a 0x20f63f982b70bb2 0x114a42fc4cd0241 0x87c22285bf0516) (w 0x217c43b865504ea 0x219c422879303aa 0x7d40c780950296 0x213441e833705c2)) (q (w 0x17c2ec800105e2 0x1fbc15b87f3103a 0x63e45f887e8297 0xade0a58ad7100d) (w 0x52c40383430ff9 0x220c3358000866f 0x215bc2b7066e 0xadc40e866f193a))) (q (q (w 0x13da000c14b100e 0x24dc38143378226 0x418987d51062 0xbcc0cb80988bb3) (w 0x19560a588070002 0x29c1148ba70489 0xc5c18d8a1b060a 0xa6c37389990f12)) (q (w 0x1954418827d0d22 0x408488670f26 0xadc40e87ef0bb2 0x2fea000c14b100e) (w 0x1241f4858f04c6 0x13341b540a78b9e 0x600087d4856f 0x2641b781a10e3d)))) (q (q (q (w 0x1b14023804c8343 0x76422045d98936 0x19560a684f68883 0x1241c583cf0772) (w 0x20844e0471f807a 0x172402e871f1296 0x43dc885b14c6 0x124238fc03d0fde)) (q (w 0x1c7c1d3894b1042 0x52c4038be508de 0xebc00e471f807a 0xf438f82c10b22) (w 0x760a588070092 0x216a38fc14b1715 0x15bc16d87f3890a 0x124428587d90bf2))) (q (q (w 0x20862df80010f72 0x11bc41083a70fe5 0x16fc38f81c717ca 0x2b5c32b87ef003a) (w 0x52c403834f0faa 0x1fba00ec0010f72 0x7443f85f51152 0x214c22084908fe7)) (q (w 0x1fcc0ad846b0ba6 0x17d453d829b0fde 0x201c3ea801d10fe 0x13d44e044418296) (w 0x1a743f9c38b0ba7 0x220c410c6850b0a 0x21fc2fa8a7b0882 0x7638f81c7003a))))) (q (q (q (q (w 0x216c21b8561066d 0x29ec2fa867f114e 0xcde0a687ef10fe 0x20641c585fb0ae5) (w 0x1a4c2e4805d079e 0x13dc33383b9086e 0x12401e84730272 0xb040a6833717ca)) (q (w 0x7443b84b30536 0x2b5c00087b90fde 0xc200ec14b100e 0xc942ff88830d9a) (w 0x7fc0778b37118e 0xcde00087b90b7e 0x1b3417e840b0c09 0x89402b86de85fb))) (q (q (w 0x19e417e440b960e 0x14433e44378666 0x71c11184850156 0x1e4c19b829b0582) (w 0x16fc0ff8867108a 0x43dc87ef003a 0x52c4038ad7103a 0xcde18e8aa8803b)) (q (w 0x43dc807710b5 0x110600e883104fa 0xe9c243889513b9 0x21dc189844106d6) (w 0x1ee400e88310362 0x7d40a588070002 0x1a3c3334561807a 0x252c243829f1032)))) (q (q (q (w 0xe9c4ca836b0bc6 0x7441881b110ee 0x52c40380010f72 0x11940ad803d0092) (w 0x7d42b088830882 0x267c3f744418fde 0x20c4189844110fe 0x312c10f4441803a)) (q (w 0x11040fa827d0b7e 0x74418814b100e 0x7458844418fde 0x121e000814b100e) (w 0x26ec3e58b8317c9 0x6f444189dd09ea 0x1b9c43f8317090e 0x1fbc2df899d0faa))) (q (q (w 0x21dc0a588070626 0x1ee400e88310362 0x4e43ec44878002 0x63c01e8be509be) (w 0xbe40de811d1106 0x283c24384410626 0x20c40d888771376 0x201c00087b9003a)) (q (w 0xb6a000c7d50296 0x4c169401d8092 0xa3402f89ef0566 0x5840af890e8027) (w 0x57e36681a08297 0xebc40988c10b25 0x115415a41618cc6 0x68639186c8831f)))))) (q (q (q (q (q (w 0x13e4280820514b9 0x252c628420593ba 0x112c28085468567 0x2fe42808bca856b) (w 0x10fc2ce42db959e 0x12ec58b44418876 0x17c2df84408897 0x22f43f444878fd2)) (q (w 0x121e24383150c9a 0x158625584ff0a81 0x1762225c5c90895 0x16c418b852b0d96) (w 0x1cec07580ff102e 0x121c235814d0a56 0x176638888728b63 0x12bc00088630b62))) (q (q (w 0x1ecc1e184a7096a 0x17c21c843b0896 0x19f602f87108bc7 0x10e42608bc10a81) (w 0x132c2d8467f887a 0x19f4439867f0002 0x1a4417445b18716 0x121c02f871110e6)) (q (w 0x19f627f8b1485d3 0x16c443182e90002 0x112c3d985e30796 0xf0c21d84390b92) (w 0x16c62e18a4a85d3 0x24a174c2e90fd1 0x1cc22f1c14d03e2 0x19fe00d80190022)))) (q (q (q (w 0xc238fc4ab1629 0x1c0c36687610c26 0x27c04a873c8063 0x132626480008e07) (w 0x20cfc19f0001 0x132c00046cf8d9e 0x1b4636880008997 0x22a4c5490001)) (q (w 0x664000419d833a 0x143e28780008333 0x2365c6cb0001 0x143400045118a22) (w 0x116622c80008a1b 0x2295c52b0001 0x14a400045278a4e 0x14be29780008a53))) (q (q (w 0x22a7c54f0001 0x1534000452d8a5a 0x117622e80008a9b 0x222fc45f0001) (w 0x1544000446388c6 0x154e2a980008aa3 0x2267c4cf0001 0x131400044c38986)) (q (w 0x12f625e8000898b 0x20d2c1a50001 0x142400045078a0e 0x149629280008a13) (w 0x20c9c1930001 0x63400041918322 0x69e0d38000831b 0x20d1c1a30001))))) (q (q (q (q (w 0x1554000455f8abe 0x15662ac80008aab 0x22adc55b0001 0x157400045578aae) (w 0x14d629b85348003 0x6a228ac5370a29 0x14dc26841a98a6e 0x14de04b878689a3)) (q (w 0x18422aec50b0c81 0x11542f246118d9a 0x52e0b1814a8bcb 0x2ef20b1c3131669) (w 0xbc419a44b7896e 0x190626685a4866b 0x54a17ec33305f9 0x100443241538ce6))) (q (q (w 0x9b6285826c8ec3 0xaba242c5c10909 0xf405342af829e 0x133c0d2855e814f) (w 0x1ad40e686388f0f 0x5940d387938146 0x16c23dcc5550abe 0x12bc3eac43b0872)) (q (w 0x20ac0d887b28fb3 0xaec57482ef0fdf 0x6f455648078532 0x156406285549027) (w 0x20660f8862e818b 0x15521b5c4c906d5 0x1c4240ec4590a1a 0x141c24648318cd6)))) (q (q (w 0x2cfa422c46d107b 0x21cc422867f0cf2 0x207625e881d1062 0x21ca422c1e90e61) (w 0x14ac439484d9062 0x112a42dc66b10a7 0x214a42fc43b0872 0x207442d88538e22)) (w 0x216e35a8962903b 0xf9a220c5630881 0x14940f884e70752 0x432c45d0992)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9445732883617782431840),(1,855785096552431718),(4,163423802475811881415342080004),(5,140750441873565),(8,128657491853445),(9,193138595802898950013824966662),(10,9445804951658792001744),(12,128657491853459),(13,128657491853475),(14,1062975420436652134),(18,16118674494075822108845906928278339590),(20,207993875130454222513822081030),(21,954832945695694908),(24,17114341533),(26,1026937276964839561),(28,990900230655549573),(30,15638241382),(34,531481937547378695),(35,13423403111),(36,15369789542),(37,15772442726),(38,17114718310),(41,9076870068534930620518),(45,6678189785673315573801),(47,974901),(48,9740205143287027277828),(49,864777446627999785),(50,9408870912419739934822),(52,905319193217540233),(53,83572548509828),(54,8560262138234951311496),(55,109961364447364),(58,17281911249664150295023735497784827928),(59,328789163828887577),(60,12953501750),(63,71335183677961896250147016),(72,116561655931021),(73,9076843043636752203878),(76,140200686059680),(77,9076870068534930358374),(78,1071984267951915110),(80,100617461989529),(81,11678236816),(83,9408902453010965643366),(85,468396903785332753),(86,3579082729846030344201),(89,257520848017082000808675057681),(91,120956816408721),(94,972878686864162969),(96,70126147119328882098487448),(97,77378373754333815217905815),(98,9445732885817342435424),(99,1153052362330144913),(104,100065961246871),(108,46733271146515),(112,137451906982058),(114,1026937271796375576),(120,84024698142543592942665746),(121,1252030385236410391),(122,106114617524378),(124,1108004268877750419),(128,1031445275242553477),(130,100616992120976),(131,819742003801809042),(134,31433584114150981452881941),(135,95668720124007),(137,15638012006),(141,128108474212454),(142,16577388646),(143,128108407095399),(147,1153052362061488304),(148,2109551359485972014285803252555792),(156,1794195),(157,41543364900654399406619107127794524306),(158,486444290798067732),(165,101167351996575),(166,2023526),(168,905332938588864564),(169,571991241227755547),(172,436899747295649815),(173,17114783846),(175,1148524020201029785),(176,8449568150896902185082),(177,53330676359193),(179,12215214247),(186,486445941139406884),(193,193137990638882247014325813254),(195,237708063957665923211175526406),(196,954863736584831028),(198,88521357631584),(199,9445881513400400945254),(200,88521357598816),(201,106113677910112),(202,130299040931881),(204,88521223381088),(206,88521223315552),(207,106113677893728),(208,9408965512754617893008),(209,88520954880096),(210,106113677860960),(211,106113677795424),(212,7084274890716363227233),(213,15235047526),(215,257520545269014686893959618584),(216,5704785945),(218,445886603035172886),(219,16040943718),(222,1148535015250239645),(223,35737685008404),(230,16040452198),(231,38386973792431834325524486),(233,8560226109437932511365),(239,3837377684775725506565),(243,8449473576405178662976),(247,15302295717),(248,13490511974),(249,137451906982042),(256,10846928735012546469922),(257,6174646332),(258,314466089307601593394115518470),(259,8449428540408032542774),(260,96218475946086),(261,100616522457190),(262,100617059360870),(263,100067236438178),(264,972892981723054182),(272,125907571621990),(277,90067187386776791959224332),(279,117108257054773),(280,129204093075588),(282,5704884284),(284,468407899102953480),(285,67074236227621),(293,125906229543045),(294,6778748993),(296,8560262138232803868774),(298,959366236768223379),(300,57181383393321),(304,128654740119714),(306,1031423831544315944),(307,6778748969),(309,8449631200742399557786),(310,120410818781341),(313,4523291815260892398415288331763778),(320,869295345208893593),(321,8707894644215914078341),(331,14757638481938244452370),(342,1159776239023060614091099775593485391796158468),(343,572022027553349663),(345,76775349866223328952877182),(346,436897547534540832),(347,8449568162992671105126),(351,1031424932129742981),(356,1031441426146426982),(359,34088551759894),(363,1044943977483362406),(365,8032096675654088038385333802631174),(367,32988905807877),(368,855785096552431766),(369,9076667383459068944550),(371,98966516015165),(372,5302198325),(373,7010587004609114587238),(378,29017208250474767954673670),(382,17114775745),(383,8523710517),(384,140200686010538),(385,12752076954),(388,14794640053176776130566),(403,131403854700709),(407,414379549934166035),(410,1153027619761168537),(411,4685932398172464185399),(422,7084410011900531949695),(424,29319329115003569402224646),(425,9445881498006969516134),(426,13422633063),(429,954846692409614360),(435,55531042054180),(437,8449568162992670687328),(438,55529364070436),(444,89070240825411),(447,954846689792385077),(449,108312768168068),(450,109412279795844),(451,116009349562500),(452,124805442584708),(454,40878588658308655252281199112474664996),(461,11953868503918762827780),(462,11953940561512800755716),(463,11953940565911115702276),(464,1148547111690059878),(466,1062975420436652185),(468,1053962173867958469),(472,1026937276964864197),(473,954875284611965060),(474,1026932878649892996),(475,1026937276964839556),(477,21878079559),(478,21878325319),(479,1071984266945257574),(480,1071967224515027046),(484,9445881521099733450896),(486,12027673496811200872456),(491,15053092656633082298428),(492,8449581680390435315910),(493,6913040425),(494,14765695129),(495,140750441873568),(496,31435797948646747076239365),(497,633895425966095133299619405969),(500,9408902454660233035878),(502,4353845966650059710486),(509,14942340130748496445506),(510,14497259716),(511,729663412841750553),(514,9224425985282399314074),(515,1157531219925573796),(516,120407396073604),(517,1159744929389318352770362647511200806327173126),(519,1062975419631042662),(522,436900846807654432),(531,8191327206726605135913),(532,1416248423091947456284086491555451633177665542),(535,1062975419899781222),(539,2089153),(544,531481937547403343),(545,1126024165952208998),(546,3136297809588999569414),(547,26642808903),(549,360328107062009881),(550,7248552027),(551,972888032712745062),(552,1416241615949024695872086655212401595296907270),(553,7121267469050499432550),(555,140201826738278),(556,14027432032),(557,140201223004262),(558,14027399264),(559,114912455172192),(561,14026940512),(562,140203102093414),(572,1126035161941237907),(573,130307899932826),(578,3800358072196287201305),(579,6912860213),(581,1130529415317094613),(586,129757741351014),(590,122060287819926),(591,122060287697043),(593,1153061708111528038),(596,454916894383218748),(603,436889297707253777),(606,14564368480),(609,14564270176),(610,14563876960),(612,119311307448416),(613,119311307055200),(615,119310501748832),(616,977397680794959969),(623,1108014716520022118),(625,1108007019066622150),(626,69826907758642),(627,15772229734),(629,9076816020391130185906),(633,59377654865961),(635,74357498213472275128426598),(638,468429892825489444),(642,262472305979671137239970709570),(643,121510733455456),(644,121510732996704),(646,121510330736736),(647,121510330343520),(648,121509793472608),(650,995415378645057633),(651,121501739647029),(652,1031434827801575526),(656,1765463836863447070),(657,1576329145188302878),(658,14967070816),(659,140202699612256),(660,122610244640864),(661,17114587232),(662,14966579296),(663,140202699120736),(666,1144036915529629793),(667,1144002826306986102),(670,4362412064),(676,122610379333728),(677,106115691372688),(678,122610378874976),(679,141302210764896),(680,121510599204960),(681,141302076940384),(682,9445732885817342951520),(683,8191345279406278180960),(684,9445732885817342558304),(685,9445732885816805687392),(686,122060489269405),(687,9445723876418527690848),(688,53332622876752),(691,8412706206641659904141),(694,855784545454309478),(697,1062977070777794662),(698,1071984269831250022),(699,129203757678755),(704,4990047234988153631631546293608501),(705,125351573872676),(707,125908578640005),(709,1053968221383336093),(715,9408663735839751299175),(716,382838957232431129),(722,125908578640073),(723,15369674953),(724,945866434948571238),(725,4706078642234687327234302426398822),(726,999917878022160486),(727,1148542163283918950),(728,3726638666391151517766),(729,828762947690086502),(732,486445391383535689),(733,495452590638030889),(741,959377233830682726),(742,8707894635969509474406),(743,140203101831270),(745,14295793757),(748,17046618191),(753,1044959371854135398),(754,1153052361860161737),(755,1026926275405340736),(758,7181475932),(761,468429893161033796),(770,1153061708849725596),(771,1648386740300103726),(772,77077581307605190771515494),(774,2109608306843768346560514587131928),(775,1153061708849668198),(776,140202632290479),(778,138004078960837),(779,1126035161940902035),(780,74356907845604322384740498),(787,959367336481202323),(789,9482693894969058492552),(790,8560320691627378655384),(791,9076798000494458511558),(798,9408965496809148965054),(800,125908377215129),(801,2576168112700570624422408457125954),(807,38387896309796549945917471),(810,8560307172580883996774),(811,12214337590),(820,7379557918178792431769),(827,98531808198624664120246307),(830,53332220223567),(831,128657491853391),(843,100067437764770),(844,12953575568),(845,1125997774183284880),(849,122607426191521),(852,35737819324457),(857,69826371108926),(858,12953460894),(859,131403519107230),(861,98960409075752),(866,1153061708313116862),(867,8560284664479895593158),(869,17249067104),(871,141304358510688),(872,17248559200),(873,69825498619957),(874,14351864145614343290884),(875,14352044320389790793794),(876,14499438098204019703812),(877,14647012050793696116740),(878,140202498285725),(879,14610172612439680614406),(880,14794766178158820032578),(881,129208187396260),(882,15089787958356128956422),(883,4362584105),(884,22972247011919756517253124),(885,3252489),(886,193141617416327572405648146436),(887,1126006021661343888),(888,3350797),(889,237708971168674583382570696710),(890,14462598659850004201478),(891,3219781),(892,119988322859732790839287814),(893,14499618272979467206722),(894,459406197741830160),(896,3252501),(897,106114281889949),(899,3252503),(900,468429889805295654),(901,3350807),(904,8523792463),(905,396351403905458196),(907,3252519),(908,9224480051020600803506),(909,3350823),(910,3219755),(911,53332488659023),(912,125906430894213),(913,17114325136),(914,3252551),(918,89070240825351),(919,12819243169),(920,89070240825423),(921,3252549),(923,900808995714924616),(925,999917878626549910),(926,869290397003915408),(927,14610298737421724516418),(928,116561655046169),(929,89070240825384),(930,9224480048271284650147),(931,1108014716319056050),(932,14698307716),(933,64383048099006494848884772),(934,468400752277266437),(935,1153027619761332384),(937,1144003375592931454),(938,9224480020230516654212),(940,1026909785281298532),(942,108314177724548),(943,89070912028804),(944,8634121187518869840077),(945,810737003167514676),(947,7121271975400583839888),(949,954852191243370580),(951,106114550341785),(953,990909026882699396),(955,75566940577960761782321298),(957,1153027619828400281),(958,108312969625746),(959,864780198695960640),(960,1031440325292630162),(961,819744202422255670),(963,77379369959587935748825184),(964,4362526767),(965,77380661420849021799203048),(966,729666712316706840),(968,959382182840942694),(969,77379812681441304382668902),(970,9445881521099733975142),(972,959367887982051481),(973,1031440325292736658),(974,125908242833586),(976,106114751668377),(983,100617461899327),(986,7268485587786690797576),(988,633895425929192633554361434208),(990,1153061709118160998),(997,138004079018197),(999,119687567288483964630089788),(1000,128657491853468),(1002,454911946580942921),(1004,55531042103369),(1010,1053962173800874068),(1013,77077655108107679735259314),(1015,105563317510223),(1017,14294949957),(1022,104465887043737),(1025,76775238983076559679799422),(1027,824258248617664591),(1029,1648386740300103743),(1033,42373462972030533437511002771612221456),(1036,9076798000494458511462),(1038,140751783329871),(1040,7858884991933553090596),(1043,138003206545604),(1046,544758907138625930620437962788),(1048,1040463),(1050,11073413173),(1053,2324505951910792298504),(1054,986407079945846880),(1055,16577446042),(1057,8117526774612090839172),(1058,8449424028011036966991),(1059,57181383131172),(1061,6913040437),(1062,2080847),(1063,990909030104408205),(1065,122603466129487),(1067,4538430527368699109414),(1069,5192871329514251331994331001659550),(1071,43435608580121),(1074,8560293670029613645920),(1078,32988905938964),(1080,119988322837214792366735364),(1093,8449599696438547857609),(1094,4058752127206357917737),(1097,15301255205),(1098,117112082825309),(1100,15089733908562725355524),(1101,15905800252),(1102,2150158270771006118228631549427716),(1104,32989040254996),(1105,1108007568822288534),(1106,15302172819),(1108,59380540940329),(1109,1967616584338141084430151201439750),(1112,70730720768154582065520804),(1113,1153051262549884977),(1114,463904850171019305),(1115,130300315926588),(1117,6778445877),(1118,32988906012713),(1119,8523653180),(1121,14831943740),(1122,10537320595),(1123,4058752127205888016406),(1125,17614238560734473457059873700251623430),(1127,1108007568621084870),(1128,486439341317857316),(1129,35667370430758769427669033),(1130,1004372544080232558),(1131,463901001410486308),(1132,12349513875),(1133,1108004269884752022),(1134,571992890830938160),(1135,5608382211641445982232),(1136,990904078744895620),(1137,2150158270771006118235229424582662),(1139,468429890610700324),(1141,1049449226176331828),(1144,32988905807891),(1145,1031449123533430937),(1147,120960977666261),(1148,125906430894243),(1154,30240126828564),(1157,8560320698775009566884),(1158,120409476751517),(1162,1148536666531086486),(1166,124809335472341),(1168,14765719765),(1169,9445777926760882086064),(1170,119988322859736639935291398),(1171,270245117116358661),(1172,896315288738922548),(1173,9408708773487305965718),(1175,1062977070777671843),(1177,8707908163813708046537),(1178,6174507059),(1180,130307497607301),(1181,38085258972452033805811718),(1182,1044961021390299300),(1185,8523710524),(1186,59380540940324),(1189,129208187396292),(1190,8188166209),(1193,1076430138118160446),(1195,8449599696438547857613),(1196,207993875130454222513822023684),(1198,311984466314865308045613858822),(1199,311984466277931287501548421126),(1200,106115020128409),(1201,633895425966095133300089233584),(1202,3557179428),(1203,382838957232390169),(1205,486445941139144740),(1206,64874877435911),(1208,905329640255783065),(1209,554002134774620196),(1210,8560320698774203957381),(1211,635066924308709412),(1212,31435650374687562276347921),(1213,396351403905458184),(1214,6789226065828122878088),(1215,3246955742287815188500),(1216,100063477383175),(1217,995412628389208211),(1219,8449581673792694001800),(1220,123616244075262640916799494),(1221,382836206641291283),(1222,17047142519),(1223,16845807780),(1226,125909249663177),(1228,35738154770464),(1230,57181383131177),(1231,6778486825),(1232,1582191373794443236556237485244420),(1233,3691421732),(1235,436897548071485460),(1236,255045572327589054522597621764),(1237,1108007568620593299),(1238,7969952814327645249700),(1240,129205569773722),(1242,14765695177),(1243,30240126844950),(1245,1482916),(1246,15053020595190753755202),(1248,14765695172),(1250,116558433886297),(1252,3246874668697624141832),(1253,1153027619761160345),(1254,69826907979838),(1255,7248511027),(1256,50581561843732),(1257,120957017759891),(1258,16040419490),(1259,572022030372397118),(1261,14647012061239056580612),(1262,8523579452),(1264,6174449705),(1266,995354895303745572),(1267,553993337607725124),(1268,414379549934518332),(1269,1837528577391312962),(1270,12953510041),(1271,32989040255012),(1272,32989040255017),(1273,1153049061915754607),(1276,15369412771),(1279,860240859504279577),(1281,990910679573143685),(1283,1153027619291398207),(1284,15905841212),(1285,34088551882790),(1286,463904850171043881),(1287,1507509),(1288,125357210992677),(1290,50583441154115),(1294,109958210035752),(1296,140203706269886),(1300,119989023840515040525565958),(1301,125908377288905),(1302,490932495651774489),(1305,35737685008416),(1306,8523653173),(1307,999917877821104281),(1310,130307900031154),(1311,57181383196737),(1312,9408947492308190380210),(1313,8523710556),(1314,486445941139071012),(1316,3984965149813551734820),(1318,67077457846357),(1320,30528623955072464741277704),(1321,69826236915797),(1322,130300315967573),(1323,954868679756455989),(1325,414379549934452756),(1326,222852783929053307267423911942),(1328,109961364119641),(1330,1144024266716463193),(1332,140202900865207),(1333,35667370430758769427734575),(1335,125908847075529),(1336,12282405017),(1343,454903698901245960),(1344,70126147164364328548991108),(1345,468404600568045576),(1347,3394597273063909433349),(1348,1582191373794258791633498526580740),(1352,122060287426631),(1354,1053962173263904832),(1355,1053962173263806516),(1356,54429986775078),(1357,6107603004),(1358,3579064689608527872017),(1359,2576128492272046993798200480104454),(1360,29017097570010325697363977),(1361,2576128492272047016320048250077190),(1364,4685932398172464201788),(1365,15906611327),(1366,47152018080079915230937104),(1367,1053962173263822902),(1369,262470492148165809933201719312),(1370,119688341966159519812812806),(1371,119687641075466856672280636),(1372,3691421737),(1373,4989943235028163053393220659781640),(1377,866596112242180293896524005406),(1378,128657491853352),(1379,29017097646578666389569545),(1381,572024230804463647),(1385,3247009785483343634437),(1386,105565264314520),(1387,12953510069),(1388,48380659310599),(1390,4685909893919766388768),(1391,3837251552646923583513),(1392,468400752277372933),(1393,137451705639082),(1394,4686004479955556556838),(1396,106115154485412),(1397,486445941138989091),(1398,8707917172661021925538),(1399,118479416146543790589607942),(1400,100067638698036),(1401,436884902009765913),(1402,1153027620230922289),(1403,1108014716117729458),(1404,468396903650959368),(1405,1148524020133961894),(1407,125358553505876),(1408,119686534126683053747281926),(1410,468404601037856803),(1411,8052374124127189899089050991738886),(1413,564532698138107373520033136656),(1418,53332488683599),(1420,31435318265738591692202009),(1421,3579064697305511960584),(1422,1157550457016320096),(1424,292766963879583761),(1426,628911625031406149845175746576),(1427,50033685340228),(1428,3246847647099859902472),(1429,8412670144302153113621),(1432,571992890830872617),(1433,3246897202089729138693),(1434,436884902009708569),(1435,463904850170945558),(1436,69825498619964),(1438,250093812170447533423001124868),(1440,33551602663466231138893873),(1441,499956736397221924),(1444,58830852235305),(1446,67076719550524),(1448,77380624392205599041650760),(1449,1076430138118160478),(1450,77379960363496781145694330),(1452,990904631185113245),(1453,3800358068347996520473),(1454,1031443076219551877),(1457,32644834507276465109377092),(1459,57181383442473),(1460,67076987985997),(1461,69825297129527),(1462,1053968221517553861),(1463,13422633061),(1464,14499438109751106387972),(1466,328789163828871193),(1468,9076622342513851834518),(1469,8449473578054647693376),(1470,8634058123377103904930),(1472,15704875175),(1473,137451705442451),(1474,26307264583),(1475,21763284487978060213174276),(1476,19607451713049867431821832945911513092),(1478,436884902009823263),(1480,125356406022196),(1481,120960776315059),(1482,436884902143983641),(1483,959382182505209964),(1485,572022031244836955),(1486,7859141738347891990674),(1487,257520848127785009090075869192),(1488,1126029112211030179),(1489,120960776315076),(1490,125357748199465),(1491,12148162597),(1493,4362584112),(1494,7248568412),(1495,14832058428),(1496,59380138156092),(1497,120960574963781),(1498,21103644591356310488466182758950109190),(1499,1031445275444158665),(1500,3984965149811873849380),(1503,119988322837214792366891014),(1506,436884902009708561),(1507,144295842289536806560234485352461299482630),(1508,274854729019137892834475524142),(1510,119688157624837165476757564),(1512,6510305340),(1513,135804183290052),(1519,436900846605959193),(1520,2150158270771006118232481115291654),(1521,118477608307068424572575750),(1524,1582191373794258791636246970105860),(1525,1153051262548844593),(1526,876604),(1527,1765480330611736622),(1528,35667370430758767548620841),(1529,531485236149411907),(1530,1783472186917929020),(1531,954873085386924164),(1533,100067236438181),(1538,463901001746030614),(1540,827445),(1541,117111277412505),(1542,67076988084309),(1543,59380608049205),(1544,6980149301),(1545,105558821044277),(1546,486439343197167636),(1549,106115020243097),(1550,106115020038291),(1551,486444290798067748),(1552,57177826205703),(1553,65427452108860),(1555,35738289143849),(1556,7951019038277249810684646955024390),(1559,1153027619828457648),(1561,8523653185),(1563,572024229798092847),(1564,1153052362330144817),(1565,59380138156097),(1567,69826908110942),(1568,120956816351372),(1569,3579091737048036671505),(1570,3579082729848782200849),(1571,122059079737491),(1572,7268485587786690797638),(1574,1053962173263970376),(1576,1144042962843959422),(1577,1053967671761666148),(1579,1031443076219551945),(1581,109961968427140),(1582,9371675658906151977086),(1583,4685936917165052977193),(1586,1108009767845642418),(1587,59380138090556),(1590,9371972910221762240575),(1592,12349513891),(1594,1108010316191227927),(1596,140754603065563),(1598,531454995149824019),(1599,120409275383965),(1600,53332018634793),(1602,1053962173263577112),(1605,15905841205),(1607,129205569732783),(1610,3579064689608527888401),(1611,4353679326865300561939),(1612,35737685082153),(1613,572024230804963375),(1614,12953493657),(1615,124806516523162),(1618,69823350890544),(1619,69823350890537),(1623,8412706208291128672397),(1625,38386936952996779717574716),(1633,101165270728728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac1d080490fd5 0x20c436588728743 0x1cc240ec81d0fd7 0xe82398c29f053a) (w 0xf2c1d388550b7a 0x12d438888730e62 0xe2c1d383af10aa 0xe8640e843b0872)) (q (w 0x10f421c85d30a81 0x129c1fe45d3903a 0xe861d083fd8ba6 0x29ba398cb151039) (w 0xba442a873109ea 0xc9a398c3a11002 0x1ecc2f1857500ca 0x12440e87310972))) (q (q (w 0x215424382c90236 0x1961d0880105d2 0x10fc0328c3f10e5 0x16dc2204065887a) (w 0xe860898574864f 0xf2c4398855009a 0x10ec21c8327187e 0x194435843d087e)) (q (w 0x1fa2220c3fd0716 0x19443584410b8a 0x139c27183a88883 0xc9c398c14d03e2) (w 0x129c032886b091a 0x11ac1fe84b510aa 0x2472220c81d0882 0x21ac19384bf0e62)))) (q (q (q (w 0xff61fe844100ca 0x12d42e18c490ba5 0x19443583fd10aa 0x19640e843b0872) (w 0x20044398813102d 0x19402f866b0cde 0xfcc047808d010a 0x218a032c3f907ee)) (q (w 0x1762042c0650cfa 0x23e042808d8d96 0x1ecc26282ef0179 0x1b3c14c882b0362) (w 0x19ac3378873102e 0xba44008085011e 0x16a2047c06510c6 0x6c42d787b30cc2))) (q (q (w 0x21cc03288631056 0x7c433788170cd6 0x19ac43986cd0cda 0x1c7a047c08f10aa) (w 0x2f6032886309fe 0x1faa046c08f011a 0x194431808d0956 0xfbc2b0845e811b)) (q (w 0x16b407e80a300d2 0x194431843d0872 0xfba047c4c703e2 0x14b4051806908be) (w 0x23c05e83f3898e 0x884024857504e2 0x20aa047c11b03e2 0x19443181b108b6))))) (q (q (q (q (w 0x23e426808f0f66 0x21121fbc66f0e21 0xf42c843f983d6 0xe2c4d583f907fb) (w 0x56c1e584c50a56 0x217c05e88730f66 0x12421d843907ee 0x20040328863095e)) (q (w 0x21543f485c905d2 0x2ba43f743cb811e 0x1944318a81057e 0xfde42a82e91002) (w 0x12bc21d84391891 0x1fa42e4806510c6 0x213221ec08f10aa 0x19fc23a86670d1e))) (q (q (w 0x10f44a5858d0bf6 0xa6401e83f707f2 0x20041e58817023a 0x124047885505d2) (w 0x1943ec8862811f 0x130c22e83e685d3 0x130c1f343cb83e2 0x10f608983f783e2)) (q (w 0xf2a220c08508ba 0x44c03288630956 0x157c35185548797 0x7343ec88550986) (w 0x10ac21686310c76 0x21ac046806510c6 0x7c41f7445b811e 0x116c1d880350986)))) (q (q (q (w 0x21521d8c08f00ca 0x2141d8811305d2 0x218a042c08f10d6 0x23c43580650faa) (w 0xba4220885485d3 0x19f422e4085810a 0x216042806510c6 0x10e404285b110a9)) (q (w 0x21ac03288630876 0x14b435b4085811e 0x15542af86310c76 0xfbc01a842b085a) (w 0x7c4089845d0796 0x129c25584af10aa 0x2340328863010a 0xc9c4354085811e))) (q (q (w 0x121c400866d07f2 0x1944318807010a 0x127c04284871002 0x69c00040658986) (w 0x16fc5f8408d88be 0x214336843f0876 0x19440b87e9011f 0x205c2628a3680cb)) (q (w 0x1fa442f808f0f66 0x2140328855008e 0x196042866d10a6 0x192042c1930145) (w 0x13c43334065817a 0x13a4275408f89de 0xba62948556817b 0xb2e32682cb0b41)))))) (q (q (q (q (q (w 0x2df2193c3351395 0x69c2a543358036 0x3400b81ec8763 0xf2e22c855e83db) (w 0x43a1fcc52d0ab5 0x1944af410f8372 0x10b603289a08373 0x1b7a21cc0651351)) (q (w 0x19439f443b80ca 0x11060328a88887f 0xc2222dc0650de9 0x194372430980ca) (w 0x127e03289bc890f 0x1b82274c0650df5 0x19436b44eb80ca 0xfee03283fa89df))) (q (q (w 0x238a282c0650a09 0x194577456180ca 0x16be0328ab48b5b 0x25720c3c065030d) (w 0x1945e345b180ca 0x176603286ec8ba7 0x2f3233ec06517d1 0x194614467f80ca)) (q (w 0x60e03281828d47 0x2cf236bc0651311 0x19445546df80ca 0x1b9603288ca8dc3) (w 0x2a82376c06514b9 0x19458046f580ca 0x1c460328be28df7 0x1bca38fc0651769)))) (q (q (q (w 0x19465946f380ca 0x1cfe032889c8e63 0xab23d9c06513d5 0x1941a842ad80ca) (w 0x1f560328be086a3 0x2b1a3ecc0651565 0x1945fa47e980ca 0x1fbe0328ab68fd7)) (q (w 0x1832012c0650049 0x1940e7460d80ca 0x1d60328074839f 0xf5a214c0650851) (w 0x1940d743d780ca 0x11160328444835f 0x4a205c0650815 0x194102401380ca))) (q (q (w 0x19603287ce840b 0x18da3e7c0f716f1 0xd8c1af813f0176 0x2006399843e8177) (w 0x11ac40c48078736 0x213c0a34813829a 0x56c3ca414791c2 0x69c14383728f2b)) (q (w 0x560db8014902f 0x206614c811d0ccd 0xe2c2f5803d0ae5 0x219240ec9e90d4a) (w 0x5340f8862f0226 0x143c3ed462f88d6 0x14342838c509057 0xe9c537894b1063))))) (q (q (q (q (w 0x11b4283888a908b 0x213e37188b0909b 0x1b440d381930f25 0xfbc36380348f27) (w 0x7c43c983f70abe 0xd622e81130986 0xba2363c19f0e9d 0x6c03484e30322)) (q (w 0x14641f783a30412 0x5340f883f70442 0x44c267845d09ce 0xba617981208413) (w 0xfca1fbc82b10f9 0x8840f8849d041a 0x82610484cf01fe 0x7b41f9c1bb0ef9))) (q (q (w 0x252c2fc86930bd2 0x7b602481b70dc6 0x1be659086f90b5d 0xc845e2848707ad) (w 0x1f92415caa9063e 0x20aa429c6930d2a 0x2156189882b8d0a 0x216242fc5ff0ae9)) (q (w 0x218e2df85c909ce 0xfca432c6e7105d 0x23c333830d08ea 0x206c08e82a10d2a) (w 0x16344328317063a 0xc4c4a185eb0b1e 0x218c3f2882f0b6a 0x1242e48859132a)))) (q (q (q (w 0x1eca186c5bf15fe 0xc4c34f8b21090e 0x1e3c42084d30d0a 0x1f921f9c321063e) (w 0xfcc024899509ce 0xf4c1c5857287e7 0x2c8420e85eb0de6 0x1a1418986a11286)) (q (w 0xfcc42c874100ba 0xf43c7831f0642 0x21041898aa887e7 0x295c37c43f387e6) (w 0x11d6417878f1082 0xd6c1f98c3310f1 0x12521f9c30d105e 0x9f44cc8075038e))) (q (q (w 0xc4c34f85eb0626 0xfcc08480e50d0a 0x1f921f9c30d105e 0x1b0a37cc5f90bf6) (w 0xdca431c6790a56 0x8c43f24865833e 0xc5c63f8b83060a 0x92c47c876a8463)) (q (w 0x219e14d82f311b2 0x75c13b827f0859 0x1742428b5b1506 0x219c3db886983fe) (w 0x201442c85bf1082 0x71c242486b9572 0x201443387b70582 0x21ac16a828b051a))))))) (q (q (q (q (q (q (w 0x21ae42c81ff0cda 0x65431982750e11 0x21e408f85bb0bfe 0x6560ff85bf10d6) (w 0x1412384c11d0f9d 0x1e3c42087b30dae 0x622282c5f10bee 0x62613e87b7035e)) (q (w 0x21643a0805d0799 0x24bc4e9876a879b 0x92c1cf83cd0ba2 0x1bcc40286f70e4a) (w 0x1d3423a87110df6 0x141427c81891642 0xc840b9881b0542 0x1b9c4cc8b3111ba))) (q (q (w 0x22fc2f585f710f2 0xc3413e878f1286 0x149a0c4c4f5069e 0x1a3c3ca87bd13fe) (w 0x64c0d380a2873f 0x11d633589cc879b 0x138e0a681f109c5 0x1b0a282c52b0935)) (q (w 0x1f921a5c34b0a5e 0x63c3c5868f0d1a 0x2eaa0c7c04d0226 0x109400046f3862e) (w 0x6543f646f78ab2 0x1fb41ed8878832b 0x184404280008e23 0x21622e852b011a)))) (q (q (q (w 0x1f4a046c3130d49 0x1f3e17986118016 0xbf2435c99f0fd9 0x512437c71102b6) (w 0x1cf4096822912ee 0x1a743e9836509ea 0xa1c3f681d90c22 0x17d413a86b5050a)) (q (w 0xdca0a2c68510f2 0x2f2239ec18b0662 0xb4435789cd03f6 0x2c1a168c6850cd6) (w 0x2a7413f8c95019a 0x1134439c561087e 0xc9419188650972 0x193427e82d1062e))) (q (q (w 0x7645b38b490d3a 0xbb440d87ed15fe 0x1e3c42086110fa6 0x1f3c3db88790bea) (w 0x21bc43e81450d0a 0x26743f641458e22 0x514417831310f2 0xc4c4ce414595fe)) (q (w 0x1c46189886a8c23 0x26542fc839f0fc9 0x56c0a28049031e 0xe7c03b8858873f) (w 0x9f40a285cf03ea 0x21f441583f280ef 0x21041a7831300ee 0x146442c40778f1e))))) (q (q (q (q (w 0x14e456b83bd0896 0x19fc27c87250c86 0x1a7c20e866b1082 0x21f43f689dd0d0a) (w 0x2dd422c88b2873f 0x163c0e3885900fe 0x1f3e0a2803d0092 0x1ad419888530609)) (q (w 0x1174318863b13aa 0xa7c1cf87cf085e 0x163c2b9892f0efa 0xf434f8bed0bd6) (w 0x1dc41781450092 0xcc63f6887d0d0a 0x238405181cd024d 0x9d4098873d016e))) (q (q (w 0x1a74113876b09ea 0x28b402e81c703d2 0xf442c82c10b92 0xa6c1258077105e) (w 0x1aba05bc1450fa6 0x2654429823110be 0x1f4c14d824b016e 0x21f433586850662)) (q (w 0x1fb40a28049007a 0xa641768766816f 0xfa405380c7050a 0x2dc0268c790df2) (w 0x51401e8077105e 0x108c03f40778fda 0xf40c785730c62 0x29e02681450092)))) (q (q (q (w 0x7ac0f488d90ed5 0x1dc3db82f3028a 0x1de03b87b712c2 0x1340538c790df1) (w 0xfca053c14502b6 0x1e3c42087ed10aa 0x29c43e8077105e 0x27740c487d280ef)) (q (w 0x20bc053c7ed0626 0x2dc17688d8816f 0x26ec0f581e90ed6 0x1a6418240c7828a) (w 0x275423088530313 0x2164319863b08aa 0x1be410f848504ea 0x7fc43381390f6e))) (q (q (w 0x1dac14f80c71036 0x26ec0e381e903d6 0x1dc3f685bf028a 0x65403b40c7816e) (w 0x51406385d1016e 0x30bc0a586b480ef 0x1dc40d82ed0e9e 0x130c0424077816e)) (q (w 0x1dc21b887c810b 0x31e3d98c66816f 0x121c1eb8689093e 0x1e245c68bed014a) (w 0x1e3c42086910792 0x1dc43e86790297 0x63e05b882f0626 0x65628084f90dc1)))))) (q (q (q (q (q (w 0x63a0a5c3130295 0x63e03b887d0a66 0x1a4436183470295 0x21f433c80b7105e) (w 0x163a0a5c18f00ee 0x11c423986f90f02 0x1bcc361418f8cc2 0x1fb4198c27d0d22)) (q (w 0x21f433c814b0a56 0x52e05b882f00ee 0x188c3418baf0ab5 0x1b9c18b86c50d86) (w 0x9f4189835d02e6 0x206c33d80b7105e 0x1fb403b887d0296 0x1b9c3d787b6868f))) (q (q (w 0x1fb40a5881b02c6 0xd1a1cfc0b7105e 0x1dc43e839f0a56 0x1fb433d8330868f) (w 0x2dc417807710fa 0x1eda198c14b1036 0x1fb43fe827d15e6 0x14ac33d878b0d7a)) (q (w 0x21f419885310df2 0x52c40d834700ee 0x2dc4178313028a 0x16342118630816f) (w 0x2dc32d86b9073f 0xcc429886f90fca 0x5141a3818f1482 0x52c40d867b0532)))) (q (q (q (w 0x1f9203bc07710fa 0x1c843b540b78a22 0x28a0a2c8f911b2 0x24d4222414b833a) (w 0x36606c8a28831f 0x1862198c4e917dd 0x31421a3c665053e 0x2d721f4c5130a16)) (q (w 0xe5c39f43f38982 0x1a74322857d03be 0x28a0efc5ed15d6 0x4de15486ef026e) (w 0x108e47c88d91005 0x10ec21687250ced 0x36c482453381de 0xa7c30b461983b6))) (q (q (w 0x188e3da84908c2f 0x163a33bc0b10a81 0x2c40c146b98092 0x150a35ec5430a82) (w 0x1c9421f45438cee 0x18e03187c68cef 0x1112379c45d0c61 0x1b4400046f9851a)) (q (w 0x1cf618987c68e43 0x45a3b3c2930e7d 0x17413b827f030e 0x1e4c2ad478b96ea) (w 0x3062e880c08f5f 0x157a3dac4ed0285 0x200e26487cf88ba 0x1ad2415c4630d31))))) (q (q (q (q (w 0xdc41bb814302d2 0x117c000416985e6 0x31439148558346 0x63a062c4c510c6) (w 0x3643f5485f89fe 0x21ae237838681b3 0x6460d181910145 0x12f423586790a09)) (q (w 0x141626584928347 0x21be402802b1019 0xb84172810f0239 0xbbc14c83410576) (w 0x6a207dc0fb013e 0x12f4490410f8a6e 0xaee25e88da8353 0x19f2170c16f0a69))) (q (q (w 0x12c57b434181aa 0x84417088ce8097 0x123428582e183e2 0x60a29bc14d097e) (w 0x2b7464d85430c9e 0x1ef2345c51d0d16 0x1b2c43148758d96 0x6ac08985e290ef)) (q (w 0x1b2c1a9487b8416 0x21fe348887486a7 0xdca440c4bd1745 0xa8c3a248838d6a) (w 0x1d1630a84428547 0x105e20d841707a5 0x1b440cf850f1005 0x11ac25f82e0910b)))) (q (q (q (w 0x64e0c986b485c3 0xdba061c0c306dd 0x64e36883710326 0x2b7a444c6cd0185) (w 0x1ad4432488f8b92 0x19bc2df88d29123 0x227628d8556912f 0x5a60cc86d102d1)) (q (w 0x156a44fc6b5140d 0xc5c4e6851b1056 0xa5614a8c96914f 0xb6011802d0445) (w 0xe322f9c5f30559 0x11a42f9438d84ea 0x1a2421f44698c96 0x1241fe45f38d0e))) (q (q (w 0x22ae400839c87fb 0x1b1215dc6790575 0x13436448ad8a56 0x15c41538666915f) (w 0x3960d880e48ae3 0x462458c72f0001 0x9e1cd802f004e 0x3bc0a9851f02b9)) (q (w 0x146c075873a8233 0x7fc18e8c5f059e 0x1c8e42a87228737 0xb82426c4c91099) (w 0x17444b14855829a 0x22ce22e884d14de 0x4660bb83250231 0x2e8245cc67d05a9)))))))) (q (q (q (q (q (q (q (w 0x1292460c693054e 0x1a0415140d181a2 0x48462d81228547 0x48e0c6814a8243) (w 0x276c32481e10561 0x29aa0a5c7ef0d3e 0x17d42be418d84be 0xcc20f0c5630b86)) (q (w 0x30cc189844d17da 0x60422d43318bea 0x13542a247ef82f2 0xdec1c783309193) (w 0x14745cd433183c2 0x137426c85409197 0x6cc5b8820089bb 0x136c26b85408367))) (q (q (w 0x137434384e889af 0x251411b8bec89b7 0x13a411bc5ef0bb6 0xe540d9865109ae) (w 0x136c1e38a7f0b3e 0xe3c198859d078a 0x158c02281e106f6 0x6ce25a866d0b86)) (q (w 0x151a11bc563046d 0x60421d43959192 0x8dc24f839502f2 0x136c0d987170e36) (w 0xf141c7837b008a 0x7842b183310b3a 0x60633685c3096a 0x25ac37081d10401)))) (q (q (q (w 0x1fbc1ca85f50626 0xf1c53f81810e2a 0xcc42ce859f078a 0x170c33684b5008a) (w 0x7841c7837b0ac6 0x158c0c68baa808b 0x19b42e1804504f2 0x60625e87b6808b)) (q (w 0x6ce3d28c0b0fd9 0x45a0e8c4bd119d 0x16602c83d10162 0x16144a2838b0879) (w 0x11340ef40b188ba 0x10ea0efc4ff065e 0x2dc42d641e1888e 0x150c64d84508403))) (q (q (w 0x9e639186c2846f 0x1b7a198c1b10f4d 0x1d8a1cac0d70a06 0x1a4422b84430552) (w 0x11a423f43c588d6 0x171c258839107c2 0x10f62888a9687a3 0x19f4167820105a9)) (q (w 0x45458d80dd01ae 0x1742588673096e 0x12e428787c28403 0x2022223c4b3100a) (w 0x20142238a6f1866 0x111e25d87ff0966 0x115e0ce845f0aad 0x115c0d0c6910341))))) (q (q (q (q (w 0x16dc2b1859d0bfe 0xee42878a6f1012 0x19b433c852b119e 0x14ac46781510f86) (w 0x1ffc25c84a70cf2 0x115e25988050976 0x111e22b84471019 0x1ffc25c88850f85)) (q (w 0x1fe425988050976 0x14041014447888e 0x2f443c482038dc2 0x2f4437244578626) (w 0xc4c5d885f70be2 0x6460c8800088bf 0xf12234c6e70fb9 0x126422f880516ba))) (q (q (w 0x1194457887f0c7a 0x5343fc87fb0ee2 0x11a418b80490d22 0x1fe41898337101a) (w 0x220440243378ff6 0xe2c1c783910dca 0x191434484f50afa 0x17d42e1869f0d4a)) (q (w 0xc4c5f687fb0ee2 0xcdc404438f8ff2 0x1bb219bc7ff071e 0xd6456585f709aa) (w 0x250c23a88dd13ba 0xc4c337831d0d0a 0xc5c27a83ec871f 0x127436180c501d6)))) (q (q (q (w 0x6c43d384c50d96 0x19bc29581a3100a 0x20343488679008e 0xc4c3fd8337071e) (w 0x80a062c7710ff2 0x1fec3b880c517a2 0x3163fc87890626 0x1b0c000872f0c75)) (q (w 0x1b2c22e84c30a56 0x1a2433c88eb0dc2 0x17ac2fa85f70d06 0x277435286a1101a) (w 0x1e2418987fb0ee2 0xcde36585548407 0x29bc22e886f0a56 0x130c18985f51012))) (q (q (w 0x14ac22e8336878b 0x130c1e28943101a 0x65410184f50626 0x1dc43c480c50406) (w 0x215a062c7f90ff6 0x107c37441958cda 0x8612282470042 0x8aa101c311124d)) (q (w 0x1c7400383f50bb2 0x31c2e9422b88b6 0x21c2063c3d70d12 0x75421d82030456) (w 0xc441ae8179178a 0x82101c03f04fa 0x95c0ea821f0b92 0x2bcc5e2835704b6)))))) (q (q (q (q (q (w 0x86101827d0622 0x27c410e80430371 0x2f141ab81d50042 0x9f4189835d02f2) (w 0xc4c5f680c68407 0x221c1108860818f 0x7c4026809c8457 0x17242da85cf10ba)) (q (w 0xcde0d887ba848f 0x441e2c0190709 0x36c1a043ed8036 0x45610d8115192a) (w 0x11bc23684310eed 0x86e62b8bb70cca 0x1ae21a0c14d09bd 0x24bc60e85730efa))) (q (q (w 0x17fc41f809a87eb 0x146c4e68c3f062e 0x1e1a20fc55d026a 0x1242f1445b88ba) (w 0x24e400d83c488cb 0x110c30a86950ae6 0x119442c87610536 0x1242da809309be)) (q (w 0x5340ff85c903ea 0xa1c31a43c583fe 0x11a60ff814c88cb 0x7fc02481f50bc5) (w 0x4c43e644758b6a 0x7a41c289d50606 0x1abc160831703d6 0x17fc23a86850536)))) (q (q (q (w 0x12423480930136 0x91c115866f0b6a 0x7d40ff85c90b8a 0x146c068830688d3) (w 0x1a1435786ad062e 0x91c115866f058a 0x196c0a681090b92 0x17fc2f186630cc2)) (q (w 0x2e942e281f1013a 0x7d42da81ff08d2 0x11a60f88ba481a3 0x19843eb85370c5d) (w 0x202448285e31656 0x42410a85b5174a 0x7d40ff85c5048e 0x12e408a892888eb))) (q (q (w 0xb34163819309ca 0x17fc3578317064a 0x11d402480930136 0x8ac33785b50d0a) (w 0x7fc2e485c5048e 0x42406882f703ea 0x3460ff814d058a 0x11a463689530139)) (q (w 0x8ac34285b51066 0x4562e485c5048e 0x17141238ca70455 0xb1e0ff85c903ea) (w 0x45416382211051 0x172433782c501a2 0xf7a068c1f503fe 0x1dbc17983f50c3a))))) (q (q (q (q (w 0x268c3ff4115839a 0x1ec404d8215022a 0x7fc02485b501a2 0x8840a681f50b92) (w 0x88441481ff03ea 0x32940ff85c903ea 0x1714123822b0432 0x8560fa81ff0b92)) (q (w 0x3f4033806d0145 0x9440d581cd0eb2 0x5342f1809d01f2 0x2e943dd8469098e) (w 0x34410a85c50b6a 0x2033c1ff03ea 0x133c3c9845b09c2 0x25e4243406d88ba))) (q (q (w 0x572068c51f096a 0xc940ac8153055e 0x5a43eb40f98a3e 0x11740c8415389ea) (w 0x5762838a9682b3 0x1a1c20d802f1155 0x1a8435289e914b6 0x142c3d141699536)) (q (w 0x129c5d14191990a 0x14943a38c84842b 0x1ea43ae8681119e 0x11c25a846b0736) (w 0xe9c1d783ad0f62 0xc4c4ee84f5042a 0x237c3d284a706b6 0x8541ed87ba842b)))) (q (q (q (w 0x222a10ac8df0f4a 0x172431142198992 0x1a8427a82190f62 0xd6c45f87bb0d0a) (w 0x1d943f4832105ea 0x1b9c1898b311332 0xd6c3d2846b042a 0x30dc18f8aa8842b)) (q (w 0x1b5c1ae42198d0a 0x864342820507ae 0x8543b287ad040b 0x279c5b442158626) (w 0x46c4ba4219872e 0x1b2c456422b83d6 0x30e06182e4848f 0xf4128c5fb073d))) (q (q (w 0xb1e0d187b6855f 0x14ac43184c31161 0x1174089879285cb 0xc7e10a87aa85eb) (w 0x15d40fa85ff15c9 0xc860f8814d0126 0x1ec402384af058d 0x109a042c6d1010a)) (q (w 0x1efc163c68511aa 0x216253866f010a 0x12d44e285a50f61 0x16ec3dd84a7010a) (w 0xd1c3ce84a0810b 0x146c61f87bf0cf2 0x16ec3dd82c5084e 0x225c32682d501d6))))))) (q (q (q (q (q (q (w 0x16fc0ff85a30772 0xa545c343478cde 0x13fc24083c3005a 0x1d943d687b709a2) (w 0x90411f821e86b7 0x19143508bad072f 0x32c4fc878c8737 0x1c1424880f1075e)) (q (w 0x13d427c850109d2 0xd1c1ad846b0736 0x192c2dd87bb0f5a 0x7fc2d185690ad6) (w 0x16fc04288970c9a 0xa5400443478cde 0x1d943d68481005a 0x26337864b0556))) (q (q (w 0x13ec28184e91709 0x263d683c30012 0x894129827f0ac1 0x3c40668483078e) (w 0x13ec28184e90e0a 0x22d40ff82d502ae 0x2e221adc66f0b7e 0xd6c240802d052a)) (q (w 0xd6e33785bf03fe 0x1eb41ad80090f61 0x15a42b5864b0eca 0x262df864d03fe) (w 0x68c21388d50f7d 0xd1c00487b70302 0x225c32285a30772 0x7fc2df866f010a)))) (q (q (q (w 0xbe41558cc28013 0x1e9a004c2c50012 0xa544ac4085862a 0x27c43d34181805a) (w 0x2e1a004c009010a 0x782042cb5b15c2 0x214129886904fe 0x168c2b5879701de)) (q (w 0x225c2dd888d118e 0x16fc3378c7d17e6 0x2a720f0c00903fe 0x1ce436c8487005a) (w 0x16fc43442958e6a 0x1440168b28868f 0x1cd439c86d9090e 0x94c07783470776))) (q (q (w 0x16fc0ff8041010a 0x11742e883ee805b 0x29921a3c4a70e82 0x1cec15d851b0d5a) (w 0xd1c06084a708d6 0x121c00f80a500d6 0xeec39a87390db2 0x94c01684a70976)) (q (w 0x19142b583b9010a 0x223402080eb01de 0x231c5f988970b46 0x7fc2df866f18fa) (w 0xeea00fc00903c2 0x214129829510d2 0x223402080ef0ad6 0x231c5f988970b46))))) (q (q (q (q (w 0x7fc2df866f18fa 0x26004801f0972 0x1a845e2841d0ac1 0xc64189869f17a2) (w 0x55c020866f17e6 0x15a432281ff118e 0x16fc446801f912e 0xeec15a8560805b)) (q (w 0x1ca419481831196 0x42424383090e72 0x19bc2d18bf30012 0x7fc46381570082) (w 0x225c2b485bf111a 0xc43eb4085805a 0x30619188871066 0x71c4b088931011))) (q (q (w 0x2406080850156 0x20cc2df888d03fe 0x1dca042c5bb005a 0x219c60e88f90506) (w 0xf7440240c185e6 0x18c27a85eb0182 0x245a686a10d3e 0x30604288970c8a)) (q (w 0x3020f0c1c70155 0x30644b864d117a 0x1f0c46084c10b15 0x243b189a7100a) (w 0x223418b88970c96 0x33406581d5010a 0xa0e0ff85bf118e 0x1dfa14ac29d0581)))) (q (q (q (w 0x24141829512c2 0x92a141c0cb038e 0x13042c342958536 0x2414a89a7100a) (w 0x75404288970c96 0x7fc46380cd0506 0x240848b890b7e 0x231c020866f17e6)) (q (w 0x15ac32681ff0b7e 0x16c2042c1d7112e 0x2ac46381570082 0x7fc042821f04a6) (w 0x1082141c5bf111a 0x127c55183c70a02 0xa0c46586ad0776 0x8fc11e84870e72))) (q (q (w 0x21410f80ab04a6 0x168c5f980c10472 0x231c0ab80410cde 0x19142df888d03fe) (w 0x1512042c8970ad2 0x7c04240c19586 0x223200fc5bf111a 0xbcc09040858b7e)) (q (w 0x11ac5ae8c571052 0x26b43c0848e847b 0x754482425385e6 0x236c33c880d0507) (w 0xa541418804852b 0x33407583b90956 0xeec39c870b01e2 0x2408484b50b46)))))) (q (q (q (q (q (w 0x7fc2df88c70c9a 0x129c213851b0d5a 0x225c322866f003e 0x20bc48a883681e3) (w 0x3c411e88668507 0x1ab414184b50012 0x225c32284270a36 0x168c1dc88c701d6)) (q (w 0xb433785bf03fe 0xb600f84a70956 0xb443c8915110d 0x3ac213851b0d5a) (w 0x168c46386450772 0x16fc33788970b76 0x7c25584a703fe 0x3c603b8804805b))) (q (q (w 0x8f622e85d10c75 0x9f44cc86f50449 0xa0e18c85bf0626 0x20dc0d286d11105) (w 0x14ac29686ad0d52 0x225c21386450a36 0x13143378085062e 0x21da14ac009005a)) (q (w 0xc5c18e880d0d22 0xaee14a802d010a 0xb1a1a3c02d0da1 0x2401684c50cde) (w 0x1a3c2128a9686b7 0x218c2ac80010d1a 0xc5c1ad880d0a56 0x69414a84c5010a)))) (q (q (q (w 0x1fe41a38009005a 0x231a14ac2950576 0x894027812501d6 0x21418b837504ea) (w 0x69426281ff0b7e 0x2414a82f3005a 0x21418d8282824b 0x24016810903fe)) (q (w 0x19bc1638125106e 0x496004802d098a 0x2415dc4c5084d 0x49601681250a56) (w 0xb4262852b084d 0xb415d42c78012 0x7fc14142bb8012 0xb404280090212))) (q (q (w 0xa0c17488368507 0x55c44b86450d5a 0x7fc33782d501d6 0x21414a8009098a) (w 0xaec2a7851b058e 0x225a042c125005a 0x2ab2042c0850c9a 0x1682092c44d0a02)) (q (w 0x892141c37d0702 0x60e0c180a9015e 0x23e412983af0705 0x5161798145183a) (w 0x1ac2129c4470f4d 0x1b4428d852d113e 0xaee1c1848e852b 0x97612e825f1415))))) (q (q (q (q (w 0x362163c9b50acd 0x276c2f942e9862a 0x35c4e443478bee 0x89411c823a81af) (w 0x10ea11dc05d111e 0x9fc13b86db12f6 0x2d6c54181d7166e 0x7fc02e848510d2)) (q (w 0xe6e1dd85a086b7 0x102a1cfc7350c9a 0xb54077842d04fe 0x75c36c825f073e) (w 0xeee0e481ff18fa 0x1cd41dd8a990735 0x31f40eb81c90db2 0x2dc41cf41c983fe))) (q (q (w 0x2d0c028853305aa 0xd6c0e482230156 0x16fc63e80850966 0x2be20e4c66f03fe) (w 0xc4c4cf41d780ae 0x18413d822686b7 0x13a437585470fde 0x1943ec857b0732)) (q (w 0x1a944f48bc51536 0x13fc2f682190952 0x3ac54882ca80c3 0x20ca10cc8b5166e) (w 0xffc3c642cb866e 0x16b219bc0190022 0x1cfc4eb8add02fa 0x21e21ccc4ad0db2)))) (q (q (q (w 0x6c43d442cb8596 0xcda1cdc80f1036 0x11844f943378036 0x1ec40d88858873f) (w 0xf1e01082268777 0x1dea1ebc77d0b19 0x1a62205c3710f42 0x102e205877b050e)) (q (w 0x2492063c6d7018d 0x69c1ef44218626 0x1a6443244258d32 0xd3c1468656884f) (w 0x315c4258886888f 0x299425c862f094e 0x12cc43e846b0212 0x12062e8884488eb))) (q (q (w 0x1f6c241c50f0351 0x127622c89228933 0x126443e85990fe9 0x276c1a3867e8933) (w 0x36c0a5c14b17da 0x21443cf886d0943 0xb6a254cbd111e2 0x52a256cbed13b6)) (q (w 0x2ccc5e888510f3e 0xc5423a849911e2 0x21443cf81c888eb 0x45c22082388933) (w 0x3142220c5c900ba 0x2d44288850909ce 0x1b440cf849910c2 0x75a258c1b1106e))))))))) (q (q (q (q (q (q (q (q (w 0x214414d8441174e 0x12c42e484b315a6 0x20dc36886c71046 0x1fd443e87db0362) (w 0x15ca220c475101a 0x11f401e85f3116e 0xf3c44384130716 0x1cd41de8a510896)) (q (w 0x21443cf86db0db2 0x1fd402e85c90966 0x25fc06b84411506 0x126425885c900ba) (w 0x2b4c3ed86c71046 0x6c425988370da2 0x11d440687f510fa 0x2702220c7db0906))) (q (q (w 0x1fcc2c2447d8716 0x25cc0ef869d10fa 0x171425c88510f3e 0x17d422087f503b2) (w 0x71c5ba886083bf 0xb5225dc495003a 0x14410b8c7d0ece 0x1e7c59280ef1636)) (q (w 0x8fc22640ef90a2 0x3174202421797a2 0xb043e5824b03d2 0x1a7443e84f50536) (w 0x17542f88687149a 0xe9c2ae82b289a3 0x191c2e8847f10fa 0x1a74430851b0826)))) (q (q (q (w 0xad42fb84150a8e 0x3ba159c4110a02 0x12e413f8277042e 0x26ec0f4851881df) (w 0x2c6c00f805d10c2 0x1fd43cf84870c0e 0x1d6c24f88230972 0x30200fc85107f6)) (q (w 0x31f43ea8b750fb2 0x1e7c00f808b03f6 0x208c4c684b90fea 0x7e42884eb0ea2) (w 0x2c1c5ef83c50439 0x325407685230faa 0x1d4400f808100ae 0x21443cf843f09d6))) (q (q (w 0x208c26880ef0972 0x20dc21182ed131a 0x146200fc7f50a7a 0x21842e8892f11ae) (w 0x113451685eb0482 0xacc077801f17a2 0xbb44c6882309a2 0x14f441b87db0846)) (q (w 0x20343fa81df110e 0x7e22084b908ea 0xfda040cae91045 0xfda045c34f0a2e) (w 0x6dc61c40c18362 0x3b62fc803d0976 0xe2c5ba8beb07a5 0x17e4427894b038e))))) (q (q (q (q (w 0x3be2e4805d0ade 0xdd42a880c90a95 0x21ac41182ed091e 0x1624242807d00de) (w 0x4240e381eb03d2 0x2184286850f0fea 0x18dc2ff800880df 0xf4c57484491046)) (q (w 0x5cc03785930716 0x172402e856f0bf2 0x42453280ef01da 0x141c418848110c2) (w 0x1b44045880d0fea 0x1be00f80c1106e 0x89c0ff81c70101 0x3b4037827516b6))) (q (q (w 0x20c4430805d0b92 0x20343fa86d10902 0x1be06088370116 0x1b4436384b11045) (w 0x20343ed807d8fea 0x21f406088370116 0xf403f408180de 0x208c2fc856f0932)) (q (w 0x144428486c718a2 0x21f404083c30fb6 0x22c40687f500de 0x1be06088370da2) (w 0xf42b98b5900fd 0x4cc3a940818092 0x22e0f581e911c2 0x22c540803907f9)))) (q (q (q (w 0x2042fd85f918a2 0x208c24c803d0092 0x7c0b986c70fea 0x20dc368847700de) (w 0x21b43fa40398362 0x20640680df062a 0xe63ed83c30072 0x1f6c01c807d0101)) (q (w 0x6a201cc1b1106e 0xe601c887d00de 0xab2037c35b110d 0x140c3a083e101ae) (w 0xf0c1c883d100ba 0x208c241887d0962 0x1714428879f0d8e 0x1bc41b86d1110e))) (q (q (w 0x1be3ed80390fea 0x203418a81dd11cd 0x221c3fa85c500de 0xc5425440398072) (w 0x1f60fd821e80df 0x2c9456b82771046 0x2d242c281750832 0x20342e281d90bea)) (q (w 0x1132040c83700de 0x5f40bf80810bea 0x1fd401c801f02ee 0xd8c59b80ec8103) (w 0x260c07583e9062e 0x1d4c098825513a6 0x5cc4dd81eb03d2 0x221c21182ed1046)))))) (q (q (q (q (q (w 0x1bc40687db0102 0x7c0bf88370fea 0x1464430408b8072 0x7242f58a2d125e) (w 0x1e7c42887f51046 0x37432488b88183 0x30460a869d0216 0xcbc0e4803d103a)) (q (w 0x1e7c045887d09fe 0x5f40bb84b910a2 0x108c1768823131a 0x1bc4068081110e) (w 0xe40bf88370fea 0x1da4174401f803e 0x7243d140398f92 0xbb417987c10f8a))) (q (q (w 0x1f0c3e4876900df 0x1da40e440818072 0x2222045c7c10f92 0xa644958afb0672) (w 0x1f0c04580810f8a 0x57a060c7db0072 0x2043ed80990f42 0x1f5a040c0c10f46)) (q (w 0xa7c3af40998bea 0x23e416182bd03d6 0xe43e185f50fae 0x3260f4875e8183) (w 0x2043428a4d0325 0x1f1206ec32d0182 0x22e3d180dd0116 0x29340d286d107bd)))) (q (q (q (w 0x22c06080810d0a 0x22e368845a8103 0xe43e1806f0101 0x1d7a037c7c90ed2) (w 0xafc05081e90b2e 0x181c04287c08103 0x1f0c04087c50f12 0x1f5c274875701b2)) (q (w 0x140c27d85f50be2 0x6c43d187c90ed2 0x1f1c23b802b0fb6 0xc5c431408180de) (w 0x1da422f82d30d96 0x11dc01587db0f92 0x30603787c70cda 0x1f1415f80c90141))) (q (q (w 0x38c06580cd0182 0x296c0b483930e02 0x27a432486830be6 0x6c43d187c90d42) (w 0x1f5c155806f0f8e 0x30604085f50bee 0x204060818f0f85 0x1f1c18987c90ed2)) (q (w 0x1bc39e408180de 0x1a4436582788183 0x12ac29584af0f9a 0xac3ed8679094e) (w 0x1e8c04084770182 0x20603787c70362 0xc5c18e8a210fb5 0x17fc2df866d0432))))) (q (q (q (q (w 0x2dac3ed40c1810a 0x1f02064c51b0a56 0x1e8c26280c90182 0x30603787c70362) (w 0x1e8c0608a710f89 0x1f0c03787c70362 0x3040408bb08183 0x20603787c70626)) (q (w 0xc443b487c901b1 0x1be040806f0f8e 0xac2040c67b0695 0x25f2060c1cb051e) (w 0x1b2c30740c985de 0x91c22f87c4819b 0xc5c3ed804d0ffa 0x1da418986e70056))) (q (q (w 0x1e8c03784770f92 0x12ac03040dd8362 0x1f1a030c5c50362 0x37601c87c301ba) (w 0x37e2e284ff04b1 0x1f32076c1d906cd 0x7642fa8c1f006a 0x1b442bc806f08ee)) (q (w 0x1f4206fc0dd01be 0x3be3de84a30d1e 0x26c1378bfb1375 0x1bc02482c5029a) (w 0xc5c33586af0bfe 0xcb43e2410b8d0a 0xf419987db0216 0x223c3d1410b80de)))) (q (q (q (w 0x12541fa87cd038e 0x1a4c3e885fb085e 0x59c181830509e2 0x4ce14d803d03ea) (w 0xc9416682010f15 0x71c35787a3111e 0xb042ff8115095e 0x4cc110809b0f9a)) (q (w 0x2b5c3e2814d0536 0x1f243b486850cd6 0x1bc01e8049069e 0xabc07741158216) (w 0x4543ed804d0d9a 0x37c3eb80490216 0xe43e1806f01ba 0x1b3c30240398f82))) (q (q (w 0x11ac3c8406f8666 0x1a44063887481bb 0x1da446e87890fb6 0xc5c29e827d0f92) (w 0x1f5a06fc3130dce 0x5fc3e6836b06da 0xb043d181c716ea 0x37c3e2829905de)) (q (w 0x1f0413e83130a7a 0xe43e987c7141e 0x914084802881bf 0x714001822905f6) (w 0xa4418b87c50416 0x326413e8c2713e2 0x1da418a81d5037e 0x6ac0d680390f92))))))) (q (q (q (q (q (q (w 0x37c3e187c1054e 0x1a5409d40038f8e 0x1d842b6811d066a 0xf40f683170f8a) (w 0xc540f78c2713e2 0x6ac00b80390fa6 0x37c3e187c1054e 0xe00181bb0f8e)) (q (w 0x8c148811112b1 0x6fc64c8a33044e 0x11bc1eb401783aa 0x1f2c333803d092a) (w 0x1f5c27a85eb0092 0x1f4c60489350d3e 0x1924145814d0072 0x8e3e182e70562))) (q (q (w 0xc01181d50f81 0xe06f87c30f8e 0x1f02011c0c1002d 0x1812014c7c704fa) (w 0x1f143ed86cb0cf6 0x1f1c29e87c08183 0x1f1c0d787c081bf 0x1e2406040ef8052)) (q (w 0x10840bd86fb0b5e 0xa41ab831701de 0xc3c3e4876901be 0x143453740298f8e) (w 0xe9c426894b0fa2 0xa42da85bd0f9a 0xa601c87d30006 0xd7401280db0959)))) (q (q (q (w 0x23c40bf84b906b2 0x1f3432087a30183 0xc3e487690b7a 0x1f1c18780390fa6) (w 0x9f401140298052 0x1f243b487c1061e 0xa601487c70072 0x277406fc4f50351)) (q (w 0xc4c01c87d301df 0x2db444a410b8f8e 0x1a0c347868d0d42 0x44601c87d30cba) (w 0x11c22e82e51165 0x44436581a3097a 0x44601c87d30fb6 0x1f1c18980030216))) (q (q (w 0x32407d810e8217 0x39c38940c98b2e 0x1b6c36a843b0dfe 0x12e40eb8b950e9a) (w 0x13c06580c90f46 0x89c3af81fd03f2 0x71c0f481eb043e 0x19b401c87c90ed2)) (q (w 0x16fc01487c30216 0x1f1c3e0827d0006 0xa43e182990582 0xc2df805a809f) (w 0x1f143e380290f86 0x10b2014c7c1009e 0x72c0ed81811642 0x7fc0098c050632))))) (q (q (q (q (w 0x16fc33688a113de 0x13e01480988027 0x16e26c87c7129a 0x1064403831317d9) (w 0x1142bf857d03ca 0x16dc3e380390f92 0xa43eb80030ac6 0x15f41c58880808b)) (q (w 0x158c2db80390fa6 0x13d401487d70006 0x93402d804f008a 0xe01487d70f8e) (w 0xa647882df0295 0xc4a184370fb5 0x19e417e8002808b 0xef42cd8c3e809f))) (q (q (w 0x8ec1e983cf0a72 0xe2c3e085c900ba 0x13d41ee87a30922 0x13c3ed868513ba) (w 0xe43e9846b0f9a 0x1142fb843f0e4a 0x28ac5e88bed0f92 0x11601c87d308d6)) (q (w 0xf402587610fa1 0xe43e9814d0092 0xb5427a89ce80b7 0x8fc1d385330922) (w 0x87c5a187cd00a2 0x2424281d70472 0x4e402d85bf03fe 0x7a40f5875f10d6)))) (q (q (q (w 0x2b5c16087c5038e 0x1e8c3e087c90ed2 0xe43e9829b1836 0x2600183150f86) (w 0x16943e64045808a 0x1f4c02284a7096a 0x185424740458072 0x26656b87c480a3)) (q (w 0xc02f866f0f86 0x11403780028193 0x16a037c14d0192 0x16e32f865d0d2a) (w 0xf42b981ed16d9 0x250c39885eb09a6 0x1f4c3e487c3062a 0x1f6c06480450072))) (q (q (w 0x7ac0b040e780de 0x1f4c14e829f0ebe 0x16c07384430072 0x1a1402480390fa6) (w 0x44202dc06f0fb6 0x11401c87d301de 0x26064800900b6 0x11636884250325)) (q (w 0xc8c19281251101 0x2d2427a87c905a2 0x1a1434e84fd07b6 0x1e8c0eb8b670c9a) (w 0xe2c001829b1836 0x17142fa81d90b0a 0x1f6c60487c30f82 0x1f5c01c87d3009e)))))) (q (q (q (q (q (w 0x30243e180990012 0xe00487d70006 0xa004c01f0f7d 0xbd43e74039833e) (w 0x32743df404f8992 0x184441b405b803e 0x1fd444385c500b6 0x31a037c42300b7)) (q (w 0x26629e878904fa 0x21443cf8a711046 0x58c3df40c78fea 0x1ba063c7f5018e) (w 0x24063883705e6 0x31e538800880df 0x1fa410e806700e9 0x1b9c3c4827d038e))) (q (q (w 0x1bc4dd853d0626 0x31c41180090212 0xbcc211406f8fea 0x16c004806f106e) (w 0x7c4f687be80b7 0x218200fc823106e 0x5c2f585c9074a 0x192414788870d3e)) (q (w 0xba443e8c991812 0x21443cf830f04fa 0x2402d880d003e 0x5e0cc80028013) (w 0x123400fc50f0005 0x27c400487f480df 0x16c40687f5062a 0x241408689b68013)))) (q (q (q (w 0x123202dc1cb03ee 0x74c160407590d6 0x32622e8352818f 0x9d40648c330011) (w 0x170c3f385b71756 0xc7443f80088193 0x16dc3ef80c9062e 0x30cc06680088193)) (q (w 0x3262db80c9023a 0x482066c1bd0005 0x3343f640e781ee 0x1e941a781b105f2) (w 0x33421b87e0819b 0x275423d80ba819b 0xc2c202883f0336 0x1a0417c81310dde))) (q (q (w 0x19640f482650006 0x2ee32c82c10ca6 0x51a077c3130409 0xc8c2b040f78a26) (w 0x6d4169865108ce 0x2a1c25b83990526 0x29342f889950fce 0x104407b87ed09fe)) (q (w 0x1f8c30b86930032 0x32c342866b0eda 0x11cc08c81390262 0x12e400188c501d6) (w 0x3dc1358c9e81ef 0x3bc3f082ed0fbe 0x9940f580030262 0x2ec4dd82b903d2))))) (q (q (q (q (w 0x2ee3d2876d0fc6 0x11ac42a8a1d0e95 0x251400187ed04da 0x2434285f5149a) (w 0x2ec3f889bb038e 0x1f8205dc0cd0012 0x17c57840cd80c6 0x31606287f681ef)) (q (w 0x206c3c7884108ad 0x42e222882e81f7 0x180c322818d0d65 0x4364c086bd1936) (w 0x1fb2087c6d11121 0x1c0a088c81b1572 0x45608782850466 0x49615881d50fd9))) (q (q (w 0xb408686ab1419 0x142421e402d81f2 0x29a437c878281f3 0x1cb41bc83870712) (w 0xc4423b802b0012 0x1dac2878504821b 0x16fc30441338706 0xac30680090b6a)) (q (w 0x71c23b831304fa 0x42453889bb0e86 0x4343b183850712 0xbcc022410d8266) (w 0x4ec17487628277 0x1dfc099872d06f2 0xba4417410d821a 0x1fe4099c8250ef2)))) (q (q (q (w 0x1d943d680d8828f 0xeec41440d9862a 0x48e09180028297 0x57e3f081b10fd9) (w 0x5862db85bf0fe1 0x5de41980e510f1 0x1f9a0c0c19d0005 0x157a0c7c8a90b72)) (q (w 0x2efa0cec463033a 0xa1c31b41a3862a 0x7c0d441ad88c6 0x6f64428002836b) (w 0x6d20dfc50d12ad 0xa0e2c7410972 0xc4c0154197832e 0x13dc48581cb861a))) (q (q (w 0x207c0a681f10092 0x17241a785b5102a 0x74e00485c50b7e 0x31320e5c34f0395) (w 0x110c0edc7610d2a 0x12415582a103da 0x76e3a381da83bb 0x7743ff88190532)) (q (w 0x12408e85c90b6a 0x240e5846b0b7e 0x7c42d4862c83bb 0x16d40e5846b03ba) (w 0x280a0e5c0090b7e 0x113c170875909c6 0x217425f887b0c5e 0x17241a781cb02ee)))))))) (q (q (q (q (q (q (w 0x242df811d0b8a 0x77628580028397 0x240e58ca703a5 0x74e1508c648397) (w 0x2d4c1e041df88da 0x280c3428627021a 0x436001850f0992 0x21542d584e31239)) (q (w 0x7be004846b097e 0x16d40f782e915fd 0x172442e866b0b7e 0x171434288490f2e) (w 0x73c3dd41ef8012 0x7e656b8b9083ef 0xa6c0a684f70581 0x2e0c06387548403))) (q (q (w 0x1154100865b0356 0xc18b8c7f18a6 0x31e14d84e7029a 0xc841678c750d61) (w 0x207c0a68685018e 0x19c063c4690cd6 0x7bc5c881f9103e 0x172442e85bf0b6a)) (q (w 0x242e281cb1066 0x1b440de80348357 0x72c42e88330356 0x6ae2e285bf0b92) (w 0x157c03584e307c5 0x7c4261820907de 0x1ae22e82f50da2 0x1aa0f7c5090005)))) (q (q (q (w 0x16fc2da80490456 0x32743d8406b8356 0x1fc2fc8c4c83f3 0x1e4c21583f88403) (w 0x127422c85730d6a 0x156a102c6d10bf6 0x118c0c4420983de 0x26c5c0829b0d2a)) (q (w 0x53436882090c3e 0x8042fc80390a4a 0x1724035820500fe 0x6ac2da85bf0092) (w 0x12452a807e80d7 0xa0c4c68510b2 0x1ae43be82019882 0x2fdc2158573125e))) (q (q (w 0x17ec35c857303d6 0x2720c4c0090312 0xa14134863507aa 0x8162308464813b) (w 0x8142f4809d026d 0xe0c00c8693036e 0x2654115892f0ae6 0x294c004409d8092)) (q (w 0x2742f585f90fca 0xe8204ec049132a 0xaac52980f10c3a 0x102210bc5eb0092) (w 0x6ac024822b0272 0xb1428c421d8b7e 0x85c497821c8467 0x16d40358189013a))))) (q (q (q (q (w 0x16fc0d585c90012 0x276486800280d7 0x21043c781cf0f6d 0xa0414384528313) (w 0x206c00181890542 0xa0c4c0090466 0x70449e88530462 0x7c4110858109ee)) (q (w 0x3c43d881b029a 0x12440288590312 0x17ac20741898012 0x53427b8685149a) (w 0x17320e0c04902a2 0x17ac61f851b188e 0x19ac02985ff149a 0x54408e86850092))) (q (q (w 0x16d464087ff0382 0x6ac2df85c90012 0x16fc2e485b50312 0x157a0c4c06b0356) (w 0x117417a81c18986 0x142405b41cf8da2 0x1b4400a8003039e 0x70205bc85908ba)) (q (w 0x20e4174421788ba 0x72c28b81cf0f0a 0x16fc0d58189016e 0x43a05bc5b50b92) (w 0x14a400189cd062e 0x2a5c0f7855b0a36 0x5417a866b0bf6 0x43e00486d108ba)))) (q (q (q (w 0x454005856d05ed 0x156c22d816f02e2 0x1ad4368845d05ea 0x43c11e800301f2) (w 0x1ffc22e86d1002a 0x16d40358189016e 0x2e0d585bf0b92 0x133c0cc87b50aad)) (q (w 0x1ae001850908ba 0xc5c08e89530135 0xc2c63f82f91702 0xa6c5bd8695026a) (w 0x1ac34280490cd6 0x265454a80090006 0x51c27380630092 0x72c2da800b1052))) (q (q (w 0x2e0d585bf0b92 0x252c54a80cd1099 0x12441483a7132a 0x1fdc08e81d280d7) (w 0x252c164833508da 0x2de0248995074e 0x2dc16281510ca9 0x17ac17f82c90092)) (q (w 0x2e5a05bc0491266 0x2dc11581e910d6 0xe9c16489330bd6 0x16fc0d5800b0092) (w 0xa05bc5b50012 0x3e652184f51086 0x3e42f587450ae5 0x7a439b886b053e)))))) (q (q (q (q (w 0x242e4800b03d6 0x2dc2df81ab0092 0x226a07cc9bb0b6a 0x3d2087c495062a) (w 0x243420f8bfb02ce 0x7b43b08c4d026a 0x3e43ff8003021e 0x2c03580490cd6)) (q (w 0x72c2e485bf0356 0x2dc00486850b6a 0x1ae0ed84428017 0x40c235808f01a5) (w 0x1d3c1d88192811f 0xd205bc2ed0da2 0xe7c35740358da2 0x3d618b869906be))) (q (q (w 0x20f207cc1490005 0x205a087c46d0996 0x17ac0d641158da2 0x1abc27a85ff1486) (w 0x205c14a83170ab6 0x19ac3688463034e 0x11ac16341898d0a 0x17409483ce8333)) (q (w 0x2c42e811903ae 0x230418083a90012 0x71c1c5877d0376 0xd844e081298972) (w 0xbcc3dd81990292 0x283c14d826d114a 0x1fc456b881f1376 0x28b403e84508293)))) (q (w 0x290c05985f7047e 0x24005811913ba 0x1eec018807d8972 0x26ec50781c705e6) (w 0x13d441987971092 0x144c62985d50a1e 0x318a16 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,156),(4,2080894),(5,17046511657),(8,128657491853445),(9,2089296183052396368169931328790534),(10,9445791439210440949862),(11,10805780576),(12,128657491853459),(13,128657491853475),(14,1062975420436652134),(15,14832803936),(16,436884901539946505),(17,2109578592656048038592778732904454),(18,1967611628950800628667345623220230),(19,802211744924353257518410235929),(20,29319771836858589518176262),(21,954832945695694908),(22,136200170558174712865529352221513977963131643986518040),(24,4624936623511923317695286490882089),(26,8412670171246429519968),(28,12953329760),(30,15638241382),(34,12953518176),(35,13423403111),(36,15369789542),(37,1108014715043725414),(38,17114718310),(39,77379369982105933885259872),(40,1130529415048634578),(41,9076870068534930620518),(44,31435318265738588806365201),(45,3837170494450901999641),(47,974901),(48,250093207523016236131294715910),(49,105559626350633),(50,14610298741269880913980),(51,57728051781671),(52,905319193217540233),(53,40878466956459060440101656603214528584),(54,633895425892231583163510210656),(55,118761551708256),(58,990910679572824196),(59,140751716917332),(60,12953501750),(62,42205139041777241392193660625556283398),(63,71335183677961896250147016),(64,9445881521095505600608),(66,60480052191273),(69,990902431893364832),(70,7248511041),(71,74357276821026439626637459),(72,116561655931021),(73,9076843043636752203878),(76,3578965623612878692358),(77,9076870068534930358374),(78,14698422455),(80,100617461989529),(81,11678236816),(83,116556756058177),(85,468396903785332753),(86,3579082729846030344201),(88,7416077563572379189284),(91,106115154485344),(93,833265447067197480),(94,1108009768114151602),(96,29318886388639451832328198),(97,633899656173319997991035486375),(98,105565331554356),(99,315819923577725759413254311322094739464230),(100,472933492654088232),(102,12885696576),(104,67959357408044335892045904457857572870),(107,3247009793179455217672),(108,83568588398616),(110,117111478468710),(111,14294974557),(112,137451906982058),(114,1026937271796539457),(115,65289373785582406273753220),(118,55531042054185),(119,572010483419717638),(120,140751716122676),(121,1252030385236410391),(122,5192871323468699784114859615928438),(123,12215287927),(124,14765260940),(125,954863183070920769),(128,1031445275242553477),(130,100616992120976),(131,819742003801809042),(133,64080152286572414062968838),(134,4320650952787600046249144545443934),(135,120410818682976),(136,116560447045685),(137,15638012006),(138,106115623952480),(140,572010482681241625),(141,128108474212454),(142,16577388646),(143,128108407095399),(144,7969894260933339037828),(145,11678261344),(146,954809304517877810),(147,1153052362061488304),(148,170629770470566454831810438812893722905463927639187481),(153,116561117970485),(155,1126006021392851088),(156,1794195),(157,106115020038240),(158,486444290798067732),(162,8449581669393506705492),(163,116561118920768),(164,564567156693394479603300204641),(165,954873085051469896),(166,2023526),(168,905332938588864564),(169,68915892976481966750433373),(172,77379443782593026330927200),(173,17114783846),(174,70730314867715269238456372),(175,116561117773849),(176,15301681255),(177,53330676359193),(179,12215214247),(180,30226540087638793210314812),(186,486445941139406884),(187,1026937276158959716),(192,10805715040),(193,2109529069008961982502910709399558),(195,29016581061176261829853190),(196,106112603906144),(198,4353900032388126728239),(199,900779306015039573),(200,8634071639125398847512),(201,106115624271968),(202,554003234286264358),(203,12953329817),(206,9445723876415105015904),(207,106113677893728),(208,1148553160883421328),(209,14647012061240264695814),(210,106113677860960),(211,106113677795424),(212,14765695072),(215,31435613377605626835050520),(216,5704785945),(217,891813337170771992),(218,1744992),(219,16040943718),(220,38083487850833777065590790),(222,117111478820960),(223,8449581680390569566304),(224,9445723872020011417696),(226,13422501913),(228,31132976098837046600343558),(230,16040452198),(232,1108007568419635296),(235,468396903651024913),(238,14832853205),(239,1108009767845666999),(240,743151115872550929),(243,8449473576405178662976),(246,1058473471150293094),(247,14832853088),(248,13490511974),(249,137451906982042),(251,564546601781202169278346207238),(252,900826040493473816),(256,14765154444),(257,4649016391476346994729),(258,8781713156154645291153),(259,8449428540408032542774),(260,9445732885267049873504),(261,100616522457190),(262,100617059360870),(263,100067236438178),(264,972892981723054182),(266,83571407069208),(267,1153042464376094816),(268,549710663790868064416356032553),(269,619044377325407096303517343945),(272,125907571621990),(277,8449626709787826757734),(279,117108257054773),(282,5704884284),(283,11602029752402043706506979018667421191080977350662),(285,4501473968481303314457),(286,9445795941158921568352),(293,125906229543045),(296,9445804950009323208909),(297,98966247776308),(302,61026586763311),(304,128654740119714),(306,1031423831544315944),(307,6778748969),(309,8449631200742399557786),(313,4523291815260892398415288331763778),(321,531481937547124774),(330,67404735607373795932684384),(331,14757638481938244452370),(337,1126025815018365091),(343,9445804948359854268518),(347,8449568162992671105126),(349,7969952822022749962372),(351,1031424932129742981),(356,1031441426146426982),(357,1026937276159164516),(363,1044943977483362406),(365,8032096675654088038385333802631174),(369,9076667383459068944550),(372,46733673799686),(373,7010587004609114587238),(378,905329638778912864),(383,8523710517),(385,12752076954),(388,1805968741356404742),(399,105563317854232),(403,140750441865369),(408,810731501515186228),(410,1053962173263806629),(411,1053962173263577153),(416,129208186880102),(419,37178490640624629477064708),(422,7084410011900531949695),(424,3578965623612878561286),(426,13422633063),(429,6778527785),(435,55531042054180),(437,8449568162992670687328),(444,89070240825411),(447,954846689792385077),(449,108312768168068),(450,109412279795844),(451,116009349562500),(452,124805442584708),(454,40878588658329509370252511807982084132),(455,571993440922296326),(458,2048768510207443320906212068868100),(459,490949538082005030),(461,954868686333870134),(462,11953940561512800755716),(466,1062975420436652185),(473,954875284611965060),(474,1026932878649892996),(475,1026937276964839556),(478,21878325319),(479,1071984266945257574),(480,1071967224515027046),(483,31435650271093774254153764),(484,9445881521099733450896),(485,9445723876418326364256),(486,106114550341728),(492,8449581680390435315910),(493,6913040425),(494,14765695129),(496,31435797948646747076239365),(502,128657491853511),(505,1031441426750316677),(509,1824016129241743426),(510,125907236061286),(511,729663412841750553),(514,9224425985282399314074),(515,1157531219925573796),(516,120407396073604),(517,140750441873561),(519,1062975419631042662),(523,4021858630813608386568),(528,14647012067838475313158),(531,9445602257234933448800),(532,172881887584466242222178526794604179824646),(534,163424709612943488351884935172),(540,31133492715769044853112836),(543,1783483732595408962),(545,1126024165952208998),(547,106115086327859),(549,360328107062009881),(550,7248552027),(555,436885452101181446),(556,14027432032),(558,14027399264),(559,3579051192556225748998),(561,14026940512),(572,1126035161941237907),(574,14765695045),(577,14295474272),(581,1130529415317094613),(586,129757741351014),(591,1837526928123854914),(592,1967616580710773271207117301366790),(606,14564368480),(609,14564270176),(610,14563876960),(612,119311307448416),(613,119311307055200),(615,119310501748832),(625,995415928669282406),(626,69826907758642),(627,15772229734),(628,1769972933713297474),(629,1806001730732261442),(631,1751958535203815490),(633,59377654865961),(635,74357498213472275128426598),(642,990909029164458080),(643,121510733455456),(646,121510330736736),(647,121510330343520),(648,121509793472608),(650,995415378645057633),(651,121501739647029),(652,1031434827801575526),(656,1765463836863447070),(659,140202699612256),(660,122610244640864),(661,17114587232),(663,140202699120736),(666,1144036915529629793),(670,4362412064),(676,122610379333728),(678,122610378874976),(681,141302076940384),(683,8191345279406278180960),(684,9445732885817342558304),(685,9445732885816805687392),(687,9445723876418527690848),(688,262470491963644309505084358662),(696,1126035162142490787),(698,1071984269831250022),(699,129203757678755),(705,125351573872676),(715,9408663735839751299175),(723,15369674953),(726,14462819345579271913478),(727,14610393299268996825094),(729,828762947690086502),(741,959377233830682726),(743,140203101831270),(754,1153052361860161737),(755,1026926275405340736),(774,257520544789376820230125551640),(778,138004078960837),(779,1126035161940926611),(780,247727119315181573),(789,9482693894969058492552),(791,117111478075488),(800,125908377215129),(801,2576168112700570624422408457125954),(807,38387896309796549945917471),(811,12214337590),(820,7379557918178792431769),(827,1472735358306844738),(837,21103887997606946652376657574936903686),(843,100067437764770),(844,12953575568),(845,1125997774183284880),(849,970583378695953333385852747782),(852,35737819324457),(858,12953460894),(859,131403519107230),(861,98960409075752),(866,1153061708313116862),(869,17249067104),(871,141304358510688),(872,17248559200),(873,69825498619957),(876,14499438098204019703812),(877,14647012050793696116740),(878,140202498285725),(879,30529029805961730265759748),(881,129208187396260),(882,2150175605558333572413412910489606),(883,4362584105),(887,1126006021661343888),(888,3350797),(889,9445804952208547586144),(891,9445732883617581105248),(892,382842255901630470),(893,14610114065644726198278),(894,459406197741830160),(896,3252501),(899,3252503),(900,6752323573779983917158),(904,116555011227713),(908,9224480051020600803506),(911,2576128490155725788161253572739078),(912,8191327260608715554912),(914,3252551),(918,89070240825351),(921,3252549),(927,262470491963644302907209203716),(928,116561655046169),(929,89070240825384),(931,1108014716319056050),(932,14698307716),(934,468400752277266437),(942,108314177724548),(944,8634121187518869840077),(945,810737003167514676),(949,954852191243370580),(953,990909026882699396),(958,108312969625746),(959,864780198695960640),(964,4362526767),(970,1153061709118423142),(972,959367887982051481),(973,1031440325292736658),(983,633895426002997624247709122656),(985,224307687669826),(988,633895425929192633554361434208),(997,138004079018197),(1010,1053962173800874068),(1013,217709007093820),(1015,14462684238689358585862),(1024,1463728159052103746),(1025,9445723874768790487136),(1029,1648386740300103743),(1033,122060086517862),(1036,9224389965831564861542),(1040,7858884991933553090596),(1043,138003206545604),(1045,114911918678112),(1046,544758907138625930620437962788),(1050,11073413173),(1053,2324505951910792298504),(1055,16577446042),(1059,57181383131172),(1062,1031444725486919776),(1063,8560320698775345209508),(1065,138002938036308),(1069,5192871329514251331994331001659550),(1071,3579051192555890188294),(1077,117112149655684),(1081,9683608118112069390819707958078816019730158264326),(1083,140204511314016),(1087,140200484061280),(1089,1153027620230922398),(1095,328785315336847385),(1097,15301255205),(1100,15089733908562725355524),(1102,8117540284311662231647),(1105,1108007568822288534),(1106,15302172819),(1107,633891798155496993303129145440),(1108,59380540940329),(1117,6778445877),(1118,32988906012713),(1120,15772139683),(1121,14831943740),(1128,486439341317857316),(1132,12349513875),(1141,1049449226176331828),(1144,32988905807891),(1145,1031449123533430937),(1147,120960977666261),(1168,14765719765),(1175,1062977070777671843),(1178,6174507059),(1180,130307497607301),(1181,38085258972452033805811718),(1182,1044961021390299300),(1185,8523710524),(1186,59380540940324),(1189,129208187396292),(1201,633895425966095133300089233584),(1202,3557179428),(1203,382838957232390169),(1206,64874877435911),(1208,905329640255783065),(1216,100063477383175),(1219,8449581673792694001800),(1221,382836206641291283),(1223,16845807780),(1226,125909249663177),(1228,35738154770464),(1233,3691421732),(1240,129205569773722),(1242,14765695177),(1243,30240126844950),(1245,1482916),(1248,14765695172),(1250,116558433886297),(1256,50581561843732),(1258,16040419490),(1262,8523579452),(1264,6174449705),(1266,995354895303745572),(1268,414379549934518332),(1270,12953510041),(1276,15369412771),(1284,15905841212),(1286,463904850171043881),(1287,1507509),(1288,125357210992677),(1290,50583441154115),(1302,490932495651774489),(1306,8523653173),(1307,999917877821104281),(1310,130307900031154),(1311,57181383196737),(1313,8523710556),(1314,486445941139071012),(1316,3984965149813551734820),(1318,67077457846357),(1321,69826236915797),(1323,954868679756455989),(1325,414379549934452756),(1328,109961364119641),(1336,12282405017),(1354,1053962173263904832),(1355,1053962173263806516),(1357,6107603004),(1359,2576128492272046993798200480104454),(1365,15906611327),(1367,1053962173263822902),(1372,3691421737),(1373,4989943235028163053393220659781640),(1378,128657491853352),(1381,572024230804463647),(1386,105565264314520),(1387,12953510069),(1388,48380659310599),(1393,137451705639082),(1397,486445941138989091),(1398,8707917172661021925538),(1401,436884902009765913),(1402,1153027620230922289),(1410,468404601037856803),(1411,8052374124127189899089050991738886),(1413,564532698138107373520033136656),(1420,31435318265738591692202009),(1422,1157550457016320096),(1427,50033685340228),(1434,436884902009708569),(1436,69825498619964),(1440,33551602663466231138893873),(1444,58830852235305),(1446,67076719550524),(1450,77379960363496781145694330),(1454,1031443076219551877),(1457,32644834507276465109377092),(1462,1053968221517553861),(1463,13422633061),(1466,328789163828871193),(1481,120960776315059),(1486,7859141738347891990674),(1487,257520848127785009090075869192),(1490,125357748199465),(1491,12148162597),(1493,4362584112),(1496,59380138156092),(1497,120960574963781),(1500,3984965149811873849380),(1506,436884902009708561),(1512,6510305340),(1513,135804183290052),(1526,876604),(1529,531485236149411907),(1533,100067236438181),(1538,463901001746030614),(1540,827445),(1541,117111277412505),(1542,67076988084309),(1543,59380608049205),(1544,6980149301),(1545,105558821044277),(1549,106115020243097),(1551,486444290798067748),(1552,57177826205703),(1553,65427452108860),(1561,8523653185),(1565,59380138156097),(1569,3579091737048036671505),(1570,3579082729848782200849),(1571,122059079737491),(1574,1053962173263970376),(1577,1053967671761666148),(1592,12349513891),(1598,531454995149824019),(1602,1053962173263577112),(1605,15905841205),(1607,129205569732783),(1614,12953493657),(1619,69823350890537),(1623,8412706208291128672397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4059cab91011 0x52440440318fe2 0x21241c788331346 0x71c24180090f2e) (w 0x2ae440489bb0062 0x1e5c4248009071e 0x2c2c05480ac8063 0x89c03e81fb0d16)) (q (w 0x17c42fb8241043e 0x13fc5268b4d0c9e 0x19bc3cb88490956 0x1f600580090d0a) (w 0x7245ba803510b9 0x2b643c88490f2e 0x21742ad84490895 0x1b441de8035052a))) (q (q (w 0x1ce4120869d09ea 0x19bc36d88990fd6 0x7240cf80090d0a 0xd643c88490f2e) (w 0xd406b821318f9 0x19bc259874d015a 0x21e403e800b160a 0x16b43574035869e)) (q (w 0x2b6274827f1682 0x1f401a813b0f75 0x19bc00180ad00fb 0x20cc3428ab91012) (w 0x21e40048797071e 0x90405540ad9092 0x1145268b4d0d46 0x72430187bb05e6)))) (q (q (q (w 0x13a4056808503fe 0xe3c41988790d0a 0x2c00488490f2e 0x1a72005cab91012) (w 0xa055c5030bee 0x2e00580ad8062 0x2ac056c0ad10f1 0x1f2055c0090d0a)) (q (w 0x21e427d869d047e 0x20cc34280030062 0x20244248797071e 0x2b203ec0091572) (w 0x109a03ec07d1536 0x1eec01a818904ea 0x21e452686d102a6 0x17c434e80030062))) (q (q (w 0xe3c41986850016 0x2ae440488490f2e 0x2e03e80ab0012 0x58449d80a90449) (w 0x1e5c43f808503fe 0x2fb418b831b0d4e 0x9f44cc83570f12 0x212404c83130016)) (q (w 0x13d41ee400b8f2e 0xd629580088063 0xfe01f80430445 0xdf41e7805d0fc5) (w 0x17243f1407d86f6 0x169c41c84b900fa 0x302442481b11082 0x252c0df83ec80fb))))) (q (q (q (q (w 0x11742e8846b07b2 0x71442680a9874e 0x132405440ab894e 0x1f40da40a9909a) (w 0x2203ec1b11082 0x3ec36540ad8d96 0x4ee388887881af 0x220a4c1d5078d)) (q (w 0x66605381538d22 0x87c0e385fb0929 0x7d42e7419f8276 0x67c09d80a70012) (w 0x220cfc5c904fa 0x1b7400141ab809a 0xc4c35287e509ea 0xf403f85eb0bf2))) (q (q (w 0x1240538009033e 0x67e3f688590276 0xaac0cf811b03d9 0x35c3ca41ad8276) (w 0x1d243b580bd077e 0x1f9423c804d0236 0x6640cf8995035a 0x240ad813b0092)) (q (w 0x18ac0d040d7814e 0x136026815b0f2a 0x149c05e82a101f5 0xdc1ae8173009a) (w 0xeac1fe858d0066 0x1f943f6827d01ae 0x46c0cc815b035a 0x295c0cf8049132a)))) (q (q (q (w 0xd3c05380090276 0x136105876a8067 0x21043c784570d95 0x29c004803301e2) (w 0x88430b804c81af 0x201411580d71036 0x240ad819f0066 0x66409d8049014e)) (q (w 0x2436580f08067 0x9f40d7404d814e 0x1a441a1887681af 0x4a08dc0a70012) (w 0xcc420878f0626 0x1343f6811b1036 0x1e3c01188048027 0x9f401985bf1082))) (q (q (w 0x1dac0f480a08047 0x1edc01182bf0b2e 0x2413e831315e6 0x1fb4009813b014e) (w 0x4e00980fb0066 0x1fbc13d885f0fb9 0xac40ea876c8047 0xd5c27480230ee2)) (q (w 0x1a1c1bd841b06b2 0x2f445d889e90c92 0x8e27f84ab0d42 0x6540e3803d0b29) (w 0x20240b485c9048a 0x1cc1c585eb00c2 0x127c3788a5b005e 0x97c12b825b178a)))))) (q (q (q (q (q (w 0x1dc413e835d0fde 0x2ec44f4841b09d2 0x28545e886a10d0e 0x4c01184ab09fe) (w 0x285442f40338fba 0xcaa026c4ab09fe 0x134043808912da 0x8c27487270066)) (q (w 0x27a449a86870836 0xac3508bd11762 0x4c25584ff142a 0xc4c61140238626) (w 0x1dd2011c0130046 0xce0208043136e 0xb8a020c4030ec1 0x13617682990186))) (q (q (w 0x2040ce867b0791 0x2458e881f0d22 0x5ec37d85af0f12 0x4c287879706ba) (w 0xc18784210362 0x1865d588490f2e 0x186030827d0fe1 0x1840d884bd0025)) (q (w 0xc3c3cb88490182 0x12e405540619812 0x18603081b10026 0x4a039c5270011) (w 0x92040c1b1036a 0x2b645e8807d0942 0x20403088f102fe 0x4c4174025861e)))) (q (q (q (w 0xae015801280c3 0x4a03ec1bb04c1 0x174449e408181ca 0x5601e80148113) (w 0x11e2053c0490455 0x70c13540ab8d2a 0x30e34286ae8183 0x562072c6650f35)) (q (w 0x12415740fb899e 0x3262e280c88237 0x1b209dc03d03d9 0x1b443d7406d8da2) (w 0x3600680e682b3 0x23a073c66b0d59 0x9406b408f854a 0x5a633a821881af))) (q (q (w 0x220bdc67b0011 0x1a3400441958cf2 0x67634780088333 0x220adc15b0011) (w 0xd0c004419f8d9a 0x6b630580088343 0x220d7c6130011 0xccc00441bf8672)) (q (w 0x72e29880088387 0x220e7c3490011 0xcf400441d38676 0x7b61a2800883b7) (w 0x22109c6cf0011 0x1b1400442198a5e 0x88e3608008843b 0x22115c6c30011))))) (q (q (q (q (w 0x1b2400442318d7e 0x8ce35385348013 0xa098c1310005 0x4bc001412d825a) (w 0x4d609a8002825f 0xa11cc5130005 0x62c001419b8336 0x91628880028317)) (q (w 0xa0a1c1430005 0x4fc00141418282 0x4fe4a281aa8007 0x822123c1af0445) (w 0x91454a42098302 0x5be0b78232849b 0x83a12ac1dd11ed 0x1ba0d0c1ed0342))) (q (q (w 0x6d2037c46b0996 0x1bca099c13300c6 0x2c4414420f8226 0x17140ec85f5183e) (w 0x3740b788128163 0x5940cd80a281bb 0x95e0e1822282df 0x54c0d5819f02b6)) (q (w 0x6641f6805284b3 0x97e0ad865b033a 0x5c407d86690585 0x117408983f082e3) (w 0xa140b886b484c3 0x5c60d2819306ee 0x8c20c9c0491031 0x664629426982f6)))) (q (q (q (w 0xcdc54a426b833a 0x9be0d7821c84db 0x28a134c0ad04d1 0x6aa0e9c1db03a6) (w 0x7bc13642799486 0x9e213dc5dd0862 0x2b1213cc5eb09ea 0x9e40f78aaf010a)) (q (w 0x9e62ee85ff0862 0x9ee507827b05de 0x6c00c83870575 0x4628384cb0022) (w 0x283c13d82ed04f1 0x1d0425787b084f3 0x5c6179817084f7 0xf32140caab0385))) (q (q (w 0x9be368854d04de 0x9841db84890095 0x684144800f017e 0x88c04d82630a92) (w 0x44c0ad86390462 0x742007c45d0536 0x8c20e8c035032a 0x3c2130c035032a)) (q (w 0x13d45b1858503c6 0x303c07842638bd6 0x2b42f582630722 0x118c0e9821c84c7) (w 0x69401a80010c3e 0x71425787b700c2 0x7c0568263094e 0x6740cc8c4c84c7))))))) (q (q (q (q (q (q (w 0x17740f78c4c851f 0xa3c13082630862 0x98e2188263015a 0x1f9a147c2e90ffd) (w 0x98e13185c3174a 0x9ac148c0ad04c1 0x314a135c43104c6 0x98c13585dd03de)) (q (w 0x1cb417442638862 0x24e400d8019152e 0x10c42de8bf303de 0xa3a135c66d0bf2) (w 0x98c13588390f0a 0x9ae0d582790bfe 0xe2442781c711a1 0x24e43f2801b0032))) (q (q (w 0x17ac27a831503de 0x3c2147c5f90862 0x9e4135828f02ba 0x17e405684310c36) (w 0x6fc083415d84c6 0x131410e816d04da 0xd40ca849b094a 0x641c3801907da)) (q (w 0x5740f789390036 0x2b421882630bf2 0x8740e9826c820f 0xfac2a484cf017e) (w 0x6431c838307ce 0x174449c83ed0036 0x117405684310bf2 0x9bc1b940bf820e)))) (q (q (q (w 0x10c42fe415d8502 0x2b40ae416d817e 0x2c419415d8c52 0x2342f3400b903e) (w 0x13d4089815d04c7 0x57605f81070bd6 0xc54189800f0ff1 0x10c42f584f50d4a)) (q (w 0x177c2f08107015a 0x17ac27a8262801f 0x86410e400f801e 0x3c14386b503a6) (w 0x2b40b6815d0c72 0x7bc05f810708ba 0x1f9419b8516801f 0x258c54b84c9099e))) (q (q (w 0x41c22e80ad0862 0x9e431085dd0c36 0x4a007c1ef001e 0x2fe10a80138362) (w 0x1f82007caab001d 0x154c31a41078266 0x50a099c00f0c66 0x138c06e415d8262)) (q (w 0x3e206ec4bf1242 0x7c25e8039195e 0x6ac0cf822282db 0xd3c15080c4842b) (w 0xa9c3b14263804a 0x5fc00f426b8552 0x9be1a781b100c2 0x852131c29b04c5))))) (q (q (q (q (w 0x56c0d581d304be 0xef428e867684f3 0x8da140c44b0a82 0x69439042378c9e) (w 0xa4e33588a6851f 0xdcc35a812d0285 0xe414981438072 0xab612f82228553)) (q (w 0x9f4010883b0405 0x29c400540218dce 0x6a2005c34f0fe2 0x2c3dd82cb166a) (w 0x80e18987f1069e 0xc4c101826f06b9 0x2c3dd87f104fa 0x6fc0bd804c8017))) (q (q (w 0x2c0e18832809b 0x16fc0278ba48407 0x49c2318278809f 0x28a093c1ab0c72) (w 0xa137c6ef025a 0x65411142af8262 0x1a4c629422382a6 0x10044da83b48567)) (q (w 0x1244452803b0252 0x293443c846b0582 0x283c3f882ed103e 0x1a1400588330536) (w 0x2c0a188328077 0x13d401d86d10253 0xee00588331486 0x50e09680391105)))) (q (q (q (w 0x88c2ff80850355 0xad60058833033e 0x1a4c181807d131d 0x15c12180b48573) (w 0x151454f81d704fe 0x17fc04281cc816b 0x93c05a84490c6e 0x5cc0cd818b0146)) (q (w 0x2d625c85eb06e6 0xa1c137812d0571 0x1e5c05a82850d6a 0x17c42fb829b1092) (w 0x207c3f882b50076 0x283c005883305da 0x7bc12282b2816b 0x45414d812904de))) (q (q (w 0x45605a800b1066 0xa14094c03906e5 0x2d40058833022a 0x13e428e8236816b) (w 0x12e443941158d0a 0x7ec63e8b068317 0x19bc21f818b04ee 0x2f4451681148317)) (q (w 0x1b4425c81190316 0xec2fb85f1016a 0x1fc44248797056a 0x283c176881f0cde) (w 0x204a01dc00b1066 0x290a05ac4bf02d2 0x2942f886fd173e 0x7fc0fd86990852)))))) (q (q (q (q (q (w 0x2d442e805d0476 0x12e43f888490f2e 0x1ac428d80c30232 0x19bc342803b062e) (w 0x20cc50782ed103e 0x105c14040a58016 0x212442e811f00ba 0x44a05ac4b90fe2)) (q (w 0x112405a83e502d2 0x17ac2eb86370c66 0x29443c84ff149a 0x17fc1af83630fe2) (w 0xc5c358851b0186 0x207c33786850076 0x2c4198a0f05da 0x18da052c03b0406))) (q (q (w 0xea05ac55b001e 0x45600588330386 0xd7c1b1882b0169 0x30c2ff80a506c2) (w 0xec18b86b10a36 0x207c33781150d0a 0x2c4198a0f05da 0x2e942da80c68077)) (q (w 0xec0b087f100ce 0x20cc50782ed103e 0x1fc415a803b8016 0x20cc50782ed103e) (w 0xee01d82030016 0xdc41bb81db0d69 0x67c1798067832e 0xec64e87ba814b)))) (q (q (q (w 0x8aa005c00b1066 0x1e5c174403b8386 0x21e400588091092 0x1fc400580b2818f) (w 0x45601a85588167 0x5c265801f163a 0x2cc40f40c7818e 0x47e10981268167)) (q (w 0x1eea093c035146d 0x20244198025018e 0x50c0f940c78016 0x5a610981bf02a6) (w 0x84063c0b3018e 0x2c40488930fe2 0x7ce19380b283af 0x75e0eb8833033e))) (q (q (w 0x14040d18bed00c9 0x224c0eb87bb13c2 0xc5442487970fe2 0x31e063800b1012) (w 0x58422e889d0219 0x5c26580d7174a 0x5dc012801f0f76 0x2c404805f1066)) (q (w 0x17e3f880c70166 0x89a086c6d103e5 0x217402e832d15ea 0x21e400f8803009e) (w 0x1b4408687bb05d2 0x21243cb805f0072 0x202444987f10166 0x3bc419404f8016))))) (q (q (q (q (w 0x13c06388490f2e 0x22f4145879880bf 0x17c05982f10fe2 0xc540278b3910f2) (w 0x7dc063800b1012 0x20244248797009e 0x3ea005c0c70016 0x3c3dc404f8432)) (q (w 0x17e22e8113041e 0x2ce0a981ed048d 0x2a540d688a9041d 0x157c0f78245001e) (w 0xd9c41484cf08ba 0x2c2fa8017015a 0x5c0568114818f 0x31c03084cb003e))) (q (q (w 0x1832063c7e11422 0x43618981d904fa 0x2c08ac313108d 0x5de1c88a3e82c3) (w 0x133c22e88c30abd 0x5c05681770fce 0x32408683130bea 0x5de0058109018e)) (q (w 0x132c5c98ba702c1 0x1f740bb8061003e 0x31c0648c11021a 0x872063c1090016) (w 0xe3431c410d839e 0x3b4414845d0226 0x184454815b0356 0x2b42fa85c503b2)))) (q (q (q (w 0x2c1ad800b036a 0x71c064811482c3 0x9413187dd0582 0x31c0b087e10f4a) (w 0x27c02740c78016 0x27e0d7810c809f 0x143400840fb81f6 0x436089809a8023)) (q (w 0x2d8c2be81e50729 0x17d45938c1f027a 0x4561c885c30966 0x70c14d8143060d) (w 0xea09ec21302a6 0xe2c282403b82a6 0x17d40ec801f0b0a 0x5de0a98ae282c3))) (q (q (w 0x2d20d1c50d0795 0x22a423181ab0d6a 0x76c0e981a7006a 0x6aa05ac5f50426) (w 0x84c01a821d1152 0x2c06380b50bea 0x22ec09e87dc816b 0x16d42db811e834f)) (q (w 0x2c0d380c6823f 0x1ad408f8bb8834f 0x4fc10e411f8432 0x1f740f18315023e) (w 0x69c3ef81bf009a 0x84c00585f5016a 0x8c06640b5818e 0x47e06680b4818f)))))))) (q (q (q (q (q (q (q (w 0x4fe08f835b0015 0x2d400585f51875 0x20b20d3c11f00c2 0x30445b784cd13ca) (w 0x1aec3ee81e30bea 0x4fc00587a5034e 0x1f8c22b41a7823e 0x29c43ef80b50eda)) (q (w 0x47c09f87a5034e 0x15944008026823f 0x5d42c2857f0a02 0x223a013c4b9089a) (w 0xaf20bac05d1576 0x98c3ee81a78176 0x42409f87e1004a 0x1fda08fc0b5023e))) (q (q (w 0x1f7209fc7a9004a 0x2c1ed85b71822 0x29608f80a5039f 0x2cc1b9816f0455) (w 0x2ce0cf81530386 0xdc41b781650d6d 0x54c0e182570456 0x9bc11689d482cb)) (q (w 0x19640cd83050446 0x70c0a980b306e6 0x2ec50740b3833e 0x73c05280b502df) (w 0x87c13a80b2814b 0x195c0ff81d90b6e 0x2941a7819f009a 0x13608f800b039e)))) (q (q (q (w 0x95a052c4470561 0x67c0d580b582a6 0x73e0e182148337 0x1340ad819b023d) (w 0x47e280818a809b 0x15fc31f89810dbd 0x196405a419b948a 0x19e0cf8066816b)) (q (w 0xdcc183812d0d69 0x13451a800a825b 0xe2c260849283a7 0x171452184f50b0a) (w 0x293440287dd03b2 0x134342800b0bea 0x74c3ee41d783a6 0x9c1de844a83b7))) (q (q (w 0x10fc29d85390e4a 0x17144548b490c86 0x13e428081db03b2 0x1fec3358a4d1486) (w 0x134342800b0bea 0x9e0e981d70f4e 0x75e36884f50525 0x1c411481d90491)) (q (w 0x9d40a083030fba 0x1b440eb81290286 0x13d461987f90072 0x2c2fa81d31486) (w 0x262a013c027009a 0x13ac39f870d0256 0x76405d82c280e3 0x303400541d3838e))))) (q (q (q (q (w 0x3320ebc04d0d0a 0x76e005804d1866 0x75c0ed8c9d0f6d 0x171441041d7804e) (w 0x75c64e81d30f4a 0x76c00585f5009a 0x26040c541d7804e 0x17d42e28b49148a)) (q (w 0x140408c858302de 0x2b5c32b8a4309f2 0xd3c0eb810903a6 0x2c01385f503b6) (w 0x1f7a0c5c04d0cd6 0x2a0e9c7a514e2 0x25120ebc04d1866 0x2c2fa81d71422))) (q (q (w 0x2d24139855683b7 0x13d427d8503002e 0x1a142fa818b1486 0x2c2e2804d0cd6) (w 0x11dc04088250fc2 0x117426781db009a 0x3243f040818316 0x18bc03040c98b8a)) (q (w 0x2060c581db0102 0x20a4524816100c1 0x75c50887e10102 0x62c026831f0192) (w 0x9a040c00b0bea 0x62c04086d102e2 0x3241ed87a48193 0x2d2432141618016)))) (q (q (q (w 0x13ec28181590a36 0x19ac342826709ea 0x1e942e287ad009a 0x44c22e800b0192) (w 0x5660c5808102c2 0x68c28381b71909 0x3c4264880300be 0x9c15582f502b2)) (q (w 0x3240c580810da2 0x5b4078405f82c2 0x171402f87b11492 0x17d406487a503b2) (w 0x62c04086d10016 0x57a02fc0270556 0x17c23b81b10162 0x6d2040c18b0016))) (q (q (w 0x20604080610316 0xe452184f50381 0x204368800b0bea 0x2c6026818b08ba) (w 0x3263f3876d0229 0x190c4c5815500e1 0x160c5a4819b0f0a 0x17140768aeb07c2)) (q (w 0x13ec28180c903b2 0x195c3358685031e 0x17d4521834f016e 0x62c01380810016) (w 0x17c05881c5009a 0x17c0d480f080bf 0x9c1558a4309ea 0x204368800b0bea)))))) (q (q (q (q (q (w 0x1f72005c04d0316 0x4c41ff402782de 0x734086404d8d36 0x64202fc11d041a) (w 0x641bc40718472 0x342d98b9c8103 0xbc426085cb01fe 0x2c62bc800a801b)) (q (w 0xaa2013c109004d 0x96401386d1003e 0x12f42458442804f 0x9aa064c00b0092) (w 0x77434a84430202 0xf4020813b152e 0x213a076c00b0092 0x8c404b8bfb0396))) (q (q (w 0x67c13c825f0136 0xf4020815b0356 0xaa2078c00b0092 0xa6c03541018da2) (w 0x534235803d0092 0x7745d9406b8016 0x24c1dc83ed079e 0x17411d81f50682)) (q (w 0x11ac0a6806b0b92 0xf402480410972 0x3c434280dd0016 0x9e01380ed036a) (w 0xd42035c16300c5 0x6d43f087df0eda 0x37403581b481bb 0xf43714027804e)))) (q (q (q (w 0x97c22140dd8016 0x12401e81ab0082 0x144221410d8016 0x11ac2608b5d04d6) (w 0x2a5a028c00b0092 0x1e9a08ac19d0332 0x1f2a028c02700a2 0xa6c333804b00e2)) (q (w 0x2c024846b029a 0x11dc260814480e3 0x14401380710016 0xc7c14d810c80e3) (w 0x1f843b680ee828b 0x55465380cc82ab 0x203c3ba80ee82ab 0x4ca0aac15502b3))) (q (q (w 0x441a081b70d2e 0x213c0f581e900ea 0x43c2658049007a 0x1c40a281550016) (w 0xe12008c051004e 0x199414f829d07e6 0xf40d5810d00a6 0x1d6005815b0092)) (q (w 0x1d2087c2b70015 0x14403881450022 0x77c19a4011804e 0x4741d382c91296) (w 0x2c01e80490082 0xd040ef8a96804f 0x1ffc2e4823b03ea 0x1f7408e8685004e))))) (q (q (q (q (w 0xf402480410f4e 0x6fc15640278016 0x10401381ab033e 0x2c08e8049007a) (w 0x322013c011001a 0x98c3b880ef003e 0x110a028c7f90f4e 0x12401e8041022a)) (q (w 0x1e9c13180510016 0x5ac11940518ff2 0x3263b880ee80e3 0x12540ef813b0669) (w 0xf402089430bd6 0x1fe4189811d0092 0x252c10d41338016 0xf41d3801d099a))) (q (q (w 0xb6422141458016 0x3fc2608b5d0242 0x45404d814508d6 0x12401e80410356) (w 0x144099800b023a 0x2a013c011004e 0xe8c0054051874e 0x4562b7800a81ff)) (q (w 0x2a090c5950015 0x163c00541338b26 0x5562c6800a828b 0x2a0b0c3af0015) (w 0x17ec005416d875a 0x62e058839c82e3 0x2a0c7c3ab0015 0x7a400541918ba2)))) (q (q (q (w 0x68e0f5800a8337 0x2a0d4c5910015 0x2c447541b18bf2 0x6de4ca800a8163) (w 0x2a0e0cb6d0015 0xe9400541cb96ba 0x75e103800a839b 0x2a0ecc1e70015)) (q (w 0x99400541db925e 0x1fe03f800a83c7 0x2a0f2c7470015 0x185400541e78bca) (w 0x306060800a83d3 0x2a0f5c9870015 0x24e400541ed8f96 0x7de24a800a83e7))) (q (q (w 0x2a01ec03d0015 0x146400542038442 0x836207800a840f 0x2a024c0490015) (w 0x92c005420f857e 0x8861b5800a843b 0x2a113c94b0015 0x4ec00542298c82)) (q (w 0x5600a800a8277 0x2a115c84f0015 0x74005422d84a2 0x396072800a803b) (w 0x2a118c5710015 0x86c00540a7814e 0x46e08d800a8437 0x2a119c23d0015))))))) (q (q (q (q (q (q (w 0x169c005423791e6 0x90e4fc800a847b 0x2a123c2a30015 0x10400540a98152) (w 0x226044800a8083 0x432005c1930015 0x2b5c01341938532 0x68c0d442498022)) (q (w 0xa640d3424b82c2 0x7b2035c31f00d6 0x92c435800b003e 0x2e0358049007a) (w 0x1240cd81df0455 0x2a125c03d023a 0xa64086824b14e2 0x2e00880270492))) (q (q (w 0x8c2008ca090265 0x17ac0fb40278d2a 0x292086c00b05fe 0x4340e380a5862a) (w 0x94083410d8016 0x4ce005810d063e 0x7020eec1dd07b9 0x12400881dd01ba)) (q (w 0x4cc0058315106a 0x4cc037810d02b2 0xc545e880288023 0x37600880f08053) (w 0x41c01286a90f49 0x203a06ec00b01ba 0xaac06e813f01e2 0x20206ec0110016)))) (q (q (q (w 0x90c4c782390346 0x1fec34a81e90922 0xa2c14681e50cce 0x534337804909ca) (w 0x73c412408188d6 0x2040a9866704c6 0x1eb4024814d08d6 0x2c62040c0dd1022)) (q (w 0x7143f180dd8b92 0xdec1be82211072 0x436645801c81e3 0x2702047c08f0811) (w 0x1c4069413382c2 0x11ac0478103188e 0xcd41154071854a 0x1040ef808f8276))) (q (q (w 0x474024813b807a 0x4fe00582ab0102 0x20409f8ad70ff5 0x56403580f082b3) (w 0x4fc3d680810ff6 0x12e406e883880d7 0x1f8c1bd837d021a 0x1ae09f87ad00d6)) (q (w 0xdf441c81c501b9 0x1ac05480f186f6 0x1ae09f87ad0fc6 0x223c27a89b50f09) (w 0x10c3b681d513c2 0x46c12f40438052 0x67c0d5803d042a 0x82086c11d037e))))) (q (q (q (q (w 0xc54279402183aa 0x1f8c078801d0bd6 0x4fc3d681930ff6 0x1fea00ec06b0102) (w 0x1394145828d1836 0x1ae335801d1022 0x20943f18ca71021 0x72008c01100d6)) (q (w 0x1c22006c011001a 0x66c1bc821f03ea 0x20e405085c9038e 0x43c0e9820f04fa) (w 0x42400580ed104a 0x23a005c2c5003a 0x1ae024803d0082 0x3400582ab0275))) (q (q (w 0x2e0248011023a 0x2ac01381cb0811 0x1d4076400d88da 0x125c0044011803a) (w 0x11b4013800d0342 0xf4029809b00d6 0x54c0ad80490356 0x2600580110556)) (q (w 0x44c0f884f70419 0x1fa005c14d0092 0x1004024800b007a 0xa43db400b8012) (w 0xcc1bf800d85d2 0x294c4024011938a 0x2400585eb0022 0x1a40f580a28017)))) (q (q (q (w 0x80c108827101fa 0x131c089857503e2 0xdc20440118092 0x24434a82310352) (w 0x65c09c81350006 0x53401e80090092 0x2e00584710022 0x21043c7800d1009)) (q (w 0x139c0db8a96801b 0x28b43ee40118092 0x1e9c008801d8ffe 0x3459c8a4d062a) (w 0x9e00580090d0a 0x172410f81fb01a1 0x1ffc39283bd0fba 0x443d98643087e))) (q (q (w 0x17c42fb82410d16 0x13fc59c8a4d047e 0x1fdc3fd87710956 0xd3c3358009100a) (w 0x492008c6850212 0xc5459c881b051a 0x9c00580090022 0xecc21582008017)) (q (w 0x68c3be82070122 0xf40fb81db02aa 0x4600580090092 0x11c434a829b0ccd) (w 0x29340b881b10fca 0x2c00480490d0a 0x2e00885eb029a 0x332008c1e30585)))))) (q (q (q (q (q (w 0x240308b390626 0x502005c00b004f 0xde03d80a3025e 0xba2029c00b04b1) (w 0x62a034c4ff142a 0xf40aa406b8e66 0x1de4412810a80eb 0x8c40787f9051a)) (q (w 0x682029c0530012 0x2060b381770486 0x1240d5803d0135 0x14c005808102b6) (w 0x20943bc86f88017 0x206187802a80a7 0xa42047c3310ff1 0x14c40740a18356))) (q (q (w 0x2b4116825e80a7 0x28605080490356 0x2c051c2f70089 0x541228a968157) (w 0x1b44045845d00da 0x1b600580ab0226 0x2408885170115 0x2c03680ab069e)) (q (w 0x206040810680db 0x2403680d1818a 0x1bdc007807e80db 0x12426282950ab2) (w 0xf434280390012 0x3dc00580ab0da2 0x1b600480d100da 0x2c050c03d0141)))) (q (q (q (w 0x1f4181406d80da 0x3d400a81430252 0x5602286d108ba 0x24412281310281) (w 0x1240aa807f0efa 0x62403d407f8012 0x1fc007817101f2 0xe4342866b002a)) (q (w 0xf44dd81a30336 0x246189802a80ff 0x26ec03640ab8fc2 0xbe446c877e81a3) (w 0x12c00c40ed817e 0x4e40a68473048a 0x2443bf829f02ba 0x3b400b80198012))) (q (q (w 0x1fc068819b0346 0x284036800b0012 0x7bc2ac400b8016 0x24006404b80e6) (w 0x1d8c0c7815480db 0x17fc356851b188e 0x1240a8857505ae 0x29342f583150226)) (q (w 0x1b43358685169a 0x743d3407f8016 0x763428a4d169a 0x1b43428b4d062a) (w 0x6dc429406d80fe 0x2402486d1025a 0x1fe19682a10072 0x1a1408980150419))))) (q (q (q (q (w 0x5c454b40158cd6 0xcb41508015147a 0x21c2904015813a 0xdfc17484e90c86) (w 0x277420e85f109f6 0x1a14335800905fe 0x11743dc4087862a 0x145c04384a70da2)) (q (w 0x44c00480bf002a 0x56036800b00fe 0x7543688af516e9 0x201442c87b70fda) (w 0x61a03fc32d0072 0x17fc02c86af04b6 0x124049809b0772 0x45c01e8acb03ea))) (q (q (w 0x8ec0fa82eb01d6 0x1ffc34285c900ba 0x4743b887a70fba 0xcb415080bf0cd6) (w 0x21c004807f04f6 0x166004807f04f6 0x5d40578acb030d 0x162043c66b16ea)) (q (w 0x51c036800b002a 0x43400ac009017e 0x57c3d240598016 0x2402c80c680db) (w 0x2a00ac0150142 0x1fe200ac01513da 0x2404080090122 0x31c0504059802a)))) (q (q (q (w 0x5602c8009002a 0x2c00a8ad7004d 0xdc05e8208804f 0x15dc00d800f0c3a) (w 0x66c10583c103b6 0x17c0db81230032 0xa6408e804908ba 0x66053811315ae)) (q (w 0x96c0d481c7010d 0x374061838b062e 0x24c04d83b90bfe 0x12401e823b03ea) (w 0x1a143358299023a 0x2ac00c814b0b92 0xc7c3bc84b3004e 0x2405f8ad700c2))) (q (q (w 0x5453880150016 0xe2c03a40198016 0xc4c5d885eb13d2 0x1244e280cd09fe) (w 0x5456b800900c2 0x29c400c80a10016 0x4b2004c0150016 0x45438c400b865a)) (q (w 0x1e9200ac65b0cc6 0x36c1a340199572 0x1f8c3b687a501aa 0x27844e886a50d42) (w 0x11bc072401b862a 0xb6c3008328804f 0x15c0be8727044a 0x55c21686d90db6))))))))) (q (q (q (q (q (q (q (w 0x28346028c7d04ba 0x186402d81ff010a 0xde004866d0b7e 0x3201ec65b036d) (w 0x101c1834049847a 0x103434a8135080a 0x5743b540578536 0xb0450781a306d2)) (q (w 0x1f9202cc29b00ee 0x31c41b188c10112 0x1daa02dc0770336 0x10cc0d18369055e) (w 0x1641608a0f0a2a 0x16c03b80570536 0x8f4024807700ae 0x15e4ea82048093))) (q (q (w 0x1dc43d381c90fb9 0x16600487f70ff6 0x16402dc4ff0035 0x63c090405f8092) (w 0x230451e81310ec6 0xa840448a971362 0x9ba03ac09d065a 0x323c51e80e100ae)) (q (w 0xcb415088c10d26 0x3840dd8aec80af 0xcd40b88455007a 0x16c058807500ae) (w 0x16e024805f013a 0x66c0f1872d0391 0x72202fc0090346 0x236405d85bf007e)))) (q (q (q (w 0x195c16081c700be 0x13fc2558a15069e 0x290a02fc29b0012 0x9d40598b39047e) (w 0x13fc16081c7043e 0x7fc004829b0b7e 0x2402f87a90f4a 0xd94096405f95ae)) (q (w 0x67c0e1815300eb 0x17c02d40778166 0x2f4c10d40498092 0x13340e68227104e) (w 0x16e0c887ed00a2 0x1041138255152d 0x201402884cd046e 0xd3c0c886571572))) (q (q (w 0x1a2020c9ed00b6 0x14625587dd0eda 0x16fc4ee83971485 0x2d403b405b8012) (w 0x16c02fc067033e 0x1e40ff80850bfe 0x25c400484ff00a2 0x1060248041032e)) (q (w 0xa9c0a2877d02a9 0x188414381370cc6 0x2cc0a98077035e 0x3274020405180be) (w 0x6f43f640418092 0x1db43f182e88093 0x1043ee804900cf 0x2c01e8a968093))))) (q (q (q (q (w 0x16404e82a100ae 0x2c405486d1100a 0x29202cc0410072 0xf43f2406983aa) (w 0x27415080570016 0x2a403480390322 0x259c06c40578da2 0x1640ea831500ae)) (q (w 0x10d2024c0410092 0xf4562405781fe 0x3d409686950d26 0xa6c022813d0d0a) (w 0x644368866d0072 0x7cc03d40458012 0x156c0b585290282 0x18e400786b5050e))) (q (q (w 0x2142ff81e70c62 0x117436881910cae 0x1140048039069e 0x1160208049016e) (w 0x644147800f16a9 0x133c045845d0da2 0x13c42d40498d0a 0x133c045845d0322)) (q (w 0x124109804b0426 0x10402284cf0072 0x8d403587ea8083 0x1260678438808b) (w 0x1e9c34281ff0475 0xd543ee87f70ffe 0x62025c0090082 0x13941a786570086)))) (q (q (q (w 0x12c0048671088e 0x1edc53080368033 0x2104402881b0fda 0x1041a780190f1e) (w 0xde27a805a8033 0x1f743fb83dd03fe 0x1582021c009100a 0x13e428081831886)) (q (w 0x1aac19283230c02 0x28340ff8085005a 0x206c3f684b5051a 0xcc11788591082) (w 0x1041a783550086 0x2400c81090ce2 0x5427680d28033 0x1d740388103188e))) (q (q (w 0x4cc4e0877302da 0x24340846b008e 0x290c51689dc802b 0x166c29c80e6805b) (w 0x2402e80dd07a6 0x8ec01684f508fa 0x94c3ee83550d0a 0x2402087ff0f4e)) (q (w 0x540f682468067 0x5600c846b0082 0xcc00a84f50035 0x27b4006801913da) (w 0x10400e400d8032 0x5600686d3001a 0x1e43ee81ff00b5 0x1b4c00484ff13da)))))) (q (q (q (q (q (w 0x592006c015001a 0x340cf82f7032a 0xa8403a8164802b 0x5ec0df81530166) (w 0x560068015033e 0x2cc205862500a1 0x3400cc19f00be 0xa542ac400d802a)) (q (w 0x27743f684f5097a 0x1f8c342831505d2 0x1f7433680390eda 0x56004800d0da2) (w 0x6e0e2827b0f6d 0x1fa00ec0f10f59 0x1b44020800b03da 0x13d4080400b8072))) (q (q (w 0x1ffc3d3800d005a 0x2a019c041002a 0xa2c22382e909ea 0xc544b2803f0d42) (w 0x1a14006803303aa 0x10400a801d0b7e 0xdc2ac400b8012 0x69433684c5052a)) (q (w 0x1fdc0ff86d10d0a 0xce36883270012 0x25943688327088d 0x54006803303aa) (w 0x34051400b8016 0x56006800b02d2 0x4b410c86590075 0x84c0a981290d6a)))) (q (q (q (w 0x5400581c3034a 0x13e408f400b801a 0x214300811900b6 0x7fc3c2883906aa) (w 0x7e400480410fce 0x10440a800b0082 0x2c46c8010801b 0x560b7800a8023)) (q (w 0x2c00a82f30021 0x1a8c0f089ba8023 0x1404274823b0eca 0x16c301860109f2) (w 0x1a140208085003a 0x195c0ff800d0b82 0x24008800b069e 0xb02006c00b193a))) (q (q (w 0x4b4181869300fa 0xa6c34c81290286 0xe400586d10312 0x1df4248400d801a) (w 0x57412180270582 0x2a008c29b003e 0x560068015027a 0x340cf81c30445)) (q (w 0x2400a80850bfe 0x3400c401580f2 0x2e0058ad7002a 0x20943bc80290ff1) (w 0x1fec064400d8016 0x2c18f800d004a 0x304c047400d836a 0x2c0068061017e))))) (q (q (q (q (w 0x5600580cc801b 0x2b640b187e301dd 0xc7c25c801502fe 0x37c01640198016) (w 0x6405488290fc2 0x13200ec00b063e 0x440cd81a30302 0x7c13182c103da)) (q (w 0x64006800b063e 0x3041854011803a 0x185a00ec1b7007a 0x454349830705ba) (w 0x4e4098801d152a 0xaf40ec800b0532 0xc7c0e4839b0532 0x2094030806d0ef2))) (q (q (w 0x240068011017e 0x20fc043401d8016 0x4c40ae8123067e 0x71c00582990ef2) (w 0xe6c14c8ad503b2 0x13d441287790392 0x8ec0fe84b3005a 0x342df801d0296)) (q (w 0x64030831f0d0a 0x2c008806d017e 0x11c0e8400d8012 0x3400a80118152) (w 0x1cc10440198012 0x2a541228056803b 0x6bc14480b9003a 0x2b41198631035a)))) (q (q (q (w 0x76005845d0322 0x9a42ad81af0245 0x6c4136819d00e6 0x117400e800f02e2) (w 0x76005800d015a 0x7e0d6819904d1 0x9e00581ef0499 0x116408288a304d9)) (q (w 0x7c013855b08c6 0x11c01a809f0246 0x724407817b003a 0x1eac3bc88250fc2) (w 0x54056801900c2 0x66004800b001a 0x940bf89990fb9 0x1e9200ec0190626))) (q (q (w 0x3400e87a70042 0x34008401d8032 0x76004801d0023 0x4c03080d9011d) (w 0x760058019003a 0x5fc1898999034d 0x7e00e801904c6 0x192c07980e90091)) (q (w 0x63402a812b0c9a 0xf4c38087070e1a 0x14fc03284eb0ac2 0x1eb400e82ab0a02) (w 0x2400c81790eca 0x19140c681b8803b 0x11f400e40218012 0x5e401086a109ea))))))) (q (q (q (q (q (w 0x26645e280990dce 0x2f442de8bed0f4a 0xc4c11e8a610f62 0x6423b866d001a) (w 0x2400f87650f5a 0x82008c0090022 0x1e9429e86e702f2 0x117c02285bd188a)) (q (w 0x2d344f48a5b005e 0x1eb4030800d09fe 0x4400983130eca 0x2c00480190cda) (w 0x20c042832a803b 0x7400681851016 0x1d6c39584ef0e1e 0x1eb454d8bed07f6))) (q (q (w 0x53c0308313046a 0x4c3d2853d0dce 0x2c00480110032 0x5cc4cc806c8027) (w 0xc4c056845d0002 0x129c4e2801b006a 0x6400680110026 0x3608480018016)) (q (w 0x232008c00b0fc1 0x1f7a009c5f70a02 0x1f8c00986e50366 0x11dc5e88bed0eda) (w 0x2411480470626 0x660088001001a 0x2c0008c0b0189 0x6c13e81488037)))) (q (q (q (w 0x16fc11480cd008e 0x64000800b0012 0x2c03180188037 0x8401886a0803b) (w 0x1b9c04c80010e3e 0x2f445f68bc50026 0x308429e81790626 0x242df866d04fa)) (q (w 0xc2414b84e48027 0xa0c0c681ff1276 0x14003838117e6 0x2fb40bc8c210026) (w 0xc4c373853d178a 0x19b42df82ab04fa 0x6c00c801d0012 0x35a002c00100de))) (q (q (w 0x182003c0090b7e 0x49a009c0050016 0x14a00cc001098a 0x2c06280130016) (w 0x4c00380668037 0x2c062801b0046 0x2c0834007800a 0x3ea00dc00b0ff2)) (q (w 0x7600080ad006a 0x8c00e80470031 0x1400483130056 0x22003c01b000e) (w 0x3407140198b7e 0x7627f80128037 0x4a00fc66d0011 0x27a400940218956))))) (q (q (q (q (w 0x961aa80088047 0x762014cb4d0025 0x296c009402b8016 0x4e5d88012805b) (w 0x2004c0850011 0x2c1a64017802e 0x36006860c8017 0x2002c0050121)) (q (w 0x2c056400194e2 0x118c05c83070c6e 0x1ec3498097012a 0x3c01382450bfe) (w 0x4c40ae80090006 0x874000802b0cae 0x5400b80070536 0x32c00d40098022))) (q (q (w 0x2604372870103ae 0xb41bd802f00ca 0x8c2fb85f10c92 0x74009802917a2) (w 0x1c155801f0042 0x2e403d400b8626 0x4c412289630006 0x117426182170272)) (q (w 0x16d400c80250e86 0x1c121829b043a 0x27541304003802e 0x8743a181310616) (w 0x54c00382430536 0x3c13e800c801f 0x1400580ad0006 0xb040e380090626)))) (w 0x1c00080070536 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h22 h28 h56 h58 h60 h62 h64 h74 h84 h93 h94 h107 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4023,(R u1 Z3 1),(R u1 Z3 1)⟩,Z938,(R u101 Z1891 101),Z2817⟩,⟨⟨(R u7 Z304 7),Z4148,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u22 Z1196 22),(R (R Z2140 u58 58) u170 170),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u107 Z532 107),(R u93 Z1489 93),(R u62 Z2343 62),Z3415⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4045,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z993 u148 148),(R Z1931 u166 166),(R u120 Z2889 120)⟩,⟨(R u71 Z332 71),(R u121 (R u93 Z1274 93) 121),(R u107 Z2220 107),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z595 u74 74),Z1563,(R Z2404 u43 43),Z3524⟩,⟨Z801,Z1749,(R Z2618 u179 179),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u22 Z1094 22),(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨(R u71 Z367 71),(R (R (R Z1339 u74 74) u94 94) u122 122),(R u107 Z2253 107),Z3259⟩,⟨(R Z700 u74 74),(R u93 Z1591 93),(R (R Z2456 u64 64) u176 176),Z3666⟩,⟨(R u65 Z851 65),Z1814,Z2657,(R (R Z3960 u14 14) u84 84)⟩⟩,⟨⟨⟨Z163,Z4113,Z163,Z163⟩,(R u71 Z1158 71),(R u120 Z2056 120),(R u121 Z2942 121)⟩,⟨Z460,Z1388,(R u101 Z2304 101),Z3324⟩,⟨(R u71 Z736 71),Z1638,Z2488,Z3866⟩,⟨(R u22 Z881 22),Z1856,(R u101 Z2734 101),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,(R u101 Z1898 101),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z312 7),Z4161,(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R Z1229 u84 84) u86 86),Z2148,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z546,(R (R u93 Z1497 93) u94 94),Z2359,Z3427⟩,⟨Z785,(R u101 (R u65 Z1704 65) 101),Z2583,Z3918⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4067,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1023,(R u101 Z1935 101),(R u120 Z2898 120)⟩,⟨(R u7 Z339 7),(R u121 (R u93 Z1280 93) 121),Z2234,Z3227⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R Z1577 u29 29),Z2412,Z3610⟩,⟨Z808,Z1753,Z2641,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u22 Z1099 22) u150 150),Z2011,(R u57 Z2925 57)⟩,⟨Z386,Z1353,Z2260,Z3263⟩,⟨(R (R Z704 u74 74) u94 94),Z1597,Z2462,Z3690⟩,⟨(R u22 Z865 22),Z1834,(R u60 Z2667 60),(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z185,Z4119,Z185,Z185⟩,(R u71 Z1167 71),(R u57 Z2074 57),Z2999⟩,⟨(R Z466 u14 14),Z1392,(R u101 Z2313 101),Z3352⟩,⟨(R u71 Z745 71),Z1651,(R u57 Z2499 57),(R Z3897 u14 14)⟩,⟨Z899,Z1866,Z2748,(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z966 u84 84),Z1905,(R u120 Z2839 120)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1245 57),(R (R Z2168 u74 74) u122 122),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z557,(R u62 Z1513 62),Z2370,Z3470⟩,⟨Z791,Z1726,(R Z2591 u122 122),Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1067 93),(R u101 Z1939 101),(R u120 Z2906 120)⟩,⟨(R u7 Z343 7),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2238,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u93 Z631 93),(R u93 Z1582 93),(R u107 Z2420 107),Z3633⟩,⟨(R u1 Z823 1),Z1759,Z2645,Z3948⟩⟩,⟨⟨⟨Z155,Z4101,Z155,Z155⟩,(R u7 Z1135 7),(R Z2034 u56 56),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u65 Z424 65),(R (R Z1363 u28 28) u155 155),(R Z2275 u124 124),(R u120 Z3310 120)⟩,⟨(R u7 Z714 7),Z1608,Z2472,Z3754⟩,⟨(R u22 Z871 22),(R Z1843 u164 164),(R u120 Z2685 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z247,Z4123,Z247,Z247⟩,(R u71 Z1174 71),(R u121 (R u107 Z2102 107) 121),(R u57 Z3010 57)⟩,⟨(R Z515 u43 43),Z1426,(R u101 Z2322 101),Z3380⟩,⟨(R u71 Z751 71),(R Z1655 u94 94),(R u121 Z2523 121),Z3903⟩,⟨(R (R Z913 u84 84) u86 86),Z1870,(R u62 (R u22 Z2762 22) 62),(R Z3993 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z977,(R u37 Z1910 37),Z2858⟩,⟨(R u71 Z322 71),(R u121 Z1265 121),(R u107 Z2207 107),(R u62 Z3167 62)⟩,⟨(R (R Z572 u28 28) u140 140),Z1558,(R Z2381 u126 126),Z3505⟩,⟨Z797,Z1732,Z2601,Z3928⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u22 Z1087 22),(R u37 (R u7 Z1962 7) 37),(R u120 Z2910 120)⟩,⟨(R u71 Z363 71),Z1316,(R u60 Z2242 60),Z3251⟩,⟨(R u93 Z644 93),Z1586,Z2437,Z3651⟩,⟨(R u65 Z840 65),Z1765,Z2650,Z3953⟩⟩,⟨⟨⟨Z159,Z4105,Z159,Z159⟩,(R u7 Z1145 7),(R u120 Z2051 120),(R u121 Z2938 121)⟩,⟨Z450,Z1369,(R u37 Z2284 37),Z3319⟩,⟨(R u7 Z723 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2484,Z3823⟩,⟨(R u22 Z877 22),Z1848,(R u37 Z2710 37),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z291,Z4134,Z291,Z291⟩,(R u22 Z1184 22),Z2126,(R u121 (R u107 Z3037 107) 121)⟩,⟨(R u107 Z523 107),(R (R Z1445 u84 84) u124 124),(R u62 Z2332 62),Z3386⟩,⟨Z768,Z1659,Z2541,Z3909⟩,⟨Z921,(R u37 Z1880 37),(R u120 Z2780 120),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,Z942,(R u101 Z1892 101),Z2824⟩,⟨⟨(R u7 Z305 7),Z4152,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1199,(R (R Z2141 u58 58) u170 170),Z3105⟩,⟨(R u107 Z535 107),(R (R u93 Z1494 93) u94 94),(R u62 Z2346 62),Z3417⟩,⟨(R Z779 u14 14),(R u101 (R u65 Z1692 65) 101),(R (R Z2566 u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4049,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1932 101),(R u120 Z2891 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1276 121),(R u107 Z2221 107),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R Z596 u74 74),Z1571,(R Z2408 u43 43),Z3525⟩,⟨Z802,Z1750,(R Z2619 u179 179),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u22 Z1095 22),(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨(R u71 Z368 71),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u107 Z2254 107),Z3260⟩,⟨(R (R Z701 u74 74) u94 94),(R u93 Z1592 93),(R (R Z2458 u64 64) u176 176),Z3668⟩,⟨(R u65 Z856 65),Z1818,(R u60 Z2661 60),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z178,Z4114,Z178,Z178⟩,(R u71 Z1161 71),(R u120 Z2057 120),(R u121 Z2943 121)⟩,⟨(R Z461 u14 14),Z1389,(R u101 Z2307 101),Z3327⟩,⟨(R u71 Z739 71),Z1639,(R u57 Z2490 57),Z3868⟩,⟨(R u22 Z882 22),Z1858,(R u101 Z2736 101),(R Z3985 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u101 Z1899 101),(R u120 Z2834 120)⟩,⟨(R u7 Z314 7),Z1235,(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨Z547,(R (R u93 Z1498 93) u94 94),Z2362,Z3430⟩,⟨Z787,Z1712,Z2586,Z3919⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1049 u5 5) u29 29),(R u101 Z1936 101),(R u120 Z2899 120)⟩,⟨(R u7 Z340 7),Z1288,(R u60 Z2235 60),Z3231⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z1579 u29 29),(R u107 Z2414 107),Z3611⟩,⟨Z809,Z1754,Z2642,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u22 Z1100 22) u150 150),Z2022,(R u57 Z2926 57)⟩,⟨Z387,Z1355,Z2262,(R u120 Z3298 120)⟩,⟨Z705,Z1598,Z2463,Z3696⟩,⟨Z866,(R Z1839 u164 164),(R u120 Z2674 120),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4120,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1169 71),(R u121 (R u107 Z2093 107) 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z493,Z1393,(R u101 Z2316 101),Z3353⟩,⟨(R u71 Z746 71),Z1652,(R u57 Z2503 57),(R Z3898 u14 14)⟩,⟨Z910,Z1867,Z2753,(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,Z973,(R u37 Z1906 37),(R u120 Z2841 120)⟩,⟨(R u71 Z319 71),(R u57 Z1250 57),(R (R Z2169 u74 74) u122 122),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R Z569 u28 28) u140 140),(R u62 (R u22 Z1515 22) 62),Z2373,Z3475⟩,⟨Z794,Z1727,(R Z2592 u122 122),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1072 u69 69) u86 86),(R u101 Z1940 101),(R u120 Z2907 120)⟩,⟨(R u7 Z344 7),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u60 Z2239 60),(R (R Z3235 u64 64) u191 191)⟩,⟨Z632,(R u93 Z1583 93),(R u107 Z2427 107),Z3635⟩,⟨(R u1 Z825 1),Z1760,Z2646,Z3949⟩⟩,⟨⟨⟨Z156,Z4102,Z156,Z156⟩,(R u7 Z1137 7),(R Z2035 u56 56),(R u121 Z2935 121)⟩,⟨(R Z436 u74 74),(R (R Z1364 u28 28) u155 155),Z2276,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z716 7),Z1609,Z2475,Z3756⟩,⟨Z873,(R Z1844 u164 164),(R (R Z2697 u84 84) u124 124),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4130,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u71 Z1175 71),(R u121 (R u107 Z2106 107) 121),(R u57 Z3012 57)⟩,⟨(R Z518 u43 43),Z1432,Z2325,Z3382⟩,⟨Z758,(R Z1656 u94 94),(R u121 Z2525 121),Z3904⟩,⟨(R (R Z916 u84 84) u86 86),(R u37 Z1873 37),(R u62 Z2770 62),(R Z3994 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4041,(R u65 Z33 65),(R u65 Z33 65)⟩,Z980,(R u37 Z1911 37),(R u120 Z2886 120)⟩,⟨(R u71 Z327 71),(R u121 (R u93 Z1268 93) 121),(R u107 Z2217 107),(R u62 Z3178 62)⟩,⟨Z582,Z1559,Z2382,Z3506⟩,⟨Z798,Z1734,Z2613,Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u22 Z1089 22),(R u37 (R u7 Z1971 7) 37),(R u120 Z2911 120)⟩,⟨(R u71 Z364 71),(R (R Z1336 u94 94) u122 122),(R u60 Z2243 60),Z3253⟩,⟨(R Z647 u69 69),Z1588,Z2439,Z3661⟩,⟨(R u65 Z843 65),(R Z1787 u43 43),Z2651,Z3954⟩⟩,⟨⟨⟨Z160,Z4107,Z160,Z160⟩,(R u7 Z1146 7),Z2052,(R u121 Z2939 121)⟩,⟨Z454,Z1373,(R u37 Z2287 37),Z3321⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2485,Z3824⟩,⟨Z878,Z1851,(R Z2722 u181 181),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4135,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z1187,Z2130,(R u121 Z3038 121)⟩,⟨Z525,(R (R Z1446 u84 84) u124 124),(R u62 Z2335 62),Z3388⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2560,Z3910⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4025,(R u1 Z16 1),(R u1 Z16 1)⟩,Z943,(R u101 Z1895 101),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z306 7),Z4153,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1217 120),(R (R Z2143 u58 58) u170 170),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u107 Z538 107),(R (R u93 Z1495 93) u94 94),(R Z2351 u14 14),Z3424⟩,⟨(R Z780 u14 14),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4065,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1933 101),(R u120 Z2892 120)⟩,⟨Z334,(R u121 Z1277 121),(R u107 Z2222 107),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z597,Z1572,(R u107 Z2409 107),Z3559⟩,⟨Z803,Z1751,Z2630,(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u22 Z1097 22) u150 150),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨(R u71 Z369 71),Z1341,(R u107 Z2256 107),Z3261⟩,⟨(R Z702 u94 94),(R u93 Z1594 93),(R (R Z2460 u64 64) u176 176),Z3670⟩,⟨Z859,Z1819,(R u60 Z2662 60),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z180,Z4115,Z180,Z180⟩,(R u71 Z1163 71),Z2064,(R u121 Z2944 121)⟩,⟨(R Z462 u14 14),Z1390,(R u101 Z2310 101),Z3328⟩,⟨(R u71 Z740 71),Z1649,(R u57 Z2493 57),Z3895⟩,⟨(R u22 Z883 22),Z1861,(R u101 Z2742 101),(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,(R u101 Z1901 101),(R u120 Z2836 120)⟩,⟨(R u7 Z315 7),(R u57 Z1239 57),(R (R Z2166 u74 74) u122 122),(R u121 Z3142 121)⟩,⟨Z548,(R u93 Z1499 93),Z2366,Z3446⟩,⟨Z788,Z1723,(R Z2588 u122 122),Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1060 93),(R u101 Z1937 101),(R u120 Z2900 120)⟩,⟨(R u7 Z341 7),Z1296,Z2236,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u93 Z628 93),(R u93 Z1580 93),(R u107 Z2415 107),Z3613⟩,⟨Z811,Z1755,Z2643,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4093,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u22 Z1102 22) u150 150),Z2026,(R u57 Z2927 57)⟩,⟨(R u1 Z389 1),Z1358,Z2264,(R u120 Z3299 120)⟩,⟨(R u7 Z710 7),Z1604,Z2465,Z3746⟩,⟨Z868,(R Z1840 u164 164),Z2676,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4121,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z496,Z1421,(R u101 Z2317 101),Z3372⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),(R u121 Z2516 121),(R Z3899 u84 84)⟩,⟨(R (R Z911 u84 84) u86 86),Z1868,(R u62 Z2758 62),(R Z3990 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,Z974,(R u37 Z1907 37),Z2843⟩,⟨(R u71 Z320 71),(R u57 Z1251 57),(R u107 Z2197 107),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R (R Z570 u28 28) u140 140),(R u62 (R u22 Z1518 22) 62),(R Z2376 u126 126),Z3500⟩,⟨Z795,Z1728,(R Z2593 u122 122),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z1080 22),Z1957,(R u120 Z2908 120)⟩,⟨(R Z360 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2240 60),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u93 Z635 93),Z1584,Z2432,Z3644⟩,⟨(R u1 Z827 1),Z1761,Z2647,Z3950⟩⟩,⟨⟨⟨Z157,Z4103,Z157,Z157⟩,(R u7 Z1139 7),(R u120 Z2049 120),(R u121 Z2936 121)⟩,⟨Z443,(R (R Z1365 u28 28) u155 155),(R u37 Z2278 37),Z3317⟩,⟨(R u7 Z720 7),Z1614,Z2482,Z3757⟩,⟨(R u22 Z875 22),Z1845,Z2700,(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z284,Z4131,Z284,Z284⟩,Z1182,(R u121 Z2109 121),(R u57 Z3014 57)⟩,⟨(R Z519 u43 43),(R (R Z1442 u84 84) u124 124),Z2329,Z3384⟩,⟨Z764,Z1657,(R u121 Z2529 121),Z3905⟩,⟨Z917,(R u37 Z1874 37),(R u62 (R u22 Z2771 22) 62),(R Z3998 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1913 37),(R u120 Z2887 120)⟩,⟨(R u71 Z328 71),(R u121 Z1270 121),(R u107 Z2218 107),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z593 u74 74),Z1560,Z2385,Z3519⟩,⟨Z799,Z1735,(R Z2615 u179 179),Z3930⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u22 Z1090 22),(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57)⟩,⟨(R u71 Z365 71),(R (R (R Z1337 u74 74) u94 94) u122 122),(R u107 Z2250 107),Z3257⟩,⟨Z682,Z1589,Z2448,Z3663⟩,⟨(R u65 Z847 65),(R Z1791 u43 43),(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨Z161,Z4108,Z161,Z161⟩,(R u7 Z1148 7),(R u120 Z2054 120),(R u121 Z2940 121)⟩,⟨Z455,Z1374,(R u37 Z2290 37),Z3322⟩,⟨(R Z728 u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2486,Z3825⟩,⟨Z879,Z1852,(R u101 Z2729 101),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4139,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u22 Z1193 22),Z2135,(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u107 Z526 107),(R u93 Z1485 93),Z2340,Z3390⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3911⟩,⟨Z924,(R u101 Z1889 101),(R (R Z2804 u86 86) u126 126),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4027,(R u1 Z17 1),(R u1 Z17 1)⟩,Z954,(R u101 Z1896 101),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z311 7),Z4157,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u120 Z1228 120),Z2145,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z540,(R (R u93 Z1496 93) u94 94),Z2356,Z3425⟩,⟨(R Z782 u14 14),(R u101 (R u65 Z1703 65) 101),Z2580,Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1934 101),(R u120 Z2896 120)⟩,⟨(R u7 Z336 7),(R u121 (R u93 Z1279 93) 121),Z2223,Z3211⟩,⟨Z599,(R Z1574 u29 29),Z2411,Z3608⟩,⟨Z804,Z1752,Z2639,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u22 Z1098 22) u150 150),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨(R u71 Z370 71),Z1352,(R u107 Z2258 107),Z3262⟩,⟨(R (R Z703 u74 74) u94 94),(R u93 Z1595 93),(R (R Z2461 u64 64) u176 176),Z3689⟩,⟨Z864,Z1822,Z2663,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,(R u71 Z1165 71),(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z465 u14 14),Z1391,(R u101 Z2311 101),Z3351⟩,⟨(R u71 Z742 71),Z1650,(R u57 Z2497 57),Z3896⟩,⟨Z884,Z1865,(R u101 Z2745 101),(R Z3987 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z964 u84 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2837 120)⟩,⟨(R u7 Z316 7),(R u57 Z1244 57),(R (R Z2167 u74 74) u122 122),(R u121 Z3143 121)⟩,⟨Z551,(R u22 Z1511 22),Z2368,Z3469⟩,⟨Z790,Z1724,(R Z2589 u122 122),Z3921⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1064 93),(R u101 Z1938 101),(R u120 Z2904 120)⟩,⟨(R u7 Z342 7),Z1305,(R u60 Z2237 60),(R (R Z3233 u64 64) u191 191)⟩,⟨Z629,(R u93 Z1581 93),Z2418,Z3632⟩,⟨(R u1 Z814 1),Z1758,Z2644,Z3947⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,Z1129,Z2029,(R u57 Z2928 57)⟩,⟨(R Z410 u137 137),(R (R Z1362 u28 28) u155 155),Z2267,Z3300⟩,⟨(R u7 Z713 7),Z1606,Z2471,Z3752⟩,⟨(R u22 Z869 22),(R Z1842 u164 164),(R u120 Z2679 120),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4122,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z499,Z1423,(R u101 Z2320 101),Z3373⟩,⟨(R u71 Z749 71),(R Z1654 u94 94),(R u121 Z2519 121),(R Z3900 u84 84)⟩,⟨(R (R Z912 u84 84) u86 86),Z1869,(R u22 Z2760 22),(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z976,(R u37 Z1908 37),Z2850⟩,⟨(R u71 Z321 71),(R Z1256 u29 29),(R u107 Z2201 107),(R u62 Z3166 62)⟩,⟨(R (R Z571 u28 28) u140 140),Z1553,(R Z2378 u126 126),Z3501⟩,⟨Z796,Z1729,Z2594,Z3927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u22 Z1081 22),Z1958,(R u120 Z2909 120)⟩,⟨(R u71 Z362 71),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2241,Z3240⟩,⟨(R u93 Z637 93),Z1585,Z2435,Z3645⟩,⟨(R Z833 u145 145),Z1763,(R u60 Z2649 60),Z3951⟩⟩,⟨⟨⟨Z158,Z4104,Z158,Z158⟩,(R u7 Z1143 7),Z2050,(R u121 Z2937 121)⟩,⟨Z444,(R (R Z1366 u28 28) u155 155),(R u37 Z2281 37),Z3318⟩,⟨(R u7 Z722 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2483,Z3820⟩,⟨(R u22 Z876 22),Z1847,(R u37 Z2703 37),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z288,Z4133,Z288,Z288⟩,(R u22 Z1183 22),Z2117,(R u121 Z3036 121)⟩,⟨Z522,(R (R Z1444 u84 84) u124 124),Z2330,Z3385⟩,⟨Z765,(R Z1658 u94 94),(R u121 Z2532 121),Z3906⟩,⟨Z919,(R u37 Z1879 37),(R u62 (R u22 Z2773 22) 62),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4044,Z35,Z35⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1915 37),(R u120 Z2888 120)⟩,⟨(R u71 Z330 71),(R u121 Z1271 121),(R u107 Z2219 107),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z594 u74 74),Z1562,Z2392,Z3521⟩,⟨Z800,Z1737,(R Z2616 u179 179),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u22 Z1091 22),(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨(R u71 Z366 71),(R (R Z1338 u74 74) u122 122),(R u107 Z2251 107),Z3258⟩,⟨(R (R Z699 u74 74) u94 94),(R u93 Z1590 93),Z2450,Z3665⟩,⟨(R u65 Z849 65),(R u107 Z1799 107),(R u60 Z2656 60),Z3959⟩⟩,⟨⟨⟨Z162,Z4109,Z162,Z162⟩,(R u7 Z1149 7),Z2055,(R u121 Z2941 121)⟩,⟨Z456,Z1384,(R Z2299 u173 173),Z3323⟩,⟨(R u71 Z733 71),Z1637,Z2487,Z3854⟩,⟨Z880,Z1854,(R u101 Z2732 101),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4147,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u22 Z1194 22),(R (R Z2138 u58 58) u170 170),(R u121 Z3040 121)⟩,⟨(R u107 Z529 107),(R u93 Z1487 93),(R u62 Z2341 62),Z3412⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3912⟩,⟨Z926,(R u101 Z1890 101),Z2806,Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
