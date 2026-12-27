import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 16912449615) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047604256) (lf 53332690051153)) (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (lf 1035923583015338118) (lf 1794255) (lf 16040943787)) (node (node (lf 1677893637) (lf 3539327) (lf 1677893637) (lf 1677893637)) (lf 7449468971) (lf 117112149942421) (lf 974951)) (node (node (lf 120409073885339) (lf 13087604776) (lf 120409073885339) (lf 120409073885339)) (lf 1414164371814563866) (lf 16846119067) (lf 1153061708313116862))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 8264866511433774596240) (lf 138553901154406) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602264933595545760) (lf 9445746397716005191840)) (node (node (lf 1302673) (lf 3375457) (lf 1302673) (lf 1302673)) (lf 101716168319113) (lf 14832738501) (lf 139104127393965)) (node (node (lf 954846693886673028) (lf 1695751) (lf 954846693886673028) (lf 954846693886673028)) (lf 35737416622125) (lf 103367511432038389123694614) (lf 8523833403)) (node (node (lf 103914386186389) (lf 117659287601196) (lf 103914386186389) (lf 103914386186389)) (lf 9224218816401005428890) (lf 68725718556701) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (lf 15235113123) (lf 1679557) (lf 129757540286628)) (node (node (lf 5436088337) (lf 3211631) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 1712209) (lf 1144045712696787118)) (node (node (lf 963857191810515078) (lf 92369177608216) (lf 963857191810515078) (lf 963857191810515078)) (lf 106114751766697) (lf 14564384981) (lf 208915598884972)) (node (node (lf 6375612447) (lf 12885450816) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 139103322218653) (lf 3195149))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 774711505958748292) (lf 14564253833) (lf 130857387475110)) (node (node (lf 10109185061857406386195) (lf 3187075) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 103915460059301) (lf 14295916691) (lf 974947)) (node (node (lf 119309428007061) (lf 102265050841116) (lf 119309428007061) (lf 119309428007061)) (lf 20669825044) (lf 1794139) (lf 2089087)) (node (node (lf 14966841503) (lf 15033172035) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 69825364451415) (lf 3375385)))) (node (node (node (node (lf 548899) (lf 3211559) (lf 548899) (lf 548899)) (node (lf 87046201075363972919820304) (lf 117661971955796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 141300197744825) (lf 53332689952801)) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (lf 57727112241189) (lf 1925339) (lf 7315742765)) (node (node (lf 5704491029) (lf 10470088732) (lf 5704491029) (lf 5704491029)) (lf 11879702699) (lf 990910679573217428) (lf 2097336)) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (lf 11585104751532957843482) (lf 68725987057755) (lf 141304359002305))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (lf 2885984291) (lf 565315) (lf 7181492323)) (node (node (lf 1433735) (lf 3490145) (lf 1433735) (lf 1433735)) (lf 828759099802173576) (lf 14832738445) (lf 8523735147)) (node (node (lf 1677910035) (lf 14228185172) (lf 1677910035) (lf 1677910035)) (lf 35737416605737) (lf 122609976533143) (lf 17114833147)) (node (node (lf 88521223348365) (lf 139649520484396) (lf 88521223348365) (lf 88521223348365)) (lf 139101174472891) (lf 105181121517887267174711324) (lf 3326211))) (node (node (node (lf 73735) (lf 3440955) (lf 73735) (lf 73735)) (lf 3020202019) (lf 14295867589) (lf 61029808365607)) (node (node (lf 10805715085) (lf 3408241) (lf 10805715085) (lf 10805715085)) (lf 129205167055019) (lf 12396644407632502292496) (lf 7449944145)) (node (node (lf 48929945346069) (lf 10201096216) (lf 48929945346069) (lf 48929945346069)) (lf 864788446912544936) (lf 1777879) (lf 208915598770268)) (node (node (lf 4228112407) (lf 116561118134336) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 139103053652125) (lf 3211535))) (node (node (node (lf 10268778629) (lf 3227975) (lf 10268778629) (lf 10268778629)) (lf 3154452519) (lf 118760544960648) (lf 7449976939)) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (lf 130303739076749) (lf 8043744303020015894674) (lf 811091)) (node (node (lf 7969822186296669536392) (lf 10469629980) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170428463366166) (lf 8255168603) (lf 14093884496544902529086)) (node (node (lf 35736342749213) (lf 16912449603) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117051) (lf 105785658223678075989245982) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 139652204838996) (lf 106113677910169) (lf 106113677910169)) (lf 106115557171361) (lf 12986944728738600517712)) (node (node (lf 112711552966797) (lf 3473751) (lf 112711552966797) (lf 112711552966797)) (lf 10920688686960707141640) (lf 7315529805) (lf 7315497005)) (node (node (lf 117108257235091) (lf 11543830572) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 1761367) (lf 17181638840)) (node (node (lf 51129505521677) (lf 139649252048936) (lf 51129505521677) (lf 51129505521677)) (lf 105015911276699) (lf 53332555767885) (lf 17249050849))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (lf 6644129827) (lf 1614019) (lf 1925347)) (node (node (lf 927837191354318982) (lf 3342691) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827026571307) (lf 663631) (lf 69826438324271)) (node (node (lf 5838659603) (lf 15033491552) (lf 5838659603) (lf 5838659603)) (lf 4362477613) (lf 999917878962077846) (lf 17114816747)) (node (node (lf 8117414157133615939732) (lf 12482895930) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 139103053766869) (lf 3482023))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (lf 10773096719422698307588) (lf 1630279) (lf 108203214755541699262988326)) (node (node (lf 11879587985) (lf 3539313) (lf 11879587985) (lf 11879587985)) (lf 59926672416805) (lf 5839167571) (lf 7315529777)) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (lf 864788446778294416) (lf 15101272277) (lf 141304224653501)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 9298167940976811278492) (lf 3326223))) (node (node (node (lf 11342585993) (lf 3195211) (lf 11342585993) (lf 11342585993)) (lf 6912598055) (lf 876621) (lf 8255299691)) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 8707709974640019669132) (lf 12544200349672429731860) (lf 2056371)) (node (node (lf 32437673631771) (lf 123155772080156) (lf 32437673631771) (lf 32437673631771)) (lf 1396180759831953430) (lf 14967087323) (lf 141304358985967)) (node (node (lf 53330676293663) (lf 14227767375) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866527) (lf 140202833862815) (lf 3326235)))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 139652339056726) (lf 106113677893777) (lf 106113677893777)) (lf 141300197695649) (lf 12986944727638820388896)) (node (node (lf 385041) (lf 3211615) (lf 385041) (lf 385041)) (lf 10920940892388331913224) (lf 7315628109) (lf 139104127639725)) (node (node (lf 117108257235077) (lf 12886007872) (lf 117108257235077) (lf 117108257235077)) (lf 16040452263) (lf 103367511432038939215151174) (lf 8389615707)) (node (node (lf 10478164982626875768844) (lf 13087637548) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 7010609527555859234970) (lf 53332555702301) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (lf 15235063971) (lf 1613893) (lf 15772442787)) (node (node (lf 2214731785) (lf 3457383) (lf 2214731785) (lf 2214731785)) (lf 10994520702001000833058) (lf 1712335) (lf 140203773485231)) (node (node (lf 118207768879251) (lf 16912539772) (lf 118207768879251) (lf 118207768879251)) (lf 4362477585) (lf 48934106603545) (lf 16846119099)) (node (node (lf 1302559) (lf 123157785346106) (lf 1302559) (lf 1302559)) (lf 864795044787617948) (lf 139103322218709) (lf 3178761))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786243596) (lf 6107586579) (lf 1657385143260282928)) (node (node (lf 10330573011789929414664) (lf 138548666662936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 20669825044) (lf 1843417) (lf 1153060609606910140)) (node (node (lf 12819095707) (lf 14227767363) (lf 12819095707) (lf 12819095707)) (lf 8523341883) (lf 69825498701915) (lf 3227925))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 1695949) (lf 16040960235)) (node (node (lf 5704425491) (lf 3408255) (lf 5704425491) (lf 5704425491)) (lf 3288719399) (lf 119311307530437) (lf 137454121795762)) (node (node (lf 10404369013426501148690) (lf 94569274638376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416524441) (lf 14967070931) (lf 141304358756543)) (node (node (lf 53328528777233) (lf 15033172047) (lf 53328528777233) (lf 53328528777233)) (lf 1581121) (lf 140202699579551) (lf 3522845))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 53330676293649) (lf 16913129596) (lf 53330676293649) (lf 53330676293649)) (lf 175926222913568) (lf 53332690051105)) (node (node (lf 9887797112474236461060) (lf 3391829) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1384489) (lf 1925327) (lf 9224444023324234498218)) (node (node (lf 46730922074117) (lf 10200743943) (lf 46730922074117) (lf 46730922074117)) (lf 4228243495) (lf 121510599237829) (lf 974935)) (node (node (lf 102815008776339) (lf 11274936360) (lf 102815008776339) (lf 102815008776339)) (lf 1414197357364863018) (lf 9224371956933029675162) (lf 1148555359906676926))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 139653412798566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 1433745) (lf 3408225) (lf 1433745) (lf 1433745)) (lf 828759099802173604) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 954848892909928580) (lf 1105999) (lf 954848892909928580) (lf 954848892909928580)) (lf 35737416622121) (lf 122610110882003) (lf 8255266875)) (node (node (lf 121506572230805) (lf 123156845821996) (lf 121506572230805) (lf 121506572230805)) (lf 9224227823600260169882) (lf 68725718491165) (lf 3260675))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (lf 8338730055520019054755) (lf 1745093) (lf 15839297700)) (node (node (lf 5436219409) (lf 3244399) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 6510223437) (lf 1144045712428351662)) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (lf 97318390276241) (lf 14564384981) (lf 208915598884956)) (node (node (lf 2080595991) (lf 13087801408) (lf 2080595991) (lf 2080595991)) (lf 4362592315) (lf 139103053717709) (lf 3244301))) (node (node (node (lf 84122371432581) (lf 3195205) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 14564237449) (lf 1071983720075411622)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 130303739125925) (lf 14698602707) (lf 974931)) (node (node (lf 6789122479188201341064) (lf 105563585773596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 20669825044) (lf 6376104027) (lf 69827243663455)) (node (node (lf 8191210140627843104918) (lf 15033983072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96114251527134608856825886) (lf 69825364418591) (lf 3408153)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260711) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 123159530176596) (lf 88521357631641) (lf 88521357631641)) (lf 141300197744817) (lf 53332555800609)) (node (node (lf 95118293082253) (lf 3359063) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128487) (lf 1053962173398220994) (lf 68726792478765)) (node (node (lf 5704425477) (lf 11274616839) (lf 5704425477) (lf 5704425477)) (lf 11879702695) (lf 972894631594852500) (lf 17181638840)) (node (node (lf 18143888236557) (lf 123156577386536) (lf 18143888236557) (lf 18143888236557)) (lf 105016045559987) (lf 68725718605909) (lf 17249067233))) (node (node (node (lf 4630618117) (lf 3522861) (lf 4630618117) (lf 4630618117)) (lf 6644080675) (lf 581699) (lf 6913024035)) (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (lf 828759099802157192) (lf 15906480269) (lf 8523735143)) (node (node (lf 2080579607) (lf 14362001415) (lf 2080579607) (lf 2080579607)) (lf 26941055115281) (lf 999917878962176198) (lf 16980599019)) (node (node (lf 121508719763613) (lf 105565599039546) (lf 121508719763613) (lf 121508719763613)) (lf 103916399599773) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (lf 3020234789) (lf 117111747289221) (lf 56631493189671)) (node (node (lf 10805715081) (lf 3441009) (lf 10805715081) (lf 10805715081)) (lf 129205167022243) (lf 15101206733) (lf 7449944113)) (node (node (lf 18143619768329) (lf 13087473688) (lf 18143619768329) (lf 18143619768329)) (lf 797232803100295312) (lf 14564384921) (lf 141304224768237)) (node (node (lf 6375596055) (lf 117660629778496) (lf 6375596055) (lf 6375596055)) (lf 4362592303) (lf 9298167940976811344076) (lf 3244303))) (node (node (node (lf 11342520453) (lf 3293511) (lf 11342520453) (lf 11342520453)) (lf 56628003282983) (lf 118761216065672) (lf 7315742819)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 6936768500368374268044) (lf 1744981) (lf 1666398940256026706)) (node (node (lf 7969822190145161576584) (lf 13892812828) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170432221659174) (lf 6376087579) (lf 14093884496544902398014)) (node (node (lf 53328528793629) (lf 16913031292) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117039) (lf 123710025195735) (lf 3195163)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 123159664394326) (lf 88521223381137) (lf 88521223381137)) (lf 141300197728441) (lf 12986944728738600517664)) (node (node (lf 918820095555379332) (lf 3490135) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331929636) (lf 6241755205) (lf 68726792233005)) (node (node (lf 117108525670547) (lf 12482723847) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 48934106488855) (lf 2056315)) (node (node (lf 10477894764999764770828) (lf 102266124582956) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 105015911211163) (lf 68725987057749) (lf 17249050817))) (node (node (node (lf 10000343173) (lf 3473717) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 1630403) (lf 1859747)) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (lf 32438613270563) (lf 647239) (lf 110621361574202983892762670)) (node (node (lf 5838725143) (lf 15435874311) (lf 5838725143) (lf 5838725143)) (lf 35737416572945) (lf 999917328870719638) (lf 17114816731)) (node (node (lf 8117414157133615939724) (lf 13893058618) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472877) (lf 121510733455517) (lf 3514795))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (lf 95119098552483) (lf 12027664488512300269574) (lf 108203214782563847118569510)) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (lf 11068262641749675245580) (lf 6107603027) (lf 7047094321)) (node (node (lf 48930482233365) (lf 117657945423896) (lf 48930482233365) (lf 48930482233365)) (lf 12550824099) (lf 1777877) (lf 141304224522429)) (node (node (lf 12819112095) (lf 139650862661696) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 9298167940976408625308) (lf 3490065))) (node (node (node (lf 11342651529) (lf 3244363) (lf 11342651529) (lf 11342651529)) (lf 88859811084653856798556166) (lf 876611) (lf 7449960491)) (node (node (lf 1677893651) (lf 3539325) (lf 1677893651) (lf 1677893651)) (lf 8707709976289488437388) (lf 12544182333624451366932) (lf 1859795)) (node (node (lf 32437539397651) (lf 126454307012636) (lf 32437539397651) (lf 32437539397651)) (lf 106115288604825) (lf 14832853203) (lf 141304358985951)) (node (node (lf 35736342732825) (lf 14228774996) (lf 35736342732825) (lf 35736342732825)) (lf 864796144299262110) (lf 140202699612375) (lf 3391773)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 141300197630113) (lf 141302345474257)) (node (node (lf 385055) (lf 3277151) (lf 385055) (lf 385055)) (lf 101716168335525) (lf 6241755149) (lf 16980484301)) (node (node (lf 117108525670533) (lf 1597447) (lf 117108525670533) (lf 117108525670533)) (lf 16040583343) (lf 103367511432038939215151126) (lf 8389615675)) (node (node (lf 88521223397517) (lf 11543371820) (lf 88521223397517) (lf 88521223397517)) (lf 9224227824150620029098) (lf 68725987057693) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 46734412128261) (lf 15839543492)) (node (node (lf 3288473609) (lf 3506535) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 1695943) (lf 140203773452463)) (node (node (lf 711652314142883974) (lf 17046683655) (lf 711652314142883974) (lf 711652314142883974)) (lf 97318524526761) (lf 53332287348761) (lf 2072701)) (node (node (lf 2214846491) (lf 126456320278586) (lf 2214846491) (lf 2214846491)) (lf 1135012671898730668) (lf 123709890928797) (lf 3211529))) (node (node (node (lf 22541666164741) (lf 3506497) (lf 22541666164741) (lf 22541666164741)) (lf 11611218085) (lf 14564253893) (lf 130857387704518)) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (lf 97318390292645) (lf 102157552558725185994768402) (lf 1657385142991847472)) (node (node (lf 10330573015638421454856) (lf 139648178307096) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 2523172) (lf 15101272217) (lf 1153060609606779068)) (node (node (lf 14966579355) (lf 14228676692) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 69825498701911) (lf 3211543))) (node (node (node (lf 42334217707533) (lf 3244369) (lf 42334217707533) (lf 42334217707533)) (lf 783718705347707014) (lf 1679555) (lf 15906726115)) (node (node (lf 15944596496389) (lf 3441023) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 119311307530389) (lf 8523800679)) (node (node (lf 102815008792731) (lf 102265856147496) (lf 102815008792731) (lf 102815008792731)) (lf 105565532782744) (lf 16846151899) (lf 1153061709118554334)) (node (node (lf 53330676293661) (lf 15034081376) (lf 53330676293661) (lf 53330676293661)) (lf 35738356162593) (lf 8265145767599913156766) (lf 3178785))))) (node (node (node (node (node (lf 286727) (lf 3227941) (lf 286727) (lf 286727)) (node (lf 87045020344130017658339344) (lf 17046683727) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691389105) (lf 53332690018385)) (node (node (lf 9887797121270329483268) (lf 3424597) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663461) (lf 1794243) (lf 1941613)) (node (node (lf 5704458261) (lf 10201653272) (lf 5704458261) (lf 5704458261)) (lf 7449468967) (lf 121510599237781) (lf 17248755897)) (node (node (lf 120409073868947) (lf 13892911144) (lf 120409073868947) (lf 120409073868947)) (lf 1414197357364863002) (lf 1810525) (lf 17249067261))) (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 9445602263833815416992) (lf 9445746397715736690848)) (node (node (lf 1695889) (lf 3440993) (lf 1695889) (lf 1695889)) (lf 792726454291169416) (lf 13758931085) (lf 1957999)) (node (node (lf 954848893111279748) (lf 1695879) (lf 954848893111279748) (lf 954848893111279748)) (lf 3288719401) (lf 119311441748167) (lf 8255135803)) (node (node (lf 103914386186381) (lf 126455380754476) (lf 103914386186381) (lf 103914386186381)) (lf 106115557187757) (lf 105180088500219139439820828) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 14295801989) (lf 1892455)) (node (node (lf 82209907429036952849055752) (lf 3285391) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167038635) (lf 53331750395921) (lf 7449976937)) (node (node (lf 18143619768341) (lf 102264782405656) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766673) (lf 15101272279) (lf 1711436586065690716)) (node (node (lf 4228112411) (lf 12885549120) (lf 4228112411) (lf 4228112411)) (lf 35738356244527) (lf 121510330736797) (lf 3326221))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (lf 2751782947) (lf 118761216065732) (lf 7047274537)) (node (node (lf 10403094675) (lf 3277179) (lf 10403094675) (lf 10403094675)) (lf 130303739125901) (lf 14430134419) (lf 1007715)) (node (node (lf 7969714099905612644488) (lf 10469531676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228177943) (lf 6241869851) (lf 69826438225983)) (node (node (lf 1318945) (lf 15435874371) (lf 1318945) (lf 1318945)) (lf 106115691405487) (lf 105784551419033653416149022) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 126458065109076) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744801) (lf 53332555735073)) (node (node (lf 95118293049477) (lf 3408215) (lf 95118293049477) (lf 95118293049477)) (lf 57727112241161) (lf 1679437) (lf 8389501005)) (node (node (lf 83418980732527781374738436) (lf 11275395112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 990909030104334484) (lf 1769656)) (node (node (lf 51129237069845) (lf 126455112319016) (lf 51129237069845) (lf 51129237069845)) (lf 103916399648923) (lf 51133398294557) (lf 17249067201))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 680003) (lf 13060772241828601151522)) (node (node (lf 1695903) (lf 3539297) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 8707854109071898083468) (lf 7449927727)) (node (node (lf 47830836387863) (lf 14362402902) (lf 47830836387863) (lf 47830836387863)) (lf 3288703017) (lf 999917878962176150) (lf 16980599003)) (node (node (lf 6936696433977169445004) (lf 12482797626) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021037) (lf 139103322218715) (lf 3416479))) (node (node (node (lf 319495) (lf 3277119) (lf 319495) (lf 319495)) (lf 2751766533) (lf 13758931077) (lf 108203214782563847118798918)) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 1008921229322190992) (lf 7449747505)) (node (node (lf 48930482233367) (lf 10201194520) (lf 48930482233367) (lf 48930482233367)) (lf 864788446912544912) (lf 14564384921) (lf 139105067180253)) (node (node (lf 6375858207) (lf 123158187999296) (lf 6375858207) (lf 6375858207)) (lf 4362592287) (lf 8265136760400524181660) (lf 3260687))) (node (node (node (lf 92919001391241) (lf 3342663) (lf 92919001391241) (lf 92919001391241)) (lf 6912548903) (lf 118761216049288) (lf 7315742763)) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488486564) (lf 51132995624981) (lf 2056419)) (node (node (lf 7969822190145161560200) (lf 116558702215196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170432221659158) (lf 6107586587) (lf 14093884496544365527102)) (node (node (lf 35736342749209) (lf 17046683715) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117023) (lf 140202833862875) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 126458199326806) (lf 106113677893785) (lf 106113677893785)) (lf 106115288670369) (lf 12986944728738600452128)) (node (node (lf 918828891648401540) (lf 3539287) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940888539839889416) (lf 7315497029) (lf 16980484331)) (node (node (lf 86321931657349) (lf 12483354682) (lf 86321931657349) (lf 86321931657349)) (lf 16040452267) (lf 52232641470487) (lf 8523849851)) (node (node (lf 85837127537679366701088780) (lf 105564659515436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 138001528610987) (lf 53332555767837) (lf 17248821441))) (node (node (node (lf 11074084997) (lf 3506485) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 1728707) (lf 15772475619)) (node (node (lf 2214731789) (lf 3408231) (lf 2214731789) (lf 2214731789)) (lf 58826892337187) (lf 778319) (lf 140203773485287)) (node (node (lf 84023517438318590189256710) (lf 15436144742) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362477609) (lf 1777753) (lf 17114816699)) (node (node (lf 8117414155484147122316) (lf 116560715481146) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472861) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (lf 11342749859) (lf 12027736546106338197510) (lf 108203214782563297027211302)) (node (node (lf 7674638256168252833928) (lf 3391859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068532859376786292772) (lf 5704933395) (lf 1657385143260479568)) (node (node (lf 10330320810210796666888) (lf 123155503644696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824083) (lf 14564368537) (lf 139104127525053)) (node (node (lf 14966595743) (lf 1695811) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 1826911) (lf 3358995))) (node (node (node (lf 6198790635083801870468) (lf 3260747) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218610196643) (lf 876635) (lf 7181459499)) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 50031738724379) (lf 138548935098396) (lf 50031738724379) (lf 50031738724379)) (lf 12953526441) (lf 16846135515) (lf 141304358887647)) (node (node (lf 53328528777241) (lf 14362001487) (lf 53328528777241) (lf 53328528777241)) (lf 1144019871287591070) (lf 122610245099679) (lf 3440925)))) (node (node (node (node (lf 1597603) (lf 3244331) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 138553498501216) (lf 106113677861009) (lf 106113677861009)) (lf 7121298999747529801888) (lf 9445746397716005191888)) (node (node (lf 9961593105864873607174) (lf 3318163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716705222823) (lf 14832771277) (lf 16980484269)) (node (node (lf 702645114753925252) (lf 1105987) (lf 702645114753925252) (lf 702645114753925252)) (lf 8781505959783715651750) (lf 103367511405016791359471638) (lf 8523833451)) (node (node (lf 103914654638235) (lf 13892943916) (lf 103914654638235) (lf 103914654638235)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (lf 12013854883) (lf 1459208065340948484) (lf 15839543460)) (node (node (lf 5435957257) (lf 3539303) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318601250) (lf 1827023) (lf 1144045712696983758)) (node (node (lf 963853893275631750) (lf 17046757502) (lf 963853893275631750) (lf 963853893275631750)) (lf 106114751783085) (lf 53332287332377) (lf 68727732019293)) (node (node (lf 2214846487) (lf 138550948364346) (lf 2214846487) (lf 2214846487)) (lf 1135012671898730652) (lf 139103322218701) (lf 3227913))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 22541666230281) (lf 22541666230281)) (lf 11342749829) (lf 13356277897) (lf 130857387704486)) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (lf 97318390292621) (lf 14430150867) (lf 1657384043480219696)) (node (node (lf 10330573015638421438472) (lf 92369446043676) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 2523156) (lf 15101272217) (lf 1139548160517701820)) (node (node (lf 12819095703) (lf 14362001475) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 53332690001951) (lf 3227927))) (node (node (node (lf 24740957888517) (lf 3342673) (lf 24740957888517) (lf 24740957888517)) (lf 1035920284480454790) (lf 1794253) (lf 16846266603)) (node (node (lf 1946361877) (lf 3473791) (lf 1946361877) (lf 1946361877)) (lf 3154468903) (lf 121510330785989) (lf 8523800663)) (node (node (lf 102814874558611) (lf 105564391079976) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 14967070875) (lf 1153061709118554302)) (node (node (lf 35736342700049) (lf 15435874383) (lf 35736342700049) (lf 35736342700049)) (lf 175926223028272) (lf 9371954918371161129118) (lf 3244321))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 87046200935750735069642768) (lf 17047347326) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691389089) (lf 53332690018337)) (node (node (lf 86321394720901) (lf 3490133) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 1925315) (lf 8389501035)) (node (node (lf 1946329093) (lf 10469212167) (lf 1946329093) (lf 1946329093)) (lf 7449600047) (lf 990910679573217476) (lf 2097368)) (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 1414197357163397146) (lf 53332555817045) (lf 141304359002337))) (node (node (node (lf 4630585349) (lf 3440941) (lf 4630585349) (lf 4630585349)) (lf 2617548835) (lf 1597507) (lf 1859683)) (node (node (lf 1302663) (lf 3473761) (lf 1302663) (lf 1302663)) (lf 828755251310133384) (lf 15906611405) (lf 7449960551)) (node (node (lf 1237015) (lf 14227767303) (lf 1237015) (lf 1237015)) (lf 4362477615) (lf 122609976631447) (lf 114248139091603012690067514)) (node (node (lf 121508719730843) (lf 138550008840236) (lf 121508719730843) (lf 121508719730843)) (lf 106115557187741) (lf 105181121531399715726917660) (lf 3293443))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (lf 2751766563) (lf 1613957) (lf 61029942616103)) (node (node (lf 9731940489) (lf 3375473) (lf 9731940489) (lf 9731940489)) (lf 102816082649251) (lf 6510223377) (lf 7449976881)) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (lf 106114751733905) (lf 15101272279) (lf 1711436586065690716)) (node (node (lf 6375596059) (lf 13893107776) (lf 6375596059) (lf 6375596059)) (lf 35738356244511) (lf 139103053717661) (lf 3162383))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 92919001325701) (lf 92919001325701)) (lf 56627600613411) (lf 114362498449544) (lf 1925227)) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (lf 130304812884133) (lf 14698569875) (lf 1007699)) (node (node (lf 7969822190145161576596) (lf 13087506460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7986470935) (lf 6376087635) (lf 14093884496544902529118)) (node (node (lf 18144022470681) (lf 15436636262) (lf 18144022470681) (lf 18144022470681)) (lf 106115691405471) (lf 105785658228184424664121374) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 123705863954589) (lf 138552693194836) (lf 123705863954589) (lf 123705863954589)) (lf 106115557171377) (lf 53332287299617)) (node (node (lf 112710479093893) (lf 3424599) (lf 112710479093893) (lf 112710479093893)) (lf 26940786647049) (lf 6241787981) (lf 8389500973)) (node (node (lf 86321931657363) (lf 11543085063) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 990910679573102740) (lf 17181638840)) (node (node (lf 51129505521685) (lf 138549740404776) (lf 51129505521685) (lf 51129505521685)) (lf 105015911276715) (lf 68725718605853) (lf 141304358772929))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (lf 6644097059) (lf 811075) (lf 1892579)) (node (node (lf 1695919) (lf 3309923) (lf 1695919) (lf 1695919)) (lf 32438747504683) (lf 1695823) (lf 8523735087)) (node (node (lf 5838675991) (lf 15033171975) (lf 5838675991) (lf 5838675991)) (lf 35737416605713) (lf 972895731106496662) (lf 16980598971)) (node (node (lf 8117288054694580748428) (lf 13087752250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 123709890977949) (lf 3449251))) (node (node (node (lf 581639) (lf 3326271) (lf 581639) (lf 581639)) (lf 3020201989) (lf 14295801989) (lf 108203214782563847118798886)) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 1728595) (lf 7315726417)) (node (node (lf 48929945346057) (lf 13892780056) (lf 48929945346057) (lf 48929945346057)) (lf 864788446912512144) (lf 15101272277) (lf 141304224653533)) (node (node (lf 10805829787) (lf 126456722931776) (lf 10805829787) (lf 10805829787)) (lf 8523358271) (lf 9298167940976811344028) (lf 3293455))) (node (node (node (lf 10268844169) (lf 3162443) (lf 10268844169) (lf 10268844169)) (lf 6912532515) (lf 630851) (lf 7449960547)) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486540) (lf 12544200349672429731908) (lf 2056403)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (lf 170432221462550) (lf 8255135771) (lf 14093884494345342271550)) (node (node (lf 53328528793625) (lf 17047249022) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866543) (lf 140202833862871) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3506473) (lf 1335431) (lf 1335431)) (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 141300197695665) (lf 12986944728738332016672)) (node (node (lf 918828892453707908) (lf 3277149) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940892388331929608) (lf 5167947789) (lf 15906726061)) (node (node (lf 117108525703317) (lf 12885426183) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 52232641372183) (lf 8389615723)) (node (node (lf 10478164982626875818004) (lf 11543273516) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 102816351084699) (lf 68725987057741) (lf 1157564759124213952))) (node (node (node (lf 13221568645) (lf 3522869) (lf 13221568645) (lf 13221568645)) (lf 12013838499) (lf 1859779) (lf 15504007331)) (node (node (lf 5435957261) (lf 3424615) (lf 5435957261) (lf 5435957261)) (lf 58827831877675) (lf 909391) (lf 131407411994799)) (node (node (lf 87421443301523) (lf 16912449543) (lf 87421443301523) (lf 87421443301523)) (lf 3288670225) (lf 53332287348821) (lf 16846250171)) (node (node (lf 8117414157133615890572) (lf 117660227125306) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 123709890928845) (lf 3383707))) (node (node (node (lf 1630343) (lf 3440961) (lf 1630343) (lf 1630343)) (lf 11611185315) (lf 15503909063) (lf 131407143526599)) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (lf 11068532859376786292748) (lf 6107619411) (lf 1657385143260479536)) (node (node (lf 10330573015638421454868) (lf 126454038577176) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 102266595197074) (lf 14564368537) (lf 1153060609606910172)) (node (node (lf 10671579287) (lf 1597519) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 53332690034775) (lf 3178773))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (lf 127004935774371) (lf 12175328519692063703106) (lf 109412288176133265261609002)) (node (node (lf 1946329107) (lf 3383707) (lf 1946329107) (lf 1946329107)) (lf 3288719403) (lf 12544200349672429617172) (lf 1728691)) (node (node (lf 10404368998033204142098) (lf 139648446742556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526425) (lf 14832853147) (lf 141304358887615)) (node (node (lf 35736342732817) (lf 14362992726) (lf 35736342732817) (lf 35736342732817)) (lf 1144019321196232862) (lf 140202699612319) (lf 3490077)))) (node (node (node (node (lf 873787397950718084) (lf 3260715) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454617) (lf 139653010145376) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933595545776) (lf 8302034753247350751392)) (node (node (lf 1187975) (lf 3342687) (lf 1187975) (lf 1187975)) (lf 101716168335497) (lf 15906513101) (lf 15906480301)) (node (node (lf 954848893111279762) (lf 1597575) (lf 954848893111279762) (lf 954848893111279762)) (lf 1450033) (lf 103367511432038939215052822) (lf 8523833435)) (node (node (lf 121506840682651) (lf 116559775957036) (lf 121506840682651) (lf 121506840682651)) (lf 9224227824150619963546) (lf 51132995575837) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3473719) (lf 11074183301) (lf 11074183301)) (lf 15235080355) (lf 14295867589) (lf 15168209060)) (node (node (lf 3288604689) (lf 3359083) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 1958095) (lf 1076488969238724782)) (node (node (lf 963857191877664902) (lf 85772107743256) (lf 963857191877664902) (lf 963857191877664902)) (lf 106114751783081) (lf 123709622509781) (lf 1711436586065690716)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (lf 1135012671898615964) (lf 123709890863261) (lf 3178765))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11611185285) (lf 14564335815) (lf 127008761233574)) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (lf 130304007577771) (lf 14698586323) (lf 1007735)) (node (node (lf 101715094462601) (lf 94568469331996) (lf 101715094462601) (lf 101715094462601)) (lf 20669825044) (lf 1777817) (lf 1153060608667254972)) (node (node (lf 14966579351) (lf 14362894422) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 69825498701855) (lf 3277079))) (node (node (node (lf 42334217674757) (lf 3277139) (lf 42334217674757) (lf 42334217674757)) (lf 1035923583082487942) (lf 1925325) (lf 15906726059)) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 121510330785941) (lf 1040503)) (node (node (lf 120407060603027) (lf 11274838056) (lf 120407060603027) (lf 120407060603027)) (lf 34638576050203) (lf 14698569883) (lf 1153061709118423230)) (node (node (lf 53328528744465) (lf 15436734566) (lf 53328528744465) (lf 53328528744465)) (lf 175926223028256) (lf 1843297) (lf 3326241))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c2582c12b0252292240acb0510292fbe44284f097db04bc381836c8fd30d1419e80b08fcb237c3f247b58f6a1fa23e4c7c9013920e62a987068f6f20e43db8beb90a60ffa5f4c37714b12f9e1bc8a5897cb045c2ab850897c71bbc28381610a192f8642b883d14692f2604882f08f631ec440a4a4f949e0a62409c8df10252a063c88a1e949f293c409487390e611da441ca8111052d165e48b4497bf180c0ab4bdd820a2f6e29e820102ad2f661e183fc968b1ca44f78a07168a2f5e3768bc297ab1e445e74bd38a9a1c2a5e8c25b0c792f3e2ac8706979b15743854bcb87661e4c3af4bc98e5227bc503869b16892f1e07881b6978b04142794bc3888218ea5e0c3b5042a1d7c25581b6977f1a843af4875912e1e9623b87a510e92ef604882f2977709a41ea836a8fcf22ac3f34bb9888e18fa5dbca4f0fc9198e35284510cc52ed61d682c505e12ece31784570cbd28d63808a3497630cc43478baf8e360f0c3a08bad94ba0ff25d5c04b009a0dba5d4c6a50d5619744b94ba784022adc3a0486f8986131c23b808310de23843df4ba58aa2143a5d1c10506c5222e47b888a9743129c33f848a973f15dc0c3484d8f9a23144264b9d84ba0a9a5cdc1d51733034405847d7801604343cc88e10fad2e5e3178b10972b09745c9c44f0c7d2e460f283fe971f09141ad4b8d879e0ff253eca7d10892e2e5328b7e9713137c2834b8794a2239a3d7c7af06b92e16318863a97070464285479b8f3621bc23b4b818d56176c3b64b7f8e2a1d025bec36116f729943a04b7991be23b25bbc6790d820c6c18a839a96eb115c58d86f30cbd2dce37f83cf14692dc605d80b908011dbe268851a8edb1dbc36f876c962f1c841c14887842a085c4e6430f86320c3c154488591da1ece46f88848f5f20c441a87af0f6623b44438b1696df1bfc1ec836c96db133c2964b6b888618ea5b4c6ab0da92ae63c48ab896cf18cc31e487190e211da5b2c3c307091fde3d987f696c71e143ad4b6187de0fc40584b5f8f0e2d762f7877e96b70f644e94b5985820e825abc1170b8e2d5626e850896a71cbc39a8a2496130f945844b518bb61daa5a7c1cf16530e741d081d316512d361d7875a96970de45974b4985a60b6433682bc968f1bcc2844b458e561cb42454b438b8e2d061da875a967f0fac1f680b0967b0aa411982aa9677164c30c4b398f261c2259bca7b09e52cd63c28706966714d42a484f309a2254a598c25b05552cbe2af870e965b29ec1b04b2b86aa0d4c00f4b29862602c2593c62f0c752c9634e863c8fe723ac3f94aab880620be57083628f5b20bc3d68aaa9647128c250875696431e443834b1f8e521d5a58ecb0308d211ac22084cc9637115c2974b198e361d0a58bc4f5162b1b9c3a14b138aa61c32588c4430c7d2c3e1bc8aee961b007c218843308d12c2e17582ed0956024a584c3e701612c1e18681d301612c163d88832960712e425d846a9603157c56e47f98f6a1fe257fc8ef1053233c4144afd867e02c257dc3e907392be626f850895ef1ebc4524af586ee1c32579c37715dd2b5e379863315ae142a578c4d109e52bbe2af870c95db1f6c3f5c8e30fd52096475882495d32ba44184aeb8a6a1c32574c8df104d2b9e2af816a955b2ab44414ae58d3a1d62571c25b05492b8651d88549037238c40d4adf8de618fa4edc9db003d1c463c8871095bb1e4c3884adb888618ec379850695b324a44f980b095af044400f4ad589c203ba4d7c9af122a007a40fc7ef118a207a2adc55b043e05aa569ca0b0f162842324c6490ed1202e462880a95a31d9c55188a0959f1bd431f4acd94a2203a565c1db030d2b261ec876a958f20e447b87e08d5b1ab43538ac5813a11dc3e488e310e12b0e24485d089f31bcc27c863e9583294c1b64abf8aa22af62dd85089577171c3ad4ab98e521d6255bca5d08052ad61e78ab394aa0ff2558c85b115322ac4544aaf8aae1c32474c61311d22ab647588a2955721542014aa989ba14ba553ca5b11912a263b488f5951223d245bc8df116d210e3da8842954b16540fd8612954723dc47a4aa1916e2a7e46f88fa953b1cbc37c41d78c5e1972075c1d701d604ea54dc5db0c252a660f98402952f17543b34a958b8e1d72549c8fb107b237c41e4a9191f62a3e46f888e951b137c37c4a8b84da193a544c8f710a520de3da8836950f13742954a8582b22a0e4178a8191d61f8a53fc71b11a71bac3a188d314fb23dc4734a7b94c620d253cc11109c2142253bc3770e1129d646986ea8f73027403087c711c21ee2539c70106dd29c604582f28fa321b43d5c09d0f561f42537c24b06b529b611d828094d710e42794a6984020ffa533c35d14cb29044764a638f66221a530ca5d07fd297e10083ff0e86297642a8a5b91d623a252cc5570e15295e27386f8916723dc4594a5586d6294e4298a5191ee20e2527c8df10ad29360cc819700fa292e0b981711493002c04e879d11c61f22523c08502e61f0c3d0c00b0f3f1e843cf485d8f6a2172522c8eb1105290e00584770f3e23744394a418f5e20c251fc71b0e8128f60c083a0947723ac4174a3987560e4c1774a378436083c0584487890e007a51ac26d06d528ce381812f0a761472518c2710d5a193a517c133145b0f341b64a2b8986166430c4a298886141a513c33107f9) (ReplayFast.packedGroup 6 0x1a0a4f7c12718dd27ae1a083730839279e1608c870039278e1aa8c790035277e1aa8c5b0b8a05f400d87370739276e1b6835d13af28ec41d49c38e72160a4ccc6310df126061aa83530909259e17282e3008923de39c88f70739252e39a839a925b1cd457d433d874a0cf41a28928826f0d542708137030603ba494cb09016205ec1cc49258aee1ce4484c909123f0d4c1d0491b8dde142a488c6f70a19242639c848511ee0d541d048f7830a1212475c9f305820b1400988e580362352471c6f706a62386218850c812700f404948df938e0b1400989c705820b1400d88c491bb0eac59548db8e362df246cc0a7169d235e3818c9a803f24c400f48cf9272233a466c9051199231648c88c491ab24a44ed48bf925a22fa45cc935117122c648488b0915f24f445748ab921a22aa44ec9111139122e492848a90e3248c4384851808e2142219c0570865109e48e842688b30c6c652405580aa29b222ac4bb08b110ae259842a88a712cc229442b88561152229c42b08a5122e48f848a803b007424540138026122a00dc01b0915007e4f1801e919f27ac00f48cd9296007a462c9c3003d22fe4ef801e9173279c00f48b192ce007a457c9ef003d22ae4c0801e913b266400f487193ae007a428c91b003d1216242801e886710cc00f4427884e007a21ac435003d11ee23d801e886310c400f4437886e007a3d4c8510f51213e428884e8fff21443ff47f190a21fc23e2c8510f8911de44e8476813b227404e400b913a002a435c89d10d51e8e46287a2900b237440247dd91ba1f723ecc8dd0fb121a646e886890c7238c438479d91c61e7242fc8e310c51f0647187c08f8f23843e3480791c2201a40cc85f103120ae42f882a8fa7237c3e947cf91d61f3a423c8eb108d031645580c4912722ac449487f919e233243bc8cf117119de47b867681c323dc070472791ca1c9a375c8d90dd51f5646d86ea8fa7235c37547cf91aa1baa33bc8bf0ced18b6457862c8f9722c431644db90fe136a23bc87708ed03863ea80e0818b1f4c062409d8f9e02723e3c7c701391e9e3e5809c80171e9c00547a38f46002a3d4c7a9001532963bb86790d812cae2428b2a909b0cd44264b0580962c12437c4b110dd2ad637f8ab49667157c5994ca38e0628ba5fbc42f17ed2dde25f8b76969f02b45a74ad7886e2b5a3dcc0490f71326e29c8c9a978317245e04b0186ee2c02518c701146132861ba8b3896eb15245ba4bb58d322ed22adc3770ab509ce026827289b710b426d462d885e18b221ec42908791ace25b86b28bd312d42f445e5896a17922f3c4b50bcd0186024806080bf012402f4455809e1152229c04f08a5132625884c8826b012c09a439f89720e7a5cdc4bd173501d60288074899b12e4266414180a6050209dc053027504fe029813e94db0c44536427f80aa09fa35fc4bf0d7d09ee02a827a8503015414045fd897a17f2274c43509d11af625f86bc8d8312fc36046c3897e1b0a2fdc4bd0bf51166219845884fb015413e413d80a604f2616c315185903ae02980ea992312f425c8c90993f2fc43a1478f8f1e17bc3104c9d88ae196a64dc4d1025e146a3e6c7cd0139319e2d08c6699331a943c14c9788ae26da3cec79d0015325642388eb11f10ab6156868505d9324e07881b09923187c4fd4c8f91e60e14425c85f10952c1e416884591ee2112400c0d1160d1e6600582510f3223844004c8d893e035253ac8f714e9322e0bb838699130b041cd4c878e6e0e6a642c43909dd320e16182429903042c3cfc17700161e7c3f64c7f8aea15c43bf4c7d894e12a41774bef97de1d0a63dc3ab18f31cdc162839a98ef1cdc33c877c98eb061c1ce4c7384b60bca638c5e30bc22b12636cc6d013931be0788164840b02741028c6d8f8e23843fd4c6b84b6190a634c6b50ef9319e0848b7898cb09b4355865298c71c543a1480391c6200a630c26306d5317e131826d17662692426c325066e0f8c426809c8f9b23143e6439f893a13321ccc39f0de20e6262ec4a70b952cae2bb8c5b035a02345954c5b8aea15dc1ce4c59937226fc2ed89b698af022c0d64c55874a0fa42114c5386e61092628c4570a55313e1af88150525313609c852c98971a143214c4989a213c2623c4bf0976198204bc03b012d20c638a8830988b085410f85ce9887128424e846498831a9454b4afd868e2bf261fc0f106b930f626889ca981723b46054c3b8e861b9c2774c398dc613c261bc4d10a3930d613c86bb0cb9174e317865a8b9f174c23e85ce986701ac5ce4c318dc6305a5bcc35d106320c45bc8742985f049c2ea852c953f17544188a9f0ecd30b634082cc9857097431e4c298582090a613c4d70bae1462612c7150ed5219646e88649847041408482048f7b23743de4c218abe01cc2364af78c26223e57b888e97431bbc21a875b0eb215cc5d04c1f81fa303a60ec12f181d306e3818a189833151c2964c1786ba29ee53d84f0982b21741ff4c138e3630462cd874290f321e423b4c0f86ba2a0c0aa4c0d8a7a04146024c0b8d0a1d22604c15b176e100a603c37b0e1d30160ae8c0395060d72600c37b0e192b761ba8adc97ff171c2844bfd89ba15042844ba58b762e92442cbf5110a1d0a5fdc10502b92fe62af807308d12fde314862b14852fd62c984f097e7294c5f64bf18dce)) (q (ReplayFast.packedGroup 6 0x29346778077168a1d6c3ab83b3076a1a140b8892713b227c44cf896d049603f46588359107620b44228ca5065a03f41ac8833105220b442282d905aa01e403e82b3160a0db436f8a4b070905c65a287570eb60ed41d9810519be20b441a8a510fce298c0b88cb482e70cac03c82d882e3337c4168a51108a32941258bed106620a441a8a63020a1a1419682d905aa0acc4608cb900f201f40b883850dbe276c5d5812902562d3c38385350a8e27744fa82ae82e305c40b98bcf169d32e64b889770f1e25ba460ccdf106620a4125832d05aa0acc16c88351152298c3f3882d108a0414460807900fa15be0fa853d0ade055a460c53d19be20cc414824b065a0b5415b82d9105a29444228ca5146a21fc41a8a63020a25a44b28cb90dc630c427985870b2200ac431886f11821acc36c4cb994a22fb44b78a3512e6276c654836a996b2fb44d489a112be32d44d1878f8a8e1e3a65aca35134a2fb44d0853d03ea152465d40778dfe01dc5d4899f049632c441d8bed146a2dbc1b58a0919522832658c9f31476211c1ac8cc301fa25b25d4c9f30766335465c40778e421bfc67a8cdf105a2a8c3b584b514a20dac1328b6f025604a43b48bab17da20cc41487b1106a22a453187e7108a21343548077076a2c5c1c2856b1752179444c889b0fd6206c3e6817705760cac02e807904960a6436282d897531c8437f876b070a15ac25a8b6f025604a45d587611872257c0bb8cb10fde016c3e681ff181901de39086ff19be20b4551876b096a29441b5826316de04ac0938a3517da1da45d58833105220d44548a630fce21143b0875f0eb61a143768cf704960cb41c282d902de01dc0d98ba900f232d461cc53d0bfe07d461c4cf793422dd44d24cd38026334a67ac69d179533be52689c906f61c2c66f882d14a22fb4673c5491395336e26a84f099a31e4c3c289d29667007400d8013118929363c98caf0f0a274c37f8721149a20f447d876b0ed217542ed86a50d56272c66889ce949b2fb451a8b6f06d6272c65489ce909b1bfc13486af03170dac549876882eb251c3c9884d1286092c4a8894d120629bc41a883314c620a40ba83d907ae0f545a2875b0eae0ed4342893f02120cb416c8079010201f43e3870710c210f459941758f2621344a1895114de20b44228a51129e25344818949194a330c49f8109031605d42ca8cda82eb20d43fb882d108a065c0cc817102ea01e404087ab149a21e415987230705062e3c9884d1286092c537818b19b72f544aa418b905a29444228793109a250c6528aa3129a240c4a481f903d61f343d587df19b62d143ab8685065a20cc414882d108a0b5416c82b7031602041c2872510f1336e37f872116de1dac1c285db02e604d2661c3b50ebe1d6c389872b0e5a0e140b781b1036600e4255801b024121364a783b31985207e40f8a0f12b226f408283c319dd207e40f89b5128a0414673884d1326337c194824b105a28ec555888b10aa08041fe89b907820f3c4df8b450efe2d742ea88d7136d21364d8891319820edc66f8961147607cc42a83ff08060f3c1e6884c998326cc660481f8786207c67a8cdb19be29bc4cf4cf5928633ce6638cf190aa324e51d8a6e903f324c40f8cdb19be25b4670c0fd06b9337e082835c99b70f0c676481f99260b3c1e18189076e336c3c8878519be284467086ff0e42214c528884515462dbc1b58b17070a1dac3b48129025609a413286730ad605dc40f82ba99bf0f0c082835d105a28ec528885507fe080466f8a1e99270f0c4a88c93127e0424677c35d19db28ec42a8ceb866a0ff2649c94f07860edc661878512b61c8419a8b8d10a621544228a3b070a0d740b78c9299c714c4297877519c533a62a48706998333546604ce78f221e144dc89bf04021bfc1e783350802214c5288b7319cb333c4dd4cd18a923342671c6f30cb5330e66a8cc299c3332c5054cdf87861bfc1b5826316de049c51a8bed14262dd450d4cdd89862b1266dc69d0ebd33663398cd78016208415d4cd58eb61d7c395872d0d42004a658c9651961334e00d801d11392bb60bb8aed0269334622b865b0de614aa667cbed06d60db465489b6999b1a1436e4ccb8402332619a8400998f0ca41fe4cc599560daa661c75b0ebe1cac39686a1003a006c4664cc18eb61d7c395872d0d4232fe00e801b135d32f600e801b116132ee22b815d02ae01640938469163610e426784f2987303fc0ae815700b6017465d85950c3213dc2588429195630e41b54cbb93c227e450f8cab194d2db609385d516d932e63ad875f0e561cb435088e5803a239265bc5d9158932ae1348caa996b0f6437f8a51108a2a8c65283850ed61f340ba889b0bc932ce5f688d7078217543bf4cb18dfe1c8458b83850ed60acc2b5879e995f1e4c3c889cc995b220445084f70c3210e4260846c995709945824bb79082224c28e456f81fe165427b84290c3212c4025856f07aa0aba2b7c0ff0b2a186427b84b108522c12157c12901fe1ea458282af07020e0c2b786e70e4613c42cf887887ef2edc0ae434b87ee02841a54ca9824e098c5ba4ca78dfe0daa652c269055e0dac36f838299371ad432d4c79930625fc5244c6f8756022c1754b7d8dde14225a7c9e113f224bc5244b2b864e1a1c562416782ca0a7c0b34afb875629c2536c6b50c6a) (ReplayFast.packedGroup 6 0x1e3c5624d659a2a04ac0ab4d6386460f441fe4d618f92357e123879c9abb24ec4f68ac49ab724bc4f08ac49ab30ccc6abc1fd080535560f7812b02b521d643a85a49aa7070c1c24d518b3a1a3439f4d4f896212d43084d4d885a10a42774d259a4a10f22a2c5450c41352e27186f899570dac655836c9a9318cc21b4d47811a011269ccd390cb935161eb836c9a87280c00e80130036233a6a0c5d50ed534fe1e48cea91cb27cc4724d3d865a0cd44ca4d3b87c20f7c3e44d3984c60914149437f8dba0dfc26387c89a6f07ec1ff4d359a2e13c424985a69a67161c3094d318c561942697c04b0092056a696c4b1096e1b6a695c8a90c2d34a621a84370df1349e25884b50c2d349602d802f0531348e26185910c21124e278849309e5169e3d288970b4d3486216842909e5347e19183c507f934764d48d1b8d3a1d7268cc33303fa100268bc4d30ac613c268ac1bf03821daa680cc6d0411330e25b84b50ecd2db6216842f14e9291e39085df1a010dfe36e86d709860dfa3c7c6af0ed101de03b897b131e1e3c1fc898712820dec5234b07930a34523c7c97b130e345c4a0897d160e04144c88b450eb60ed41ae895d105a20d4528888b0fce298c4548cb313121e3c4c5853d03ea16545b64b078e420f6437f89871a2e25040828b0712ba0d744ed882d106a049c0978aa314c626243b585d5198614b431084cf1962262a661c12f0a922622583c941130e04144c2835d160e330a68bc9410f261e443c2897d131626441008d1690171c8437f83c307fe214c528884515462dbc1b58b17070a342c3b58769025204ac182822d0ad605dc139880b0fdd345e0828cee9a2b004c00e801b1155342e1e48c30948f0414523870b020a291c1ae883514c620b455185490ab226244c584d1197e08046588b4519ea25743ad8331076e25e2523c7910f0a262c68589909457065c5158a470331344e2ac870c9a230cd4687c20119e9343635586fb0ecd342e1008cee9a1303940904d078c2e3416366876c9a07134c2c384f08c131b6c304876c9a030f743b54cff8e561a543ae4cfd95c20d6a472c01311c933ee263861699f3286c67c8a149667271c5994bcb820a1a743af875717960edc37689630c761c1c21c853519be20d453184f7178a165426889cd0a8e272a677c35d079233ba67cc4d1196132f60098cbc99ef2f140158497010533d63d6835c99df2b841ff4ce788a21a9432d4b6d8a92055c6588b6d0c2533561258aaa998b0f441e987a6997f1c841e482b2997708040f98970997315246034cb591161f82658c53d01fe16542784ca58e420aca61cc62f0c7930c6390807c97bf196c32f83190d812ea622b862f1766196c18c86c104f619e4119863c96a31d9c526ca910a31292e2c3859110f1230634286a50dad207e39083c907fa23d403e456f848a18bc592437f8d52218a159c6fd16a105d62a4870c80fb1bec355876880ef207c03b8a0f126e28044e88959137a05d4082807d144a0acc50e878f142e14e42688cdf025e1c0c416883514a2222c3f38bed06de14740ac83d707aa09b402e83598f4e21a421542b392b2283c08282b319d2285c381812f06de098c1368a21055e0d7c12287070c5e18fc22d865e855f04bc268853d105a20d444587e714c60aba159c53d020a20ec4208a450fce224c6748a1709a204bc157c8d717be13c203ec761179e01f20bac9d10f1a1e5403eca1d144a28044f4893702ea20ec649807c82eb0f6437f8bed146a2dbc1b58a171952288203ec10507b21c84426853d0dfe20ec4208a51107a28ec4238a450fce01f447d835f01c21dac3b48247049a177c2ec86a900f205d43018cda82e700ec0db4077903e01dc4d589b5128a1e4c1598993020a092c1af882d106a20cc528888b0fce1fdc454887f02e60f041ac89bf168a1dfc3ad85d5076a235c4b089b70f1e0abc4dc43598f2626c448986ff07c20f7c1ac83b512c20dfc5e789b889b3004c65f437f8a7a03840fa85950f9a055c30981970fde04a42ec817886b30f043c9875f0eb6108c34286ed063e0dfc1ac83898a6a1c1a1bfc12f19d226da1acc36f02b2098c136828d13761b5c195c6a50cb905ce3c982b31326092c082835f106620a441a87e7105a29444d889ad17da26dc19589bf168a1d6c3ab83b50d0a25840b9878f137214f40fa8595181a055c618805b19890cae51a89bb0dfe333a159c3b3198106464eb835e82eb02743e688210fde0aec0bb838882e317642ef8ac481c301740ff815c80fb16540fa884d0a7a1bfc3f08881114230e451586130c3220f42ec88fb0ed21aa42ef84c7158901e60ae815700ba2c1203bc81f02ea01dc1ec8cd1168a1d6c3ab868500f2249c4ec89f113922ea44cf83b5049625b407e8359105a20cc4148173065a0f5c1ea87ab0f4e0b6416a808100fa0dfc15982b710f21e8458284d901c101e61ec8cd1168a1d5c3ad83c1020a337c41688351066222c3f38a63115220a40b883b3076a0cac125888b108a1a141ea83d707b20f0419682d905aa0dfc15988c100f201f42b78a4b169e293429c84d1025e13c40c88156949b1c1c2a389dd13ea24ac5244a4b89aa04a407048c192ee1dfc2ea88d719d225ba195c9a912be1dfc2ea88d713422d744d182af8a7a07d42ca861282e30dec4e9877f0e16175446b8ce680ef))) (q (q (ReplayFast.packedGroup 6 0x393466e88531c7d39162a989b50a9226dc268855f128a080448989ad1362391443988690856392c44a888b10ba228471f8cdd0c2d391637e871d0d52366c5a8890111fe10ac42e88a910d238fc30b84c70f4d390634e8e409a0b10046e386d8825b1d543868aeb17aa2b744d58785137e26e4722812d0402157c4a248a7955a13ba096c913135a26c445384c70986157c2a48553128a26dc4da84d11c9a214c4508e3f0c26161c727812d151e23ec3e883d31a0a10023e8c6fd1c8e2b14215871d0d522d42096c549136e1bf42a989b50abe251448989b11c961dbc215812d0fa1393e48989ad1362393c47f889311ad393e3558b811b360f4c38e8ac49c9b15244db86fd0aa626d42af89450986131c48989ad1362222c5518e4b0ede04b4723842b0d562e046cd83d11c731c7471c4e4790da21a43d58cc50d5e1db2453c6171142294444588a70d4a1aac4dd8e470cc21144725c5490aa626dc4da86fd1c93134428c4e4784c62fee37f83cf06d5229e30b88ad114e21fc3da86db063e0cd4198897b13262cc402c855f0aa625145fd89b49c8b1d543868bd50f0a390e2a48c589c83096c61c4e3f87a20c9c2004e3d89ba141a71dc6ab00fa1db438e81709c731c7c5624e378d561bfc45e88b7108623ec3b685d506da38d609385309c6718d437c4e3183f62aaa717c5b10a1138b638f87669c5711142834b83888a2e0a66ec4c719b923f648088fd10ba21fc200860f0db538a62e389609c4f146c37382b29c4b1b8c6554e238cbe38461198d909807300c0ab47558eaa25ec5ea89b9169633a438389451c2226da6eccb4b0e1e25142a988d71369374656084008eab2f544dc8add13560cd46e88755136a29544b083b7132629bc52088570806080470f894494ab07ec0848cf48fbf2b841ae47559ba22b744d5833517aa26e448989ad0eaa0edc34e896103f6100c429885510ae294451d881306b60d74123802d1c0203c407e80f7137625143d186650e0209b45b98a350aae1f7c14b8a5506de26fc5a283c1026a016409387570a2205943bf85b103aa17ea3aacdd115ba1d542e383b88eab37443aa89b30eae1bb4396872b09b2112431d47558eaa3764710c4df1c2f154c5144be5840207ec4a28be512c1374670b89b51ba2376439685b10eb5387e2af87069c2f2b744d58bd51372385c4b081fb0b2a0cd42018855148a33a44db84d10a6e04242784cc19982264a70ec5491b65386e1008400824b0fac35f411f823e003c0924e1984320d1c2124e179c2e1d6c3af872d1bb1385e4d985b50b92376426c872b0eb12b763c9870715ba2f2e2a489b695bb1e4c56e89bb0e120dd44bd8377128a1c1c5e58e158aa626d2709cac704c6375a5e5cbd5137204141578e0106bd2b763c98bd513722c044a28ce9136e2f2c4bd8add1c23154c4da8e0f820a0abc66f4bcb960225145ea83f90f2620e44da810504da1c044dc812f055e0dbc1af883b049629144c98d810b0a2f2a563c36f158e0562706c9b51c17155c4a24e098b2a381e26884f10a323816522888c9c070dd43844e01848a092c61c869d132537fe1368c4e9bfb224c41a4dfb8aa21c1a6fcca63108137de18d86be9beb04144ed4df38ed21b9c5e24db5825e04146da4df1866a0f3c5f08b8c9bdf113c01f86429bdb15443854dd18eb21d7c3958dd09b5b199413686ab06de36b43274deb8f2236326e8c9b30b6237426f4c1f502ad379e25086429bcb28d452984009bc71e143be4de1952601f26efc5b90f221d6a6eec7850e15376e12b825f090d37664d986950d3613626ebc62f0cbd37563178d90949f293c2014dd38dee14226e8c5c309b1373e2aa850a8e8b1d14553caa70db129561e68a551b9b0f346e5c1f107fd37261008c0c9b8f21fc42c4dc595c2337a6e1c543150d370637184d109aa19443ce886708a50fde0808aab080600941fb4db7862236da017c101166e05743f18a3b148a0d7c0178bc4966f00940138b3699130d4c6444dbf86aa05f41ce4dbd840204a43ce87bb1b7a100442b885b0fca22a40ae8617017a01826dec2f906722c126ddcbed1b12235a6dcc6ff021236d26dbc23b059936d61e789da9b630f3c1b641dd8a8e17bc29585310dde13945ae81dd027535861268d60966f2cdc1af4199832e06640e280850f821f22135c64f0c9a09ac6d84db38fce22a40ab8c2f0c2536c63e884529b5f09b451a86531b5b21dc41f40fb80b603ec0ae4dab8596090a6d4c4430c7e369e379850a9b4b1cfc38b871910f12bde29e8af711ad2ade55b87489b472dfc6d0caa70dad367e13682969b3b1f944524d9b8dfa176c3b34d998e82365e532835a9b2b337c6c9ca651631364632f865b1b1f0c6413d4d8d8a8e1c1a6c5c38501be0e0c1c2866d02ee1fc443c45458f1615126c4c8931081361e3ca8bce95a32b443084d8593460ec44b84af18a722bc26c1c78b179d2a6619a8a989b0314e46244d7f8a7a131c0ff8b3a8d5b1b7436b84c709861ab26bec3d9194a35ee5498bec9af31e343844d77868a10926bac53d17e9297e2c98a5e9ae70f6451a8a93186135c61eb83d50f4d356e4fc8d5a9adf115c5094d6d84ca051c1b74a71868a29c26b5c5d5184935a60de81cb0c2506ee1e383ff03760e126a2c12b1a89322e26a8c8a8a8b17bc2a24d6786ca0a5a3c7c8631a76) (ReplayFast.packedGroup 6 0xd72737c335052539b61fe84031b9a0f2c1018ac49cd70ccc101840294b31e3452c488f911e1842734c5dd0bae2b12733c0f101fa2af44b04e6581e216142844e638f921e74730c0f306b9397e34787489cbb164c53dc10514ce04143a18cdf0dce29ea72dc4c108c939662218b970a1e091472bc0f106c52b6e38a874316fe16143428ada9cab2c4c4da4e518d0e3942729c32716562b14728c7170e8126be09689bd0c26154c4d74e4b84b6110c3214e0d8f1a26fc62c87150d561d9a4d7c5850b362584706850f0a12111427089ae9c8b1abc3548ac4910b164c4424e3789a204145fa48e991d21d0a714c6350d81385612d82a29c1b044c08d89ae95432a843294e01866a2ada447c88f0a3136f629e89b50d0a110c5c786429b47110c2874d898a1216143a14be5848a2e5a56ec78d0e0d29865bf83cf14c123f63558da28fa3164c3a447558dca1d0a36ac75d0da71bb431e46cb8a5e14ac0ef86c981c604ea326c7df14d109ae42188ac825b04b43aa8785137e2b744d58bd5137209ac326897b06f2251410086ff079e1b244db8c590a7604bc36586170da63742364c7550f0a26fc56e89ab025a19344bd83cf0dfe2f544dc8379128a080448989ad13621b244dd86d506620ce419389930d3a096c3218439088626d4082853d17ca222448084f70b2238ea36ac7550f0a26fc3558add135604b41e786ff17aa26e41bc894504021c1448989ad1362374420081270256214c42c8a51154621fc1b5807d0eda09c438e871f0baa337429686d90de61394342863d185609544d746c98c9a25ec3aa8785137e2b744d58e411766264c13183311569193613587550f0a0a0c33289bb0c9a2ea43178add13561d5419a8283025a1c143c289bf17aa26e44db8c590dfa1b54520883d0d92240442e87d103ca08044a28e150d3a38041e78c390c760db41af8257024e03c46c8845d02c91f4656e840313551b265ea8add13561d543c289bf18b21b2236ac8fb0d930f3c3b6464d8eaa09ac33289bb0c5e04b43c289bf15ba26ac5ea89b9122626b44d886a50d5e1b2432d845108ae26dc62c86fd1c1a1a7431d8439088626d429b84d10a3222344458a8f148a228447d84ef0c2e348c2c381f104061f42135c7550f0a26fc56e89ab079e2b744d5875511fa193409687050f0a2f544dc8283137e244c4d886ff0daa07c41018d891ca223ec1358ba9137509ae37f85110d5638dc03e86e504d5362637f845108ae26ec3558dae8dab1bfc19a8de5080226ec42b84571ca119363aa812d0e0a1e144df8add13562f544dc8913135a26c44bd8379128a080437f83cf1b1226d429e81050daa214c42a885714a222cc5518a3b0fca0dac1b6864d06be05740938227004a14c42ea8dbc8dab0f3c10084011c7e0ce436a4d898eaa1e144df8add135604b41e78bd513720de44a282010e0a13746678d891c1730544804d8988ae26ec35586ff0c9a22f4421876d185e0db2667c4dd0a5e370c0ef85fd027616c407185088c9b114422b89bb0d5601f4372864c8dab1bfc48989ad13622f9445688d11202341c2ea85df0bb2333c30c86d50d561aa44dd817108ae164470546d58ed21b5438e849902e1333e3668cdd0e3a1da25f2c9ad136220dc3da884306d60db466789bb04de2c14080835f004a057248ac88b151e228447d8d0691fb04b43aa8785137e2b744d58bd5137226dc62c86fd1c8a114447e833512f60de44a2853b025e0f3c1b68d890a3d23f648a8e4508aa11443aa8785137e26dc37e8bd518b22b744d589b9122626b44d888fd17ca26d42688519151e0f3c7254be5936e2f543aa878518b22454722845511fa11444df8add13560f3c3aa8785137e1bf456e89ab17aa26e448989ad1362392c5478519099e1b9c3b5890110ba10040fd8e2917c923f63aa8785137e1bf456e89ab17aa26e41e78e53107a0dac131862f0cba1a9447e876c9ca71d543c289bf15ba26ac1e7885707f939163aa8785137e26dc37e8bd518b204b43828add135626e448989ad136239141bc897b066a0f3c728885711f6392c2008b810eda14dc0fd89bb0d4a26d44b0865b022e171c5a34e51879e20f41b58b7304c639366eb89ba9c97215c45288cb11f610043b682b303e2080c35786a90e3e2b141bf8cdd09321842722c6fd1372251429d83cf025e2fb4713c841107a224c47d8e269c8704bc0ad4e1593260cc470a4e0d93260cc470689451c2b0de44bd8a6f15c22e32706c2010a76100c558cab10c2d382e6e189b4955b2ab43094bcb8a921152575c7c70f7e020a096c7550f0a26fc56e89ab17aa26e4575870d025a2f2c7058e4507a6177c0f886cb0c2e1b4c726885308011b2e45088ad154621743b686cb0801382e3aa870d17aa1e147218bd51372130c3868aeb15ba26ac7068d230c2e26d41008e0a9c1b1c3470a88a3148a1c345758549136e1344249855f020a25125e5c7550e1a2bac5ea8add13561e144df89b90bb2392c70688a11ca22f2a706c6170c2208042c38e0c9ca31c7c55183cf0565392e2ec8e4d1142157c2a98945136a08046994e458e1a2bac5ea8add13561d543c289bf1372157c2a48553128a26dc62c89b50dfa134472286ab1c961c743148d9b0f9e23e2725c201122626b44d888631c96185c456885d1c7e1f24727c3390805392e48989ad1362)) (q (ReplayFast.packedGroup 6 0x23ec0ad851b1b3607fc26b86a91c8a33742cb861082a32a5c3a2853b025e1c0c48989ad136201740a88d3b0f3a089413289af04d60dba1b8c74500b626ac1b886cf136a2f6c54b878d137e35ec1f083df0a2231644dc853b025e1c0c48989b1180e01743d388690856147c44a883710860d7c143836e980f2a5c3a2805b13560dc44dd86cf136a2f6c4dc853b025e1c0c709815908a21f84445851e97b71e546fd46cf8e8a2a5c02d89ab025a26f43678d8713711b3e082853909a204bc3818bf50d9e0abc444835f0f6a2cee143815895bb077c09d4a97936e0dc44dd805b13560a0c674878d1751227e1ae8e650e850dc63a2812d137a1c0413683710a6a15642a98549137226d44db86cf825e38dc6fc836e86e319941b8889f136a137436788b781e2229e221850a8d9f227c4da837104da1c0402d89ab0e8a050c09689bd19d2361c221878d137e2aa438a86ab08a21b3c32988bd116a20dc3e7835f0c4e091431f489f86e21c0402d89ab0e8a04b44de8913135a26c40828d8715ba26e44df853d0e2a1aac3678bf5110222243d98a51154629d43da88ed19ca35943b3862901c235441ef8cb68d9f1aac1368701099e1ba46d6864f024e22dc29688fb152d0dc6136870100b626ac3a289b7025e0dbc41e88fb06e21c1a2b3c43900b211a21b8c701025a26f43ca8e0c80f32944459836f0ca2049c228852e80b70fe414187450286016c74589b480b71d140a1828307f20dc41e789bf1cea26e410083cd079604b44de8913136214f42c98c710f921eac42f805b0dc61c0c3808367136e26ec2a484570ace056c02c846b08d2130421c88a71675016e48989b106e20f341e58c710f5621b44d6812d137a1d140a1828307f20f3c4df8e7513721f2436785930a7a016c097836f04da099421580f5186e38146c0405b866a244c4d88371079a0f2c63887ab10da26b409689bd0e8a050c14183f9079e26fc73a89b904021f2442f86cf0b2614f44db84530a92301c2b38cb900b2016c44f8bdb00f232b409383651166325c4dd86651a61227e6b680f48acf227c2c9853d04021f8c3f28a45114a3a2430c85e90986159c68184ef020610f265cc5490e8a244c4d6815b02ba049c1b280f5192e26ec332862b1ace22f43284c9788ae338a638c74502860a0c1fc8371079e26fc73a89b90a7a080409689bd066601746bf88ad0f6a359c0ad8665024e04bc4dd89b70a92115c6718cb88d9f1d140a1828307f20dc41e789bf1cea26e41e683cb025a26f448989ad136229444298d59040214f42c9884111521864744883f0f6220ec52d8a450f921eac42f83350986369434386cf10c634942b384ee86e33a344da8ccb08a20fe4141874502860cd41b889bf1cea26e470d8e2510a6152444589b709a228ca1b8ce8d136a332c2288745025a26f448989ad1362325c5b989bb08ae26dc29c86ff0e2a04bc61b8371112a2234547826910ba296c47d8d191aa21da461286a918e1325e37f812d137a1c5474689b519961d1448989ad136220ec528883d14b6214c47d8d511a321da4612807d0d521abc4dd8c71192d389674689b50e8a14f47124ce599ca1d12712c3351d1a26d466584510e8a04b44de89ad136208042c98e1b10a6215442b885b14a2222c5228813115235fc59d84c11d1e040c7128a3309de26dc21c845708da26ec02c826d1d23199414b4e8f8e8a386c42a8a451d1a26d409689bd1d1e133c6ba4b678d0a2d9a747ce8d136a1d1409689bd040214f42c98e1b10aa216c5228db31b0226da746c3f90e8a0a0c0a18e8b8aa63002672ca3519c93a261008e4c9997332c4db83f905061d140a18e858a923002726c53d0b26184a665c3f90e8a0a0c0a18e85137e393452888531cea332c4dc4e758ab239d2726c745025e1c0c1b8826304da3932742c2830e8a050c1fc8d7b1d070dec6894d7b825a26f438a8745137235ec1594e778f6a2402554c4dd0a86370c55486cb03be14242b885fc9c871d1438683fd0aa2150c42b89b9136e1f941008e429ceb1e2c60340f581ea040c3ce4e718b162b126b3c7b51032359c0ad47458e8a39c2739ce1111e61d0a3a2ce8513561d144df8e831be225ea738c9bb0c5e1d144df86ff1d0a26ac1e7812d137a1c54741897b1c2224043b486a50cba098c1b5833514a2214c5c64e1190ba20dc4218e7707f9062e37f865f0cb6098c352818a8e8b3a0c4bd8e85135625142af812d137a39c436f87030e0226dc4dd8457066a1c343838d830c5e384467189b90cb61a140af8e890d4a11ac26087449c23115c5d9862f1c2230e2738ce8312f63a144d589450abe04b44de89b3122626b44d88e730d0a360c4dc8e89066a1a343438e7514820d6c122824d048e30e431e8643137618c4220826d09b215847384e7590ae23b473f8e6c9ce7251474289ab025a26f4741897b066a157c48989ad1362360c4dc8e890e922adc47388f311de080c0f88a5110ba20dc43f83fd06b60d7473983cb049a091c1b78e750f913a262c285930b3626d44b084431d0f045c2874e8595e62512741cb0f1289302e31d8a4118153a062c48e7f8e321d0a73ec5971cf71a343a44e798e861d0424c858910e539de1b5828506b539d606c879c9ce70914131826d051226ec31788c19872230432e4e7190f239b43d4885310aa294451d836f01b2) (ReplayFast.packedGroup 6 0x26d600d8013023926b600d801309160d5c694499396760dba489cbf10e7d136e43984db0e3a29d23a2c6ab0c9d163e43982a98b1e39fa061c2fb0c32184c06181cd0f4d079e1e587a6829703dc1ae412d8432083405841258c5e2ecc6c78c9c8207085462940bd8ae231fc092877a80b702f405c86168047016c4bd874503ce008c37f810306ea26ac1e7812d1bea0db455f8a5110a629a2096c14702962d1a081c1e700b2016c4bd812d137a040c15489ab0d1e264c1a08b308553040c09689bd00461c543b081e70e8a244c4d689b1079e0aa442988e7171a29a45b883ff0e862d540f68499183d0aa601183cf03ce016402d897b14a20aa418f8b8d10aa28ec4da8263171e0a9a4dacca700451b3e2a1870c8553008c37f81e700b2016c4bd8c610551040e02d897b03ce0164081831f0556091409689bd00461c543a088f3106e1d145898ba31369040e09689bd0e12008c38a874111e621743a28b8d13561e544dc86cf18e23032011c9bf004632b44d54023980e26c44d68913025a26f408181e701761d141008b150046307453385e2983b19343a24b478fbe0ffa58ac83b14a2296c42989618bc60ffa011c1e700461d1410081030176016c4d8896111e621746e683ff07961ee24dbc2491cc525863a281e7028e03c409689bd0176244c4d689b112c226d42f18bed06da26dc36f84dd0a8636222f1c3cd0bc616242cb8e52935f1c5c34587408bc71d0c3a487190bc5258608287448207079c02d8745025a26f44d88c1d10a6215442d8a5114b622a44d789b9040225844da853d0b262c543a186190206051c36f836d017a0f2c1e687b892c3154c4d789b9025a26f460e885514b628ec4298a5103ce1d144d98913135a26c4728835b06ba091401680f101fa03cc0a38961196e1a14321863d089218c45a385b309b132de5d387490dbe1c642cb836f10e6089c3d04c1d8e8a2b6c603c9b9135f26bc4da8b2b8aa22f6a56dc201080526be0f3805b0e8a26c45b389b70e0604bc29c84d1020a37d466f8b3707960f3441a87e702ae07f43dc41e78e8a079c60e89ab135e2b6c4db8b2b136a337c5208857171a2d9c4df4b2b95b626dc4d785ff09d62d9c59589be96cf151c5ed4adb935e04b44de8c1d1356079c3a28b670a6a14e44da8bdb137e0f3c1fe885514b62b6a5b3c9af180e26d42a88b6717b626fa5b3c9af03ce30744d58c07136a17fc55f83cf1c8526be60e89ab03ce1d144dc82010806215c3f289af136e04bc29d815a935f26c44d6812d137a1d140f38c1d135626e42888cb9136a150c26e82010806216c45488570fca215452d8a3b06ba0d6c44f80f1048a1c5438b87190a12161455b868d16ce36f43d289af1aaa32da65cc2010806216c45488570fca215452d853d0b2639346aa8619156e1d0c24887150e2e1c643d28cb7913617a2656c05b12f60dd46bc4c1d80b625ec1ba8745025a26f465689b90d9e3072656c05b12f61d1454b85470aa226dc54289b498e3016c4bd8c5986ea2c4a60ecb13181b39744da46cf80b625ec1ba87450a7a39520f3c6cf03ce016c4bd8745025a26f448989ad136230344db8cdf105a290455188ed183a26e42a38707152e1e2c4d589bf18b21c5437f83cf0d8e1da262cc3390e92167460fc58b1ca530763678745025a26f4607c5930a7a29ea58aca5b148a164c58a8d74981b1b3c603c745150b14e40978105150a337a367c9b50d9e26e42a88b5517b71e2c3834b55937e26d44dc8b2b957e15443864abf8dfe26d44dc855100b625ec3a2812d137a26b44d8837513560f3c45b89b709ba399c4ed835d024e20b460c8aa31ad522de37f8715025e2fb44ed883b107a03f452d88fb16fe1d0c61287690ac6126433488748d9f2c4c2a9874500b625ec1ba89ab0402079c48989ad13621b3c4db8703025e14ec60e815b02021f843f18a5114762fb41b7835b0796089c19c8e628d9f079c26e86cf024e14b42ea88b691eb309447a8a68916f016c4bd812d137a0dd44d58913135a26c419c8327116e2afc74085e2916f23cc4788837115222da55fc7410e92394438c8597158922de02d897b06ea26ac3a28201135a26c41ad835d005a05245828225135d1b3e3a2805b12f60dd44d58201116e303a2f3c3390bc71a3459541e780b625ec3a2812d137a04ac0f389b70bc626e42f3837513560f346e68dc910a621544da8a511476296c26e854306da1b7c44f45e7962626d43a285e3137207bc60645e383ce26dc3a2805b12f6151c2f181ed152e26aa2f1c7450256151c3a28c0f183e03c40828961136a16ec5aa41e78e061d1409585e70fc21b3c5f688411126178c0ac815b01e207bc0f381c1137225846dd851b136a133c55f45e38e8a179c3f086cf17da20f447d8703025a26f429a853b13721c1c3c589bf0bc6309254bc3750f2a1c3a367c7450256016c4bd83cd07c206fc4d589bf02b60dd43c685350e15179e3a2805b12f629444458bed079a0f840e689ab137e0dd43c68dd886e322642f3426b825e1ed4421815b037e2fb202dc6cf136a016c41c415184d20994524405b952e1d1402d89ab0d9e26d45ed89b90a7604bc3818511025a26f448989ad13621e344df8c591af60f7c1f08371020203cc0a8826b06de09943ce8d3b098e07fc30b8d9d02b509ae38a853b108220f43f388931152)))) (q (q (q (ReplayFast.packedGroup 6 0x14945bb8a1d17b6289476c82450486136416386c096ef133c100840310a621544458a3b1466337c50b84dd141d14962ac8525143a285c7078553141d1ade31b8353002e004439783af0df21adc3c28ed70d6a1d6c5d0892500391ade1d7872f06a61ada494c47d030215cc767433f861e18dc13b865d188e0d4c19f872f075e1be438487850d6f2ddc35b433f9a260c3c19f8929167b1e5c384492984ee311c614863706a6005c39a8c3516c202c41a6817b046a0e8a19fc27704aa0332187c3751af21c3431b82770cbe19746238353002e118419f8b3d061e08d41a38928923f164c55b46b78c6e0d4c377875d0ae6172400e82cb123e1a0c35b839b02f60fd277dc1c902ad3be65f08cea9d3309b474c8e6e9def294451a4ef58ab211b2544c715151233aa779cc7d0b952a0e08285930e7e23cc41b835e93cf2a0c0ab461f8aba187a192c3ab002e004419282c113ce3baa778c7370e6a1b02771ca51154636c4617cc2f0ed5232e6a680f90f39182642b88cb0c1210024f3c01700220c941d580911dc6279a614c27718513bbe2e284ac9ddb1cbc55d4edf86a60b0400b8011064a0eac2a98edf0dde0e6c7718eeb84ae3b841784ee9866a262a773c4230e0a1072772c71505653b8634b8ee09dc70b0400b8011064a0eac1a98091011600745848b610c72247c39b81d907ea2c5418d82e90d053b8634f801c9dbf005c008832506a610fc00e86390e6e1be20d1c5070346142a21fc43f0b8a141a76ec4450236142a76dc0fd03e62aaa76cccfd17193b5e3c287291dab1d64253875a9da71e2c4d44ed193a61e2c4e64ecf836206d40648094994f0f646534ecd94760d72561c47f15853b2e541836296b30edc34e872d0eb90c961d581810e7226045ac4171866e0c940b8433f84ee090c151865d067e1a04360494b87d2252a764c3e507313b1e2c98d949d8b113c4884d979b2e2dfa14fc63304aa0a7c1214ec38596247a760c18103653afe2c984f697172e2c1b14ebd8ed60c1c3b34ebb83fe01740ad4bcd86ee2f3248fc737123d3ae615f82ea990f1ce40c0839c8cff19fc6434eb78b6a1d6a626c4e518993ad62cb87489d670cd456d4eb1849a091c3d04c6d98da081a757c3c107861dfc39a802298530d4c31b825318513ab606582a49b631bfc6d8432b84c60caa755c18103693aa62ca810909a214dc60b4ea78e6e19fc1d14ea58302270a729c6f30c7536ae6d3863a9a6b2dac22185551b4d1e3e37f878e9a4f348469a4ccf885a349a645c543199d1dbe2698c8a817b1ccc05e4185802a061226cc6391b550d4639a87310e6613621a4c5930e2a1d0c4738aa31b3614dc44584d10dfa176c28c88f111520acc183876f039212dc02586130c2203043d388690d5610aa051c34901460d426e0c3391ca51e3e661878e8cef12c433b46ad9a5a1ab269ac4b51a69349e3748dc08187349c0614c8b8dce322a598c6e3166102f624480bc9c8b12dc7224cdd89623372734c4b51cd1054602681509b5b1bfc6d64daf8e0236ba59bc10b166d2d4637e8b5082e312d40b84d5d940a3572751c28300ed24a61d3892898f3242c63c49e786a6279a71bc53d1c6d07763c581dc91c70d5447141858e7206126d5c3531b553a863178bc294e30ec453848d98142236252cc37714b129b63988a6c993718d464d4cd3933a334a26cc9b309b104de08881369797015c5e54093894a024a22ac05708a93a7e1d581b7036202340be88ae9d3b0ff420183c504061e9a73aca07002639d2737c6651cdd0646082819106dd3a6e1498e99902a0d6a5cec81905250c2e0338b9d05560c2c1404e97858a0e8274ac3c313b53a4e34c87589d1f04bc29d8de89abf0d741ad81071abd3a363db836a9d0329943a44e7f814201b40a0816a9c371a3c70d4e75940e007400d88ae8cef1b4433b4ce382ea286247bc5db1b7506160c283550032003c24488f719c60e82733c0c1017e1b62366c3470d9939962218b849cab1cac726c6950eb129ae31386e914d618fa721c6f70a55389620f8421067e04b2567c041159d386e52d87489c270eac0be81b49c1b1c543b346eb91261baa702c3b7132937e627486f89bb3021c0d64dbd8dbe1d020f0c77d0ef607842fd4c3b948a296c61d4d89972a113c6c486310b8a16cc009434d854603341a64da58e821b9c28e4d9d84b626526c7c34300ca09641554d89972a046c379850c9aff2e1c39f4d7b859a28f26b6c68f16fd310622b8c9d188214aa6b5c6850db1359e24f84cc9acb156454b4d4b93960cc44d04d41934e1e144d44d3b93920cc44cf4d31939e0cc44d24d25874e04b420e4d1993921e4c5074ce5995e2872671c3130599332e3c28708997b1c3438485590f2d32e625f84bd0ef532de0ea877e995b164c2774c9f993e32b4505853b141132b629e85391425327e4a889550a6e254a366c071055519de66e86cd0ced0bde10183fb070608a417b8a4898e31f343f78ac502ee1c8c1c24c53822e15542874c1f8bda1ccc3bf4c1d970e1d0a608c987131614dc4c442a7906a290453188ed193d033615180cd054d303608480fd12a1301e38a859b11d12e6638a8c1096e318bc12e82550866197a4b5c96b19792d560e78b989677115c3304b31899e1b9c6a08582962b0c4c18b824295731a7455c4abf8e66352a4d6c01d1359) (ReplayFast.packedGroup 6 0x1a14347899d04b618f437683f30f05174e2b285e686a312e425e84bf0f02188c1e08b90867f0a044d98a070792342c19f8e0a85030a0450383cf0502281c38a83511c1601f44ff86ff1d1a098c623435185020cfe0f28a070e2a0cfc4fd83510e8616142ac8c9086a31bfc38a88e711e62944551885d106e0dac3b48b8d06b60d7418283391491041e25c84bd0c4a188c29a855d0aa21614083894e867f0fe439d85ff04021e5c4a780f716962612140c351061e006449483ff0f1e0cc44ce831f07f2174c07b8985015e1e2c19f89fb0502080470a8379129d0d46494878f0662267418f8350949300b44ea8921095e0ffc1b6836b01b206f4240c22714910d461be847906a21d841fc80f7130a12040578801061e1e2c1ff89fb0402253c1bc833f0e1a38542ab854d050208fc11e8df892530fe4429885514a228ec52d835b06ba174c4948a4f8e022c0a494c30f005a39444ea8921095e0db41b580d9044e1e843c589fb1cf21c6473e88728f1f0c3c1fe461f87c21e3a2d1c08d036912ae34685a30e9109061148cd681ef0a0c55980f714061e4c3c289c71252281a07bc28309562acc52789c70f1a281c38a80f702e3378451a40f794f6231c4078a4f138e03dc559878d140e35cc01183a70d561c5413687010cca187c4fd89d512420f7c1f0824106de36b441e862911f634342ec8cdd16d21b6c346817084830f044e3861f13f612ec25e812715ce253c614812f04812b9e07b8377042a107418f829700b22b9a53dcab3149e271c3c68a070d561c5413687010c3e27ec25d84bd14a22a8c1b78d9b024e27dc298854d1852253a527c73b0c3e2acc1fc8797061e3be230fcab30f161e54503861f138d0f463738d0c820f29ec4f940f7820e280c55980f7138e1e3450384790902120c4b5879513f6166c63188e715461c5425d84bd067e27fc3558d9b13ee370c63389f281ef11e4240848312d6041c5018ab313aa2484257833507a2187c503878b13f6166c0fd8403156e2154343868d14b63b3415480f7103f3ac4439461f867e37c44ff43d1866a11e4240848312d6041c5018ab3097212f476d894f07a2215c476840303ca07ec4fd878b0c3e281c2c28c6287a329041ad410796062acc3c989c708f21204241896b0f2227ec0fd83350806216443f885315461e1450389d5124212ec25e86650d56207c36b86db00461a143978107133a0eb43ae85cd1b8627dc5c08d9b07a20f4c38e871f19b9041e559879113f619943c989c703f60cd4201885910fe1e1450386ab0db6131c49084af04962d4c5558edb149e33140838e198f7a017a695c4e10869182647d86088c3b18742954ab39566271c6958a77129d34ae3838c290ab227ea614c5490aa627dc70789f28c3b12ec05684bd0c392f1e51a8a9317012dde73c80f31d612d4e67883fc96070cfc4ff4ab387f20a0c40089299be212ae25589fe9003174c503461d8a62139409d45d3815e02b425e84bf0f0232e439a83f2861f12f423c84bf061d149e12583628a4b080c3d545238b721872255c4bb015e12fc32d8c470c6e09ea1a6c07316050cfe25d84bf0ba5062e317818a861f0f041e183510f050a7e4318321065e1f22120c53113ed06965c68a5d16fd059e094836e814b0c3c0b380a5034a32844e341a5802e090414f81a513a50a7e00b82410e5e0ebc19f829d053d0cfe3b083af0e5e0d4c31c82cb07360d3434a8682853b172434d875c84830dd43c98524814b059c187829d014a08e6319833e814b1d841fc83af047202b4057848113fe02942e3874f07ea1cbc1a980190736090437c8ce909d1029637d872f075e12ac4fd80af015a029423c876107f200441fa83cf1912267404a833118520de44a78223178e1932255c7910b821d6a1a6c31b0d8508e61fc82390d2a0a7a11cc3af0e5e0d4c23e8ed50b921e443ae84ab0946127c1a686f9047e08e4120839b074205ec29185070e0a2c4a291c3f9002e004400c8c21024206dc11188011d590d3600c834d162605d4274434d87f20de4382834d09ba1154232434d86a6004400c8121036e236411180cb08d90a7e19283af0e5e0d4c0088019003a06042da83a11d9e08ec1638241069a2a341bc8120853b059c1d7872f06a6004400c819d064a18cc12a86f90c7a1a6c34a801d151a24a45878120834b1cbc0ce83af06a600643c28ed71dda1d643ad85b5003a18e433c86f90ef613a42918706833b12fc25e8a070f0a1dea0b3c30f1442280c1928b77074e274470c8b53144a269c198863304aa18f431f84a30d461c041d389d104aa1364131816707822aca0b3c3a713a2095426c82750c6618f433c82cb09120d4c37c8a03002e3a9c3c1877d02f606740d081a50baa1e2c0588a1d0bf6148c26e85270e1a283c0b3829d053e256406a8cdf040214f42608d2b106938664d383310c66095431e863f09461a8c26c8c3584c62ad25bbc63314060c944d3830f14420d4c12a863d0c7e128c351867f09b20f04131870116ee27441988ab298530d341318ab2869b09541a64b7794060c941d3837514060d4c00b82550c7e1b34220863d161219fc3514525874e38645848e24867f095431e430f8c6e30a413b8c470cba197c187833f06f21adc4d389d112b20cc45bb83530a4a1be25bbc35316a63bc476c82c7048a090a292c45106a6)) (q (ReplayFast.packedGroup 6 0x33a44fb8b4113f53b863808a1a9dbf15242ac8ba696831ca45a04df99bf2120c3818ecf99d22822756c33115b539de3808a209c9f1c045064e27941e267c4b687291c4b0edc5724df98aa636d26f0ca8d1b871a6c5994dbd8b862cca648c701192130660788c189b6b120c3834ab184022ac41ff4c918e0628525eec5430aa22e9e3818a12930b161430a44fd8de613f4320448386ce1b7c3c2878d0e0a1e2c6488483130a2f745d38a0b19be1c045208a1b11da34943a04ba789060d9c3c587850f1a26143828c9117ba303c4f8892713b236d4520835b048a1c0c5048701141a080436f862f187218fc34284a3174e36f418f8d3b11e61a5c42e88e507fe1ccc2f984e3157e0f041e1852b0f06008c02b8659130200dc1524db58402215c4768961861e258456d4bdd93ee2874507870119be288441a87e717ba049c64b4d9d8d0a1a3c6ce8c389b130d5400f4d258d0a1a3c61c825b134530662c28bfc95bb2b74295448398320d9c3828785028627dc380870314421374275845709061b2c64d85f30a12310c6a14d1d86aa233a648c3670f1a1ada3d6c7ad1921261637f86e30dbe3b444e88985139132464c78b77981e261a3d6c6df04021eb4607833513e2249c4ec8ba715b612ec34388551476296c5bb835c8f5b283c19a87ac98331c146488c1899731bcc342863c99231b7c645ca4111da1d043a18c478d0a16144db4c1986ba0d6c07889d5848a36a24dbc4431ca6385a1b3c3670dfe27522f5c20109750d9e37f85eb135228144f6893b18520dd44e98367144a1a3c1988dbd11e6217441b8403144e0d6c0fe81ed079619f612789b68bd71bfc3818a1919d230a437f87050bd62d1451286ed0dfe096c31e86850d3e19f46de8e7511e615d441b8cdf06ba28440788b7c8bd71bfc6148367144a311c37f870314321c04511814304b630e4342869f0d2e36f473a88f309c617ac41b8c1919be03ac50885ab0b05311e61483750f2d0d9e37f8c2906ea274c3c88a1f0402311c508810519be14f41b34c478dfe1e443808a230e0628640a1845719150d9e41a8a410fce215c0ab836707fd30a637f870314321c045d48a2297df20e450846b782860dea056c0ad0d6d2bf60568afc974302b47704b91815a3baa192c0ad06492d860568ede96ab02b46924b3f815a2d52594c0ad1c4926d605689b4935b02b44d64b09815a3622096c0ad0259004e0568012803702b400d49df815a277a4f1c0ad13c51fa605687e8867b02b419e401d815a0072581c0ad16c12b9e0568b3e956702b45d04a91815a2ca253dc0ad161102c605680b0946f02b451b4623859e1bfc3c88a1f04020cd4311840312ee21541db8d1d1476171c66f8a10949f1c0c4d04a49864e0ff2503c701139d280e38189ca93ff00fc0db49fb8e0625ba4fbc703142d27ae34f89ea93e7046c225850e93d7097c226864293ab1c0c4e3cce9143126ce76b85c912ed26762e3819d058a257a4c2c1050b2614f45f7494f875e3bb2494c5491429248619887ad8f5a337a418c041007a06d2401c57b0df12006418835a8f1f05d450447818b5e1dbe2718ea48c4b111c218462381fa18763ef8a988a471e5c38344bf89ba385a25eca1517fa283225dccfd080512e62a98da2895f1a744d04483942e288450784571b85118e309848f0c2d0fce397875c869b283c4ba85c50b66350a0cec5c70b62170c4b540f787920ffa056ca4f015a280c25c84bd069a27ec3c880f713e6154429140f788c603dc4a783f3138e36d40ce434d869a03dc4a7434d88c614ec097834c86a30de4557434d87e6271c0ce834d13fe0f3c25d84bf0cc2098c231835108d7176c713434d88c60fcc4e3819d097612e407b894f04020d3429d89f30aa611ac02c812f079e056c73b8b80869b06741f989c708c603dc4a785db079e235c5488b8081ef03dc2af834c88c703dc4fb846308f30de40ba446393ee152425d84bd0c390fce0568a03194203da1a8c19d17f6271a19fc79307521d620cec0ad1406281c394819c861f080c727421f8e3a3372083c21513d502b658180f7015a271c1ba8d79140e1c541878b7f11ce2a8c686833f129e041c4fd85db13ee15343864107867e253c05689c70f2a087c083433f81ee02b44e383751af2281c38a830f16fe239c5518d0d097612f438687090a6a1e544fd85db13ee370c72e89f2861f03dc05689c706ea1a14347899d04b60d0432182ab8556118c3864281825e37d207bc0f7130902b658183f9067e1d8405689fb0f162002056c73b090611e407b8281136602b458c88f3106e0d6c12283510c7a1a8c167835d005a239c422871b10ba06ec3808921095e0c3c1fe840315b63a741e281fb04061f6440287c904a21fac003822b045204343b788d2861f1cec241847901ee0a044d980ad163223cc41b835b048a0d4431e86a3059e0d7401688e7108a1c6c42e81bb067e24842578339064e1f24401825104520c3c1c14351850226cc0568b1911e620dc1ad835d005a239c422871b10ba06ec19f870113aa248425784bd097e189c37688d30f0632e406e83c10f160ffc1fe82f713f502b619f828107f202b42c2833f050226cc38d874111e621741f989fb0f160d421f9c28113661c6c3a088f3106e0d6c122835d01e2164c4f980af8aa636a2056c0f7130a02bc05684bd097e) (ReplayFast.packedGroup 6 0x168a331c2630cc5189603486248273043c09c4f018b623c027b3c4390c4e18ea7b2c10906be13c426a8eb0999307ec6644f6382120d72292c1f10a490da6025804d06d13d06768850c9dc3184c7a0861082730d5409c8ee09ce71c542c98e729ec31c546a88e4487eb0d5477041d383a60fd279bc1811e6d3d7e0608c6c9ebb1a744fb4f5b86d60db409881509dc313947704d619a3e3582312c44704be18927acc8b31546193c3728d0c87a30f4428d4f5794b62c627aac44308d105a6028816897ff045c5ff4f43816a31b24c2c6850da226141f946358c6a3d0a7a9ccfd07fd36f62d88dbc9ea3072428d4d63973223cc42e88371ac5331e125882f198d3d3e352876c85ef0f2417b4f3f89d638cc7a785089e5705ec79f4d639ac6052e0a58f269ac7358c79483ff1e56100a0eac52d0a12142c2b8845d0bfa07540b24f4f833a25b27a6c3330f4d0bde42e883710960bdc1ff4f4b8fa62122704c1091c113d261ff83fd017e0c846364f47822a043c00f48e1886a23827a2c06d0426058a5bcc20b16f11d8e37287630c9d27de39789f69e870b143414f418182081279fc20b03593cf605c8c6c9e77172473a4f3983f63cd2037c05100dd315e00a817d18ae02c279bc5b503613cd619484029e670ff41ff832903f6257a798c5db142d3cbe2ca8109189127ee1db89fa8faf00b43eb4f2d84b22352795c33319893ca60f481f70f4d3c9e758835a90d721ac4064f2580be0a421e9c3d31b953c8e1ac8f218bb639221acc4b306b13c7e04688d49e3b2a8c65f4f15822e3c5217bc35b06ba0ff412682f69e37172404781b69e3333f469f4f179202217469f4f15821e045446a4f0986b629044768d6c99ab0ca466a4d8b8e2a319a226c44d00890bde07c82f69aa7354c6c54e338e5638ca783c1db03aa06b2770c17d01dd393e727877e9cef0ecc5724c29802600746144c698d0a1a7469e86dc8e631cc46344e4f8bf202c2040c69101020b626a3c7330be61e0a5d3c7351b7d2d0612f86408dc7087410880b086cf1b8c5d38366964b0ddc385436786ce0ddc6bc8b2486cf33a41b38b40964b306c2a48367164a1c2a5d3cba70dc532c650f86fd1425324651286fd142d2e9e1b3878d164a05d4386855f1e0d2c961bb8f088c4b04546a3454b84b62c92039c54b08ae01cc5d98c9708d209dc09c86248dc71b8c5d38367196211e46484cb18e02255a614c01b11992e9e61486e3174e33a46588ba694930f2c5244cb18a92325c02984570c5e05d45d98c9d04ee0a6c3ba863f0a56111c2728434974f0d9c5878b4096f3084c0584b418e06254a3ebc0db0fad281e2d98ed093ef0eb43ac46e398523c54371854d13ee281c5a086df19d2360c3c28ee11cee0cd45bc8e4f0b261d0c479885d106e0c3c675840306ba0d6c0f880f90e020f2c49989e513fa35824fbcc291e2a1b8c4fb84570a9a197c3308abf0de61dd42954abf8a9a1c1a4fbc457193618bc092823d04662afc31f844100391b8e78a855f0dc6360c5d346e39e2e324450186e30dbe2cd44fb8cb11502164c3a188f311da217441b87b306ba0d6c07c82450c5e18fc21c84ef066a0c3c6758537080624ac4fa89dd03e2079e75881e6996332c46484f178e06262278ac36706f61c0c789c17512a5378e3948de29d0f171c7434c9999321b625bcc6df09ba28a42218b789e231e146744f0f8abe3772786c11500c605b217bc1f105ed01be03780b09b4336843a04c2998360d9c784854d18523c2e1bc870c98371bfc60d4f098dfe256a677c1fb19dd3c1e4ad86fd12a53c1607c8eb08f0f1ca43c3877a9e071b2c2854f018b863bb277fc1811dd90d36275819d06993bf63998ed10c7d3be60d881b503a203241114541875e0e7221fc4dd0a8210fa778c0130036007445f4eed8036004c00e801e9dd710c431f4edf80260982768c44f0892122c00d801d086137e600d801d002622e26dac5c30d362c7a5a1c7891685338e224869f0c8527ce2e289f2997b1a14122864096f3142c2c280f116f132c636f862f172e2dac12286851b312f761db8d1a96831c044c64abb80a6015c2974a818e0628224fdcb451575188e3ad86990b6a23921b3c3670c461c22442ca811da1188e4fd86df110a1bfc1b3862316822b4c66f8a4111da1d04342883514c61c04371868f0e1a14d45e28439164e190c12d89a4910b27ec1b38c0f110a1c0c3c7488586ce2c4a311c3670dfe1b7c4fd862315023b445a08ad319be290442b88ed0e8616742c588850f16262c6758e511ab20f2c1e68d5a96832f743864a818f2a293e3c68a1e93f70d9c4fd878502ea27da4fdc6ff06ce1c0c67148858f5a1cec50f879519791eb63d68a8114491eb63c2878b1439188e37186df13f6041429e888513f613ac31187850f1a1eb44e846238dfe26445128cd1168a08044908623135127ee1b389fb0e760d9c37f8b13142235e43d689c893f71bfc589848394221e1450743678dc6120c6fc810519be20d453183671aea27ea1b3c48306ce27ee76f870686cf37e466f8a4110ae20d4531810516820dd424183670dc614f46588c170b0a33a44fb89fb0e521d6c1db8a4f1d5a280a5a0cdb50a6a1b8c6fc810519be20d45318eeb17ea2d02775cedf1b692d066fc81051b6a14d466f883514c61b8c60b858502860dec24183671962))) (q (q (ReplayFast.packedGroup 6 0x36fc33081730b0a10cc67f875d06a61a6c37c85410afe2cca1bfc62f1c462f7c34a8c38850b14dc2ed872f122e27044e2826d0cca181c44088c70cc23cbc2c2858712c60ebc3ae8d1b0d0a34f41bf40b7832a272417a83c107b225f41ef83e10abe0a142ec87651752273c332826d0baa26ac48b89c1138a05d426c8963021202dc2ca865308a214c205bc1090baa22f445a88bb116620dc42187f9148a22a4463835f06de02dc12281270c0a14b463486f30c7914c6298852b024e057c267836f08d220ec21c8a4509e913664e7826d189a1cbc48c83af0c0614c42958e4302be138c1cd846900aa11042238431166608d426c46038cca11445b98653132a34f430188bc850b14440ca89c905ea0f041ec89ab12fa0f7c1f082850f6f1cbc48b89c1138a09b435586650c0e20b445088c70f6e2da436d86851a7a0cdc1d68c890f4e1f1c3fd89151846261248ac91713820d7c1228eb101ae231422386428f6f1aac26384c30f4e38e44348d0d08a62a82330c8a1110220b43088ee1098e3d943d346078d563d62301c24b17390f4e3b18f6a85eb065417a83d3139627244be8f6b139e18bc26885370c06098c1b58841107a224c47d8f2119ce1db2301c65d0cbe1a942288a4d0ed90f4e0ca82f512fa3dac14242f592fa176c4e58763050b2ea44e7426f88d60db20cac195130e0f3c3318195130e050c137898f0b261c541e7874311ce23cc4768a511546217441b87b31b622fec612876907fe0f4c1ad83050406181c113828484df06544ae855f05ea17542ed8989189a261c0a1866117520f3c4c6826f14a220f442988fb144e342c4bc8023064a3dbc455426f8c06181c10185db0bbe0f3c48589831b622fec138826f0f4e0a143ee88051112217441b8a27190919864c385d50bb6262462685df0bb2050c5d483cf0f6e26344c483cf1b622fec09382710a5a1bcc2718e0b131a1aac1e7890b12fe01f4685871d0046337433083391a0a1a1431e82451db119861e7890b12fe260c3d38e3b0fba123409a8b0701f21f7c1d78a27080225e418f8325058a1a64455808d05dd192e7228e390ed10bd60ca89870c96263448a81f104060bd45d48c1085eb0f3c485897f05ea210441e88a911f6348c66442f5931a0f3c485897f13062fec65482631312336c4508d23199223fc4498f2108a20d64330865f05ea38a266dc88b15463c84723842a99931db43b5871f1c8924560ca864b131a261c1e7891518221edc654cdb119522fea48ac3cf199216442c389151082294441e88a910a623ec6838400922b26341e7890b12fe36c45fd812704c62dd44c48133122a214c42d8aa311521db430b84c71c8924562008e3f122a0ce47914cc9879e30563098c151159192e0ca8987079e242c4bf898302861aac3b6890111f223fc42e88371086224c4548a271b622fec138826f07fe07c410187a70fba20146248c850a6e3c84691864b1c721f3a642c135000203e4128835e9893134426a8134850b242c4c187a70fba0a1463c813502163122142c0f919b506560ca8285190a249c4ec89f11ac6283a642c3cf0cc707ec7b44285879e07ec1428cc910a6215477b8a3b141a0f3c5378f530ade267a142c3cf03f629547a982851d1908ee0ec8186832b157c11d896d032a198c6ea89748cc717542ed896f189a0f3c679895f0c1225cc34e8c3904be095c4584195847625b44b28969120e0f3c6ea819519e625d4011895f0e5e0eb425789731eda25bc26885370c5e1a7468d86630c7616144408c849edb12bc739cba912e51d8e3b18a349bab0f3c739423b8476227261ac721194e2a4c3b54a5786aa295a5a9c3cf1c222404612489d8abe148a11dc3cf1eb608ec2af889d0baa176c50483cf0c122834679899f064a115c6ea852a913b08ec1e7855f066a3dac50683af079e18bc0b9889d186a197244ec0ad16a623540e9899e90ef2ea45064763907a23ec41f887704da19943b1807c847708ec1e7889d1eb7008c3908f179c2224043b48721079e33cc69f8f19109a1aa44298247049a29444228b6d06d22dbc1c2838301be335a6eac6f31b2122761e78cf30bb622744d0832503a63dbc45f489d8c120f3c6798139175222725b9c3251ede10ca44ec9a5064a3dbc45c4609866a0f3c51a86ab0cca20f4304423b8476008c1e787211e2e1daa0b9c62f0e0e04542238069164e11b431f874f1ace034c0b944af879e1aac3b6890110862dca0e9c72f075e043c1aa817d1b7e0e8416282bf03a606b40d880910b6a006a11dc55f1eda0f3c679872f075e08ec29b84af1342189419283f3117e17242da8a3c84770ebc39783cf04760c9468d8f6f0b9216d451e8f6b113928f61aa817d1d2e006a44ec4331baa22e211dc3af079e33cc4cb899b13420cd47b589a50e0e18bc3318853080207940f882031eb608ec00c810f02fa09840d8874f187108ee39783af113a0d4c05686f90cba13a411d8a3c9eb7008408a80691eb60594093846a9edb04e41e78f6d064a3dbc5d488b91ed73dac51a4f6f8e5e0ebc68d85b50b92023412f8bb500253db61e78cf31752317c4d2836b1ed71aac41e88fb0ed90bde26a8c16832b1c843b582f7120102de2ca81091eca13c43f687a709aa07e40bc8619016e06527b4c109168d198e29b85db14a2222c551836b1e42198c3b645a3822a) (ReplayFast.packedGroup 6 0x79c42a8a3b14b63b341ad8b190e92042412289bf0d0a25dc09c86038c8618f42238d4883cf074c5088a1f06a214dc50c853513a602b45128a0513da24ec30188f3106e0d6c1ae80f903ce182678589908c07287c4e9893b13da28142c987430e32180c4d48717163226fc3a48609092a18d44bb81090f5d18d619281390c4a22ba159c33305650d460e980ad144a284450f85930c6a21541a846359476296c61d835b0c0a1d221a8c1d3143e274c0568a2514220d442c982f7140a27b449d863511e620dc1ad81e713220de459e41e79b9a39ac0f34635943e28946e689a91422164c49e8a0513da24ec58c87430e9226fc37387170e32305c078810912ee0c94304848d092a124461d84ef1076228c4448619106e07941ad8e9f05f2172c1e088dc83cf079c70846099b9a179c7364351940a27b449d8351161e2642302c439048a312a301cdcd0b261d244d78693053f0a7c73643518b2629bc1948a4110ae23b43a18749135e1c641a845998dde1ce439b8f4085f300b41b680d905f10d463498e6c85670c8c6ae40ad83a6287c05683510aae274c49e82b313521a742218b6b1a6a0dfe08c8ad68567264419a8557049605cc4bb81fb155603c415988a682e7155c2218e86815b074c2af8f0b1422274c50f8991015a05cc4bb833514a905ce4e98b45076e0cd40c4893d1a361a744d985b51cea18c431e82451bb60d6c51e8a41137e215c5ec40ad93222d144e98a1f13520ca4537883314821ec442b80ad14aa25da056c9911352092c4e98a2707820f0c4df83af1b7e1204511837f0c5e05cc2198353015a0e6c32e82cb1b6d12061368e6e85f30ff41ff836b017e0be4240451590ba20dc201814b1e990c2e38a83cf14a22a8c2c3836d0a2a3092008c0110615158e38a8c670b0e20b442988e706b60d742b18c63005a03e42c5859d0f322fdc11387d510862fea2c3c3cf14a22a8c53a864917f5158e1e783ff1e9206f468a8a931b610c2e1bc830a8a6318c434a8c2a89ff137c71744d98c621a5431e44c5844e09ca257c721079e29444228aa31b620e14523876b01be15ac5764445899e1b9c18242f781f20bda1e9c4b7096a1db217ac3af1e6d074e2af8f0b006d04de19d8eb8806f04dc2758037139a262c1e7892f13c227e40e98a1d0e2a0a165a98e1111e624045bf8c630ed219a424c856310e621d4676814a83a704dc01b89cd131602dc50d898b139a074c4d1869d0c5e2daa0e9c3cf19e504de2af81370a4502de1e780b6826f00dc4e6898b079e33cc4d1869d07a6286c3178c391d42091412b825f1e32007c4dc81d306aa1cbc1d683f30df215cc2e640b78ec612ba01bc89d006e157c05b8137098a0bd41ec89ab050a157c05b84c5114d0bd64e5897d09b2111407881110232231417a89ab194a240441b8be506c513664e58bc7139d131605b84df006e04dc4e585db12fa157c15984ff0a0213144e7845504da199430388c7136e396c63442b38de61c1c22182b316d5131659386951b85111638384431a6a0ace3a7850e826f02dc01b855f09ba11141ec89ab026e0a160888119050a231209bc4dd17fa16c42e18b3305662e0c46281370bfa3132222c03712fa157c05b84dd098a03c40888119118a13644d58721060a20b41b182450496265434e844489b31374142c633050913162af80b7094b1374453444598720f4c4e7430594a22a8c617836c856718e414241d591ce1d0a01bc0371139031e5b083ab0dee1bbc26f84e1086a0e6c4f982c5002502564f4871516d900de22280b70abe07544c485db079e242c4bf8983006e25740fd8d371d1a214c42a885b14a22a8c51d88a91b620acc3b6813102661c7438f830506b60d74113802d0f4231e44398599098a185201bc3cf022e3a1c2e384d900461c8465f890110ba210c42580f71b620e140f2812702de05940d881af006e031c1db84a5012913665ff84df0dde171c74383af0eba128c67f8b0683ab2d5c0ea895c888b136405b855f088a008c39083cf1e2d1116222872f079e050c67985310b0e07ec69b8e8d1c22214c42a804d04d209b4456890114a228ec6d8835d06b6036407882450c0614242c285b10b86182434e86048c13177c2ed813513ba357c3ed46058ed61db430a871d0e3e1a94302813319ba2e5c4f246059de218d450a4603875a1cbc37b84df09c208ec5598d1b0e9e13f22c3c96f0bb612bc4b9858705ea180c2848e2b022222c2301c58705ea06747198355170622c22c3c3ad0e5e1bdc26f84e104762674162875d0d4225aa11dc39b04760e82298c3cf19e6257c79981fb10a63bdc7a98be51349111639783cf17fe3a1c2e383af09be1d74251844519e614c2222ce870e5e0ebc2e3875d09462ffc26f84450d32122a298ccff19a511165ff8e8716c2074c22284348a330f3c77144d98abe02dc1e78cf30c12075426c8f5a83ab0f3c26e81fb07fe214c42a8a51147636c41ae812701e2075429744d996ae13744af897305ea136408881191161136626e82f517fa142c79f819d06aa22c401e804317690bd631b828586a62a720cac9df0a1102de0ca80b713a227243cb8ce90692272a05bc195139202dc4e585db05ea0f041ec89ab12fa0f7c1f0855f02860a144e789c91396134429b897d0e5e245c4e089c5028618bc1bf84511c1214644b1888b075e)) (q (ReplayFast.packedGroup 6 0x180c321835508821732068c72f07820ebc6df80d109b625f2068c919049603444ca85f5064a1f6a1f9c4af078201ec4e689c909b216544b183f30a6225f21f9c07b1392273426c859512c616142578523075e33fc4e683c1015a251c082872f07e6346c34d8b3303020e741cc86f50dee0d4c616835f1d4a175415783e107be1edc4e58c9d139d136603d89cd095e02b44e489470a7a04145d1883514c613c46c084cf139613644be856f078214c61ec89ab09b70ebc26d44d9815a251c0828ba3106a298c26c452387b226aa26dc73b0e5e36fc05288c50a6209742fa84da89b30a0c4a38d811d0a272a257c0ad00f6273426c8947139212bc2c2859512c603442a089ab19be20b45288aa30a4515064be84af0b2a258c2c282450e761cbc1d780a509b7136c3ae40d18496381406844af820a3b3447c84af11120c2641b8cde81a3091439d82830496265468d869d19fe2d643978b331d462f245de830901a20d3a26dc72f0d2a346c34d8b330302061446284db0dea20c431f44db8d2a1a6c59981810e5e346c1d084db062615022b7c56f12c517d62e485b51665136603d84d91391177e3978b4c8adf07d470e44d989b225f44e680ad128e04145d18835105a2a8c53184af0b2a258c2c885850a7a340c528873b1382271429189ab0e5e0ebc1f980a50bbe383c2b789ca8a4732944e58c610a45177e4e680ad128e04145d18835105a2a8c53184af0b2a258c1db85850e5e346a26cc9cd015a251c0828ba3106a20b45518a63095e16544b185910b0a14f4681883310521f9c48b89c1138a038426c86e70e421c744d58a4b075e0fcc3e2868519ee1a744ca8d3d05b115be67f869b166606042718b310b062f142ea856f0ed6218438e879a8adf33fc34d8b33030a2314010843c8a471c846188769139e1a9459d44af8a7a12ba26dc72f19fe1a6c6bd8b3289b31da426c876a895f13c46c084cf0dce272c3b5807d0a92175462889ce853f038c09040c580b6056a03dc0c500f602b44a88a0b141e0f3c14f44019cc23ac214fca6910a621545518a3b14b62dfc1ad82450d0a1c5403e8c391419051e1318059054903161e7807b015a031436a80ad018a041450e871506ba20b45208aa310ae23b43b483fd0d8e2dfa07bca51195103164a68949120625544ac87150b26318c47388f314a22a8c42e88370ed6177c1ae82f906b501ee2578a0b015a254403d814700460314358896c818b282c1e48951040203dc4298aa3194a28240c483b71a7603120a3c3af028d01ee25780ad00f6282c4a88147879e25b469b88551476338203dc3cf00f606242578a0b015a254410081470046202c505820101ee214c5518d0b141a15bc78c4147831212bc50580ad12a208044f889d9124e1cec534885b11520a7c64f8a090bb633ec0a3429f853e02b42578951141629a442a8a3b00f61cbc3308401063e136c3ae869911ca060427189c30bea30fc291429f815a12bc14f8a0a8a9704bc137452383020bd40da808b0445136e192872f0b6a148c51e8f1e8803282c10084011ba2214c0938a51154632a42a48a0d0d561db42ea852d0de6152a14fc9510402261c1bd83351ba204bc3c7414790b622a44298aa308c60a7c309407b879e01ea062c7af0506202a03dc0ad095e25444cf8a0b1d5a215451d885314a234ec6d8835d02922544756885314a236c40a3820107ee04ac0948bed14123a3442d885514762a8c4f889d9124e0d6c12487a10f4632a4506807d04e21b9438e871f160a136c66e807b01891ebe4c38de510ed12be05684af12aa1fe43d747fb89a613540bb47f98ff60eb41db89b907921fe23fdc9a30ff6008c1d78cbb12411fee66f83c91482215c51347af879e02b425789550ff21ebc4dc8cdf105a2904551885718620ff45138a1b1dd239044d147f992e232ec7b447d58b6a2d623d7c1890ff2268c3ea885510761eba3fccdc5144d1f5651d8cde8f5f25c4397866112621fec0f281fd0ff216d40c087af0faa1d723fcc72f064a24c44f089f91dda28f43fc84871316008465547fb8e5e100477487f90b6a346a3fcc72f064a24c47768a3d0ff2096424347f98e5e0c944988eed147a2ed404684868fb73dbc24347d5811a0b9448447af8b6a3b02257c3cf095d173662d85cc8ecb1a6c66944af895e1b56082864c8c931644261861889b3177c72244af879e136405684af076e0eb449f86b1128912be26c80ad0c92251435884af127d1ac66068cee895f062425782450d3a18f436a86310d4317242da8c28895f0d6c257882c8c9302b4324893f181a1f7c69b4649815a192426cc0ad1286198c49f84d9075e1a82257cf1d095d136605689430cc61364350c945144e214c5518ca5095d136605684d90cc624fa26cc943144e215476689430e7603c435082450496250405286b10b9216d426c8c288ec718c431e46b18e5e1d7467f869b185206040c282f5036a233401e8087001a18fc37a8a908d4333f451346618b921a843ae46498e5e0c9468d8f6f0b9216d451e88cc8c6b28ec1af45a98dce1c74693429f853e16a444b87a50e3a1dac3b485df0d621f32291c5c90b6a2394475869905dd0d4642f843c853f1c7c2ec876a83cf10b421489d9178a25220e9cdcd053d02b605681d30aae148a0e9c1d3015a28945088a1f0b2624f41a885371432) (q (ReplayFast.packedGroup 6 0x2934785828507f21d8426c8a4d06ce02b40c781a5131a0f3c383862f0f22263c38a830514a22a8c195856e834b0fe41b38761015a2f541fc83670ec202b452683350886069451087070c5e2e5c593824505a216ac2db861b1a8611b434b8679006a0984119865c85a3143c078882f1719069619a85ff06ce13ac2d284bf136e0b4434281a516fe299472c45a58b0a2e3452e8c62861719e461c41a586ce20c438a8335126627940d283cf12d62e34343868d122a178442a88730f4a23cc51d88970e86052c2d242d1866a1b1450a418f89b20d9c3b083f9015a2f540c741c1906e395a0c7c18f1be2263a0c7c4d9050a0d9c3b083f9015a17fc52687151be224341e781d513120c2c416885311ce0d6c1ae8b8d07fe2dfc631889f048a0b440c786850de61384320897912ba0704227832508612ae637787370e722ad676885068d8b1c541e786c495672a8c75e428587f21d8426c8a4d06ce02b404a82851642283a142c367012a1d841fc80ad050a3c2c4c342858e2a0f3c1b3809513b227c449385ff05092a76570814a949b157428cc3670159136654e8941149a14644ac83cf1566254c26c89571c821c1c4a187910662289c4aa8ab510a6176c1318aa31e9e075a26ccab312a60f3c590895506ce02544a88b811202110c42e84d9144e250a559c367012a254438384bf0886170c2d8874f170a30a228cca4d06ce02544a88715079e07544a9830514a22a8c185856f0ed2255c13186a503ad0c1638a882d11ce0d6c44f8b7f048a32e20eac71509ba0c1428c858503a90c1638a836709ba2ff40788304953b0fe41418a4d18012a4e34a8e6495131a144db4a4d86ce02542a98950948f044c08d88cc947b148c4edc5c5138716cc3b749b382fa0e4c090803f18dd26761b38094930b004c00e8d2892f70ebc1d6895e83830ff41ff8ceb06720c9c4c1890b12f631b40e087210ed632540dd41c187fe0ff405f81c09197042c465496b8dfe2d4a47ec6ff11f9004612e8010927b14dc79747af8a6e1eba45bc7291685192e14088b687a70f4c325451986ce1462498c3671d1924561b38e10909b0f7c426490989623d7a303c6fb0c0d23f61ec8c3486171bf4185489d8756315a42fc3251d3d1fe61b389da8fb70eac3ed47af8dfa3c82140c70305011e8e1b38e9483230d9c0c8479b86ce37d2330c3ab0f450d661db8660809f013c1ac478f8aaa2e0a3b7c3ab0f3516a61d98ab88b0f0d9c1b6456f86ce0daa2b3c5b91e010cfe397833e8ac71e545e644c981f20d72248c6d70db6124426441f783ee100a222c6850dad05361ff814506d903de19d80b0816f0cc45d68d6c8093012479e409591fa025405b814d01ee288204ac0b7020a1c541e7835d13b620b4520804b1546025442b88ed19861eba05bc0b70ade158c22289588ac715bc05b814d079e17fc38a8c670ac6344c3178379120625343fc8d6d16fe250c3428bd08ac7255c222c3791a2505362b78bd50ac6159c2b78547020a1aac43b83cf020a15bc2ff835d1bea20b441a8a41154611142c38a6310ae1db41ff81f3029a16a22b3c5630ade191422a81050bfe1e3c2ac83cf10ee159c42f807c8ac702dc141856f0bfe1dbc1bc8959120625244a687150ac521de1e788768f1f227450b456792021ed409785390f1e159c0ac478f8f1e23e247ecbd50add23063c88b4a916317044b74305879e0c141ae489d879e2272276c4ed06b9217e1e7885f1b7503de1e7810506ba0a0441680f7142d227608288778e2a01f476688f890bf041429c812f17da36e441d8a450b5115060f68540834b069451040b78ade2f5405b45bd8b7a2efa2e0c5c10bbd0c16182882c906312d45a947b7872606b20e0c1c118d902de3db898f016e0f3c19a8ceb10a6215442c8a51147621fc317835b06d60914131828911811ede3db856f1027050c1fc8e82901728dc0d947b78f6e12d45a989828f6f1c5405b856f0bfe1edc48583cf1b161fe45bf8685187209141ad882d14822a8c42b87690d8e2e323fcc71511ce23cc551885d0ed230941fe83ff0d5e070419c8c6c8f6f02dc1e787b68fb705f43d181b08f6f0cd438a86c587fa214c42a88571546296c409876916fe1a9434286c50c5e34e461c46b78d1a2ada05bc6b7131e02dc510478f948a2bc235bc76f07f21e3c4c686b70f6d0c2618488f28f8b132436c47b7930625fc48587150ade17fc2b1c3cf0ac601f448088f9106e296c1ae84ed0e851ebe38a8d51079e2e3452483ff0e86394419c81ed1ce10d3e15f834e8f4716bc2df879b947a1cdc00d478f8e2a0cd405b893313fa27941e78e1119d62a240d288f310aa1aa434687431476162c1ad835d1e0a21ca3b7cd130add1d762608c2080db01b40b646b18b161d0a2fac4890e6e31d2166c68f11f902ae05582cc8b9b134c46944d58ada13540bc456f8ec213ac1fc807a8a8307f43e4453194a22a8c653832b86561da2291c17d1df2384c07780910dde139c51e44f1986e32d40ac44db8eb61cbc66044d98d3a31aa257c5b50edd034639c818113020e7203dc07b015a251c4e689c901a214f472e89d087e71a3472240d187e612bc056807b0a4627341e08947139203444b184d90b2a07d429e81051d9a27143f188a302ae057430c81c9004a131c1ef87b889b31cbc12289190496265434e83ad1a36) (ReplayFast.packedGroup 6 0x1ec5a287850efe284c01785f314361cc477689211dae0eb4231408599be290442b8403020a301405d88350fce055c1b3882d14a22eac53187f7079a0f2c1be83c102ba1e1403d8b4507f22d7c60f85c113ea25bc3e487eb01be24846a58085075a32242de802113c622fa0aec4d502ba0f0c358415d89aa0f0403d868102ba14f426a807b0cee1a0666f882d1116294470787ad196519de66f8a4110ae20d44548a630fce20b41e683cb078601ec26a8a01126e04141e0815d0402009e6e484030176248419a80268c2f0f0c4dc44f3898e1862274c77d0eb631fc76a87590cf20ae2257c681062a1afa15cc48b057108fe00c823f0df215e427442b9803626120aeca17079e287204ec5f3095d009e04e88210f4e1ef40ae80270572000c03040278f9a226c681815d1a4217a430b87b9004e13cc37386e90ced1b862ca81968d631ca439a89bc89ab01ec26a89ed140a24ec1e583cd19be29042a5c8ed0326215c476854a8d2706fc77d46558326290a26acd83079a0f2c6078cdf13f227844978a4110ae23b47288199032637046ab8d5a805f24bc4fc87ab10da337c41a87e7105a22cc082836702ae0d9409484d50dd218ac0178b4e89ab114c32a422f8e321c5c26a40f581ea08bc3e7464b820a337c29c859f825e279a2c6c4b31c9227d22a5ce51033213565628dc11aad11ae2be8aca81071674235402985ae0b540148082892b026418387c488d71a4c3a4422f8dc208bc1b74463934626847698b5c879f1e2c5ae43bd8bd2118a1ddca5b032629143a187491876353438b84950f4906662ce8e7a83271c64358417999861c5450040df8b3e124c26a8196810b1f1c3df87cd0fde0664042858d0326037c0bc439f8e6e3a5a195ce1301221dba185c325117107560c581a18216093c1b1418b8f4209241ad414d802a003446640b78a762a6a03dc18f028601ec2a4814d09ba33a405b84bf114e170c2d885c70e9e39944da40b7816e01ec0a68ce9162615243b083f9097e07543cb84430b5616dc30d8d4308da399433d82a11621053603d83f9029a37ac530414d80f6063c1b38095141e1c541e7814d031501ee05b807b034220e4589830b08862e5c593829b0e9e2dc42708e16861702dc03d81a1162620e40c7876106560eec221830b172e097412a82a108663bd4270861b1c2d01ee05b807b08aa06842a983bd105e110c7aa846500e20e7c6b389b6879314ec2a543bd831e0ef41dd832b8ec2306c1e7832b142e09be097853b04dd0cae3b08c1b065612d447a43bb877628721dec1a10aa6115405b84431eaa119422185530e0e1c3430d82a115be385a0d0c761183602540c7814314120f3c09781a117aa0ef464f846a834306841e487611836025450489d913e2063c2ff864a816f02dc2a9818f02860fe460044d98aa6136205bc0b7079120be2ac85b9157a377a409c9a5064a1dbc45c44d9888611a423280cf00ea00d40198da8816f204c0c7407b80f602dc2a98707088b1d443a989b6816f02dc1e4c76107f221da1dec76114b90eee50989e113f2192a173c99b075625a20e0cae11e6906863b08a0f1922025203dc761016e0fe43cb8367107201ea05bcbd507f22c1c0d080b707760ef412d85bb16221bcc70b40b7816e0fe458381a112720f3c2ac818f038220bc1df41c1888616ec5848ba5014a385c0898434816f0d9c38a8b071662239c5518cc311e620dc0d0818f0ab217fc1e780b70382096c61f8da88383265c32581d51341068658383f90382263c1e485bb1c2e26dc3798b1103420b9c1dd41a18b76385c37b8443174a03c449c83ab134e331c1e081a087930cd4221818f07f20efc4ba8aed15323b6c5108859048a1aac332887f088a190a0d0c4430ab216ec5d28e171572046c0d081130de60e8c694823516210706583844306ce156438a8b3111ce23cc5518cc3038224341e484d90045243638a80b700fa25e4576898c89b31564583818f08862cc447983670e2a239c5518cc3038220dc26c8979075633844ae44d987f20b3c1df85bb1c2e0d6c37982451621070642e818f038233ac69f8a990782008c59d890d008e243c26c8906967724744b284d9132d2cc65bf8c4718c507061fc82cf1ada092c1df88f303822e92583c367012a283c38a8367012a27644f8818f0bfe0f3c325814d1412062e506845703152bb62218b9705ce2c9a235c46b17d929861b38a608a07140c5c24abd8dde1cac3968ab494c31d8403d4a5d9962025450548978b121a2a405c81d05751a2e349868b10f11ede39b89988cd30244405464d81161edc637430b8aa218bc3868dd717be196c14d830a865708043b08c1b0e2a0cac53489dd1256214c42a889714c224c45518a5b0c9a00b4113876901e61e843348e788c970f3c32545318dfe14c24b5ca5117d921de1b3807a829b0d9c38a807d10ee240442e88430299243642e88371ab23314200c40106b5152e1b3854a912f0f3c418ccfd14d120be49c86c512ea16ec19283ab06fe138426e88cf142e046c0468bed036e29440f28bea8d8b07cc07e8b4686ff0dfc28445e1823606da195c3670655136606384d88b4b044c08d801e89b30c942dd8abd06ff141c715811308610cae2ed88f4860b175471a42d196220dfc6d44285889e04642874233808610c20d2c0b90521063e3b083f909b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec3b7415580b6009c4c38a0f0ad6282409787a300460d744168a5117da0f043b08a0b15a6307c75785f102aa1cd401381f312da0eac1928dbf11aa0964046813715b20d0c6378afb0d3e23aa0aac02706ba20b45288367141204bc1b782631482215c41a87e7130e100c0aa831f00b22b8a2b5c02706ba2904476885713b2249c4f8856b040225822b5cb671415146e1e1873089af123c080871b06ce21244228a4110a6239c1ad83fd0e820c9c2f38e6309ae08ac3e9448f8e360d74052882d1482211442b88ed070a0ff42e9874087f71c6c1ff885310aa211451d8383070a0d741ad822901b604043cc40f78ada15ac28d40cd819a03dc15140a594ce2c6202dc48f00b602ac78881f3004e050c50480fd0b3e360c64f405b891e1e14052802712d2257c1fd833104023c444b7812f0a763ab4604873107ee216c1e583cd1d5e22a42ea805b0f71123e0528027091e17fc2f185e9141e269c1988ead10ae1f9407e8edb1d1e091450b84bf08862b0c3218601894e1a8a2f4c59b0f9e266c4cb890f01fa1b141ae8ecd14822154476832e8bc725d44b2890712d21b7c4af448f804e0fec0f9848e87f725b4595897087771bb477e43698e022254421836e86af17142d98eec869b21cc38c8e788157154c59a40a5814a1e1405585c7129e1e146da87290eae1a5471089ac8157009c05287850f7e02ac1008785004e1cc40978ece81571ca41e083c300460ebc2ef8ed50eb216d463b88e4814b0fec1008027014a267c4d380ab07fe1cc442a8127025e28ec52d89a106ba150c26e834d029214b444f873d0bd10d3651d8a5b06ba30643a440ab8786008c05289a707f60d9c4cd8997121e25e4013899f04022c2405589a1025e14ec0a388f3065e214c42a8a5114760dbc1ae835b020203cc1138798865f2b6c18785e281571cd42a184dd157612fc2e285b319a626641aa8353090d02961fd832f131e02ac0138a0f0402050c05283bb142d02960c4854309ba1c1c35981270a5a1dcc3bc80a5097e110c1a6850b0c6226640898b11027f08dc1ab40ab804e283c0a183c10786008c35880a596120da405288cf09c2044c1aa817d15aa1edc1d180ab027d051e1b3885d106e1ed4421840306b6056c1b7831f048a051a1b4cb090312137425f834d014a34744cc432f8c020cbc323820107fe214c528836917da27d44ee86df86621f12323c20107fe215452d84bf0b0a397a197c20107fe214c528836910aa28ec01389f113b2161c1ad87c50256092419783210dbd18063e386011d5a1f3c42a8585147630fc5fe46018c8e14ec09787030786008c39a83c11d5a1f3c429885510b21a3c198888b14b621fc3a086e70a3617543008c988c8f27d44ee892b0c8d1f3e7568e1b10a91f1e01389f1124e2764323c6470f8b080456d88551476296c1ad835d135e092412780f30f421ea473c87190d16290c2cb8ab68c8f0f341e5832f0bc6299433e43fb891e0fec01187c50c8e28723e2c0270f161f146fd899e8f8b1e2c0138bb11bf6283a1fdc761004e0fec5078a1d0f5a37ea1fdc3fb1b06268a1fdc37d1b060fec3598a27028a1f7a1fdc92f13f227840fe81ed07960fec3e4881b0cfa20cc520882910ae23b4117c9af0d1e1d243a0822f09360b5c16c8229057919f633e835a8dbf0d6c1278e628d671b7c51346479762268a2dec78b1bd9123e3b087bf1b0628744f089f9125e268c347836706622adc201858510a6215442c8a511476296c43f835b06ba39443a08249049e03c4079871917fa1e845218a131186123c2de812f0dba1b641e5836f0c8e1aca3dfc0271b06282a3b7ca090b3f167c1ae473187fe1b7e52985868dab0c943ea8f6f0ede22ba33bcba10c8119360588a3706861932334c1b5019206c2330c24506bd170639a817d0cc236fc3b783ef0cd1135627185f30a59057603282590089009e03d815d004e170450f402780f6057401384d50502286226ac15d00f613546f58a2489ab337c5208857004e1e6c095815d00f627b4502893b09a917de2678db28bd3175460a415d82ba1e146c1802719be290442b8a6919d20a04509415d82ba360c50e85c1804e1b522a5c5f70efd05766c1802702ba27844fc892f0f36337c0958a4110ae1356524854a82bb135429e802702ba12c425a8ab08b7b0cc45f983fc89ab009c231c20107772fcc1ff415d804e01ec100859314be0ffc36f871910a6215442d8a51077622a41b6889b1d1204ac2f4409d8332064c6e0402f8a72134460b4027805e07cc3258026805f01ec01384d5013a00bc03d8977004e14e426884d5144a04140ae83af00f600bc1e189be82bb2d143ad8585182d027670787ac810b041460b4027805e01ec082808509aa1eb429e8ecd10aa1f8c451869307860f2c66f882d106a298c013408580f600bc1e18a191b1a041450f83cd0796337c416883514821f9c53188a910ae009e29e820100f6281449d8026805f01ec26a815d168a1a0401783c3004500be0ae807b07822d14017878503e608040428cbb142602741d78ed70eb231dc776408596be22c2017c15d010a00ba06fcb230d362c9a042c535166900be66f8a4110ae100c41a88a900f60f040ae8b450f0a1dfc2ea802f154a184c2c2875b066225ea017c08519be290442b8403020a301405d83cd07960f040ae8de30d4a) (ReplayFast.packedGroup 6 0x12bc3be4567864a250a2a2c62f172e28a45ca82551a5515062ed851e8a67092c1368e9a8a470c94048808b011a29ec47088e30a37321c4f141c787ba0e140e3876a86730ce41938c6c87b70f6c6fb8c1e8a3312ac42a84d70552228c0fd859b0806370436881cd0c29135e15483fd07fe07a46e044d594f619fa263c2c5067a0bba247c3ab025a0afc764446383f6100a1edc5ed0f0d0eee07f8e8e85970b2c1cd422f80f62844013895a806f20e41dd822f06ce00fc1ed8111022e231412b83bf0f221e1401b8cd087b70eec74543cf8aae37721ddc255007e2314089822f0776096c1df43bb845e00fc46280e91c2e14143a9870686030f6c1c183010ed108be1178255046e08d4319801916262dac34283cf08c60eec34a8de088c703c412289d11c2e1bbc26f88db135608ec08b837a879f08bc3198b6b0d0a03c41228585079e27441face8106c50f3e1dd874f079d08be231803f01e2091413088c501d20d8c41b85531c2e0fd44e8882f045d118e589803f04b6095c462811106f50fee34f8697003508be1178b3513a50fd6078824506c62904476803f04b609544ca88c50d1e044c5bf874912c6274c2cd8b2b13990f3e3ad87591daa16c434a8b32877b0394073839e845f171c117896287771bb4395872d1da22ccc34d863a865f150c71e432194a209061368a72845f27343b08519128e07d44568585016e272c67487610f2e1d3c2e185b11cca2cca104c4d10a7204143258281150a305c0df80b90b4208220eec07b0f2626520b4c05302d107461e18a34833b1e0c3c585fa82770f2c19083fc80cb2ec45248a27080615041e681fd103619f4574822e80b7016c032813b0ec21e144fd8f11033a008c6c181d119760a920e8c1dd12dd06763b0878513f61ca41d689f71bbe3b5c3ad8699197616c40ce85671de203f40a9413b804e1ca43c2813b03a2008c4b681dd87861b120e8c0270e521e1409d896d075a27dc76b875b0d32239463f83c10d8904ee1db83590c461d62032c065004603dc1e1898f121625fc02d82cf1b06262c10083fa80cb03dc4c7890b12fe260c032805b07f2050c1bd85bd131608040ba8989025e14ec3988c0301e203f44ae832503a222ac046820104be113c022805902b61f8c3f28a5b10ae0cba07bc05b059e03dc09d80231b0607720f9cb19188e1d020eec3c307761c6c0f981dd03da07f4100810101e605144f089f9125e284c2c384d7107629441c18a3b14b6214c1ad8e51149209021ddca1d08c6285a152c12f0a3507ce1e18731009604bc4ee83fa83bb0f0c3d1804b025e04ac50b89f513ba123a09dc0650aa6019402d813b04b636a209dc06502761cd407b805b0286360c12d8ce303ba05244da8b95151a0d5408e41dd84b618bc22a84431eaa190c23280711acd04ee0328553027507461d58355147905562d98eaa8277019407b805b064a1cd41fc814304b6338c584814917b604ec0aa815d0dee137c15c415d8a16281c2844155840203c408988bf02a704bc29d8c0282770eac19285a5003e0d544e1852281ef01943b0805b059e150c674878b01ee008c09d820104b6338c0a483bb135a1354093851a82931a5c3b1413b8f5a27844fc892f0c2e1c6c1fd81ed091e03c40a28bfd0b0e161460e40f78286019402d814919d21e2c2a184dd04b6338c70b8b111b52174456186f50d9613542bb80e301ee0fc409d40f78e6a03dc6a3414989ba150c55d832506fe17144e18edd086210cc781414784b62c2421b8eea81ef1be41d18657057e1afa032c15501e2009c507898713b2249c02d82cf028601945048a81025e303408080f312da051c011871b07862fb441d88411476211c449835b07060e14114814903da054c07b879e82930f0c1fd41478ec2009c19283ab028e07941008a0b15a605243ed83ef07e2235400682590c99051e1d583250e6a009c5078a09025e27644938761028607443c58ad30e62327c1e083cb1b7e235412c808d026e057456c817b036a16140a388ad11e618643098e51098e130c734415d811a096401383ab141e0d0c57d815d0d0a06040da8585028e23cc3a441d1804e282409781d10e61052639a81490efd07461d583250e6a0f047578dbf11aa02340a481d11e0e17ea0e8cc7f1d5505261928735075636fc46a8259011a04dc60f85f102ba2b62032c02702aa283c4c389d9124e016c167836700ca008c1e183fb03ca08040a28a0b06da151441d85851ead0196013814301e230344b681dd00ca08045054065804e050c0788c0d12da0c940ee8a0b029207441e083ef07e229a4398893115b221540938263068628ec1fa835b11aa091403282a483a30eac19287351b7e235412c808d026e07440f987051b1e2b642fc817b0f060e641ce82c50dee1afc299865918650746075813b03a206b20f9c3250e6a0eac6df88d504b2023409b84d502ba2b642fc817b0a5a1bdc1ce415d811a09640ae4149804e050c0788c0d12da077450580f3020214444ec892713e21d840f98a690e6224c442a885b0256052451d8a5b11520d6c72882270f3a1e8444c8e790e320ef452141f387560c9439a83c11d5e36fc2f985f911aa0964046813715b205761a18afb02ba31bc25188ea83bb0eac192873503ba17bc1e780570f020fbc1f8864d0b823cb20aac027141e15ac50481550402)) (q (ReplayFast.packedGroup 6 0xddc6bc8a22854f2b9c2104139827217fc1b389fd13ca24cc4e780ad00f60eb4510859305ee0a9c4b9838902160274520883d06b6167c17c885514b630ec3a48e51033210e4342868f0caa26941238c6b13190be608c836713fa2794499830f1b9a292417c84030f4e0f0c0f2818b07ea26ea2cfc3350ec5027642b88ed1b9a02743e342a782120a9c7b143ad939e0d9c2ff80ad0c9a167c1d683b7137625cc2fac3c30cc5167e1b385ff07ba273c4d28d3114aa25cc2ef89bb078633cc5a5898c8a33164c58c44d590ba20dc67584c906b60f1c410413989aa04e44ab44d5823214f429d84bc8273135429a81190bfe368c1e78a0d144214dc2c9868f142a269423c8175131a0ddc4e7833514aa25cc312813913762c6426dc3c3122a23ca26ac535023217fc1b383cf1442368c50685370b26285423c8175131a0ddc4e780ad066a2ebc4dd833502321d2455b88f303ca07ec41b897314de0fd64d280d1075606da1e7c367068f2cd458080ac8473096409b4161866a118a08cc119141a05844ab811f004e273c1a3823914410d1e08c8a0d02c2303c4ab430b884a10841a28a7a82c30c2c08c8a0d01e205845108593068e14dc1c4c2a706b90d1e6748a1482c30c2c0b08abf1429058618585ff06ce058453b80ac82c30d1c4c685ff06ce19340b08119141a03c41da83b312e6269449e824b16590d1e5a5830b82320d1c2af8f0b141a0d9c2ff83dd1442164c078830b014a26ea185c98d06ce17fc1ee8a21141a164c078838906162694347824b07e90e2650680f112e60d9c2ff83dd1442164c4fe89e512660d746338ecd14821c544768a230e9214643c689ce8617043c08a830a868f0464506895702a7009c4e78793181e288208cc1530232255c29d83ce82330e2408c89bb01e217fc1b3811712e60d1c1eec7930f0a02b21c4c38902a7054c1e7c4bf14290d1e1e78a2082a704644dd80f102a6273c03d8a2307ba28843c287ef131a0cd41a38cf5022e07ec4b943dd81e20d1c08b8973079f166c052434792ae34443a94153823226ec078815312ae0d1c510871b06ba29044768a890e810d1e6be8a23116e25cc0fa859e82a704644dd89e51266045c52c89731446054c2ed872106ce166c6098657180e1cf447388f107ba07e44458aa31152013c6cd8611184e1aa466e42759d661dba11cc3b50f261f3c3ad415394421e4c5f4411982a6269411c8a210d1e04644ab80f113fa2794499835d0dbe09d452089cf12e623b408d8113074e2dfc3a088b914461ee41a9878d0ad508e608c895702a6269407882c7139e080466a876e8233054c4d280f1022e044408c897304ea288411c898d04960d8c5208857058e3ce44e742c78e5e0ea43c9875a84730de411c427594ce1a6211cc8b90bfe0d9c49a83cf015a0ea426d8353134a25cc49a827515fa0d1c10884210f26288434c88f3106e0d841228633047218fc26a84a30d4509d61a9841d0dc6084413a82c70bea1af418e44db8aae0f9453d86e302ea39fa0a9c67d02a6187408e855711720d4c49a82570cee18cc55c86f8875b0b3c1be83ad0ee6136a0a9c67d12e603c408c804112ae07d419781531429187633e897301e204444ab889f139e18743b7489f8cfa25cc0728355059e0df407883a5125a288c44d8a210f26136a44dca67173119f608d811306150dce1b9867c912f15242a98a150c962832441cae71c9d1de6045808d012229ec45c87791b7d21de096848f057e066c177486d86ee35e2417c0f102320d8c56b8c0a85a3110c2aa82d0904339ac6b047ef85062f9c3a940d1934a0eac49a808d011602444098b0301a11f1e7288199032639b228ec12f040214ec56d8c0910a60174528888b19461f1c28e47db8e32162439f47d5806a03523e9c72115911f3e3af869b0f7d1f1e027826906dd1f165e98a148f7f1cb43958df88f731c6c38a89bb07d2288a1ddc5ff142a33e444183ba8ba71ecc2e9467789be140433b413982720c2a3d1c38514fa1d022f0c08d0bc11e1e3c6877e8f030eac24781b28ef31ce439b8df88ee71e4c3c8864d01591dbe03d805b14451d8e511898d161e1d4e02d89568e7b1c546318ab311cd19de37984e10cee10d2398c743112e1d02368c9d10d1e274c38a87410d6723cc41b8a6e8cab132432a4083935e020c0c988728d2704bc08283671102222452888370f6a2fb41b7835f02b2055c34983031326009405c87b88d630d9c3908a748d33166c72f467d884a107c10e8a7a8cb328d45c38b188caf3b9447c8a5b173119363948b62826b0dbc1b581c902690c06180802d162e0e143b486730452036c66b4647860200b41ec8b6f194e2c5c3b480d9044e336209ec0e3027907de72882a909562b146e081f68a0f04bc3d1448b89160074009801b086210d428344c589fe0ae2143c28709890f4637e888b15460f42311c5ff0ec2154c2e04337866e0a5a30bc6170de618c46de8e168c2f110c5b58b110d2a00dc6de850e8c2b1a7c34b8b328bf3092c14945f18f221e142e045ef8236113c28745ed8bfe1e5c41c85c08bd31c6c53a45e381fa3a3a2e9c8a5016d05860568ccb02c22cd22e0c87713a509be072839c81eb164c37f87150bb61344137812f15ee235c1f083df03fe225444687c91086291407a8d748b7b07d4603456d951a3b422b5c7350736) (ReplayFast.packedGroup 6 0x50c21a847b0862121424384330a16122c078811d0b76007c1008ecd0fc6055c00b812f117d011e006802711aa050c21a847b0862121424384330a6a142c245811d0b76007c29d86cb117d005e56e852e802b16840848361106a290453188ed12250036028800d0aa60a9a006c053013e02a40538ad9002e003400a8051003e2474491804700ae23143c68793115e233c09185490abe22fc07a88cc82470144153405780a20532029c017001a00540298e1f1199014e00a800d002e014c67488be80a7005c00a800d013e02a40538ad900a2383c00f40518ab2005c006801500a20a0c02988c5060201ec09188cd115e1e2c5f3405382d201460068017002a014c02885450ab623343ca80a9014e027c02b892319d2136445f8ad908d214e426884390d262f122a2c00d002e0054462807b17b622ba05ec645017912be32284ae813b151404e456b8c8a15aa06fc0df013914c6298809c8023191400846bd9c460272039c0730139075e0eb809c8d77367404e46b59a4a0272354cc41013919f63228bca8cef327404e466397be027232fcb270139197664b809c824b049404e465b9b22027232bcd6f01391956750809c8c9b30e404e463794da0272317cc9b013918765d4809c8bef2e5c04e45cd96ea02722e4cbb30139171e58d809c84f309e404e427784ee027222bc4570139167e35d809c8b1f1ad404e451d8c6e027202ac64500a909fe322827e898b191435f44bd8cba027222ac65f01390f7632d809c87b7191435e434b8c8a1b0a1a3c62f013909f6322845482d7191413e416982d605a2180c017001a005403d805b115d053604f805700a2005c0068015163a154c0a6416b8aa22a5a0b4c1231aca2462091c017002a003446a805100a6009c482837902d605a410b8122854f027c02b8051163907fe1e18be105f107861f487350f0d04e61f48138829b23542af80270299067e0cf839882a710ac4358272818b07fc0624145908a2a8c41b835d06020d6a09cc7350ef9046648a8ceb11e6215405bc2a91ca212ac51d80b681a30e641aa846a817b12241ed40b7829621ca04ec0b7139e01ec511809d1b06286a05bc09d1b0e286a04ec0bd03c2263405b8957023217fc1b38139139e02b419a873501a2283452a8973013a28841ee85b50b920ebc262409d81a228340f0898d0272273c19a81190b0a0d9c4fe89e51266027452084c906b63ac4123824d0f520514346868710f21f2c38c85cc828b1d2455b88f3040607c442e8a490f4d03460f0898d0272273c19a81190b0a27f44f28933028a2884068897303f6054c55b40d18272273c0f08145144202dc4ab855706ce17fc05680bd131a04642c289350b8a16cc068874911e620dc48a8a6f0782269440980c7170503466fc86850d1e2694068881307560b1412f82f082a71a1c346816110aa28ec52d814b0b1d051605b89570aae0d9c2ff8346827302dc4ab837702a602dc4ab8377017a04642c28935144204e452088ed0e92318c3478a23134a29643c683a5188a0c2a09cc1e1131a29bc1ad835d134a091407880af017a0e9405b8957023217fc49a85cf188a04e40d68f2b0aee1fa462e82f2817b07844c680b712ae04642c285ff06ce279449a8933137605145108b190e36029447388f314a22114551885d106e29bc1ad89a5048a191c51182f9139e0ddc52c878d017a173c6228c5d076229c415342f9878633aa0a2c0b712ae0d9c2ff83dd13760be44e783770f8a14440f081190a3a28347548973042a0ed42da85c9084210943df8df9061a1d6425e81450695147605b895706ce17fc1ee82f917d2273a17cc3670bfe02dc4ab83dd03c2263403d8335168a0f0c17c897314aa28341d6c5570e0d0be67128cf3134909d6390864683c302dc587895682a70d9c2ff83dd165d051608c85ff017a078433c8df8816f04642c283ad02a628340a280b70a7628543c9878d1442288c25281ef98c603c45334145939e0eb408c858513fa2794499807b0ede09d451188550f0a28ec52d8a210e92100434686870e861c6443940b782a628341d681190b0a0d9c28e80f105f228843c68a2318c6239c478888b115202dc0ff81ef028a129450a85db0a821cf402740b79446283408c8585016e2854252c549094914761d681190b0a1e4c3c68a21144613fe5338c6282a7054c1d643f58dea321a1ddc6f5130201045a043ad8776288460783ac877704641dd82f981fa041417c43bb87ea04641dd89730b6a17241da87bf098b39346fc43bb83ea04642c288971072283429e83bb19be305c2fb8834897b0ecc74943f5939e009c1d6c83914190be650685c712e504e619289350ef1046617c8a210272255c08c8c0f141a2ff422a84d905f2288409c8957075a303c62c8a0c875b0be4510813912ae04641b389fd13ca24cc4e7876f004e09d419a84bd10aa28ec52d84011ca239e4373851c85f30eb4506855305f10eb609c8957020a337c157892905f304e44ab82f9141a009c4e787930e0d0be608c85ff09d62ff427f850f16fa142425e86f7075a288c3c282f8875b04e44ab807b139e0b1c6be89ba83c31e140f042f996461d5c0f08679098904e609c8a0d0232155c6d1413985f2288409c837706ce17fc1ee87c502320eb47548972875b2f041da87bf0eb50be609c82f9069228541bb817485f3))) (q (q (ReplayFast.packedGroup 6 0x2c1d2834106e60844371821d081a221415f8399012629044768b7f0d0a096c176409380160afc22c89cd074a040c4b883411ec60d741ad8a0b01e2091409b8b0b0126003c0c38b9f0afe1432036c459139a002c1d2810312e20d0414089e1125e0dd4212841d110a0f040a687150166319c505810701e203f44aa855700d9041e38a836706ba1fe44168a41154623b43b5876905521d040e583f28207002c22c89cd068206241d881031372041c1ba842501d21072083c00b064a0ec4096848f02fa066c11c801e8207002c22c89cd0762040c08383750dbd041e005825b08b2273400583b102060d041ba8425025a0c5c15141038206255408388491482094a083c00b08b227341a08107035210340ec41a98502040c4aa81a9147e23cc41b825399be10dc50541a9801611644e683b10682094c0058459139a0ec41a08685025a106412d82ed06220a8a083c281020625540058459139a0ec41a080f106ba029452088ed147e1a1408382ad035231ca156c00b08b227341d8834104a70dd420e410789320a0438d818913f227841e08383070a19b42b288751aa61e6a081c00b08b227341d8818906820a04443810702060f0407489b90e3607640788f4706ba094c4168a41108a23b41c182ad147d0766140871b0782002c1d882cf13c224bc2a1808b06c2287c3238585036205bc0ec87a3070a02c43428849062629045c782ec8c8f1c6c1b38b19014a20044738a51108a2a8c32345438e3606dc0d6858502de323c58c44f980160eac1928681003e05f44ed81698cd205a40d84459902625541bc8aef12a910de005825b088618fc0a486f30c660d5c2d2850c872b0b1434b82f080db0874036436d8942127423640158212168460b400b8016268c1b6895505021a3c4fc89e1125e0e541ad882d10662904445882910ae23b45bf843713160cb416a82d905fe01944aa828113f224bc442870719d220e429a8a131416005446b864b039a02d4680443790260f9e13d89cc872b2554140868f048a092c4c58813139a09ec5bf88f3106e0d7466f80f1015e282a1b6c1430502268c347800b13f227844978b0f1316092c537832d10662904414885711da0b5416c8b7f05fe0db41e681191e863cd21b6ca1f10da273206cc633086d002e1ca856f06ce0db44d1800b1482215c51389a3072a27341b3836d0ade002c4168aa304c603644c58a35068e11541c78a1f1af20ddc4aa8bed0cad0e3e51a856f04c60d1c25e86a506ce0a0438a876881b30d9c1b6856f00162904476838e80170a041b389e1125e0d6c537835d049e09244c580d90016062c40683e7139a09ec38a868f16fe239c551876900fa1abc13943e7850227e44f0881312aa0de45578a271416215452d8082872b294442989a3072a289c4e64395934620ec51d8a6f1316296c1c74393888636a427c850c871f0a043478b7f04f70fe44428e0281d30a041f48a1f0e2a25c40a6821907ce0f941e083a7064a022c435858501d206b444e8393147215dc00f8c6f18fa1a1422c82590026262c13d867b0e7e12f477b88e681d321ac2c28971064a0a041f48a1f0e2a053405983c1074e1cec7a385a512aa282c2a1838f072a03a4538868518ba1cfc2b988e7154601f41a386f881d303c414087150dfe27844978245007e0d7c00f882d106a290407180e914a22a8c53188ed06da2fb461287690e7e072c50985d507e614b429a8d168a8731bc779803f0a8521ae4b8814d01160c9410c83a7036e1de47a385a5136520f619e855b05ba05ec3bc416382da058c0ef882f8a9a050240ac51d151a1efa409c07b0fde287a2b6c34707ba1af431784550cb61dc431f823d0ad91fbe141805a8a970d842a580b083d30f1c0f483fe8f971a5458f45f9865a17e23e3c24514d51a061a98d8885030d9c50e87c714160a0465780950f590a063e382811416009c70f89548903092c537881509010a063e38a1d139a0a0450f868106ee3c3a340cce9143a1f1c1408a1f12aa2d14505868114250a064e68a0b0f96161414080230e5e0cfc1d48ed50d2a3bb42da89710fde2c044aa47ef82123d8c3f4c83514c636043e7cce914250a06505828113991f2e4e682c700460a066748b01142625541ec82808f8f1f1403d8ce510711f163d68838823304641e683cb0a2a23cc72882a9095607dc54e88728a2b20dc28a814b1e511efe00c82c1064a08ea2dec0fd11350eee2ed85bc801b00341dd430b801a0c2a1b9c00d06e51ee600688828f03003443b477d801a20ba168c00d05a11de60068780898f0034263409d801a0272247c00d091d148e00685228edf00345bc4233801a08ca0a3c00d028d033600680cc8ec700344c2437f801a0dfa063c00d018d180e006860280e7003403946e3801a1b8a3a9c00d16a91cf60068b3e8dbf0034594412d801a04b2361c00d1bb51afe0068d288c8b00344c0455b801a1fa2218c00d086110de0068436890b00342424545801a2c32243c00d090d10d600684348a870034492433d801a0cf223dc00d08f5112e0068b0286c300345734301801a2372153c00d173505a60068a90829b003453d4123801a2b5a058c00d016104763428e8106b902a61a3863e814f112c777409f81fa37a202bc5530a15014e2a18016808f009c46a8553008d014665e835a808f0034023802711aa) (ReplayFast.packedGroup 6 0x2de4b88015139a03244aa80fd0502161427f400b802a02dc4dc801f139a002c083835713b604663618148820f005400583250b4a0e942918599036e13e412f8106816f0a0400a871b191602da074ca89002903261bb8aae816f0d6c122835d01e202bc00a40b38166215468f81e90a2a23cc0fb40b394b602da00fc015003e01b642a8a3b06ba0d6c0788035848a02ba00fc9f913c224bc036898b050204644b88ee9002a002c17c8ceb08062e344dc83c103ca287c19283ab174e007c2f0808d06ae097c1ca401580da262c00582810e7627e44f0892f1416061c4dc8035143e00544e680271dd2255408c8971064a0eac7a3804110aa33ac2018a4907820f340f28c6d174e02cc00f808d04be3cac0db839501620c0477682bf18ba2f22020ca3b14b613241ad81930332394440f40158016061c4dc8035143e1cd41d283e91912005400f8681125a060c2ad816f12960afc1408a0b008225c42d08109019231540f286e3032e25543fa8a4119bd032601a8a4e802b01040c389b9006a287c1f4800b074a1cd40078015073211ac3c34015806a287c3c68041002a061c4dc800b057e00d450f83e918aa1b8c08f80e90442032c064825f088e0112074c735196d00560c389b900160afc01a8a1f07d21cd41a2801508360a9c3bf4015806a287c3c681871372002c1d28035143e1cd418587b91416284c2688281008225c41bb8c9f002901060c389b9006a287c39a800b074a0fa46448ba7003e02340748107025a0afc0a28a71016205ec49681ad0dea01043204145830e26e40058035143e1cd41d283e919122e9c00f808d01d204b408382df0f1a3152096c3a5067a0baa083c3a5041a04b42ad8eb881d3061c4dc8035143e1cd400583a507d232245d3825f003d00d60c389b91416002c4ce89cd074a00d408381c712e206a4074814503961e0420e41cb85b60cf20a2c1871372282c4ce89cd038e25c408381450c9a071c4b8800b030e26e41928a0b133a273401a81a908360e9419e82dd0ab605ec0d68f4712aa03c40dc831f01d20a0438a806d131627e44f0892f0cca21341368c4f049a091c0ec41c79416362c140410794160a0438a810718ce25c2083ca0b133a27340c389b90016041c16f833c820f061c4dc810700161a040468a0b133a27340c48035035203a41d28753057e071a083c1871372282c4ce89cd0312002c01a81a901d20e9463d8c870d3e3bb2074c00b081603a201ac1871372002c505899d139a0e9414087150e76319c4b883250396102420c8417006a041c340801f190e05f462e89e301221de2083c1871372002c1d2810705021cec04682eb058a0afc0e78c5d190e2b3c18041cf801602341d281b70ef200cc0bd81810162323477641078016061c4dc832505021cec17182e9073205f40c0801f18ba27fa01aca0b133a27340e584170832102438282810e2a319c4b881871372002c1d28145039e023401f8035036e0db408341cf80160c94340801f18f6321c0be8dbf1dda1bb4048863b094206ca0a2c00b074a0bcc5de808d0d0205120e5ca0b133a27341bb8955020a0a0438a8c6712e2061c4dc800b039e20f42c287e9039e002c505899d139a0a0438a8c6712e2061c4dc833d05b6156c0bd81b905be101418f81cb06ee2554082806d131621344fc89e1125e0d7c12682470c9a199413681d983b2017414b880f0642181c09385d503c5076635586650f562c1443e8321118e12420e7c1cb141626744e6837712aa0414140871518ce25c41b381871372002c1d2806d131627e44f084230782053443580b30b0a073c1af8245049a29c465586851afd073e1e0806d131620b45288aa3071d072e005818713720a0438a8a0b133a319c4b88325139a0e9420a812d091e0afc0be819b003e071e12f82ea83530e94185820d025a156c1f2841e830f06a44aa8a0b030e287c4ce8af3139906a65058187143e0a0438d89f913c20d9c6ca8cdf0b3a162c4168835148221145518a6311da071c51f8e510d0a218c44c81a90bca1f4a0d4c10509a22bc47b386b0830f0a0438d8a0b00da319c0c3895503523ba40c3895505021c6c5058c670352073c0e5868d175d073e1408a0b0e36319c0c38955035201b44c584db0325072e1408a0b0e36319c0c38955035201b44c589f913c20d9c17c83c303962b020d4c9710ec2002c16789cd110e22140d48d8506ee35da0e5c71b05f20f0c42988451aa62eba0d4c9710ec2002c16789cd110e22146c2837706c210820c3c28114161d844fc89e1004e365466f859d0b1629044768e5110f21ffc44282090f9d05160058325011a022c00f814d0a35041e00581ad098e3bfa00bc4570cb6006400b410386860cec058406d80da11643b083e681271ccc2a5406d943e0a0403689b900160b3c4f0892f02060f6404941038502040c4b8806d1372002c58c8a3f0d0a096c32683d90e3630c4480883710960d740c6838481270d9c38d88e7028a23ca036c06d0502040c4b88459139a002c1d2834106ea024c4aa80fd06ba20b45208a5111da061c0598107083e0f041f48bed143e284c38a86cf18ce282a083c28106ba2904476882d154627844978885055212ac72881070e2a187a0c3c459139a0dd400583a502060d04140814d0442107c0e7888507322dfc70a80550d69024e1408459139a)) (q (ReplayFast.packedGroup 6 0x2121abc63b0c7a0d3621c8245165a13da042c535067a0d843ab8585139233a42af89cb128e13440424343867a185c38287570a0636f219ec73b0dda1c4c397872b0e5a2d141a18373048a0e3c03d8023067a096c6508357139227044ca863b02320d84246843909420de4383875f06b6251c29a83b9105a20d41ec879b020a06244228a6302560e0c1c28bc509ee0adc26987fb096e1fc4247433d86e60cf412b838f06e61cb439586ed069a18ec00d8232867b0dcc396872b067a0d361c78bd6812b02541a640b3812a02ca020c0950081135e04a873089ab025426a44cd812a208207ac09501e9132e04a86928673025419c4083812a020a0fbc09503ed131e04a84d6896f02542d34065812a019225ac0950d15012604a804883a702540e944b3812a38e2258c0950a49081604a8204893302547944495812a31b2248c0951d39123e04a8a4a891702546384151812a054223bc0951cc511ae04a8aea88b302547364445812a354a21bc0951ae1109604a8d00883f0254562441b812a21d220bc09508ed105604a87a4881b0254431440b812a21e2202c0950f550fce04a87cc87cf02543e443e5812a21ca1e7c0950f4d0ef604a85e680330254582400f801e0064130438f86e61cb4395869b0036004c00e8b45068623944ce88c50d3a1d2c701826086e71cb439586ed0da61a6c00d801d00260da6218863e86c31e4c2f8435780f62cca1a1c72b0e5a3b445a286ef0dda18ec31f874d0a1a01ec01b872b0e5a3b441a1872b0e5a3b44376863b0e96380a1a1c72d0e561bb431d863f0d361a7419ec01d1dbd0cee2bc8802862f15fc2c086f8824b250c013899480e7115c03983470c5e14ac35e81250c7a18fc27184a300390c461a38b6a84eb1bfc13a42fb85f61252185c71b0f450c063c6866285d31bf42a042e78bfe1e5a111c5ff04450b8e2ff85d085c317fc2e542df8bfe1332156c5ff0bf90a9e2ff85fa850317fc2e7400b8c42002a107c20f0015094e2d7800a847716b400542398b56002a110c53f0015087630d800a843716dc00542178b7e002a108c4cb001508262dd800a83d3085c00541d98436002a0e7c55d0015072e3ca800a838f151c00541a98f22002a0cbc78b001505e62a7800a828b129c6f3412d8d36195207bc45708a902b63428a3e812b025441c89f119d202b4072cbcf001502b605681a912990256056894d012a12d425b84b306ce0514005812d140205e44f880e50f1a281470688ff112603dc4fa853b039d03de22b8aa881cb05141b380ad129a04b4500817913e2002c07b8983096e12c44e283351d66080442c887f1ad603920bcc14502f2002a05ec559001502b605e80ad02322802056c0ad017b03dc4c18095096e12c41b38377138a01ec5028197140202f45ed800b066a071c1ae8a6f06b603c44cd82450c9a1a145d786d900462344464885d122a296c201816107821d240f2896905ce16141928ba7036e023443841c781ee260c19a8095068e01ec50284b7096220cc520887f10ae1b641fe816105f21a1434783c112d2008c31e865f13360c941d58ba70465065e1bb89c500f6061c50240f781ee280408c8379032e253208ccccb16721c243c88118832f0a0c1ba89c500f6016c50240f785061cec0cb837906ea25344e2807b01ee28120cbc367015a2534384814500162c4c4f881798a7a0514005873b004e164c4e28d4f0f1a22845028aa302f102b61b38196812b0d9c04a81c7015a260c1bc81978e1a02f625a84b3096214d42ab854d0aba27c44fa800b0b26134444740ad838e02b40058563017902b60e383670bfe065c57980ac832f071c43689c50cca12dc2598367066a34b446388b3032d071e4a681c70016072c4e2811900b6199419a8eb31b8e34b20e5c095129a071c0e5800b06ce260c4a684b5096e12cc0ec853b13ea33a43c68a0504da07a20ecc983129a12d425b84b304da07644fa8ce90f1a28140f4ce0d0cca2a820ecc4b5096604bc1b4851e8397002c1ba81cb162627c20e5c4b5096e12cc25883670a7a164c0828e0713ea1524387878d0395073e097851e8397281438a8ad0838f2f3c0a2c78b0f2a051450240bd938a01ec6c18a04812b025429a8a01017a0f3c50080950a6a2c820a2c07b138902f604a85351402253459080951402002c096853b0289025650080bd012a27c20d4ce0f13e9060e2af88c1079d02561b384b50306163444a8837012a27145808cdf1299065e1368652812b02540138a05129a061e3c28e1e83070d9c0c189c5012a3c4450241838f2633a205eca010306002c0c38a050b721e442a88db50f9602f424541878b72154425a807b138a0b1c4d888fd04da260c1ba8710830728042ff812d1071051667489f4825b1e4c3c2811881cb110c2a989b716d636ac32185850dda1bd431980f11bde2d1c02380a50782044c0728023073a0e8c17083be823f0c94063837e8233046403d8367015a08bc08f8797168a048e2a984451526048c3a7869b1c2e137c24541239526110c2a989b71b562a542e185b11369047e08c8367015a20e41174119801617b42e0800b13a6188c30b40e98dee08ea05bc3d90a61007e2218555024500561a386bc8017007c00a800b110a20e2005c01f139a0a0400a800b12e203244aa80fd016e0d7452088ed01d22dfa083c3bd0231) (ReplayFast.packedGroup 6 0xfa409f457f8d1e15fa2eccd9306b5107e0978703051a09a4026853b1aaa309c75d841e89e304bc082853909e1171e1e6836506e2148226bc5c9143112d64d784d70e3212d422c458d8abe154c4a98027141115462a484570b8e154422a43d18bc603f476540798e0201e210fc839142e072c1e483df07c2263c196853b025e1d84648814313d224dc2ed84d90886114413e865f0a3e0d1c342889511222a3c421887f11f60cdc13184bd0d4a1b642c6821f0ecd03161e483df07c204bc2ed86ab0a6e235c1e88a8f0fc2228447d8d23018a12cc6cd45d1955a24f2166c32d0599173e12d800086930dd41a48f1289fb137c30a84fc88f711ec24282e08b9717747a845c38e6a112c3c142678c56099c3a245c1968200022dfc1cb1c0516f633c83dc85470a8c00040158f1a380c00a80a88b770c7c1968423074b0e940004073868e1c1c03987750ced16c62cd85b0818f031c76e45b989a214dc277861908721d721f7c3ef073516de70c82968b6307ec55b45af8dee1bbc27184e50736322435f82c513d6004a2d6c53709dd16ae70f822e8b4f05e438545a5948223b451f459992b60d8e39d879306c508861108a868b1b1764716420f83e2080c1f3409d888605e47aa82091c7a09f404e41d9841e07622b3c553156911d63c98838807300e409042b782f2143a0e2c475056e1c8c1c38383038a1e7a05bc721016d0b2e39b83530595076e2be81db054d14fe1a385f716d609143428d96847305e411c45039ad228b2279c20309e50bd617a81150c8910fe31983530df109d613a835a875b1c5c38c83e4855312ac154814b1ca20f9211dc2450c9908d631982551621067622184dd097e142c2c280f1014904963198b1080a71cd41ce839b02f608d4616819c8003140c09289a7075a000411d878d00a626a42de895e8477000409289a70a060eb44cb890f132a0b9c100823b00b62b6c42a8a3b14b60c862008e51012a165c35b405380020d9c2818125134e0eb43c689a90e2a14fc382837512f2014c4cf853d020a07744d0855d1166068c228861d060b199463241a39546065419083051a19014e29f83750a06102420987050f1a26a4029861d12f2140c3c689a900020d9c1d68997134214ec09783c907c2065422882e90bee225412288370f6a210c176835f1d760dbc079c0f302a106561a383dd0cc61af433c864c80a725e400081431ae6008c029827d09b1014e000814309ba014c21f8443097e3b740d185b313be334c761843280a7137402986cb032915762c9882d1102239c1af8ebf0c0a244a29fc53f1626267a29fc125134e0eb4607800083bb14f40ee45038a0633a44d04503824a269c1d680010a7620e44cf81dd899638da092c00102861cec0ee8503024a20e44cf450380021cec0ee853f12be0eb40a180fd1072140c674853d0b2a26842658d808a7f0cf41da87590eb616d42ae43ad817a14fc1d6455d8d2a1d921d6c99500f600040a18125133e26a40cb883880bf1c5c3538da08003159c2ae894300022bcc4ca40018ace077439d83f905ce250c5878979066a0eb44cf8593132e243c1b3804110aa20ec408830f064637343de87dd0abe15e429b89a118be0dbc09a81270002197402f8e908af31ef41c482f702163ac40a88f248acf387c4a145638b622e221d6c943075a250c2ab81dd0ac6159c4d485790b030d1c2fb8b6b1b46091434285850aff3a041ad457994b2265458789791d320914168456780f603244ca41dd934e07746a04563822e257c0788557161e25e42b18af51329158e03d89a9032e1f7c0b0455d832e072c4d4807b13290eee29d83ba8ab31a6c34a801a86e310341b845558dca0e12233c4670c861304666434f92de25dc1a4897482ab15c415340cf89c210d2041ca5b03aa020a053c3ab089e02340228155072a004c34f80a717922ef4067834e8a3b1cd41d5810f1b7e112c1f783f10426227213bc51d04ee03da2a8c263024e0cda2a7c0c1040a184a2a5c945127e159c52345478aaa28a2137c0e704dd150e12e8bb88183184c060861086670ccc6cf42ed849a04041af42a386820dd412d82ed054601543264541817a14fe0e58706876714f42c9810515062cb45f843638a82289429f83b5076625dc4d480fd04960d8c41a87e70e0e33a405e8e8f143114fe5128b450a821d6c2c2853f135220e4508810504960d7c41a8a631b02271a2a0ce03132114fe5128b4515c90cde1b3836e80bb017419b45318b6a3cea0eac4c903a9149608a810f115d0c8e6e68e6b079e0c8c1e583fc8a470eac19286251b7e23521c7c38f0e1107660ec80b08a370914342864c896b12d475a43c7878e372a0e3c1c70e0d14561a380b68a07303476687e3181a25441fc85e3141233a468c878d1136284227cc59b100105a639c818102d1136e39b873911c912de221820918a508e626f82391451128610d82391ce91096157835e86e721941f2434382f21c1a11dc07b066a0cc402d89a88017002c4e485530c2d02163d083ce801713ac1b08343084a272c04283730d361a5459984eb06c2337c157823b00151096275836119d10ee61b3835d105a29446a282af17da192c54283d501721092005c82d111633a44e588d7055e192c2ea80bd03ca002a1c7ce1f06f50dce2758361020a0d0e70f8946810b0d0c1b087070686)))) (q (q (q (ReplayFast.packedGroup 6 0x7364a881fb120625246068f631ed20f2c7668a41079a21540acc8ed03ed05460a88941128e0564198800104b6166c2a984431b5231ac078811c82b3166c0fd840314aa21544a88a5b0e921a643428e4b000105464a3833514aa25442a9894703f60cd4201885514b6166c3a48685088636ac0788ecc82531a842ef40df87aa2944422856f05fa0e02063c72b0cf21d62060c0c701820fe4059800f051a0a24136826904c6013406f8793039607341af882d106a290455187e714c623b4163826b0a7a34840ac8d5501c2049c1b2812902a214f46908d030b9a135c50b8f6105150b1e5088d19068e075c07b87150d4a366c50441cd8182037c0e580c7016609b400782630506041450889d9068e065407b84510766282206fc0c7016609b40078283039a0394163810513b21c1c0ca8ce90a6a114406f8a08858f09b4383853504c6075c35280e5039a031c0598143051a0a24134804d06be20b441a8aa30fce298c0ac8d5501c2079c1b2812f02520544767828b86ce340c145843b07a50a2e1b38df284d704bc29c8158839b031c059800f05122844082835f01ca031c0078a1101660abc4e340f383960d0a06fc28d025e0ba444a87b504d6037a063c0c104da20e40e580f308a2115c06383670166003c14489ed143204bc29d835b105a20d4445896b0fce147c0e680de818f09b441c80c101e6115c22881cb0f2602cc144828b0e2a0e3c063428b93d20ecc50b40c7800209b441c80c11626102420980f308ae11441b381cb0aa602cc144804d0e2a13e41458023058e0ecc4b78325018e047c4ef8432876704bc29d83c905d20f8444a87b501bd0b1e216842f13ba1bac519428b89f235f44ee83b281e709b40078283032903a627c83b2818302cc0a1826d001e0a341318283032a114406086ff00f617244e58e8b09e22722060c9d31d1608ba059c26d001e098c02680c101e60a2c0bc87070e1a06a40eb82c713da256c4e987ad096e0c44221823912ee19e405986c11cea128401183150d3e151c53c8be3077e03a2163c1790e0e06a403d853f13a10a2e07980c104da003c131883916260b9c382861700f6256c26b870306221d3c3a8877281e70304136800f0512098c02680c912b625242a081d70622110c41c85530cf21e4c4ac871509f20e3c1d9854b123601ba060c0f304da003c1348263009a0a0c145854103ae1a94579819508a225244a8861d12a6134420787af0bb614dc4ac888b151e2d4445088fb0e421c7438f8d230eda008c20583e1058e10142c280c0851703cc03d86ff04da003c14482650506251c4e089c91c3e18741b089cb13a2134438a835b100220b4520859d0b1629d44768e51082e18b2079c26d001e0a2c1448263050627b44ad8a1109ae387c0ca8aef08a20ddc4e980f3027f14dc09f40f385121eb4079835b14ca064a207c4d10e2a176c29b8b5087f713440978bed0a722eda1d9c35b0c8e162452088ed105a2114528871507b22c6451f8b6f0b2e11121c7c68f1b3103ce268870305160a24026835b0082290442a888d11da0ff40cc8e510b8d024e26f8a28801f003c1fc8283071e065c007828b051217ac079826d04c60d1c25e828308aa003c1fc838f0ee21ddc3c284510ec20a2c144809300460ecc1368263068e12f4352828b051201341ad8833148221fc42b88ed0806183c30583fb13b2120c36c87431ca21a3438c845887f714dc2e483fa84af095c00043fb93ba285c0c98e51033211621d9c28b051209b413185c90766254c09f8950876709b413185c905160a241328269009a0ecc1ad88351482298c42b88ed1cd6373423183e7080a0fec4ec896d096a148c00043fb8b26232c1c443b38906285c09fc36706b620b4520888b10ae30dc1b283fc81e709b41318347097a0a0c00783f9071e1dc43c2858f0d4a0a2c1448b130e0a0dec079835b1066290443f885711da100c18886850e92183436c40f3862201bc07881171c6225d2049c3c319fa0ff2037c8a71b461bdc27084df094e1d8a007c00f012601ba06fc28d02b23aec08080f2812735e41368263068e11543c68707017a0ddc41c82890b92116c32f8685012628241d98952812709b4131834708aa1e34383845b0cbe1a140548d79017a14d41bb8839097a163c22882890126095c12f843307f6139c39980de81271cec14480010d460d6c246882d106a290444587e714c623b40f3809312a2394420f40938b2615fa037c00f04da098c1a384bd0b3e163c3528455051a0a2c1448269009a0a0c2e48a031396024c59984410caa1a1424f89c106b620cc520887f11da04fc383870d08da065c1bd806f0db21f6c72881b919b904fe2a9855f017a272470789468127114404985530abe27242788946812711f4399873b068e1c1c386819706f6024c054865f0d0a1a8c12b825f118a139c06fc6f90c8a008c2d2835a8127114421c844308ba272429b84d11d52164c4b184ef0ede2204444888b106e30dc4f7835e801f003c4e8800b1995003e1368263068e12f42c7845508a20a0c3c68d7910720ddc049872901be003c04bc01d0026006c219409386ce0a341368263141e256427885c9142d003e1a384bd0b3e1e3404984550b521ccc23e8d790f1a1c1c1a3846108b6117c31f800f027e1d6c1da8411081e025c06a413f8e661e342b98c7f0df2) (ReplayFast.packedGroup 6 0x73c4f6893b0e0e2bbc3d6888506f22644020833510aa204446483fd1492100c1e682b3092a242402486dd0666146c14c42b39ec629940fb404f83c2256c027873b0513157c383827b95de0ddc173404f944a07844ad8b0113a609ec1b3818313220cd452a8015009e0edc3b98531051205241228e98851307844ad8b0113a6060c4c8833514aa00541b3827b009e0edc3b9874f0b0a04fe5a28991066a295400a835913da24ec262861d0cbe26fc50c843909aa14dc268888909dd013e0f0895b1602274c0c18991066a29bc6798481049620cc52083cd07961ec442b8293061e1874027813f143109ee27585aa83c3009c4e9827b181e078213dc02704e722140724251804e274c650827b181e28920f0c3631449071e6e683ce83471b9c5bd835c83331a3c1ad838f1066290438c8717105223b416c87490936106a0c9c71b071d05de19a8adb10aa28ec52d84011ca239f404a41118b0a151a086ca3b05110206196824b010103d612880070219037e26481930332394479383e481372114528836707860dac139809b01be0bf40bb8725070503462eb8d32807f0fa42104015807e0054384403f807e25d43c9878512ee01ec4b140738cfa1c3201fc01515de0054384893f007e258c03d897701a2065a01fc015007e2c4c4b6403f802a1c2460781ca802b00541bb896300f625dc07a878512ea065c19f895d066a050c4b28907007e19941368e99048a0934168896d008221544088e6b0b6e0c8a01fc01506ee258c03d897701ea1e144ba8705032e050c19f895d12ca241c039896f027225b4168856d0b02110c122803f02221df41ad84330b12165c520825710ae23b44d781d282730d9c19a80410b2614dc42a883b1022228c2818e6b0af20c8a07ace1f0029034649f8963004e25b419f895d066a259448382011d66215451d8a5b10721e141908974802b034407a893f02721c1c41c896d01ca041400a8ce908b625bc05482af0cc1005641c896d020a009c4b187070a6a0054674843912de132c578413981ea0cfc3c6837a81a303d419f837b01a2008c3c683f9127e241c41c8ce912da0acc4b740d18f1a0cfc4ae866507d2078409c84af01a210441d285bb0a650346068856a81eb0cfc4ae8977069e09b43328367127e25941d489750e2a21340e383710e0a03d44b684d908a209f418284dd117a229c41b8843103203c4176835f04820174123801881eb25dc19f895d0e2a0d9c082853d01ea157445981a3051b114418241c7867e2574136807b12c624fc0e581c7107225bc146896d0a72132c6d68191020a1f1a1d4c33f12ba09b403d8963127e1e4c41c8ce9000225b4146824b03210dc649f8965120e20e4674896d018a25ba1a7c97700f6258c49f834f12da0dc44ba879319d20394707896e86e324fc4bb833f06e239cc07a437180f615044b1434f92ee01ec4b188390f2614fc4ba433f867e16fc1a78ca112e90d3e1b8834f12d90dc662c833e86030d1c38483010b7a19321a7c33f06ea35e439d8175069d0cfe4b1807b12ee1fbc587893e830b0cfc1d481850ab10d961008cd486531fac1f342b3820a0ee207ac96f120e259407a41a593da24ec20682b306e2219c1fe840308560f2c29083e706ca069209dc3291e6a04ec258c4b10969127e1b3871b0b26234a242c1810a3a0d0c192849f090913362c98519014a23cc07c885d106e13341ad41dd931225040ee898e8ba709b403c45d186ce19b43358f4b070d17361b3884514ea19d41c345a5803a1692161c63905861a0a2e3cb6d110235322d7c5d31b0116a64ac8151127d169600d80130625168e3998a8c8627011c466430d86260c3410244fd9ae6008a230c5850b42258c0b4c16906550afe230863c80030afc00042cf89fa0002029c2cf00a5167e2d780008a3b1474000432b86560002053c0a700010e561ca8000820f041c000459d902a00022c7c7bf0001040e08180008b1731ec000400d801a00022adc5e10001151e5ee80008a470b3c300451f8c2a0002193c327000104de09b800089af276c0004147828e0002066c0cd000105260a48000898b1b54000439f873e000225bcf5d00010d661ac800089431894000449f8b460002248cce3000112367128000864b0c94000446393d60002230cba10001117e42f800088b32e4400040a3859e028a0c2c2cf03091116361800088770b3c69e442f92ce000220fc8df0001105e4f18000881f156c00043d398fa00021e4c2cf1859022e04580008113022400042e585ca000216dc2db00010b7616e8000858b0b1400042c3858600021e3c2cf0d450efe34b8000811b023400042c1858200021dbc3b700010d061a0800084c30b3c13042f185e20002177c2ef00010246048800087671a7c00042f385e600021d8ca3900010eae34e800084b30964000425f84be00021a2c34500010e061d8800086870eac000423b84760d6a18dc31b09890c9e31c8c8285d71cb475b42e98b260292163c0f919010afe19e8e7685530afc00042978b2a176c2e8420585d6000208fc11f000102fe10280b9017e0a5a146c93f025e25ba145c3c316b5047e104811e803f1bcc3c7801e84d71a1434e826b0dad0a2652d82a884d70cb40004269861e0f1c2488327079d06a60d480e4839b09b433285f9192620420a8c151039a251a12dcea912a5)) (q (ReplayFast.packedGroup 6 0x217441b8a49099231e2018c125022201440328e1f0f1a065c08a801102460d541a986f10f061a941e4803100c6021c01e80a301aa130408083310076263c4c3868f0b262a9c3a4403b94de20cc43f86db0db219943428637007504064e8812b12f900f6050811506f23d144178f0c806300c408a8011024a014401dc4470dea18fc31d803b0a4606dc1c681ae806304540088065024a044470f819708fe122408082df05c202c40bd81af006200f42af846c8247112c1c58122824b019400881150de20ebc17a8f1b0f0a004c3ac8c770896048e1c88dd882231bdc3c7405184be02341a18011022a06b41cb82f1036e15dc25383bf002500463b78051024a044402880670246045412e808f078e0044326408f811e1132028c05102230ebc09186f1053a004c2da82eb06ce1dca028c2150246084c3b781e9022a01444e8897d00ca112c09582a9022204da095c24b0afe16142c98ec5139102760e08a6e80a3019410581e90426048c3b781e5089601440d5811105520c5419885c3080605542b888550a9a004c51d89f3025629bc04e405183d2048c3b781e5022a04dc198840310aa28ec028844f025629bc347898e80a30cc4201885514761bd44888051025504de1a1808d0552097c24282f10766004a092c343011a04da091c1250dea048c244821303d2082c03285c30cee0a9a095c3310806215451d8a6f131e247c4c341258ede0b2410981250092112c09186f10dea1a0c10a8353025504de12c8136825700441df816b01460c72092c76100c9048e3b786b900c904460d5819e82031ae42e140df89ae05a204ec6850d1e263c19e87590f0a1e4c024807b12f901b60f4801480cb157c579870715de012403d806509d6027417389d10e2a245c4e0837912fa319c3688015094202cc06089ab068601b2060cd730a2901b6192806d118a1cdc39c810f1666085c19540b3905a239c06f406d83d20c94462810f02fa0d540d883a104a601b204ec36100162cba03cc5db0a6e1aac49e829703f222043d981eb154622946cd8b811a460f7c259406d842e107a032c06d0aae0194579804900f6185c4e8406d80ca012403d8a0f16022722032c55f0e76012403d806500da272403c8209022e29e4284850f15f2374c5be82851da23c2c067897d0da2147c22283270586193418c834a80f3012403d80791e1625f203cc04900f6005448b89c10e2a043441d88b511f214fc68685d500f20d9c1208517060901e603d836713960a34110406d80ca072c59240658e0e1cec13d404f87b205c2024c04f142201241288b0f12b5013e0248065144a27b449d8b130aa60de41ba870712b6274c1738101002a0824584809d14520a8409280ce80930194512804f06ce26440608665032a115c50c804908860c442fb88390d0a09141ad882d10662904528888b0f62215c476856f066e39443a08749039204bc37387190b0a256c6298289002a221425581a48093013c4c88665032a115c50c80c100ca28941b389ed12762844036870700f222141178335004e010442a883b1022100c52482f9025628bc19b81e5009226fc00a81270522091412580a9064a1174292816480f3383c144895a80db02f42af8e0f12b5019639d80650f5a0392032c04f023202cc4e9807900da060c5268b451322199419a812d075601945088a55027e044400a406d823202cc03689d281670ddc2cc407986620fe4027893b00da050c0c18a4d132202cc12586650c3a04b450c8065142214dc2688a6f106629043d8885705220c3c1918b371c310196549844300c901b619e822f024620e2032c5631ce9013e0278a110aa601945128b4500da013c50881230e0d0196032807907f21cec173870680f3013c50889d300f231644c84079809e2844032806d0e0e3344512895b05061364228814b04da09f426e84bf114e1614078835d105a290403c88ed0ea9052e1b3861d0bee0c4450c82450d0a14ec097835b105a290444588ed1b4901b67858991009e2844036801502e60a24032406d80ca0a24032804f1422052c03681608297274c6688be880cb013c50889ed127605e43e281e1110a019400a810112b604ac42a810d0c1104ae49d89ed023e2904080895b14923c2c4c8833502961264201411f90ae23b452484ab03ee0f34263410199c21b1452083cd0796215c0ac406583c222140278a110f8a05e44f6893b0312082408089bf023e0cc40cc824504962644386837912b60194520835d01e20e4a032c33110ae23b40324101809e2844104818903c222143e2817913da24ec38d83c303b2040428480f1022e02941ae87f912b620b4520812b108a215c4768b6507fa28fc2b283bc8203013c50887c50e36078444289ed127613740678a19044a04040b68a3b108e0d741ad87d716c904061e18bed0a0e0a9441d8a51020207f40f68a3b10a6292423b41d9841205e42f7411f84120c941a1811f06fe033c08d808d0ab6143c0ec8043061907860278bee837b0e0400a416d802a256c42a883b02da07841e681bd0b0d05b60f483f9039e100c1ff833506620f041458991137e0de419283430a4a117c0b6821704a6019c20b88ae83c3215452488c912b600540f483f912760ce448483fd0dba0f04145868f137e0c941a1852508be085c12984171cea1114457808d0729013e0f0895b009e) (ReplayFast.packedGroup 6 0x1ec024805b004601fc07e801501360804022809d004e04ec2d981430b8a16942c2820106860c9426b82c5008e023405382ef05e20c7c12284ba814f01ec024805b0d0a3802022c057004e04ec286807f0136009c09d8057014e01ec024802312221cd407e8015068604e4192814307f2137c067808d0ab606d439e88d90446032c0698045048a02ac217839b078220c2055c3b1095a162c2d240a7840201ec024809d00b5026e03d804900b60a0c013813b0286026a03fc07b0092016c14180270276050c03f809b80920fe40cb837b0b4d01fe03d80491a22016a02bc0270276154c03d804900b60cd407887071a1e065a015c0270276110c03f802b0b0a01ec024805b066a27a414180270276050c1b384d9107202bc252805708a21eb41228a1704fa394c1008eb31db614ec07386850a46214c42a885b07ee199c44588251152309c16c886f0c3101fe015807b0092016c14180270276050c1fc8505180100ae013813b1c2e01ec024805b00fe03c4013813b0286137c4db883900560d943d6407f804e12e409d403b804e00a409d402b87660efc2d2402980f602ac024400984be029a003c35501bd0016136871b06b620b44198a4114a222cc3d888ed0ade0cdc1498295017610dc00286c70e81001643483670c9e194c374862b08a6144c59b87a0800704ec004807b0092009c001885310aa216c4228a3b148a22a47b181a114de13241ad81d5002a09243f6879d0f5200c440480070ade00140e2809b091e09c4107802900a21e143838ce90a6a16342798ca30c9203442454029827601ec0248187007616e40154005800604ec42a8a3b034229bc7b1801500f601240118005005100ae01d8479142d001603d8049030e0012014c0270051001e03d80490276009c1e083c30046001c014c0510f0a0ebc72a8128800f01ec024801102960016587803a800704ec0048a2707860f2c1e680031476075418783ce80070f0403d804900461cd409d833114aa005400187851bc60ebc0a58ed505d6031c00885a480070cc409d800908060f2c1e6830f079e075452088ed096220cc414883514c620b44648a55080a0f9c3e0815500f6009c0288003000a093c12587a100760bdc29a8f0a800b0f2c1e6830f079e07544198829106a298c1988a55080610141f387c102aa206c5a48005021601fc01584f709ea183c26981d30d1200a433986d8800b0f9c40d8b4902b211ac23882bc80070f2c1e683cf0fba21941988a5511460d9c0138003000e09240ac822d056a08c419b8135189214dc53a84ef000a348c21e415985aa0b4c348846a82ab0d9c2c8848f0c1a1a2436c86730ce219bc0148823104e29d452084ec801301ec024815510aa289c1e18009004505560138949085210b451d8a4514de25fc1bc8f0b199614d465689e880130cc452a8015004e2524008847308de00245138a49061e100c1e0820f0f82206c15e814b13d2164c347874915fe00a20a5c7350f0a0ebc274404b8096013419b4005801200142b4872707e610542c884f282830f0c1b5413f8686005209dc07b02762b4c072413b924e276409d813f130e05044a8807b009205640c38a0f02960054250816302aa008a0b1c33505f22ebc42a8685147608ea0a0c13f130e0cd409d807b00922764493820102ee3acc50784830282215442d8729075612dc76d80fd0fe622a43ab8023049a091c38385850a6a13cc5154159827e261c09d807b009227644938e1f090607fc011814b002a12840aac51d064a23520a5c161021a21520a0c0490906389a09dc07b009204ec2418141130e1fbc5a58950828333c403d813b09063acc70f8950827704ec51d813f14de261a09dc13f130e2764493885514de299409d413f80f601243f78b0f12a104e615483ee826f0d9c38d8b6c825715541c383d519ad049e0db8014824b373c28784df019e0b8c034836c82471a3c5c54119802a0e040d8400b80160462088c7150201039e22184d9068e17dc188825704be0ecc1df80cf0866025c70b805701ce15d4546410184960e3a06ac5b5002902d62d98014814709d41ae409986821072043c4470b81020e507898f142e2564082824b11ae37f41af4067825e2822028c9590d1e0cc44a489030062215446483fd080606fc02888f3106e20ac0d084c903161f0c03385b1061e0f3c17f83070052130c36c406780a223cc41b81a11292240c264818b10f61ff447687b310560cc4018885507fa100c0df88c90d1e13ac0338207079e168460682ff034613d416b849705f5019e02888f3106e06844a489030992062c40e882b066200c442a840311921a3c04c8e67016a0b6416b82490ce62ec415e40518d1e01ec02487490b2600fe0cb80e4806328ec04140218d1e164c3598748802300440328197039e1c1a008c35506a600442188433006223140108bf9115500c60328215074e0ddc3c6803e80431bdc1a98355002200f40188020807b10c446a8f151b9d00c64288427086210cc0a1813915de157c45f852f02be11a2010c01106a60d540328187119d00460288011022a0d5403281251c3e065c3c68111006200f40808065007a065c01086f5007629bc4168a5100d201943ba81630e0a059409381df028214a412083dc807b019c1bc816280770cc44c789870d1e164c48f87490afe080c0f888f30492))) (q (q (ReplayFast.packedGroup 6 0x2cc528805b048a02a421c824b0c9a147c34283470b261f4447687b30196272c2718550819713442d640bd80b6091405484390c9a1a1400589d10e1a14d405e85930fa2303c47689470f66153461e84ee80b7002c4e8805b0e1a02f4607811280b7016c04d837a80b70d6c52088ed105a002c4e8809b12fa387c09b888501962dfc631811100be1a144d5865f0c9a04fc12b823301ea016a09bc35b148223b441a8a63001627441a385930fa214643a1857f0d0a26ac38986e70cbe193421c8257046613bc1aa85370df213944e5411395de251a065c4eb06c222146c589d08137026c00589d0813704e404d81370d562c3c4a3810502260d9c38a8c6316fe16142d086850d1e190c31e81490dda1bcc30184411666032c1ae8a9f0b0504e65878309128d04de139800b13a22c3c09acc0f128d044e2e7800b13a21a3c1228b0f128e0414089409b8016274435d8b0f128e041404d82450b9e044e0918ba3148223b43e8827281370d1c2a1864d0152128c08984570a92172413b867704f2231433c84e5166602bc04d852a822710e45878947020a272c01d8af08093012418d80aa81eb044c07a88c482530624171412583120a0200ac1ad0029047e0d98014823706c400a411784a6005208ac20d0029022e0458014811b023400a4113822a0052087c11b0029040e10c801481fb0e9c00a40f9876a005207ac10f0029037e08980148123024400a40dd8b8a005206dc1810029034e0bd801481a3066c00a40cb82fe0052063c17d002903063b082ac81771d841ed40af8ec21b02024c77b009102ae3bf8048814f0fb4024409d87d6012204dc5f30091023e1f4804880ff1e24024407b8f1a0122032c7330091018e39a804880bf1c84060405b86aa118202bc109058d014e343805e802f152400b40518e461742026c7230b99011e33282cc808b1c0c1fd403f86ce13c201ec3530b3900ee29c84ca806308f411f402b8a6e0342014c6fb04cd009e12b82be80431c04545401f8df60c12008c73914ad003e1a9858e8013061c032400782762722001c007161e000c00a80070abe0024007890b12fe047c520835d1ec60d6c07889d50275003e01d8003002a0024003833502c216c442a86851d9a03c40848d3502750026003855f0076000c00a81fb0052263c19a8a550276110c00f82d10c76091455580f1024a246c2878237151a129c1714003801e001c013818f00920fe400184eb0aae045c78580110a3a0c9400480cf00790046013818f0092001c00780110006045c2ab87350042215451383c11c3e007c5b58da9094a368c2d1806f00a6069c7534021800e000c08b8a3b14b6008400380030aae3c2c0148a6f131d0086347804d0e91000e00780290076001c013818f009204ec01f8045004225fc4c78003121600c441d40218276008449b802a808b004439a83430a3a0c9409c86bf0ede097c04681151e5606b40db80b10302018c04782e0807f2c3c00340039216000a007c00f00462ec40148007008a003c01183c319e5003e0078022806b173c31f402d91e620dc01a835a801f062401d8007001e011c01f813b0aae045c785890b005a23cc58c804d8b0a12e201fc593007e146405285d9009a089c473810b01f204dc3cc40478052001c022cb0f131d003e1e18027031e012419a8ceb10a6215442c8a51147621fc0e8856f04c6003c0eb86a50dae1a1411d403f86ce05045c385188077009c0c7803f0091001e013818f009200fc013802912b2001c01d8bb1004500ee01d813b004e0fe40c78049005216a439a8045148e18cc21f84fb0a021c3431f825506f5011601d813b07f23a2c0138029007604ec1fc85a9161208d40138029007604ec1fc85a90626033c1aa87b70aa60572003c03b0276009c014895907f205442d4804506fa0d0c192854b000e0c4c0a38008808b009c01489591292240c011871b008a011c47388f3108a217441b81bb061e09a468f835d06b60f9c75882471036036c06e83870b9a0aea023c02700522564011871b007607cc09d4045804e00a401d813b07f216a44a085cf0292124461484df0b66385a016c02710ba20dc134835d06b61f64402802d01e900ee013802912b20fe40a88949120601442c9803b008a008c28c871b0bb2029447388f3021603e4422885d0f3206ec187822904560e0c1c3849f078a0ca43fd4045804e0fe40148051007625042e789590b26063c02485a91292240c1b38343008a0f041f8844b0206022c17986850e92239c4798a51106e0dac264835d06b6089c0858798808b009c1fc818f009200a42d48051064a0d0c01d89410b9e05245d388cd08c630a464386f5177100ee013802912b20fe4028818f009216a44a48903066a010442a8ceb08060f040df84cd128a0d0c1928ba7119a111c12f8463029218fc1fa8c288053009c0c780490e521e14014813b0076240c4a481a9008a000c41d8a511476214c0ea830f1492071a022c4b7091a008c2fa80148077009c0c78187009100ae00189d714dd009e01d802b008a009c221813a808b016c023804500ae009c09d80fd014a161415b405b808e015c013813b002a082415b4047808a015c013813b008e2c642c2850f0a6a01fc100807b0092016c4298857026e1f94697817680ff01ec0248eb300b5011e03d804900b623cc42e8eb2808b) (ReplayFast.packedGroup 6 0x23541aa806d00220ae207bc3470c9a0d3431d40f584c20da2079c4630025033e223825f0c8501fe13282470525001e1a2814d000d01c619e807f01f239540384061837a1ce406d8061019e0052077c14505c1010e096833d01f239543ad80d5012e007402140e78766195205bc4410c85015e02b80b6814f040c08a814d014d015e1a38056816f0d1c22b86bd0c9900f601e80c90009016e1d983bf1a85010e1a3865a807b001423a800501ce001405b89590e2a010c3428c591282040406b83b3077e008c61487390079010e05b89590c9a0914784865f089219340218245000a03cc05b89591292240c12b88cd10722c4c27c80e90e0a104c20480df0046016c20b40b7800a02dc073c07b107102de07383110d0a03d438a874111ce02dc41c80ef004502de1a380b681eb001462c834700ae087a077c005068e03bc589841308120b2c33f83551e12121c1228b9281df0f1c29184490152091409180f1097103b66be8a1681cf001462c80e6807b03b462c8347074a00f432d84330022025a076c44f04be02a206bc347147e02dc473400580060012058c0fd01b6047a04ec1bd022a040c207814d01620aa404e82ee819f022c0a640cb941e03244ac40718eb603540384007837a001c20740bd81a6047a05cc0cf0acd02be154831c814f02c41548398810b0ac415a8084814b16bc50b40578cee015c07b8319015d02760688398813706f41e0808f0042101c011808b147e0c2c479816f106e30fc00a409386ee0dd44a0403f822a00fa044c07b1c05021e21c80ca8017002c684812680e33b544d6406f8e3628ec4238a5b06ba0e143a380f102de06342c2811880c72bcc4a0404180c60102034c091023d018609f8015073a12a4046864505c100de0458127002a036c06382e107a600dc160847a800f034c00340578cf619e433b400f86a6003a022c0db0016047c0a682e5073100be082802e8083023c055403f820602c201bc089094e12743ea82f2804b04bc19b88410fce20ec5228a3b158e0d7c0ab8245004a02e45888061141e1eec2688bc509260d42016c10509a204bc0228c37007e225459b8837108610f41af836f10c20c0c40382868043029c04e80b08017022c08f4007823e0b741cc4005806e1614002800700422c4c02b800b13a20104016891b0a16369c27084df062202a4043868500de19e43a484bd11e60a6c41b8a6f12f900b600280070042015c0164037800a001c01080570082143c016c0370151008601680690082001400380570a1e142c26f8b330042037202bc0050886001a016c005000e00b422180690082002c4e88005000e143c28585851cbe015a016c069000a00b4003406980d201040028007004202d40494069800a001c01b80690c622c42034c005000e3b440108005000e00dc06f810f118a18cc31f405b816a2be202bc4e1088a0b3a026c46908ca01c416f40498e2e1b9c1b383ad081621a442784530a762fb42e583e2801f04fc160800f01b60e82020c0050aa6001a010c005000e154c30b8443004201045b58b11006e143c2858573094e04a2020c005000e154c30b89d10042166c2218da701e200dc08e86428043001400384430aa608e4010846504fa12fc252821b006e2ccc318863e8043001400382390886154c1088b330c622c4401b850f043a1c1a002c09b12fa016c00589d10092001407288850d56189c33289c1122e010445a8020809301244e585490136001400589d10de6189c4be805b0cca270448b85d301650126754800b13a204d402487b3114a22044598a510a6e002c4e88593000a189c04d897d00b619941b38917028609b41208a310ca204cc28b854e8093016c288827d0a6e134400589d10b26001431986f50de6189c1b3893d1c6e2fd4065894701e210e4577855f08d201a40af88c501de031c53f89aa800b026c4be805b0cca001421d8532800b002c05e89ab0146016c04d897d13a203b42b0804904da1c6c33283671382245c0598c6714a221144598a3517760f5c02b88c501ae001412682471d621e7c026405794a228d41eb8367177622cc422826d0e36089411b863d0d0a1d04479883706b60d74264824d00ae3ac4026cccf070e01344054049813625f40768561091202f44d589d10e36028c02d83671382245c19d8d73016601940248a51108a1be44428a350482133c27184e7086a164c1eb85e9139608942ec80a500ae18a4098824d025503b605e89d11356026c4be805b0cca147c043863d01ae0914002c9c1122e001205ec05b013625f427580f50212044c1aa811713a21684008851f017a18ec39b82c508721be426780ed09ea0e8c44083c11ded045e1b084b68227028c02d809b010e231439c86450582095c121831707462c5413f40f5814604fc07a80870e72036c32283a10582231207ac13f06aa031c1cf8011017b147c5e18b328147097c5dc40878a3e009c04388c480db031c1cf405b81ea039407a805b048a02a421c809b12fa092c326851f0d0a002c4e8888516fe23cc47688370f6602f44e584d100da251c29c8bc480db026c4be8917138202cc551884514a20d740518f6301e226ac0368117027e036c08d40bd8016274402d82450c9a03d44428715017a1c1404d897d122e27040598aa30496147c1a3836709c61aa207ac00b13a2026c4be89c1122e)) (q (ReplayFast.packedGroup 6 0x166c005827d19d212940f7807a8017316426c400795e6001c2a0400980f61c22003c00306ce002403d87071c0633a429a85530cfa009c0038959142e283c332826d007604bc2688105066e06445e28ac7107e091421c8059051e21fc23340078006002403d87070aa633a470180270cca001c1968532800f000c004807b0e0e154c6748e03004e199429a8367000e079400580230e3600342c98ec70b8e146417486590bb20bdc474890312a6239c47788f102160f5c1238eb10bae134442285e910fe22a4061879f0d5a0144095400d80062544033826d066e20ec4208a3b0fce056c1ad828f0019002e00d81db0081001e00181bd001201ec383855319d2380c01387090a6a001c1e0808f0042026c011808b0d0a033c32c85850015001e00181bd06ce0fe4211831f081e001c0dc80230e3609b43328053001a164c76385c70a320ba432c85d905ee240c4a988f311e2042c1ea8247103222a43d480bf00561924205400d80061994029826d12a2249c4ec8067066e20ec41f8a3b14b61ec473082ed1cfa025403f87a08013000c004800d126e27a44ac802502ea01cc50b800f018a283a012c00306ea07344c7400d80060024006827d001e000c38a86ab0d1e1d044738aa31b3600464a98c0f1411003e221855309b23d54026823500d611f423f80dd017100360018ce902ea104c1ba8409001a011c5bb8940801b1524221832f094a067426c80dd016a043c06f8023012e0b2c219400980060024007893713d22564507800d002a031450b400d8006003c4ac8009141e27a449b80c5142e33a40ba854906ea102400684fd131d003e0078003002a00fc00481bd004a009c0168023013a006c15483bf01b6034422c80bb02d60042013c1dd130d00960018115081e06f41ba85cf05460334342826300aa0814068801b004628fc4738a51194d0056674841902e9003e00780150782000c38a8170802b003c0168023050600d4006c003001206f4006827d000e005462182e118b61bd40518644802b00240de8015020e00940798121082e031c0344025804a1ce41374015806e046c09380c701b6023406c802700ea1512006c009037a167c01c800d002a00cc296857105c203041b68463014201d2006c1bd07320b042cf80310a5a0034297403981d6034c06d80c10a5900360de8039020e003404b80c1012202f2006c1bd008a15f42bd800d073900e608d8127018e0234219403580061c5400481bd0a923b9c003804f0045001e0de840f000e034c00a8399027a0b6c0f1857101dd003e0018009001e261c4a0810505d2008c29e8715037a07742ae8ce902ea152455184091a1a167c2ea852d01d600c400a803381c61b2409080a1088e00cc23182df08d900560de801500c202441704031823e046c046829e801f000c38a81bd06ea173c15180310d9a1a141e0814d00fa008c03788f88013110c2a9800909b2003c02640098006110c13e832f094a037405a810f01be0024013843280630dd404c402d9ae6000a012c0db01fa02c401c811a803703f405340118206045401f814d081e02ba007c5cf076602da004c6ed0dea18c415c4003800a000c3c987070a6a000401e8ca101ca00241a3804319d23034008859506ae3b3417b868510761f8c025825b03ea027c00b824b065a149c07080fb106a20cc3fb8a6310521b840f384f71a06020416a81c3001d005e70789888023000c3c980011942010c674803d01ca00244a88a09130e092c1e8400380060012007c43d010a0dca001c003007a2bcc60683470a82003c2ca801100362564707853d182e285c2678016802300442a08af31c06009403d400f802200d4044800e80231504001803d15e630341a38011001e165400d89590a7a00bc07b8a1700b6138c00b401b8a82165401e8af3181a226c03d87070a6a0e22007c541000600f45798c0d13b2249c5078951130e04341ae87e31482178c4768a09173201ec6744003800a2bcc2a08005003601ec7018ce9001e000c0168959131e285c082824b084900b60028593181e018c125857e8007001403d8e03007a000c4ec8a0f12a2261c504868f14de092c1968101105a20cc2bf81930dce1c64528888b1052165c5f68a3305aa0bfc024400f800a006c03d8ce9068e039c05181bd001e008c016803112b2285c082803b055e2bc41af8439048a02a2018c5930a32176460788ed048a254c3d98087015100b60738347014600140de800f004601ec7018707007a283c01682450d7a0d6c22d8a410cbe23b4056402d81ce01ec6748e030e121c1c01e8347015219340a4845b0d0a239432d84550136019401880aa803700f400d8035004a015c016895902222502016cc0f1e62020a012c035000a0dd40ba802506922562012c00506ea1c3429a828306ce0d1c0828c0f142e23dc017803b055e009457883df0b220d7c1138153005900d6002803d141e04447848987048a0dd4054830108b61c3200dc005068e039c05181bd01ae003c011801100ae006c4ac89491206250402f80b28037041417480ec80230d1c1ba80350682173c155400f868e003c1aa8353086210cc074400f868e003c03680110035003e1a3800f0e6e1ce40138097086203a601a865a801f003c35f40d7868e028c073803d13b2249c50781090046035c28d80e8821300f41a384db001e) (q (ReplayFast.packedGroup 4 0x24650800d04960cb43328019000e32843c98001067a03e4038875b1caa3b540c280d50026036400e80f4801b0034003879319d2005c049400f80060034003879319d209f4580800b00021aac007801104960cb43328015003330346ff8002802b000c003879316021994000824b001a0cf407c87590eb6395476a826b01aa30a446481050c6900460018941121625fc0628988801f3284003400d8006001c3c98ce904fa2c04005800112a2019c650898704da19941208acd0bf1001e2a08003000e00340a1837702ea0024007893713d2032c03c8a16801f000c1bb80090d5605d406487151732239c4798aa3106e366c7b18a08801b000c003800d12b2003c50780ff0b2a14f409281f513d200441ba898f005e09b43328a1719d2152400a807b0812104c03b80250b3e36cc42088bb102e20d41208a350052017417683df00310046003800d12b2003c50780ff0b2a07d40ba80a50011003e0018007001a25640fa89e9126e110c2a9800b08a209f45898ce909ba0cbc252837500f616140788701131e1aac136801f0cca36bc45e88bb07be0f8442188191b6609040b3805d029e0f3c7588294801b001c0068c0d00360044007807b0e0e14d47548ecd12a21f8c033809e80370034606859b19d213fc03d400f9d520eec4a8400d8006) (ReplayFast.packedGroup 0 0xa001c3c980e50006001c3c98ce904fa0004580800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h27 h28 h30 h50 h56 h58 h64 h90 h100 h114 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u114 (R u100 Z2687 100) 114) 124)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z4128,Z777,Z777⟩,(R (R Z1631 u28 28) u64 64),Z2437⟩,⟨⟨Z267,Z3707,Z267,Z267⟩,(R Z969 u91 91),(R u101 Z1895 101),(R u101 Z2742 101)⟩,⟨⟨(R u26 Z454 26),Z3886,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1145 7),Z2152,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z635,Z3986,Z635,Z635⟩,(R (R Z1468 u25 25) u30 30),(R u101 Z2322 101),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z806,Z4160,Z806,Z806⟩,Z1655,Z2484⟩,⟨⟨(R u71 Z320 71),Z3758,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1010,(R u101 Z1936 101),Z2799⟩,⟨⟨(R Z490 u90 90),Z3918,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1184,Z2196,(R u57 Z3118 57)⟩,⟨⟨Z684,Z4009,Z684,Z684⟩,Z1498,Z2348,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z856 65),(R u114 (R u100 Z1750 100) 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u7 Z343 7),Z3820,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,Z2011,(R Z2856 u120 120)⟩,⟨⟨(R Z545 u91 91),Z3940,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1219,(R u100 Z2251 100),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z714 7),Z4065,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1553,Z2371,Z3373⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3632,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z911 u90 90),(R u100 Z1853 100),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z410 u25 25),Z3866,(R Z410 u25 25),(R Z410 u25 25)⟩,Z1107,(R u121 Z2100 121),(R u57 Z2920 57)⟩,⟨⟨Z588,Z3964,Z588,Z588⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2276,Z3211⟩,⟨⟨(R u71 Z751 71),Z4089,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u27 Z1572 27),Z2394,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z782,Z4132,Z782,Z782⟩,Z1639,Z2444⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,Z974,(R u101 Z1901 101),(R u56 Z2757 56)⟩,⟨⟨(R u26 Z459 26),Z3898,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1158 71),(R Z2166 u122 122),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z652,Z3991,Z652,Z652⟩,(R Z1473 u25 25),Z2332,Z3294⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z328 71),Z3762,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1021 u116 116),(R u101 Z1940 101),(R u56 Z2808 56)⟩,⟨⟨(R u27 Z496 27),Z3922,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1193,Z2214,(R u121 Z3132 121)⟩,⟨⟨Z689,Z4016,Z689,Z689⟩,Z1530,Z2354,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u26 Z869 26),(R u114 Z1755 114),Z2607⟩,⟨⟨(R u71 Z362 71),Z3827,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1064,(R Z2033 u36 36),(R u56 Z2865 56)⟩,⟨⟨Z550,Z3946,Z550,Z550⟩,(R Z1230 u120 120),(R u124 (R u100 Z2257 100) 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4070,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1557,Z2375,Z3384⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3645,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u27 Z922 27),(R (R u100 Z1868 100) u116 116),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1121,Z2112,(R u57 Z2926 57)⟩,⟨⟨Z596,Z3969,Z596,Z596⟩,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R u37 Z2290 37),(R Z3233 u64 64)⟩,⟨⟨Z761,Z4099,Z761,Z761⟩,Z1583,Z2408,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z790,Z4139,Z790,Z790⟩,Z1644,(R Z2456 u64 64)⟩,⟨⟨Z293,Z3721,Z293,Z293⟩,(R Z991 u28 28),(R u37 Z1908 37),(R u56 Z2769 56)⟩,⟨⟨Z470,Z3902,Z470,Z470⟩,(R u71 Z1167 71),Z2170,(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨⟨Z667,Z3998,Z667,Z667⟩,Z1485,Z2340,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z830 1),(R u101 (R u65 Z1692 65) 101),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3774,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1027,(R u37 (R u7 Z1962 7) 37),Z2821⟩,⟨⟨(R u27 Z509 27),Z3926,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u56 Z1197 56),(R Z2221 u123 123),(R u121 Z3142 121)⟩,⟨⟨Z701,Z4054,Z701,Z701⟩,Z1540,Z2361,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z887 u50 50),Z1765,Z2618⟩,⟨⟨(R u71 Z368 71),Z3832,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1089,(R u57 Z2067 57),(R u56 Z2875 56)⟩,⟨⟨Z557,Z3951,Z557,Z557⟩,(R Z1234 u120 120),(R u124 Z2261 124),Z3199⟩,⟨⟨(R u71 Z736 71),Z4077,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1562,Z2379,Z3390⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3663,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u27 Z935 27),(R u37 Z1876 37),(R u37 Z2714 37)⟩,⟨⟨Z440,Z3878,Z440,Z440⟩,Z1127,(R Z2140 u58 58),(R u121 Z2941 121)⟩,⟨⟨Z602,Z3973,Z602,Z602⟩,(R (R u27 Z1366 27) u28 28),(R u101 Z2304 101),Z3239⟩,⟨⟨Z768,Z4114,Z768,Z768⟩,Z1595,Z2418,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z798,Z4146,Z798,Z798⟩,Z1651,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z305 7),Z3752,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z996 u28 28),(R u37 Z1913 37),Z2788⟩,⟨⟨Z481,Z3910,Z481,Z481⟩,(R u71 Z1174 71),Z2191,(R u57 Z3111 57)⟩,⟨⟨(R Z678 u30 30),Z4004,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1494,Z2344,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z847 65),Z1712,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z339 7),Z3789,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1988 71) 101),Z2847⟩,⟨⟨Z523,Z3936,Z523,Z523⟩,(R u56 Z1202 56),Z2227,(R u121 Z3150 121)⟩,⟨⟨Z705,Z4058,Z705,Z705⟩,(R Z1547 u90 90),Z2367,Z3351⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,Z902,Z1817,Z2639⟩,⟨⟨(R u1 Z389 1),Z3840,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1102 u30 30),(R u57 Z2083 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z570 u28 28),Z3958,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),(R u124 (R u100 Z2266 100) 124),(R Z3206 u122 122)⟩,⟨⟨(R u71 Z745 71),Z4085,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u27 Z1566 27),Z2385,Z3415⟩⟩,⟨⟨⟨Z261,Z3670,Z261,Z261⟩,Z950,(R u101 Z1889 101),(R u101 Z2729 101)⟩,⟨⟨(R u26 Z450 26),Z3882,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u7 Z1135 7),Z2145,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z625 u5 5),Z3980,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u124 Z1440 124),(R u101 Z2313 101),Z3247⟩,⟨⟨Z773,Z4118,Z773,Z773⟩,Z1606,Z2427,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,Z4129,Z778,Z778⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2439⟩,⟨⟨(R Z269 u5 5),Z3708,(R Z269 u5 5),(R Z269 u5 5)⟩,Z970,(R u101 Z1896 101),Z2748⟩,⟨⟨Z455,Z3895,Z455,Z455⟩,(R u7 Z1146 7),Z2154,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z637,Z3988,Z637,Z637⟩,(R (R Z1469 u25 25) u30 30),Z2325,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,Z4161,Z809,Z809⟩,Z1656,Z2485⟩,⟨⟨(R u71 Z321 71),Z3759,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1018 u116 116),(R u101 Z1937 101),(R Z2803 u120 120)⟩,⟨⟨(R Z491 u90 90),Z3919,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1187,Z2197,(R u57 Z3123 57)⟩,⟨⟨Z685,Z4010,Z685,Z685⟩,Z1499,Z2349,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,Z859,(R u114 (R u100 Z1752 100) 114),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R u7 Z344 7),Z3821,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,(R u56 Z2025 56),(R Z2857 u120 120)⟩,⟨⟨Z546,Z3941,Z546,Z546⟩,Z1220,(R u124 Z2252 124),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z716 7),Z4066,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u27 Z1554 27),Z2372,Z3375⟩⟩,⟨⟨⟨Z178,Z3633,Z178,Z178⟩,Z917,(R u100 Z1859 100),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1109,(R u121 Z2102 121),(R u57 Z2921 57)⟩,⟨⟨Z593,Z3965,Z593,Z593⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u37 Z2278 37),Z3225⟩,⟨⟨Z754,Z4090,Z754,Z754⟩,Z1577,Z2401,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3503,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z785,Z4133,Z785,Z785⟩,Z1641,Z2448⟩,⟨⟨Z287,Z3716,Z287,Z287⟩,Z977,(R u101 (R Z1904 u69 69) 101),Z2762⟩,⟨⟨(R u26 Z460 26),Z3899,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u71 Z1161 71),(R Z2167 u122 122),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z654,Z3992,Z654,Z654⟩,Z1474,Z2335,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z821 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z330 71),Z3763,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u116 116),(R u101 Z1941 101),(R u56 Z2811 56)⟩,⟨⟨(R u27 Z499 27),Z3923,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1194,(R Z2217 u123 123),(R u121 Z3136 121)⟩,⟨⟨Z694,Z4050,Z694,Z694⟩,Z1534,Z2356,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u26 Z875 26),Z1756,Z2610⟩,⟨⟨(R u71 Z365 71),Z3828,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1067,(R u100 Z2048 100),(R u56 Z2866 56)⟩,⟨⟨Z551,Z3947,Z551,Z551⟩,(R Z1231 u120 120),(R u100 Z2258 100),Z3186⟩,⟨⟨(R u7 Z723 7),Z4071,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u27 Z1558 27),Z2376,Z3385⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3649,(R u100 Z183 100),(R u100 Z183 100)⟩,Z924,(R (R u100 Z1869 100) u116 116),(R u37 Z2706 37)⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1123,Z2117,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨Z597,Z3970,Z597,Z597⟩,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R u37 Z2291 37),(R Z3234 u64 64)⟩,⟨⟨Z762,Z4100,Z762,Z762⟩,Z1588,Z2409,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,Z4140,Z795,Z795⟩,Z1645,(R Z2458 u64 64)⟩,⟨⟨(R Z295 u69 69),Z3722,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z992 u28 28),(R u37 Z1910 37),Z2773⟩,⟨⟨Z473,Z3907,Z473,Z473⟩,(R u71 Z1169 71),Z2179,Z3105⟩,⟨⟨(R Z673 u30 30),Z4001,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1487,Z2341,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,Z1028,(R u37 (R u7 Z1971 7) 37),Z2832⟩,⟨⟨(R u27 Z512 27),Z3929,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1199,(R Z2222 u123 123),(R u121 Z3143 121)⟩,⟨⟨Z702,Z4055,Z702,Z702⟩,Z1541,Z2362,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z891,(R Z1787 u36 36),Z2619⟩,⟨⟨(R u71 Z369 71),Z3833,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1097 u30 30),(R u57 Z2070 57),(R u56 Z2878 56)⟩,⟨⟨Z559,Z3952,Z559,Z559⟩,(R u121 Z1279 121),(R u124 (R u100 Z2263 100) 124),Z3200⟩,⟨⟨(R u71 Z739 71),Z4078,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1563,Z2381,Z3397⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3665,(R u100 Z187 100),(R u100 Z187 100)⟩,Z940,(R u37 Z1883 37),(R u37 Z2716 37)⟩,⟨⟨(R u26 Z443 26),Z3879,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1128,(R Z2141 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z605,Z3975,Z605,Z605⟩,Z1437,(R u101 Z2307 101),Z3240⟩,⟨⟨Z770,Z4115,Z770,Z770⟩,(R Z1600 u91 91),Z2420,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z799,Z4148,Z799,Z799⟩,Z1652,Z2475⟩,⟨⟨(R u7 Z314 7),Z3754,(R u7 Z314 7),(R u7 Z314 7)⟩,Z998,(R u37 Z1914 37),(R u114 Z2796 114)⟩,⟨⟨Z484,Z3912,Z484,Z484⟩,(R u71 Z1175 71),Z2193,(R u57 Z3112 57)⟩,⟨⟨Z680,Z4006,Z680,Z680⟩,Z1495,Z2345,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),Z1730,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨(R u7 Z340 7),Z3791,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨(R Z540 u91 91),Z3937,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1209,Z2230,Z3158⟩,⟨⟨(R u7 Z707 7),Z4060,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1548 u90 90),Z2368,Z3352⟩⟩,⟨⟨⟨Z155,Z3618,Z155,Z155⟩,(R u114 Z903 114),(R u100 Z1846 100),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z392 1),Z3841,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1103,Z2086,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z571 u28 28),Z3959,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u100 Z2267 100),(R Z3207 u122 122)⟩,⟨⟨(R u71 Z746 71),Z4086,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,Z2388,Z3424⟩⟩,⟨⟨⟨Z263,Z3691,Z263,Z263⟩,(R Z964 u91 91),(R u101 Z1890 101),(R u101 Z2732 101)⟩,⟨⟨Z451,Z3883,Z451,Z451⟩,(R u7 Z1137 7),Z2147,(R u57 Z3010 57)⟩,⟨⟨Z628,Z3983,Z628,Z628⟩,(R (R Z1441 u90 90) u91 91),(R u101 Z2316 101),(R Z3258 u123 123)⟩,⟨⟨Z774,Z4119,Z774,Z774⟩,Z1614,Z2430,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z779,Z4130,Z779,Z779⟩,Z1637,Z2440⟩,⟨⟨(R Z270 u5 5),Z3710,(R Z270 u5 5),(R Z270 u5 5)⟩,Z971,(R u101 Z1898 101),Z2753⟩,⟨⟨(R u26 Z456 26),Z3896,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u7 Z1148 7),Z2156,(R u124 Z3097 124)⟩,⟨⟨Z644,Z3989,Z644,Z644⟩,(R (R Z1470 u25 25) u30 30),Z2329,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z4167,Z811,Z811⟩,Z1658,Z2486⟩,⟨⟨(R u71 Z322 71),Z3760,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1019 u116 116),(R u101 Z1938 101),Z2806⟩,⟨⟨(R Z492 u90 90),Z3920,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u56 Z1189 56),Z2198,(R u57 Z3124 57)⟩,⟨⟨Z686,Z4012,Z686,Z686⟩,Z1528,Z2351,Z3324⟩⟩,⟨⟨⟨Z87,Z3589,Z87,Z87⟩,Z864,(R u100 Z1753 100),Z2594⟩,⟨⟨Z360,Z3823,Z360,Z360⟩,Z1058,Z2026,(R u56 Z2860 56)⟩,⟨⟨Z547,Z3944,Z547,Z547⟩,Z1222,(R u100 Z2254 100),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u7 Z719 7),Z4068,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1555,Z2373,Z3380⟩⟩,⟨⟨⟨Z179,Z3635,Z179,Z179⟩,(R u27 Z919 27),(R (R u100 Z1865 100) u116 116),(R u56 Z2654 56)⟩,⟨⟨(R u65 Z418 65),Z3870,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1112,(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨Z594,Z3966,Z594,Z594⟩,(R u27 Z1358 27),(R u37 Z2285 37),Z3231⟩,⟨⟨Z758,Z4093,Z758,Z758⟩,Z1581,Z2404,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,Z4135,Z787,Z787⟩,Z1642,Z2450⟩,⟨⟨Z290,Z3718,Z290,Z290⟩,Z980,Z1905,(R u56 Z2767 56)⟩,⟨⟨Z462,Z3900,Z462,Z462⟩,(R u71 Z1163 71),(R Z2168 u122 122),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z659,Z3994,Z659,Z659⟩,Z1479,Z2336,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),(R Z2511 u50 50)⟩,⟨⟨(R u71 Z331 71),Z3764,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,Z1957,(R u56 Z2813 56)⟩,⟨⟨Z500,Z3924,Z500,Z500⟩,(R u56 Z1195 56),(R Z2219 u123 123),(R u121 Z3137 121)⟩,⟨⟨Z699,Z4051,Z699,Z699⟩,Z1535,Z2358,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u26 Z878 26),(R u114 Z1757 114),Z2615⟩,⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R Z2061 u120 120),(R u56 Z2869 56)⟩,⟨⟨Z553,Z3949,Z553,Z553⟩,(R Z1232 u120 120),(R u124 Z2259 124),Z3192⟩,⟨⟨(R u7 Z725 7),Z4072,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1559 27),Z2377,Z3386⟩⟩,⟨⟨⟨Z184,Z3651,Z184,Z184⟩,(R u27 Z926 27),(R (R u100 Z1870 100) u116 116),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z431 65),Z3876,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1124,Z2124,(R u121 Z2939 121)⟩,⟨⟨Z598,Z3971,Z598,Z598⟩,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R u37 Z2294 37),(R Z3235 u64 64)⟩,⟨⟨Z764,Z4101,Z764,Z764⟩,Z1589,Z2411,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,Z4142,Z796,Z796⟩,Z1649,(R Z2459 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3724,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z994 u28 28),(R u37 Z1911 37),(R u114 Z2784 114)⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,(R u71 Z1171 71),Z2183,(R u57 Z3106 57)⟩,⟨⟨Z674,Z4002,Z674,Z674⟩,Z1488,Z2342,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z336 7),Z3786,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1030,(R u37 (R u7 Z1973 7) 37),Z2843⟩,⟨⟨Z515,Z3930,Z515,Z515⟩,(R u56 Z1200 56),Z2223,(R u121 Z3144 121)⟩,⟨⟨Z703,Z4056,Z703,Z703⟩,Z1542,Z2365,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u114 Z894 114),(R Z1788 u36 36),Z2620⟩,⟨⟨Z386,Z3835,Z386,Z386⟩,(R Z1098 u30 30),(R u57 Z2074 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z567 u28 28),Z3953,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1280 121),(R u100 Z2264 100),Z3204⟩,⟨⟨(R u71 Z740 71),Z4082,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u27 Z1564 27),Z2382,Z3401⟩⟩,⟨⟨⟨Z188,Z3666,Z188,Z188⟩,Z944,(R u37 Z1885 37),(R u37 Z2719 37)⟩,⟨⟨Z444,Z3880,Z444,Z444⟩,Z1129,(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z609,Z3978,Z609,Z609⟩,(R u124 Z1438 124),(R u101 Z2310 101),Z3245⟩,⟨⟨Z771,Z4116,Z771,Z771⟩,(R Z1604 u91 91),Z2421,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3521,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z801,Z4151,Z801,Z801⟩,Z1653,Z2482⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3756,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1001,(R u101 Z1933 101),(R u114 Z2797 114)⟩,⟨⟨(R Z487 u90 90),Z3913,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1177,Z2194,(R u57 Z3116 57)⟩,⟨⟨Z681,Z4007,Z681,Z681⟩,Z1496,Z2346,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z851 65),(R (R Z1735 u36 36) u50 50),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨(R u7 Z341 7),Z3792,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1999 71) 101),(R Z2853 u120 120)⟩,⟨⟨(R Z543 u91 91),Z3938,(R Z543 u91 91),(R Z543 u91 91)⟩,Z1210,Z2236,Z3166⟩,⟨⟨(R u7 Z710 7),Z4063,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1549 u90 90),Z2369,Z3353⟩⟩,⟨⟨⟨Z158,Z3619,Z158,Z158⟩,(R u114 Z906 114),(R u100 Z1848 100),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u1 Z396 1),Z3854,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1105,(R u121 Z2093 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z572 u28 28),Z3960,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u124 Z2268 124),(R Z3209 u122 122)⟩,⟨⟨(R u71 Z748 71),Z4087,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2389,Z3425⟩⟩,⟨⟨⟨Z264,Z3696,Z264,Z264⟩,(R Z967 u91 91),(R u101 Z1891 101),(R u101 Z2734 101)⟩,⟨⟨(R u26 Z452 26),Z3884,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1141 7),Z2148,(R u57 Z3011 57)⟩,⟨⟨Z631,Z3984,Z631,Z631⟩,Z1447,(R u101 Z2317 101),(R Z3259 u123 123)⟩,⟨⟨Z775,Z4122,Z775,Z775⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2432,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,Z4131,Z780,Z780⟩,Z1638,Z2442⟩,⟨⟨Z284,Z3713,Z284,Z284⟩,Z973,(R u101 Z1899 101),(R u56 Z2755 56)⟩,⟨⟨(R u26 Z457 26),Z3897,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u7 Z1149 7),(R Z2164 u122 122),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R Z647 u69 69),Z3990,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1472 u25 25) u30 30),Z2330,Z3293⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z814 1),Z1659,Z2488⟩,⟨⟨(R u71 Z327 71),Z3761,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1020 u116 116),(R u101 Z1939 101),(R u56 Z2807 56)⟩,⟨⟨Z493,Z3921,Z493,Z493⟩,(R u56 Z1191 56),Z2209,Z3129⟩,⟨⟨Z688,Z4015,Z688,Z688⟩,Z1529,Z2353,Z3325⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,(R u26 Z866 26),(R u114 (R u100 Z1754 100) 114),Z2601⟩,⟨⟨(R u71 Z361 71),Z3826,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1060,(R u56 Z2031 56),(R u56 Z2863 56)⟩,⟨⟨Z548,Z3945,Z548,Z548⟩,Z1225,(R u124 Z2255 124),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z720 7),Z4069,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1556,Z2374,Z3382⟩⟩,⟨⟨⟨Z181,Z3644,Z181,Z181⟩,Z921,(R (R u100 Z1867 100) u116 116),Z2700⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1120,(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨Z595,Z3967,Z595,Z595⟩,(R u27 Z1360 27),(R u37 Z2287 37),(R Z3232 u64 64)⟩,⟨⟨Z759,Z4094,Z759,Z759⟩,Z1582,Z2406,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z788,Z4138,Z788,Z788⟩,Z1643,Z2453⟩,⟨⟨Z291,Z3719,Z291,Z291⟩,Z982,(R u37 Z1907 37),(R u56 Z2768 56)⟩,⟨⟨Z467,Z3901,Z467,Z467⟩,(R u71 Z1165 71),(R Z2169 u122 122),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨⟨Z665,Z3997,Z665,Z665⟩,Z1484,Z2339,Z3300⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z827 1),(R u37 (R u1 Z1678 1) 37),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u71 Z332 71),Z3773,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1025,Z1958,(R u56 Z2815 56)⟩,⟨⟨(R u27 Z503 27),Z3925,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1196,(R Z2220 u123 123),(R u121 Z3138 121)⟩,⟨⟨Z700,Z4052,Z700,Z700⟩,Z1536,Z2359,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3612,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u26 Z881 26),(R u114 Z1758 114),Z2616⟩,⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,Z2064,(R u56 Z2871 56)⟩,⟨⟨Z555,Z3950,Z555,Z555⟩,(R Z1233 u120 120),(R u100 Z2260 100),Z3198⟩,⟨⟨(R u71 Z733 71),Z4074,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u27 Z1560 27),Z2378,Z3388⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3661,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u27 Z932 27),(R u37 Z1874 37),(R u37 Z2712 37)⟩,⟨⟨Z436,Z3877,Z436,Z436⟩,Z1126,(R Z2138 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z599,Z3972,Z599,Z599⟩,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R u37 Z2296 37),(R Z3236 u64 64)⟩,⟨⟨Z765,Z4102,Z765,Z765⟩,Z1594,Z2414,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3514,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z797,Z4145,Z797,Z797⟩,Z1650,(R Z2460 u64 64)⟩,⟨⟨(R Z298 u69 69),Z3746,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z995 u28 28),(R u37 Z1912 37),(R u114 Z2786 114)⟩,⟨⟨Z479,Z3909,Z479,Z479⟩,(R u71 Z1172 71),Z2188,(R u57 Z3110 57)⟩,⟨⟨(R Z675 u30 30),Z4003,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1490,Z2343,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z338 7),Z3787,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1032,(R u37 (R u7 Z1974 7) 37),Z2845⟩,⟨⟨Z520,Z3935,Z520,Z520⟩,(R u56 Z1201 56),Z2224,(R u121 Z3149 121)⟩,⟨⟨Z704,Z4057,Z704,Z704⟩,Z1546,Z2366,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3616,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u114 Z897 114),(R u100 Z1799 100),Z2632⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,(R Z1100 u30 30),(R u57 Z2076 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z569 u28 28),Z3955,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1282 u90 90) u91 91),(R u124 Z2265 124),(R Z3205 u122 122)⟩,⟨⟨(R u71 Z742 71),Z4083,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u27 Z1565 27),Z2383,Z3412⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,Z947,(R u37 (R Z1888 u5 5) 37),Z2722⟩,⟨⟨(R u26 Z446 26),Z3881,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1132 7),(R Z2143 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R Z621 u5 5),Z3979,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 Z1439 124),(R u101 Z2311 101),Z3246⟩,⟨⟨Z772,Z4117,Z772,Z772⟩,(R Z1605 u91 91),Z2424,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3522,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z803,Z4152,Z803,Z803⟩,Z1654,Z2483⟩,⟨⟨(R u71 Z319 71),Z3757,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1004,(R u101 Z1934 101),(R u114 Z2798 114)⟩,⟨⟨(R Z489 u90 90),Z3914,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1182,Z2195,(R u57 Z3117 57)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,Z1497,Z2347,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z853 65),(R u100 Z1749 100),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨(R u7 Z342 7),Z3801,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),(R Z2855 u120 120)⟩,⟨⟨(R Z544 u91 91),Z3939,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1213,Z2250,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4064,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1552 u90 90),Z2370,Z3372⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3620,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u114 Z909 114),(R u100 Z1849 100),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1106,(R u121 Z2096 121),(R u57 Z2919 57)⟩,⟨⟨Z580,Z3961,Z580,Z580⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u124 (R u100 Z2269 100) 124),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z749 71),Z4088,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u27 Z1571 27),Z2392,Z3427⟩⟩,⟨⟨⟨Z266,Z3703,Z266,Z266⟩,(R Z968 u91 91),(R u101 Z1892 101),(R u101 Z2736 101)⟩,⟨⟨Z453,Z3885,Z453,Z453⟩,(R u7 Z1143 7),Z2150,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z632,Z3985,Z632,Z632⟩,Z1461,(R u101 Z2320 101),(R Z3260 u123 123)⟩,⟨⟨Z776,Z4123,Z776,Z776⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2435,Z3475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
