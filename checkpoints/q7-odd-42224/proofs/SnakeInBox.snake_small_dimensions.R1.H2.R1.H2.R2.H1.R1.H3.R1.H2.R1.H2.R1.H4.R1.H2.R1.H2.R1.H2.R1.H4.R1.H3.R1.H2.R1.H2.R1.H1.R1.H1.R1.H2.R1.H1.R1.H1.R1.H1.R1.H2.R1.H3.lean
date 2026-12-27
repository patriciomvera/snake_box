import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2450808 : Store4 := (node (node (node (node (node (lf 155653) (lf 565315) (lf 68726792429645) (lf 10201096216)) (node (lf 10805715081) (lf 15906513101) (lf 1007707) (lf 138550679928886)) (node (lf 1288081172555055126) (lf 123709622493385) (lf 3408183) (lf 1288081172555055126)) (node (lf 11476967565) (lf 141302345490593) (lf 3441009) (lf 11476967565))) (node (node (lf 2483101701) (lf 97926681079912863791333380) (lf 131407076245678) (lf 13087506460)) (node (lf 46731190509573) (lf 6510223437) (lf 17249042656) (lf 14228676692)) (node (lf 1335331) (lf 14967070875) (lf 3375433) (lf 1335331)) (node (lf 3557187603) (lf 59930162274341) (lf 3219847) (lf 3557187603))) (node (node (lf 1630343) (lf 1630279) (lf 2023651) (lf 1376335)) (node (lf 1253401) (lf 46734814781461) (lf 3211529) (lf 14228774996)) (node (lf 11342749859) (lf 123709890977949) (lf 3539285) (lf 11342749859)) (node (lf 105015777091735) (lf 9076870068535266394310) (lf 10470088732) (lf 105015777091735))) (node (node (lf 10537279629) (lf 8560262142083443769480) (lf 2039929) (lf 15033172020)) (node (lf 102815008792731) (lf 1108007568621060294) (lf 3522841) (lf 126458870415456)) (node (lf 6715398561535624495238) (lf 6510338139) (lf 3539297) (lf 6715398561535624495238)) (node (lf 104466155389082) (lf 1117020816129196200) (lf 14227767303) (lf 104466155389082)))) (node (node (node (lf 9518817198302440767492) (lf 1614019) (lf 139104127590605) (lf 13892780056)) (node (lf 1812127763) (lf 14832738445) (lf 17181941996) (lf 12482895930)) (node (lf 10671579287) (lf 136903762026649) (lf 3522871) (lf 10671579287)) (node (lf 15839084708) (lf 6913040483) (lf 3539313) (lf 15839084708))) (node (node (lf 11074084997) (lf 125908377215173) (lf 202317522370640) (lf 116558702215196)) (node (lf 17044108140563) (lf 1008921229322190992) (lf 3195139) (lf 15302418532)) (node (lf 6644080675) (lf 68725987057755) (lf 3490121) (lf 6644080675)) (node (lf 3959840803) (lf 1603340847750348836) (lf 3441021) (lf 3959840803))) (node (node (lf 84122371432581) (lf 8486430125394151096454) (lf 2023543) (lf 15302197348)) (node (lf 153933305774088) (lf 1531270608053633044) (lf 3260687) (lf 15302516836)) (node (lf 125905424130181) (lf 139103322218709) (lf 3277149) (lf 125905424130181)) (node (lf 1107989974287310998) (lf 9076870068535266164902) (lf 1105972) (lf 1107989974287310998))) (node (node (lf 148439304486918) (lf 1695949) (lf 25233924214) (lf 16912449588)) (node (lf 981886983952621714) (lf 1108007568620961942) (lf 3178789) (lf 136354743648356)) (node (lf 101716168335497) (lf 15101321435) (lf 3457381) (lf 101716168335497)) (node (lf 104466155389082) (lf 109412288176133265261609002) (lf 15301640199) (lf 104466155389082)))) (node (node (node (lf 1597573) (lf 1613893) (lf 1135037413930598604) (lf 126454038577176)) (node (lf 46730922074131) (lf 778319) (lf 1720442135784570974) (lf 125356808634426)) (node (lf 14966579351) (lf 136903761928345) (lf 3277117) (lf 14966579351)) (node (lf 11745452199) (lf 15504023779) (lf 3375481) (lf 11745452199))) (node (node (lf 882795696314450053) (lf 117111747289221) (lf 974899) (lf 136349911810076)) (node (lf 10256632915856606773254) (lf 1745107) (lf 3285391) (lf 16644595832)) (node (lf 15235063971) (lf 53332555767885) (lf 3260747) (lf 15235063971)) (node (lf 3557072917) (lf 1062975421309026468) (lf 3408255) (lf 3557072917))) (node (node (lf 110511187370117) (lf 44535120437257) (lf 974951) (lf 12214255668)) (node (lf 119309428007049) (lf 990910679573217476) (lf 3211543) (lf 16644694136)) (node (lf 1324114368157466630) (lf 139103322218653) (lf 3318163) (lf 1324114368157466630)) (node (lf 136901614297257) (lf 128108608659625) (lf 12483354682) (lf 136901614297257))) (node (node (lf 1302663) (lf 1925315) (lf 141303956054201) (lf 109963377180726)) (node (lf 120957017759898) (lf 16711885013) (lf 3309863) (lf 138555109113976)) (node (lf 1044936279962468488) (lf 1843297) (lf 3424615) (lf 1044936279962468488)) (node (lf 434205) (lf 16040943787) (lf 16644104312) (lf 434205)))) (node (node (node (lf 1597587) (lf 46734143692805) (lf 909415) (lf 10469408796)) (node (lf 46731190542357) (lf 1827023) (lf 210014640652382) (lf 13423370312)) (node (lf 88521223381137) (lf 14967087323) (lf 3178821) (lf 88521223381137)) (node (lf 16040452263) (lf 15504007331) (lf 3473785) (lf 16040452263))) (node (node (lf 581639) (lf 7822338331541218279556) (lf 811091) (lf 12483625018)) (node (lf 12282175639) (lf 1728659) (lf 3449251) (lf 123158724870216)) (node (lf 55528894275619) (lf 68725718556749) (lf 3391829) (lf 55528894275619)) (node (lf 1396180759362289702) (lf 13208400242012121219110) (lf 3539327) (lf 1396180759362289702))) (node (node (lf 110512261243017) (lf 128106595147913) (lf 16712130743) (lf 13422362676)) (node (lf 972878684850667656) (lf 120960776315076) (lf 3408153) (lf 126458065109076)) (node (lf 127005875314855) (lf 139103053652125) (lf 3440993) (lf 127005875314855)) (node (lf 136351858475176) (lf 136904835899593) (lf 13422878792) (lf 136351858475176))) (node (node (lf 1695919) (lf 5436448837) (lf 1121531562716496056) (lf 123157516910646)) (node (lf 1302559) (lf 15101272217) (lf 3391797) (lf 1302559)) (node (lf 12550758563) (lf 193520556818512) (lf 3457387) (lf 12550758563)) (node (lf 105015911309487) (lf 8389501035) (lf 11275534360) (lf 105015911309487))))) (node (node (node (node (lf 548869) (lf 581699) (lf 139104127639781) (lf 13087473688)) (node (lf 14026940553) (lf 14832738501) (lf 1007675) (lf 12482797626)) (node (lf 10805829787) (lf 136904298930389) (lf 3424567) (lf 10805829787)) (node (lf 15906201741) (lf 141302345474265) (lf 3457393) (lf 15906201741))) (node (node (lf 4630585349) (lf 117111747322053) (lf 909421) (lf 109961632350236)) (node (lf 46732801122309) (lf 6510223433) (lf 17249009888) (lf 15033172035)) (node (lf 2617548835) (lf 999920078253867162) (lf 3408201) (lf 2617548835)) (node (lf 3959873587) (lf 1603340847750594628) (lf 3375485) (lf 3959873587))) (node (node (lf 1122313) (lf 12027628456416746422278) (lf 2023635) (lf 1695912)) (node (lf 153933305790484) (lf 51132995510293) (lf 3162383) (lf 15033172047)) (node (lf 15369281699) (lf 139103053766869) (lf 3359067) (lf 15369281699)) (node (lf 101717107859607) (lf 9076870068535266394278) (lf 1376263) (lf 101717107859607))) (node (node (lf 10537246853) (lf 8560262142083443753096) (lf 25233924214) (lf 15301640244)) (node (lf 102814874558611) (lf 999917878626533526) (lf 3195163) (lf 136354475212896)) (node (lf 8486285992611741450374) (lf 6510338079) (lf 3375461) (lf 8486285992611741450374)) (node (lf 12752216234) (lf 1925227) (lf 14228185172) (lf 12752216234)))) (node (node (node (lf 1106053) (lf 1630403) (lf 16980484325) (lf 116558433779736)) (node (lf 10403111059) (lf 1695823) (lf 17181941980) (lf 13893058618)) (node (lf 12819095707) (lf 136904298930377) (lf 3391803) (lf 12819095707)) (node (lf 15839084684) (lf 7181475939) (lf 3359091) (lf 15839084684))) (node (node (lf 11074117765) (lf 117111478853765) (lf 1007735) (lf 123155772080156)) (node (lf 30238247673875) (lf 1728595) (lf 3227907) (lf 15435874371)) (node (lf 2886000675) (lf 53332555816989) (lf 3162443) (lf 2886000675)) (node (lf 3959840787) (lf 1062977070778040516) (lf 3506557) (lf 3959840787))) (node (node (lf 92918464454789) (lf 1646665) (lf 991351) (lf 15436415078)) (node (lf 119307817394327) (lf 12544200348022960848916) (lf 3293455) (lf 15435874383)) (node (lf 15369281669) (lf 123709890928797) (lf 3342685) (lf 15369281669)) (node (lf 1107986675685179542) (lf 9076870067985174806694) (lf 12214255623) (lf 1107986675685179542))) (node (node (lf 1187975) (lf 1925325) (lf 3080313) (lf 102266795671606)) (node (lf 1286173) (lf 1108007568218308758) (lf 3309861) (lf 138553766936676)) (node (lf 128104447402121) (lf 15101321375) (lf 3506533) (lf 128104447402121)) (node (lf 483381) (lf 16040960235) (lf 15301927012) (lf 483381)))) (node (node (node (lf 1204359) (lf 46734412161093) (lf 1957999) (lf 136349643374616)) (node (lf 46731190509587) (lf 909391) (lf 210014909153390) (lf 126456320278586)) (node (lf 14966841503) (lf 1794139) (lf 3326269) (lf 14966841503)) (node (lf 12819226795) (lf 15772459235) (lf 3408249) (lf 12819226795))) (node (node (lf 73735) (lf 125907840311429) (lf 1007715) (lf 138548935098396)) (node (lf 100615582834835) (lf 14698586323) (lf 3293443) (lf 16912449603)) (node (lf 15235080355) (lf 68725987057749) (lf 3342667) (lf 15235080355)) (node (lf 1387137825643986964) (lf 1062977070777794724) (lf 3441023) (lf 1387137825643986964))) (node (node (lf 110512261111941) (lf 1477224663142154308) (lf 974903) (lf 12482723892)) (node (lf 828750302635278472) (lf 120960776315090) (lf 3227927) (lf 16912449615)) (node (lf 100616656707747) (lf 139103053717709) (lf 3342687) (lf 100616656707747)) (node (lf 136901614297241) (lf 136904835915977) (lf 1105987) (lf 136901614297241))) (node (node (lf 1433735) (lf 1925339) (lf 1153058410315186392) (lf 12214460470)) (node (lf 990879889489084556) (lf 14564368537) (lf 3195179) (lf 990879889489084556)) (node (lf 1044936279962452104) (lf 1585320401457348688) (lf 3457383) (lf 1044936279962452104)) (node (lf 1024053) (lf 1071986469458690218) (lf 16912449543) (lf 1024053)))) (node (node (node (lf 1597603) (lf 55530236715013) (lf 7449960551) (lf 100066027552796)) (node (lf 29138736029701) (lf 1958095) (lf 141304224751841) (lf 1695811)) (node (lf 123705863938201) (lf 14832853203) (lf 3211591) (lf 123705863938201)) (node (lf 16040583343) (lf 15772442787) (lf 3506553) (lf 16040583343))) (node (node (lf 1122439) (lf 8412634141899923931268) (lf 811059) (lf 1376323)) (node (lf 12282159251) (lf 14698569875) (lf 3514795) (lf 126457259802696)) (node (lf 55528894275589) (lf 51132995575837) (lf 3424597) (lf 55528894275589)) (node (lf 1396180759362289686) (lf 13208400238163494748198) (lf 10200743943) (lf 1396180759362289686))) (node (node (lf 7379382255801213173892) (lf 8560262142083443769540) (lf 2023655) (lf 647220)) (node (lf 7969822190145161576584) (lf 14564352199) (lf 3424537) (lf 136353669906516)) (node (lf 100617059360931) (lf 9298167940976811344076) (lf 3473761) (lf 100617059360931)) (node (lf 1531963) (lf 136904835899561) (lf 1695751) (lf 1531963))) (node (node (lf 927837191354318982) (lf 6241755205) (lf 1153058409375531192) (lf 125356540198966)) (node (lf 2080595991) (lf 16711885001) (lf 3506485) (lf 2080595991)) (node (lf 15771984035) (lf 193520556802128) (lf 3285391) (lf 15771984035)) (node (lf 105015911309471) (lf 8389501029) (lf 10200973336) (lf 105015911309471))))) (node (node (node (node (lf 286739) (lf 680003) (lf 15906726117) (lf 109961363914776)) (node (lf 1204243) (lf 15906480325) (lf 2072701) (lf 13087752250)) (node (lf 12819112095) (lf 123709622493337) (lf 3473719) (lf 12819112095)) (node (lf 15906152589) (lf 141302345441441) (lf 3482023) (lf 15906152589))) (node (node (lf 4630814725) (lf 125907840344261) (lf 909393) (lf 10469629980)) (node (lf 83417800140907063963435012) (lf 12396644407632502292552) (lf 3162371) (lf 15033983072)) (node (lf 2885984291) (lf 1810525) (lf 3424585) (lf 2885984291)) (node (lf 3691405347) (lf 1603340847750594596) (lf 3391869) (lf 3691405347))) (node (node (lf 40133852209157) (lf 12027736546106338197510) (lf 1859795) (lf 14228455508)) (node (lf 1261021641035644936) (lf 1531274456545771588) (lf 3211535) (lf 15034081376)) (node (lf 11342749829) (lf 121510733455517) (lf 3178845) (lf 11342749829)) (node (lf 855785096552431766) (lf 8781695141208057757862) (lf 1376391) (lf 855785096552431766))) (node (node (lf 13758603405) (lf 876621) (lf 25233924214) (lf 15435874356)) (node (lf 120409073885339) (lf 1108007568621060246) (lf 3359007) (lf 138553498501216)) (node (lf 8486322024707295297670) (lf 6376087583) (lf 3391845) (lf 8486322024707295297670)) (node (lf 12752216218) (lf 7449976939) (lf 15033171975) (lf 12752216218)))) (node (node (node (lf 1204357) (lf 1728707) (lf 15906676941) (lf 123155503644696)) (node (lf 14161240211) (lf 663631) (lf 16980476124) (lf 116560715481146)) (node (lf 14966579355) (lf 123709622395033) (lf 3506491) (lf 14966579355)) (node (lf 129753781928076) (lf 6778806307) (lf 3391859) (lf 129753781928076))) (node (node (lf 13221601413) (lf 125907571875973) (lf 974947) (lf 125354795368476)) (node (lf 30238650343447) (lf 6107603027) (lf 3252619) (lf 15436636262)) (node (lf 11208532131) (lf 68725718605909) (lf 3195211) (lf 11208532131)) (node (lf 3557187621) (lf 1062977070778040484) (lf 3359103) (lf 3557187621))) (node (node (lf 110510650499205) (lf 44535120453701) (lf 8121147495) (lf 16644374648)) (node (lf 101715094462601) (lf 1531274456545656852) (lf 3326223) (lf 15436734566)) (node (lf 1368103) (lf 139103322218701) (lf 3244383) (lf 1368103)) (node (lf 1107989974220062870) (lf 136904835916005) (lf 12214919222) (lf 1107989974220062870))) (node (node (lf 1302673) (lf 1794255) (lf 141303956299961) (lf 12214362166)) (node (lf 121506572230797) (lf 15101272277) (lf 3211559) (lf 136354877866086)) (node (lf 828755251310133384) (lf 14967070879) (lf 3359079) (lf 828755251310133384)) (node (lf 483357) (lf 15906726115) (lf 15436144742) (lf 483357)))) (node (node (node (lf 1335431) (lf 55530505183301) (lf 7449960551) (lf 138548666662936)) (node (lf 46732801122323) (lf 1712335) (lf 210014909153374) (lf 136351925076026)) (node (lf 88521357631641) (lf 6376104027) (lf 3350935) (lf 88521357631641)) (node (lf 16040452267) (lf 15369789603) (lf 3424633) (lf 16040452267))) (node (node (lf 188423) (lf 125908377182341) (lf 1007699) (lf 1376308)) (node (lf 10268893331) (lf 14295916691) (lf 3326211) (lf 16913031292)) (node (lf 1017906985415508131) (lf 53332555767837) (lf 3178833) (lf 1017906985415508131)) (node (lf 1499191) (lf 1892455) (lf 3473791) (lf 1499191))) (node (node (lf 92919001391241) (lf 12101424440460528091144) (lf 16712130791) (lf 548916)) (node (lf 972865490711134344) (lf 118761551708356) (lf 3277079) (lf 16913129596)) (node (lf 127004935774371) (lf 121510330736797) (lf 3375457) (lf 127004935774371)) (node (lf 136901614182553) (lf 136904835915945) (lf 1597575) (lf 136901614182553))) (node (node (lf 1433759) (lf 1053962173398220994) (lf 1153058410315186360) (lf 13893025846)) (node (lf 120956816408716) (lf 15101272265) (lf 3309867) (lf 120956816408716)) (node (lf 163831125205026) (lf 193520556818524) (lf 3539303) (lf 163831125205026)) (node (lf 1024029) (lf 1941613) (lf 16912539772) (lf 1024029)))) (node (node (node (lf 873787397950718084) (lf 55531042086981) (lf 131407411994799) (lf 102265050841116)) (node (lf 46730922074117) (lf 1712209) (lf 17249042680) (lf 1695939)) (node (lf 123705863938193) (lf 14832853147) (lf 3227975) (lf 123705863938193)) (node (lf 3691421747) (lf 8634112179769926238370) (lf 3539321) (lf 3691421747))) (node (node (lf 1237127) (lf 8412670170696942895236) (lf 679987) (lf 1597608)) (node (lf 12282224791) (lf 1744981) (lf 3547567) (lf 136352864600136)) (node (lf 1315079680977813508) (lf 105181121531399715726917660) (lf 3473749) (lf 1315079680977813508)) (node (lf 1396180759362191382) (lf 128108608413863) (lf 10201653272) (lf 1396180759362191382))) (node (node (lf 7379454313395251101828) (lf 7969930299079227113608) (lf 16577781943) (lf 1695796)) (node (lf 972878685320454280) (lf 14967054535) (lf 3473689) (lf 138552693194836)) (node (lf 127005875298467) (lf 8265136760400524181660) (lf 3490145) (lf 127005875298467)) (node (lf 11585104749883086422042) (lf 136904835670185) (lf 1105999) (lf 11585104749883086422042))) (node (node (lf 9731940489) (lf 7315628109) (lf 1024123) (lf 126456051843126)) (node (lf 6375596059) (lf 14564270233) (lf 3522869) (lf 6375596059)) (node (lf 15772115115) (lf 141302345490653) (lf 3375473) (lf 15772115115)) (node (lf 105015844126878) (lf 7315693645) (lf 100065759117336) (lf 105015844126878))))) (node (node (node (node (lf 548883) (lf 811075) (lf 16980484331) (lf 10201194520)) (node (lf 1543675923) (lf 15906611405) (lf 1711436586065690716) (lf 109963645616186)) (node (lf 14966595743) (lf 136903762026697) (lf 3506487) (lf 14966595743)) (node (lf 11409850508) (lf 1859683) (lf 3506545) (lf 11409850508))) (node (node (lf 9463472261) (lf 112713432342661) (lf 893009) (lf 13892812828)) (node (lf 1237015) (lf 123709085556937) (lf 3187075) (lf 15301640259)) (node (lf 3422855203) (lf 53332555817045) (lf 3457353) (lf 3422855203)) (node (lf 3691405331) (lf 1603336999258325028) (lf 3416479) (lf 3691405331))) (node (node (lf 1188989884648439812) (lf 15503794375) (lf 16510632146) (lf 15033761888)) (node (lf 153933305790472) (lf 1531274456545771540) (lf 3244303) (lf 15301640271)) (node (lf 15369314469) (lf 139103053766813) (lf 3244381) (lf 15369314469)) (node (lf 1107989974287311014) (lf 9076843046387410583718) (lf 425991) (lf 1107989974287311014))) (node (node (lf 253959) (lf 12175328519692063703106) (lf 25233924214) (lf 16643981364)) (node (lf 981871590655615122) (lf 1108004269683425430) (lf 3522847) (lf 126459138850916)) (node (lf 101716168335525) (lf 12913153249393756454942) (lf 3424613) (lf 101716168335525)) (node (lf 12550750362) (lf 7449960547) (lf 15033491552) (lf 12550750362)))) (node (node (node (lf 1335429) (lf 1859779) (lf 16980484301) (lf 125354526933016)) (node (lf 115459056910483) (lf 647239) (lf 140754468831452) (lf 123157785346106)) (node (lf 12819095703) (lf 136904298930329) (lf 3195197) (lf 12819095703)) (node (lf 15839035532) (lf 7181492323) (lf 3252619) (lf 15839035532))) (node (node (lf 13221798021) (lf 125908377247941) (lf 974931) (lf 126454307012636)) (node (lf 10256524826167014998022) (lf 5704933395) (lf 3260675) (lf 16643981379)) (node (lf 11476967587) (lf 51133398294557) (lf 3244363) (lf 11476967587)) (node (lf 3557187605) (lf 1044961022799544484) (lf 3383707) (lf 3557187605))) (node (node (lf 92919001325701) (lf 40136939708425) (lf 8121147447) (lf 16912810108)) (node (lf 119309428072601) (lf 121510599237843) (lf 3277077) (lf 16643981391)) (node (lf 56628540137507) (lf 123709890863261) (lf 3277151) (lf 56628540137507)) (node (lf 101717107875993) (lf 128108608659657) (lf 12482723847) (lf 101717107875993))) (node (node (lf 1695889) (lf 1794243) (lf 141303956185305) (lf 13087719478)) (node (lf 87971467575436) (lf 14564368585) (lf 3227943) (lf 138553901154406)) (node (lf 1044936279962468516) (lf 1008928926708908190) (lf 3408231) (lf 1044936279962468516)) (node (lf 1024059) (lf 16040943843) (lf 16643981319) (lf 1024059)))) (node (node (node (lf 1335443) (lf 55531042054213) (lf 909419) (lf 11275567132)) (node (lf 29139004497941) (lf 1695943) (lf 210014909087838) (lf 138550948364346)) (node (lf 123705863954589) (lf 104576584825608357357961242) (lf 3547567) (lf 123705863954589)) (node (lf 12819226791) (lf 15772475619) (lf 3449251) (lf 12819226791))) (node (node (lf 319495) (lf 8412670172896167502018) (lf 1007667) (lf 12215189558)) (node (lf 10671562903) (lf 1794259) (lf 3350935) (lf 13893173320)) (node (lf 1351717) (lf 68725987057741) (lf 3375445) (lf 1351717)) (node (lf 1396146124410372118) (lf 13208400242012121219142) (lf 3506559) (lf 1396146124410372118))) (node (node (lf 110511187435657) (lf 1477224663142137864) (lf 2040055) (lf 1597492)) (node (lf 972878685320454294) (lf 120960574963908) (lf 3375385) (lf 123159530176596)) (node (lf 100617059377319) (lf 139103053717661) (lf 3408225) (lf 100617059377319)) (node (lf 101717040758936) (lf 128108608430249) (lf 13422362631) (lf 101717040758936))) (node (node (lf 1695903) (lf 1679437) (lf 1153058410315055288) (lf 116560447045686)) (node (lf 120957017759884) (lf 16711950553) (lf 3375413) (lf 120957017759884)) (node (lf 12550791339) (lf 1585320401457348688) (lf 3391851) (lf 12550791339)) (node (lf 1423205655862738972) (lf 7315742821) (lf 85772107743256) (lf 1423205655862738972)))) (node (node (node (lf 1089541) (lf 55531042021381) (lf 131407344681134) (lf 10469531676)) (node (lf 46732801155093) (lf 53331750395977) (lf 141304157634784) (lf 14227767363)) (node (lf 1008894837821472912) (lf 14967070931) (lf 3342663) (lf 1008894837821472912)) (node (lf 3557187619) (lf 55531981545509) (lf 3187075) (lf 3557187619))) (node (node (lf 1368199) (lf 8412670172895966150788) (lf 13651140118577370775602) (lf 13423149128)) (node (lf 6715326495144419672198) (lf 51132995624981) (lf 3178761) (lf 138551887888456)) (node (lf 1315106069256880132) (lf 139103322218715) (lf 3490133) (lf 1315106069256880132)) (node (lf 105015777091751) (lf 131407143526567) (lf 10469212167) (lf 105015777091751))) (node (node (lf 86321394720901) (lf 8560262138234951729288) (lf 2023607) (lf 14227767348)) (node (lf 10404368998033204142098) (lf 14564253847) (lf 3490073) (lf 125359358771296)) (node (lf 127005875364007) (lf 1826911) (lf 3514795) (lf 127005875364007)) (node (lf 105015911211163) (lf 1049465172316979368) (lf 1695879) (lf 105015911211163))) (node (node (lf 10805715085) (lf 14027432133) (lf 1007723) (lf 136351656640566)) (node (lf 6375596055) (lf 16711884953) (lf 3359031) (lf 6375596055)) (node (lf 129205167022243) (lf 141302345490641) (lf 3408241) (lf 129205167022243)) (node (lf 105015575691422) (lf 8389501005) (lf 102264782405656) (lf 105015575691422))))))
set_option maxRecDepth 524288 in
private def p2450808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c42bd45798b9a15e22bbc5c90aed16362f186a08ae717b42b9455f8b82157a2a8c5eb0aa1150e2e285428a5b176429642758bbe09d2105c0410415092614b82488a2b177c28a4245851e0912121c28f0485091610182448487080c12142758baa09d200dc01b04e9004600882748033006413a401d8d4a00722c2c6b50039160e301801c8af71ac400e45798cde00722bbc657003915ce356801c8abf188400e45518d5200722a1c63d003914b634c801c8a2b1a7400e426f84de0072105c20b00390836106801c8413082400e420f841e007225ac5150969144e28a851280d3154403440098aa20022257c57b095d13be2c784ee89a7163c269451d8b1e147228bc5a10a5912a62d084a88a1f168428744c38b3e130a080c517020114962cb8524887f169c21f44cb8b4e132a285c5a70a1514a62af852887d316141f445278b0a160a273c5850ae513962c28526862f16bc18b44c78b5e131a21fc58d087d0fa62bc83e8899715dc1f443178a860c5a080c4e70201131e272810080d3132c03444c3898601a2259c4c700d100262598008895f12bc00444b5896a002239ac0350f39126614d849884ff1cd413f470980661c2224bc2fb092d1e0e20387828ebb068c3ae4151806e0542110c20104410d9e1488366808f00cc023424580720912121c03904850a9614682a4816300d405840af806a02ba11cc2090471017601d805c80b700ec02d42a9852a0aa205fc03d017d058e01f816282c300fc0b04165807e05921b7c29906dd08de10482368477082411d423d841208f220fc29b083d108614d8420873b083c1ce424984160922086c2990219022e01e808a8fb710643ecc38907711f5e22d824707811f5626a84c9899201a23bbc0090eee1342254c4a900111f4e025816c8fa31174223458b8b5e162a3e7c17903c505ee0bd81348f9b0b9422283c28f971e9c3e4c5ad0b21077e0ef81868f8f117c05e81c88f5f02e417146fd807a00fc0e246f98d161eba299c47d0ee61bf424344f9813e13e42d3859308ce10c4217853303650b0616082c48887051c1d942e98b5e1be2171c2e308860ba23e2c45b048e0ba2264c57b09911f0e03080ee847f082411f47c1807a00ec2e0830d0b791efe031814503190b0621c82c1074d1ef605a82e48f7702e417247b985360a5c1e447b78826124a3dac43505891ece139835a8f630e441e047af8ba201ea3d6c0a706be0b923d5c14102f2061a3d4c17902691e9e23e84948f4b018408c80f6894b167c2528008851303c4077831b05120d6a385c2e705d20adc1b745338e160b1a16bc2b105ad099e29982668f470fd424646fb86ae0b4a2cac1cb0392065c37d44b9854611ac25c85948f43027c06445698ad20e8a3cfc435058d1e7605680ab09591e3e0a681ca8a73085c3c744f989f214e43cdc1b3087a0b1a270c2f708ed136e2cb84da897b12f427044c5898a01a23ccc389076d1e5e1e984728f2b103c3c2479385460dea3c8c0bb039514be29782668f1f0e241d1478d81720b9a3c5c21707511e2610b82cc8f0f0f642394531813e0b22226c44d08d112c613384b10a611e16032818e89bf157c26f478382fa06323c0c0b903951dfe1c8845b048e0f3c1e3449788aa0f4c24b477d86860acc16b477b86d20adc170452b85660b42253c4a70a56099a3bcc38907491dde2d084a889330fac20f819b032a078a24bc2470e7e11141e343e787ca0f9c1d1410d821a0c841b7442b893210ac24b4775886210dc24a47738896119a3b8c19902e114ee2cb853a8ebb114c0dd430d861a1d723b7c75b00f61d9e0bb87668edb07cc327476b883210a23b4c24705d514b629682668ecf07e40f147658946122a3b1c17903cd1d861ab875f85620b4a3aec11b01a91d6e07081fb03c91d0e0f281e7020a1d0a3acc15703f20712188c1d507ba0c423abc65903e2188a3aac44505a51d4e22784668ea316b42d1474f82e204b40b9474d86660dea3a5c70b05911d260f9861488f7116423c4311862211ea3a3c6670e8b07cc3784743832601ea3a0c40b07591cfe123845b05cd1cf622b84788e77054c0e54739833a06ca39bc389074d1cd6104820b04bd15a62b485850a791bee082807a8acb1bec2b247338afe1cc62d385648e5f0acc169427f84c2097c13f823e89730dec25c85588e5b12e42ca846489c7168427147178e2e14e2395c40b091113ce2d084f28d431a8400e47298bc61b0403d45678b2e159a342c6850ba20072393c455079a11ca392c5ad0aa91c8e08680e68e43115c178847689ff030c27f85af09ad1c7e0348267098a1684296471d86960b4a38dc35709151c661a482d28abb157c2ae47178b4e155a38ac2b105cd1c4e2d6857c8ae3165c2b84509897a1422388c33506e916b62d785ac82130e441e883c28117042404580be8e1f0d5c24645038b2e140a27ec4bd09f91c3615882e08e1712ec27d458b8b1610fa384c069008e130c2cf84be8e0f01840c744cd8a3e12de03484b7099914fe030807a897712ec29f45a58b4e169215dc2bb088d15b62d7856c8e0b16bc27f44ad801201a425485a1098912ae00484ad09551c0e2c285688e03169c29c46ff8012099c255858f0a5d1bf62d286fb8b4e164a37cc4ff03751bde2d384f88deb047408b807a8de71a1c348868d042e0b12138c2710039) (ReplayFast.packedGroup 6 0x114c2e786830d12026c2b085890b72204c1af836306c21a741bd86ad0832105c34987e1048e0cc443b46ad892610a423f827d0fc11a7621286ad08fe124a04dc19d0d061a2427e84bd0a12165c2cf869d0d26053c39a809b03660084064487790da1a323e3c2e30e16044c3e34847872209ac20188338fe622241d5455b881622aa127c657113e11bc43c84570d1e093c2ad47178662084c419866f8e2e0b122adc55b054619ba34cc47f1139156e1bc85550ab21c142d685250ab6104c20c8693108e1a6431c484787860f141c882410d220bec343825305e2085c3464699829a056433584530eea06e22adc3790aaa16b4215424f8cae227c237845705fe0bec17885ff0d0e1a342ad8211042e1a44127869307220eac4238874849f085c348821304221a2434185cf10f21a3c43b82a308a218e4456857d0d3215b412783b7071e1f82456c42907ea110a2adc6890d06173c43c868f0cae227c17d868705e21a3423782a306c20d8c2c086390ab613943818257008605cc2628137028e207c348455b8546173c34186890ab616d41bd88a9866222822c0c6890d06173c43b82a306c61a4c454855b06f60cc414787e104a614942c0842907ea0fdc31c86911157051c3f948a989ca0a3c129487785460d8c20c8417051e1f84198821306f621dc12946998b1216042c384bd0a4a157434c80c8914f0c943d1489f90f2115c23c868f0b9e1a0c344863907aa0f741ed86930d0e1a4420c845107120a8c44f88a10b6e16d42ae84e70a4e0ee4214814d07ee225c3f08211042e0dcc34688a5864a228e15882d0914310643f2842b08fe1f8244fc2a307120ff410a876b0e660e8a44ec4810e3d226e05c80d69133029c17148978b6216dc3988529074e095c09b8895808605b2449c88b06dd22461cb8446911f194c446c1f10c39222e1a182d2911300bc11c46578cae194a443c45507aa11d232bc1f10cae1872442c3430915195e24484070d16122c2078656850f0a1c2454883864a122a440c42307491e5e22b87968caf0d1c32b487f86a2122a43cc87910fe1a2c1a6833f080e195a43fc49b091121f624d885c90f70d2443cc49b091521de272855a90eb1a2c20184090cad21ce250872690e3029c1af85ae90df1c140dc485f83de217a436c45705e21c32435c4a90a36090a433c09b10ce032426c86f70e0206cc012853090d304ec0d948678042008c3a581b290cb07c4334486387fa0fdc37f4861834a069c25447138e2610a242fc1f30ca50666166880f04261c7a0b0c455078e0f040cc816090bb115c17b847290b7085c1d1843905891fbe22b87ee90b302ec15c873e90af19641e9866490ab1f2424a485381fe0dd2428c1a9071a10fa0d5c1ab055e10fa427c38b074521360d180ad0375212e297851d04850ce619c83ff090d2126146829106e514d6102820105890a9629a82a48d8f03141e7871e8d4f1b1c35385e90e3d211e15b84468ed3116c3b44415882a0eda422c395041d210e0318030903f204440f83fd0a2d21061fe83f70742099c25a82af01220b222a2c545067920fe36a801b002200642c2483d86be1252274c6c109d11e3e053878e8a1f131428781f6907720a4163854984f6152241cc32706e9031e01a8033018d20de106820f088d20d6146829106f120ce150833106e509ee163827b059115262588549067920c6414882a905f20a41b343cf840a0804164412d88b60f3c096482d81fe030a415c4c90a9e0d9a414c2ad062a0b1a413c37109450c5e156832706c20c5a3bbc2af0eee02c2412c48301fe1252248c29305221242411c48310430d8c24a481f90220ea410e8516903b206c31c48198c862062270c45709c1206e0f586349033004400d80190a851f9e18587e6902f1e7433448158d2a07ac333481386f21094215481187ee0e2c1d2480f855a0c9c163480d80860322405c40309192026403868c89d30044274480783d6197a16fc2df039518f6008863c818b00d401980c4817b02f4173480590021a42401c36301612006205848c8fff1cc429147fd8812100c3eec65d0fb91fee33a801b002200642bc40bd817a1fe61b782e08fef026419a82c68feb065c0b147f387220f341d647f189061f923f7c3d905f611e23bfc3c1078e066420f412d848e0e443bf83c10332107c0b083eb025a0eb23f6c5ff03d617ea3f5c3270662099a3f4c2fb0fcf0f4c23c47e588a21064249478785f61e1a32bc0110cad133600884cc8fc70fd424747e186c20d8c38f47df855e0b1a3eec01b003200442bb479d83d61a5a3cbc2fb08e51ad617b86e48d63018c07b46ad85421c7a354c4550f2d1a9612383c10d431114170469d837217ac0dd469984ae0b0c1bd466f85f61a1a32bc01b00321a1231ec01b0032157a274c01b09d1133600d80190af5098e29b8555059a0dec108829d04c50a3e14784cd048918861e683910c070ebc1d68285047117ae053814d092d178e22981b88bab01840c345c58dbe04e435186c30bca12b21fcc3f90e3d170611a802f0822063a2dec0e303c916be17182e508b609222d3c19f034212aa2d0c3fb0c91167e0ce81ba8b2f06740dc43c5878a11041e4458f8d8205e40be801109d300642c6440182ee05e428a807a827f129425584e90a5e100409f401d8bce00722c2c5f50b09160e2de85828af7)) (q (ReplayFast.packedGroup 6 0x1cc4380859d09fa16442d6869b0bb60a2c0d98811086e169c2978829092906be3218297052a027c0d881af0c120f2c10882170d6e0bf402c825c8797164c39885910c860a5c14d8737074e1b341c3845b079605340ac886f0ce90c5618a8494920b1b2448086d509d720043958351094504f6010870880130024275813c917f190c0ac83d5117d240e03180f4920307cc32e48ff843a0e8a013c0ef004e017247ec29705320bfc3d748fb85c223de14b8077053223da3d8c3cd0f6123e625a83fd04cd23de17182b9017d23c614b829905da23c247ac6a1079523ce07185bd0382023a2efc14511b910062ef807700de145420081410311178e0d185e291e3117c38647b1852e0a6c22a87b091cf06742f1416f83a205ba140c359068e006a11fc3470d39020e11f825b04fe020c140487f893621fa18dc4550732111c24c831a919f233c0e3807a883b0a8c214431b8732123418d8359003605fc0f383f3083a078c07081fe8f570f4c3eb41bd87f6239a0cdc19b0f5605e424282d0836f06f421881b691df1c0439888b48ec707cc0bcc76302f2088c0cd87ab0c9d23b638280a711a923ae21d842d037105e60bc819b031523a622c81d30f0114fe25284be854b129c152449d8562111a0cdc19b0f9d05560aa87a8831b06343e7422f8316061c1fa81370749063629f822f031a127229fc19b0f5614fa464c66303e61baa29fc71b05a10e6e2508472831b0ac4178818c833705e400a876300ca018400d839b03ce042c3b781ff026a066c0c283f2876307cc332422f8ec60d5c2468223881e101c00d418d82f21d8c0c682230036079c117818b080e1eac16843958fca1992168c76d0c6908be07682d2831b05e400a87630f9e23240a18395026a0b44117801b080a079c0c6810b0a7d0b461ca814305a20ec41aa84050035232600788c891cf07cc33147b38dca07cc330422384460d541684287850e1222135c26b0f651d8e07287628acb027c43485650365239604f82c691c702443ef48e1842e22d246fc0e501e52376031818e91b71c043cd48d982ee061a3dec2b90f7902c626484d501611ea61cc81410f51235e158870d0222232400680be91ab114c2cf469d81ca0c8a146c28d0d3920ee1e7883a907b080c41e483388aa20ca2e0c2310b811dde10287768dff0f5437f477188ba1dc245fc29705360f120ccc8bf033120c6148883090770a4441d483d8522212a2e0c02d0b8108561008214847b10bc41e41d783ae08f232bc2930cad1f8614887e08eef00d43bb40bd88be02f22cac8c70b291bfe0e886fe917b074445c477183a21dc23c6c45f0f1915ae22a856a862f120418b47e788aa1f9a147c039051d1e4622f87909177117c45d478788ae1e1a266c6d109991a5601f88bc84930104124451f812e1a5220ac2ad055e12d428f826704861052220c4410c0521e602781728a4721e429148c582fa079a087c2e105c6111415c80bf01161f5c3bf810f1189234e203848e863f044c18f836e91a311041d648978816063a389c71308551f4e0a287d28b570a8c23e83fb090e16ac2ae837a8acb04e42b2483387220f043bf826b07d620ca0e3c15703f2071a154c3890b6a225c27382a8915b115c45648bb857202ec17546ff88b222ec23c421b81c603d210ac21504361bfa467c1cb021e071a466c615119707cc2fd474f82ca003c02d874e91930b5416982830475231e01e803f039500a60b7802902e1012e025814502e523161f881e8855305343ec428185020aa2461c733074908fe142823e91830fec3bc48bf840a080416548bd877a09223dcc00f02c51dc60ac879107aa11e445d87b90ee205642c0c58105bf0b7c1e348bb82b20b7c2b547b987aa11e40ac82df007605641ea87b90ad60f1c1cc81cb038e20dc087819b009601ea31ec6270c790dce33783729173115445bc3d508f1215622588550ee51c6615882ed0e310f2622d83d7048e0f2241ec2ab086a20f419141358326065c09a48b58592210621c83a28acb0e8442082ad059111a6218843b0aca11a2195c32b06c20dd2459c0b908be0bcc38a48b186c20dca2b2c565074922be1518708915b0bc423c446d85620bc416943ff88ae05c40b7802908da016a1fcc3ff07f11fa622a87e891570df41694725892a1c941ba489f85620bc422b886d0e2a0444169889d86320dba449c091013a12a2446c45708d91ffe1d187ff04a522261ed847890f31c04162487788aa0f3423c447588b207441ed84748f330744443474d842e1a1a34bc3dd060e11e232bc4170e3d16061cb841e8ad70f541e4446d85f60f7423c424f87f60a8c29c874d0aba15aa11cc45108321e6204bc09710be1a5a0ebc23908120a0c246409b85460de204bc653049e025c2ff81d50c71025e43b866b033a195c2298879049e026c34782a308da11c434186890182075c04b88890d1a160427f80a705ce0b8c155835f10ce0de42aa85610e0a13f42cb81b30ba3048c39a44ff89fe167a2c0c09b049621e434785d1048209241da855b0d22085c15182530b0214942ac83789113195c127847105620b4c1ab888c812f195c1278471012d21de12781d10c71025e04f80970d1a1d8430e409b8ca61a1c12788790d1e18e40ea81d10bfe026c33546ad8246008439a45cf85ce21b408888928b131f9421983b68137) (ReplayFast.packedGroup 6 0x156c0e0867a8097114402681f30dde1144026803f05f61aec17b86e105e21b6435586cb0c96112c217842d009611bc1ed807705461b9c29e853b042e1394381855904a60e8c12283f507fa0fdc28d83ef091d012e0068451009a00fc17b86e105e21b6432581d10d96112c22481eb032a147c1928335091a18bc4638801080e066c3b7839d0096111c15c8836809b00fc17b8083009a0744250888681071db4026c449007e0134225835d00a705640e886ff07aa071c2c0404d8c8e00fc17d82f10c8a19040ca83251002070a01fc45308a2013433e863707aa00fc43e8496807f114c026849708a600fc02686770cf2114433e863707aa19cc22580c1085e10b4224819503d60c9419a851f0c3612341fa80530ce2156c05e867a80a7091c087810d03d2020c029825f005b00b407a41e98722202c3bf404d88a21124026864b03a207a421c847a83d30034228804d007e1b6404f864b03a2112420a842f111a1aec124806f0f8e150405384bd018502f603782170ad1013622480bd009a00fc45e8645078a07a41a8856a878b22f43b641e98c7e10bc216849b0e4e192403782170a7a1c0c3f183a2817b00fc45e86410c8a191c05e8325032b10bc472853b0ab2150425e809f0862030c43380c906f6214c45740bd917a00fc322842f085a02f420083cd07a602fc03782170a7a1c0c1d185a10386193a05ec8bd007e1914224847308f212840f58639017a070c1c88447056e06520e1c63f085e10b432481c180de085c29e87030f460e8a0cac8471032102424640bd848e02f422283970e7e0b840e181c1021a0f140f48195083d02f612387ab0efe0f1c1f881c3037e07a408687c4807f114c236803f017a0d2c132c1f10c3502f601f84530c6e114433e83d5089211cc23682bd094212140f88264807f11b422882b1089200fc12585150c9609240e8886d0e420c641be80bc8a2b11b445e8515069615ae0f886168a2b22f42248451007e11b428a83250562112432385ab0c9e0d0c1a988911031145615880bf00b609cc324449783e61a0223dc1f30ddd11c60f58638817f0f541e68648807f11c420080bf115a11cc02d803f0c7d11c632586bb03a21a5a05fc401115a016c05f863e882b192c37381d1111110061ea83d30c7d02fe05f82470e2a070c1e343ff879a22b21f7c517064a22c21ccc36906820dae15b869c854f0bc41cd404d87a621741e982f708f200fe17b8859009a0f4c01f404d801a0bdc123877b07a60f1424b83c707de00f41cc820f0022089c153825a807f00341238859007e05740af81c3106e1f141b5837f00f6013413043c1879a20ca1aec1eb0a3d0aa60f5868e85371c6436d42998d6a1bc214bc1f10c610a2e0f8862e84e70e44223426d83e218aa134c273068605c2132c6810cee0d5c30d41af894601e20b8c6dd0c660d541a2883e82cb0d5c1a183530c7903b615c88f2817f111412382ef0e1a02f418c875480f307cc0f886f10e3618c203bc6ed03a211d41ee87210dce1aec36c806f842e14c2006c00d00de1b4422884530d9a22fc33a406f8896003600686d1035e119a02dc1d108f5003648086d50c860a5c136807900ee0a64134886d08ae1b0400681d511fa0bfc44681ff08ee222423c82e30d6e126c364823707aa02d436282170d9a0a8c20c82a90fe21a2c00b83f50f9e0794246851501ce03b40a2804f0061005e29c87330851003614b829910da1b0448086d50c860a6c00680170dfe0744366888d0d6e016c30486c480b710641fa89010daa0a8c214857f0e6214e420586c8802f00341fa8297053221b436084570d36176c145801705f61adc17b86c505460f0420c84290e2615f42c383630b5a157425b88a106f609943f54017852e0a6447d400d88ae190c14b8299082a00340e8847111f5003648086d5082a126c3628643111a1adc1e083b5001a0a6414b88bb12021b5424d886d12021b54321826d04d219740f5868b091a10042ef835c801b190c446807900de003447b846f0e9e0ffa006c643111a115c14b807900ee01bc14c82eb05c202fc237800d002e016c0b2817087830a8c14b829910da1b0422b864305361b343d888bf0ad60f543648675029a0f0410b844505d6029c0db85050a0e13942ae825301360d8c14744159202122436a41af8c860a5c14d85910e0a06bc36884150d9a22fc2b5814d0cea239c32e4415835e1b442cc85270b3615742c887050c860a5c14c84190c4e074433a865d11aa029c17182fb05ee1adc20a86c48c4f06bc36884190b32149c2cd855d0c86189c362888d082a1ada313c9010daa06bc36886098936138221cc49b08ed105648086d5054610a4453837a87970ff43f041af835e197214ac4a3091106be48086d5035e11842c8870503e2189c38d82950cea06740dd80a7052e0a6417182ed09450a5648086d5035e07c4313871b08c223c4251425d89461c6a0d7c46103e2189c48286c10b261cc4380859d09fa1a6c2ed828b035e0974164843d08720ab415781b310d20e8c09c886284bb1b040d785910ada1c1434d828b042e087410f86b704ba06b41cf8139052a162c1e586cd08fe120442582388797190c14d83c9029a05642cb8674852b1adc2b687050c861a6c2ed828b05320a6c15584150d9a0f243b4814d02b2029c0db867484bb1b0410f821d0b26))) (q (q (ReplayFast.packedGroup 6 0x2c2a1403b8076014a02fc01301c61f0c03d402b88be00ac0e580270392065c0b1813308c2044a015c0cf004e0bf423585930e0216442d6824905e6118431a81f10c2e03a417982fd0c6a07c430b8027049219fc06880cf08c2150c40e845f0eb606440fc802b00bd03a60cd845f01d207340998113888e0adc111829481d319fc22f81bf01d204bc09881fd0226042c17586b5088a05ea098c193026a062422283ed05d6043435a412f828604c40978185088e12341558325001a1bcc1f983e189061eda0f6c1ed111d0b3e3048618852f157c0f8857684670d1c07840e981d2042c077405f8492002c03d86b700be03bc018810d01ca08cc1758011088a100c1f083ac832307340f1819102c500ae01580ef01ee03941ac8685002102ce0e7815908ba07b432987a90396231c20a80b30fa615da141c1cf02b211740f8860903961ea4463841501661f4c2af4027804e073c135c15908ba1e02013c64705fa009a047c40f0919009e013808f041f06bc33481f50c31023e013829708ba15ac30c8461041e023c32f420f8cb20cd425c408f8eca0d0c1a982cf1122111c13a8011003600641074027804e09ac047802705050d6e031858c85070bcc2d5426b85e6197a047c027052e118412e864480fb0a8c1294027852e009c06780d100fa1b240cd845d057a023c233859301720af41ad86590aee19a400583330d8a017c3d280ef04d60c743ee8283006204dc0a5867d8582198a1adc2bd03e61afc2fa85850d8a018c3d280ef064a0c741ad8283006204dc0a582c10dd503b6251848e80fb03b403e82968b4316842bb40ed890a009c0678297017203b40bc84610cfa150a160c2170e621c0416087888cfb002c362805f01ee0d1c1ac8011072e05f425184070cfa0fca368c4030529086610c82c48d93217c40b415f83e61612013c0b9004d01f603e865903d61a1a03ec4670b261cc438084610946122c2448325068e0fd442d807d0cc605760f5869080fb1ff40f58874804f1174463828903960724069815f02ba01f40fe806d0216009a03ec1fb00f6012403e86c9106d1b3629d86cb8ab21e4a34dc1f10c511a5e0f986e48ce31174338428981961a5a047c0b301c6023c34d82888d93038c077429785fe199c14b87448d6f046435b46c588121b063ad807a8d6f012402f868b81ee00c41ac8236881311740af81f903990a5e17f86670172102415c808f03d6147c071829688130bfc333868b081215ea35ac00d01e11a2e17f86670d160a5a355c4a30e551a2e17f80b900c61a2a34dc0cf0d2f04641e2468b88ba1a2c07b87a5019e0f12345c5870d0b101c14a440983e207ac20486308cff0ae405d808f021a22ea0f4c2b9017607a4047467d8932122233ac03f0c691976071808e8c87103c0c740db8022006c06d46278092138608c80d4807f112c01f4235846a0b5223bc28306b51026204851e87ff114437743df83e61cac37842d9844e133212cc04f108505ae0a3874081b700642c1405786ae0b62029c05700f500fe029803f08a619fa01fc259007e036c22482ff02d6075445b425988a2114c33e416b88a618da06dc4530bf9014e01f844904b2014c3098451039e1bb40ac878080a711241ef8053061e22f405c81d1111a016c23b824905c60e04474816b01b50f7e0e8844900a60bfc05c83ef08f20ef61ea83dd0491014e01f84490c860ef402981c2877b00fc0e8864307aa112423c42598c9a09641de862707fe0f7a216c67511590ffe18781af0236226a1dec2590936138412c849b07790f7e01f8748877b00fc22481d303e207ac2fb85ff0336122c1438489068e101c21642598c4e00fc22483ff077a190c17f80b908f20fbc1ef82590082036c01f864308a207c40f5862f012e046412f43bd8c4e112432e82ff017211e41f783bd039519d645983bd11d119ce3d2825e8ce3231c12f465d807e17e21ffc627007e0ffc224864305fe02e43f7824907dd190e228861087ff0ffc1c883cd10ee11243f4883305b6111a313c03f03a617e2139c2b104e50f5e207835909190f1e17a83d7048e1a841e3461d83e61e72304c1f103d618722edc1f30be916ae0f986dc8b4307ac342459983d61a322cac34706b21fea2c3c34706b213322c0c2bd02ca05c22bfc15700f515a600c801100360072130c019003600442b941c186aa07020b4c16904c1145636b806f0dbd10c636b83510c5110be2458407068e13a21d7c391028e0eba216c01904ea004441b43778562235c1734281864a0dda006c00d05010c6e006831a882b0034467419b801a066a204c00d0ec5088e006822282f300340bc418d801a06321f7c00d0f8d004600680108033003400c401b801a006a1e2c00d0b290dae006870a86d300343a1425f801a1dba03dc00d00f508c600686f481d303bc07b831d01d107a608682e4838711841ae41c184620b620d7c1f1032b07cc319410f89160a1c244887f067e101c31e40bd82fa0592041c09f018501361af809a807f112c01f874508960d74225803f009a07c43188351091a101c20784cd06d20daa026c03f08961b8c02686cf032a01de2518882809b112c01f86db0e32112c01f86db089600fc0d7404b86860d4c266403f88a6012c0f986810096114c01f82fb0ce20bdc33c82f10cee114433e86370ce610bc2168195064a) (ReplayFast.packedGroup 6 0x165407b87a50197045446c807a80ab032c06788d900a9003e00786468223115c23682d50452092443682e7022222720c6c18d05660ad410681e3038205f400842339122059205ec2b3056a039c05e817d091a103c31e40e783c6039c0f3405780ae0d5c24682850df60acc119840704e908ce37d870f031a03bc159820d081e101c008421986860d4c44887dc84171d8413241f986aa0d1410a400f801e18d2096c7050b5a06ec43887a681b312e435f400f85a2003c0fc80bf8ec215aa028c5010b62167c2cb8493014e053420987cc801f07f41688617001a03640fc8051001e18d2036c2170a46094a007c63706be115c3de8363017e18fc0368401025a1fa4123800f0f8901b62e186410c96082c28284e7103a066c25985430a3a052c121806c8417192c22b88d5014e0b8c1728241056e08642da84e70472082c40e42198c961fc404b85c30c76190445082771032066c0be84070a86018c0c540bf8c6e19141af836306c2170c31d8641046602fc28385030aba16cc3c981c98662093205fc6450b8618ec32080bf0b6216dc398855d0f2612dc1928219091a1fac10b83f5109d02fe22b863711aa029c172844505c60904473814d0546170c31d8641017e085c129824d0a4a0cc436540bf88ae18dc32480bf03920f0c1f08096849b195c34c84928467092c1af85c30c761904325824905c6029c2cf85070a0615742d988a90f25014631a80510c2d08be21584950902195a10cc8010c9101460fc80d900a219140068637043208bc28385030aba16cc409422f8c7e192c111c8d50bd6239a105c20b0c91086631b85c30c76026c2aa85570e0a16b439888d5085612540538433086a120440e8717033603bc32b854301f2002c0a580630c4e01ec3248177045d0146322800d083210ac2d885b70e6215740284161855e02ba089c0950fbd014640e8113033603bc2a1814b00c619241c485390ef20e8c31f813704220144018410b8e4a0dd421a866e81cf042c07340cd83e6197a007c2e1019a111413f800f02c1082e0cd814b041507261e6839108ae165c0a683c30636126410583ab005e1fca077c0e30b7a079c0be8177039203bc0788065068e006210ac0e3118a00620a5c801068e0d64031814b0f060042107c2411131036606c863b0b861914326833508ce16442cd85ad0aba07b6388832b06f60d8c14640d981b2185a0a9c5ad0e0a054a0ecc4650b261cc42c885ad086e10ec0d281a708d2124c1d383e50429054e12387c5014e088a000c5910e0a00dc2c98701000213140dd8861087a086206cc2d1041e00340ec81f90c8a193431a87730b22164c0f587050c7223540f480a702a607b431f819b01b2150a111c45b036e06ec0a684370eea124c1af841311e9036602880d8841f003431b41f983f2185c0fec1f10c6900de01a8037036d07e617981f883f7125c32840e181c203c20fcc2ff03f20b420cac737032907e617e864d0ee618d423885930c8a18fc0a981ed8c92066c0f4854300c61d941928359068e0b0440c81370f0507a605a81188003166c2ae8000839b11f419c8656839304140ff40a5895e133c05241c584f20b12000c853098a12cc0ab84d3000202ba0dfc0e50465065e244840f085d065610b873107520b041d3827d064e0e2c0c9c38d11d6064629784ef02a1058e031868a82b7018c07b80ef00620c7423b41578b261c0429a85910e0a12a443082af0376021c16341538eca0d641a386d11031050e10b873682330ae432e40278296210a006c02702320032099c62d03e2198a08cc1cf00fd044e1fa84270502123201dc39702250036013800d03a600ec22c847907a611640e980270172046434a81ca8077074c01d881b012d046622c81d301720fba06bc1f10ccd003631a81eb0c720b4431a8027001a15aa069c0eb03d90126086831f03c900363ad848508be02e40f4800d06d61024020807b023203540248179041500ee22f80b907de04cc0e581c90492056c0fd803b01b101fe22f80b901b2035c04083c480bb0594314400d8eb6117c02e836b001a01040fd81f900f600ec270407586c220e2036c2390c91017605c845f04921e341b582e300ea01b408a831f01aa07343dc805c804f0bfc013402b839e1684005804f01a605140ab816c804f009c0158661017201fa02ac055028501fe13685e700fe0aa2069c04f00aa034c0a1c11500f501fe0e780550eb201fc0fd807a80ff073c02a875b02a5009e17e807f004e0bcc0684027804e09240a1802a80ab01540b1407f85fa01fa0bdc1f102f506160ca861882ff07cc2bb407f80fe00ac01382490286083a0bdc1f50cd101fe17e807e82c7046406941538dfa15fc0e2412f883210aa03fc0270056058c03f812f0ccd0526249841b0fc101fe01581cf0172117c0e58153029a009c124867f02c60a5c02780d3078a01fc0bd81490ead05ee14586648293118c2c885930b3615b4380855d00ee0dd41bd835f06c20d8c14f82eb05560b14108824d042e00c41dd8149071e1a9a0b1c249028702e422f81cf118e07240e582890cfe054c0cb80d3009e015436085a0826b1cb42d9413383961fd40e4413183e61afa015c02b05fe1932097c1f105fe18c2089c17d07e503a63d2807a80570b4405c802a801b00340c840d18d36197a006c1e302fe00343b240538026)) (q (ReplayFast.packedGroup 6 0x160c203817d0f7d025610282010d3e14c43004087890a07ac28f81791002052c1ac8347042a15ea013c0350bc2020c2dd400f89020d8424a400d87b20ecc1d6822d1089000600087b300021984006800f004e021a044c4190ada16b42c440878002003402cc1f104ba18aa006c0010cc200041548001010e09b4000800d001e0164077819b003a051403187830062089c2b480e5068e03d2043c00d0002003c0f881eb0c561a3c077819b003a013c0a2814b019d01e61ed840b028e022200fc3db03aa21e200bc2b31115000600b8001001e007c0ea805589421c8200fc00d0002005c179800f00aa1944333866903ea186423e865b0caa171c2e482b110be07a40cd8577003e013c0a28063046a00c433182110456119c42a85910b260d842d6812d0e62124c21d81a5034e055c1f3813f07450156000800d002e0bcc00784970562127c15e81f303e206bc30e80790bea066c0f48585009e0514031803104561dcc2c8870511aa029c06a85af021a015413480f4802f00040078027002d0156083836e802f000400b876506860d4c34287dc802f00040078017004f0c240ea80b70562115c2e74017800207c43b2868502c9000600b865f002e00042d54017801e005c000802700aa003c000801705fe075422b88890cd2196433188b9049e199202ac1f103e6000400b800f05fe009c0ea8457111218cc30e81e902f216140278063028a00c411b82850f09009e2508310802f0004007800d002e05ec3a381fb004e1dcc2c88705035e07cc30e88d50bea035c053804f00c6051431380cb02b5005e0bd81fb002e009e06086690cce18642e386550666119c043885f0b2610f40d381e903361c041628577012a084402780270cc5005e0c2861d01ae002c0278063028a01540c2861d002e035e0f4819b02bd005e0a2815a8003005c32f81f1000102de1de873c8003000417f80170c52003c000865f016e166205ac88d0cb1005e000800f03aa005c19a81f105fe22e422b888d111219643318793042e15542ab85ad0e021ed41ca4017822a003c00081d505fe22e407686650c32075420c865b0caa171c22b888d016a222432c86630546005c10b838907ee0ff405b80d7012e15dc24181a30fe204842d885b70e6206ac21f8529074e0ab412b8267004212d2076c0010386003c00081d508ae11e41de83d51112223408a80b70b7e189430f86230c5a18bc1518419042e005c1fa83fd091a0c9407680a70b3e140c2d988a081db0b9c17182ab06be0dca05bc45703aa11e41de8049016e00f405a848502f2035c106826f0ff1035e0a281c080930b9c02482e2814b0f6c2058147029602260eb83b28003003c08a800101121b6c242865f08ce16440f587050d1a23540f880a70c5207a40bc858d0016013c0a280630c4e032c06a40878ee616442d68705006e166c2ae85930e02021a044c1150182022403b86670ee6166c2ae85930e0216442d687050caa171c0b080870eea0d840f1408782c2021c0dd4095887a069416382c5043e0292044c0ed022a035c318800f001a1aac044832506ba1aac242809502f203bc2bd804f028a018c018808f046d028e051821f0e960212044c0d70c62022429b8555022605840ae8133021505760ae88d482c30d8c1ba410b8a0616cc37485ef0d5e1af410b82c5055a078a044c6e901ae18c438285ad11aa02242ab8701022605741b188230216147c10b80950d7905762f786cf018208a2044c70511aa03040ae870511aa214c2d685ef0d5e022418b81e282bb214c2f786cf045103b608a80c100ee1dcc2c885ad02da1c1446a80370b3615742c987010226090a042c0a310d10006042865f010a199c08a87730b2216b438280370b36157404286550002186419a81ec80030bf404286590caa04543b985910b5a05b43828593001e003406086ab0cc6085c0ca80010ca603b40ae4001842e1dcc2c885ad02da1c1401b85930e62120c2f188230926048c1f38001096e1faa0aec48502f203bc2bb41578cb20764331408782da021c16387d502c1021e0b6808704510216242800f001a02140f5868d03e218a40bc80ef0b1a052c17e80ec82670d7404ac059090a05e4077857b028a018c3c185871206039416c8030810b0bf4042800f001a025424281f10c6207ac28f817901de15ec076c04f028a033e03180310f2a08da04ac4a307bd021617e8115090a003c00680c103e21dcc2c8870511ce05340768265010a07ac0674085826e1dcc2c8870511aa164c38080c102ae021404a82af0592084410b813302ba05e412c855082af1dcc2c885ad02da055a132c7730b2216b40b6870511ce053446a859d09fa07c417e819d03d606cc04a8265019d05b614982910855033e24286230d0e05e4077852d009e05140b180cf02d9099606081578ee6164438280370b3615741148363013503b63b985910e0a239c46a840b04ca048c2c88705006e166c2ae85930e0206c407683250226214c16680af004a055c26842658b221c1446a80370b3615742ce84fd033a06cc04a80ed064a2124121c85304531f5405741e3851a0dea0cac731032902d60ea8457057202d423c83bd05cd07060ea81c1009e018c018888d0c8608da0e0c88907b6102c0a388d0822b0034328800d0b9a121400781f10c3607ac335817901de15e40a280630f06) (ReplayFast.packedGroup 6 0x7c40f58097000e14042b784d90b6218ac1eb80270cf2235405580ad033a027c2f286a30d86191c0248313068e039411e824d100209ec43385c50a8213f439c40498336179c2b482150092051413840278c56027c2f3825f00c2009a024c19b0bce15a410a878300c609c2021c40702fa0622012c3dd00b5001e37b800f000607c40f580970002183404f86a30d86001c33c819d0e7200942dc84bd0a12056c46a4025813e13fc04f86f70e721c0431583d70bca1a8c24280a701560094192848d1002101c36f856902720c4c072823d04f60cf409d84b50a9500960cd802500c6046400e4007801e000c0f8862b03d6025c000860d013e179c12f8061000e16e42da84bd09ce009a019c34711bd009e22c80c30c8e029c0e881cb029a056437084190fb21b7c0a38896800f07c431585e703d6025c12f80610e021bdc1eb809f090a0094192848d1002101c36f85690226039409b823d01e6191c28a808103a2001c35c40258e0202dc1638137055610d43c184950ad20d7c11f4003801e020c04f81f1000616fc312861f004a16e42d885b509fa12f428484e7018603240138137035a0084019812d0c3500ce30b80c9008607443b8811502e618bc0a683db08321f6431640258c3e18942df80a50c3e16fc04f86f70e0200cc30d8739013e0092019c09f0e02203c30f86250b7e185c3b8862f08321f94215843508fe0d8c13d871e800f0f740b94003801e020c0f5809707ae027c00080070092000c2dc85b10b6e13f425e85090e02157406180c9012a20d401381ad004204b404f80c9106a203c0248033064a0cc4400848d0cf6101c04387fa804f027c39c80848007020c003800f03d6025c1eb816d013e01240018026809300d427f85ca8007027c1018003040219b41e784ff015a150429e84bd09ca032403e8708804f05b4052809f0dee1c040a481ad004e009627f80ad013e203c0b681c90049009e04f880f02da0094192833110021234126867b080e0d8c05487fa804b05b404f810b058e0b342b08435004a12f424984950192105c1b181990e11001e007808303d6025c1eb809f000206d422c8027000e16e42d885b7097a1c042ae80c30192025441a80a70086021409b81ad00660c94198880109161234203810d03a205cc1de846f0091043604f880f0c922064043c0e5010e0adc1af869c806720d40b0810c800f05b40da809f0066001c1e785410a7612f42ac80c310260d8c058403382da00cc052c557029500e619882a106f500ce37b870102b9009e01c8033004e137427285c303a222342eb80a50546095410b85e882bb027c0b681eb012e11640cd8149026e06b40ae81d1118e097c03087070f06102c0af839d088e0aac298827b11421b9c10b888d0d75057e1ea815902dd057604f880f02da0f5c0ae8325066220042468649080e093440c836301530394054808682bb0b1c16682ab086a111c3f28493092a192c20b83910fc20874324415b81921ab40dc4157849a0d8c409414b80ea0412042c09f0dee1c0405b81b302920cc42dc85b7097a157406180850191052640781b30f3610dc3ba8331092604fe1b1865682671a6438f86570716132a041c083001d041e24281791002052c1ac8347042a160a041c00103d6020c04b41059026033c1b181c8810707c42fb808301b71234207840701b603940df80f500c2060c08f810503c102de37b88da810702dc2fc400f801e16ac00780010e9207cc0d7861d013e1b9435985f30da61bc423385910b3a1c1425e80c30192041c0d68021010604b62e881b8810707cc35985f30106041a086c021013e0b34086837a810707cc3408137013e119c2c98701101e166c2ae85910b5a17cc35982d102160cc404186eb0bea1b4c2f986b304be1c1c24c88a10dde11740ac81088217027c40780ce820f027c23385930e02167425e80c90186166c2ae84fd0e7213e40d98331010903b627b80778b5a0932007c077001d02a626b84db0b5a15644094087813e0324061813b0272021c2db855d01361c2402380a90a7d021e09d823d1026042c2aa400f81da1b6c37185ef0d5e07c431880870dd2041c007813b0272000430986e3013e17bc35786cf101e238c16684ab043a14bc1f185870ec9041e07681f10c62021c37480010c261b8c36d85ef0d5e041c007c5370a7616b42ac800e820f027c2f786af11ca0b343c4879b055610d410e86bd09ee13ec2d684df0aba030c1ba80a706be1da40a486ec81db03b436b8077020d048621a847f1075045644a80c88227027c2f286a3036610dc21e827b0a62087c2d38547062a0cf2083c0010c1a119c2ce85930e0212f42c885ad013e238c27c88e5059a10d415680250bca1a8c000860d0d561b7c09c84ab0a9a12544168366810b041c042410d84a21c22076c07701d9021621e819f034214c401184a9094a134428c822104a2200c1bc408388ce167425e87a10b261c0408384670b3a13f404f81b3027202142cd855d106a12f404187a10b261c042c885ad021610d44108776821701bc2988047073e13042c5847f0a2d041e21e819f034201bc298821f0952130402340ed8002119c2c98701012a167425e802701af166c2ae85910b5a003e00780cf82c2078a065c359068e13a42c784070315017e02f80f700c6160a05bc48502f20d641a3821501b6)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc32880cf01be19941ea84550cb6171c32a83fb08fa008424987a70826105c1af80eb0672121c19685170a3610940e680ff048a0bdc07c86a50cb103e610b87ff04a610ec174852081d70d7c33285c70caa00842d185a90a4a14ec2b3842501d603b610b878b04ae0e8c45a8045071a024400440eb8ca21964185815281bf0fec23e80cf004210641c481f30fca16c42da873109ce149c29c83a3047210a432c821104820a741ee830b04b5037603e80cf004203740f981f50cca186444388b9070a0e0c04b40dd87f611f406783b5071207cc1ca85b90b6216d425e87310b4a139c46083a3090e1f6c09b82c3029a045203ec0cf00fa0754466407d819e008403e86150cd20c3c0d780958336046c06e804f012a161203ec0cf004207cc0fa85fb0c320c3c0cd811b01ba025c027807d0aed035e22b82e6819f008416880b505a202c6058802081970d34207848e816f0bdc39340b5893607c408740b1893612242458287080e0cfc3ee40a5836e06940a840658436019410a409b8402081c1d14097833603dc078806301c615da04ac0e300fa03c2043c0e300fa086c030c0f100c20da203ec341069e085203cc841059501de3d2867080eb1f943e4844c80930be43d740398406081c1db402785ee22f2010c00f057a000c330400f857a000c0008027016217ec2e386550cb6003c33384670b2201d404c8091013a01e40048331057e049c09480490b15003e15e8003000202c433485fb004e196c32a85c700ee01f404b848300720c9419383311002198c24186350cb619542e3800f0b7216dc2da84bd0a12157429380c90042021c1b1884d013619440e880b4810f1c7c32b870907ee107201cc095007101de15e8003004e00042fd80b10cd201dc32d86550b8e024404e807d012e120c0438325064e0cc415f88010cc6002442885570b62055a043c4830e4a0d841b18091098a138c44980df035204940ee850d0a1615742d880ce80fb02c415e80030cd2009c00085fb00ee18641eb813703b6186432d85c70cd2143c07c80430fba0d1c03e40778c6a196c32a85c701320cd403b80950aae021c01c407588ce16442c985ad0e0205b41e7807480f3166c2ae85930e02032c03c837a80eb166c2ae80750b2216b4052833102ad02962c987010f3e032a01cc4c3097e1c941b080390aaa15842ab85ad097a1c0424980c9014a0b3201cc7930072055c2dc84bd027a0322058c2bd000611f419985c70162199c06584668163121425082bd00060ccc23e872506c20d8c24280d6804f0af4001802701d602da01ac035016103ae334833308fa1c941b083630942035e06b866908fa196c32a85c70aae16941fc848681af19a419986550b8e00e43c980d70cb21e1c33140bb857202ec17240b78006009c05b40d788fa1c941b083fb001e1d4424340cb8e4a0d842c885930b3616b4380855d0a6a033a05bc6690b8e1954333833301ae119a054c5490f3d029610080230cae084c023409586c605843928557010f1c043cf408582da0932041c425092501e629a8435038a0126241847f090207dc2898266804f000c33080490c6a021432a85c7004e186404c833500ee15542ab85ad0e020b3410880790cc61fdc407821d086a003a03cc3db0816110a03bc335013201d40b080390f26196417d83dd00ee135c4068262804f000c3308635010a196c32a85c7004e0c94198832700f215542ab85ad0e6209340078363100210cc21588810cc501e60018661009218d40428027064e0cc419280eb010e19644008663012a025c04185b90a12196c32a85c7111a0744328884d00f10256330865b0caa171c24281db02ae16c40fb87310a22204425840878006198431a8085004e0c9c19883250cb619542e3809b06c62004331807982ae1c7c2d887311021009e075865b0b8e121401385550aae16b439880790496020c0ed850f06c610ac3928419084610cc33283a50ab6198a03cc6590cfa01e4205814711b9009e32d86550b8e121403a816106ea00e43c9835f0cb202d41ee82fb03a2115c32880770ac6055c28784c50b72068c40f85090376198c053802680ef196c32a85c700ed021600186610cce1dcc2cd855d00ea16442d6865b0caa171c08240838cb2025c24187f108ae0bec2498395092a215c02dc413048e1f5c1af86a08093000400185fa801f124c09f84948007003c00185aa801f000c30e80030d2e06bc000800f00061d2404f84a103e61acc36982d10092125c0ce84ff00b616e427e84bd0a12056c39c405b83e6067404f84ff015a02ac36985f30d66016c39c813701061bac43481390959020e22b86d30be61acc3c383db08e61afc04186ef0fe60ebc1e08621080a103410882dd05b600440728323064a1b3416640838fca10d423f84810e3e0cc4366827a80b7027c27f80ad09f612ec2ae880f02160cc40764049800212843a482d10bb607cc04f845908ea0744375879908f610641c480490b7216d425e84e701861e3c1dc404983e61bac36985f30d66097c02481370baa1c1c0be841104ee2282001c0030d36000c2cc800100060f5c02d848d080e13a407282b706460db403ec0e5037e03d4030811e80b7066c1a380cb042a0d6a024c4190fca2284150847f086610ac1e588c30851009e172844502d5001e192879280070004001860d001e) (ReplayFast.packedGroup 6 0x1e2024c03b004218d4328865502da0dc43b985910b261c143988037096e154c01c86650116198c0248495085608bc219842311fd01263b985910e0a00dc1b8804900a21204041405186be0dc43b9859102da1c1401b84b70aa600e43328049055a0cbc14782f9016201b432c404982da20aa01cc41900fa1f92015c03900a2014c024803b00420dc402f860903d60d4403b802a81170f4404e40778d06147c344848501762012015c69302b211740e780b90f221cec015405f8072014402981cf001a199c329848308ca16442d6826b072900e6010800d0076014402480530152073c02f80390ece022c1a8875b00ed022e141862e807311942c885ad02da15b42428371083200e405d808a80ef01dc2f680e880bf008401d8051009202aa029c053103901463f6803b009217dc0108351001a184c3008607090a0dc42fc87730b22164c2fd85ad0e021cc43b388010c1e02ec3088159019e10cc23f848100a206c402f83a70462085c3e085d880a31804303848500a1033e2fb84930826108c06781b100be1e2c11887c10c09033e47083c90c0902ee3b985930e621c042c885ad08320e243f28089085611fc240805103620e940a183fd1079017e0cd805e816f074c21640b388a203aa058c45302a5023622f82de811311440444053809200ec24280210bf2185c1a8817900a619ca045c485011a0d440bc88010ce6004c045408d8ece01bc316834d067e102c31e817d0726079c07383f3011a1f4421040ab8c320d4408d8096815318c41a880a58be219ca04ec39102d501260068021013a07f40f88667016611943328591083202242d6842b04820d7c02440a38cc620040a3834d067e010c3ee409d83e217ea04ac6b10af1022e005855080df2004316403b801a00841b8803b0be61acc36986f10116119c2c8859d0b2616b425e8701012a027c0f8805b80de1254416805a812b00ec334409180420dc404c8091015a13242a7882f092a08bc19d879e81230264061408b801a00ec37882d10042185433481af0c3a05e4045868102360be423281e90b221614382804f11aa029c06a408b839e0be404a407d885612041b3403b83e611f4168803b005a119c2c8859d0b261c142d684bd0e021cc42d284910f4e124c19c8413082e01f4048809d0caa0e54045814d02b219440db81b9034a1cd2045c45b0b8e19541e481090cb2198c10b83fb0f160e8c1c6800880fb20b441486c6807717ec3648021001a07d4333847d08ca16442c985ad0b4a1f9424984130c32199408d8097064a0d041a784870fba0fd401d405f81c2017a037c47f0902014202dc8310929014621a80a8805b0034333401f81ee018c2bd400d801a0144010801f016a126c05b8664803f0034067805107b6008400f802d0dde06bc30e8147075e1fcc1428405073220fa016c1f3003f0034067805107b60084332866908aa0e440fa861910be05540a383af0fe60a1420287dd0682039401682bb0aed003603e8021016a007c02880cf07b6008403e813103e606bc30e8147073217d4006840d080a20fa00fc0cf003e016c0e880c1076a092c124807d019e01441ed8021057a115c17b885d0ef606bc0a3806f088a0b9c170808b07020df4078405b8042014406783db00b5007e03e80cf003e07543a4401f8042014406783db049601f415e81f30c2a0c3c4448147003e110203ec0cf00a2008403e83db10f901f6067805107b6008403e86690cb207d430c885f028e0e642e4800d081a10143ee400d87660034112821480fb0ed4067805107b6008415e824b0492115c17b885d0ef619a40fa8619028e217c037844505c20e041be809680df0eb4301840d080a004202dc45705ee11e2028c02100a202d405880518d922324067802100fa02942f986b30da619a405d86ef08aa0f54013868100a210cc21a847f0902016c35f830b0d521f9c03780a301ae10aa051c02106be091c35283c7077e059c3bf83eb07e20622037c413048e1a941e4837f02d1016e0ce809f042e01bc05185370a8214f438284fd0e0606ec0d983a3015604e447c4051819e0f5422a802100a21afc185805b01af16e4284822280b7124c02d849480a3067422a809f0da61acc2f9821701be12541af80d705ee014437b87010ac9035e22a82f711de014205dc09f0da61acc2f980cf08c2008420c80bb0d02067406b80dd085616e42da80df09fa142427381b310d206ec11c8139015621aa06ec48108fe10d40ce838908320ed404f86d30d6600841b8835f0532037412580eb09ee14dc2b1857d036604140f883fd0742129c2a282ca820b0e8c214821d054903ae3828089041e06ea06ec6bf049201bc17188ed0a6d035e0ce83890da61acc2f987e50b7216c42da80df0a1210fc27386bf03760aac11c830b014e090406b40bb8832027c2fa86d30d6617cc230837108b2074406e86bf05322194319819b01be1f94215835f0242097c05d85370b0a15b43e9814d0fb5037e10b809f0b7216c427e87010e6201bc45a843d0ac903761858024814b01f40ed80cf08fa0fec06e81d101be07cc32a85c70cb6194407585b90b6216d428485a50672121c19680a5020a02b40dd81b7087606940a884ed09e6145c0ba83e8820b01a409984f502ea069409581b881f30e8c4278192814b105c32b8517015a13b405281ba81d7)) (q (ReplayFast.packedGroup 6 0x24001871905e2227c1248457001a0ac40f882330ebd003615882190ebd000e001800908ae007c229800d0052197c1b8849b05ee21f41de877b03e210c406588d309d1010e002803a800700240218635007e000c17880be808718d401f800d0e32191201dc65f007e00a201cc49b10f6122c1438489000a0cfc20384e88053000c32f401f88ae00a401f8003001a007c0e88676806b0bb438e40098e8e00d401c800908ae00ec1e68043054e1b72021c00d007e19a201dc3ff001a1b741788046807300d400480050dba00e41ed8457007609cc12440398c9e00d601c80350012010c439804785620442021c2f1006900e60f9803880770c0c158886d1156217201cc03505a200de42f81f50076186201ac1f3005100260048033008e193c01b80c100720bc422b80348073074402a4037808e00dc019864f06ba0c0c0f88633069617d4021819b0e3a0ad401c8584809f07c438e8632808f07cc01b4043831a1c7201bc6690066002406081ef03ea147c17884570c6a186401d805503a200d601b80348077066c2e4830306961c7415a818d0aee00e60a2806303be03d201bc3bd073500d6178845706ed00ce014803f001a16aa016c40f080e1cbc26640098012199c01a802d0066184c01f8001060a07ac28f81f100ae18c201ac0090cce0d740198009005a199c01f861300020d240f880a50c6100ce0048746805f00bc104402d801200ae00286da80130024015802d007e000405a81af069611b2016c033000200b443d8668806711442298665016e1942016c85f03ea186408d834b012d00ae0048029007e003400081f3016a1b72014c0050cbd009e20c82390aea15c428485b311aa1eb421540098bf6232c30a803f001a182c00481eb0bfe02d40f880db0bed00261ab800880471c6c004c1f10bed00160028023013e00240f880368013008c004835c8047001401380090046112c23380210ca618d424185910b5a124c20984950b3614a42c987310e021c1403a86650b8e195421184250116198c0768659005219442f1814d079100a61af845d02b200aa011c667001a114422986650ca218d40e8815907aa1e440b78029028215da004c027090a00140ed80230012112c23380210b22164c38285ad0e6200dc0b6809f0b9219542e3861906a2025c40082310cc61d9c328803903ed00260168449007e114422986670ca219940048675005b008c0138021001a18c4016819b006a00cc2bd40358be2021a019c5f1028a018c0218187031e05dc207823100661332016c00d0c99008e0138005013200ec22584670b2216742c985ad097a1c0439880c70192030c1e781f102da0244016882d092a10ac21a847f09021e7c211827b0592129c1928023097e200402388e10cc500b604c83cf02da00b44718034807707f40f88667001a114422986510ee2199201cc5110992012402f80ad098d00de225800508ce164c380859d097a03141e780050896119c2ce85910b5a05b42c98701097a00841b88027090a016a015c24705ea23d2013c03b007e1144229844b0cce194433286350f32009c250400983a2056437f83d5038e107c1cb808d11710016002844b007e199c015800508a600fc32881d3001100ae002803f0bf5007e17b843880130bfc03f40058042007c01c802b001a00ec1b88009102a1dcc2c88051033a1c1446a8053059e013c1a8880111ce05342d6816d006e164c39881eb0d261a4400280ff092a10ac219841308460f243a683a280a716b420c842b06be0be40594051803e00340108371102a00ac3b985910b5a05b438280370ca6178c3ae8825000900ae015801f0cd607ac328404f803e207201cc01f0bfe00ac2fe800d0c2600841b887730b221c142d685e30eba209401c401f807601a4010835100ce046c029800d0056002400f8371057a1dcc2c885930e0a16b4398803702da014446a88e7014e053403680ef033620040278551000a03fc24a842b0866104c20c8423074615cc10b83c90a5901b6077819b0d62150a028c11b00a1013e08d804f028a0c340b1406980a60084006803b0056002400f87730b221c1430b861911ce23541b8806900de18b41a6833f028e010c31e4069829a1dcc2c987310b2216b430b85bf0c4a001407f8495085610cc2098419084618bc1d183c9042e188a002c5ad0009019e00485f70bf2014c010800d007600ac00f8371020e183c3a985910b261c142d687310bf62354473814d007203fc24a842b0866104c20c84230c220e8c1e482170c0900e62d686070b76001603484b7099213c42a984d50072054400280ae80a7008401d802b0012186c2fe811b06a203bc0cd809480a318641a88096803f184c318811b06a203bc0cd801e8013002406940498b5a1c1407e80fb0eea06ea016c32f06760212004c1f1005a04d4016802b0bf600ec010804900ce1dcc2c885930e0a1cc4029805101260284328865500be1dd424a842b037210cc21183a50246002202fc0ff00be06ec1fe821d08760e8a028c0210076014c3b985930e621c042c887050092014419d86510c6a195402f8775085606e420984190846053433288e100d9014e051863480a31dcc2c987310e02164438280510ca2195402f805280db0f2432c405f82da0d9407f81bb036e10dc0d284930fca105c0c840538f3e1252028c21d07fa) (ReplayFast.packedGroup 5 0x3940124019804e03e2008c0190036004400e403f80720b4a01ec02d091500ee22980488043045c010403985da008201bc385004100d61a5802080670474010402f86a20082016c349004100ae1808020804f002436787730b2216b40b640218cc207cc330802100120164372402180421b5a000c001005d00960008024803f000403d401d800600740bf8584803b15dc0f88001090a00142c6820904e2160400f802d0039007e00080050b1a12141388581006d00562258002801f00cc00740138116003a006c891001d002e22d800e800f0e44007400180060004035807300e2001c39482ed002600ac020803d05c6009c1af803f036a21540ff848303ca1be2003c2bd00750006000803f000e06742e44007802a002c0098039006a0bbc2ec803f089e0054233859b0aba002c009801d000e0054009800b007e007c2278467006a0bbc2ec82b10b3615742c88705003a010c01f80410ba6177401e800d0bda116c02682ea80870054009800b006a0bbc2ec803f089e119c2cd8529003a0b5c10882a304ad00d601f844f08ce005400580130072010401e82e306be16442d680350e290006000803f80e601c40358041007a00fc001844b008617d4002872905620bac3b9835f0f95010e01e800308c201cc038806b00820014394871505620bb4175836f06321d9201fc45f0b9900ee00a800b002600e6002858c806b116c097800f807618bc1d886ef000a1b6433281eb0d26003c3708349091a103c20382610bda00d2007c00307621bbc00786d9007600e43174021807e0082007c3710cca00fc007403b83e21992000c44f000100e61ab803786e211843b2403581ca0092019c45b093900c6002860a80131184004402d85da228a015c2b1006900a603180310b8205f40c3400d808a0032013c3210e45009603080f4803f004c0058582801b06e40dd814f0e69000e001801f001a002401440038012000c00f800d06020d24016848c803f00243a3400d8056002600182fb00660ac40048719113e091c088800305f600cc0048719113e091c12082b1003e00340f880250df618b2012c4570562009c37d862e801b000c00682fb006600940048719113e0904123820b003f196c2e386550cca198c01c86608013000c006801f07ba002200fc003001a00cc17d82b1003e07cc0274033801a000c1ee8033000a21f401d401f806e19a2006c003001a007c18382b1113e090412386470222192c31d85c30c82192401cc239011215c42be85b311420a841fe876a803f010c006c03905a10026250879680070024001801f001a00a63b286850095007e0018009000a0a6a006c02b0007))) (q (q (ReplayFast.packedGroup 4 0xa40bb8026803f16140a282d0800318740f98045057a07c40b8817d001600d4192819b0036161415880250002007c16a402580c6061a00fc2f105de0364378401d800a004e066865f003e201c34686dd00621914017865f003a1e54403868d0dba197c012819b0c8a163c00884070025009640380250d1900c636e800308c203444138196803f07c4005401d8282051400e81f10016038c0f381770302007c079401383ce07c400585df01c60072004c0090ccd003601b8016801718640f980090c621dcc319800d000a18a42c98731001200cc316800b0712209c01c803c801b001424480310915002e30b800b001218c430c87730b261cc40028629002618b40d78609017a00342238165070e123404783f5008618f2009c619002606ba019c185000a18a40048032808b001436e4031880e0172011c5fb11961854022800308c200c44138022808b23340188021080e00b4047801100620acc01682d3007200c2021c3a304221df201ec02d0042023c1fa840700220e8c108803c804300b4246401f8042007a020c2b1007d00ee056803b06c6040201ec3430a5500de016877d007a08ec01b86b0803707e400d806480671cac40088270059007e019801e802b00543d3402581ca202432f85ab118a00941a3835909d1009e040801e8037) (ReplayFast.packedGroup 3 0x112c00f80050026194417984650a6616442c98329066e229438287310422005a012c021001a006c225800108ce14cc2c8859d06520cdc2d684bd018e194401d8084804306f4006401b803a0034001801f07f614cc1928040803307d4006400980ea0022006c00d00230004334400d800600742308019104e00b400d800d00220acc01f401f8002198a00dc407004100660068489110a101c008401781360062005c357001500361a9808e8003000c0008461003a07c400584eb00360d5c245882707ae004400b802b0019006e203870f003900060f8800b0c3a07cc02280010336006c2c2806301ea1ac4081801f030e)) (q (ReplayFast.packedGroup 2 0x72000c00b10020002002c001000e003a000c003000a000432a4005801a005400280130012112c23285910b5a117c00b40158042006c01187730b3a12f406385910b5a003429983370652112c00a83630109005e00a835f05620bcc3dd4009801a07cc00b800d08fa002200bc021004a008c000800d0036) (ReplayFast.packedGroup 0 0x19003a0014000801108fa01d40014005800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450808 : (runProg 6 (evenMask 217) (s2450808,get4 s2450808 0) p2450808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h32 h43 h44 h52 h56 h58 h63 h74 h86 h89 h90 h107 h122 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u32 (R u30 (R u24 Z1608 24) 30) 32)
  have u16 := (R u32 (R u30 (R u24 Z1620 24) 30) 32)
  have u64 := (R u32 (R u30 (R u24 Z1621 24) 30) 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450808 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u37 (R u1 Z1666 1) 37),Z2770,Z3946⟩,⟨(R u71 Z365 71),(R u101 Z1934 101),(R u63 (R u57 Z3117 57) 63),Z4048⟩,⟨(R (R Z728 u16 16) u31 31),Z2260,Z3574,(R (R Z728 u16 16) u31 31)⟩,⟨(R u86 Z1108 86),Z2471,Z3828,(R u86 Z1108 86)⟩⟩,⟨⟨(R u1 Z38 1),Z1735,(R (R Z2857 u120 120) u127 127),Z3967⟩,⟨Z458,(R u56 Z2025 56),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4086⟩,⟨Z811,(R u101 Z2317 101),Z3652,Z811⟩,⟨(R u57 Z1245 57),Z2560,Z3868,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1765,(R u121 Z2936 121),(R Z3988 u20 20)⟩,⟨Z546,Z2126,Z3352,Z4115⟩,⟨(R u86 Z891 86),Z2359,Z3715,(R u86 Z891 86)⟩,⟨Z1373,Z2641,Z3898,Z1373⟩⟩,⟨⟨(R u86 Z287 86),Z1869,Z3052,(R Z4027 u90 90)⟩,⟨Z628,(R u107 Z2217 107),Z3439,Z4148⟩,⟨Z964,(R u63 Z2385 63),Z3764,Z964⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z2698 u120 120),Z3921,(R (R Z1494 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1692 65) 101),Z2796,Z3950⟩,⟨(R u1 Z398 1),(R u101 Z1940 101),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4054⟩,⟨(R u71 Z742 71),Z2265,Z3579,(R u71 Z742 71)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u94 94),(R u57 Z2490 57),Z3832,(R (R (R u86 Z1124 86) u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z64 65),Z1752,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3971⟩,⟨Z494,(R Z2061 u120 120),Z3319,Z4092⟩,⟨(R u1 Z821 1),Z2332,Z3658,(R u1 Z821 1)⟩,⟨(R u57 Z1253 57),(R (R Z2567 u52 52) u58 58),Z3876,(R u57 Z1253 57)⟩⟩,⟨⟨Z178,Z1814,Z2999,(R Z3993 u20 20)⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3386,Z4121⟩,⟨Z906,Z2367,Z3746,Z906⟩,⟨(R Z1390 u89 89),Z2645,(R Z3904 u90 90),(R Z1390 u89 89)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),(R u101 Z1889 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R Z4032 u90 90)⟩,⟨(R Z651 u69 69),(R u107 Z2221 107),Z3488,Z4155⟩,⟨Z1004,(R u107 Z2409 107),Z3780,Z1004⟩,⟨(R (R Z1499 u89 89) u125 125),Z2722,Z3927,(R (R Z1499 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1712,(R Z2800 u120 120),Z3955⟩,⟨Z444,(R u37 (R u7 Z1973 7) 37),(R (R u63 Z3232 63) u64 64),Z4059⟩,⟨(R u71 Z749 71),Z2269,Z3602,(R u71 Z749 71)⟩,⟨(R u71 Z1167 71),(R u121 Z2516 121),Z3858,(R u71 Z1167 71)⟩⟩,⟨⟨(R Z87 u74 74),Z1756,(R u57 Z2922 57),Z3977⟩,⟨(R Z519 u43 43),(R u121 (R u107 Z2093 107) 121),Z3324,Z4098⟩,⟨(R u65 Z847 65),Z2340,Z3666,(R u65 Z847 65)⟩,⟨(R u30 Z1305 30),(R Z2592 u122 122),Z3882,(R u30 Z1305 30)⟩⟩,⟨⟨Z182,Z1831,(R u63 (R u57 Z3010 57) 63),(R Z4017 u90 90)⟩,⟨Z592,(R Z2164 u122 122),Z3424,Z4127⟩,⟨(R (R Z940 u20 20) u23 23),Z2371,Z3756,(R (R Z940 u20 20) u23 23)⟩,⟨Z1429,Z2677,Z3908,Z1429⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1899 101),Z3097,Z4038⟩,⟨(R (R Z701 u74 74) u94 94),(R u107 Z2252 107),Z3505,Z4165⟩,⟨(R Z1021 u88 88),Z2435,Z3787,(R Z1021 u88 88)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R u101 Z2742 101),Z3934,(R u32 (R u30 Z1512 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1727,(R u63 (R u56 Z2811 56) 63),(R Z3962 u90 90)⟩,⟨Z453,(R u101 (R u71 Z1999 71) 101),(R (R u63 (R Z3236 u31 31) 63) u64 64),Z4080⟩,⟨Z795,(R u101 Z2304 101),Z3632,Z795⟩,⟨(R u71 Z1174 71),(R u121 Z2529 121),Z3862,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1760,(R u57 Z2926 57),(R Z3983 u20 20)⟩,⟨(R u107 Z529 107),(R u121 (R u107 Z2106 107) 121),Z3333,Z4107⟩,⟨Z873,Z2346,Z3708,Z873⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z2616 u52 52),Z3886,(R (R Z1363 u28 28) u31 31)⟩⟩,⟨⟨Z187,Z1854,(R u121 Z3029 121),(R Z4022 u90 90)⟩,⟨(R Z596 u74 74),(R (R Z2169 u74 74) u122 122),Z3433,Z4135⟩,⟨Z952,Z2375,Z3760,Z952⟩,⟨(R (R Z1442 u90 90) u96 96),Z2687,Z3916,(R (R Z1442 u90 90) u96 96)⟩⟩,⟨⟨(R u71 Z332 71),(R u37 Z1906 37),(R Z3102 u122 122),Z4043⟩,⟨Z705,(R u107 Z2256 107),Z3564,Z705⟩,⟨(R u86 Z1054 86),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3806,(R u86 Z1054 86)⟩,⟨Z1590,(R u56 Z2755 56),(R Z3940 u20 20),Z1590⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u37 (R u1 Z1672 1) 37),Z2784,Z3947⟩,⟨(R u71 Z367 71),(R u101 Z1936 101),(R u63 (R u57 Z3118 57) 63),Z4051⟩,⟨(R u71 Z733 71),Z2261,Z3575,(R u71 Z733 71)⟩,⟨(R u86 Z1112 86),Z2473,Z3829,(R u86 Z1112 86)⟩⟩,⟨⟨(R u1 Z39 1),Z1749,(R u56 (R u24 Z2863 24) 56),Z3968⟩,⟨Z460,(R u56 Z2028 56),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4089⟩,⟨(R u1 Z814 1),(R Z2325 u125 125),Z3653,(R u1 Z814 1)⟩,⟨(R u57 Z1248 57),(R (R Z2562 u52 52) u58 58),Z3873,(R u57 Z1248 57)⟩⟩,⟨⟨Z141,(R Z1787 u43 43),(R u121 Z2937 121),(R Z3989 u20 20)⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z2135,Z3382,Z4118⟩,⟨(R u86 Z897 86),Z2361,Z3733,(R u86 Z897 86)⟩,⟨Z1375,Z2642,(R Z3899 u20 20),Z1375⟩⟩,⟨⟨(R u86 Z290 86),Z1870,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z4028 u90 90)⟩,⟨Z631,(R u107 Z2218 107),Z3443,Z4150⟩,⟨Z966,(R u63 Z2392 63),Z3775,Z966⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z2700,Z3922,(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1698 65) 101),(R u86 Z2797 86),Z3951⟩,⟨(R u65 Z424 65),Z1958,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4055⟩,⟨(R u71 Z745 71),Z2266,Z3591,(R u71 Z745 71)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R u57 Z2493 57),Z3833,(R (R (R u86 Z1126 86) u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z67 65),Z1753,(R u57 Z2919 57),Z3973⟩,⟨Z496,Z2064,Z3321,Z4093⟩,⟨(R u1 Z823 1),Z2333,Z3661,(R u1 Z823 1)⟩,⟨(R u57 Z1254 57),(R Z2588 u122 122),Z3878,(R u57 Z1254 57)⟩⟩,⟨⟨Z179,Z1818,(R u63 (R u57 Z3000 57) 63),(R Z3994 u20 20)⟩,⟨Z579,(R Z2142 u58 58),Z3388,Z4122⟩,⟨(R u86 Z909 86),Z2368,Z3749,(R u86 Z909 86)⟩,⟨(R Z1391 u89 89),Z2646,Z3905,(R Z1391 u89 89)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1892 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4034⟩,⟨Z652,(R u107 Z2222 107),Z3495,Z4156⟩,⟨Z1006,(R u107 Z2415 107),Z3782,Z1006⟩,⟨(R u32 (R u30 Z1501 30) 32),(R u101 Z2729 101),Z3928,(R u32 (R u30 Z1501 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1723,Z2806,Z3957⟩,⟨Z447,(R u37 (R u7 Z1974 7) 37),(R (R u63 (R Z3233 u31 31) 63) u64 64),Z4060⟩,⟨(R u71 Z751 71),Z2276,Z3604,(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),(R u121 Z2519 121),Z3859,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1757,(R u57 Z2923 57),Z3978⟩,⟨Z522,(R u121 Z2096 121),Z3325,Z4099⟩,⟨(R u65 Z853 65),Z2341,Z3670,(R u65 Z853 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2593 u122 122),Z3883,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z183,(R (R Z1839 u44 44) u52 52),(R u63 (R u57 Z3012 57) 63),(R Z4018 u90 90)⟩,⟨(R Z593 u74 74),(R (R Z2166 u74 74) u122 122),Z3425,Z4128⟩,⟨Z945,Z2372,Z3757,Z945⟩,⟨Z1430,Z2681,Z3913,Z1430⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1901 101),(R Z3099 u122 122),Z4039⟩,⟨(R Z702 u94 94),(R u107 Z2253 107),Z3519,(R Z702 u94 94)⟩,⟨(R Z1022 u88 88),(R (R Z2456 u44 44) u64 64),Z3789,(R Z1022 u88 88)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z2748 u125 125),Z3935,(R u32 (R u30 Z1513 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1728,(R u63 Z2817 63),Z3963⟩,⟨Z454,(R u101 (R u71 Z2000 71) 101),Z3302,Z4082⟩,⟨Z797,(R u101 Z2307 101),Z3644,Z797⟩,⟨(R u71 Z1175 71),(R u121 Z2532 121),Z3863,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1761,(R u57 Z2927 57),(R Z3985 u20 20)⟩,⟨(R u107 Z535 107),(R u121 Z2109 121),Z3337,Z4109⟩,⟨Z884,Z2347,Z3710,Z884⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z2618 u52 52),Z3895,(R (R Z1364 u28 28) u31 31)⟩⟩,⟨⟨Z189,Z1865,(R u121 (R u107 Z3039 107) 121),(R Z4023 u90 90)⟩,⟨Z597,(R u107 Z2198 107),Z3434,Z4137⟩,⟨Z954,Z2376,Z3761,Z954⟩,⟨Z1447,Z2688,Z3918,Z1447⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1910 37),(R Z3104 u122 122),Z4044⟩,⟨(R u7 Z716 7),(R u107 Z2257 107),Z3569,(R u7 Z716 7)⟩,⟨(R u86 Z1056 86),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3823,(R u86 Z1056 86)⟩,⟨Z1591,(R u56 Z2764 56),(R Z3942 u90 90),Z1591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u37 (R u1 Z1677 1) 37),(R u86 Z2786 86),Z3948⟩,⟨Z387,(R u101 Z1937 101),Z3158,Z4052⟩,⟨(R u71 Z739 71),Z2262,Z3577,(R u71 Z739 71)⟩,⟨(R u86 Z1121 86),Z2480,Z3830,(R u86 Z1121 86)⟩⟩,⟨⟨(R u1 Z45 1),Z1750,(R u56 (R u24 Z2869 24) 56),Z3969⟩,⟨Z461,(R Z2033 u8 8),Z3317,Z4090⟩,⟨(R u1 Z817 1),Z2329,Z3654,(R u1 Z817 1)⟩,⟨(R u57 Z1250 57),(R (R Z2563 u52 52) u58 58),Z3874,(R u57 Z1250 57)⟩⟩,⟨⟨Z156,(R Z1791 u43 43),(R u121 Z2942 121),(R Z3990 u20 20)⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z2138 u44 44) u58 58),Z3384,Z4119⟩,⟨(R u86 Z902 86),Z2362,Z3742,(R u86 Z902 86)⟩,⟨(R Z1388 u89 89),Z2643,(R Z3900 u20 20),(R Z1388 u89 89)⟩⟩,⟨⟨(R u86 Z293 86),(R u37 Z1876 37),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z4029 u90 90)⟩,⟨Z635,(R u107 Z2219 107),Z3460,Z4151⟩,⟨Z969,(R u63 Z2398 63),Z3776,Z969⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R u37 Z2703 37),Z3925,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 (R u65 Z1703 65) 101),(R u86 Z2798 86),Z3953⟩,⟨(R u65 Z431 65),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4056⟩,⟨(R u71 Z746 71),Z2267,Z3595,(R u71 Z746 71)⟩,⟨(R (R u86 Z1127 86) u94 94),(R u57 Z2497 57),Z3835,(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨(R u65 Z68 65),Z1754,(R u57 Z2920 57),Z3974⟩,⟨Z499,(R u57 Z2070 57),Z3322,Z4094⟩,⟨(R u65 Z840 65),Z2335,Z3663,(R u65 Z840 65)⟩,⟨(R u30 Z1293 30),(R Z2589 u122 122),Z3880,(R u30 Z1293 30)⟩⟩,⟨⟨Z180,Z1819,(R u57 Z3001 57),(R Z3996 u20 20)⟩,⟨Z580,(R (R Z2143 u44 44) u58 58),Z3390,Z4123⟩,⟨Z917,Z2369,Z3753,Z917⟩,⟨(R Z1393 u89 89),Z2675,Z3906,(R Z1393 u89 89)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1895 101),Z3085,Z4036⟩,⟨Z687,(R u107 Z2250 107),Z3500,Z4159⟩,⟨(R Z1017 u88 88),(R u107 Z2421 107),Z3784,(R Z1017 u88 88)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R u101 Z2732 101),Z3930,(R u32 (R u30 Z1503 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1724,(R u56 Z2807 56),Z3958⟩,⟨Z450,(R u101 (R u71 Z1988 71) 101),(R (R u63 (R Z3234 u31 31) 63) u64 64),Z4062⟩,⟨Z785,(R u37 Z2278 37),Z3613,Z785⟩,⟨(R u71 Z1171 71),(R u121 Z2523 121),Z3860,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1758,(R u57 Z2924 57),(R (R Z3981 u20 20) u90 90)⟩,⟨(R u107 Z523 107),(R u121 Z2100 121),Z3327,Z4100⟩,⟨(R Z859 u89 89),Z2342,Z3689,(R Z859 u89 89)⟩,⟨Z1341,Z2594,Z3884,Z1341⟩⟩,⟨⟨Z184,(R Z1840 u44 44),(R u121 Z3027 121),(R Z4020 u90 90)⟩,⟨(R Z594 u74 74),(R (R Z2167 u74 74) u122 122),Z3427,Z4129⟩,⟨Z947,Z2373,Z3758,Z947⟩,⟨Z1440,Z2682,Z3914,Z1440⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R Z1904 u69 69) 101),(R Z3100 u122 122),Z4040⟩,⟨(R (R Z703 u74 74) u94 94),(R u107 Z2254 107),Z3524,(R (R Z703 u74 74) u94 94)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3792,(R (R (R Z1044 u5 5) u22 22) u23 23)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z2753,Z3936,(R u32 (R u30 Z1516 30) 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1729,Z2845,Z3964⟩,⟨Z455,Z2011,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4084⟩,⟨Z799,(R u101 Z2311 101),Z3645,Z799⟩,⟨(R u57 Z1239 57),Z2537,Z3864,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1762,(R u57 Z2928 57),(R Z3986 u20 20)⟩,⟨(R u107 Z538 107),Z2117,Z3339,Z4111⟩,⟨(R (R Z885 u20 20) u22 22),Z2353,Z3712,(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1366 u28 28) u31 31),Z2630,Z3896,(R (R Z1366 u28 28) u31 31)⟩⟩,⟨⟨Z190,Z1866,(R u121 Z3040 121),(R Z4024 u90 90)⟩,⟨(R Z598 u74 74),(R u107 Z2201 107),Z3436,Z4138⟩,⟨Z958,Z2377,Z3762,Z958⟩,⟨(R Z1473 u31 31),Z2693,Z3919,(R Z1473 u31 31)⟩⟩,⟨⟨(R u71 Z361 71),(R u37 Z1913 37),(R u63 (R u57 Z3106 57) 63),Z4045⟩,⟨(R u7 Z720 7),(R u107 Z2258 107),Z3570,(R u7 Z720 7)⟩,⟨(R u86 Z1058 86),Z2464,Z3826,(R u86 Z1058 86)⟩,⟨(R (R Z1603 u96 96) u127 127),(R u56 Z2765 56),Z3943,(R (R Z1603 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u37 (R u1 Z1678 1) 37),(R u86 Z2788 86),Z3949⟩,⟨(R u1 Z389 1),(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),Z4053⟩,⟨(R u71 Z740 71),Z2263,Z3578,(R u71 Z740 71)⟩,⟨(R (R (R u86 Z1123 86) u88 88) u94 94),Z2488,Z3831,(R (R (R u86 Z1123 86) u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z62 65),Z1751,(R u56 (R u24 Z2875 24) 56),Z3970⟩,⟨Z493,Z2048,Z3318,Z4091⟩,⟨(R u1 Z819 1),Z2330,Z3656,(R u1 Z819 1)⟩,⟨(R u57 Z1251 57),(R (R Z2565 u52 52) u58 58),Z3875,(R u57 Z1251 57)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R u107 Z1799 107),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z3992 u20 20)⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z2140 u44 44) u58 58),Z3385,Z4120⟩,⟨(R u86 Z903 86),Z2365,Z3745,(R u86 Z903 86)⟩,⟨(R Z1389 u89 89),Z2644,(R Z3903 u90 90),(R Z1389 u89 89)⟩⟩,⟨⟨(R u7 Z311 7),(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z4031 u90 90)⟩,⟨(R Z647 u69 69),(R u107 Z2220 107),Z3467,Z4153⟩,⟨Z998,(R Z2404 u43 43),Z3778,Z998⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R u37 Z2712 37),Z3926,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1704 65) 101),(R u86 Z2799 86),Z3954⟩,⟨(R (R Z436 u74 74) u89 89),(R u37 (R u7 Z1971 7) 37),(R (R Z3210 u94 94) u122 122),Z4058⟩,⟨(R u71 Z748 71),Z2268,Z3599,(R u71 Z748 71)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u94 94),(R u57 Z2499 57),Z3854,(R (R (R u86 Z1128 86) u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z71 65),Z1755,(R u57 Z2921 57),Z3975⟩,⟨(R Z515 u43 43),(R u57 Z2074 57),Z3323,Z4097⟩,⟨(R u65 Z843 65),Z2336,Z3665,(R u65 Z843 65)⟩,⟨(R u30 Z1294 30),(R Z2591 u122 122),Z3881,(R u30 Z1294 30)⟩⟩,⟨⟨Z181,Z1822,(R u57 Z3003 57),(R Z3997 u20 20)⟩,⟨Z591,Z2144,Z3417,Z4126⟩,⟨Z932,Z2370,Z3754,Z932⟩,⟨Z1428,Z2676,Z3907,Z1428⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1898 101),Z3095,Z4037⟩,⟨(R (R Z699 u74 74) u94 94),(R u107 Z2251 107),Z3501,Z4160⟩,⟨(R Z1018 u88 88),(R Z2432 u127 127),Z3786,(R Z1018 u88 88)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R u101 Z2738 101),Z3933,(R u32 (R u30 Z1504 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1726,(R u63 (R u56 Z2808 56) 63),(R Z3960 u20 20)⟩,⟨Z452,(R u101 (R u71 Z1997 71) 101),(R (R u63 (R Z3235 u31 31) 63) u64 64),Z4063⟩,⟨Z788,Z2299,Z3620,Z788⟩,⟨(R u71 Z1172 71),(R u121 Z2525 121),Z3861,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1759,(R u57 Z2925 57),(R Z3982 u20 20)⟩,⟨(R u107 Z526 107),(R u121 (R u107 Z2102 107) 121),Z3328,Z4104⟩,⟨Z864,Z2343,Z3707,Z864⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z2615 u52 52),Z3885,(R (R Z1362 u28 28) u31 31)⟩⟩,⟨⟨Z185,(R (R Z1844 u44 44) u52 52),(R u121 (R u107 Z3028 107) 121),(R Z4021 u90 90)⟩,⟨(R Z595 u74 74),(R (R Z2168 u74 74) u122 122),Z3432,Z4133⟩,⟨Z948,Z2374,Z3759,Z948⟩,⟨(R (R Z1441 u90 90) u96 96),Z2683,Z3915,(R (R Z1441 u90 90) u96 96)⟩⟩,⟨⟨(R u71 Z331 71),Z1905,(R Z3101 u122 122),Z4041⟩,⟨(R (R Z704 u74 74) u94 94),(R u107 Z2255 107),Z3563,(R (R Z704 u74 74) u94 94)⟩,⟨(R u86 Z1051 86),(R (R Z2459 u16 16) u64 64),Z3803,(R u86 Z1051 86)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R u56 Z2754 56),Z3939,(R u30 (R Z1525 u22 22) 30)⟩⟩⟩,⟨⟨⟨Z35,Z1732,(R (R Z2856 u120 120) u127 127),Z3966⟩,⟨Z456,Z2022,(R (R Z3313 u96 96) u127 127),Z4085⟩,⟨(R Z809 u96 96),(R u101 Z2313 101),Z3651,(R Z809 u96 96)⟩,⟨(R u57 Z1244 57),Z2551,Z3866,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1763,(R (R u57 Z2929 57) u58 58),(R Z3987 u20 20)⟩,⟨Z540,Z2124,Z3351,Z4112⟩,⟨(R (R Z887 u20 20) u22 22),Z2358,Z3713,(R (R Z887 u20 20) u22 22)⟩,⟨Z1372,Z2633,Z3897,Z1372⟩⟩,⟨⟨Z284,Z1868,(R u121 (R u107 Z3041 107) 121),(R Z4025 u90 90)⟩,⟨(R Z621 u5 5),(R u107 Z2205 107),Z3437,Z4147⟩,⟨Z961,Z2382,Z3763,Z961⟩,⟨Z1487,(R Z2696 u120 120),Z3920,Z1487⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1932 101),(R u63 (R u57 Z3116 57) 63),Z4047⟩,⟨(R u7 Z723 7),(R u107 Z2259 107),Z3572,(R u7 Z723 7)⟩,⟨Z1067,Z2469,Z3827,Z1067⟩,⟨(R (R Z1604 u96 96) u127 127),(R u56 Z2767 56),Z3944,(R (R Z1604 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450808 ok2450808)
