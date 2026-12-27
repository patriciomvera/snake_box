import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 9445602263833815416992) (lf 1062977070778040484)) (node (node (lf 647199) (lf 13892911144) (lf 647199) (lf 647199)) (lf 1053944579064430763) (lf 1794243) (lf 13429720636300764741676)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 52232641470487) (lf 7986667575)) (node (lf 14966841503) (lf 106115557187765) (lf 14832853149) (lf 3195163))) (node (node (node (lf 306264566675865605) (lf 15301640199) (lf 306264566675865605) (lf 306264566675865605)) (lf 100616656707747) (lf 125907840344261) (lf 9076843046387410583718)) (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486540) (lf 14832738501) (lf 17114718383)) (node (node (lf 10805780631) (lf 2080963) (lf 10805780631) (lf 10805780631)) (lf 12685058227) (lf 1777753) (lf 16846119099)) (node (lf 87046200935750735069642768) (lf 35738356211759) (lf 140202833862871) (lf 3309887))) (node (node (node (lf 1630343) (lf 10201194520) (lf 1630343) (lf 1630343)) (lf 57727649128487) (lf 1646665) (lf 128108608659625)) (node (node (lf 5570224147) (lf 2080948) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 1712209) (lf 1153052362330144944)) (node (node (lf 837756402579759250) (lf 2080847) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653869361651925158) (lf 15101272265) (lf 140203773386943)) (node (lf 8264866511433774596240) (lf 105015911309487) (lf 123710025212065) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 10469629980) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 16846266603)) (node (node (lf 1253509) (lf 109963645616186) (lf 1253509) (lf 1253509)) (lf 106114751783085) (lf 5839151123) (lf 2023651)) (node (lf 6375612447) (lf 833265998702641304) (lf 14832853147) (lf 3285391)) (node (lf 55528357437477) (lf 106115691421873) (lf 6913024035) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 548871) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 680003) (lf 1892455)) (node (node (lf 1302673) (lf 126455112319016) (lf 1302673) (lf 1302673)) (lf 59926403964965) (lf 1679437) (lf 15906676941)) (node (node (lf 118209782145171) (lf 1695811) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 4353854988144777773078) (lf 16577781975)) (node (lf 35736342749209) (lf 103916399665309) (lf 14832738461) (lf 3178789))) (node (node (node (lf 1155205) (lf 2080775) (lf 1155205) (lf 1155205)) (lf 127005875314855) (lf 15369609413) (lf 7047274597)) (node (node (lf 5436088337) (lf 12215287862) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 14832738445) (lf 16040960209)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163571364) (lf 5973401673) (lf 999532)) (node (lf 123705863954585) (lf 11732417495893935505438) (lf 140202699579551) (lf 3195205))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277372936) (lf 3837319128084159971396) (lf 15638241449)) (node (node (lf 1466515) (lf 13087719478) (lf 1466515) (lf 1466515)) (lf 16040583343) (lf 12396644407632502292496) (lf 1153051262549885104)) (node (node (lf 51129505521677) (lf 126458199326806) (lf 51129505521677) (lf 51129505521677)) (lf 9076653868811560468630) (lf 1008925627905540248) (lf 9445881521099197104318)) (node (lf 3615787041520735256611) (lf 140200551866527) (lf 123709890961617) (lf 3244381))) (node (node (node (lf 7379382255801213173892) (lf 125354795368476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438613270563) (lf 647245) (lf 16040943787)) (node (node (lf 1482909) (lf 123157785346106) (lf 1482909) (lf 1482909)) (lf 12953460911) (lf 1794259) (lf 2056403)) (node (lf 4228112407) (lf 279255615845777434) (lf 14698569883) (lf 3178761)) (node (lf 10773348923200854310916) (lf 106115691389089) (lf 15369789603) (lf 10200743943)))) (node (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (lf 30239321546787) (lf 1728707) (lf 4353927054535982366758)) (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (lf 486415151055323148) (lf 6241755205) (lf 1067481769849749676)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 122610110881943) (lf 1007723)) (node (lf 35736342732825) (lf 106115557073053) (lf 53332690034719) (lf 3309863))) (node (node (node (lf 1105927) (lf 94568200896536) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 56630687899719) (lf 7047274537)) (node (node (lf 10805715081) (lf 1597620) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 663631) (lf 17248919785)) (node (node (lf 50031738707987) (lf 14362001487) (lf 50031738707987) (lf 50031738707987)) (lf 34638307581975) (lf 53332287234073) (lf 141304358985967)) (node (lf 106113677893777) (lf 106115691405487) (lf 1843297) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 94568469331996) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160359) (lf 114912455614661) (lf 7449976939)) (node (node (lf 12147957907) (lf 117659958689846) (lf 12147957907) (lf 12147957907)) (lf 35737416622121) (lf 14027432081) (lf 1007715)) (node (node (lf 50579682598924) (lf 17047486560) (lf 50579682598924) (lf 50579682598924)) (lf 106115288719529) (lf 8255152219) (lf 17249067201)) (node (lf 11476983971) (lf 9371810785588483047582) (lf 9445746397716005126304) (lf 3277151))) (node (node (node (lf 9887797121270329483268) (lf 12080971816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102816082665643) (lf 876635) (lf 1941613)) (node (node (lf 30238247673875) (lf 12885450816) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 14698569875) (lf 1728691)) (node (lf 10805829783) (lf 549471593488007194) (lf 6510321755) (lf 3195149)) (node (lf 99517413499043) (lf 106115557105825) (lf 8634112179769926238370) (lf 11274616839)))) (node (node (node (node (lf 2483101701) (lf 14362001415) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 55530236715013) (lf 131407143297191)) (node (node (lf 927837191354318982) (lf 109962706092076) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304812884109) (lf 14027432133) (lf 17114718443)) (node (node (lf 48380659310614) (lf 15302418532) (lf 48380659310614) (lf 48380659310614)) (lf 12550824099) (lf 9076798002144061571222) (lf 17114816747)) (node (lf 35736342700049) (lf 1564735) (lf 12913148743045081579550) (lf 3211569))) (node (node (node (lf 581639) (lf 105563317338136) (lf 581639) (lf 581639)) (lf 1384489) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 14027071633) (lf 14362771542) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 1712335) (lf 17248886993)) (node (node (lf 102814874558611) (lf 15301640271) (lf 102814874558611) (lf 102814874558611)) (lf 531454995955236886) (lf 14564384969) (lf 140204578824383)) (node (lf 123705863905425) (lf 106115691372703) (lf 436900846807679008) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 114912455614601) (lf 8255299691)) (node (node (lf 1482899) (lf 17047142454) (lf 1482899) (lf 1482899)) (lf 35737416572945) (lf 15101206673) (lf 811059)) (node (lf 1302559) (lf 106115288703129) (lf 6376087579) (lf 3187075)) (node (lf 24741763391523) (lf 4362584096) (lf 6913040483) (lf 3178861))) (node (node (node (lf 918820095555379332) (lf 11274838056) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167038635) (lf 1794253) (lf 7315693645)) (node (node (lf 47832447000599) (lf 13893107776) (lf 47832447000599) (lf 47832447000599)) (lf 12953460905) (lf 1810629) (lf 974935)) (node (lf 12819095707) (lf 9224227824150620029082) (lf 6241755165) (lf 3244303)) (node (lf 95119098552453) (lf 9445602264933595545776) (lf 486445941139456036) (lf 1474567))))) (node (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 1597507) (lf 1044961022799544484)) (node (node (lf 647215) (lf 117659019165736) (lf 647215) (lf 647215)) (lf 1053944579064422562) (lf 1925315) (lf 15906726117)) (node (node (lf 118208171548823) (lf 17047224384) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 47834326425623) (lf 17114783975)) (node (lf 1318945) (lf 106115557187757) (lf 15101305037) (lf 3277083))) (node (node (node (lf 9463472261) (lf 15301927012) (lf 9463472261) (lf 9463472261)) (lf 127004935774371) (lf 15369576645) (lf 9076870068535266164902)) (node (node (lf 3288473609) (lf 125355869110316) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488437388) (lf 15906480325) (lf 140203773485287)) (node (node (lf 10268893321) (lf 13422420040) (lf 10268893321) (lf 10268893321)) (lf 12685090997) (lf 53332287348809) (lf 1144052309766652090)) (node (lf 106113677910173) (lf 35738356211743) (lf 123710025162911) (lf 3326271))) (node (node (node (lf 1122313) (lf 13892780056) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 44535120453701) (lf 15638257865)) (node (node (lf 369322658980085779) (lf 102266795671606) (lf 369322658980085779) (lf 369322658980085779)) (lf 16040452267) (lf 53331750395977) (lf 1071986469257216176)) (node (node (lf 981871590655615122) (lf 2080975) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925142) (lf 15101272217) (lf 9445881521099734106334)) (node (lf 1335331) (lf 105015911309471) (lf 123710025179345) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 13892812828) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 1482905) (lf 12482895930) (lf 1482905) (lf 1482905)) (lf 11879702701) (lf 6107586579) (lf 2023635)) (node (lf 2080595991) (lf 864792845495894168) (lf 14967070931) (lf 3293443)) (node (lf 55528088969221) (lf 106115691421857) (lf 106993846205060452603936802) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 1597447) (lf 1204359) (lf 1204359)) (lf 6641602578041397330052) (lf 811075) (lf 4353927054535982596166)) (node (node (lf 1433745) (lf 17047027752) (lf 1433745) (lf 1433745)) (lf 59926672416805) (lf 5436448837) (lf 15906676909)) (node (node (lf 118209782210711) (lf 1597519) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 4353827965996922093590) (lf 16577781943)) (node (lf 53328528793625) (lf 103916399599773) (lf 1008927827197264028) (lf 3309861))) (node (node (node (lf 13221601413) (lf 2080903) (lf 13221601413) (lf 13221601413)) (lf 100617059360931) (lf 15369543813) (lf 57731273498697)) (node (node (lf 5436219409) (lf 12483723322) (lf 5436219409) (lf 5436219409)) (lf 4228259887) (lf 15906480269) (lf 16040960177)) (node (node (lf 10805780617) (lf 125357748158536) (lf 10805780617) (lf 10805780617)) (lf 1499191) (lf 48934106505241) (lf 999516)) (node (lf 123708011454623) (lf 11732417495893667069982) (lf 8265145767599913156766) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277356552) (lf 3837319124235667931144) (lf 128108474212521)) (node (node (lf 10403111059) (lf 109963377180726) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14027432137) (lf 1007735)) (node (node (lf 414348759850500108) (lf 17047404630) (lf 414348759850500108) (lf 414348759850500108)) (lf 106115288719541) (lf 1794139) (lf 9445881518900173848766)) (node (lf 11208532131) (lf 140200551833775) (lf 9445746397716005191888) (lf 3277149))) (node (node (node (lf 7379454313395251101828) (lf 126454307012636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58827831877675) (lf 745549) (lf 15772442795)) (node (node (lf 1482885) (lf 125356808634426) (lf 1482885) (lf 1482885)) (lf 106114751766697) (lf 1728659) (lf 2056371)) (node (lf 6375596055) (lf 549473243359494186) (lf 16846119067) (lf 3211529)) (node (lf 95119098552483) (lf 141300197744825) (lf 15772475619) (lf 10201653272)))) (node (node (node (node (lf 1597603) (lf 1695751) (lf 1597603) (lf 1597603)) (lf 56627600613411) (lf 1859779) (lf 128108608413863)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 97318390292645) (lf 7315497029) (lf 1957999)) (node (node (lf 18143619768329) (lf 15033172035) (lf 18143619768329) (lf 18143619768329)) (lf 12550856883) (lf 122609976533143) (lf 1007707)) (node (lf 53328528777241) (lf 103915996946589) (lf 53332690001951) (lf 3326247))) (node (node (node (lf 73735) (lf 12080840728) (lf 73735) (lf 73735)) (lf 8486285992611741450374) (lf 98530627489893313900199942) (lf 57731273269289)) (node (node (lf 11879456905) (lf 13423247432) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 647239) (lf 15906709713)) (node (node (lf 10404368998033204142098) (lf 14362992726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253416822489110) (lf 6510288921) (lf 141304358985919)) (node (lf 123705863938193) (lf 106115691405471) (lf 53332690051153) (lf 3342663))) (node (node (node (lf 79790579942186610048679940) (lf 12080873500) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 128106595147973) (lf 7315742819)) (node (node (lf 1253523) (lf 123157516910646) (lf 1253523) (lf 1253523)) (lf 35737416605737) (lf 15101206729) (lf 1007699)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (lf 106115288719513) (lf 6241869851) (lf 141304358772929)) (node (lf 15235113123) (lf 1581121) (lf 9445746397715736690848) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 129204361732267) (lf 12175328519692063703106) (lf 7315742821)) (node (node (lf 47830433718291) (lf 13087801408) (lf 47830433718291) (lf 47830433718291)) (lf 12953460909) (lf 1728709) (lf 1126035161941164210)) (node (lf 12819112095) (lf 138001528610971) (lf 6241869853) (lf 3326221)) (node (lf 125905692565667) (lf 141300197728433) (lf 1876069) (lf 11275395112)))) (node (node (node (node (lf 4630585349) (lf 14362402902) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 11953832472922519257092) (lf 9076870068535266394310)) (node (node (lf 1187857) (lf 11543371820) (lf 1187857) (lf 1187857)) (lf 6936768500368374268044) (lf 14832771277) (lf 16040943791)) (node (node (lf 48380189523976) (lf 15435874371) (lf 48380189523976) (lf 48380189523976)) (lf 12550824083) (lf 9076770979996205891734) (lf 17114816731)) (node (lf 53328528744465) (lf 35738356244535) (lf 123710025195735) (lf 3309873))) (node (node (node (lf 1122439) (lf 10201096216) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 7896134315035445444742) (lf 7047028777)) (node (node (lf 14027202705) (lf 15033860192) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 1695943) (lf 17248886961)) (node (node (lf 120409073885339) (lf 15302516836) (lf 120409073885339) (lf 120409073885339)) (lf 531458844581478422) (lf 14564384921) (lf 140204578693311)) (node (lf 123708011454617) (lf 140200686117047) (lf 436899747296051232) (lf 3260747))) (node (node (node (lf 110511187370117) (lf 10469531676) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 128106595147913) (lf 7449960491)) (node (node (lf 12147990681) (lf 105565599039546) (lf 12147990681) (lf 12147990681)) (lf 11215841098488869093392) (lf 8265082710607389065360) (lf 679987)) (node (lf 2214846491) (lf 101716973658265) (lf 6107586587) (lf 3195139)) (node (lf 55528088969251) (lf 35738289045536) (lf 7181475939) (lf 3162479))) (node (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082649251) (lf 1925325) (lf 7315693613)) (node (node (lf 47832446984211) (lf 117660629778496) (lf 47832446984211) (lf 47832446984211)) (lf 11879653521) (lf 120960776290500) (lf 974903)) (node (lf 14966579355) (lf 9224227824150619963546) (lf 12839366271999406604316) (lf 3260687)) (node (lf 125905692598437) (lf 9445602264933595545760) (lf 468429893160960036) (lf 1474695))))) (node (node (node (node (node (lf 1204357) (lf 12885426183) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 565315) (lf 1062975421309026468)) (node (node (lf 9961593105864873607174) (lf 123156577386536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 1925339) (lf 15906726061)) (node (node (lf 118209782161559) (lf 13422362691) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 52232641372183) (lf 17114783959)) (node (lf 18144022470681) (lf 106115557187741) (lf 15101304989) (lf 3326235))) (node (node (node (lf 1122437) (lf 15435874311) (lf 1122437) (lf 1122437)) (lf 100617059377319) (lf 13490495621) (lf 9076870067985174806694)) (node (node (lf 5435957257) (lf 126455380754476) (lf 5435957257) (lf 5435957257)) (lf 1433647) (lf 13758931085) (lf 140203773452463)) (node (node (lf 88520954929289) (lf 13893173320) (lf 88520954929289) (lf 88520954929289)) (lf 12416622757) (lf 6510288983) (lf 8255283293)) (node (lf 123705863954589) (lf 34638576148527) (lf 140202833862815) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277372964) (lf 40136939708425) (lf 15638257833)) (node (node (lf 1237139) (lf 105565330604086) (lf 1237139) (lf 1237139)) (lf 12819226791) (lf 53331750363153) (lf 1153052362329948336)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 9076626847213796245654) (lf 14564270233) (lf 9445881521099734106302)) (node (lf 2617548835) (lf 140200551866551) (lf 123710025179297) (lf 3227987))) (node (node (node (lf 110512261243017) (lf 117658213859356) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 8560262142083443769480) (lf 16040943843)) (node (node (lf 12147990661) (lf 13893058618) (lf 12147990661) (lf 12147990661)) (lf 106114751783081) (lf 12470404365078690807826) (lf 2023603)) (node (lf 4228112411) (lf 864792845361676440) (lf 16846151899) (lf 3326211)) (node (lf 55528357404677) (lf 141300197744829) (lf 15504023779) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1105987) (lf 1335431) (lf 1335431)) (lf 8412526037914533249156) (lf 1614019) (lf 4353927054535982596134)) (node (node (lf 1695889) (lf 12081004588) (lf 1695889) (lf 1695889)) (lf 59926672416781) (lf 6241787981) (lf 15906480301)) (node (node (lf 6715326495144419672198) (lf 1695939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840499) (lf 4353854988144777674774) (lf 16577650871)) (node (lf 53330676293663) (lf 106115557138605) (lf 1826911) (lf 3211559))) (node (node (node (lf 1351813) (lf 85772107743256) (lf 1351813) (lf 1351813)) (lf 127005875298467) (lf 8412634141899923931268) (lf 57731273498665)) (node (node (lf 10805715085) (lf 12886376512) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 8707854109071898083468) (lf 16040927409)) (node (node (lf 14563877001) (lf 126457259802696) (lf 14563877001) (lf 14563877001)) (lf 34638307680279) (lf 5973401625) (lf 8188166236)) (node (lf 106113677893785) (lf 11732412989545260630046) (lf 9371954918371161129118) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 17046896664) (lf 40133852274697) (lf 40133852274697)) (lf 101716705222823) (lf 3837319128084159971336) (lf 15638012073)) (node (node (lf 12013723795) (lf 12214460470) (lf 12013723795) (lf 12013723795)) (lf 26941189365801) (lf 114912724066449) (lf 974947)) (node (node (lf 50579682598938) (lf 125359358771296) (lf 50579682598938) (lf 50579682598938)) (lf 101717107974313) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 11476967587) (lf 140200551833759) (lf 8302034753247350751392) (lf 3211615))) (node (node (node (lf 24740957888517) (lf 17046929436) (lf 24740957888517) (lf 24740957888517)) (lf 10994736874783114616866) (lf 745551) (lf 16846250155)) (node (node (lf 810733705035399300) (lf 126456320278586) (lf 810733705035399300) (lf 810733705035399300)) (lf 97318390276241) (lf 14698602707) (lf 1859795)) (node (lf 6375858207) (lf 549473243359494170) (lf 9224371956933029675162) (lf 3227913)) (node (lf 99517145063587) (lf 141300197744817) (lf 15504007331) (lf 10469212167)))) (node (node (node (node (lf 873787397950718084) (lf 1105999) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 1613893) (lf 131407143526599)) (node (node (lf 1695903) (lf 11543273516) (lf 1695903) (lf 1695903)) (lf 103915728511147) (lf 7315628109) (lf 1648378493627121710)) (node (node (lf 48929945346057) (lf 15033983072) (lf 48929945346057) (lf 48929945346057)) (lf 12282388643) (lf 9076798002144061571270) (lf 1007675)) (node (lf 35736342732817) (lf 864795044787617948) (lf 52232909938719) (lf 3309867))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 8486322024707362447494) (lf 98531217785703672605851654) (lf 7047258185)) (node (node (lf 14026940553) (lf 1474639) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 778319) (lf 15906709681)) (node (node (lf 10404369013426501148690) (lf 15033172047) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 531458844581576742) (lf 5973286937) (lf 141304358756543)) (node (lf 123708011454621) (lf 140200686117051) (lf 436900847076180048) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 100066027552796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521225897) (lf 110514274869385) (lf 7315742763)) (node (node (lf 12147990675) (lf 125356540198966) (lf 12147990675) (lf 12147990675)) (lf 26941055115281) (lf 123709085524113) (lf 1007667)) (node (node (lf 14832607389) (lf 17047519332) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 6376087635) (lf 17248821441)) (node (lf 8338730055520019054755) (lf 35738356162593) (lf 9445746396616225063072) (lf 3342687))) (node (node (node (lf 112711552868493) (lf 102265856147496) (lf 112711552868493) (lf 112711552868493)) (lf 102815948431523) (lf 1695949) (lf 59930565189677)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (lf 11879686289) (lf 1810649) (lf 2023543)) (node (lf 14966595743) (lf 7010609527555859234970) (lf 6510321741) (lf 3162383)) (node (lf 125906229436579) (lf 106115288670369) (lf 59930162274341) (lf 11543085063)))) (node (node (node (node (lf 2483134469) (lf 15033171975) (lf 2483134469) (lf 2483134469)) (lf 56628540203047) (lf 11953940561512599404548) (lf 9076870068535266394278)) (node (node (lf 2214731789) (lf 13892943916) (lf 2214731789) (lf 2214731789)) (lf 8707709976289488486564) (lf 15906513101) (lf 17114718439)) (node (node (lf 396334361072549896) (lf 15436636262) (lf 396334361072549896) (lf 396334361072549896)) (lf 6863008549520194945170) (lf 9076798002144061472918) (lf 17114816699)) (node (lf 53330676293657) (lf 35738356244527) (lf 140202833862875) (lf 3326257))) (node (node (node (lf 1237127) (lf 13087473688) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 8486430125394151096454) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 15302295652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 1827023) (lf 15638077617)) (node (node (lf 120409073901723) (lf 15435874383) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841255) (lf 123709622509769) (lf 140204310388927)) (node (lf 123708011454609) (lf 140200686117039) (lf 123710025212121) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 13087506460) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 4501501009324950700074)) (node (node (lf 1286297) (lf 12482797626) (lf 1286297) (lf 1286297)) (lf 11215908654132681342992) (lf 1728595) (lf 549504032302579762)) (node (lf 2214846487) (lf 106115288604825) (lf 14967087323) (lf 3227907)) (node (lf 55528357404707) (lf 4362469408) (lf 6778806307) (lf 3211631))) (node (node (node (lf 385041) (lf 109962437656616) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 1794255) (lf 59930162339885)) (node (node (lf 47832447049751) (lf 123158187999296) (lf 47832447049751) (lf 47832447049751)) (lf 12953460881) (lf 1761367) (lf 7986798679)) (node (lf 12819095703) (lf 9224218816401005428890) (lf 15101305051) (lf 3293455)) (node (lf 99517145063557) (lf 9445602264933595480224) (lf 486445941139210276) (lf 12214255623))))) (node (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 581699) (lf 1062977070777794724)) (node (node (lf 1187975) (lf 125355600674856) (lf 1187975) (lf 1187975)) (lf 59926672416811) (lf 1053962173398220994) (lf 130307900350637)) (node (node (lf 100615985488019) (lf 13423370312) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 4353854988144777773126) (lf 17114783927)) (node (lf 35736342749213) (lf 103916399665325) (lf 123709890863261) (lf 3178785))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 125907571875973) (lf 1908841)) (node (node (lf 3288604689) (lf 17047060524) (lf 3288604689) (lf 3288604689)) (lf 3288719403) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 119307817394327) (lf 117661166649416) (lf 119307817394327) (lf 119307817394327)) (lf 12685058213) (lf 53332287348761) (lf 8188166236)) (node (lf 106113677910169) (lf 34638576148511) (lf 140202699612375) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 468396903785332744) (lf 44535120453641) (lf 15638241481)) (node (node (lf 1269907) (lf 12214362166) (lf 1269907) (lf 1269907)) (lf 16040452263) (lf 12396576851988690042896) (lf 1153052362061512880)) (node (node (lf 51129505521691) (lf 125358687682646) (lf 51129505521691) (lf 51129505521691)) (lf 9076653869361651826838) (lf 123709622395033) (lf 9445881521099733975230)) (node (lf 3422871587) (lf 140200551866543) (lf 123710025113761) (lf 3342675))) (node (node (node (lf 6198790635083801870468) (lf 123155772080156) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 32438747504683) (lf 8560262142083443753096) (lf 16846282987)) (node (node (lf 1286277) (lf 117660227125306) (lf 1286277) (lf 1286277)) (lf 11879702697) (lf 1761491) (lf 2056419)) (node (lf 6375596059) (lf 1531963) (lf 14967070875) (lf 3350935)) (node (lf 10773096719422698307588) (lf 106115691389105) (lf 15772459235) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 1597575) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 1630403) (lf 4353900032388126785574)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (lf 486415151055323172) (lf 7315529805) (lf 130307497500845)) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170915) (lf 122610110881991) (lf 2056315)) (node (lf 18143888220177) (lf 106115557138589) (lf 53332690034775) (lf 3227943))) (node (node (node (lf 1613957) (lf 92369177608216) (lf 1613957) (lf 1613957)) (lf 127005875364007) (lf 1630279) (lf 7047274569)) (node (node (lf 14026940557) (lf 1474627) (lf 14026940557) (lf 14026940557)) (lf 4228243499) (lf 1695823) (lf 16040730801)) (node (node (lf 7969822190145161576584) (lf 17047289928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 6510288969) (lf 884828)) (node (lf 123705863938201) (lf 106115691405495) (lf 9371950412022486253726) (lf 3211591))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 3837319128084159954952) (lf 1049465172316979368)) (node (node (lf 14161207443) (lf 13893025846) (lf 14161207443) (lf 14161207443)) (lf 35737416622125) (lf 15101206733) (lf 974899)) (node (node (lf 414348759850500108) (lf 126458870415456) (lf 414348759850500108) (lf 414348759850500108)) (lf 101717107974297) (lf 6241869907) (lf 17249067233)) (node (lf 12013838499) (lf 7084410014100092207262) (lf 9445746397716005191840) (lf 3244383))) (node (node (node (lf 9887797112474236461060) (lf 94569274638376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 96218878664867) (lf 876623) (lf 9224444023324234498218)) (node (node (lf 1237015) (lf 17047175226) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 14430134419) (lf 1859763)) (node (lf 10805829787) (lf 549473243359428634) (lf 1810525) (lf 3178765)) (node (lf 125905424130211) (lf 106115557171361) (lf 15772442787) (lf 10470088732)))) (node (node (node (node (lf 1089541) (lf 1695879) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 55530505183301) (lf 135805726941383)) (node (node (lf 1695919) (lf 13087637548) (lf 1695919) (lf 1695919)) (lf 130303739076749) (lf 6241755149) (lf 16040943847)) (node (node (lf 17593863946248) (lf 15301640259) (lf 17593863946248) (lf 17593863946248)) (lf 12282388627) (lf 8191327264458147414166) (lf 8255266875)) (node (lf 53330676293661) (lf 851282596235411612) (lf 12913153249393756454942) (lf 3178801))) (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 98531217821735768159698950) (lf 7047258153)) (node (node (lf 11879587985) (lf 1695924) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 909391) (lf 17248919729)) (node (node (lf 102815008792731) (lf 15034081376) (lf 102815008792731) (lf 102815008792731)) (lf 531458844581576726) (lf 15101272279) (lf 140204578824415)) (node (lf 106113677861009) (lf 106115691372719) (lf 436900847076180000) (lf 3195211))) (node (node (node (lf 92918464454789) (lf 102265050841116) (lf 92918464454789) (lf 92918464454789)) (lf 128105521160329) (lf 119311039013063) (lf 7449960547)) (node (node (lf 1286291) (lf 126456051843126) (lf 1286291) (lf 1286291)) (lf 35737416605713) (lf 14027399313) (lf 811091)) (node (node (lf 8117414157133615939724) (lf 17047535718) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288703145) (lf 8255168603) (lf 3162371)) (node (lf 1351717) (lf 4362584112) (lf 1859683) (lf 3342691))) (node (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 1679555) (lf 7315742765)) (node (node (lf 47830836387863) (lf 12885549120) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 1777861) (lf 974951)) (node (lf 10671579287) (lf 9224227824150620029098) (lf 6510321693) (lf 3211535)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 486445941139456068) (lf 11543830572)))) (node (node (node (node (lf 4630814725) (lf 15033491552) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 13758963909) (lf 8781695141208057757862)) (node (node (lf 3288473613) (lf 117659287601196) (lf 3288473613) (lf 3288473613)) (lf 8707655931444491223180) (lf 14027432077) (lf 16040911023)) (node (node (lf 48380659310600) (lf 2080835) (lf 48380659310600) (lf 48380659310600)) (lf 12416622771) (lf 9076798001593970114710) (lf 16846250171)) (node (lf 53330676293649) (lf 35738356244511) (lf 123710025195679) (lf 3277119))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 8486466157489704943750) (lf 128108608659657)) (node (node (lf 1812127763) (lf 15436513382) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 1958095) (lf 1153052362330144976)) (node (node (lf 120409073868947) (lf 15436734566) (lf 120409073868947) (lf 120409073868947)) (lf 7010591510958326464662) (lf 123709622509721) (lf 140204310257855)) (node (lf 7084274890716363292816) (lf 140200686117023) (lf 123710025212113) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 109961632350236) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 16040960235)) (node (node (lf 12147957893) (lf 13087752250) (lf 12147957893) (lf 12147957893)) (lf 97318524526761) (lf 6107619411) (lf 2056439)) (node (lf 4228128799) (lf 864792845495992472) (lf 16846135515) (lf 3252619)) (node (lf 24741763391493) (lf 106115691421881) (lf 7181492323) (lf 3285391))) (node (node (node (lf 647185) (lf 11274936360) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 1925327) (lf 7315497005)) (node (node (lf 100615582834835) (lf 125357211287616) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 52232641470535) (lf 7986798647)) (node (lf 14966579351) (lf 9224227823600260169882) (lf 123709890977949) (lf 3326223)) (node (lf 125906229469349) (lf 9445602264933327044768) (lf 1062977070778040516) (lf 12214919222))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x249c4acc42309f5 0x256e29085250a5e 0x14a427d84231251 0x256e290895b128a) (w 0x257629285331089 0x257e4a285291251 0x257c292852f124d 0x142436d833692bf)) (q (w 0x3f42c983a312c3 0x3e4293850a92c7 0x1b6419a49658e02 0x524b3c2190c1a) (w 0x73413f84838906 0x1914114826092d3 0x6cc0d2809892d7 0x1dd43f2879692db))) (q (q (w 0x1ca24b7c08505b6 0x1d9c3b249718e2a 0x72c11b49738002 0x1ee24bac26104c6) (w 0x4239875d0fc6 0x43af875c92ef 0x1d6c3f387768ebb 0x17e23afc001010a)) (q (w 0x25ee2ec897983c2 0xf624bec35707f1 0x13642e8497f832e 0x260e0ce83d89303) (w 0xa8c15081cd0505 0x261e33d85f8930b 0x259a4c4c68b0c01 0x81430049678dfe)))) (q (q (q (w 0x17c4ba498b8d16 0x25d61df82f90132 0xdac394828707ad 0x25d61ae8974931b) (w 0x2624c7c2190669 0x2624c8c1ab037a 0x74411b49938362 0x265e2bb85b6932b)) (q (w 0x1d9e04287670efd 0x15bc397477f8f66 0xce24cdc6711333 0x267637f860d0db2) (w 0x267e07c852d0231 0xffa4d0c0430239 0x18024d1c2f9034e 0x1ab4355824503ae))) (q (q (w 0xeec4ba46ab8596 0x2696318892c92eb 0x1d1a4d3c0e31165 0x139c28a49a98776) (w 0x26b629689269357 0xbd415180af0d91 0x86430649af8d16 0x26ce27385189363)) (q (w 0x4324dac19107b9 0x18724dbc1770196 0x146a4dcc5e50c82 0x5f408749bb89ce) (w 0x1eda4dec341068a 0x11cc3bb89bf8fce 0x5ec0a149c1810a 0x271617c86c69387))))) (q (q (q (q (w 0x271e1ac835b10ed 0x272643b81bb1109 0x272e43e86491255 0x524e6c6471179) (w 0x5246fc8df1006 0x1bb427d49cf81a6 0x274e21185ff13a3 0x27562ec86290bf5)) (q (w 0x22b24ebc1f71145 0xbe444949d981c6 0xd5c12c49db85de 0x1e024eec2eb03ee) (w 0x1c1428c47818fce 0x273e2f489ce93bf 0xde24f0c30f0651 0x7b419449e3876a))) (q (q (w 0x279e172809893cb 0x27a6172822504c1 0x2624f5c3b7067d 0xcfa4f6c2bb02e6) (w 0xd1a4f7c221062a 0x27ac1db89f18dca 0xecc04c49eb844a 0xa7425580788767)) (q (w 0x103c23149f38536 0x1d124fac015081a 0xd124fbc3bb0e0e 0x180a4fcc221062a) (w 0x7dc13149fb8846 0x1b7c1bc49fd85d6 0x1caa500c34313ff 0x19ec3944a038e2a)))) (q (q (q (w 0x10e4384851a940b 0x28263508098940f 0x262505c5e50bfd 0x7ec1314a0d8582) (w 0x9d414e4a0f85de 0x284e11280989423 0x98a50ac3af0685 0x26250bc2610396)) (q (w 0x1cba50cc3bd077e 0xb7c04c4a1b8cf6 0xdf40b98a0c943b 0xeca506c16f06f2) (w 0x9d41be43b38762 0x16843828746943f 0xf1c1e480989443 0x289638383429447))) (q (q (w 0xde21e0c3c106ed 0x1edc2394a27870e 0x28a62f486008f6f 0x27f2515c4230bfd) (w 0x9c41e049fd86ae 0x4dc1e183788783 0x1caa516c3c10132 0xb9c3634a2f8daa)) (q (w 0x2942244a318d42 0x17642fc4a338896 0x1d643da8472946b 0x2dc15e80988eb3) (w 0x28de26b8098857b 0x28e617e82e90131 0x118a51dc6e70e89 0x17fa02dc05b084a)))))) (q (q (q (q (q (w 0x26251ec6830bce 0x17ac30d4a3f85ce 0x6f45044a418d2e 0x10ac3014a098356) (w 0x18fc3014a438402 0x13ea522c5e50846 0x1f7c3cf4a478852 0x2141d68a498ef6)) (q (w 0xe0418683289497 0xbdc1ae83fe949b 0x15840a14a4f836e 0xebc1bc4a51818e) (w 0x18cc1234a538626 0x1b443944a558432 0xdc19c4a578bf2 0xefc4c94a59806a))) (q (q (w 0x264e1c883f90802 0x18824c7c6ff131d 0x179438484390c7e 0x1cb436885f894b7) (w 0x109e213860294bb 0x297e02885350235 0x298615f81d10505 0x1ba420f853909f5)) (q (w 0x8541d2833494c7 0x11cc3b087ba94cb 0x92a3ddc7cb0ec3 0x10a43024a6783be) (w 0x29ae110834094d3 0x962536c64d0d91 0x19043004125824a 0x29c6028811e94df)))) (q (q (q (w 0x4141a14a738326 0x29de0c883d894eb 0xd123dcc7b908e5 0x18f43004a798212) (w 0x7fc1ab832894f7 0x29fe0cb83dc94fb 0xf72540c2290681 0x17643054a8385a6)) (q (w 0x1dde3bb8084950b 0x29ca543c0f90231 0xe341944a738a62 0x2a2e34986c49513) (w 0xb8617882e10131 0xcda546c4310c1d 0x26f2547c0f90e02 0x3c43af4a918442))) (q (q (w 0x17844bb4a9381ea 0x1b7c1a04a958bbe 0x2a660778118952f 0x1c9a54dc97111dd) (w 0xe6c1ec4a9d8e2a 0x2a8638a8a04953f 0x13ea551c4c50899 0x19c43974aa58dc6)) (q (w 0x2aa632f86c6954f 0x1caa3dfc7bf08e5 0x2ab638a8aab8aee 0x1a2557c6690d89) (w 0x4ae05880250256 0x1bca4f5c35113d5 0x186a558c7030bda 0x1db2559c7030d3a))))) (q (q (q (q (w 0x3e408d476d8fc6 0x2ade1cc8334956b 0x141a3d5c7e30f55 0x1d5c0004ab98dae) (w 0x163c28347578fca 0x18c1304abb89be 0x9d40ea4abd85f6 0x7ac13a829a957f)) (q (w 0x2b0e334827e9583 0x2b162f285e70d4d 0x2b1e077858d0a31 0x2aca401c8030131) (w 0x191c2ff4ac98bca 0x12fc25c86c69597 0x1d2c36f8748959b 0x1d2e02f80bc8e93))) (q (q (w 0x262567c4310a15 0x279a568c3cb079a 0x16943a449e785ee 0x269443e4ad39432) (w 0x1034207845c934b 0x18ec317888895ab 0xe644c749a5934a 0x233c440893f0e92)) (q (w 0x26256bc4bf097a 0x117256cc3b9076e 0x1422250c4a10936 0x197c2434adb81de) (w 0x2b7636386c9094e 0x284a56fc2250681 0x284e1a183410202 0x1d22570c20f156d)))) (q (q (q (w 0x6f44c88a190d42 0x60c1fe4ae38b82 0x190c34e86c695cb 0x2ba61da83fc95cf) (w 0x2b5456e4aeb8706 0x2b7634686c495ab 0x2bb637c86fb11a1 0x15862af856106f1)) (q (w 0xdd61bd86eb06e9 0xdee34e8a3b1565 0x1dea577c3310a15 0x2924042477b8fbe) (w 0x1b8c28e47df8752 0x12e42e945178a2e 0x1a8c3a2451d897a 0x1a2c0fd86069493))) (q (q (w 0x1dd43f2878695e3 0x2bce0778a5e8f0f 0x1b023c3c7870109 0x1d1257ac7510d3a) (w 0xde437283191586 0x1d4451c813706ea 0x1c741da838505d2 0x2be633886c495ef)) (q (w 0xde257dc3b50e91 0x2bdc5744afd8286 0x13643624ae9870a 0x1a2c3034af785fa) (w 0x126c25386c495ff 0x2c0e34c87449603 0xc4c38f827906ed 0x2c1e2b78a02960b))))))) (q (q (q (q (q (q (w 0x1b12401c8e51005 0x15bc3954b098d42 0x129c25482a09617 0x157c2ae8746961b) (w 0x1c3408583428abf 0x12a4014807a961f 0x9dc0ea4b118e96 0x2c5638f83769627)) (q (w 0x1f5a58bc27506ed 0x42f187650f4a 0x2c6609983708ecb 0x2c6e17a82e30131) (w 0x1684269853d0b95 0x1f943ec8680963b 0x17e2340c4730f6a 0x1b9c30e47b58db2))) (q (q (w 0x2c7e2f481d48fb3 0xa724f6c0b713d9 0x864123427784ee 0x2c8e02b82589643) (w 0x239a3adc75b0001 0x26fc3e64b2581f2 0x1b8430249bf88e6 0x2ca607c8338964f)) (q (w 0x2cae383871d0e99 0x212596c75115d5 0x3e4284477b8ef6 0x1c2421c861a965f) (w 0x2cce2d085ce9663 0xffa59ac5d90c19 0x26259bc3bb0ea2 0xf44db4b3989aa)))) (q (q (q (w 0x29460a98a50936f 0x2b0a095c03b0255 0x103c21e4ac38586 0x1a9e25f86a6887b) (w 0x10fa21dc40f0875 0x12f42d5443f881e 0x16be25e85ae8b57 0x10b22f8c4130be1)) (q (w 0x12f42d6442d881a 0x8de01f82368b5b 0x8ca118c03f0461 0xfc11a4233807e) (w 0x265615f8994846b 0x43a086c03d0219 0x12e426d410f807a 0x1a601d806889b7))) (q (q (w 0x1aa033c03b00cd 0x12fc15e406b8076 0x2cae1e28b2a857b 0x1322562c4bf1589) (w 0xe421944c98962 0x10d601c84348867 0x14a21bc039086d 0xcc02a40538066)) (q (w 0x106e202841a80ab 0x165a20ec4050839 0x12d42cc4597896a 0x131e25884c68b33) (w 0x178a34ac4b70d29 0x102427245e38816 0x87e01b821e89cb 0x283a4f4c35113d1))))) (q (q (q (q (w 0xc4c1e04a0f8c92 0x28d63148a348783 0x2af202dc54500b5 0xbcc5964abd8c9a) (w 0x268e1ae89a2965b 0x25ea500c3131401 0x104c4e7497b8c5a 0x283604a8a0c939f)) (q (w 0x2b8a54ac40b1529 0x1c044b14ae38eaa 0x28b61898a2c92c7 0x2b52549c0351525) (w 0xd545094ad5959a 0x2ba65968ae89427 0x212000c7630001 0x1dd404247638ef2))) (q (q (w 0x2163be80848eeb 0x1392239c7bd08e5 0x1f1427247798f8e 0x178e3eb85e289cb) (w 0x1dd23bec7e50fb5 0x1f9c3b847758fca 0x1ea63f387a88ee3 0x1eda3adc7e70eb5)) (q (w 0x1f8c3d847b78fce 0x1e3e3f1878e8f63 0x2272c7e309c9 0x1f4c04240018fa6) (w 0x11ce3e98472810b 0x1e123b9c7a50ee5 0x1e943c947858f4a 0x1e763d2879c8f27)))) (q (q (q (w 0x523d1c7a50f45 0x103400a44138826 0x11de23b8014881b 0x52208c4110029) (w 0x103c00a44038806 0x12062408014881f 0x523d2c80b0029 0x243400a47bd9216)) (q (w 0x1f1e48380148f8b 0x523e9c8970029 0x248400a47d790f6 0x1f8e48c80148fb7) (w 0x523f2c85d0029 0x244400a47e7923a 0x217645880149017 0x5243dc8f30029))) (q (q (w 0x20f400a48979192 0x5648a8014907b 0x121a008c011090d 0x4c24340098012) (w 0x121e40784868027 0x10d2219c4070865 0x101c21b4435880e 0x10ce2598432886f)) (q (w 0x10da21ac4b30869 0x205c3e244378966 0x10f625d843c8f8b 0x10fa21dc4bb0875) (w 0xfc4ca443f8976 0x100e4068402901f 0x1e92207c041081d 0x20543de47a58062)))))) (q (q (q (q (q (w 0x121e40b84868f7b 0x1f4a3e3c8110f8d 0x1fcc3eb47d38fee 0x1f6e41587da8faf) (w 0x1f923f1c8230fc5 0x209c3f347e58fde 0x1fbe40d880a8fcf 0x21ea405c7fb10b9)) (q (w 0x1ffc44b4817900e 0x20f63f5883c90bb 0x283200ac81f0029 0xe2c516487b811e) (w 0x22c63a88ae8912f 0x832464c3bd12e9 0x1a1434580130012 0x1e2106c2a10536))) (q (q (w 0x4fc240402b8056 0x187c370862291e7 0x188e18c837c8c3f 0x15cc2bc87110f71) (w 0x1b72483c72f0e52 0x1b944ff490b8bba 0x244638e89e2921b 0xf1448ac71d06ed)) (q (w 0x23cc1bc49198626 0xc64240491d8e42 0x179c37949218636 0x1464384843c92eb) (w 0x14bc41f49958a2e 0x14d449449e38a66 0x21124ffc9e3108e 0x20fa506c5290a6a)))) (q (q (q (w 0x24ba4d6ca0d135a 0x20d2506c84d0a6a 0x15b2516c8cb0a6a 0x14b44234ae98e42) (w 0x20f2596c95d128a 0x20d259dc0150a66 0x1fba59ec8d30a66 0x24da59fc83d0a5a)) (q (w 0xff25a0c9250a5e 0x4a5a1c2f30eaa 0xa6a58ac275162a 0x22125a2c38b00e6) (w 0x5325a3c94d0c6e 0x186a0a6c577032e 0xdaa5a4c7030d46 0x85413383350d96))) (q (q (w 0x78412542678606 0x12cc3bf84369697 0x8440ec8246886f 0x85416682488eff) (w 0x8445494b4d9526 0x99e1d28266969f 0x2d3a5a8c58d0e8d 0x443f24b4f842a)) (q (w 0x4446f4b538026 0xb4c1eb4b558026 0x4400987d296af 0xc3c0f8832896b3) (w 0x44004881696b7 0x244054b5d8026 0x2d625afc0130022 0x1141234b598012))))) (q (q (q (q (w 0x4640258a9296c3 0x66c08f4b63823e 0x245aa4b658096 0x2d9e2ec860e96ab) (w 0x2da637f82190c5a 0x2dae3b187b10869 0x4c004801110b9 0x6444334b6d919e)) (q (w 0x3140874b6f833a 0xd041a2817d16e3 0x2dd6077811a96e7 0xc2c124820f068a) (w 0x2d7e45b8b5e96ef 0x2de626387590f81 0x2d725a9c00916a5 0x83c30e4b5d91f2))) (q (q (w 0x2dee2fc82450bae 0x2df6210863f0bfd 0x2cd2210c4211595 0xee451c4acb841e) (w 0x4c00887d696ff 0x1b725c0c8810012 0xf5a5c1c4090816 0xf625c2c2d1073a)) (q (w 0x2e260c48b87873e 0x2e2e25884b50b71 0x2e3620884130de5 0x2e3e01a80330239) (w 0x231a5c8c5e10c1d 0x91a5c1cb830606 0x8144a64b9380a2 0x641244b959142)))) (q (q (q (w 0x66408f4b97848a 0x5a408c4b998096 0x2e7607288de9737 0x2e7e185834b0651) (w 0xf725d0c1db0bf1 0x1bec4544ba396de 0x2e9e0ce83dc974b 0x47a5d4c20f0c19)) (q (w 0x92a5d5c04b031e 0xb4c4da4bad85aa 0xd2c1dd8340975f 0x2ece3838bb18616) (w 0x4625dac3a7066d 0x7141244bb78326 0x6241ec41c58496 0x1140f1824a9773))) (q (q (w 0x2ef618486dc9777 0xcda5dfc5e90c09 0x1e240f44bc18606 0xcd45a7833683d3) (w 0x7641088244969f 0x299e0228a6683b3 0xfea5e1c1d90eba 0x2dfe1a5840116fe)) (q (w 0x1bca5e2c04d023d 0x20844e04bc789da 0x2e825e4c939122e 0x29643fe4ba18bba) (w 0x2f2e188885c94b3 0x7d43e980d510a1 0xc2c1948209040a 0x1442264bcd8696)))))))) (q (q (q (q (q (q (q (w 0x58e0b1836c979f 0x2f461c7838d10a1 0x15ea512c3bb1449 0x14422547bb8f76) (w 0x62c07a811c97a7 0x25343a7895497ab 0xb640cc83dc97af 0x207448989c097b3)) (q (w 0x20a448f89c097b7 0x2f7e053811e97bb 0x263a5f0c79b05b9 0x8145444be38606) (w 0xc441878b9c9513 0x8b430e4b9d8652 0x190c5f2c70b0bda 0x2fa61698ba697cf))) (q (q (w 0x27025f5c3310491 0x1d725f6c7ed10b6 0x1d0a5f7c7b90bba 0x7a25f8c6990e32) (w 0x1b5c30741e98eae 0xc0c07a8bb497e7 0x29961818a64976b 0x9120adc15b06d9)) (q (w 0x242a5fac2b3055a 0x56c1ec490b8612 0x5ac2db415b873e 0xbc450c4bf782ba) (w 0x1b125fcc3fb0802 0xc1c36e4bfb8d36 0x2ffe2ed897897fb 0x2512600c5e51315)))) (q (q (q (w 0x1752601c9290872 0x24bc4a584d30a7a 0x24d45ed4c0592a2 0x301e22886be97b7) (w 0x302627883110de5 0x1f1a32bc6570db9 0x2f32605c85f01ca 0x8243e94bcd97a2)) (q (w 0x214c1c8888c981b 0x2fe61c68bf8981f 0x195409987850f7d 0x2fc32ac36b06da) (w 0x17a44c5478586da 0x2bfe1028afe9317 0x1002608c67b12f1 0x2a4a609c2f3071a))) (q (q (w 0xce412481df05aa 0x1bfc10c8a550efe 0xff260ac0510c66 0x215a60bc2f30722) (w 0x16844d54c19871e 0xbd42688adc9837 0x307607c833a95bb 0x307e18283070eb5)) (q (w 0x308607b80f30ebd 0x308e3dc85950ec5 0x309618a83170819 0x309e26f84e112ed) (w 0x30a6185834f0689 0x47a5ffc67517fd 0x169459c4c2b808a 0x10b259cc5cf0baa))))) (q (q (q (q (w 0x30b627d842d805e 0x16da617c1710219 0x2852563c119158e 0xe1c1944a158626) (w 0x28fa618c1f7061a 0x74413f4a3f85f6 0x2c5e18c8b169867 0x10ca619c2bf1865)) (q (w 0xf6261ac75b0f5e 0x230a61bc3a3031a 0x17943104c398e2a 0xc3c1a68a909877) (w 0x30fe27386f2987b 0x3106215802d0c0d 0x1002621c2191651 0x10c43054c4585ee))) (q (q (w 0x2a3c36d8508988f 0x1bca624c0f90a4e 0x1b5c3054c4b8bd6 0x962627c507189b) (w 0x13ea628c0430596 0x1dbc0374c5389ce 0x16342dc476f8eea 0x5fc062810c98ab)) (q (w 0x189262bc51b0a2a 0x1c0c34e874f1476 0x1c2c11683489477 0x1b443954c59862a) (w 0x31761c68b9e98b7 0x113262fc6d10e4d 0x64c4cb4c618862 0x94016825e98c7)))) (q (q (q (w 0x2ea63498ba898cb 0x17da62fcc5f0bed 0x163c4e04c678da2 0x67c1ee458f8b26) (w 0x67c4e04c6985b2 0xf5c1ee8c370742 0x12542b887b898d7 0x1caa636c72b0e52)) (q (w 0x31c62b88c6f8e26 0x31aa1c9c3931739 0x307c19c4b9d98de 0x2fae5f5811c98e7) (w 0x142a63ac0f90239 0x307c3bb4c778db6 0xc3c18888de98f3 0x4340be874698f7))) (q (q (w 0x145428b86e909de 0x1b6c19c45178b42 0x3e429584310a16 0x8f408d4c7d8dfe) (w 0x854108875e847b 0x15c42ba87b68ebf 0x32063e6859698ff 0x2702641c4310a19)) (q (w 0x2c9408e4c858aea 0x270433f82da964b 0x1cac39787110e26 0x1ca2643c7750f2e) (w 0xb6c644c7110cee 0x321c2b885750f7e 0xe8c3b387750f2e 0xbbc36047978742)))))) (q (q (q (q (q (w 0xffc5048748990f 0x28e43568ad29413 0x1b545474ad385fa 0x26442e38b089917) (w 0x1d22504c3ff1412 0x264435086c50b8e 0x32365f985069613 0x29605280a10b71)) (q (w 0x1c0c3a181810e89 0x15d46354c8f8d3a 0x19fc5ce4c918ae2 0x3244395872f0e22) (w 0x1d3c3a14b9d9912 0x319c3944c918b42 0x2b2631e8ac898cf 0x28da649c01b0839))) (q (q (w 0x26251bcae7191e 0x17ac30e4c958346 0xd5c12d4c978d2e 0x17ac5984c9985f2) (w 0x6c464a4c9b8d2e 0xa6c3428282992b 0x18f46004c9d8546 0xab4154860c9803)) (q (w 0x16843828514993f 0x1a941de87449943 0x1e9e3d3841a8d4b 0x1a644fb47578eae) (w 0x31be2b98c6e9947 0x26ea352c7030d49 0x3296082870d0a76 0x2b6404c8101068d)))) (q (q (q (w 0xd1e1ae82f705ca 0x1ca25f7c5db17dd 0xce2653c7110ce6 0x1a1413b423d847a) (w 0x121c18e8b8c84ef 0x15b218ec0110012 0xc72278c4f1018e 0x7d44f0431d8026)) (q (w 0x1c6c3828bc69953 0xb0416281d4978f 0x144298811e858b 0xcfe4f8833e9957) (w 0x289a431c86316a5 0xf141ca49f1861a 0x7bc2078620944f 0x29e25a9c5e50402))) (q (q (w 0x2cc12f4a79862e 0xc542074cad84b6 0x184e309843c995f 0x4ba658c025025d) (w 0x1a5c312406b80d6 0x1c6c3a34cb38bd6 0x5dc0874cb58b3a 0x4cc38b836c996f)) (q (w 0x4ce3bd87831382 0x98a3c1c06304c5 0x41c1a14cb980ca 0x32f632f86a69977) (w 0x32fe25f84bd0e85 0xc5c56c8cbb0131 0xef435087449977 0x330e1d783f89983))))) (q (q (q (q (w 0x9fa09ac5590269 0x36420645598582 0x1e743df4cc589f6 0x279618789e48f3b) (w 0x331e0f681fd0fb5 0x174100c20104c5 0x32e0658cb680bb 0x29aa5f9cbf30a15)) (q (w 0xc545484a6b862a 0x32de33286f29523 0x332612d802704c1 0x332e11283cb0681) (w 0x33360c985770b75 0x333e01e803f0689 0x1d143a181810b55 0xfe41de8c9499a3))) (q (q (w 0x86c3074cd38802 0x1d1266ac5d90dfe 0xd0266bc71d078a 0x25da0bec34502fa) (w 0x31b266cc4170832 0x17645464c6d994e 0x67c2dd4a8d8c56 0x9ac32e4cdb898a)) (q (w 0x2a460078a908cbb 0x18725b3c62b16cd 0x97a66ec5ed0446 0x26266fccad00d2) (w 0x27a2670cad9161e 0x10ea671c08b00d2 0x333c4de443b8082 0x338c013825a937b)))) (q (q (q (w 0x9e4f4822505ca 0x202a4f4c6411875 0x202a61dc0e701ae 0x32a671c315062e) (w 0xbdc5914ce58e1a 0x8a438589e89647 0x339e370860093d3 0xdf2626cc4d0a15)) (q (w 0x14242891d0ab2 0x4fe09f831b001e 0x144e289851108bd 0x250c00980110fb5) (w 0x15f42c180128ab3 0x33a610c8c7c923b 0x2f8a675c6d30e51 0x149c5db4be38736))) (q (q (w 0x2d4033452781f2 0x12c0228c78976f 0x33b60e8823298f3 0x15664a180090ab1) (w 0x10fa21ec0410879 0x1294015443f8082 0x12961868c7a8057 0x2d52309c03f0c25)) (q (w 0x22745ac4b5591ca 0x2d262f58b4896b3 0x326a5e8cbd1181d 0x1c3453c4c0f8c86) (w 0x21ee044887a94f3 0x108221bc039086d 0x17945be44218d12 0x29ee2f28a7a96fb))))))) (q (q (q (q (q (q (w 0x332a63dc7051921 0x1d446604c918e0e 0x176325805c9937 0xdea09fc721027d) (w 0xd44013437b8e06 0x2a460068a90804f 0x2c525a9c64116a5 0x21845f64b158632)) (q (w 0x2f764a08bdc97db 0x30f2613c409184d 0x1aec5694c3d801e 0x1d5e20287568d77) (w 0x3132569c00b1975 0x147459c4c4d8dfa 0x2ce625a8c228a3b 0x3072610c0351841))) (q (q (w 0x1c046244c1d8e02 0x1d7e01b875e9847 0x163a4b0c70112c1 0x101466c458f896a) (w 0x31e60198c789893 0x2822584c7551611 0x12fc30f4a098eaa 0x1c6c5aa4cbb8976)) (q (w 0x4fa660c71d0e32 0x3461e413f8016 0x2ba609d8ae8987b 0x9e434286970cdd) (w 0x336635086c09997 0x2afa31cc6391695 0x2afe18c85ed03d6 0xd0a0d0c7870341)))) (q (q (q (w 0x1a94118478786a6 0x186c37385ed13ee 0x1c8a5a5c7030c3e 0x1c8e5c684830902) (w 0x19e4677c5750e5d 0x33ce3168c1099e3 0x33d6390813b06f1 0x188a67bc6830c01)) (q (w 0x1c6458146238e3e 0x33e637387469607 0x10041fd82fd1431 0x33f604287e099f7) (w 0x66c67fc04b0239 0x2f2e1878bca9a03 0x340e3a886990e91 0x1b12682c0e91151))) (q (q (w 0x188a683c6830d32 0x12743604d0984fa 0x1c7464d449d8d8e 0x34363758c9a9a17) (w 0x2452687c67112e1 0x28c08f4915876a 0x1c844908a1e9a23 0x2a8a490c38b0276)) (q (w 0x1b2c394404f809e 0x2a8e3478012943f 0x836150868d0419 0x188c16281790131) (w 0x2d1403b80130bde 0xe2c18c81eb1582 0x9d400680071242 0xb2414b866e968b))))) (q (q (q (q (w 0x5e444b83d1058a 0x288c2f786230e3e 0x1dc03980130766 0x1c490838b0632) (w 0x2a8a14bc275001a 0x162400942c58d0e 0x24841c581570c46 0x188e13a800d000e)) (q (w 0x225e0f9868f14d1 0x2c6c534cb450419 0xa5c00680071242 0xe2c1bb837d02f2) (w 0x29a2551c31904ea 0x9d414b80e913da 0xe2c00680071242 0x188c1b98aa294d3))) (q (q (w 0xa5e074829714d2 0x3456082ed1439 0xdcc074820c86e7 0x1dc13a8375026e) (w 0x1c4908297162a 0x4dc58d838b001a 0x341c5829706ea 0x88c55f407784ea)) (q (w 0x1b643668334841b 0xcec3678332852f 0xcee15c82348667 0x250a1b9cd0f11c9) (w 0x3c419c46239656 0x2bea490c3070d9b 0x250c50ec4bd097e 0x36407587c494d3)))) (q (q (q (w 0x2a8e01280668f8b 0xdcc13a87c5116d 0x2afe3a889428f8b 0x2bee32482f91599) (w 0x1dba534cabf14d1 0xe840ef8149092e 0x1cbc467809d02be 0xf741eb828f0522)) (q (w 0x12fc16989431656 0x27640984af097a 0x1d243a78b9d126d 0x204c25784bd097e) (w 0xe641eb41499212 0x5264a18149092f 0x1d3c49b8c371909 0x1ca464489430e26))) (q (q (w 0xb3c16b86c70e5e 0x12e425f81490596 0x19244848813095e 0x233a04ec09d1102) (w 0x29a447c809d0c46 0xdcc3e2889d0d22 0x11fc25e8475097e 0x32ea04ec2650ce2)) (q (w 0xd3419441498c8a 0xe643a4894284cb 0xdce25e84bf07ae 0x2b3447c876f8596) (w 0x1dda3e2c64915f6 0x2e743db82cf05ae 0x24cc46789630aea 0x1c14383893712b6)))))) (q (q (q (q (q (w 0x15bc4a187130e9e 0x12bc39787291912 0x1b8c33889091026 0x2afc47c49338f8a) (w 0x1f163e2893312b7 0x24ce32481ff1931 0x210a4b1cabf15f5 0x2b3258ac9371306)) (q (w 0x33043a6476f8ede 0x1d3c58a83990736 0xd341ad88cf1286 0x11d425f86b704b6) (w 0x192445b876f097a 0x1a444b188f90f8a 0x1ade44e847f08ea 0x1a4435b81ff116d))) (q (q (w 0x2b3235bc47f08ea 0x1a42126c251049a 0x1f1623f84750be6 0x1f1449d86490edd) (w 0x23e457d86908edf 0x1dbe23f84750ede 0xe843e2c2d71381 0x233c19a8c3718d6)) (q (w 0x2d5449b8b2b0aea 0x1b5438a87130e9e 0x1ca4644872f1286 0x12f423a84bf143e) (w 0x204c257847d08fe 0x23e444e86711212 0x1adc3b78abf041e 0xd3461846b79102)))) (q (q (q (w 0xdf41ba871d07a2 0xe1c1868097012a 0x14011814313fa 0xe1c14d80e913e6) (w 0x7dc23e8095011a 0x8e4b888e4800b 0x1ac41778671000a 0x220435b809d116e)) (q (w 0x9346188022800b 0xf461dd8748849b 0x19c4002824d116d 0x28d2002c6b71102) (w 0x188c5aa424d83ae 0x12f423a84bf0e2a 0x1ca4311c47d08fe 0xdda4b1c6710edf))) (q (q (w 0x79c186821b156e 0x12443ac8789116e 0x2d542fb872f003e 0x1c3c38a87130e22) (w 0x11d451a87290daa 0x2424257847d08fe 0x1bdc2ec82850ce2 0x24ec0a4893f0c52)) (q (w 0x22044b188cf0d16 0x22dc1c380228293 0x27433880050292 0x287401140058d6e) (w 0x233a011c9430ea2 0x24dc3948623173a 0x242440984af0e9e 0xbfc566894305a6))))) (q (q (q (q (w 0x1a2c44e802311f2 0x8e43388097011a 0x11d43484023800a 0x86455b408d88fe) (w 0x2d54467838706ee 0x1b5438787150c46 0x11f423f84750e52 0xf3c3a641498dee)) (q (w 0x1b94375830b061a 0x12f425f88b70292 0x8c20a4c097012a 0x2acc65d85ed0ede) (w 0x2344a18149127e 0x27433884bb012e 0x25e00280230472 0x12fc36382f30d21))) (q (q (w 0xbfe23f84b908ea 0xbfa35bc0e910c5 0x8e0118097157e 0x25e25e84bf07a1) (w 0x287456b830311c9 0x8e44a182ff919e 0x1b9c107862487a3 0x32fc1818789866a)) (q (w 0x1d2438188e50732 0x12fc1e88943143a 0x233c37d84bb097a 0x1401186b10ede) (w 0x1c1428b43d18ce2 0x1dbe14286908a2f 0x1c0c65f870f0e51 0x5244a149639286)))) (q (q (q (w 0x2743388963127e 0x141e880230d62 0xb4c1b9408d811a 0x250c31182fe813b) (w 0x227404e88f90e52 0x1ac4046868b0c7a 0x19c400282390046 0x2afc04b8942800b)) (q (w 0xe643c4402391f2 0x1d2417f8703197e 0x12fc18189430ea2 0x1bec11c84bb097a) (w 0x19ec51a408d919e 0x2345348b54812f 0x23e423e847f08ea 0xc0c19a40238046))) (q (q (w 0xbe455f86c4811b 0x12fc47c80231102 0xcca011c0050972 0x2ab435b409d8432) (w 0x11d425f8b2b11ca 0x52623e847f097a 0x1c4c4e08c9f18d5 0x1cbc3958cdb0cf2)) (q (w 0x17644848813095e 0x166217fcc37194e 0x2ac30585b90862 0x1f743b38695033e) (w 0x1efc3db8c9f0f9a 0xbfc2b8857518d6 0x204c2578ca7186e 0x52446785d91212))))))))) (q (q (q (q (q (q (q (q (w 0x24fc4928b410dee 0x1924322864d1276 0x5264a185b10c4e 0x22744f880c70285) (w 0x2d5466082d30732 0x65c55683dd07b2 0x11fc23a80e910c6 0x524440847d012a)) (q (w 0x1d9a04ac0231286 0xb2c24b4149833e 0x12fc3a786c50e92 0x250c00284b9097a) (w 0x1d3c4a142ff926e 0x25417f802286e7 0x2561cc89828047 0x752011c023116d))) (q (q (w 0x1c3453a42ff8dc2 0x11d610b824887a3 0x1afa23ec0e3116d 0x12e4002802306e6) (w 0xb2c5d34373897e 0x1b0c1b9893712b6 0x12e400280230d7e 0x1623e8843097e)) (q (w 0x1caa011c0ef0a19 0x339419f43738a9a 0x1d7c19c447d8682 0x125e07d875a88ff) (w 0x141a257c5790e5d 0x1e2c0f344b98862 0x1ec421940018002 0x12ee1cd83d683cf)))) (q (q (q (w 0x12f62db848d0b71 0x332a25fc53912b1 0x1bca311c5eb0e3e 0x2ec13046b18aca) (w 0x290c66f46b7816a 0x13ea3c4c5e516a6 0x19043c4478b805e 0x1c7418c8ab08f13)) (q (w 0x17943458a2a9027 0x2206002896c9087 0x232204cc0050131 0x141d9489d800a) (w 0x22de00289928767 0x28e2464c0051321 0x1458d48cf800a 0x23e60028a1291cb))) (q (q (w 0x2b8a458c0051161 0x1450c4909800a 0x24de0028a22924b 0x27b249dc00515a1) (w 0x1456c493f800a 0x4e00280129287 0x42170c00505c1 0x140044011800a)) (q (w 0x256e0028b7e8013 0x2fe24b1c005147d 0x1464a496d800a 0x1aee00286ba9323) (w 0x2c224c9c005146d 0x1450449ed800a 0x28260028ce093fb 0xc72509c00515a5))))) (q (q (q (q (w 0x141a3431d800a 0x1de0028076868f 0x33ea48ec0051239 0x146694a19800a) (w 0xb1600282c4943b 0x12fa002c00513cd 0x1b2c55544bf89ce 0x19b633681d493cf)) (q (w 0x26260fd85e51311 0x288e2dd854d0b31 0x26ea51bc9650b31 0x2e0251cc11d01de) (w 0x1a7430e4a3f8e36 0x8c60e5823094d3 0xf6253ac0cb06f1 0x5a408e4ab38732))) (q (q (w 0x1476440851c956f 0x146e01e80410a35 0x1f1a440c3130de5 0x1c744404abf8026) (w 0x1a7432186be9103 0x26f611689bc959b 0x2d2a568c0c501d9 0x1d4421c869d0c86)) (q (w 0x2b5e2f486f295a7 0x4400980090fcd 0x1d4434e89f695b3 0x44009840c95c7) (w 0x10a4584c48715f7 0x241054b158856 0x18ec31b892a8417 0x2cae26086c49637)))) (q (q (q (w 0x4400480130029 0x4400987ee9683 0x14f42e94b458012 0x4420789aa96a7) (w 0x160c29b891d0012 0x2e7618b8cae96ff 0x180a5fcc4ef0de5 0x12442244c85962a)) (q (w 0x18846648b9c992b 0x18925cec6ef0452 0x31ea351c6a30bd6 0x1a7430f47d98fb2) (w 0x15f45bf4c7b8c8a 0x1a7432287d896ff 0x32be2d387468fb3 0x1d22030c0610131))) (q (q (w 0xe643498cbb8b1a 0x25d64ba8b14997f 0x3326667893b11f1 0x332e04c893b161d) (w 0x2ee35f80bb0d81 0x1f8a669c96312d5 0x338600480110026 0x262672c0111079)) (q (w 0x169c3a14227844e 0x19146434cfb8e36 0x344e260844e990f 0x34560db81a70131) (w 0x81e21582070c09 0x345e38d85a70e99 0x26268cc2fd0d91 0x1c645244d1b8b52)))))) (q (q (q (q (q (w 0x32be38d8cae9493 0x112268ec229068d 0x1c6c0094d1f8982 0x4c6724d218e32) (w 0x341442a4ce58012 0x348e070840e9a0b 0x2e3268dcd1b0e8d 0x26f2692c0d901d6)) (q (w 0x58c3c249bd801e 0x1e162748ae882c7 0x1d9a574c4b316d5 0x2a0c3df8187032a) (w 0x8ca5b5cc6f1912 0x349e1a48377057e 0x7461a481d106ed 0xf72030c03b00c1))) (q (q (w 0x10c442f4d2985ae 0x7460e88d269a57 0x33b2693c0a10341 0xddc1a082bf857e) (w 0x23941514ced8626 0x38c4604d2d8d16 0x34406f87ee9a5f 0x7b40fe88169a63)) (q (w 0x1d6c3c6821e9a67 0x29c16781a09a6b 0x2620d0c3d907ae 0x7ac12c82df05da) (w 0x34de3ee869483d7 0x16e20e8c31303a1 0x191c22e4d398156 0x17646794d3b8846)))) (q (q (q (w 0x34f607188ba99e7 0x119269fc1690a11 0x348a6a0c64d09ae 0x2e1a691c9f901a6) (w 0x116c21e4b87831a 0x1cac63f877688b7 0x348c6524c7f9912 0x348e1aa870d020a)) (q (w 0x1f5a6a1c20910b9 0x34e26a2c20903ea 0x12542fe4d39814e 0x350e0fa8d429a8f) (w 0x352601a80370665 0x1f9a0a4c18d0291 0x28426a5c1f50412 0x86459a4a1183e2))) (q (q (w 0x5e60bc8142966b 0xdf26a6c0dd10a9 0x32320bcc37702f2 0x148e29186330862) (w 0x972646c1fb19cd 0x7fc1944d4f83f2 0x18a45424d5186b6 0x354e2f489fa950b)) (q (w 0x1de2216c42d18a5 0xb445ee477992e6 0x32243e28c6a9aab 0x31ac1678d57986e) (w 0x355616c8d549ab3 0xf6a6a3c4911a8d 0x9721edc11f18a2 0x472628c20f0086))))) (q (q (q (q (w 0x32243e240a5814a 0x356e158860c8f8b 0x35760f681fd1079 0xdda6afc2d30c71) (w 0xc443e94d61861a 0x35407287d69ac7 0x26126b2c86f00ee 0x12a458089858586)) (q (w 0x19cc39344a9961a 0x14431d824a961b 0x13bc08485188497 0x359e34586c889df) (w 0x35a61c382050651 0x1dda514c1f51451 0x2dbc1ec4d6b8332 0x1f1616787c49adb))) (q (q (w 0x1f5a6b7c30b0651 0x35c6437820303e2 0x7dc0f681fd0fa5 0xe1c4184d719ae2) (w 0x1c2c5404d73906e 0x35160ff8d449503 0x2bf6242871f15f9 0x35d6203840b0c15)) (q (w 0x96a632cc6519bd 0x1e0c04c4d778442 0x96a3c1c64d12c6 0x19344b18783044a) (w 0x79402380208f07 0x144124402180da 0x101420585f680db 0x440048abe9af3)))) (q (q (q (w 0x35ae0c48d6a957f 0x349a6bdc6710d7d 0x35cc4194d278066 0x35f616f80989ae7) (w 0xf726bfcc1f066d 0x42c04c4d81832a 0xc2c5e5410b807a 0x1a8e38186a29797)) (q (w 0x33ea524c7031491 0x1c1468b4cfb8e0a 0x13be38684ee9a2f 0x225a57bc75515ed) (w 0x18f442148978bd2 0x220638388809087 0x28424c4c63d1311 0x1bf45464a11870e))) (q (q (w 0x35060318d40951b 0x2862574c03915d1 0x1c143ec4a198ea2 0x2e763728b9c8fb3) (w 0x34724dec3151379 0xd546644d1d8e16 0x7ae00681ea9993 0x35ba59ac62d1669)) (q (w 0x102c5f74d6f869e 0x148e37e852297df 0x35a2010c4190041 0x1c2c4de4d69861a) (w 0x33263838cc8937b 0x117a59ac6ff1669 0x4c5c6406180c2 0x74c2f84b8d8012))))))) (q (q (q (q (q (q (w 0xd345404d838cd6 0xe401b860e9b0b 0x18bc314892a9b0f 0x195624a86549b13) (w 0x362e07580d91079 0x20f26c6c5790e55 0x36026c7c0d701ce 0x258c50b4d8185b2)) (q (w 0x15e43404d918c9a 0x33de2f38cf69b27 0x141a6cac4190895 0x1f9a6cbc54d09be) (w 0x366e0758d9981b2 0x10326cec6e31859 0x367e27d878b01ae 0x33126d0c0eb0fc9))) (q (q (w 0x31dc5474da38f16 0x35c073801498ef 0x369e34686c89b4b 0x182a63bc0f918ed) (w 0x2c526d4c6510bbe 0x1c843794dab8e42 0x3ac06c80149b5b 0x36c634485fe9b5f)) (q (w 0x36ce3ba87c10991 0x36d633f86770f7d 0x1a243034db78ae2 0x36ee1818a8e9b73) (w 0x36f61c4838710a1 0x36f4429838b1119 0x36f633c8bda8717 0x36fe37685ed1b45)))) (q (q (q (w 0x118c22e80b51545 0x107c5844aa38846 0x3492584c78b09f6 0x180c37086e70bd2) (w 0x3706211864b03fe 0xcdc10e821b1525 0xc41e4dc3866a 0x19343634dc58016)) (q (w 0x22fc21c88b89b8f 0x372e1a687829b93 0x25bc16d88090f39 0x1e763a78a2085b7) (w 0x243a404c6790e5d 0x1e76489891f0f3a 0x30ca510c67f0e5d 0x7403746698cd2))) (q (q (w 0x270200ec291051e 0x270a037c90f1032 0xb2c1ee428f8ace 0x1be498806e8523) (w 0x34fa4e1c15f1735 0x1a743a64b9b82da 0x134417a8da69867 0x76157801c9b4f)) (q (w 0xabe24380111719 0x121e474839b11a5 0x99212ac25506c5 0xd02132c30b03ee) (w 0x1f442cb4b8d878a 0x134c2d08b529b9b 0x1d3c58e4b538e9e 0x373e0318460963b))))) (q (q (q (q (w 0x29b263bc70118ed 0x169c28c4dd189ae 0xc1c00044ed89da 0xc1e07c809c8003) (w 0x1f6a6e9c2c50c09 0x1472072c0e501aa 0x14dc60d451d9462 0x37563a089809837)) (q (w 0x31ea6ebc1ef04b5 0x2c546d84c7b8452 0x192c37789fa9b63 0x35f412d4dd99b82) (w 0x161428e4cad995a 0x147632684d30a82 0x1d32599c5371665 0x1e5c4c14d7d8dd6))) (q (q (w 0x376e0ce83dd05ae 0x31fa6eec6890d91 0x89c3ec4c7f9712 0x172c0b8843d09b2) (w 0x2fc45bf8b33163a 0x277c382851b1836 0x89e29b85a109ce 0x14b43bd8dcd0a11)) (q (w 0x1f66432886101f2 0x1f642bc899f00dd 0x1b4c3898aed14b2 0x2cce394872f0daa) (w 0x1c4c26f83730a11 0x21945f680f90a5a 0x181c65a8b1486e7 0x7fc3248cf719ce)))) (q (q (q (w 0x19fc1b98c6f1792 0x16c459986710cf6 0xe841d18c8915da 0x2cce0748d2907b2) (w 0xb3c1ec89c31495 0x234429683dd05ae 0x2acc59987fd119a 0x19fc67587d89667)) (q (w 0x1fb4644837308d6 0xe8416783d686e7 0x14221b9c3730fb3 0x2dfe36987130b2e) (w 0x36d426f854d0a11 0x1f445bf872b0e52 0xdca5bfc77b0ece 0x21521b9c5b101d2))) (q (q (w 0x6641b98bc981d2 0x2bb459981910312 0x33dc58a860686e7 0x23542a581ff0c92) (w 0x1d9c338867b1b6a 0xb5c1678b890e52 0x231c3fe88cd07ba 0x263254fc715153e)) (q (w 0x263638a83030736 0x2b246cb843111ad 0x19ec33f88d50f76 0x232c644872b0e52) (w 0x2154296851d0876 0x1ffc46388cd11a2 0x1c5454f8191131a 0xdce57685b106e6)))))) (q (q (q (q (q (w 0x28c1d083a312dd 0x147608e83dd07b2 0xc0c4c6c39b151d 0x2cce0748850953f) (w 0x3e4296851d0322 0x1fd444d888f113e 0x142a1b9c22706e6 0x1432675c4070812)) (q (w 0x2dfe5bf84b3096a 0xf645c783a319d6 0x14b41ee82d7059e 0x2bb42d888b901f2) (w 0x1f643fc8b7e9b9b 0x22e407c852d19d6 0x16c46e681890332 0xdcc44688a915da))) (q (q (w 0x238c6ed4189844e 0x36e2113c8e911ba 0xa3c1bf437392ea 0xdca471c00f03a6) (w 0x3a447185f103fe 0x1a7427386f30c4e 0x1a643a385a7055e 0x1c7418687050e8a)) (q (w 0x246c49e8dda86e7 0xdcc3064db9929e 0xe643a286930662 0x139c18686f30bae) (w 0x36e408c87050e3a 0x89c38e87450d3a 0x2e3c1ec83990736 0x2dba1b9c6fb0e0a)))) (q (q (q (w 0xdce1b98dcd81d2 0x224469c871d16a1 0x2e9c1cc839b0f2e 0x226c44a87f51306) (w 0x1c141b98b519142 0x17c407488e286e7 0x1bcc6e0869d0d32 0x1c7418687450e8e)) (q (w 0x1c1428d8399090e 0x15bc6df48e389ce 0x19ec314872f129e 0xc343798dc1129a) (w 0x139c382851b0e3a 0x35b60748d6c9bbf 0x148429989ff11c6 0xdce0c4811106e6))) (q (q (w 0x35d43e0862f098d 0x12f42dc87970eea 0x36e416b88bb1716 0x1bec3ec8b8f07ba) (w 0x67445d44bd8746 0x1a742c684bd11c7 0xe643a287470d26 0x37864c188ba897b)) (q (w 0x12f438e8801044d 0x12f65a88de10736 0x12f45a8c5331175 0xdce0c483730e0a) (w 0x2dfa25ec1991a51 0x244c40e894501f2 0x10244b2890e9a53 0x2e2c5c78ddb080e))))) (q (q (q (q (w 0xe8c5dc4de1833a 0x12f46f08d289773 0x4445968bb90fb2 0x67428e4d298df6) (w 0x226c44f88a101f2 0x4445968d290fea 0xdce0c483731a53 0x292c0b689971791)) (q (w 0x2f2646687fd06ce 0x2f244618c3918fd 0x67446687fd118e 0x260c5d382cf05ae) (w 0x234c59e88a91793 0x6240888373111e 0xdce4098d248313 0x139c28d871d061a))) (q (q (w 0x245c6ed4c7f8e0a 0x2e3c6ef86291716 0x139c382851b1b82 0x33f434a4ddf861a) (w 0x377c3054cfd896e 0x31fc2178db9087a 0xc3437985d71376 0x33f4382871d09ce)) (q (w 0x1f645dc8c89171e 0x31fe54c84bd0df6 0x253448b89391bb5 0x18bc31a8db90bca) (w 0x24144918dda9bbf 0xcc408c4de19252 0xdcc6dc4de38c1a 0x175c37d881f1bc6)))) (q (q (q (w 0x1c74273830d0de6 0x1c141cd8b8f044e 0x207e074885a86e7 0x318c40f8b8b1bb5) (w 0x1c1428f858d06e6 0x10f21b9cb8f09ce 0x207e382850f1866 0x74c33586a104fd)) (q (w 0x26dc288837f0e9a 0x37846ef881f06e6 0x1bcc67e8c7f0a72 0x2e3c113871d061a) (w 0x1d3c27387050222 0x32245dc87d9097a 0x1d3c6e6839b0732 0xaba0e9c74f1ada))) (q (q (w 0x2d246df8d170942 0x146c27e869d1806 0x89e38284e70de6 0x77402a8a93022d) (w 0x89c6dc8a3503ca 0x37043b4894d0cf6 0xb5c38e830d0eea 0xf641ee8399090e)) (q (w 0x244c27387050a36 0x1f64326881d126a 0x27fc29a8dcd1772 0x4440e985210a66) (w 0x22bc6ed40558e9e 0x238c45d8b8f1716 0x6243a7805516a2 0x147c29c881e80ab)))))))) (q (q (q (q (q (q (q (w 0x34e438e858d13be 0xe6c3cb80ef1122 0xf744c1851d0732 0x1d3c450819d0a66) (w 0x1543fa88951136 0x15627387050312 0x62402a874f1a51 0x234c59e8bc880ab)) (q (w 0x22a4447874f0222 0x10f20e9c18900aa 0x7fc3828c1b1bb2 0x57e0af8ab6844f) (w 0xdce185834b0681 0x1be4218862f0c1d 0x72c0e783408943 0x7fc3248262839f))) (q (q (w 0xa9c143896e897b 0x1ca41b5815b07ae 0x1c6c2b642878e2a 0x144638c8c4a854f) (w 0x103a28ec171021d 0x19ae52281f50412 0x1c544488a1b11d5 0x322445147698e56)) (q (w 0x2a8443a4797994e 0x295a471c887103f 0x2cf60f08ab78cf6 0x7d42084b498c6e) (w 0x8e40e94b518412 0x101c3e88a369793 0x2ac4e0877b1496 0x123c369871102da)))) (q (q (q (w 0x1cac63185bb1716 0x2e3c5568c6f0e5e 0x14cc2bb8ba70556 0x3e46754a37833a) (w 0x1c4438a89c1075a 0x1e7c397872b091e 0x16ec2cc86f90ef6 0x2e2c5c7877b0fa2)) (q (w 0x67429985b702da 0x1bac0118348875b 0x359a011c7070e8a 0x8840f5477b8c92) (w 0x2e2e06c8d328f3f 0x300e23c84850d21 0x19ec43b863714ad 0x19ec54e4c3391fe))) (q (q (w 0x31fe387872c9897 0x224a625c5771895 0x205c0fa81f11866 0xb40eb80d91716) (w 0x1c0c5344b8b915a 0xdda619c64514d3 0x2af449d427d84fa 0x20b2675c7070682)) (q (w 0x34a62bb8d1781d2 0x1cac24a8da90d01 0x1c1c5c64d338e52 0x20c403b8d8e971b) (w 0x1bcc1878da29acf 0x1b1a6b6c70909ce 0x1c445864d8f89ae 0x36a638f8daa961b))))) (q (q (q (q (w 0x14326d5c38910b1 0x3e463b8c4d197e 0xce415a8c78997f 0x36e610c809d166a) (w 0x354a036c63300d9 0x143c21d4d538c8e 0x1340cd811c8a1f 0x37362c68c829b83)) (q (w 0x1b7266bc69d19ad 0x198c0ea4dd98e2a 0x17bc5844ddf8bde 0x1be445c4b098dda) (w 0x109420f8afa9bc3 0x4840628c2e884b 0x1c6465b874495f7 0x24946ea8af6985f))) (q (q (w 0x6dc2004af78ea6 0x375646783fe996f 0xeca035ccb100d5 0x378e20083f9036e) (w 0x130c3ad80490899 0x12602789c10eee 0x13e3228b9d1501 0x1442537c5e514dd)) (q (w 0x3ec0244a818e06 0x177c14b8339056a 0x18442c986d90bc2 0x10c429184a11576) (w 0x12631d86f90432 0x32fa55dc0e91159 0x2e7637b862f0862 0x17dc00f80011b85)))) (q (q (q (w 0x18a42ec86fb146a 0x32fe07188be8003 0x212a6f2c0e910d5 0x19e44e08b89197e) (w 0x209438a8b850e52 0x254c653893d1236 0xd8c48c8956997f 0x1f9c0f882750652)) (q (w 0xc3407180d901d6 0x31bc65f88ed070e 0x379411c83d31b02 0x2cf44524cbf917e) (w 0x32fe4a98637197e 0x36de3958db70e51 0x1bb42758dd30821 0xb161628bbe9ba7))) (q (q (w 0x1f9a5a6c77f1699 0x19526f3c20303e2 0x1cac05f8553028e 0xdb40ad83d90e52) (w 0xe6c18186fb066e 0x24f448d815b8e2a 0x37c0f687e68cab 0x2d246a589529bd3)) (q (w 0x36626f5cde7114a 0x25fa6ccc1ed03fa 0x38c4258a37946e 0x37b6074886b1202) (w 0x1f9c535879f144d 0x1c1c6a880df01a2 0x332402f8089069e 0x2a0c45240d18616)))))) (q (q (q (q (q (w 0x13a42798dd281bf 0x189c4fd89a4944f 0xcfc1cc83da9aa3 0x24b429a811901de) (w 0x32d456c43db9096 0x1d3c44b8a27185e 0x2a0c1ec88a50732 0x1f9c4258d4b0322)) (q (w 0x209c07580e301b2 0x1c1c6f6894f0616 0x22244ab80e910d6 0x2a446cd4c2f9202) (w 0x30bc1a6822701a2 0x1c1c6f6894f104e 0xe52068c95701d2 0x5f41ed80630f3e))) (q (q (w 0x8840c88ccb171a 0x3643f3884b187a 0x366419480eb01c6 0x32fc444834d1922) (w 0x209c074886b01a2 0x255c38389010616 0x89e33d8c6681a3 0x2f21edcaad10d5)) (q (w 0xf8c21e845108aa 0xd0c4dd894307c2 0x28144a94c2f8e1a 0xf6e07483da98cf) (w 0x37aa65ac0eb0fcd 0xba44644ccb81b2 0x22926ccc3f907f6 0x29f40fb89530cf6)))) (q (q (q (w 0x22226e9c0d10616 0x1c543948dd31996 0x1aec5144ccb864e 0x1ca45a4867112a6) (w 0x23241ff896d114a 0xeec3a983730456 0x255c068834b104e 0x1c1c4ab46bb8e2a)) (q (w 0x192451446bb8d76 0x1ca433d867112a6 0x22240688c5d114a 0xf6c4a78d9b0d76) (w 0x22921edc7151996 0xee400246bb98ce 0x1f9a4b6c40107f6 0x293406281cd005a))) (q (q (w 0xddc1a582bf067e 0x23b406883af0702 0x35ba15fc30b07b6 0xcfc23e80ff1bd2) (w 0x294c1d7834b0616 0x3441ed88ed0702 0x31c4b4447d857e 0xd2c526826503fa)) (q (w 0xafc23e82250702 0xc2c4138a5306ee 0xf6c4768381075e 0x3143f340c781a2) (w 0x29341a181cf005a 0x23b41d780c70dbe 0xc2c068834b07b6 0x352c6f386ba818f))))) (q (q (q (q (w 0x34637583290e1e 0x73e14982b704fd 0x253a068c0d901a1 0x253a149cc4b0eaa) (w 0x23b41498c4b1b32 0x254c45281cd06ee 0xc3c6548b5b0652 0x3ac07487e710d6)) (q (w 0x34606c80d1104e 0x177410882690391 0x73638287448393 0x255a134c30d14f9) (w 0xa4e38a88ed076a 0xafe06c8b5b1969 0xafc45282931409 0xaa421b40d181a2))) (q (q (w 0x254c6548d9a8527 0x25c447640d181a2 0xe34452867b0702 0x242458e42bf81a2) (w 0x14dc28b43db96a6 0x340c1f08d06886f 0x15f42de85c915b2 0x2b6223ec7550b06)) (q (w 0x260434486830b3a 0x209c1f1892515ee 0x16946ea45178eaa 0x17422e4c7550b8a) (w 0x1a8446483ff0d5e 0x11f428b85c90e92 0x27b223ec755104e 0x172c3a483f10d52)))) (q (q (q (w 0x2b622e4c7550b9e 0x233c4fe86890d06 0x145c2e4859d0b4a 0x1a0c3024517904e) (w 0x17a428b84f9123a 0xc9c07580d90fce 0x33e223ec0d108fa 0x11f44a945178dc2)) (q (w 0x2aac4ab894f057e 0x23b438a838f10d6 0x462068c0d10702 0x31ca15fc0f5030a) (w 0x10d457487af042a 0x1b6c270847e886b 0x46c02284350a16 0x1bec5d582bf14be))) (q (q (w 0x63c67f443581f2 0x270c0b0896088fb 0x255a23fc0f50232 0x14d44a4892d07b6) (w 0xd6442588270a5a 0x10f421b45c981a2 0xd64413895707b6 0xf6e063875501a2)) (q (w 0x10de26985411a75 0x21aa2eec0510235 0xf6c4a480e9086a 0x24f448d88250b92) (w 0xd5c44483591096 0xf6e06388d701a2 0x299431b8ba116c5 0x24522e4cc2b0df6))))))) (q (q (q (q (q (q (w 0x149c4a446a9861a 0x1c741da87470e0a 0x318c47689570b1a 0x253c299886b155a) (w 0x3441ac884b07b6 0x34607480c711ae 0x130435e8ae50b71 0x1b0436287490b1a)) (q (w 0xf6e1fe89910d42 0x1aee33d81e114b9 0x1af638985710e4d 0x346068875112ad) (w 0x23b236fc6471455 0x240406388d70caa 0xe6419b465581a2 0x36458b8cb48fcf))) (q (q (w 0x255c38e8055070e 0x212c0c883d90732 0x31c32a88d701c6 0x15611c80d11202) (w 0xd8c0c88d6901bd 0x222465f80e31096 0x2404063865500aa 0x2c7a02acde501a2)) (q (w 0xe441ed40c7841e 0x375a068c75105e6 0x16410040df8442 0x34546868cc88403) (w 0x1d4459b8707149e 0x37421edc35105f2 0x22c32686c7197a 0x249468d465589ae)))) (q (q (q (w 0xbc41d948258e0a 0x27aa425c40107f6 0x1132093cd15024e 0xb24353486b8142) (w 0xb8e1718cd89113 0x3c18c828f06f1 0xdd418d828e914b 0x1d1c4528ac306ee)) (q (w 0x22fa452c71d0e8a 0x15c6a7405580aa 0xa0e009828280af 0x22fe3f280e90ff5) (w 0x1ffc01e8c290ff5 0x29dc3f248d7807e 0x2f2c1a4839901d2 0x2c46b8dc50ff6))) (q (q (w 0xfc0068003007a 0xd2c66748d78ffe 0x1fec3ff80031796 0x1fea46bc8d7100e) (w 0x1c1c41548ed81c6 0x1f923ffc7ff11ae 0x1c1441548d781d2 0x2cfc484c9bb1203)) (q (w 0xc01e800b11da 0x246e2908041001a 0x2c45fc527117d 0x24763ff800d0006) (w 0x2426020803d1211 0x206a496c7510e8d 0x2c00a8909123a 0x344768dc50006))))) (q (q (q (q (w 0x237c55687e491db 0x2c1c0838f1213 0x235a48ec00d0006 0x7c2fb493d8326) (w 0x66c0524949946a 0xac410c8ae8814b 0x3e437d8a8f0672 0x2c45f8014929f)) (q (w 0x1ffc0068dc50006 0x3449e8014917f 0x37143fd80030016 0xa4c123493d801a) (w 0xa4e028824b14aa 0x18ec31a8d451045 0x14459049538016 0x35c404b882292af))) (q (q (w 0x1c2402a89571a8a 0x254c0eb87ff0016 0x163463188d692a7 0xf44a988d78a3e) (w 0x14e440884e70082 0x371445f881b11da 0xc00580151236 0xf446b4953801a)) (q (w 0xc00580150082 0x1fca01ec4e7001a 0x1b9419483571956 0x5448e8953007a) (w 0x346e280030016 0x14e4408893d1236 0xf645f881b11da 0x2c0748a370fc9)))) (q (q (q (w 0x371400a800d0006 0x340058003102e 0x1fec07187fb007a 0x9140518246807b) (w 0x14dc480851a917f 0x253a28dc03d09ce 0x11f408e86db00a2 0x371407c85090a1a)) (q (w 0x1bec00681830376 0x235e3ff803d1236 0x235c4ce80f51b89 0x2d0c10c86310376) (w 0x1c0c34987f300aa 0x9fc3a3874913ba 0x1aa44888afd051e 0x200c252871d076a))) (q (q (w 0x23c043803f0076 0x146c40d87ff0122 0x343f2803d0ea6 0x371213fc0030016) (w 0x340c181bb150e 0x146c40d891b0ffe 0x310c3f9428f807a 0x341ac83571b8a)) (q (w 0xe6454748d78ffe 0x235c07183fb1b8a 0x1ffc37d800d051e 0xf43a9851b1036) (w 0xfc51d8826851f 0x371454783990082 0xc0c006803d01c6 0xa3c28d881b0ffe)))))) (q (q (q (q (q (w 0x20ac13f8303051f 0x1fca13fc0e90ffe 0x2dfc411847d1266 0x1fdc3f28bb50cf6) (w 0xe341c7872911be 0xce4158827f0702 0x14244b086db0da6 0x203401880030016)) (q (w 0x16c448d86fb007e 0xf40718dc501f2 0x146c40d87ff001a 0x165c2bc89be84ff) (w 0x2ed46448c6f0e56 0x237c3fb87e50e2a 0x2c1c0838d071e 0x203440a800d0006))) (q (q (w 0xa3c3ed47f78ffe 0x1fdc001800b0606 0x340718dc504fe 0x1ffc37d803d0b62) (w 0x204452f87f2851f 0x19ec41184371266 0x371407c8041007e 0x1ffc006803d01c6)) (q (w 0x1832020c51b1036 0x27436c8c79056a 0x11fc46b82190c62 0xc46b484350236) (w 0x246c37d880d102a 0x340718dc501f2 0x1fcc28d881b0ffe 0x10de01d803f13ba)))) (q (q (q (w 0x1fde08d847f1b71 0x203440a8031086a 0x1ffc07c891b0df6 0x27743f984371046) (w 0x2c39480410fa6 0x38c6e2803f0006 0x146c40d800d0076 0x21c048828f1006)) (q (w 0x2c00687e5011e 0x1e8c3ea40318006 0x5b415885970752 0x1b542ab8a8f0672) (w 0x16c437d828f0062 0xf40718dc501f2 0x146c40d87ff001a 0xc6074880704fe))) (q (q (w 0x3a43f281910231 0x3e4001800d0016 0xc43ff851b1036 0x38c3f540039236) (w 0xd82001c7fb0006 0x2e1fe83fb05d6 0x3617c86490d91 0xc618683811221)) (q (w 0x15201dc63d00a9 0x182421e403d92d6 0x10630486a6807f 0x152043c609087d) (w 0x17ac02a408f8bca 0x9fe30485f08123 0x152147c61700a9 0x186c02a44378d3a))))) (q (q (q (q (w 0x10fe3108054887b 0x15228dc61d00a9 0x189402a45e58c3e 0x8de30482368bd7) (w 0x8d2119c6090465 0x182440742358c12 0x185e32180548be3 0x15230dc63f00a9)) (q (w 0x1824327461d8e16 0x188632080548c3f 0x2272312c64500a9 0x1c2402a463d8c12) (w 0x190638180548c7f 0x152114c22900a9 0x185402a45ed8bda 0x190e34b80548c2b))) (q (q (w 0x152322c69f00a9 0x8b402a44398872 0x88e1118054845b 0x15230cc61900a9) (w 0x281c02a422f845e 0x1a5e52d80548c9f 0x15234eca4500a9 0x2b9c02a469f9562)) (q (w 0x1c0e30489a48d4f 0x152384cb7b00a9 0x2f9c02a470b97ca 0x1fce57a80548fd7) (w 0x1523fdcb7d00a9 0x323c02a47ff9592 0x201e53d80549007 0x152406cc9700a9)))) (q (q (q (w 0x316402a480f981e 0xdee1bd80549023 0x15240acb3100a9 0x300402a481b9326) (w 0x1a9635280549047 0x152413ccb300a9 0x188c02a420d841a 0x20ae5a580548c47)) (q (w 0x1523c4c78900a9 0x204c02a48439086 0xcee304833a9027 0x15244ecae300a9) (w 0x1a8c02a48d795a6 0x237e56680548d47 0x152476ca0b00a9 0x334c02a49019492))) (q (q (w 0x246e4c480549223 0x15248ecc8700a9 0x26f402a493d9372 0x254e68e8054929f) (w 0x33b20e8c60903a1 0x182422d49698c12 0x25ae4f4805488b7 0x1524c0cd8500a9)) (q (w 0x290402a498999ba 0x26966df80549327 0x1524dccc7b00a9 0x144402a49bd94d2) (w 0x26fe61980548a23 0x152335c66b00a9 0x2a0402a404f809e 0x27b66b6805493d3)))))))))) (q (q (q (q (q (q (w 0x1524feca6f00a9 0x18246c1405599ae 0x281e3048d50940b 0x1952505c609185d) (w 0x182444446558c12 0x1a841de87488c13 0x8e65d80229113 0x189430e8229087d)) (q (w 0x193426b8dce9477 0x2916074880a9483 0x3b418f83211431 0x1f6c64d88c9148a) (w 0x232600186eb0dca 0xc04076898d1795 0x1b9441e8c1b0fde 0xc0640b8a45081e))) (q (q (w 0x232418084a51015 0x328459f43018fb6 0x1fbc59f8a869193 0x3494440870510ba) (w 0x29143f280ed0322 0x12042418b551982 0x1f6c208841308ee 0x3b6001883d0602)) (q (w 0x1c1442e8a9f0fdd 0x2cea240c83d0e0e 0x104420785211192 0x1fbe08887db0006) (w 0x298419183250539 0x36d41a483430fa6 0xe6c394885d0ce2 0x12043b383670e2a)))) (q (q (q (w 0x28c077830101da 0xb2c15583991386 0xf6408f8119002a 0x64451b8c6f07ba) (w 0x100c24180e90fca 0x202c08887bd0f4a 0x28e00187ef0fb6 0x1792076c5390a29)) (q (w 0x2d3408d43018446 0x2e42201cbab00a2 0x15dc39744818866 0x2623f7c6710f4b) (w 0xc31e40998006 0x217600189ce8c7b 0x22da1d9c0030765 0xc46748b78006))) (q (q (w 0xaf600182bc9193 0x23e2467c00311c9 0xc45848e58006 0x23e600189249163) (w 0x24ea492c003126d 0xc49f49378006 0x24fe00189429277 0x11da4a1c0031329)) (q (w 0xc20844778006 0x120e00184828823 0x104a4c6c00313e9 0xc20644138006) (w 0xb8600182e0881b 0x256a479c00311e5 0xc4b1495b8006 0x26560018c2492c7))))) (q (q (q (q (w 0x206a4c8c0031321 0xc504481b8006 0x27d60018cc4939f 0x28621a3c003068d) (w 0xc3914a098006 0x28660018a1c8e47 0x3492002c0030009 0xc4884a1d8006)) (q (w 0x29160018d149223 0x34b24a9c00312a5 0xc3c14a498006 0x294e0018da28f07) (w 0x269252dc0031b21 0xc6e549a58006 0x29be0018d9e94d3 0x378a53dc0031959))) (q (q (w 0xc6754a818006 0x109600184249563 0x2d424f6c00313d9 0xc5134ac98006) (w 0x282e0018a0a944f 0xf6a068c00301a1 0xc41243db8006 0x212e001884a904b)) (q (w 0x25b2093c003024d 0x18fc37940038006 0x1dc0bc496d89ce 0xb8203bc00f04ea) (w 0x5e64258a81034e 0xae40b880b70131 0x3cc08d4a8187f6 0x2b4e080833e959b)))) (q (q (q (w 0xfb61ae83ed000a 0xfec20082fd127d 0xd4c59b4ad986a6 0xf6e1dd83da95c7) (w 0x24fa573c93f07fd 0x2912574c04f00be 0x2bd656c83f9076e 0xf3a57bc3b306f1)) (q (w 0x60449282bb126e 0x1d143a186c10176 0x220215dc4370c4a 0xf621e7c919140a) (w 0x1bca440c39f030e 0x2bf62f6861d062a 0x47c08d818f1525 0x239649f88e4963b))) (q (q (w 0x193a590c05f025d 0x18942f2464f8a72 0x2cee21b87429663 0x36ba59fcb6f1505) (w 0x69c4644b43977e 0x19aa57acaf5034f 0xc4400a4b4b81b2 0x2d6c6d74b4d861e)) (q (w 0x190421b874496a3 0xec04789bc96a7 0x2df62f4841296f7 0x13a5bfc2b50d29) (w 0xd4417c8abd127e 0x2644458404f8452 0x2444032843a9163 0xdc2488c3551372)))))) (q (q (q (q (w 0x15e451042898512 0xae615c823086e3 0x2dec04787f30c02 0x200c464881a957b) (w 0x6dc47c481b9936 0x37620dbca0907f2 0xd5c4f04a098606 0x2e466d788ba93c3)) (q (w 0x169c27689a90219 0x1bcc4128b090112 0x13e420f8d211936 0x1c142738751001e) (w 0xeec1df810c8113 0x13b6382855f09da 0x43436287410a31 0x1d441dd83bf1192))) (q (q (w 0x33cc442410d8e0a 0x16a446486c90c9a 0x157e3a888df1142 0x4342af8c7f0e8d) (w 0x13b42c584cb094e 0x1c1404484fb0ade 0x148459689ff09ce 0xc3c00781451a7a)) (q (w 0x2263a888bb1722 0x14543a4803f086d 0x139c2748cd0821b 0x8b45d844ed8dd2) (w 0x15cc5ed455f8c82 0x63c0c28a6517fe 0x234c37d85c914ba 0x348447484890abe)))) (q (q (q (w 0x10dc276869f1026 0x2d1c0f0897b0c82 0x211c49a8913110a 0x2e4418788a11a7a) (w 0x253404487511176 0x17b411189be8113 0xe641818dc28abf 0x26c59b83ff11a6)) (q (w 0x24a4034812b0042 0x244c12c8c990c9a 0x34f442388a1126a 0x1bdc1ab82f90ea2) (w 0x15cc3bc40219176 0x1cb407880f903ca 0xc0c36e8339146a 0x84107822111a6))) (q (q (w 0x1c542af86f70bb2 0x7b41ab8a4d11d2 0x211c489881d0112 0x1c45088bb1a7a) (w 0x864a68b910386 0x7b411186251931 0x8601089508113 0x112c21787ff12a1)) (w 0x221420a80510c76 0x224301892913fe 0x34f4423803b0d3a 0x17262f488bb03ea))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9866284677848356572777258909525253771489332822022),(1,77378373745326616365834400),(2,106114751733918),(4,128657491853445),(5,5192774760820905012537307820195992),(6,9445795941159391469737),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(14,5435953191799048394387106935570448),(16,68917036728668178168414237),(17,42540468468883128537408631608762359878),(19,70125077104573321095487640),(21,108312365498509),(24,1148524020402397338),(29,15638241382),(30,6789226074625289551974),(31,13423403111),(32,1144045712696524903),(36,17115778057366090004492059910343041030),(39,905329640255856742),(41,9740061028098951421956),(42,9445881518896750977126),(43,70124191570778093304029317),(45,1044945627757355141),(46,8449514110450958409861),(48,534852968530387177594783252633),(51,756688309946753156),(52,900803498022609028),(53,534850550051423522048869318800),(54,3800358068347996520473),(55,529870376669163829950157144080),(59,75565907353110007013286051),(66,14942214005766452543494),(67,14362927207),(68,869294245227552870),(70,531458844850053158),(71,15369789542),(72,15772442726),(74,105009870544921),(75,56631627194404),(76,11678236816),(78,463904850170945558),(81,729663412841750553),(82,3579091737044815364113),(93,1153052362330144913),(99,8449410519962142138407),(101,117658147291287),(104,631420753780200194819241025624),(111,70126146975197199670255779),(114,139650124759197),(118,9076798001593970139334),(133,968374536876777616),(134,5192928282311992406034847274434750),(135,963857191877664914),(146,455615133428830169469295992983),(147,8006756223334684565657),(149,13423091849),(153,8221816542505878541784252990168284257365033877510),(154,10404391531424638001170),(159,986391685037916307),(164,123616244075262640916799494),(166,53330676260890),(173,351317059181174839),(175,396351403905458184),(177,166075907614470545595699802427335911899159),(188,77378373745328265700417689),(190,9076626847213796245663),(196,633902375850504688237518585881),(208,1947304460244021047703162245545990),(211,106114751668377),(219,77380661164111953577509017),(226,468400752277348360),(228,250081721620853184141132595235),(230,9445881521099197046974),(231,1053939631060721826),(232,5071211524843159262822410688315495),(233,77075736389987489166983193),(236,3837170491702391414819),(243,218258830065735),(244,247607956756579826726766428164),(245,55616971036922052972101768),(256,70126146975193350909665413),(259,1062975421308838021),(261,579421832369809290518511001762),(262,842268249416818790),(271,10846928735012546469922),(273,92919941062758),(275,57181383196717),(276,100616656707686),(278,100616522457190),(279,100617059360870),(280,819750800968704165),(281,783718705347706983),(282,819750800968704103),(283,819750800901554279),(286,292180447668748317349927657494),(293,328789163828871193),(294,90716957892709),(298,8597047531194147020952),(306,846777347407716521),(307,265742617739108393),(308,8449478083853700997289),(315,8670816488142069334179),(318,75566534551416262752616611),(319,1053967672365301863),(321,8634058123377506631851),(323,193138293460750065616826793990),(324,36876259154194127336546330),(327,135805726679142),(328,11878801440),(329,17281708413190526589696146536373886992),(331,54429986775078),(339,9408839397670125191322),(343,9224480051020600803506),(348,819752450236145829),(349,633902378359595185476606435430),(350,131403519107230),(351,396347005858979865),(354,8449590678241492107427),(365,17614096554156081493393708638248615952),(368,106114751766686),(369,9445881513402212671661),(383,9113493306615820222627),(384,8781695123062290407526),(387,3800421126440300650521),(398,619044377214654560521313239220),(409,34088551759894),(413,819752450236145767),(415,855785096552431766),(419,74356059173768196061970585),(440,5167751197),(441,9076667383459068944550),(442,855787295844155546),(445,9445881511200907837542),(453,103916398542876),(457,56221839829146033055834170),(470,240188176235921611682650202128),(473,106115691405456),(480,9224218816401341014189),(487,77077433661589509834727527),(488,7932955736791659724953),(493,1148524020133863577),(502,77680605177708426292412569),(513,141572087729272743155237105331314131935236),(518,108312768168068),(519,109412279795844),(520,116009349562500),(521,124805442584708),(525,1459208065542299652),(526,1459221259950268420),(528,125909249663177),(530,128657491828933),(531,8560320698774203957381),(534,8412706208291262922952),(537,179226167279687),(538,16949442013727942050877438729142870022),(539,17114718310),(540,118210990497894),(541,14362935495),(542,9076870068534930620518),(543,9076843043636752203878),(557,128106460422247),(569,14942340130748496445506),(570,3837386664484639416328),(571,112710814679172),(574,3246811620502199779345),(575,396364599655653401),(576,807172572763133256171920867363),(577,129203489095812),(579,8264979114614571147327),(587,973047167450103448657668915204),(590,1153052362061488304),(592,463924643527991334),(594,99517815881786),(596,5192881236963685159697925245632685),(599,7248388125),(604,35667112131297494145056841),(605,35738087776304),(606,8449437547608025669768),(607,125908847091913),(611,1513254010118275088),(612,1513262256791060496),(621,1008921229187940496),(626,1787978535861379090),(630,9445881518900173865171),(631,999917878961954963),(632,1126021967399051411),(647,122610110759111),(648,9408947492306915049574),(649,67405547480326508163293320),(651,1153061707574919358),(653,9076870068534930358374),(654,963858841145106578),(657,31133418946813199529615398),(659,436896996301971481),(684,139653681987788),(687,140199075274854),(688,8154447273364238590130),(711,2150175607069896720337866078683142),(715,1576312652513886238),(716,1576312102422495262),(725,1008928926708973726),(726,1144037465621479582),(727,1144036915530088606),(740,8449617698189317292128),(750,396356902134685718),(753,15053020601789300105250),(754,1071984267951915110),(757,9076870065234516426854),(758,15235047526),(760,100067035111527),(772,1144045712696664167),(777,128106528039079),(778,131406874861670),(779,15638012006),(780,131404995551334),(781,128108474212454),(782,16577388646),(783,1049464070926041191),(784,128108473950310),(785,129205167038566),(786,15637749862),(796,3726571092053426774024),(798,77077581158982553905078375),(799,16577650790),(800,17114783846),(801,16040943718),(802,16040452198),(807,968389382095683686),(810,77380624306646005100716135),(811,4501537039771236974642),(814,36876296268389996135145517),(820,131403183644839),(821,8449514118697630974054),(822,75868766168444007664091299),(832,269902968788186869195566759980),(842,201218077835310),(843,1031442525658071142),(846,125907571605606),(849,1148547110884655206),(850,9445881521096176820326),(851,9445881498006969516134),(852,9408708775686597681322),(853,72241767348670681707782182),(856,9076816020391130185906),(859,8560230603689764896913),(861,468429892758118441),(862,7248552027),(870,4353679326865300594707),(879,129757741859017),(897,109962437927015),(900,40878588658308655252281199112474664996),(901,1071984266945257574),(913,76775866181380615791853700),(932,1153061708313116862),(933,62870636635070971071570060),(939,22972247214591635689095172),(940,14352044320389790793794),(941,14499438098204019703812),(942,14647012050793696116740),(943,1582191373794258791636246970105860),(944,14794766178158820032578),(945,14610172612439680614406),(946,2150187987981889525463080228667396),(947,15089787958356128956422),(948,125356809224284),(950,3252489),(951,1067481769849749549),(952,3219725),(953,3350797),(954,14351918195407746891782),(955,14462598659850004201478),(957,9445764404414980137129),(958,3187055),(959,3837170490052855488520),(960,3219739),(961,7416419880579332604062),(962,999920078253678749),(963,74356059205296692592320662),(964,4990039799489383772207118158020710),(965,120960776290437),(967,3252519),(969,3350823),(971,15302230123),(974,1126004366890418243),(975,55617339989819574940057736),(977,3350847),(978,7248551965),(979,1747438441694011396),(980,3219781),(981,3252549),(984,3252551),(986,486445941139071012),(987,14499618272979467206722),(988,14610298737421724516418),(989,262472305979671133941301526556),(990,89070240825423),(991,15053020595190753755202),(994,1825610005946804693134737693458438),(995,900808995714924616),(1001,774708206148550700),(1003,756693807639068712),(1004,35737819275309),(1005,139648849559684),(1007,193137991266184144307630505990),(1009,1026909785281298532),(1010,729668911339962396),(1011,860252403705200662),(1013,1071967224515027046),(1015,15905595421),(1017,9408902454660233035878),(1019,160630393045869959259323956932248298790934),(1021,1062975419899781222),(1023,140203102093414),(1025,1153061709117907046),(1027,129757741351014),(1028,6778749005),(1029,98966919331972),(1030,1108014716520022118),(1031,129207046316134),(1032,855784545454309478),(1033,1148533366251085926),(1034,8781695138458540515430),(1035,864780198695960640),(1037,77380661420849019315822694),(1039,837761896446009384),(1041,125906229502054),(1042,77380661420831976348565648),(1043,1108014714238320742),(1045,633902377916810256422140182630),(1054,729666712316706840),(1057,125907571679334),(1061,77378373745328265700417696),(1070,125909316345988),(1073,1053962173263609884),(1077,31435318297265438485389329),(1085,9224218816401005355167),(1088,35738087579677),(1092,1153061707239137455),(1099,125907840114851),(1102,1148555356886458470),(1106,633902378211769004919182688412),(1112,1148524020402339997),(1115,633902376256387104910263820445),(1119,468396903785332753),(1124,12953460894),(1127,11879686302),(1131,9408807862025627959398),(1135,9445881513400602271846),(1137,1026922980896514088),(1138,74356059173768745817677968),(1142,1062977070777794662),(1145,986391133604241540),(1148,140200686117008),(1152,1153061708111528038),(1155,1783484831301648413),(1156,6862918464331293163617),(1157,4501537034272000925731),(1158,1112493574183149722),(1160,77076917031147808721412198),(1162,9408708775686597656746),(1164,1148521271623344298),(1165,125905692598374),(1166,9445804952204587901030),(1168,531454995149824019),(1170,140200551866512),(1174,9408965512753543913662),(1177,1031430429688012966),(1179,140200551833744),(1181,12819243169),(1182,9076870066881837711462),(1183,106115691372688),(1185,8191327264458147430550),(1188,3984965150914137309189),(1191,7896035226495378194534),(1193,7121267468501817434214),(1195,31435871668052554829561881),(1196,1031445275444134089),(1197,9445602263833748349088),(1198,117657945514073),(1199,123159665246297),(1200,3468384250457521315862),(1201,11879653534),(1202,3579060208551909056537),(1203,4058752127206357917737),(1204,5071211524843159262822961450909799),(1205,1031433178601300070),(1206,1126024166086426726),(1207,193133457167108237248782532614),(1208,884795),(1209,15089733908562725355524),(1210,75566940555442764048277682),(1211,2150158270771006118228631549427716),(1212,3984965149814423920681),(1213,486445391383207977),(1214,77378373754336014509670569),(1215,53330676531229),(1216,7010587006259187490918),(1217,53330676531225),(1218,4848080273700389191806966281101452),(1219,468429893160771620),(1220,9076870068531105128550),(1221,1044961019779457187),(1222,70125667436400930001584260),(1223,463904850171019305),(1224,106114550341789),(1225,1108014716520284262),(1226,108314177724548),(1227,436900846807285789),(1228,1810540),(1229,1941725),(1230,4058752127205888016406),(1231,47832447057945),(1232,617041529609068566),(1233,9445602264932320272537),(1234,1022438076189155430),(1235,13423026248),(1237,1108007568621101254),(1238,117661167190105),(1239,77379812776014148785176721),(1240,35667370430758769427669033),(1241,1108007568621101206),(1242,35737349365785),(1243,100065961246871),(1244,1148526768912932966),(1245,1108004270018969750),(1246,1148545463496261734),(1247,1148542161136173158),(1248,2150158270771006118235229424582662),(1249,48382739734553),(1250,9445804950007913652393),(1251,833265447134036008),(1252,6198831172425498492968),(1253,1049448671051579432),(1254,128106594992228),(1255,64986884076261718724296848),(1256,124809335472324),(1257,8707908163813305417929),(1258,56631627382820),(1259,8412530542063915925548),(1260,12886155328),(1261,97318120980524),(1262,7121258459103539544200),(1263,9408839395470833500310),(1264,7121289988698977632419),(1265,109961364119641),(1266,846777897163497635),(1267,7986749469),(1268,1148547111690059878),(1269,869295345141883030),(1270,75566202645146319843663974),(1271,7010591510957722460310),(1272,9224227823600461521050),(1273,465518653890705178656339263620),(1274,8117540285412583686276),(1275,9445881521099196866743),(1276,9076626847213192241302),(1277,1044961022799585444),(1278,1062975417483559014),(1279,123158725328985),(1280,57430913249740898260172950),(1281,753723),(1282,125359560679527),(1283,8449626691644743819367),(1284,531478637602889783),(1285,294039692018190145949517383806464365264999),(1286,139651399745625),(1287,1031425481348817032),(1288,8707705475438841536675),(1289,74356059178275094559613072),(1290,9076667381809868628118),(1291,8560118009301034098824),(1292,77380661164111953577509021),(1293,6778748973),(1294,1126035158921003170),(1295,974956),(1296,6174646317),(1297,866587347456169585243265957918),(1298,9408708773487305965718),(1299,1031440324755751044),(1300,1062977070777671843),(1301,1062977070778040521),(1302,900819991233503286),(1303,753715),(1304,9445881511201578803369),(1305,3837319124235667931153),(1306,59380540940324),(1307,53330676260889),(1308,609131789255657998027789115400),(1309,1017922379719188582),(1310,129208187396292),(1311,9408970009754893353000),(1312,905332389907341457),(1313,1044961022799323269),(1314,106114550341785),(1315,1031445275444134093),(1316,8449455557607683244172),(1317,193137688850243785514731831302),(1318,869297544769216676),(1319,9445602264932320223377),(1320,14832353435),(1321,990910679371653282),(1322,3800358072196287201288),(1323,59380608049188),(1324,100063477383175),(1325,7416419872882348507272),(1326,486445941139406884),(1327,40134926082070),(1328,128655344099495),(1329,1130524467179135177),(1330,531457195314110505),(1331,3837138964855463813125),(1332,7416415375880193605790),(1333,9076653869361651851427),(1334,9445795929614049476777),(1335,990910679371497629),(1336,396356902134743065),(1337,436889298781052953),(1338,619034704184649047666267979927),(1339,35738288889881),(1340,968375087236694163),(1341,70124486718683272657010846),(1342,8449478083853298319529),(1343,53330676416541),(1344,633883637795520632512555835543),(1345,35737148137504),(1346,531485236082286662),(1347,396364599655661593),(1348,8449478081654275063981),(1349,1153051260939010159),(1350,463926292795432998),(1351,391847256133091353),(1352,74356833941526190025367704),(1353,1582191373794443236556237485244420),(1354,255045572327589054522597621764),(1355,9261121310098747441318),(1356,83019033739289),(1357,17047175276),(1358,7248511035),(1359,391848905669009433),(1360,6778478637),(1361,70126147119322284827148440),(1362,135804451750084),(1363,1941596),(1364,9445800448059164459184),(1365,8188076061),(1366,6510043165),(1367,9445795944457926213803),(1368,77076437420313189824143526),(1369,12818325536),(1370,396364599655604232),(1371,57181383008292),(1372,4353877509441516658758),(1373,12886188096),(1374,631420755219221883950848082022),(1375,1053962173263970376),(1376,56826413396899792099238028),(1377,131403183644834),(1378,1144045712361414830),(1379,4990007617582793082266803685818393),(1380,1031440325292630162),(1381,6161744005855139651685),(1382,396364597642289160),(1383,35667112104275346289401878),(1384,810733705035440260),(1385,7010591510957521100953),(1386,633895425966095133300089233584),(1387,9224480048271284650147),(1388,9445602263833748177049),(1389,5571448186699267104850),(1390,1153052360249286801),(1391,74355948497810652570968233),(1392,860279345967980594),(1393,9408708772937080242329),(1394,9445602264933595480097),(1395,77378373727311667630702736),(1396,477900472504160116484212858982),(1397,77380661164111403284799648),(1398,14362787959),(1399,292180448849484069200078495783),(1400,1044961020786090153),(1401,83018027180057),(1402,77378373745326616365768857),(1403,75564985015906321535549584),(1404,1153052360450637933),(1405,12215132311),(1406,1126015367845797990),(1407,1044961020786155693),(1408,1153052361323290800),(1409,1153061708850094270),(1410,8670825501939333521581),(1411,1810491),(1413,1810554),(1414,7181475932),(1415,7932955736791659724959),(1416,4482927558662444386088048768786577),(1417,71032730632416633300484259),(1418,128658230165701),(1419,9224227824150619988131),(1420,5719941592802364574673127533150226),(1421,125357748199465),(1422,14623090145007869045178436099726442500),(1423,8449410519962276364451),(1424,65288783422205408773849233),(1425,58337459959424590292328581),(1426,529894555111643033903435030536),(1427,1112518865702125732),(1428,4353823444802960932889),(1429,1153052362329686097),(1430,123159664853081),(1431,35666780062882019517325337),(1432,1071965574308085862),(1433,99517345398812),(1434,495452590638030889),(1435,9408708773487305949344),(1436,8032096675049588280127517135863814),(1437,9445881521099733975142),(1438,57181383008297),(1439,8264843942300897058841),(1440,1053965472738410592),(1441,71335072974962961100865632),(1442,1053962173935091798),(1444,6778363945),(1445,1031434828942581862),(1446,1008905834346872928),(1447,19607695129203419520865495694713159684),(1448,8264988122919042654304),(1449,1153061709118160998),(1450,1053962173263855674),(1451,35738289020969),(1452,1053962173263740972),(1453,846777897163530403),(1454,1053962173263904832),(1455,128657491853492),(1456,3837107435809445978117),(1457,14623090145007869045209964046367006724),(1458,436897545118228497),(1459,4353895527687310065702),(1460,463926291654434857),(1461,1582216135920475978430958513922054),(1462,1053962173263822902),(1463,1008892082800304153),(1464,117658348617879),(1465,74356833941526190629372056),(1466,83019033681928),(1467,40877493286893997108255926470918217736),(1468,262470492148165809933201719312),(1469,140203101831270),(1470,125909316288644),(1471,201218077835327),(1472,1053962173263708200),(1473,819722210310119483),(1474,35738087710761),(1475,53330676506655),(1476,35738087579673),(1477,12886253632),(1478,9408681751889541742758),(1479,48380659310599),(1480,15033712736),(1481,3837251552646923583513),(1482,8264956587270854148140),(1483,468400752277372933),(1484,396352504088174609),(1485,4353827965996922036255),(1486,633902372935540777143270563865),(1487,869298094457921700),(1488,486445941138989091),(1489,1008892082800427033),(1490,12215287927),(1491,53330676416537),(1492,8818295833249102749794),(1494,3837125451857222836232),(1495,292758717542408217),(1497,1148524020133961894),(1498,531457195313979417),(1499,941344691298836612),(1500,35737819144217),(1501,3837377657284981891077),(1502,4501537032622733484067),(1503,1062975419295498403),(1504,531458844850053142),(1505,65965048824849939653355528919397318662),(1506,396356901530705937),(1507,1148542164492017842),(1508,9408659227293394673689),(1510,8449478081104518152220),(1511,31435318297265438485454873),(1512,106115556016156),(1513,31435318265738591692202009),(1514,3579064697305511960584),(1515,141302545809504),(1516,35736879570961),(1518,76770700660638330011238416),(1519,396343706921345032),(1520,14905257468874591666192),(1521,463906499706937385),(1524,436884901003075609),(1525,2109588495269298967992738181750792),(1526,386269332112014665571836854288),(1527,250093812170447533423001124868),(1528,1153061708850094302),(1529,292185285143085369019565654038),(1530,499956736397221924),(1531,436899747295649815),(1532,9224480046622352752787),(1533,9445795944457926213807),(1534,4501537032622733451283),(1535,481942341511651369),(1537,130307430506668),(1538,77380624392205597028302920),(1539,77380034168492421826535621),(1540,9224480046622621212819),(1541,7379512870086615040028),(1542,69217681669002059599462444),(1544,468429893160771625),(1545,9445602261634590810272),(1546,17115392654439071734985798684571410457),(1547,9445602264932588716189),(1548,7121294495048188510236),(1550,391847256132993049),(1551,14499438109751106387972),(1552,1764762774112797123438590556241924),(1553,3579091736497542848537),(1555,262469585527588075253608267780),(1557,396339309344661509),(1558,8412706208290927378632),(1560,842274297536159913),(1562,212947450041573385342862540804),(1563,53330676473887),(1564,102266796204086),(1565,12080922781),(1566,74356833937021490886369432),(1567,1126035161941205170),(1568,129757943210117),(1570,77378373745326615426236561),(1571,35667370430758769427931209),(1572,2150185509078721673959301611405318),(1574,33249297426088779860983830),(1575,292187098568775836954656432198),(1576,8560081976655387877385),(1577,120960776331460),(1578,1004356049123803168),(1579,74356907868128918665347224),(1581,811100),(1582,869295345544568996),(1583,486445941139406916),(1584,31435871735624144043712520),(1585,436900846807261209),(1586,70125077064033227263738008),(1588,53330676359185),(1589,17614238560734473457059873699916021766),(1590,14610370801064351481922),(1591,745501),(1592,794715),(1593,973056536625205464232729034756),(1594,3247018800379179769864),(1595,3247018808627530489881),(1596,1582191373794627758048966672064521),(1598,3800421132487614578713),(1600,1765463836863447070),(1601,35667112131297494144983062),(1602,8634121187518869880996),(1604,876589),(1605,553990587083579417),(1606,9113754549483296104617),(1608,9408668240540568248489),(1609,1459221259950268425),(1610,31435502800738821360656454),(1612,8560158544446459527332),(1613,1148555360443310255),(1614,465521676315952699018382164108),(1615,4353900032388126613551),(1617,9445881521098995540151),(1618,118210789040281),(1619,876645),(1620,1031427681110368419),(1621,436889298781077529),(1623,9445881518898898723006),(1624,7969822190145161576581),(1627,77378373745326615895941265),(1628,70125113957525223174865049),(1632,140204578537530),(1633,77378373745328265700499632),(1635,1144013822497169554),(1636,9408663734191557648528),(1638,436897547735506969),(1642,3837386693623241170979),(1645,3579082729848782200849),(1647,574464631308560197744541761668),(1648,1053967671761666148),(1649,100617395003524),(1650,1053962173263577112),(1651,1112518865903722660),(1652,3800421132487614603289),(1655,7248552013),(1656,6778789965),(1657,56631627194409),(1658,8080529691580627828893),(1659,129208187396260),(1661,1153061708313092311),(1662,4095654591214802567174),(1664,3579064689608527888401),(1666,12214255644),(1667,9445881512852255801520),(1668,1058449279075770522),(1669,1148553157863235759),(1670,1148553157863170223),(1671,1941563),(1672,396343707391172625),(1673,7711207445555250233352),(1675,99516003090456),(1676,9445795942808658911377),(1679,7711207445555250249796),(1680,140204578537635),(1681,118209782292633),(1683,237708063293524588113074257929),(1684,815235101948092440),(1685,7379400247656378327068),(1687,2080921),(1688,963869836932489302),(1689,20273120517575859659861438919218839596),(1690,1338772745269375909803418336673796),(1691,215511728996398),(1692,436900846807425041),(1693,1031443075883933894),(1694,15033639008),(1695,35666780062882019517390879),(1696,972888033719558289),(1697,8449428540408032542774),(1699,468429892825489444),(1700,4161200135),(1702,100065826226204),(1705,125907571605667),(1706,628905579811949209898700840990),(1707,16118715058898051763651798642194751494),(1708,17614238560734473457059873699915997190),(1709,35667370430758769427734575),(1710,6678482553739794333720),(1711,3726571101399275610120),(1712,9224227824150620053674),(1713,6678527593585029709868),(1714,6899897527469439549480),(1715,842259452181970968),(1716,1031427131354554541),(1717,118477608307068424572575750),(1720,815242252061605928),(1721,851263896349409304),(1722,531485236149411907),(1723,70124486763723117422739619),(1724,59380608049219),(1725,1153052362061512813),(1726,9408947493956987895987),(1727,973056536625236998775969464324),(1728,35736879603729),(1731,531481937547378695),(1732,125357748199527),(1733,99516675194904),(1734,8187912221),(1735,9445804950007443751057),(1737,2211045120312937566958820195139613),(1738,31435797948640151952490501),(1739,4353850486194484994118),(1742,9113718514088335212744),(1744,815240603466088476),(1746,123156175233120),(1747,1153049061714403473),(1748,138004078829755),(1749,7084401007450525270044),(1750,9076816018191502762162),(1751,123157450342496),(1752,8634121187518869881037),(1753,237708971168674583382570696710),(1754,15053034105989635784749),(1755,15053092656633082298413),(1756,160630393045845194110829033518820856348681),(1757,391847256401567769),(1758,4543529654186799282349720094359568),(1760,3579064707200713932817),(1761,19608202219155280939571775580621897732),(1763,9445804936813304217769),(1764,905332938588864598),(1766,67401968339036117913903126),(1768,9445795925764081000593),(1773,1967586870150014898539452464046086),(1774,9445777926760882086064),(1775,8744815134718435819683),(1776,14362771575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100a34fc64713f5 0x244c4698a5503be 0x22842e48a07126a 0x27fc423892900a2) (w 0x2e440fa85e90d3e 0x22ec01088851a7a 0xd2c5ba8a248807 0x22144a880510806)) (q (w 0x27fc494830f108e 0x2e440fa85e90d3e 0x100e69e88bb0042 0x31f44a88bc71289) (w 0x37c1078b1511a6 0x24cc1ab8cf70c06 0x24a420182f90c92 0x7d42f485c90d3e))) (q (q (w 0x211c5c8830f0042 0x2e42010c8bb1a7a 0x22ec32484039452 0x228433d894d0ce2) (w 0x91c145806c8b93 0x18c4450892900a2 0x1de610c8d3d108e 0x19c43bc86470805)) (q (w 0x2214450867b129a 0x100e45d80210b92 0x36ba3bcc2330681 0x228433d894d03ea) (w 0x25124d4c8bb0042 0x112c07784311416 0x27fc03d80510236 0x1a7c20a84291252)))) (q (q (q (w 0x1c2f48bbf09ee 0xd2c4d48daf173e 0x18c420188d30616 0x19ec4a68671028a) (w 0x842e488851142 0x100e45d8d3d108e 0x91c1078b7b12a1 0x75c494863b00a2)) (q (w 0x100c04788070dbe 0x19ec4a685c9110a 0x211c45080210ce2 0x3a443340219a7a) (w 0x8645d80210807 0x1d4468588b11149 0x92402587628b93 0x8840e948b19786))) (q (q (w 0x36bc0748b3f110a 0x22ec69e88471142 0x26a64a8802111fa 0xc2c1a68ab118c9) (w 0x211c01088fd03a6 0x7fc11c89a91a7a 0x281e4a886491176 0x23a4185834d1719)) (q (w 0x1ca44a8871503a6 0x8e4503894d0cf6 0x23f469e88471142 0x74e4d488bb0042) (w 0x74c44280e9167d 0x8447e88bb1142 0x22ea010cd3d108e 0xd341a041d381d2))))) (q (q (q (q (w 0x26a604786de9143 0x281e433848714ed 0x1c746d78ab3162d 0x282e0108b6f070e) (w 0x36bc535839914ed 0x282c503834d0e0e 0x74c45d895110ce 0x281e3268cb883a7)) (q (w 0x23a446984870119 0x74c69e8846811b 0xa7416186c083a7 0xb0e0fd868b0c92) (w 0x121e31f843918ad 0x2802505c75112a1 0x36ba0b8c17102de 0x841c6835713ca))) (q (q (w 0x74e45d81d311fa 0x25f2500c49f09b5 0x20924bec2eb071a 0x2b464e48259936) (w 0xf6574803c94ab 0x2914112812513d5 0xbb416f8098824b 0xbb60578a0085bf)) (q (w 0xd640dbc751036d 0x244c0ad4a0185e6 0xec41fc4ab1926a 0x212c0d1899105c2) (w 0x10bc21f43b18706 0x2cb407c87f6887f 0x221449a8913128a 0x1fde42386f703a6)))) (q (q (q (w 0x14242c6874912a1 0x26741cc86db0d26 0x2cb407c809d0672 0x86437b862d128a) (w 0x264642381d3110a 0x1c544408dbd0e51 0x22146538c6f1b02 0xe345a84ab383a6)) (q (w 0x22ec574c0210696 0x2cfe38289509613 0x22145b4842f18ae 0x234c45d80e303a6) (w 0x38c4c8853909ce 0x253458488d31176 0x1c741c38b169323 0xe64559895111d2))) (q (q (w 0x6441ee83d905a2 0x38c6d78867108e 0x74c442802101d2 0x2d1e47e88bb1613) (w 0x2c724c8c94d1322 0x8640f1806d193e 0x23f457488d312ae 0x70c37b8b0900a2)) (q (w 0x36bc433884713fe 0x244c45d80e901c6 0x74c442862d126a 0x2644494894d0bb2) (w 0x108c57f88ba8c5b 0x31324c8c0210c8e 0x1b146d9869301ee 0x91c16582a90156)))))) (q (q (q (q (q (w 0x14421886310496 0x63c26442a98982 0x36943e1811f10ce 0x7c5df841d0f52) (w 0x122c20a82a903ae 0x211c028844d0896 0x1a2c2f98935103a 0x24a4218895f0042)) (q (w 0x74c44286311322 0x23200fc62d09fa 0x34bc3a483c9126e 0xbcc17a88cf11fa) (w 0x163422484c10d8a 0x1a4c30284b9082a 0x128430885d70dae 0x10c44af80210d16))) (q (q (w 0x221431889911252 0x1bf431684fd03a6 0xf34011408d803e 0x8446786ad1a5e) (w 0x11ac3ea85968553 0x12e40b58db30ece 0x10c43058c4d0dae 0xaa436242f58dfa)) (q (w 0x130417a86930d7e 0x843458935103a 0x2644494843112be 0x18b427e86fd0c62) (w 0x234c10b820f003e 0x7e0e988850432 0x1a2c154cbbf1721 0x7a17ac62d0042)))) (q (q (q (w 0xbd420a84491466 0x24a4218895f011a 0x74c44286311322 0x22ea00fc62d09fa) (w 0x84142801f172a 0x2caa00fc62d0be6 0x1b422686930596 0x18b434589ff0c22)) (q (w 0x34f442380510042 0x2360e988850882 0x24a436f85d70c1d 0x1bdc010868b011a) (w 0x9442e408d8c5a 0x108c36f84631546 0x2cfc4dd40258c8e 0x211c4ff805116ea))) (q (q (w 0x1a2c01289291a7a 0x23421789450042 0x2214316801f0c62 0x13dc154402583a6) (w 0x91c0eb80210d16 0x211c028862d0c62 0x9429c89290a76 0x74c442801f128a)) (q (w 0x8143458b42804b 0x2dbc08e408d8042 0x32944dd884701de 0x1c340468423007e) (w 0x23f4074801f128a 0x9410c88d318ba 0x22ec10281d3110a 0x47a046c62d0042))))) (q (q (q (q (w 0x23429d884716de 0x8140748c5d11fa 0x234c4a280211176 0x18b400f80250432) (w 0x211a046c1d3110a 0x24a401f8051194a 0x7c4a2808d1322 0x9410c88d30c5a)) (q (w 0x27fa046c1d3110a 0x16b2154c03f194a 0x15741b283b90776 0x3142778a790692) (w 0x1bbc2f4885d002a 0x108c36f8c4115fe 0x14841548647097e 0x864469870d011a))) (q (q (w 0x7c4a28025041e 0x2214010862d0d16 0x2c2447e401583a6 0x7e45d802118ba) (w 0x7c45d81f11b5d 0x7e4c8894d0042 0x76c3ad8c1f0d99 0x11420d402583c6)) (q (w 0x275451a82470926 0x10cc3d787a9004a 0x7c469821916d2 0x1bdc489881d108e) (w 0x253422084fd0c62 0x34f40e988851322 0x9650588fc803f 0x27fc028811f16de)))) (q (q (q (w 0x22144948015108e 0x7c07180e903a6 0x364c394401f9176 0x31bc36885df0e56) (w 0xad41eb8024811b 0x1bdc10b8c9f0c1a 0x540e988850c62 0xaa65058014818b)) (q (w 0x30843888bbd1495 0x57c67e80f90a06 0x90c306860f023a 0x26d461583d90476) (w 0x34f44238b2d16de 0x31415488fd1b02 0x24d4489881d011a 0x18c437b8021050a))) (q (q (w 0x22140a2801f128a 0x3174469423b83a6 0x38c58487f711fa 0x7c01081d70476) (w 0xbcc47e423b9176 0x846d78b091422 0x2acc01242f59176 0x19c400a82f511d2)) (q (w 0x8ec2ec8a35018a 0x4640e18c20802b 0x2f645b78c2b1b5e 0x3144238b2d11fa) (w 0x540468d3d0552 0x8414289351226 0x7c4a281d3110a 0x22ec20181451176))))))) (q (q (q (q (q (q (w 0x5441188ba802b 0x1a345a0401f8042 0x237a012c0210d0a 0x2e8c47e408d8996) (w 0x31601082cb05e6 0x23f40be8ab111a5 0x9bc1c683230132 0xbb414f82a314c2)) (q (w 0x2b7404680c50d8a 0x1bcc4f48d210d1a 0xd9c21b864109da 0x3ac5a680e3108e) (w 0x36bc0f880150bda 0x23645d80e90042 0x1fac49489ff14e1 0x23f45588b6f11a6))) (q (q (w 0x254421b808d0ea2 0x38c6d780e9108e 0x540e988851176 0x7c5a3894c811b) (w 0x25145968434803f 0x234c012872112da 0x211c2f68a1110ce 0x36bc07484a515d2)) (q (w 0xbcc45d80e301d6 0x24d4489881d003e 0x540e988850042 0x5e200ac08d11d2) (w 0x15d42dd401f8706 0x2ac2c740218986 0xeb2012c5bb0b6e 0xf7439582ab0e26)))) (q (q (q (w 0x2360ce898318d2 0x31625984b70c15 0x2f3a0bcc5290971 0x217451541d38a6a) (w 0x1b5c062423b8c8e 0x18ec0e9426f8a0e 0xaa60fd89fc83a7 0x1ef2176c2f907f9)) (q (w 0xbd600980110012 0x521d6c5410029 0x1d4c00a41b5836a 0x10d62a180148807) (w 0x52235c7550029 0x6cc00a44a58b7a 0x6be0d780148367 0x52276c5850029))) (q (q (w 0x161c00a45038e9e 0x150e2c180148a83 0x52267c4cf0029 0x167400a45838b42) (w 0x161e2cf80148b0b 0x522cec5a50029 0x16fc00a459f8b46 0x168e2e080148b43)) (q (w 0x52269c4d30029 0x171c00a44d589aa 0x136626c80148b4b 0x522d6c5c30029) (w 0x14f400a45478a8e 0x14fe29f80148a7b 0x5229bc5370029 0x6ec00a45b78b8a))))) (q (q (q (q (w 0x15f62be80148377 0x522bfc57f0029 0x6ac00a459b8b36 0x6a60d480148357) (w 0x520d2c1a50029 0x6e400a41bd837a 0x16f62ea80148373 0x522dfc5cb0029)) (q (w 0x174400a45c18b9e 0x17162e680148b87 0x16aa00ac5d30029 0x16c426d45ab8b62) (w 0x15262d8854889b7 0x7022c5c5b10b15 0x192457841c18b62 0x171e2c087848b63))) (q (q (w 0xa2e5c7511111 0x5cc0b8400386a2 0x14c62988dc082e3 0x2bd225cc6fd0971) (w 0xed42e445cd86a6 0xf61ae803c8b93 0x36c2092c35d0249 0xdc69a45cf88f2)) (q (w 0x7260ee81c88ba3 0x5e22e9c63312ad 0x14ac5ce45d58dfa 0x1ab601d8abc8c5b) (w 0x36e2366c6ff1b85 0x6ec2de46ff8dfe 0x1914363474f8a8e 0x1ba3a9c0991192)))) (q (q (q (w 0x134c36447558b06 0x12d4259826e8f0b 0x160c5f8426f8dfa 0x2e42df47a98e0a) (w 0x10e407640b98b82 0xbd418789e88fab 0x3642a1857d0f7a 0x2eda3fbc4fb01d6)) (q (w 0x11740ff820901c6 0x2d2c211869d08c6 0x1fda231c61b075a 0x1ffc4a047f7882a) (w 0x2074317826e903b 0x211e31a826e903b 0x14446689b910fd 0x143422680f91282))) (q (q (w 0x207449c8635108e 0x2104491843b0df2 0x14dc21a83ad1262 0x12d425984b10a42) (w 0x13743fb8940903b 0x12cc25885070892 0x1fde29488b5096a 0x16fa433c81d0c6a)) (q (w 0x2502442c4cf0a86 0x10b42be82f517e2 0x1fc433806f0c7e 0x11b423480830102) (w 0x24e440e888508de 0x33ec17a48679246 0x25040378bf1086e 0x1fc43386f50df2)))))) (q (q (q (q (q (w 0x11b423480830102 0x1be40e888508de 0x190c49d87491281 0x542be82f515aa) (w 0x1bc30b84d30b7e 0x312037c81d110a 0x219e31485d90dee 0x248a037c93900de)) (q (w 0x2226318863b08c6 0x16fc51e857d05e9 0x221426984230c8e 0x245245dc06f103a) (w 0x5040df809904f6 0x38c074832302de 0x2e42b6800f061e 0x13a42be85c114a6))) (q (q (w 0x14a413748d38e36 0x1904382862f1262 0x234c17a88e997e2 0x248c40e88851282) (w 0x38c42048d39176 0x248c45a853511fb 0x248c47489409227 0x88c12f48e99176)) (q (w 0x189c444862f10fe 0x4ac22488b503ea 0x170452984fb082a 0x23a417a84e90afa) (w 0x248c45a88d31226 0x2074442806f1176 0x1842037c4b30962 0x83c11186f70c5e)))) (q (q (q (w 0x38c06c8c650f7a 0x110425b84b301d6 0x16c225bc8b503fe 0x25042c28189162a) (w 0xd5c1ad88f71082 0x33dc11c806f069a 0x12dc32488b503fe 0x1d544a041898c92)) (q (w 0x20c040807f0df2 0x1fe237846d08d2 0x20625984b103a5 0x10ec294826f0ffd) (w 0x11044a085831262 0x1bc0c4887f0c76 0x15742b184fa8107 0x150c4e884208313))) (q (q (w 0x191c51e818905ea 0x248a137c3ad0846 0x20e037826f0106 0x312137c34b1449) (w 0x78438440c58bb2 0x233c338887f1136 0x190421b82cb12c6 0x31430b86a711be)) (q (w 0x24e426989410b3a 0x316037807f0106 0x31449188670fed 0x1bc03f80831272) (w 0x26e446640c59262 0x21fc28680f91282 0x210449188470102 0x148421a83ad0a1e))))) (q (q (q (q (w 0x12d42598931018a 0x1bc03f80831272 0x1fc2c1894080ff 0x109422e407f80de) (w 0xeb42cd8439101e 0x93c2f2408189a6 0x161c17a40c58d8e 0x31432286430132)) (q (w 0x350422e8465083e 0x31626983ad00de 0x5d417a85430b79 0x18c22a80990312) (w 0x296a0c4c3ad00de 0x161c3798a53063e 0x10942b2855d0ac6 0x191430a818908ce))) (q (q (w 0x134c1d6806f051e 0x1094233428f818a 0x258c17385870312 0xeb4037828f0d8e) (w 0x2502062c0c509a6 0x190c36389630b3a 0x21fc49184d3018a 0x189c31b86350c52)) (q (w 0x1bc041893900fe 0x140c4a0406f916a 0x3a4430406f80de 0x12d425885b50aee) (w 0x14cc47e407f80de 0x1be45a807f00de 0x1fe00a859d1191 0x260411483e104b5)))) (q (q (q (w 0xc2c31081ff14fa 0x3162ce87488107 0x62626a81bd0029 0x2eca147c1ab0131) (w 0x7fc4eb42e7841e 0x15a42b586f285eb 0xd6e2b186b0863f 0x117636c832f0941)) (q (w 0xcbe36c832f0c1d 0x82a234c5cd15b1 0x36423b420b8026 0x8a449e446d83ea) (w 0x8a453c843a88df 0x133c2de44b192d6 0x12d60e582328967 0x2a4a25bc06f1495))) (q (q (w 0x1bc54a455d80de 0x159603789068ac7 0x1d8a2b4c06f16c5 0x1bc3dc456b80de) (w 0x173603787748b0f 0x1dda042c06f0109 0x1bc3b3461580de 0x1ac603787be8c8b)) (q (w 0x1d82384c06f0f6d 0x1bc3ac475580de 0x11ce03784728eb3 0x1a023b0c06f0f75) (w 0x1bc4e0468180de 0x1d9e0378b4e8ec7 0x30823bac06f1829 0x1bc3ef477780de)))))))) (q (q (q (q (q (q (q (w 0x1ee60378c268f6f 0x31aa0b1c06f02c5 0x1bc3af47bb80de 0x4ce03781328ebf) (w 0x31b23dec06f1891 0x1bc63c47bf80de 0x52603781488fbf 0x2daa3fbc06f17dd)) (q (w 0x1bc0d0480f80de 0x20760378d568343 0x25ba420c06f1ab1 0x1bc3e2484780de) (w 0x21860378d268f8b 0x1b32433c06f1ad5 0x1bc6d946cd80de 0xb6e03782da90ff))) (q (q (w 0x36d2444c06f12ed 0x1bc6ed489b80de 0xa1e0378286916b 0x1bfa45dc06f16f1) (w 0x1bc69946ff80de 0x1260378048919b 0x20adc06f02b5 0x1bc6db400180de)) (q (w 0x1be03788b091a7 0x163a458c75d0ad5 0x15f45b6458f842e 0x26944f648df8a86) (w 0x23de3d5858691d3 0x139c3ea48fd8836 0x190459d47d58c7e 0x6f417e83fc920f)))) (q (q (q (w 0xc2c30e86f29227 0x3b430b8080922b 0x206273863f0872 0x1562076ca0d1296) (w 0x28f4491c5430afa 0x2562494c423097e 0x3212498c4e90afa 0x6ac3a9493599ee)) (q (w 0x82a3a9c46b037a 0x118c4218421147a 0x23c21189310d3a 0x24f632288d29273) (w 0x250624a86510d01 0xeca237c61d08dd 0xe0c42583f9037a 0x1c142c187469097))) (q (q (w 0x1e163268784928b 0xa1a160c2c10131 0x12ee25d83d9014e 0x136a4a6c1b507f9) (w 0xb542ae49518116 0x1b43bf81df059a 0x255e10c80510ba6 0x11924afc4d90029)) (q (w 0xe843b1496b89a6 0x6ac0de809892df 0x264646786c492ef 0x86431880f91339) (w 0x26e650286f2934b 0x29524e0c12b0801 0x25f44f0893f076e 0xbbc0fb838d12b6))))) (q (q (q (q (w 0xa864c282a0876f 0xa7405681730581 0x10dc36241738546 0xe6447c898f09b2) (w 0x26162c185148583 0x29b24e8c4c118a9 0x1a8404c49d785de 0x1894177825a93c3)) (q (w 0x27a60fb834d0452 0x7360bd81cd0b55 0xdd452689e5039d 0x1443d816f0e3e) (w 0xd5c18683f907f6 0x79420c85fa82df 0x193417c8ad4839f 0x27b63268a308bf7))) (q (q (w 0x5232ac2fb0ca9 0x160c0c485cb051e 0x167c00a428f89a6 0xe042e449ff8356) (w 0x23241f080c48b93 0x28165b28762818b 0x1ffc01d8c0711d9 0xd2c4e74a0b886e)) (q (w 0x292e2c289069457 0x180436082c71589 0xece1d9837694ab 0x256c66181711191) (w 0x1aaa0b8c34b0702 0xa3a28bc7490a2e 0x125c4ce428f8a7a 0xe8c0508cfd0c2a)))) (q (q (q (w 0x9245cb81d91912 0x8641ee8b570fb2 0x33ba050c2d30c62 0x15c440e44979136) (w 0x126435f495b8aea 0x6cc04c45ff8bfe 0x29b6269845e94b7 0x1f7a53cc62f188d)) (q (w 0x1f7e19983390746 0x239418a83170fb5 0x2a4e33d85f691cb 0x34da54ac39b0669) (w 0xacc67e4ab18e12 0x193426984669567 0xd5c4f280e4957b 0x11ac60940e5871e))) (q (q (w 0x226c2578bdc95b3 0x191448f8c8918de 0x2ee43ec82d71052 0x38c426819107ba) (w 0x21b44538ae991b2 0x2bd60748c3115e3 0x2c261cd8a771099 0x2c2458ec0e910d9)) (q (w 0x236457a88ef01c6 0x6641434af59206 0x20a4181839b07b2 0x34444234199909a) (w 0xf745dc83a1050f 0x20a40c88a7715d2 0x38c42689030472 0x2bc2595cb1d11b2)))))) (q (q (q (q (q (w 0x27ca1c4c3870712 0xbbc32a8af184ea 0x21b40518ae9114e 0x36407584e7090e) (w 0x14b44a5832501d2 0xe245958521141a 0x240c57a819911de 0x2364071884d0472)) (q (w 0x279407587da8333 0x7fc67b465581b2 0x19541c08a9a95eb 0x295254dc19906ae) (w 0x25540ff89330c92 0xbe454d86710cf6 0xd5c32a838d114e 0x11ac48141998332))) (q (q (w 0x38c42681910326 0x1f6a52acb1d0332 0x7dc06c809b15e2 0x2ba4453884701d6) (w 0x23bc1d082cb0712 0x2c2453b8bb907ba 0x236411c882910da 0x3a4071884d14aa)) (q (w 0x23bc556846a8713 0x39432a886d0702 0x6641c4890306ae 0x24c19387828333) (w 0x197c304804107f2 0x13c26987850d8e 0xbe40cc834d0c9a 0x198c557404f88d6)))) (q (q (q (w 0x1a404584d90502 0x884370825903aa 0x3ac06c87db1522 0x664185834d01c6) (w 0xd3427e8655064e 0x11ac02782f90332 0x1a421c4c8ef155a 0xf8c2de85431bbe)) (q (w 0x3ac3ed8a6b0442 0x195429b80d9198e 0x664386830b069a 0x9c02086c68d23) (w 0x1a443248af50106 0xbe40cc834d01c6 0x273a020c04f08d6 0x10426c86b3004e))) (q (q (w 0x664185834d01c6 0x2b7c4e74041809e 0x30fa027c70d127e 0x189430486650cce) (w 0x13641ff86c90d8a 0x1c34020804f037a 0x11ac1db83891296 0x664185834d05f2)) (q (w 0x240c43688ef155a 0xd341c086548083 0x39448180410332 0x2a644f740419206) (w 0x6441a68a770732 0x1c340be87828107 0x20c506852d1296 0x3a4436834d0616))))) (q (q (q (q (w 0x3ac06c80a30442 0x66402080e3109a 0x3a453b886c81cb 0xc2c51a89810732) (w 0x38c42680410332 0x7dc453867b03ae 0x10607281ff12aa 0x9639587110049)) (q (w 0x396329865114f1 0x24ba0ccc64b13f5 0x248c2de438980ca 0x151c2de43b7875a) (w 0x2d820d7c4d3035e 0x8443ad465583c6 0x307c6bf833501e2 0x15743d884808ccb))) (q (q (w 0x120607c80f50ad6 0x3682333c31117f1 0x1ace5ad869181b2 0x11de06c80eb08ed) (w 0x1e0e23581bb07fd 0x14224c0c38110a5 0x1d6a196c6db065a 0x90c16e81df0efe)) (q (w 0x20e41ab882e83bf 0xb94522477f938e 0x273e0b7884e85cb 0x36aa52acc1911b5) (w 0x213a52aca550702 0xbe41fb4a9b81d2 0x2abe55d885887ef 0x2aee41b8d671059)))) (q (q (q (w 0x14221fbc35d07ed 0x1afa07dc4e101f6 0x134c69d4adf89a6 0x60c08c4ae98a8e) (w 0x2c263238aa295e3 0xd82176c46b05d9 0x133c2e14b2b81d2 0xeb426985bc965b)) (q (w 0x2cfe26a80989677 0x262208c4eb0821 0x26120d4c1b90352 0x14dc0dcc4e70e0a) (w 0x2d060b68996930b 0x964092805f15cd 0x254c01e4ae786aa 0x49457188e4807b))) (q (q (w 0x16602c805f0dca 0x1b9402c824f068d 0xbe017899480b3 0xc5c06e80e11211) (w 0xd543c18313062a 0x16417c8259067a 0x4b4131405986aa 0x4b61f983550c92)) (q (w 0x384127c0d30fb5 0x28941f289ef067b 0x25521a3c05906aa 0x2b8c4a5892f151a) (w 0xd1c0948259041e 0xfcc01e8127025a 0x1641aa83e507a2 0xa412741298a8a))))))) (q (q (q (q (q (q (w 0x98c11086b90e96 0x6dc49f805f04b2 0x49c1aa82f907ee 0x88419e41278252) (w 0x24fc091833e8253 0xd541f6825900be 0x4b637b8bf28247 0x6de29484310c5e)) (q (w 0x3bc5128cb1049d 0x83c02c8355036e 0x48c1128a450442 0x4ba01ec03d024e) (w 0x93e1aa8a250712 0xd540808005140d 0x164522803d049e 0xcf60938123044a))) (q (q (w 0x3fc19e80e10f8d 0x88402c803d049e 0x49c0918225148a 0x414590804e807b) (w 0x1d444a5424f86aa 0x894522824f007a 0xf602c81270246 0x16466483bb149d)) (q (w 0xb940924059807a 0x16602c81288247 0x2b9c00283e115a5 0xf4091800306aa) (w 0x1b44306400380b2 0x16632488bc807b 0x48e5f98ab31899 0xa092c2b30d29)))) (q (q (q (w 0x2c442de402d805a 0x7b41ed88c0824f 0xf6c3ed40038006 0xe069802d0006) (w 0xa02016c3b915a5 0x40419f83c319ee 0x37c15b896305de 0xc5411081ef163e)) (q (w 0x7b412f40df86aa 0x38c45c41298442 0x230212fcd23049f 0xd544fc82e58e0e) (w 0xd1e069880a867b 0x202a19ec0e1067a 0x1b541b7438981c2 0x30ec429436986d2))) (q (q (w 0xd1e07083468787 0x1c1c49b8d7d1991 0x964328824c87b7 0xf6c04d805f0246) (w 0x1434349858d0b26 0x2a34218820f189a 0xd54459891112c6 0x40407787f909fa)) (q (w 0x1be431388bd067a 0x48e326825f0a4a 0x119440582210d6d 0x17c1aa854500b6) (w 0x83c17d826080b7 0x21c02d88b3151a 0xcf407f84fd06aa 0x244402f88bd04be))))) (q (q (q (q (w 0x97c19e810109fa 0x29ac1c4405b8246 0xd54383805b126e 0x16e460833d01fe) (w 0x258c06f82011015 0x40402d864906aa 0x25aa02dc33d01fe 0x320206fc0650a8e)) (q (w 0x332446040ff8e12 0x48a100c3150247 0x34c405831500be 0x804405412381c2) (w 0x16ba100c0e101a6 0x1ec2e284790e6a 0xbec05e8b11024e 0x29aa093c4d9086a))) (q (q (w 0x1e7c100812705ca 0x48c19e81010242 0x38406980dd1016 0x16c12f84fd06aa) (w 0x48620a8d1e80b7 0xcfc1a184b50c39 0x49e63487628247 0x8064ea841514d9)) (q (w 0x17aa126c6790ec5 0x10dc30b825f8876 0x193406f42e5937a 0xc7e18f856c81bf) (w 0x23a219ec0910cdd 0x5dc2b6433f8a6e 0x17bc33686f282ef 0xe262c6801486ab)))) (q (q (q (w 0xffc1fc81b5072d 0x1b2432f860887b7 0x11ac32484d90d8e 0xfb63c58ad087cb) (w 0x4241fbc5371375 0x11964bb83fe8213 0x14e404344b588d6 0x14e401f456d88ce)) (q (w 0x119620184648c13 0x19b61b685530e59 0x30606080f909c9 0x12d447c874112bd) (w 0x139623586a112ee 0x1ae606c80eb0fa5 0x22323cfc50316a5 0x21c69d48e581c6))) (q (q (w 0x23a626983ad08c6 0x10c12180870401 0x1c1c281815f00aa 0x23a445188a7096e) (w 0x26d416882d914ee 0xcac3fa84fd0a5a 0xd9c51b83ad10de 0x242628189448403)) (q (w 0xe6445389118e3a 0x227c0c88a3707b2 0x3a444642018402 0x15e4339870892a7) (w 0x31bc39588cd0c2a 0xf741cf839d05b2 0x1bdc318872907b2 0x160c28a842f0872)))))) (q (q (q (q (q (w 0x224c44a87f509ce 0x1e5a28ac715075a 0x15cc2bc876311d2 0x1cac16882d9073e) (w 0x1c1c28a89b514ee 0x80444888a70e2a 0x254c4288a370322 0x223444a87f510de)) (q (w 0x80644988e51062 0xd3428ac9e50d71 0x257c074839492bf 0x29a24b5c88d0402) (w 0x14b444f870d02fa 0xc9c05182210106 0x25ac1c580eb01b2 0xc2c100834d12be))) (q (q (w 0x224c4728831111a 0x8062f481988107 0x16fa4b5c1f51819 0x2a4450e499589a6) (w 0x1b8c185834d01c6 0x29c443749ef89ce 0x20c44c853512be 0x223407488510322)) (q (w 0x281e47288311126 0x14416c815f096d 0x29ac50e4a698556 0x29da536c30b069a) (w 0x29b443783dd14d2 0xe541b383c50e3a 0x1c1c4288191140e 0xcac3fa88a701d2)))) (q (q (q (w 0x20c429a8893111a 0x20e041889911ca 0x2232503ca771665 0x6445384a699666) (w 0xf545384a6d8a6a 0x2a4658384be87ab 0x13ea559c2b3043d 0x183a568c4250a86)) (q (w 0xf5a559c60b1566 0x1a9a569c2b5055a 0x1c743cf4ae38a06 0x2c1e29b8c5295cf) (w 0x2d62588cad30d29 0x28f442e84e90b9e 0x108c2a2895901c2 0x1c646514b438c8e))) (q (q (w 0x23243624b478ea2 0x2d2e3a887370b3a 0x1d442e589770b85 0x2d3e18a8ad6969b) (w 0x25b25a8c6890c09 0x11ac3c24b619b52 0x2dae29a8a7096c7 0x2dbe04183bb114d)) (q (w 0x24c4f5804f16e1 0xc1a584b50116 0x2144556830b16de 0x257c1c0889101d2) (w 0xf4c4ed8083111a 0x17343d3404f8106 0x275451a82170926 0x187423e824b1776))))) (q (q (q (q (w 0x18dc122820f06e6 0x20c44b5852d1146 0x48c0778101020e 0x3a442887f503ae) (w 0xba4165804f10de 0x2324587889f02b2 0x223418580830696 0x2ecc453410796de)) (q (w 0x566041888d0247 0x134c59d84f908bd 0x83c0368899075a 0x253c0438aab02b2) (w 0x20c43e980670e2a 0x3641f983f11122 0x2e7c52680e301d6 0x232417e8b0f020e))) (q (q (w 0x21441a5830b0596 0x2dbc041888d01d2 0x2242027c04f10de 0x72c35c4107955a) (w 0x5664468083173e 0x12d20e5c0e31061 0x3643e9822b1556 0x3a4428834b01d6)) (q (w 0x224438a804f16de 0x20c44681590702 0x13e44680830246 0xfe2041c1ab1191) (w 0x20c1fc41239502 0x2e4a041c46b07f6 0x23241fe41598c76 0xbd617a89fc87e3)))) (q (q (q (w 0xfce37d86311361 0x293c4d189e10d81 0x11f63a8863d05f2 0x124e38887130b0d) (w 0x20c22e6c70507ed 0x14dc21a889f0c5a 0x227a31ec04f111e 0x160c21d46b98c5a)) (q (w 0x10dc312874906f6 0x33ec5ac437b8a06 0x140c5f88437110a 0x2d623d3c7050b06) (w 0x268e2a1895f8afa 0x14d44f0c8e51061 0x293e21b874c949b 0x16aa540c58d0ba9))) (q (q (w 0x224a0c0c7450302 0x22c2587c4031792 0x46c51984e1008e 0x86c10e847f0a16) (w 0x227c07c843118fa 0x1fd432087050c5e 0x13c44786fb112a 0x163407c8c8288ff)) (q (w 0x1f4c62b84f1113e 0x1bec04785e9007e 0x23944188a4d0882 0x22c6274804f111e) (w 0x3243e9830f1119 0x13dc23f88b10de6 0x23944188a4d0e36 0x326274842b082a))))))))) (q (q (q (q (q (q (q (q (w 0x229a23fc30f1ac5 0x180a064cb150192 0x1bca27bc08f0076 0x2872458c5e90632) (w 0x22c44468a33861a 0x18b2458c71d0e0a 0x204c674886f161e 0x20c406c80eb0fa6)) (q (w 0x2234027888f11ca 0x13ec458889f0a92 0x2d422a4c8e50882 0x13a45ac888d1592) (w 0x229c2a486ed09d6 0x100c31645498192 0x21bc54f82f51126 0x1a24556811b00a2))) (q (q (w 0x17cc027888f01f2 0x31f414080c685eb 0x1f4c27b8093061e 0xa9c075896b0282) (w 0x13a438d858509e2 0x2aac583889f16b2 0x1524448871510a2 0x13c44788e51062)) (q (w 0x2c1c44f82f50192 0x20c452688511556 0x224438a80c911ca 0x31e44680e90a92) (w 0x229a064caad1665 0x5b42cb40c7818e 0x1f3407c8a8f0a12 0x105c5838709113e)))) (q (q (q (w 0x1b4c38985f7082a 0x1e5c39486d50da2 0x228c31a8a4d112a 0x239441886fb018e) (w 0x15720a0c04f111e 0x47c1528047009a 0x16f40c189770232 0x2f143b1428188d6)) (q (w 0x29dc1d0819118de 0x214415f82811126 0x10b424c81c301d2 0x139c29b8b0714a6) (w 0x293422088950fea 0x13c44788e51062 0x50433c8673111a 0x222140c0c71146))) (q (q (w 0x70c44987b9159e 0x46442887d30322 0x1fd407480eb01b2 0x223c07c86fb149a) (w 0x1444378047009e 0xa966dd8890808f 0x223447280471061 0x228c0a086790ce6)) (q (w 0x46c140889f018e 0x2934140889f01f2 0x13c44788e51062 0x3a45398850808f) (w 0x50602388e51062 0x50443783570a29 0x11c06488910702 0x3261da8890808f))))) (q (q (q (q (w 0x1cbc6538c6f0499 0x134c00a41419b02 0x13c0ad888e849b 0x24ec00a4281912a) (w 0x106c00d811e857f 0xbd632c86568037 0x226420dc3ad1261 0x13c6242857d018e)) (q (w 0x1bbc2f48a1d1119 0x224439086df0dc2 0x8434044f78502 0x1cbc4288711032e) (w 0x31c2b785810e56 0x225427b8899149a 0x13c42a584850be6 0x13c429989e089ef))) (q (q (w 0x20c4597889e8a2b 0x171c5a184bf0b1a 0x15dc06388511132 0x1ca439786d30ade) (w 0x13c427b86710a2a 0x13c44786fb090a 0x29a2278c2811122 0x13de4728831146e)) (q (w 0x13dc2a1868316b1 0x2d642f386df09e2 0x13c627b84f10a86 0x227a28ac5030f51) (w 0x13c40c884bf133e 0x2394418804f111e 0x1ae45a944f194d2 0x1c7428189450a93)))) (q (q (q (w 0x214453b8399114e 0x20c4278889912a6 0x13c44784f711ca 0x72a278c2811122) (w 0x223c2818b530c5a 0x281c4f044f7809e 0x223445384f70732 0x165e1d0802489ef)) (q (w 0x65c53f897f0042 0x1fd452684f70aee 0x13de027888f112a 0x25fc1ee86790b2d) (w 0x165e0cb85250f4a 0x2f2404380df1061 0x504281886f16a6 0xe641d183a1114e))) (q (q (w 0x223c27888a3112a 0x211a2e3c7f5009e 0x29dc4f046578282 0x228c44a85970b8e) (w 0x1fd4027888f09e2 0x165e44f84f71132 0x60c59d8503114d 0x171e2bb856f07b2)) (q (w 0x223404d80e3037d 0x16fc0ba87970ec6 0xe8445385031676 0xeb426985c70746) (w 0x15bc2bb85790ae6 0x13c444a83d30b2e 0x22643fa804f111e 0x13de428889f09ee)))))) (q (q (q (q (q (w 0x224427b871d114d 0x257c2df44f78502 0x140c2c18515110a 0x134c2e3c8a70b2f) (w 0x293444c852109ee 0x1ea451b89e08f53 0x134c2cb47a990a2 0x2ac45d48b18a72)) (q (w 0x16ec39783dd091e 0x11044588577032e 0x1e5c63784f7112a 0x22c642884f10f52) (w 0x15dc53f8cdb0cad 0xe641d183a11212 0x160c01f89aa8caf 0x195c4bf85370f4e))) (q (q (w 0x1c7438288b11132 0x225442882811122 0x13dc3fa84f11146 0x229c027888f0f52) (w 0x1cd42e2428192a6 0x140c0d744f18b7a 0x1c540648b52835f 0xa0444987510e1e)) (q (w 0x16f42ce8b3e8193 0x16aa27bc9770b82 0xa920bdc56702f6 0xa044498399076a) (w 0x11fa152c04f111e 0x123c340447f81d6 0x2aac3d285bb0e22 0x17cc53481930aee)))) (q (q (q (w 0x20c42908c71112a 0x21ba32bc3ad0a8a 0xce41c0816f0432 0x1cac51787690192) (w 0x1d44027888f0df6 0x29a239ac2811126 0xa9432b87350aee 0x151441880f9111a)) (q (w 0x223c29c889f114e 0x214232bc3ad009e 0x13c44789530a4e 0x41a39ac88d0396) (w 0xa044498bd10702 0x30ac2b44107911a 0x9141f982ad0ad3 0x228c31882190bb2))) (q (q (w 0x35c424381d70386 0x36419487d312d6 0x223c27380eb112a 0x20c40c98533009e) (w 0x120223fc47f01c6 0xad40ed8339117e 0x1ebc332875b183e 0x2cd45b489210866)) (q (w 0x199631b86fb0432 0x1992243c4e7090d 0x19960c985331856 0x3641928d530fa5) (w 0x21bc24386651146 0x254c428847f06ae 0x3ac08380e31062 0x22543fa8735113e))))) (q (q (q (q (w 0xa04449804f111e 0x41e44686570882 0x106c25f864715a9 0x195c2e3432589a6) (w 0xce223fc10709a6 0x171e60e8487865a 0x224c2358af11675 0x227c07c852d0502)) (q (w 0x121a332c04f111e 0x1d2410c809d0b1a 0x1c6434c82a516a6 0x17ec5ac886f114e) (w 0x3e433285430afa 0x1bec23f889f0a5a 0x11ac32b804f111e 0x41c26982811126))) (q (q (w 0x341a083c88d0396 0x2d64453859d1192 0x224c23585430afa 0x23245fd41cb8502) (w 0x31c0d589770d06 0x41c44c81cb0b7a 0x31e140889308d6 0x16bc330862d0d49)) (q (w 0x1a6c21686c5113e 0x223c44c847b090a 0xa0444988c9009e 0x6ac4bb85a3008e) (w 0x2264140889308d6 0x2d4a0e5c0e31062 0x227c31682a5854a 0x2d6445385970e32)))) (q (q (q (w 0x72c2de85430afa 0x224c2358899018e 0x41c07188310502 0x31e027888f111a) (w 0x83c02386a3114d 0x143419684310672 0x13c44786fb12c2 0x163452682811126)) (q (w 0x143c44f80f9113e 0x22640638537094a 0x223408380e31062 0xa92063c04f111e) (w 0x11ac45387190c7a 0x14dc44f82811126 0x226444680e31062 0x268c02341cb820e))) (q (q (w 0xa961408893008f 0x544bb85cb114d 0x11ac06382a50396 0x41c44c82811126) (w 0x23e42a440c7911a 0x13c44785150e32 0xa04449846b1132 0x41c4728831114e)) (q (w 0x224c02380c709b2 0x41c44c888d0502 0x32438286b8808f 0x223c45387510b92) (w 0x13e1408893009e 0x13c063caab1665 0x226444680e31062 0x2232027c047020e))))))) (q (q (q (q (q (q (w 0x224438a8047018e 0x62447c4047809e 0x13e29e8583128a 0x31e38f831904f9) (w 0x21c2064c58d0b85 0x7bc100410792f6 0x18743f5825e8313 0x296a0e5c5ed045a)) (q (w 0x1436041ef834a 0x190421b86250576 0x6045f842019006 0x164438441818d32) (w 0xacc34a8cfd0fba 0x17646c38b670c16 0x9f615a8d5a84bf 0x2a4a140cd171065))) (q (q (w 0x5e2152c5d90c6a 0x1384042850b02d6 0x361c55985d10f22 0x1bdc218860b0566) (w 0x1af43cb8ab08577 0xcb614285f30cf6 0x11fe0c6819f0c29 0xcb2252c54d0b71)) (q (w 0xcb61528405082e 0x15262ab85510b69 0x71e0e38c1f043d 0x15562aa854f0b69) (w 0x15262a487110e11 0x1b742aa8c890e11 0x357c3068419038e 0x182c2218549088a)))) (q (q (q (w 0xa942028417065a 0x1bdc31a85d91b0e 0x12942dd41c78a5e 0x6340cf856a894b) (w 0x1e4c64486b1094a 0x10146c381c70f1e 0xcb43058443082e 0x18d429782a50bb2)) (q (w 0x77410f418d8dee 0x129433d8a57103a 0x357c0c6878d08fe 0x182c3068443088a) (w 0x1bdc2978d87065a 0x105c20285d90c6a 0x9f41eb418d854a 0x18d40c682cf0bb2))) (q (q (w 0xbd4384418d8dee 0x71e31a81ce833f 0x73e33a867d0e11 0x43210fc5371089) (w 0x213438285830a06 0xe64422821f09ce 0xa9602088c0821b 0x93c0dcc53f0371)) (q (w 0x93e01f810d054a 0x93c44181b91115 0x222a086c03f021a 0x14dc4d541b9854a) (w 0xfc4c281b8849f 0x239a0dcc18d0882 0x2282196c71d1542 0xa145e488b90616))))) (q (q (q (q (w 0x1d14349860d041e 0x2f22221c5030bb2 0xa1419684430e0e 0xe640c686f70c6a) (w 0x4340dc88831296 0x6342208a8307b2 0xa2c6bc82ba821b 0xf7416b809703ba)) (q (w 0x2a0c54685290c6a 0x4362ec810d038e 0x182c51a86750d29 0x10c42ec86f70c6a) (w 0x13243e0877d059e 0x12e20dcc18d082e 0x1db40e78b3909be 0x19d420b84050ed6))) (q (q (w 0x137c07b8762865b 0x3de21884b90a1a 0x33f43ee8595039d 0xcb402980f71622) (w 0x182c51a844d0cea 0x176437b86351b0e 0xb3c16984310a52 0x6e420c8417080a)) (q (w 0x3cc28540f793aa 0xcc3b6875d00a6 0x14c59c85d480a7 0x10c429486f70f72) (w 0x14e0198417080a 0x13843ae80fd0ad5 0x14a437b81790a1a 0xe8c2b541b98862)))) (q (q (q (w 0x1384280875d066e 0x117428541cf8db6 0x14c0dc81cf05ea 0x10c437b860b0066) (w 0x14a42028a8d0576 0x1f0a029c6350bb2 0x13240b6816b1afe 0x14c226887f0372)) (q (w 0x14a420284170576 0x1bdc6c38a8d0862 0xa2c2fb85d90c6a 0xb3c07b81e503ba) (w 0x6342ec863505a6 0x1134054811c80a7 0x23dc20e40f7809a 0x279434841b9880a))) (q (q (w 0x79e0f3856a839f 0x11a15dcda7008d 0xbcc02342f58706 0x10662ef858e865b) (w 0x1d12221cca70ec5 0x202a222c71d076a 0x1c74409896d0636 0x8a43c4445d89ce)) (q (w 0x13542e2447f8962 0x24943a644b18366 0x140c3a444c98e3a 0x22ac0ad88a9126e) (w 0x182c34984b10992 0x12fc45e86290bb2 0x26ac21788af09da 0x12c637b87050b06)))))) (q (q (q (q (q (w 0x139c2c183ed13bd 0x2d7a258c8b30962 0x12c42be85430a2a 0x1c142c189ab1b92) (w 0x22cc29985210222 0x230429688b90a6a 0x2d7c2a18a628963 0x100c02787190e36)) (q (w 0x14cc25888ad1182 0x14d4459852d1172 0x20742ba8a20809f 0x132663887d90963) (w 0x60c419843509e1 0x24941ec8a8f09b2 0x18d445944d58732 0x6a400a44df917a))) (q (q (w 0x23c070845c8a03 0x56c45588c11172 0x2c1a22ec8af115a 0x17dc20a84171082) (w 0x1cbc36887130ade 0x1fe433d86350e52 0x22b464488b9115e 0xe642c18a4e882f)) (q (w 0x2f244388b5717d2 0x230438e845d1066 0x22bc31f815b1156 0x22e4456832b050a) (w 0x105e4598417117a 0x22e422ec03f1309 0x12c220bc4171182 0x22bc3fc841718e2)))) (q (q (q (w 0x1b2220bc8ad0fb2 0x160c3a380151276 0x207428184d30a7a 0x1c3c3898705139a) (w 0x2304338867b0cfe 0x22bc3fc872f0e56 0x140c2df44b18fb2 0x23042c184d30a93)) (q (w 0x256c258856f0a7a 0x22e43ec84170962 0x105e45688af0ff2 0xf641ee83a30f89) (w 0x15560c3857a8963 0x65442981af1181 0x219c41985550ec6 0x1c243aa87cb0962))) (q (q (w 0x32243fc88af0992 0x6be2b788ad0fb2 0x19ec45e89cd13a5 0x15bc2a887290ce2) (w 0x2844f688708aab 0x13542de8b5303de 0x13241d684d30a06 0x22b43fc88af082e)) (q (w 0x1b5438788ab1182 0x19fc429872912e2 0x15bc2aa81af0af2 0x1fe445784c9075a) (w 0x37c43841af915a 0x282c41980870142 0x1c24258850310ce 0x19ec33f8713117a))))) (q (q (q (q (w 0x1cbc39588c10ce2 0x132427e87d9035e 0x32243fc88af082e 0x2bbc25040df915a) (w 0x14a437d86d10da6 0x2a443541af8862 0x365c33f87630962 0x10c40d7872b0e52)) (q (w 0x1c742818b530c5e 0xe6c1d188ab1182 0x1bec64487d90732 0x132406f88b30a52) (w 0x1fe445788ad082e 0x226c25786b08153 0x32240d0864518de 0x25820d0c3d705ae))) (q (q (w 0x23020aec16102ba 0x21c40ae81a11792 0x1f640548b5707b2 0x132406f88b30a52) (w 0x22bc3fc88ad082e 0x34fa054c32b050a 0xaac00e40df8b26 0x1e8c06f83a900fa)) (q (w 0x1b4c2ba86b10ee6 0x1af464487290e5e 0x6ec20183fe803b 0xf637b803c80fb) (w 0x1fa03ec35d00f9 0x8da03fc40309a6 0x22c05a80df942e 0x1b1c24e84db0d6e)))) (q (q (q (w 0x5860fd804682bb 0x234c38984970f75 0x7ee2f6841283df 0x24ba0f7cc8903dd) (w 0x104e4a589550d2e 0x251c21c84370bc9 0x18ec3138b7b1256 0x24008840e882f)) (q (w 0xfbc150440f8026 0x11a150c2f1017a 0xeb449c41f383e6 0x125e269874e8873) (w 0x83c31b84170825 0xff2209c2190c76 0x24ba179c2f30706 0x83c31389bd0c76))) (q (q (w 0x1f6a1c1c219011e 0x4fc4fd81f50412 0x25c42ac88ef0702 0x10844d486710d06) (w 0x26f4421808f1182 0x864047820f0c4e 0x247c264413f8706 0x10e44218903008e)) (q (w 0x8e44de8383027e 0x23c313820f006e 0xcc41eb40378432 0x1f9c527413f8482) (w 0x1434285858d0db6 0x190420986fb027e 0x179421789bd0dce 0x83c3138219086e)))))))) (q (q (q (q (q (q (w 0x16142a18010827f 0x241c0fd893b09e2 0x140c07086a716a6 0x14b4292884909a6) (w 0x104c31b813f0a42 0x1b9c320880d1636 0x83c10c8627137a 0x1d4440d413f806e)) (q (w 0x4fc47f41fb8c82 0x83c4de86e703f6 0x2c6c31b86270432 0x2b44670413f806e) (w 0x4fc4aa4241875a 0x112201bc637006e 0x323209fc44d1926 0x16c45443838c92))) (q (q (w 0x105e26985008827 0x2d7a21cc6f71509 0x2e2c19444498afa 0x12c64d78046895f) (w 0x182a264c68b008d 0x26b220cc6110832 0x16f459d84cf085a 0x186c21344d58a42)) (q (w 0x81402344278412 0x1b2c5558582840b 0x13c642686f9108a 0x2aac281821f1109) (w 0x2f1c67286cb09e2 0x1bd418586f70a22 0x20b437c884509ce 0x87e426883301d2)))) (q (q (q (w 0x20b2278c6171029 0x140641980e913ce 0x14462818583120d 0x1bdc10f86e70a02) (w 0x87e37c8845109a 0x17fa280cadd008d 0x29e2292c03b0d12 0x89423245558d26)) (q (w 0x1274011861f04a2 0x11042f985d90aaa 0x12ea011c4310776 0xafa128c3030736) (w 0xafe2c189450a7a 0x12ee26986170ea5 0x11722aac1c107f9 0x34a462d428f851e))) (q (q (w 0xeb4584445d87e6 0x21144c2884c8aaf 0x11742ab883f0862 0x2cd44248611085e) (w 0x86431882390df6 0x2e5c61a445d9066 0x26144aa455780da 0x12542ef86810ae2)) (q (w 0x255c16a81e68ae3 0x251c2ab82ab0ae2 0x3d4217872b0e52 0x1b442f0882101f2) (w 0x2cd44b3899d0c22 0x1bec4908d7507e6 0x91a0f3c2190c62 0x1d6c19c81db022a))))) (q (q (q (q (w 0xe421987af183e 0x117208ac6551242 0x2d9432241e783ce 0x2145f045718f66) (w 0x29e0538a708b1f 0x255c05383d50b1d 0xaac07a80350c62 0x19140228bde814f)) (q (w 0x10cc3d787b30eb6 0x155c15580f5014e 0xd63188219006a 0x2c244d685cd1419) (w 0x178421780350a42 0xfcc308896701de 0x1bec490899d1aea 0x79c10c86310472))) (q (q (w 0xd44b340a788ba 0x184449083f30bc2 0x35d44d280a70a66 0x18c44ce845d0df6) (w 0x12543b140358432 0x1ca4638872b18d2 0x38c06e8852814f 0x1b4401a8aab01bb)) (q (w 0x25c45aa41e787e6 0x117651185b887ab 0x11a2c8c63112cd 0x10c430842c5858a) (w 0x165e45c88b30b2b 0x21722dac1a90965 0x1aac06245cd81c2 0xd641ff80831296)))) (q (q (q (w 0xe641f985d70376 0x86401a81e712ce 0x125440745d18c62 0x1ca439585df90c2) (w 0x167446780471506 0x18c416585170492 0x1cac2ef82488a2f 0x18c41698a830e52)) (q (w 0x1a2c5088d308bbf 0x252c28b85df008e 0x23ec0ad83a111ce 0x206448781110ba2) (w 0x26740b483f30da2 0xd40f389670732 0x252a28bc6310432 0x145e0f385170a06))) (q (q (w 0x251a2e8cad9008d 0x145e45c8517166a 0x1fc2728af90e59 0x15bc4aa84d308d6) (w 0x1b444958547092e 0x16541ac83f3166a 0x1bec31882190a2e 0x79c23580350376)) (q (w 0x1fc59a88bc80ff 0x1ac059878280ff 0x263c0778399025e 0x1bec1f986d90672) (w 0x79c0dd82190472 0xd640f388e9006a 0xd421a807f006a 0x2ba42cb40b383ce)))))) (q (q (q (q (q (w 0x1bec03f80b3025f 0x79c01a82190c62 0x1bec097407f810e 0x79c01a82190c62) (w 0x79c47440b3810e 0x269c01a40b38166 0x1bec31882190b2a 0x2942059c5170166)) (q (w 0x6a420b85bd0b3a 0x27c41c3837704e2 0x284186871d008e 0x56c4aa88eb0a06) (w 0x208447f854709a6 0xe6445e892b122e 0x1fc0598591166a 0x18c437d85170b2a))) (q (q (w 0x1fe0f380350432 0xe6445589111181 0x79c03f859117c6 0x2ce0f3846a8143) (w 0x1c6438d849b16bd 0x160c4a285c1002a 0x14fc2c883991182 0xd40f381bb00fe)) (q (w 0x28605088ad0166 0xd2059c39b1205 0x219201ac0a101c6 0x2532050c82d01f2) (w 0x167417080a10722 0x4be20187490b06 0x14dc38285830a31 0x125e47d83f389ce)))) (q (q (q (w 0x1cac32885791561 0x126e38a8c6f0e52 0x6d41fe838f1065 0x1d242ce88c9105a) (w 0x33f2272c8390806 0x11c644806f05aa 0x248407c8497025e 0x2f8c349849b09ca)) (q (w 0xe9c1cc8a5914ca 0xc0c19c80ef131e 0xcac38a8b830432 0x305c4ab8046892f) (w 0x6d407c846b180a 0x21b2272c63109da 0x213405984e50936 0x299401a8631092e))) (q (q (w 0x263c1cc82190672 0xcac38a8b830606 0x126c06e40b38df6 0xd438a8b830166) (w 0x2ce37d832b14ca 0x34e45f54497955a 0x102c30744e58096 0x1d445574517880e)) (q (w 0x2c622c8c49717c6 0x1e0423887170cb6 0xc0c272861519fa 0x1e6c0ef4471874e) (w 0x21430a8249048e 0x11c4089c19b0226 0x14cc2c887490b1a 0x2f8c01a86931242))))) (q (q (w 0xcac52c833914ca 0xc0c4c783a70732 0x18c410c85170166 0x125c14084970df6) (w 0x864318811283bf 0x15d4060819e8227 0x16ec25287cf0f9a 0x2faa0cfc0f908ba)) (q (w 0x194467e804b0156 0x11c40cf85b30e4e 0x248429987150226 0xd424b81df109a) (w 0x296419c8a6517c6 0xc0c4c783a70656 0x18c410c85170166 0xb38df6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1204380453838667315629468827620314468004790278),(1,106115154387097),(2,106114751733918),(4,128657491853445),(5,5192774760820905012537307820195992),(6,9445795941159391469737),(8,128657491853459),(9,128657491853475),(10,9445732883617782431840),(13,97926238358055094761816089),(14,160631223732237686416695109255302872408092),(15,9445602263284059578521),(16,436897547534540832),(17,23386869821370871558394102292137577686167257276489),(18,16118755648479384767643574040193662982),(19,70125077104573321095487640),(21,108312365498509),(22,7121271975399778410649),(23,13221945523),(24,1148524020402397338),(26,60480052191273),(27,57728051781671),(29,15638241382),(30,554003234286264358),(31,13423403111),(32,17047134377),(35,1409068),(36,2089328376143321511229624991162374),(39,12080324633),(41,255046176679795873351557554192),(42,9445881518896750977126),(43,70124191570778093304029317),(44,128105185615972),(45,100617394921625),(46,8449514110450958409861),(48,534852968530387177594783252633),(51,756688309946753156),(52,900803498022609028),(53,534850550051423522048869318800),(54,3800358068347996520473),(55,1159728594007875671700569129997916985918373894),(59,75565907353110007013286051),(62,77076142299425759340732512),(63,963830800309477417),(64,118210989703264),(65,869299194305118304),(66,1823983139865886726),(67,14362927207),(68,869294245227552870),(70,436899745752227865),(71,15369789542),(72,15772442726),(74,105009870544921),(75,56631627194404),(76,11678236816),(78,463904850170945558),(80,7895909108656132816919),(81,729663412841750553),(82,3579091737044815364113),(83,2474716444252718680971597716897798),(84,105565196312621),(89,684603772169019433),(92,9445732885817342435424),(93,1153052362330144913),(96,14647120164125271072791),(98,77380661366776685923803232),(99,1058450378654703779),(100,9445723872017259429983),(101,117658147291287),(104,631420753780200194819241025624),(110,1253404),(111,4705974644994263388395753490677863),(114,4353922552585622577225),(118,9371630592669348733014),(123,31435318265738588806365201),(125,4353854988144777551891),(127,32040076422541273087885342),(131,6641584530653377765421),(132,9076766467048917327968),(133,968374536876777616),(134,31133566426178101128306720),(135,963857191877664914),(138,1315885540961254669938146077574637275111014425),(144,7711626289117695385670),(145,77378373754336014710923415),(146,201218077835303),(147,17614238560733868625210670865210130438),(148,70124486763725866201800840),(149,13423091849),(150,31435871735624143372337174),(151,42373970057032148070216279916217073687),(153,1003636990740810627375020448828161969449205766),(154,10404391531424638001170),(159,802216581217981573987859767366),(160,2048751170885721530348342304022534),(164,15089873537195483340806),(166,53330676260890),(172,328785315336847385),(173,36288246276151),(174,42540123653067608339101475412367958113),(175,396351403905458184),(176,125905424130092),(177,20272937941218944191049868701333684247),(183,77378373754336014912364713),(184,1153027620029784245),(185,71333670860272776936456353),(187,75566055071195379098968215),(188,4353895523839958990921),(189,122609909063777),(190,9076626847213796245663),(192,633902378359595184928595820641),(196,125907571646627),(198,3800484196077745479725),(204,1031448572972048548),(208,1947274749683078203088410765361158),(210,88521357631584),(211,106114751668377),(212,95668317397088),(213,106113677910112),(215,4538362960727824130103),(217,88521223315552),(218,106113677893728),(219,463918595274227734),(220,3911160153072286081028),(221,106113677860960),(222,106113677795424),(224,5940563246247708852321),(226,468400752277348360),(227,454917443333496837),(228,30527553908795554704728099),(229,1071974371340607590),(230,5192928283521508552986680471281761),(231,6936804533563372568604),(232,5071211524843159262822410688315495),(233,360328107062009881),(236,3837170491702391414819),(243,495452590369595433),(244,247607956756579826726766428164),(245,55616971036922052972101768),(247,1010188390943258941020403245062),(249,125905155678252),(253,1148555357423411302),(256,9445881521099062452326),(258,125906229436460),(259,1062975421308838021),(261,70730204146705235658997925),(262,842268249416818790),(271,100615515463704),(273,92919941062758),(275,57181383196717),(276,100616656707686),(278,100616522457190),(279,100617059360870),(280,819750800968704165),(281,783718705347706983),(282,819750800968704103),(283,819750800901554279),(285,1062975419630952580),(286,292180447668748317349927657494),(288,70730573144653599253233760),(293,328789163828871193),(294,9445732883617312669792),(295,1108007568553853024),(296,292766415063416838),(298,8597047531194147020952),(303,1315888263718934526745406210719120749578698768),(306,846777347407716521),(307,265742617739108393),(308,8449478083853700997289),(311,9408708772937415934102),(315,8670816488142069334179),(318,4353900032388126728239),(319,1053967672365301863),(320,10200776728),(321,8634058123377506631851),(323,1784973377149467383782599471341574),(324,36876259154194127336546330),(327,9445881501854722744416),(328,11878801440),(329,17281708413190526589696146536373886992),(331,54429986775078),(336,325349159748891714737604202873389700972680),(338,2080937),(339,9408839397670125191322),(340,1062975417752035430),(343,9224480051020600803506),(348,819752450236145829),(349,1153049061714173996),(350,131403519107230),(351,633902378359455558495599206496),(352,42540468463932275369824750559830622249),(353,77379701910895524870201513),(354,8449590678240888119340),(365,2150158270165546994174843133607952),(367,97318390276254),(368,106114751766686),(369,9445881513402212671661),(370,9408947487359381061734),(371,1148524020133961767),(374,7121298999746523037792),(377,9445602264933528346784),(378,106115557187628),(383,9113493306615820222627),(384,8781695123062290407526),(387,3800421126440300650521),(398,619044377214654560521313239220),(399,619044376919524678538777739442),(402,77379702037017756658172000),(406,12953460780),(407,35667149065308140458106903),(409,34088551759894),(413,819752450236145767),(414,9224444023324234039398),(415,9224362946982444843104),(419,12080922777),(426,74357608821868127157780643),(429,1108009768114151602),(436,34088820228122),(440,5167751197),(441,9076667383459068944550),(442,855787295844155546),(445,9408740301982292295776),(449,1112518865701937321),(452,9445705857618749947999),(453,103916398542876),(457,56221839829146033055834170),(470,14564270176),(472,9445602263284059578525),(473,75564985015906321535680656),(475,77380624455282387137593440),(480,9224218816401341014189),(481,12080922652),(487,77077433661589509834727527),(488,7932955736791659724953),(490,1053962173263855724),(493,5192774760820831234568212438155360),(498,5152299074203235237216973235216480),(502,66498890018099335399669911),(504,9445602264933595349150),(505,140202162176096),(507,1108003719121911904),(513,141304358510688),(518,108312768168068),(519,128657491853511),(520,14161297540),(521,98967389151286),(523,77379443782593026330927200),(524,10779801257875908623210058157032106518125178126342),(525,125908779868256),(526,1459221259950268420),(528,125909249663177),(530,128657491828933),(531,8449626709787826757734),(534,8412706208291262922952),(537,179226167279687),(538,14563876960),(539,17114718310),(540,60480052568134),(541,14362935495),(542,9076870068534930620518),(543,9076843043634604195911),(545,250091091570790506756093116422),(546,9445881518900173611195),(548,1053963822531248224),(557,128106460422247),(558,105784588280994404017373214),(561,1031434827733975136),(562,77076142299430157857177696),(564,1153027620096893081),(565,17248559200),(566,1031437026757746820),(567,1071982617677865062),(569,1824016129241743426),(570,3837386664484639416328),(571,13758800034),(574,77077728908576628560568423),(575,609135717711106425202534449254),(576,10779734354274032176319467837779868041422905065476),(577,129203489095812),(579,292182262275129493440568803350),(585,217711557312578),(587,463903200903503901),(589,499935846481641501),(590,1153052362061488304),(592,463924643527991334),(596,5192881236963685159697925245632685),(599,7084396502201631391808),(600,77379812776014148181041196),(601,9445723876418326364256),(602,7121298997547969658976),(603,19042721724462630468452358),(604,3800452665933491224649),(605,905329638778912864),(606,8449437547608025669768),(607,125908847091913),(611,1513254010118275088),(612,15906676780),(615,14027432032),(617,14027399264),(618,77379665161513767889797209),(620,14026940512),(621,941364485729419361),(623,125357748813929),(626,17281931571694786638001101998943051793),(630,14832345184),(631,999917878961954963),(632,1071980970558169190),(635,633902377252655413823825887328),(640,1153052360249057324),(641,17249067104),(647,122610110759111),(648,1148555358362189920),(649,67405547480326508163293320),(650,140203504885856),(651,531481937547124774),(653,9076870068534930358374),(654,963858841145106578),(657,31133418946813199529615398),(658,9445804948359854268518),(659,436896996301971481),(664,436889297707253777),(667,14564384864),(670,119311441666144),(671,119311441272928),(672,121509793472608),(673,14832738400),(675,119310501748832),(676,9408839397669923848288),(682,42539210840644853641245608240343023713),(683,1159778960949404999199102971141744199848837126),(684,139653681987788),(686,163424709612943488351884935172),(687,140199075274854),(688,8154447273364238590130),(689,31133492715769044853112836),(690,217710550597661),(692,217897396219599605996808568857),(693,1783450743219552262),(694,70125372288516094969315431),(696,809642105390598499639255834630),(702,14832853088),(703,121510732996704),(705,140202699579488),(706,140202699612256),(707,1783483732595408962),(709,995415378107793505),(711,19344621101943064459608070),(716,1576312102422495262),(717,122610245099616),(718,140202699120736),(719,122609976205408),(720,122610379268192),(721,122610378874976),(722,122609573568608),(725,1004422578033639521),(726,122610110832736),(727,1144036915530088606),(728,125907236135081),(730,77379369995618930515976288),(731,122610110439520),(734,9445723876418527690848),(735,9445732885817342951520),(736,9445732885817342558304),(737,9445732885816805687392),(738,8191345279406278180960),(739,292182262275129489041381335062),(740,9408947469215627387052),(741,140202632290479),(742,15369789593),(743,1053969871523299533),(744,7121271974299863613484),(745,3800358072196287201305),(746,463922444504809545),(750,396356902134685718),(753,15053020601789300105250),(757,9076870065234516426854),(758,15235047526),(760,100067035111527),(765,633892101309401717029830402217),(772,119311441649767),(777,128106528039079),(778,1765436344710070278),(779,15638012006),(780,131404995551334),(782,16577388646),(783,1049464070926041191),(784,128108473950310),(785,129205167038566),(786,15637749862),(790,77380660758732454326886425),(796,3726571092053426774024),(799,16577650790),(800,17114783846),(801,16040943718),(802,1841997538375368710),(807,968389382095683686),(814,36876296268389996135145517),(819,9224480046622352777363),(820,131403183644839),(821,8449514118697630974054),(822,4501491992776826904626),(832,32947139744651717296799788),(840,99516675227676),(842,201218077835310),(846,125907571605606),(847,125909249630372),(850,9445881521096176820326),(851,9445881498006969516134),(852,9408708775686597681322),(854,77077728895065830550995046),(856,1837526928123854914),(857,6936804533563641004060),(861,468429892758118441),(862,7248552027),(870,255035597656455968619560566788),(879,129757741859017),(895,2089338273013363050635665013391369),(897,109962437927015),(900,1769972933713297474),(901,1071984266945257574),(913,76775866181380615791853700),(932,1153061708313116862),(933,62870636635070971071570060),(938,1806001730732261442),(939,22972247214591635689095172),(940,1751958535203815490),(942,14647012050793696116740),(943,163424709428498568361369796612),(944,32040076413534073833144348),(945,262470491963644309505084358662),(946,2150187987981889525463080228667396),(947,2393487760056462351299445629517828),(951,1067481769849749549),(952,3219725),(954,2089268948371163109881464744124441),(955,215421515808933400127878594564),(956,4989943235330579381135807675121767),(957,9445764404414980137129),(959,833265441161150488),(960,3219739),(961,7121298997547969486944),(962,9445795925764081000544),(963,74356059205296692592320662),(965,120960776290437),(967,3252519),(974,1126004366890418243),(975,1148555356684468320),(977,3350847),(978,7248551965),(981,3252549),(984,3252551),(986,486445941139071012),(987,19345137664821423367127046),(989,2150175605558333572413412574887942),(990,262473817026188621641226010630),(991,1783492529426800706),(994,222852179097204106082656698374),(995,900808995714924616),(1002,122060220735590),(1003,756693807639068712),(1004,35737819275309),(1005,139648849559684),(1007,19607451737810179669983394804158087177),(1009,1026909785281298532),(1010,729668911339962396),(1015,15905595421),(1017,9408902454660233035878),(1019,30529029805961730265759748),(1021,1062975419899781222),(1023,140203102093414),(1027,129757741351014),(1028,6778749005),(1029,98966919331972),(1030,1108014716520022118),(1031,188186835645685363072913612806),(1032,855784545454309478),(1035,864780198695960640),(1039,837761896446009384),(1041,125906229502054),(1042,77380661420849020255346832),(1043,1108014714238320742),(1045,633902377916810256422140182630),(1054,729666712316706840),(1057,125907571679334),(1059,14811038588914364519153670),(1061,77378373740823016268734560),(1073,1053962173263609884),(1085,9224218816401005355167),(1087,29017208385589903601303558),(1088,35738087579677),(1090,1153043564894724192),(1092,262470491963644302907209203716),(1099,125907840114851),(1101,1837528577391214637),(1102,1148555356886458470),(1106,633902378211769004919182688412),(1114,240180317295711867015256023046),(1115,633902376256387104910263820445),(1117,32039854998554296940249104),(1119,468396903785332753),(1124,12953460894),(1126,2474746156930646931135429018665004),(1127,11879686302),(1131,9408807862025627959398),(1135,1053963821054165046),(1137,1026922980896514088),(1140,1031441975902380128),(1142,1062977070777794662),(1145,986391133604241540),(1147,1463728159052103746),(1148,140200686117008),(1150,32039854976034099578814468),(1152,1153061708111528038),(1155,1153061709118423142),(1157,4501537034272000925731),(1158,1112493574183149722),(1160,1148536115231678560),(1161,9445602264933595226208),(1162,9224389965831564861542),(1164,1148521271623344298),(1165,125905692598374),(1166,9445804952204587901030),(1168,531454995149824019),(1169,139653682012256),(1170,140200551866512),(1172,9371990950466513608800),(1174,9408965512753543913662),(1177,1031430429688012966),(1178,1044961022799724708),(1179,140200551833744),(1181,12819243169),(1182,302086688471935849886417813510),(1183,106115691372688),(1184,33551713334925124348428332),(1185,8191327264458147430550),(1186,9445881521097653338208),(1188,3984965150914137309189),(1191,7896035226495378194534),(1192,941364485729673313),(1195,2109625636493197938334576721207319),(1196,1031445275444134089),(1198,117657945514073),(1200,3468384250457521315862),(1201,11879653534),(1202,3579060208551909056537),(1204,5071211524843159262822961450909799),(1206,1126024166086426726),(1207,17614096549201299612075528564729053190),(1208,884795),(1209,15089733908562725355524),(1210,75566940555442764048277682),(1211,106114550341728),(1212,3984965149814423920681),(1213,486445391383207977),(1214,9445602264933125693609),(1215,53330676531229),(1216,869298644481966108),(1217,53330676531225),(1218,140202162569312),(1219,468429893160771620),(1220,9076870068531105128550),(1221,1044961019779457187),(1222,70125667436400930001584260),(1223,463904850171019305),(1224,9445804952206936744094),(1225,1108014716520284262),(1226,9445732885817342894176),(1227,436900846807285789),(1228,1810540),(1229,1941725),(1232,617041529609068566),(1236,129757741654118),(1238,117661167190105),(1240,35667370430758769427669033),(1241,1108007568621101206),(1242,35737349365785),(1243,100065961246871),(1244,75566940550934764226699367),(1245,1108004270018969750),(1247,1148542161136173158),(1248,77378632022263845526831241),(1249,48382739734553),(1250,9445804950007913652393),(1251,833265447134036008),(1252,6198831172425498492968),(1253,1049448671051579432),(1255,5192774760820905035055854571028508),(1256,1004417622379003936),(1259,9445795929614049452201),(1260,12886155328),(1261,97318120980524),(1262,7121258459103539544200),(1263,9408839395470833500310),(1265,109961364119641),(1266,846777897163497635),(1268,824258249222332518),(1269,869295345141883030),(1270,9445881498006969508009),(1271,1126015917601759401),(1272,9224227823600461521050),(1273,465518653890705178656339263620),(1274,8117540285412583686276),(1275,9445881521099196866743),(1276,9076626847213192241302),(1278,1062975417483559014),(1279,77379222417164391754752096),(1280,9408708775686194962585),(1281,753723),(1282,144295842289561565361020107379119323553798),(1284,531478637602889783),(1286,139651399745625),(1287,1031425481348817032),(1288,8707705475438841536675),(1289,74356059178275094559613072),(1290,9076667381809868628118),(1291,8560118009301034098824),(1292,77380661164111953577509021),(1293,6778748973),(1294,1126035158921003170),(1295,974956),(1298,9408708773487305965718),(1299,1031440324755751044),(1300,1062977070777671843),(1301,64986884071757019585298576),(1302,900819991233503286),(1303,753715),(1304,9445881511201578803369),(1305,1126035159323680930),(1306,59380540940324),(1307,53330676260889),(1308,609131789255657998027789115400),(1309,1017922379719188582),(1310,129208187396292),(1311,9408970009754893353000),(1312,905332389907341457),(1313,1044961022799323269),(1314,106114550341785),(1315,1031445275444134093),(1316,8449455557607683244172),(1317,9445881521097921052768),(1321,990910679371653282),(1322,851279839670779932),(1326,486445941139406884),(1327,40134926082070),(1328,128655344099495),(1329,1130524467179135177),(1330,531457195314110505),(1331,3837138964855463813125),(1333,9076653869361651851427),(1334,328798509677649945),(1335,990910679371497629),(1336,396356902134743065),(1337,436889298781052953),(1338,619034704184649047666267979927),(1339,35738288889881),(1340,4353927053985891147849),(1341,70124486718683272657010846),(1342,8449478083853298319529),(1343,53330676416541),(1344,1004359347591594057),(1345,35737148137504),(1347,396364599655661593),(1348,8449478081654275063981),(1349,1153051260939010159),(1350,463926292795432998),(1351,391847256133091353),(1352,125908511432763),(1354,4353724367810517680166),(1355,9261121310098747441318),(1356,83019033739289),(1357,99517076930588),(1358,7248511035),(1359,391848905669009433),(1360,6778478637),(1361,70126147119322284827148440),(1362,135804451750084),(1363,1941596),(1364,9445800448059164459184),(1365,8188076061),(1366,6510043165),(1367,12885426204),(1368,4095654615407145795630),(1369,5963320608758734235036160794886178),(1370,396364599655604232),(1371,57181383008292),(1372,4353877509441516658758),(1373,684579032150540312),(1374,7969898771131109802080),(1375,1053962173263970376),(1376,56826413396899792099238028),(1377,131403183644834),(1378,1144045712361414830),(1379,4990007617582793082266803685818393),(1380,1031440325292630162),(1381,6161744005855139651685),(1382,396364597642289160),(1385,7449616431),(1387,9224480048271284650147),(1389,5571448186699267104850),(1391,9445804952208547586144),(1392,860279345967980594),(1393,9408776336827094974560),(1394,9445602264933595480097),(1395,1148522371134308448),(1397,77380661164111403284799648),(1398,14362787959),(1401,83018027180057),(1402,1058473471150301353),(1403,75564985015906321535549584),(1405,12215132311),(1406,1126015367845797990),(1407,1044961020786155693),(1408,1153052361323290800),(1409,1153061708850094270),(1410,8670825501939333521581),(1411,120960709066848),(1413,1810554),(1414,7181475932),(1417,71032730632416633300484259),(1418,128658230165701),(1419,9224227824150619988131),(1421,125357748199465),(1422,17047134236),(1423,8449410519962276364451),(1424,65288783422205408773849233),(1425,58337459959424590292328581),(1426,529894555111643033903435030536),(1427,1112518865702125732),(1428,4353823444802960932889),(1429,833265997897244824),(1430,9445732885816604360800),(1432,1071965574308085862),(1434,495452590638030889),(1435,9408708773487305949344),(1437,1153042464376094816),(1438,57181383008297),(1440,3579064701703625629725),(1442,1053962173935091798),(1443,140203504705719),(1444,6778363945),(1445,77078282328929733648588896),(1446,9408839397669386854496),(1447,9224480048271284691107),(1449,1153061709118160998),(1451,35738289020969),(1453,846777897163530403),(1454,1053962173263904832),(1455,128657491853492),(1456,69219342069641071300067430),(1457,8707768532430694457440),(1458,436897545118228497),(1460,463926291654434857),(1461,40134926139417),(1462,1053962173263822902),(1464,117658348617879),(1465,74356833941526190629372056),(1467,40877493286893997108255926470918217736),(1469,140203101831270),(1470,125909316288644),(1471,201218077835327),(1472,1053962173263708200),(1473,819722210310119483),(1474,35738087710761),(1475,53330676506655),(1476,35738087579673),(1477,12886253632),(1479,48380659310599),(1484,396352504088174609),(1485,4353827965996922036255),(1488,486445941138989091),(1490,12215287927),(1491,53330676416537),(1492,8818295833249102749794),(1494,3837125451857222836232),(1495,292758717542408217),(1497,1148524020133961894),(1498,531457195313979417),(1500,35737819144217),(1501,3837377657284981891077),(1503,1062975419295498403),(1504,531458844850053142),(1505,65965048824849939653355528919397318662),(1510,8449478081104518152220),(1512,106115556016156),(1513,31435318265738591692202009),(1514,3579064697305511960584),(1515,141302545809504),(1516,35736879570961),(1518,76770700660638330011238416),(1524,436884901003075609),(1525,2109588495269298967992738181750792),(1526,386269332112014665571836854288),(1529,292185285143085369019565654038),(1530,499956736397221924),(1531,436899747295649815),(1534,4501537032622733451283),(1535,481942341511651369),(1537,130307430506668),(1540,9224480046622621212819),(1541,7379512870086615040028),(1544,468429893160771625),(1547,9445602264932588716189),(1553,3579091736497542848537),(1557,396339309344661509),(1558,8412706208290927378632),(1563,53330676473887),(1564,102266796204086),(1566,74356833937021490886369432),(1570,77378373745326615426236561),(1571,35667370430758769427931209),(1574,33249297426088779860983830),(1575,292187098568775836954656432198),(1576,8560081976655387877385),(1577,120960776331460),(1582,869295345544568996),(1583,486445941139406916),(1584,31435871735624144043712520),(1585,436900846807261209),(1588,53330676359185),(1591,745501),(1592,794715),(1593,973056536625205464232729034756),(1594,3247018800379179769864),(1595,3247018808627530489881),(1598,3800421132487614578713),(1601,35667112131297494144983062),(1604,876589),(1605,553990587083579417),(1608,9408668240540568248489),(1610,31435502800738821360656454),(1612,8560158544446459527332),(1613,1148555360443310255),(1615,4353900032388126613551),(1618,118210789040281),(1619,876645),(1620,1031427681110368419),(1621,436889298781077529),(1623,9445881518898898723006),(1627,77378373745326615895941265),(1632,140204578537530),(1638,436897547735506969),(1642,3837386693623241170979),(1645,3579082729848782200849),(1647,574464631308560197744541761668),(1648,1053967671761666148),(1649,100617395003524),(1650,1053962173263577112),(1651,1112518865903722660),(1652,3800421132487614603289),(1656,6778789965),(1657,56631627194409),(1658,8080529691580627828893),(1659,129208187396260),(1661,1153061708313092311),(1662,4095654591214802567174),(1664,3579064689608527888401),(1666,12214255644),(1668,1058449279075770522),(1669,1148553157863235759),(1670,1148553157863170223),(1671,1941563),(1672,396343707391172625),(1673,7711207445555250233352),(1676,9445795942808658911377),(1680,140204578537635),(1685,7379400247656378327068),(1692,436900846807425041),(1693,1031443075883933894),(1696,972888033719558289),(1697,8449428540408032542774),(1699,468429892825489444),(1700,4161200135),(1702,100065826226204),(1706,628905579811949209898700840990),(1710,6678482553739794333720),(1712,9224227824150620053674),(1714,6899897527469439549480),(1716,1031427131354554541),(1721,851263896349409304),(1722,531485236149411907),(1723,70124486763723117422739619),(1724,59380608049219),(1725,1153052362061512813),(1728,35736879603729),(1731,531481937547378695),(1732,125357748199527),(1733,99516675194904),(1734,8187912221),(1735,9445804950007443751057),(1738,31435797948640151952490501),(1739,4353850486194484994118),(1742,9113718514088335212744),(1748,138004078829755),(1750,9076816018191502762162),(1757,391847256401567769),(1763,9445804936813304217769),(1766,67401968339036117913903126),(1768,9445795925764081000593),(1774,9445777926760882086064),(1776,14362771575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce059849701b9 0x11a089c04f1065 0x9c4023419f8536 0x9c61da83f883bf) (w 0xa6e29b85830b81 0x2c4a1d3c53713bd 0x187423f44718bde 0x125e508804688ff)) (q (w 0x7940ee875d0ac9 0x9241458728894b 0x2eb2145c05102b2 0xe34023404b8096) (w 0xe461c88046871b 0x11a178c2f1008d 0xbbc02341f783ee 0x80e101804685df))) (q (q (w 0x11a0f8c1f1008d 0xe1c02341f983f2 0x15963468046870f 0xe5a2c8c685008d) (w 0xa141ca4397850a 0xa8e1518046872b 0x11a14ec29d008d 0x1d402345958d1e)) (q (w 0xa7e14f804680eb 0x11a175c2eb008d 0x1a1c023427584ea 0xa6614c80468b2f) (w 0x1ea13cc279008d 0xa54023407b850a 0x9ce1398046852b 0x11a039c073008d)))) (q (q (q (w 0x277402345b393e6 0x178650780468bbf 0x11a1e0c3c1008d 0x2c1402345e5916e) (w 0x182e46780468bff 0x11a308c2851585 0x2b04023461b95d6 0xb8617080468c7b)) (q (w 0x11a328ca89008d 0x262c023465595fe 0x196e60b80468caf 0x11a1c9c393008d) (w 0x27c4023466598ba 0x9de13b80468cfb 0x11a342c897008d 0x246c0234687962e))) (q (q (w 0x1a3652480468d17 0x11a0f5c1eb008d 0xa14334468f9ad2 0x16c62d880468cd3) (w 0x11a34bca7b008d 0x1dec023426584ca 0x11c623880468d37 0x11a351c2851805)) (q (w 0xa1445240d181a2 0x2e00580468d57 0x11a35bc91d008d 0x208c02346b99086) (w 0x188e31180468d97 0x11a171c2e3008d 0x2d6c023420d841a 0x1c9e51380468deb))))) (q (q (q (q (w 0x11a02bc057008d 0xa1410542a98552 0x1cd64be80468417 0x11a161c2c3008d) (w 0xb7c023474f9402 0x1de03b804685bf 0x11a00fc01f008d 0x5cc02343b18762)) (q (w 0x172614285c882e7 0x11a3a9c9e9008d 0x275c0234207840e 0x1ace35980468eb7) (w 0x11a3b4c84b008d 0x12a4023476b9322 0xa1614283da8953 0x11a150c2a1008d))) (q (q (w 0xe0c02342f385e6 0x11e09780468707 0x4be25184a709f5 0xf6e4658a9f124d) (w 0x20f2251c0e31b15 0x4400484a78146 0x3ac03b84108edb 0x1c8a3b9c6e9070e)) (q (w 0x2562391c0eb01b2 0xe1c194477b8e4e 0xe3446d477d861a 0x4c3b64789870e) (w 0x60638c81808edb 0x1de600783170ef1 0x9820c0c4850301 0x16dc1ff40df81be)))) (q (q (q (w 0x311a130cb4d0e76 0x15945c044858c66 0x5260a481ee8f1b 0x124a0f7cac50d85) (w 0x226a249c7bf19e2 0x1a243fd47918c8a 0x24a451e8559010e 0x191c2118d3b0836)) (q (w 0x12d22acc3ad09a6 0xbe43248351004e 0x1e5e2678ddc8f27 0x2f723cdc0e91181) (w 0x247c41481410af2 0x1b2c53c892e8283 0x19cc329895511d2 0x1cac39485790d62))) (q (q (w 0x12dc32287150936 0x20a427e86f91386 0x2f646378a77123e 0x194e020888b05a2) (w 0x24bc01f80511471 0x10444585590d96 0x502358c5371182 0x1ac44aa8ca71386)) (q (w 0x29dc329894b0e1a 0xf741688bd918de 0x104445879b10da 0x1a1a329c8d91182) (w 0x2c1c52984250e42 0x23bc1c385ff1246 0x255465381411712 0x28344a5855909ce)))))) (q (q (q (q (q (w 0x236432985210a5a 0x31bc53b83990222 0x21b41ee82d117b2 0x2304020888b0f36) (w 0x7c406c84a68283 0xd8c477877d01d6 0x240c0a0832b02b6 0x2304020891f0222)) (q (w 0x129e06c87da8283 0x1ac6460865381d6 0x13543d3ca71125d 0x6f426c8923076e) (w 0x7c42d984c90b22 0x3ac3588275092e 0x104445879b0222 0xcb4460838d08d6))) (q (q (w 0x4545b443b78282 0x456318821912aa 0x14d450680ed0ef6 0x248c2b485210a5a) (w 0x1c0e181f104ee 0xcb41c6891f0222 0xedc4778a650282 0x1bec46080411116)) (q (w 0x3b42ac8114800f 0x4442968535141a 0x194a076c6fb123e 0x1e9a003c8c1000e) (w 0x7c43ed41158ab2 0xede33280eb01b2 0x23040a0800711b2 0x14b4538801a800f)))) (q (q (q (w 0x10543d58b071296 0x7845ff85fd0b0e 0x29c20a0c91f0c6e 0x13562ac892f141a) (w 0x15e42b9814112aa 0x444338872d0ade 0x222c003879b10da 0x13522b4c8c10082)) (q (w 0x2304020888b0222 0x15e42b9814089ab 0x255433d872d0ade 0x1e6c436871509aa) (w 0x2304020888b000e 0x45608a89548b67 0x1cb42b785790282 0x2364076879b10da))) (q (q (w 0x11ac2d988ef02e2 0x222c0038a831206 0x4520a0c8c10082 0x3b40a081158cf6) (w 0x16cc477817111b2 0x1c541890308d6 0x50646080411116 0xec0478b6111d9)) (q (w 0x47407c89571296 0x1564497863b00a2 0x15cc396867b12aa 0x21b448f85690282) (w 0x2364076830d0f36 0x11ac2d988ef02e2 0x222c0038a831206 0x4520a0c8c10082))))) (q (q (q (q (w 0x23bc0b888d901da 0x2a0c481846b0b66 0x2304020888b000e 0x255431b897881db) (w 0x50436880ed09aa 0x2304020888b000e 0x1045a4888a800f 0x3cc08c40ed9182)) (q (w 0x75c125892e81e7 0x181a08ac8071352 0x191c211804b03ae 0x18c4538892f098e) (w 0x19c40768955022a 0x247c63787590f82 0x14cc666848f1912 0x10444585770e5e))) (q (q (w 0x53a076c0071182 0xb341468bdd02ce 0x1cbc24780ed05aa 0x33346318c6f1912) (w 0x222c00385330aee 0x230458e88c10082 0x456638800681db 0x22ec22e816b0b71)) (q (w 0x1f445b28cab0232 0x5ac2cc41418eaa 0x14cc08a8140829f 0x104445891f000e) (w 0x265c58e41419182 0x222c6aa8ba682cf 0xedc481428d8082 0x164c07c88d9051a)))) (q (q (q (w 0x45408c814102ce 0x2304003853301da 0x191c655892e822b 0x36407587db0cae) (w 0x230400380411116 0x329c4aa40ed81da 0x123c39740ed81da 0x1c29985750b76)) (q (w 0x129a003c0ed022a 0x1812076c20903ea 0x179c34180ed09f2 0x2dda076c8c11246) (w 0x236410b834b0c3a 0x1d74124875f0ad6 0x247c020888b038a 0x105468940419052))) (q (q (w 0x45629b8b070b7a 0x18ec08a8ab51295 0x11ac152888b00a2 0x24bc07680070306) (w 0x5060888559141a 0x6440b3c79b10d9 0x1c0a08903051b 0xb160f982c48283)) (q (w 0x2f721dbc28d000d 0x51c2bc836904d6 0x16bc2a5889b0e5a 0x24fc38a84d90b86) (w 0x5c41ff88ef0772 0x1e8446083ab0696 0xb2c16680850c8a 0x23640c1891f1052))))))) (q (q (q (q (q (q (w 0x1020a3c90308d6 0xd2c2e8814714ce 0x63c0c2814111b2 0x252c3cd886d159a) (w 0x240c235863b022a 0x1c0c180ed076e 0x1564506892f00a2 0x11fa020c8c10222)) (q (w 0xd443c9893f07ca 0x240c020888b05f2 0x15640a088d9076e 0x51c31c40418222) (w 0x60c46c834b0ba2 0x4544a58ab51206 0x2cec4978a0d00a2 0x3a44368185031e))) (q (q (w 0x255431b81830222 0x222c146890308d6 0x3b60038041054a 0xe3432981f104ed) (w 0x18dc49186bb065a 0x222c146890312aa 0x15bc0038041054a 0x59a020c8c101da)) (q (w 0x1e02080070326 0x10638a82671279 0x127c057864709b5 0xe3436286c10546) (w 0x8142648751065a 0xe4c51b885681db 0x3b41b1877d11b6 0x8140f380b30d26)))) (q (q (q (w 0xcac11c81110d96 0x33f4388872881db 0x2ee46348ad31282 0x86428b8c71011a) (w 0x1bec0ce8b8f0c62 0x201c0f385f30a66 0x1c07688ad0992 0x11424087de811b)) (q (w 0x174c5fa8247117e 0x79c31882190a2e 0x254436141158df6 0xae411884290283) (w 0x2dec01d88ed1352 0x2340eb8115086e 0x8e4456819d171e 0x3b426485330656))) (q (q (w 0xec3f9408d800e 0x23841d8885e822b 0x2c9c22288aa828f 0x56422781d7082a) (w 0x191c666814700a2 0x1a4c36286c10982 0x79c31882190166 0x2343a8832d022a)) (q (w 0x44426480ed06c2 0x14cc1958239000e 0x3b617a8270811b 0x8e408883611156) (w 0x31cc3cc41158656 0xcc02282dd0902 0x2fd412388bf048a 0x18c410c86fb0a2e))))) (q (q (q (q (w 0x2740b686fe8067 0x7a42ab80f90a12 0x248428b80450486 0x1b6430783050db6) (w 0x3e468040458432 0xab42b8858f0866 0x183c0228bd50492 0x1392022c2190db2)) (q (w 0x1d243db81830b1a 0xe640b482b507fa 0xf4c022898f0672 0x2082022c6930432) (w 0x11201cc03916d2 0x1c3a88115071a 0x2cc31881e7065a 0x11629986fb0072))) (q (q (w 0x1b1c24e809b09b5 0x187c5ea82ad0b1e 0x8e4220805100da 0xca08ac6930432) (w 0x79c01c8115008a 0x1c3a883d30a66 0x444c64033865a 0x348422b84590012)) (q (w 0x20ac24e81810e36 0x185c46b81fb0d4e 0x2632084370ea2 0xe645f581830cb5) (w 0xe62b28abe8023 0x23e467d890101a2 0x1d9c547809b124e 0xc0c48285330df6)))) (q (q (q (w 0x8e4196800911c2 0x10dc3a88641088a 0x34438d8038808b 0x1141cc8b531202) (w 0x23840f18aad10be 0x190422285331256 0xcb400484370ea2 0x2e3c2c740398472)) (q (w 0x196c69c82ab0306 0xe645ea83d30022 0xff40ba81c08023 0x444318bd10a02) (w 0x240438d858d18c6 0x4441cc8b530e92 0x4621b832d0ea2 0x2f4428085a90aa9))) (q (q (w 0x1d24196886310ca 0x60c53840458ea2 0x318c61180450cb6 0x1d24480871b0b1a) (w 0x10dc3a8811116a6 0x2c6c01c80510022 0x14cc11c832d0012 0x8e459585e4808b)) (q (w 0x1d9a068c751065a 0x45642b885b0606 0x2ab42c68cc1120d 0x4520a3c53318c6) (w 0x3440a3886903c6 0x23e41de809b0a02 0xe40288011008a 0x14cc37d832b0222)))))) (q (q (q (q (q (w 0x10dc3a88641088a 0x8e419680091636 0x2ed4532858e8023 0x217c42b87ed0496) (w 0x1bec04d8501028e 0x34e42c74039886e 0x1fb41258bb514ca 0x1634631885f10ae)) (q (w 0x1bec01c88f90e92 0x190422283d30a66 0xcb400484370ea2 0x2cac50c40098472) (w 0xcc00880090722 0x1c0888751065a 0x26046832b0472 0x1d8a008c58510c5))) (q (q (w 0x5ac07f40338316 0xd45bf898e8073 0x2361688474808b 0x262068c2ef0f09) (w 0x4f447982df00ae 0x456320886c80af 0x16742b284cf0ed5 0x24043a4871b10c6)) (q (w 0x4f6281843716a6 0x2d4c480871b10c5 0x59e2ce82e0828f 0x5ae1da84030d55) (w 0x25dc3a381670c35 0x59e1da871d0806 0xe1c42a825110ad 0xe5411c87ed0ea6)))) (q (q (q (w 0x28720b8c859039e 0x454436871d0abe 0x1e7a0b8c171061a 0x1f64436871d0292) (w 0x2a0c169885b0fda 0xc7a0a4cb570732 0x36a427c84f306b6 0x23c01d8603126a)) (q (w 0x2cf4122886903ae 0x1c846044181861a 0x109c34188630fca 0x217c04789a90842) (w 0x60431b863b10d2 0x18741a0820f045a 0x2d5c1cc814910aa 0x362a0c0c30d05a6))) (q (q (w 0x38c06c80eb0146 0x62e42c822d030b 0xd02008c011120d 0x2154320830b0316) (w 0x2d5c1cc839b10da 0x213c42c818110ae 0x31c4093418182e2 0x1fb41cc839f027a)) (q (w 0x1cac4b88495170a 0x49e42d886d0e2a 0x12545c38c7117d9 0x62e38a872b12e2) (w 0xf3449b84d90ed5 0xb640c5813d0a06 0x21a4653812707ae 0x19c45c286cb086e))))) (q (q (q (q (w 0x21b40ad885512e2 0xe1c093c85710b6 0x5c442781810d66 0x52442b417190b2) (w 0x61442c41818736 0x63e2af886c8317 0x8b40ea8275024d 0x63c42780e306c6)) (q (w 0x17b40b8885903e2 0x21a2093c18b061e 0x21b433d822d16f6 0x2d5c0c0897110aa) (w 0x2b9c436418190ae 0x21541a7882d17d2 0x6045ab81490732 0x49c0c5817110b2))) (q (q (w 0x49c0c7884e824f 0x132440341278316 0x5c61e28ae68293 0x1d8a093c12710a5) (w 0x1b44389867f04fa 0x606644872b0e5e 0x23a40bcc17910bd 0x11b20c5c6f710ca)) (q (w 0x218c33886050412 0x1c6c38c8729162a 0x32520c7c6e70e1e 0x73e6cb8761091a) (w 0x62c01cc0390a15 0x1cbc36987130cfe 0x18bc29481cf0e56 0x2194474885f1a56)))) (q (q (q (w 0x62e64486f710b6 0xfc26982bf0649 0x140c0c589850a6e 0x49c0c5c86d031e) (w 0x2fa442c41d590a6 0x75442980e3105a 0xd34324812883cf 0x47c02181e7109e)) (q (w 0x614416819d0a66 0x216442981d501c6 0x79c45a882c83d3 0x75442d87ed01c6) (w 0x7a442a885910a6 0x1a1469086f283ab 0x8140c2830b0e4e 0x79e10388530e0e))) (q (q (w 0x79c2f4818510a5 0x79e43681d510b2 0x1a1469087050de5 0x284393830f0bd2) (w 0x214c07180eb030a 0xe6c427833702c2 0x49c37b80b30606 0x21640f3885503aa)) (q (w 0x95451441e990da 0x38c0c2868f092e 0x79c0f4885710a6 0x75426481d510b2) (w 0x79e248876083ab 0x1c54165849710ad 0x20b40ce872b07ba 0x214c33880e3030a)))))))) (q (q (q (q (q (q (q (w 0x20b20f4c72f10b2 0x38c0c28687012a 0x1c3c38a8857070e 0x7ee42c88530e52) (w 0x9f40b480a7050d 0x6744c18ba70232 0x18a437b87ed0a66 0x7ec39281270bb2)) (q (w 0x7544348859194e 0x214a053c85b03d2 0x38c41641e981c6 0x2053c853014e) (w 0xe6449282390136 0x2464343885506c6 0x70c13a886d0e3a 0x215c0f4882d030a))) (q (q (w 0x49c42d87ed12e2 0x1acc42c81d510d2 0x125c0c2400190a6 0xd8c42b82ef03f7) (w 0x216442d832b02b6 0x433888530d66 0x9262748772848b 0x2b6a12ac30b079e)) (q (w 0x99e43283490a5a 0x83c1b789850732 0x1834485826d085e 0x153c2a987950872) (w 0x1d840428cfd0a9a 0x2f643958b89170a 0x213c12a88570e2a 0x215418582650e0e)))) (q (q (q (w 0x216c3f68111048a 0x49c2ec86290dee 0x19cc42c80a710a6 0x75443480010cf2) (w 0x60f4882d10da 0xa6c59d817910c9 0x99a042c5030dee 0x10bc107882d130a)) (q (w 0x1a8421c860d0352 0x218c26786c50d26 0xf741cc82cb1606 0x1c1c042818307b2) (w 0x153c2a5886d0a06 0xc2c2b787610a9a 0x19c433c88550e56 0x215c4b8815b0e2a))) (q (q (w 0x29c0008387194e 0x1bdc42c885b10a6 0x21a409385d90c52 0x7743ab400183aa) (w 0x2162fc85f703ca 0x40ea867b10d1 0x5e62a88729014f 0x23f2122cc3d0309)) (q (w 0x79412ac4911912 0x216c0c685f90bee 0x49c2ec862910b2 0x63600081d510d2) (w 0x2acc32c84e117f9 0x34ac53c878f0eba 0x15ec22088650f92 0x124412a8b070ec2))))) (q (q (q (q (w 0x17dc4a481dd082a 0x216c3f6897b0bf2 0x49c2ec86290dee 0x15bc00081d510d2) (w 0x29e0bc80a7031a 0x40ea8a1b10d1 0x343c52a4001814e 0x1a440fa8ca9177e)) (q (w 0x214c00083d30696 0xac41d440a78846 0xce428487a302da 0x1b4c38a889b151e) (w 0x49e395872f145e 0x26a404e8b7f0069 0x7464541798ce2 0x29f442781790e52))) (q (q (w 0x1f8442b8a55061a 0x284093857508e6 0x214c071882d09fa 0x41e980a710aa) (w 0x7642d8c711912 0xce4427820f1265 0x744b8830302f2 0x49c2ba84730fc2)) (q (w 0x214c071882d0142 0xf4c42d80a710aa 0x13f46448c710002 0x213c324847c803b) (w 0x1ffc3168049105a 0x216c3f6886d0ea2 0x2ae424240498002 0x163429140a78832)))) (q (q (q (w 0x1a4c34a87490566 0x1314006884f014e 0x18bc695813f0982 0x21b41dd87510ffe) (w 0x17cc000885b0fda 0x29e27e843b10be 0x2152093c34b10a5 0x1eac3f08049014e)) (q (w 0x19c433f858708e6 0x217c6448c7110b6 0x12627e801d0876 0x1ffc250812514f1) (w 0x1b442ba84730fc2 0x124394872f10da 0x13f400e885f0876 0x766448c7110b6))) (q (q (w 0x2b5a024c5c910a5 0x139c4298691061e 0x63c42940a78e0a 0x21b400e8865014e) (w 0x29e3488852803b 0x7429981e91059 0x741028852803b 0xecc178829c824b)) (q (w 0x2efc13a83191b52 0xd5c359413f85ea 0x213c0bcc85317a2 0x1b2a0c6c01d0002) (w 0x214c5e688550166 0x215c00e8001031a 0x75600e84c8831b 0x40ea813f014d)))))) (q (q (q (q (q (w 0x760c68125003a 0x1804057875103dd 0x16c4324802b0962 0x2452015c2eb0546) (w 0x219442a84e7031e 0x1bec429886d011e 0x1ab2053c6f70df2 0x25c4338889d0402)) (q (w 0xf4c4298a55031e 0x29c00e80010806 0x1c743528166824b 0x1ffa09fc40302d6) (w 0x63c2b7833f0876 0x118c42b87150e56 0x454092813f10a6 0x21b4053801d0002))) (q (q (w 0x214c0c5838c824b 0x494053801d0002 0x49400e818a827f 0x13ba0b5c853014e) (w 0x150c2e1418b8a6e 0x36424b87e4831b 0x4196885301d6 0x2f34429418f8992)) (q (w 0x63c42b80b310aa 0x4940b58001109e 0x584161802a824b 0x11ac19684c9024a) (w 0x29c00e813f02d6 0x33cc21b401d8002 0x2324427859d0e92 0x74434832d05f2)))) (q (q (q (w 0xae00083bb0ea2 0xeec2e5812708c9 0x59a053c02b0002 0xeec5738d0b19e6) (w 0x8c09e41258e0e 0xd2c1cb852110be 0x11941fe84b31676 0x1d4400e886912ee)) (q (w 0x218c2a1802b0776 0x1be40008b470b0a 0x8e053858310ca 0x15944bd822f05c9) (w 0x326c3738b4b0ce2 0x7443481250046 0x218c26785830e0e 0x45a380a70b0a))) (q (q (w 0x12d46868c908047 0x29e38383bb06a2 0xac0538023109d 0x2b8417240238002) (w 0x175c08a879f0a22 0x215437d8c1119e6 0x7443486370046 0x15942c880108057)) (q (w 0x1d441cc82c1131e 0xac01188550002 0x37402383388023 0x1e7c03f82190d26) (w 0xc0c0158011128a 0x215437d80010ea2 0x77c35440118046 0x33cc0dd897706c2))))) (q (q (q (q (w 0x2604573808307fa 0x1d4400e8869076a 0xae11c80230002 0x984429832307f9) (w 0x2d2c39d812f0b6e 0x218c2678543169a 0x44374871b0e32 0x43a8802b10ae)) (q (w 0x167421b87488023 0xbf44648cf311f2 0x744348011065a 0x932008c0010ea2) (w 0xa3c4328d2b075a 0x25dc34984370872 0x7443485cb0e92 0x13da015c0010ea2))) (q (q (w 0xeb426989ed0bf6 0x34ac1bd40478ea2 0x284296850d008e 0x16342c2858310ca) (w 0x1bec03e882d0056 0x213c17c802310aa 0x2c82015c0010022 0x282023c43506ba)) (q (w 0xcdc077804707e6 0x23e442b89770606 0xac1cc83b5077a 0x215437d8011109e) (w 0x241a008c0010046 0x14e401f89bf0dce 0x1c1427385190a3e 0x1b340e381788047)))) (q (q (q (w 0x143c42f8b310bb2 0x21a4000885b0a72 0x1bec19a820f003a 0x11e3268d8e8057) (w 0x189424e880d10c5 0x20b203ec00105f2 0xfc4dd853b0056 0x169c3a0804700fa)) (q (w 0x1bec19a820f0046 0x215c04d88550606 0xe641da88f90776 0x417c87050ea2) (w 0xae39a88528047 0x422288571542 0x11e382801d10d2 0xae00087510055))) (q (q (w 0x215410e821b0ab9 0xac0e388531766 0x21a42ec800110b6 0x26404d820f003a) (w 0x11c34986a10c1a 0xfc4dd853b105a 0x3bc01185a910be 0x1bdc00087510e0a)) (q (w 0x7443485d90c52 0x119c031809880ff 0x14e421284cb1462 0x189424e40a18c9a) (w 0x218c050807f086e 0x2c0c17c85a70b52 0x1d4438280ef0046 0x182421b407f8002))))))) (q (q (q (q (q (q (w 0x1fc3a485190a3e 0x43a880ef0046 0xaa011c70509ce 0x1c7442b802b9542) (w 0x400e8869125a 0x215c5e0885480ff 0x41cc83b50776 0x7401588688143)) (q (w 0x12602480008057 0xaec03a82530545 0x12417a80ed0aca 0x2094431802b10ae) (w 0x11c03f87370b4e 0x1d4437b80a11606 0x8c00082f90e0a 0x215437d80a08057))) (q (q (w 0x1f424e8229028e 0x1d4421b862519f6 0x8c00082f90e0a 0x11e3828cae8047) (w 0x12a2011c02b0045 0x15941968a6317a2 0xb8c51588528057 0x1594015861f0576)) (q (w 0x21a40598cf310aa 0x218c011884f003a 0x1d443828b03008e 0x1c7442b86eb0002) (w 0x38c52f882c8057 0x10dc278885f10a6 0x8c42786e70056 0x214c17388548057)))) (q (q (q (w 0x1a4c37b89b10c1a 0x1d445a987450bb2 0x213c31b87050002 0x11e00e88690046) (w 0x240f0804b0081 0x20b4137885501ea 0x215c077885301c6 0x11c375871d0056)) (q (w 0x44000885b0fda 0x21a4011884f0c6e 0x2a84280402b803a 0x74434871910c6) (w 0x263c21b8cfb11f2 0x213c1da88570606 0xe641dd88550046 0x10600087510056))) (q (q (w 0x23e42688d0f0d89 0x263c21b83bf1192 0x213c1da88570606 0xe641dd88550046) (w 0x11e00087510056 0x143c00e858b0859 0x241c0238863104e 0x193c1078cfb0082)) (q (w 0x263c19a80ef086e 0x215437d83030142 0xe641da83bb10ae 0x1c14011884f0056) (w 0x44000875109ce 0xd5c004884e8047 0x2f443a786b3105a 0x44550800110a6))))) (q (q (q (q (w 0x2154015c01d10d2 0x1d4438d89f70083 0x2d1c02040478002 0x106000804710c6) (w 0x1d240bd803110a5 0x1d440208857076a 0x10600880230002 0x21545e8834b0d65)) (q (w 0x21a4000802b1542 0x1d22015c853003a 0xed438e8031039a 0x11e4429802b10ae) (w 0x4400087510082 0x2cd41da89ce8023 0xac42a885714aa 0x43a883d31766))) (q (q (w 0x1be42ec860d041e 0x18a4349802310ca 0x744348011086e 0xbca000c86d10a6) (w 0x21c2008c46b12ee 0x761e9835d138e 0x1e07180071099 0x612011c1b50001)) (q (w 0x38c015c3630dea 0x36c0004031870e 0x11e27680008083 0x262003c0071181) (w 0x176451d4049856e 0x292c003407d8bae 0x29dc0c381a080ff 0x2b8a050c7d907b2)))) (q (q (q (w 0xf5c165800709a6 0x29e31a887d0c52 0xe6c0038ae710e9 0x21cc05380db8732) (w 0x15f45c040a78c52 0x140c02a881e81db 0x18a4053861d000e 0x29e1b388e280ab)) (q (w 0x23e41ff86af0189 0x170a062c40309b2 0x23243c141159602 0x49e0748000824b) (w 0x14b409ec0e3105d 0x108c20d82c4827f 0x26c115810a828f 0xe7442383430682))) (q (q (w 0xf641ee8399073e 0x64412888730e1a 0xc8c1908185105e 0x1fc409f888301c6) (w 0xf4c0938145072a 0x2ab4093413f86ce 0x64414389b482cf 0xd9c1e98145072a)) (q (w 0x49c1cf839d027e 0x4f209fc13d0fe2 0x4fe093813f14ee 0x5b40b48c831105) (w 0xb3c00384b7130a 0xfc1ee83d905ae 0x14d451b87f10dee 0x1a0b5c19110fa)))))) (q (q (q (q (q (w 0x21d451b816b02e2 0x49c09e816b8656 0x4f609f8875070e 0x1f1438185790301) (w 0xb5c1d180db18de 0x28dc0c883dd0142 0x21cc37d80e3105e 0x49c3f88879027a)) (q (w 0x36e09f8875070e 0xf7463783710f89 0x2e0209ec0a10746 0x21c25f8a3d0a86) (w 0x118c211841b1546 0x5c63138055110e 0x5e61cc8911000d 0x221c33d84a5156d))) (q (q (w 0x220c474852d01e6 0x6440b88a7702f2 0x1fc443c882f146e 0x4fc43a8387024e) (w 0x23f42fb40db81b6 0x1ca42bc81e50da2 0x322433d8a1b156e 0x38c06d417198de)) (q (w 0x151451b882e81b7 0x5ac4394179875a 0x21e451b8191027a 0x920b5c1790fe2) (w 0x29fc3d282cf0cfe 0x14ec0cb85771106 0x14840b5882f086a 0x4fc43a838701b6)))) (q (q (q (w 0x9609387f110f2 0x21d206dcaad0869 0x21dc1c0813f955a 0x1c8a0b5c127004a) (w 0x14dc1d6843b0ffe 0x253c053861d0616 0x36c1a5816b0a6e 0x21dc1c6838110ea)) (q (w 0x2d320bcc127004a 0x314087859d09ea 0xeec29b89770ef2 0x1c1c1a5830b144a) (w 0x172c2db8b368303 0x1c1a5818105d2 0xe0443a80db02f2 0x9443b816b024e))) (q (q (w 0x1c3168b7a82f3 0x1be44718339041e 0x220c07c88750606 0x11ac0bc88730303) (w 0x5ac29b83ad10fa 0xe3409380db105e 0x9443b838110ea 0x5ae2188bf281b7)) (q (w 0xa3c4838885147d 0x2120bcc5830a2a 0x60c25d80f30bb2 0x1cb42b785791676) (w 0x29a042c52d0cf6 0x21dc3a8817911d2 0x21d41c68127155a 0x9443b80db0702))))) (q (q (q (q (w 0x83c07781b682f3 0xd2c1858bb3144a 0x2614441818110e6 0xe34093803f1556) (w 0x21dc1c088750e2a 0x24d20c0c87d004a 0xec21d8cfb064e 0x21dc3a887ff011e)) (q (w 0x29c21b8179004a 0xe0443a838d0302 0x5e401288770ea2 0x31458585bc814f) (w 0x2aac43b87511392 0x49c053882f0efe 0x21dc1c088750e2a 0x9600380db004a))) (q (q (w 0x20bc053ca37024d 0x2ab42e48874818b 0x163449640db824e 0xed46b2800118c6) (w 0x5e641785330e3a 0x36c0bc816710e9 0x21d206dc0c510ee 0x149c00041679b76)) (q (w 0x36c382888301d2 0x31443b834b10e6 0x22a2062c007105e 0x7e40cf40db8152) (w 0x743c140e985be 0x18a4318888682f3 0xc0431f843a8303 0x10d42da418f9312)))) (q (q (q (w 0x41e08388bc836b 0x20420dbc2730cdd 0x2a0e3c00f021e 0xd520e6c1df12ee) (w 0x27d40fa8a290c26 0x198421681130f16 0x18fc27385210dd6 0x291a0eac111007e)) (q (w 0x160c00341dd8a86 0x4440f7c9ad03d3 0x12642a441f98a66 0x14cc2a1800709f6) (w 0x26b4273852103f2 0x7544ba41f98222 0x62c1fb859b157e 0x29bc01787c707da))) (q (q (w 0x10b43c584fb14a6 0x7e427385330a42 0xbe08889ad0e1a 0x4444d685330a29) (w 0x348401f85108317 0x14cc0178007130a 0xbe0fc8111135a 0x2afc38c833f0225)) (q (w 0xe9c01f89b7054e 0x139c2998583130a 0x44401781f9135a 0x62c003402f800e) (w 0xbc0fc857d157e 0x29840cf402f8a66 0x20c5c5df05d6 0x160400040e781ce))))))))) (q (q (q (q (q (q (q (q (w 0x7e61898dac83ab 0x22aa100c0e31091 0x50411841f983f2 0x15b423041418572) (w 0x8a626b8d188437 0x1d8a115c6750cb9 0x2126c7bb05a2 0xbac0cf425599ea)) (q (w 0x11ac489419f871a 0x99e3758a9684c3 0x103c2e786ed03b9 0x134c3238d3b147a) (w 0x77620d83ad0846 0x47a136c503000d 0x9e419e42438486 0x9c6260876a84df))) (q (q (w 0xd0a139c47b0b9d 0xd2c18583730246 0x33c4638824c8247 0x16542cb876c849b) (w 0x9e62be876c84ef 0xa3637684f30c09 0x1db2147c585000d 0x30dc126429b8a86)) (q (w 0x9dc103424d994e 0x3e42e342a58222 0x16b461642a78a5a 0xba158c6e30b42) (w 0x1ba44f7402f8a6a 0xb61a9802c8567 0x9a215bc4c90705 0xc3412442698702)))) (q (q (q (w 0x9e00180268493 0x374215cc41113e9 0xbbc34d42bb85f6 0x5ce49d8172857f) (w 0x5ba160c64915e9 0x1c0407d416f8702 0xb0e17c8b6281f7 0x1da094c34d0251)) (q (w 0x7dc0cf40778632 0x9be38f826e833f 0xcba0e4c3090391 0x151c20b42c58d9e) (w 0xb7e047852485bb 0x23f202ac63700a9 0x1bf424242e3880a 0x8ae38b822a85cb))) (q (q (w 0x29e2173c3031529 0x1be407242f18dfa 0x14e16b805281cb 0x5aa179c40b0ec9) (w 0x11ec254416b8dfa 0xc06380848685f7 0x255a153c701054d 0x1c4c33643058c66)) (q (w 0xa4e31d82928613 0x26ca12fc62b04bd 0x1c74003431f8a72 0xc9638380068643) (w 0x1a197c705000d 0x1c6c003433d8e32 0xd3e32080068693 0x1a1aac731000d))))) (q (q (q (q (w 0x1d44003435b8e66 0xda61e2800686cf 0x1a1b7c739000d 0x1cf400343718e82) (w 0xe0e21b800686f7 0x1a1c8c699000d 0x1cec00343938d42 0xea639f8006874f)) (q (w 0x1a1d5c3bb000d 0x16a400343b1876a 0xede2d38006876b 0x1a1dcc3cd000d) (w 0xef400343bb8796 0xefe1df8006877b 0x1a1e2c3c9000d 0x167400343c7878e))) (q (q (w 0xf2e3a480068793 0x1a1e6c745000d 0x1d0c00343cf8e8e 0x1e3a6800687cb) (w 0x209cc1390001 0x4ec0004137826e 0xfb62c480008277 0x206ac0d50001)) (q (w 0xe3c00040d781ae 0xe161c28000871f 0x20d6c1ad0001 0x55400041b18362) (w 0x54e0a9800082ab 0x2039c0730001 0x15fc00041a38346 0x100e2a0800087e7)))) (q (q (q (w 0x20d9c1b30001 0x55c00041a5834a 0x50e0a281428003 0x1ea03cc14500f1) (w 0x5141cb407b828a 0x6fe0a281be82af 0xe520e0c1450381 0x187c1c14145828a)) (q (w 0x258c5548424872b 0x19342df8175051e 0x2621cbc4d31676 0x176417844178726) (w 0x1b2220cc6930706 0xeb42d686c5072a 0x106e1c983cc872b 0x371a213c5910ed5))) (q (q (w 0xfcc2e1442d92c6 0x7a421d44378366 0x24432183e50bd6 0x115e1b48968888b) (w 0x115a22cc6930795 0xda400344578716 0x14ac55a40078642 0x1dc09d837c88c3)) (q (w 0xf32232c38b04ea 0x14ac225446786d2 0x39c208446d8862 0x11d630b8ade88e7) (w 0x1cc00044798706 0x18f407488f28003 0xdf42b385c3015e 0x7a418f8942815f)))))) (q (q (q (q (q (w 0x3a62738537065e 0x10c410783831661 0x14443b8c770666 0x14b407c88f50876) (w 0x185c6c7431f91f6 0xd740d6840086fb 0xff4522836088f7 0x5fc0bb447d87f2)) (q (w 0x2e0c532806e82ef 0x103c21e406f9242 0x1b9c1a4833d02ff 0xeac1e7440f869e) (w 0xc941f2447f864a 0xd2419e8ce08903 0x121e3b68b5c890b 0x1202246c3930795))) (q (q (w 0xd3c0bf448184da 0x5fe136840f00fe 0x1934269846b1389 0xefc1de80988933) (w 0x8c1c78400893f 0x37c02f849e894b 0xd441a405f8592 0xd643c140df8efe)) (q (w 0x12a61a783cc894f 0x11ac2d1848d12ed 0x119e1928466891b 0x93e0f4832f049d) (w 0xf9201cc0390ba9 0x2afa258c1e9065e 0x2afa268c349067a 0xef424644d58afa)))) (q (q (q (w 0x21e40b844d792ee 0xf2446444db910e 0x492276c3cb09cb 0x1b12277c353005a) (w 0x13c64cd801506e2 0x612279c1ed1aed 0x29b409344f593ca 0x13f6343818489ef)) (q (w 0xdda281c48b05c5 0x11ac1ff41df83be 0xd9c1e6450b8756 0xd9c1ff450f8706) (w 0x29dc073451185fa 0x145e1c183cc8a2b 0x22f41c187f705e1 0x1f141368207079a))) (q (q (w 0x31bc4da80f30936 0x22cc45c80e70322 0x1b9437783ad0a6e 0x5c3fc88af0dd6) (w 0x14545c4839d0732 0x1e2c4b884950ce2 0x22ac38a872b0ade 0x39a00bc6f1009e)) (q (w 0x5e4558017155a 0x211a103ca3701cd 0xf2401a80990136 0xf3c34983930706) (w 0x6441ee826d079a 0xe643fc86eb0dca 0xe845dc83d301b6 0x145418988a9040e))))) (q (q (q (q (w 0x202a00bc0e7002e 0x56a103c31b0632 0x338c454439d915e 0x81e10388ab073a) (w 0x56c46a4017802e 0xc3c0c24495922e 0xe441e64017802e 0x147e0f483ce8a2b)) (q (w 0x1d7a291c3c90009 0x3e412382931b2a 0x3d602880f101ea 0x91e32384230ca9) (w 0x10bc34984390705 0x9b40f4824f0796 0xc841c384fc8527 0x127c207850e89fb))) (q (q (w 0xf32292c34f0706 0x52293c3ab064a 0x20ca295c1bb08d6 0x7a421a88b9151e) (w 0x22a42e185bd0606 0xec41d584d91156 0xf3229ac399093e 0xd3c16f853b881e)) (q (w 0x189c26f862f0706 0x3e428642df9166 0x2a922a0c8a91066 0x6ec21a85bd0242) (w 0x149c1a784310a82 0x14a46f0858d079a 0x15161e581e91172 0x10c430f83510a81)))) (q (q (q (w 0xd822a4c5290882 0x202c2a481c70c4a 0xff40ab80d701ce 0x159421a85b7050a) (w 0x133c362812f0d12 0x1ba4190833d16be 0x22e4147858d0a8a 0xf2446481e91bc2)) (q (w 0x15945af41c78796 0x19c408382858b22 0x193426986170d8a 0xa3c0e388b303ba) (w 0x41e1e583c91192 0x2d7c459833d0a89 0x41c363849d09a6 0xf2c14783c91192))) (q (q (w 0x71e2808098820f 0x15161c5813706f1 0x77e19083c703bd 0x151619083c50a89) (w 0xf3467083c5038d 0xe0c1a7862300fe 0x6120e3c26d0642 0x30ac079875d0386)) (q (w 0xb4416c839f0ad6 0x208429689b514ee 0x70e0c88887122e 0x7a45eb89951255) (w 0x221c501856f09ee 0x28dc0e189470a6e 0x71a0e1c0e31092 0xf041bb83251372))))))) (q (q (q (q (q (q (w 0x19c40fd41c78e1e 0x29dc1cc81c70e52 0x28dc18589b50596 0x9241c380e31092) (w 0x70e09381c311d6 0x70c24a803111d5 0xe6427e403187a6 0x6440e3c3d90387)) (q (w 0x5f21e0c0e31092 0x13cc34b829505fe 0xd3413281850442 0x45a14ac1f70616) (w 0x10c192834501de 0x8840c8829104b2 0xd3407181851092 0xf0447584950616))) (q (q (w 0xc6093803103ee 0xd0208bc6690681 0xb5c3b142598776 0xaac1cf86770cfe) (w 0x260c4b88c7107ba 0xda41a14291833a 0x28dc42442ff864a 0x23521e0c12701c6)) (q (w 0x245c4108325027a 0x119a24ac8490322 0x2f5c46a88eb0722 0x1214395813d0e2a) (w 0x245c41088490322 0x33842b78031024e 0x38c1e0857d0a86 0x38c4da88488783)))) (q (q (q (w 0xc4093888705a6 0x4a457d85c485a7 0x614229845508a2 0x3a412781e9160e) (w 0xbc2968533128e 0x38c42483c10a42 0x2a6428c412985a6 0xf0619784e70322)) (q (w 0x21241e08a370a6d 0x4a6094812701c6 0x49c0948a3703d1 0x9fa094c0e31092) (w 0xf0637983cd0722 0x125409e824511a9 0xc448b8821146e 0x49c07188490322))) (q (q (w 0x3112018c12905a6 0xc3c3f14129837a 0xb4e06c832901d6 0xefc0de88c90801) (w 0x20c01888ff093e 0x1f8a041c03111fe 0xb4c10181f101b2 0x80e0d8809883e3)) (q (w 0xb4e1d583250245 0x31c419b867f02c5 0x1c541818aad12e2 0x245c1cc83b111d6) (w 0x58e37d803111fe 0xca655681a31191 0xc8443d80490765 0x2dc19488eb061a))))) (q (q (q (q (w 0x23540b183f907f6 0x20c01888ff05a6 0x2ab41c7404983e2 0x23fc024838111d6) (w 0x139447f40838062 0x25dc0c640b78062 0x121416381f1899e 0xeac1b9847f0796)) (q (w 0xca6192803111fe 0x33c2db85a314a5 0x2dc087850b001e 0x44419481e90792) (w 0x23fc1d583430106 0x2354192830b0062 0x1a8c23b8ce0816f 0x23fc24c82c30cbe))) (q (q (w 0x163422c40cf8062 0xe642868c4d0653 0x3e454784310767 0x362401f824f128e) (w 0xc0c37d892b005e 0x127c25a445191d6 0x7b4031825b058e 0x126432680cf142e)) (q (w 0x1241c0838d08a2 0x23fc17c80b70106 0x136429240cf8062 0x7b61c186c7093a) (w 0x23fc17c80cf0c4a 0x33e44380830062 0x23aa12dc6fb1651 0x177449542c792e2)))) (q (q (q (w 0x114e4a380f90a5a 0xc0c19c821908f1 0x114c4a380f911d6 0x232454544538df6) (w 0x14f404089ff006a 0x133c08a445589a6 0xf2c24283e307c2 0x11441c181e90962)) (q (w 0xb1c338845308aa 0xe0404180b7019e 0x12601888ff0092 0x20e57b81370131) (w 0x124018836711fd 0xf34197817a8093 0x77a05bc3210796 0x8c1f840cf861a))) (q (q (w 0x16dc5294115826e 0x9ec1e683cb0dc6 0xd9c4bb848d0726 0xe04186832106ee) (w 0xe0a0bdc03111fe 0xfc21f0c693006a 0xf2c05b83c902f6 0xd9c190837907c2)) (q (w 0xc447f8381061a 0xfc62d286c482f7 0x11544a3445187fa 0x2812229c02f0a5a) (w 0x24845e144598a66 0x161c22c82cd042a 0x5ec44342158df6 0x1241a588d506ae)))))) (q (q (q (q (q (w 0x852166c03111fe 0x25c42ba8677176a 0x245c410872b18e2 0x8f210ac7150df6) (w 0x12c16a8bc301e2 0x2ed418187630b0e 0x3c4061423d94ca 0x2354181813109c6)) (q (w 0xc447f80490696 0x156c144872c8187 0xbcc02586dd0a9e 0x1bc10c80c30ebe) (w 0x245c4108a6703b2 0xd5c44383030e2a 0xd2c46a86fb176a 0x1be01888ff0092))) (q (q (w 0x1b74198855b06d9 0x86411f85e30236 0x2ed432283030422 0x7a41e540c394ca) (w 0x96c1f0894701e3 0xb54061411b8606 0x245c410823d00de 0x1bec1ab88870e2a)) (q (w 0xc447f834b11aa 0xb34163406f8092 0x11ac037811a8187 0x221c16688eb042a) (w 0x1241a588d506ae 0x19dc33f803111fe 0x30c33884530186 0xb34475821508d6)))) (q (q (q (w 0xd5c443834b11aa 0x1be01888ff0092 0x16442df859b0481 0x30e22a84e71336) (w 0xbc29684d3128e 0x221c1a588d50a42 0x23fc235804906ae 0x14f4061411b8062)) (q (w 0x221c1a588d509a6 0xc447f846b06ae 0x30c5b5892a8187 0x60c0248357110e) (w 0x251a061c03111fe 0x60c08d80c3150e 0xd2c46a846b07fa 0x1bc196838d0092))) (q (q (w 0x1bc004803111fe 0xd5c443834b11aa 0x1be01888ff0092 0xd5c44381630011) (w 0x23fc024834b11aa 0x1b12061c06f0062 0x136408dc5c31336 0x251c0f4813187c2)) (q (w 0x127c4758303151e 0x221c1a588d50762 0xf9c1f5839906ae 0xc447f806f07d2) (w 0xc02037c0c30092 0x3e419983ad0712 0x20425d89470a5a 0xdc58d846b09a6))))) (q (q (q (q (w 0x6041a588d5110e 0x23fc024835700de 0x35ec4b840378062 0x5ec24288eb0996) (w 0xd9c58d86270a1e 0x1bc0c0834f07c2 0xd2c46a8357110e 0x58c01888ff0092)) (q (w 0x235444380370012 0x23fc024834b06ae 0x492018c2010062 0xde1b383cb0792) (w 0x1aa024c3710b85 0x14fc2cf810305ba 0x1be27885bc80d7 0x11fa040c8c9196d))) (q (q (w 0xec41e740c3851e 0x58e34985268207 0x11920bdc3b10799 0xefc17041d98632) (w 0x846200820187f6 0x7b210ac3690bfd 0xbe431281ed88d6 0x10c45bf8c4c847b)) (q (w 0x5aa120c0f9151e 0xbfc1a080ef041e 0x5ae192831306d2 0x182082c10501d1) (w 0xe441e4828f084a 0xda423383cf0726 0x134c2a383250642 0xa261e482dc80c3)))) (q (q (q (w 0x2852163c3530f05 0x11a409281570202 0xe5c55e42cd86a6 0x344032899b05ab) (w 0xb764cd85be80cb 0xc5c23f81e9021d 0x8944f5834104ce 0xc19281ab12ee)) (q (w 0x43e1d5846b06a2 0x1492018c0311179 0xd9c30b837d093a 0xc841e3841a84cf) (w 0xb241e2809885e7 0x76409c880a8593 0xc840ec41398642 0xc06190846683b3))) (q (q (w 0x111218bc9711155 0x26218cc34f067a 0x13641e482b105e6 0x9b425985bd0b82) (w 0xd2426780128563 0x7a425884710b86 0x9b41c181cb045a 0x4e607381388397)) (q (w 0x151404c81b30002 0x6455838b03be 0x2dca116c4170ed5 0x3d407488a9064a) (w 0x13c31b8a5f01de 0x20cc0ac820f115e 0x20cc00b824b05b2 0x9b459d88b30062)))))))) (q (q (q (q (q (q (w 0x2e143bb40f5808e 0x76407488ab1172 0x2e6452f80a301de 0x76c0f180d701ce) (w 0x2cec45980f50062 0x13c457826d008e 0xfc41e540f59066 0xf644b883990ce2)) (q (w 0x2641c981df1156 0x60c0d281b30c16 0x20cc00b826d01ea 0x378456d834481eb) (w 0x564127820f1172 0x113c22685f5085e 0x76e192863700a2 0x134c0d281b30459))) (q (q (w 0x153c0ed88b31676 0x19e43b0887f0a9a 0x2e24454872b0ce2 0x56c38a8971170a) (w 0xe2c5ec8ca71156 0x22bc3fc801701ea 0xc40238833009e 0x2abc093836504da)) (q (w 0x13e0188b4901ba 0x13e027812710e1 0x109a07ac0930511 0x6961c883c90b42) (w 0xd3c4628399060d 0x6941f284810796 0x15f4243833d0722 0x11820d9c8390a86)))) (q (q (q (w 0x159424341db80a2 0x109c116c76b03c7 0x2cec2df8175051e 0x76c47a83ad09a6) (w 0x6cc41c88c507c2 0x30b426e85d483b7 0x205c0c184b30396 0x2e2c06c80eb16d6)) (q (w 0x4720e5c8f50616 0x13040c181d30a0a 0x72c2c685bf0b82 0x72e47a80510a5a) (w 0x182c1ca859103c5 0x8b20f1c3c9051e 0xf2c1a4833d0772 0x133c243422d8902))) (q (q (w 0x12041168349067a 0x23d40e581e30832 0x20e447d81db0366 0x72e01888ad13b2) (w 0x76e2138501090d 0xe0c212808708bd 0x6fc05881db0722 0x2cec2df8175051e)) (q (w 0x6cc0e583ad09a6 0x276431b88fb0d76 0x12c20d9c031009e 0x6fa125c33d0722) (w 0x15f40bb85c10172 0x221412584870692 0x7a407484e70a6e 0x17f45d087bc8173))))) (q (q (q (q (w 0x78433d8bff159a 0x201447a81cb00a2 0x23ec29681b30ae6 0x276441c804f0172) (w 0x12b20bbc0310c6e 0xe4424384250aca 0x6fc14780ad03b6 0x72e59d84d302ea)) (q (w 0x30440e583ad0b7d 0x60c0798c2b0fee 0x15cc0bb84d31676 0x6cc296856f0af2) (w 0x18dc40280b911f6 0xc402789d91072 0x45c1bf417784da 0xc94190830106d2))) (q (q (w 0x33f401a834e822f 0x61c1cc83a1079a 0x6ce6c083dd07ae 0xbcc5af85430369) (w 0xc841a7807f0c46 0x61c1d183d8836b 0x6d401a8cfd0513 0x22ac19081b305a2)) (q (w 0x2cf41f0839d0ff2 0x6ce31b8ca71b02 0x2e1450185790ec5 0x360445588af0ff2) (w 0x2d12183cca718de 0x150c2be84d50832 0xac61c880310562 0xc1e4558881060d)))) (q (q (q (w 0x6a404380610561 0x41418082f30706 0x10d40d988a9064a 0x13c1368031060e) (w 0x15e4404406182ee 0x23744008762820b 0x6ce5c287628353 0x29da030c0e300c1)) (q (w 0x22bc3fc87630742 0x36046378ca71066 0xe0a158c289020a 0xc041a086931596) (w 0xc9418383690626 0x9b405c8de11152 0xac631b83650562 0xf02183c3870055))) (q (q (w 0xe1c12483830d0e 0xc9419083690602 0xa3c14d81ca8663 0x76c147822c8537) (w 0xeec1dc809909b2 0x221413c85be83b7 0x8b61d684d30536 0x9e61a4833d0ed9)) (q (w 0x20ec41a815b106d 0xa241cd81a88537 0x230c1cf87628353 0xb440d487fd118e) (w 0xa6c0c88a7707ba 0x4146c08c6f194e 0x6a459e83068353 0x110a0d4c6370562)))))) (q (q (q (q (w 0x36044408b8518de 0x1fa41988105106e 0xa2618580311076 0xe7c3398c6f0ec5) (w 0x1c5408283d90e52 0x12cc28081be8537 0x9e41e481e30a86 0x5dc02783cd0796)) (q (w 0x8fc0af41e380c2 0x35d4306802f0ec6 0xe0c11685d91b0e 0x329c0f186930722) (w 0x4141ec839918de 0xf7416c82d1064a 0xac40d482890322 0x184018804f0c6e))) (q (q (w 0x76c0f1415f82ee 0xc940af86f70706 0x13c0bb80610352 0xc431b8b3d0062) (w 0x38c438406184da 0xe7c143415f80c2 0x14b44da8a770556 0x2e4198888310ea)) (q (w 0x9401581910fe2 0x57c417801710e2 0x9b40308877009e 0x1c3c1cc84a88057) (w 0x1ca41ec80530832 0x6441ee888309b6 0x21c4071882f0172 0x18443b804f00aa)))) (q (q (q (w 0x9b4018802b0cf6 0x13e1c186b68057 0x83c1e58dcd1661 0x89412c40538732) (w 0x11841cc831e80ab 0x3ac06c88170d0e 0x23ec46d87890642 0x14c12d40618882)) (q (w 0x3e40308303151e 0x23ec20c86f90a5a 0x205a029c4410876 0x3ac1928c3d01b2) (w 0x266c0e585be80c3 0x23d41d684d301a2 0x2e403088c500a6 0xc4071883904da))) (w 0x14e557802b115a 0x2d720afc28f079d 0x18941c18993093a 0x177869e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66497561708364654170177564),(1,106115154387097),(2,106114751733918),(3,1108016365116547255),(4,7120880091855264751641),(5,5192774760820905012537306947715116),(6,9445795941159391469737),(8,7121298999197102243884),(9,128657491853475),(10,9445732883617782431840),(11,12013019161),(13,97926238358055094761816089),(14,106115288473640),(15,9445602263284059414572),(16,436897547534540832),(17,106113677393948),(18,103915996905512),(19,8560190076241860485289),(21,125357211844704),(22,869295344537821337),(23,13422501913),(24,1867876),(25,17614238560733868625125095324390653958),(26,60480052191273),(27,8781519478279782998112),(28,1315888263552639023167664922419796340741029954),(29,15638241382),(30,554003234286264358),(31,13423403111),(32,12147957788),(34,13503494100144433283113),(35,14831845404),(36,77380070989909780396769376),(37,3837125451857222901777),(39,1153051258321158188),(41,1026926274599714860),(42,9076626847213796319401),(43,4706061302308096830037340319866924),(44,128105185615972),(45,100617394921625),(46,8449514110450958409861),(47,39715392371004997051804547367990141031),(48,64684615723365214268358720),(50,77379222354092553809952812),(51,756688309946753156),(52,900803498022609028),(53,42539657038796621971062824248206819424),(54,3800358068347996520473),(55,77379222385629847373480032),(57,79724055724060),(58,112709673787436),(59,9224353924940186279980),(60,918813498284212253),(61,918811848412078109),(62,891813342875525219),(63,1153058958257995872),(64,77378373745326614687981713),(65,619028357250304586020564369436),(66,23386267684905159118405587109073008879704146649094),(67,14362927207),(68,869294245227552870),(70,3837386673830488252424),(71,15369789542),(72,15772442726),(74,105009870544921),(75,56631627194404),(76,11678236816),(78,463904850170945558),(80,237704437217172637160743084038),(81,729663412841750553),(82,3579091737044815364113),(83,99512312406041),(84,105565196312621),(87,1569462526154338247355045895647081561647525715899738488876),(89,56628808704041),(91,9445804926916759871585),(92,9445701345222492684317),(93,1153052362330144913),(96,14647120164125271072791),(97,9445858986055609802848),(98,6826110551174266232872),(99,1058450378654703779),(100,9445723872017259429983),(101,117658147291287),(103,846779546430988332),(104,9445795925763610640428),(106,12147908636),(107,1204252),(109,105565331554349),(110,1253404),(111,458092827338789129646395359256),(114,490951190168395849),(115,1089564),(116,14429634656),(118,8634071634175180144680),(120,1153052360920514656),(121,396364598112100371),(122,1153032016197001312),(123,31435318265738588806365201),(125,423386749323370515),(127,32040076422541273087885342),(129,9445859000900963016891),(130,6778626077),(131,633897239317818462810216923232),(132,9076766467048917327968),(133,968374536876777616),(134,31133566426178101128306720),(135,869295344739164256),(137,12080840793),(138,633883637795520634160346300444),(139,77378152366382783250251821),(141,77380034105428831225774176),(144,7711626289117695385670),(145,77380329122719726585700533),(146,7121298997546761527392),(147,1482780),(148,77378373745326615426113632),(149,13423091849),(150,31435871735624143372337174),(151,130306625126605),(152,633892401991077882274725158953),(153,1003636990740810627375020448828161969449205766),(154,10404391531424638001170),(155,102815008776220),(156,842272096767016988),(157,120409073868828),(158,237704437217141106464920936454),(159,837761896177532957),(160,39549320097733549837842482221934747745),(161,981871590588432413),(162,864795044786577437),(163,1031434826525966380),(164,125905088069676),(166,53330676260890),(167,1576312102422495255),(169,14832328732),(170,14832607260),(171,851282596234371101),(172,328785315336847385),(173,36288246276151),(174,42540123653067608339101475412367958113),(175,9445859000900761665632),(176,125905424130092),(177,1153058956513828975),(179,56221249109936279166189593),(181,463045192032411257724006490185),(183,9445602264933528412329),(184,3837377670480799309853),(185,8707723493684836311084),(187,633891193877059139124176142400),(188,7121298993148379004968),(189,9445859000902036758715),(190,9076626847213796245663),(191,71939720388256304020111456),(192,125355600715879),(194,12148031553),(196,125907571646627),(197,38883833847283970555225795140625956908),(198,9445732879219534594144),(199,8781695124161802035302),(204,1031448572972048548),(207,7121258457454271889452),(208,1947274749683078203088410765361158),(209,106113677910044),(210,9445791434262100836396),(211,106114751668377),(213,106113677910112),(214,106113677860892),(215,4538362960727824130103),(216,106113677795356),(217,17614096549201299612057506469638176774),(218,77378152348351886965604396),(219,75566645439072129009442860),(220,3911160153072286081028),(221,106113677860960),(222,106113677795424),(223,7084274890716094791709),(224,5940563244048148340765),(225,842272640483188780),(226,468400752277348360),(227,842272640483033120),(228,3726508045506934284323),(229,5192849046290685442830034968870941),(230,348481215206562644354515578457495293394988),(231,160630891567235416268117632105043722780700),(232,5071211524843159262822410688315495),(233,360328107062009881),(234,14832853020),(236,102815276302364),(238,15369576544),(239,846779546229661740),(243,32040076413534073363382300),(244,14967038048),(245,55616823449457014810411052),(246,1044941228234031200),(247,1004412678267732057),(248,9445732877569461960800),(249,125905155678252),(251,99517145063468),(252,74357276821024790359212090),(253,8707705475438840651820),(256,77378373745326615963107372),(257,869290396399943708),(258,125906229436460),(259,98968060067905),(261,70730204146705235390537773),(262,842266049990410284),(264,9445602263833815285804),(266,1058449279075934252),(269,8560226109437798056039),(271,100615515463704),(273,92919941062758),(275,57181383196717),(276,9445795942808189149329),(277,4058765636908144353325),(278,5192876275228819856458493897048093),(279,100617059360870),(280,819750800968704165),(281,783718705347706983),(282,819750800968704103),(283,819750800901554279),(285,1062975419630952580),(286,106114214314080),(288,60814331000100549520647095573056733209),(289,3246847655897093898265),(290,74356833937021490886279233),(291,125907571744812),(292,116011027570732),(293,140753260699744),(294,250093206822035452231870971910),(295,14430027872),(296,292766415063416838),(298,8080529691580627828764),(301,391843407506751513),(303,160630891546965387274042839975910670090256),(304,869299194304798816),(306,846777347407683628),(307,1071967225186222182),(308,1031430430090764457),(310,2105440),(311,8781713157802972463148),(312,9445804952203580547116),(313,127558718603469),(314,102815814148140),(315,8744788135109963817004),(316,138002400739393),(318,4353900032388126728239),(319,1053967672365301863),(320,10200776728),(321,8634058123377506631851),(322,130306759098412),(325,36876074749801035976720409),(326,129757741736100),(327,14967070816),(328,29318886388638901539643398),(329,118210251497568),(330,8560113508450184994860),(331,54429986775078),(332,130304812621868),(333,2048686797701225874736557871726598),(334,8707709976289287110700),(335,8707655929794820931628),(336,325349159748891714737604202857996202606636),(337,8707709976288884260908),(338,69219342083116677621710873),(339,423386197419933721),(340,1062975417483051052),(343,9224480051020600803506),(345,116010759135401),(347,135805055344684),(348,990910677425340548),(349,1153051260469190801),(350,131403519107230),(351,1153047412648255532),(352,129207985676457),(353,1062960025931423840),(354,3837386676579804274711),(355,7121298996998213673056),(356,131404458844304),(358,42540285815782092136753660979352805405),(361,1153027620096893109),(362,633896937086467147990928785504),(365,2150158270165546994174843133607952),(366,9445800440911265136736),(367,1153031468521783401),(368,106114751643692),(369,3911115109379162546180),(370,4058747620859629346857),(371,531460494117494822),(373,106114751733804),(374,7121298999746523037792),(375,11879653420),(376,495452590436966473),(377,140753998667951),(378,106115557187628),(381,633896634891856185739468734508),(383,842274297670418582),(384,140753461797047),(386,255037713424214244062587461655),(388,486438791696310322),(395,12483723372),(396,9445791421614026178656),(398,619044377214654560521313239220),(400,2056379),(402,2023607),(404,140750239948895),(406,12953460780),(407,2023639),(409,34088551759894),(413,819752450236145767),(414,2056427),(415,9224362946982444843104),(419,12080922777),(420,2056411),(423,2023526),(426,17249034479),(429,17249034431),(435,2105537),(436,12819325111),(439,16846282943),(440,16040845503),(441,9076667383459068944550),(442,855787295844155546),(445,16577847487),(446,9445804932963335544934),(449,1957990),(450,106115557187612),(453,103916398542876),(454,106115557138476),(455,106115557138460),(456,1958123),(457,1958063),(462,98960409059383),(467,16846151871),(468,16577716415),(469,12953575607),(470,14564270176),(472,12953575611),(473,5192589043819970713899515895078934),(474,14967038111),(475,14967070935),(478,12953575599),(479,12953575583),(481,12080922652),(482,12819325087),(484,14966579296),(485,140753462083774),(486,1153058960071049406),(487,1153058960070918334),(488,7932955736791659724953),(490,1053962173263855724),(493,64684910866706863630016537),(496,16039469097),(498,1153058960071049438),(502,14832738332),(505,121510732496924),(507,1108003719121911904),(513,121509792972828),(518,108312768168068),(519,1130534363924627558),(520,14161297540),(521,98967389151286),(524,131398418227273),(526,1459221259950268420),(528,125909249663177),(531,9445804951657180807212),(534,9445804936813304160414),(537,179226167279687),(538,14563876960),(539,77379443796107671557111836),(540,60480052568134),(541,14362935495),(542,9076870068534930620518),(543,9076843043634604195911),(548,1053963822531248224),(552,5192886189328378943960538385088608),(555,5071211523936317306136199921238044),(557,128106460422247),(558,105784588280994404017373214),(561,1031434827733975136),(565,17248559200),(566,31435871731112847029248008),(567,1071982617677865062),(569,14161297436),(570,9445804952206466400352),(573,77378373745322217379667996),(574,5192774760820905012537308021637288),(575,1153058958460068023),(577,129203489095812),(579,1053962173263904920),(585,217710081089602),(587,8707705475438841454636),(588,1071967225186164832),(589,499935846481641501),(590,1153052362061488304),(591,12953575568),(592,463924643527991334),(593,12148031512),(594,77378373727310568118550556),(595,7121298995898702045280),(599,7084396502201631391808),(600,1153058959533989984),(601,9445723876418326364256),(602,7121298997547969658976),(603,19042721724462630468452358),(604,3800452665933491224649),(606,8449437547608025669768),(607,125908847091913),(611,1513254010118275088),(612,15906676780),(615,14027432032),(616,138002401132616),(617,14027399264),(619,121508988199008),(620,14026940512),(623,125357748813929),(630,9445804928566228820064),(631,7121298996997542584416),(634,846777897163497537),(638,855786745684828204),(640,1153052360249057324),(641,3911115112127941615620),(645,7121271975400449507424),(647,1126035159726407782),(648,869299194036486289),(649,67405547480326508163293320),(650,1153058960071024830),(651,1153058960070656102),(653,9076870068534930358374),(654,963858841145106578),(655,9445859000900493230176),(657,1004408831655354464),(658,1044947276689178726),(659,1153058959533809847),(661,8191327260608715497568),(664,436889297707253777),(666,77379369892028442907770976),(667,14564384864),(669,77380329325404800635355238),(670,119311441666144),(671,119311441272928),(672,450664581570102753222829203526),(673,14832738400),(674,842270997523824668),(688,8154447273364238590130),(689,31133492715769044853112836),(690,15906480172),(693,1783450743219552262),(702,14832853088),(711,19344621101943064459608070),(712,15906725932),(720,122610379268192),(721,122610378874976),(722,122609573568608),(725,1004422578033639521),(728,125907236102188),(731,122610110439520),(734,9445723876418527690848),(735,9445732885817342951520),(736,9445732885817342558304),(737,9445732885816805687392),(742,15369789593),(744,7121271974299863613484),(745,3800358072196287201305),(752,1031425481080111148),(757,9076870065234516426854),(760,100067035111527),(776,131403116462125),(778,1765436344710070278),(779,15638012006),(780,131404995551334),(782,16577388646),(783,1049464070926041191),(784,128108473950310),(786,15637749862),(799,16577650790),(801,16040943718),(808,8449478081654275063852),(819,9224480046622352777363),(821,8449514118697630974054),(830,9224227823600461365292),(832,32947139744651717296799788),(834,125907840032812),(835,9224227824150619906092),(837,125905423613996),(838,8449455552659478118444),(846,125907571605606),(847,125909249630372),(860,125907571097644),(861,468429892758118441),(862,7248552027),(869,125906228920364),(879,129757741859017),(890,846777897163448364),(897,109962437927015),(900,1769972933713297474),(901,1071984266945257574),(922,9445602264933125660716),(933,62870636635070971071570060),(941,9445795929614049419308),(942,14647012050793696116740),(944,32040076413534073833144348),(945,262470491963644309505084358662),(947,2393487760056462351299445629517828),(948,77378373740823016268103724),(949,9445804952206936621100),(950,1053962173263577153),(951,1067481769849749549),(952,3219725),(954,2089268948371163109881464744124441),(960,3219739),(961,7121298997547969486944),(962,9445795925764081000544),(963,74356059205296692592320662),(964,851279839670779948),(966,8744810653109174239272),(968,269898131830331637137984847878),(971,9445777926760680521824),(974,1126004366890418243),(978,7248551965),(984,3252551),(986,486445941139071012),(987,19345137664821423367127046),(990,262473817026188621641226010630),(1002,122060220735590),(1003,756693807639068712),(1004,35737819275309),(1015,15905595421),(1027,129757741351014),(1029,98966919331972),(1031,188186835645685363072913612806),(1035,864780198695960640),(1054,729666712316706840),(1059,14811038588914364519153670),(1087,29017208385589903601303558),(1088,35738087579677),(1092,262470491963644302907209203716),(1117,32039854998554296940249104),(1124,12953460894),(1126,2474746156930646931135429018665004),(1135,1053963821054165046),(1142,1062977070777794662),(1147,1463728159052103746),(1158,1112493574183149722),(1177,1031430429688012966),(1178,1044961022799724708),(1198,117657945514073),(1200,3468384250457521315862),(1201,11879653534),(1202,3579060208551909056537),(1206,1126024166086426726),(1207,17614096549201299612075528564729053190),(1208,884795),(1209,15089733908562725355524),(1211,106114550341728),(1213,486445391383207977),(1215,53330676531229),(1217,53330676531225),(1219,468429893160771620),(1220,9076870068531105128550),(1223,463904850171019305),(1225,1108014716520284262),(1227,436900846807285789),(1228,1810540),(1229,1941725),(1232,617041529609068566),(1236,129757741654118),(1238,117661167190105),(1242,35737349365785),(1248,77378632022263845526831241),(1249,48382739734553),(1253,1049448671051579432),(1256,1004417622379003936),(1260,12886155328),(1261,97318120980524),(1265,109961364119641),(1266,846777897163497635),(1276,9076626847213192241302),(1278,1062975417483559014),(1281,753723),(1284,531478637602889783),(1289,74356059178275094559613072),(1293,6778748973),(1294,1126035158921003170),(1295,974956),(1300,1062977070777671843),(1302,900819991233503286),(1303,753715),(1305,1126035159323680930),(1306,59380540940324),(1307,53330676260889),(1309,1017922379719188582),(1310,129208187396292),(1312,905332389907341457),(1313,1044961022799323269),(1314,106114550341785),(1326,486445941139406884),(1330,531457195314110505),(1331,3837138964855463813125),(1333,9076653869361651851427),(1337,436889298781052953),(1338,619034704184649047666267979927),(1339,35738288889881),(1343,53330676416541),(1344,1004359347591594057),(1345,35737148137504),(1350,463926292795432998),(1351,391847256133091353),(1352,125908511432763),(1357,99517076930588),(1358,7248511035),(1360,6778478637),(1362,135804451750084),(1363,1941596),(1365,8188076061),(1366,6510043165),(1367,12885426204),(1368,4095654615407145795630),(1373,684579032150540312),(1375,1053962173263970376),(1379,4990007617582793082266803685818393),(1380,1031440325292630162),(1382,396364597642289160),(1394,9445602264933595480097),(1398,14362787959),(1401,83018027180057),(1405,12215132311),(1406,1126015367845797990),(1408,1153052361323290800),(1414,7181475932),(1418,128658230165701),(1423,8449410519962276364451),(1425,58337459959424590292328581),(1426,529894555111643033903435030536),(1427,1112518865702125732),(1430,9445732885816604360800),(1432,1071965574308085862),(1437,1153042464376094816),(1440,3579064701703625629725),(1442,1053962173935091798),(1444,6778363945),(1447,9224480048271284691107),(1451,35738289020969),(1454,1053962173263904832),(1455,128657491853492),(1458,436897545118228497),(1461,40134926139417),(1462,1053962173263822902),(1464,117658348617879),(1470,125909316288644),(1471,201218077835327),(1472,1053962173263708200),(1473,819722210310119483),(1476,35738087579673),(1477,12886253632),(1479,48380659310599),(1485,4353827965996922036255),(1490,12215287927),(1491,53330676416537),(1492,8818295833249102749794),(1495,292758717542408217),(1498,531457195313979417),(1500,35737819144217),(1501,3837377657284981891077),(1503,1062975419295498403),(1512,106115556016156),(1513,31435318265738591692202009),(1516,35736879570961),(1531,436899747295649815),(1535,481942341511651369),(1541,7379512870086615040028),(1544,468429893160771625),(1557,396339309344661509),(1563,53330676473887),(1564,102266796204086),(1566,74356833937021490886369432),(1574,33249297426088779860983830),(1575,292187098568775836954656432198),(1576,8560081976655387877385),(1577,120960776331460),(1583,486445941139406916),(1584,31435871735624144043712520),(1585,436900846807261209),(1588,53330676359185),(1591,745501),(1592,794715),(1594,3247018800379179769864),(1595,3247018808627530489881),(1598,3800421132487614578713),(1604,876589),(1612,8560158544446459527332),(1615,4353900032388126613551),(1618,118210789040281),(1619,876645),(1620,1031427681110368419),(1621,436889298781077529),(1638,436897547735506969),(1642,3837386693623241170979),(1645,3579082729848782200849),(1647,574464631308560197744541761668),(1650,1053962173263577112),(1651,1112518865903722660),(1652,3800421132487614603289),(1656,6778789965),(1657,56631627194409),(1659,129208187396260),(1662,4095654591214802567174),(1664,3579064689608527888401),(1666,12214255644),(1668,1058449279075770522),(1672,396343707391172625),(1696,972888033719558289),(1697,8449428540408032542774),(1699,468429892825489444),(1700,4161200135),(1702,100065826226204),(1710,6678482553739794333720),(1712,9224227824150620053674),(1721,851263896349409304),(1724,59380608049219),(1728,35736879603729),(1734,8187912221),(1742,9113718514088335212744),(1757,391847256401567769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8425882c9079d 0x1afa0d4c1e9065e 0x76e4cd8b5d0722 0x14344b1843102ed) (w 0x5de2c683c9051e 0xccc218820f1661 0x5dc1e5839918ee 0x1bec47a843b0832)) (q (w 0x5de47d80f90a5a 0x76e2a1857d03b5 0x6fc03182d50575 0x76c59d85bf0792) (w 0x5dc1d6864d09a6 0x20e401580310172 0x9b455789d9118a 0x156192805482ef))) (q (q (w 0x51408b80cb05fd 0x22b4185834d095e 0x5dc4ec80530056 0x2abc4ec80b9155e) (w 0x77c04c405384da 0x1e1208bc38b0a8a 0x3420bbc4d305ba 0xaba0dfc22d0b22)) (q (w 0xe0c3128993093a 0x19203fc07f069e 0x8745584065886a 0x12846538c6f05e2) (w 0x176401f824f1172 0x22ac45981b5020a 0x22bc3fc825100ca 0x374018802b0472)))) (q (q (q (w 0xcac06d826d00a6 0x19601580e30826 0x9d403b857d015d 0xf640c280990306) (w 0xc8418680cf078a 0x20dc6b984fd0386 0x20cc12882ef04da 0x1943f4802b0472)) (q (w 0x61c4b7407780a6 0x2842b98711032a 0x1cbc0828729027a 0x49c33d87e91076) (w 0x14c195807701b6 0x2bf203bc0650062 0x2d422d801506b6 0x42c0f580630256))) (q (q (w 0x5f40f4824f0a6e 0x88453589f9187a 0xacc14a8055030a 0xc94419834d0616) (w 0x18e1a684f480ab 0x5141b48a6b0309 0x20cc1a6812700c6 0x1dc41a832500aa)) (q (w 0x156029802b00ca 0x11c093839d0001 0x31d445c4001802e 0x211c13680b9009a) (w 0x2e3c08882391166 0x2c92031c0010322 0x211c13680b9009a 0xe6c03181c311c2))))) (q (q (q (q (w 0x2ee41ee8b8f0742 0xbc000819114ee 0x72a031c1110472 0x9b40bb822d034a) (w 0x18c1d6800105de 0x79c11340018222 0x1c4c50d8c891af2 0x2a2031c67b0e52)) (q (w 0x14c0158001024e 0x1e74178807e80cb 0x33f438786d1120a 0x32243948399027a) (w 0xb5c53b8bb9171e 0x10ec1ee82cb059e 0x9b40c88017005e 0x266c1e485be80ef))) (q (q (w 0x9b41c18475085a 0x35e40b840a189a6 0x11041d680a10c52 0x19413680b900ee) (w 0xc401580010cf6 0x602980550222 0xda41c5813906f1 0x22a44b888ab0642)) (q (w 0xc0450188aa80cb 0x22e42188419039e 0x137c37b803f049e 0x9b4068804f1166) (w 0x22a403286710ce6 0xac09388af0226 0x15400b81110062 0x282032c0530002)))) (q (q (q (w 0x18c31484df075a 0x49c03280310056 0x126c1788a3a80c7 0xc041e688ab0dce) (w 0x22cc21d841900fa 0x6fc45c8325115e 0xe64155826d0172 0x4444548a7707ba)) (q (w 0x318402740658322 0xa6c338804d0156 0x232c461863512e2 0xaac5c788c711a2) (w 0x64401783dd14ee 0x1f61928244809b 0x1f40c881c70099 0x9b405c81bf0222))) (q (q (w 0x2e6a026c11100ca 0x1ca445c84b70da6 0x2e453b8aa1143e 0x26d416782d704da) (w 0x19ec08887f90226 0x4344934065809a 0x5b40b4807f0a12 0x1ca425b870f0da6)) (q (w 0xb3c16b8a77171e 0x10ec1ee89710596 0x19ec0c88017005e 0x1f4463407f84da) (w 0xeb4050862902e2 0x2e4032807f0882 0x14c000804d04da 0x15408880310056)))))) (q (q (q (q (q (w 0x13433d8a1f00c6 0x154018802b00c6 0xde2000c00100a6 0xc841d8830d022a) (w 0x40a015c38f08d6 0x33c008404d8642 0xff2008c38d0762 0x2bec2e0405392ee)) (q (w 0x15629b81e901d2 0xb32031c38d05a5 0x19623583ab064a 0x1fe1c083211ac1) (w 0x109c08d828f19c9 0x2d7a050c4d90a02 0x1404213811b051e 0x1ba057c3e109b2))) (q (q (w 0x6f405740cf89b2 0x11ac1df849f05c2 0x3460f48844815f 0xf2c2a181a50891) (w 0x40e23583e1020e 0xc40008637015e 0x11ac067849e815f 0x150c25940cf8376)) (q (w 0xf3459d8d9c820b 0x2e0419e81a50722 0x42358105051e 0x17041c880ec8217) (w 0x33c082810b0796 0x20bc0dd8435065a 0x2be000846b015e 0x11ac0dd83590421)))) (q (q (q (w 0x28424f40ed871a 0xcb423583fd077e 0x16442b28ce48143 0xef41e58451051e) (w 0xf8419680a112ee 0xe34076882f08d6 0xf32050c001015e 0x2be1a7833d0c86)) (q (w 0xefc4648435019d 0x154c099410b8002 0xdb407d8d4701fa 0x148452e8a65066e) (w 0x16340f4884500de 0xf8426c88c90236 0x1fa441b83030e2a 0x127c04d810b1076))) (q (q (w 0x11ac1cc83b1077e 0x78431b867b0df6 0x3f600080230062 0xe3c1fe83e109d9) (w 0x374011846b1066 0x3f6050800101fa 0x33e1df88c9019d 0x2ffc2fe85730f79)) (q (w 0x72435d883f01f6 0x2114290897b04ce 0x266c2c681e90b7a 0x232426c86c50236) (w 0x42c3f4883707c2 0xec41df849f037a 0x18dc33d800108d6 0x3f401880a103c2))))) (q (q (q (q (w 0x266c2d086c481f7 0xf241ac88c9020e 0x11ac1f083cb006e 0x3f601886370002) (w 0x23241fe832307fd 0x423583cb0792 0x3394374812e822b 0x28d41a780af0a1e)) (q (w 0x4542db85a50d8a 0xf2414788c91066 0x3ec07e83e10796 0x19ec000846b03c2) (w 0x2322050c0310142 0x941fd8401077e 0x20bc0dd887106b2 0x286000846b0142))) (q (q (w 0x22a2057c3ab1a09 0xcb416340fb8756 0x4561c888de81fb 0x3b407d80fd1151) (w 0x18c41940ed8002 0x3b441a800108d6 0xc543c340ed8142 0xb6080802d0466)) (q (w 0xe0c4598a8d1171 0xba410780f500d6 0x13bc0928511006e 0xd4c1fd83ff071e) (w 0x6ec050846b1a9a 0x1ae08580310002 0xdc1e486af0a55 0x10d41ac84a7024a)))) (q (q (q (w 0x38c03240379152 0x284085806b006e 0x7ba01bc00101da 0x14842de85c109a6) (w 0xf2c679838280cb 0x11ac1ff88c90792 0x25dc679822e80d7 0x20cc1a5837300d6)) (q (w 0x20bc41a83250756 0x2840008031006e 0x3e44b0403781da 0x16340f488e70a5a) (w 0x2eec5c1876680d7 0x1c545da8a650b1e 0x18dc6a4806b0606 0xf4c09886fb0732))) (q (q (w 0xefc17083b108d6 0x1ae24f81bd0136 0xdc4280842716d9 0x170a050c4d9051e) (w 0x1364050811b022a 0x127c17081bd00d6 0xc4000846b077e 0xff41c6836080d7)) (q (w 0x159400940a187fe 0xf8422882b9084e 0xb84147846b01d6 0x18dc081838d0792) (w 0x2842d285b70b46 0x11ac08883c905c2 0x109c2b28b6c81db 0x169407683930ed6))))))) (q (q (q (q (q (q (w 0xa3c17080a112ee 0x3b6088846b0792 0xe4c4bb832d0141 0x11ac03580ed0796) (w 0x1ae01881110002 0x41c19e8b010891 0x3b623583ab0a4e 0x2d7c45983ad0209)) (q (w 0x22e407683910832 0x18c0f4828f0c6e 0x3d623583c905c2 0x3d44bb839301d9) (w 0xc431b83c905c2 0x11ac01b806b00c6 0xe4c0f840ed8002 0xeac1e5806316be))) (q (q (w 0x1ac23f833d0692 0xdc076800108d6 0x14042138b8080d7 0x11ac24f837109b2) (w 0x1e32076c28f0792 0x16941c9876b084e 0xa3c1e4846b12ee 0x284031887081eb)) (q (w 0x44423580ed01ea 0x220a076c001065a 0x1b2430f8a8f0a7a 0x5408d899b0706) (w 0x6f426c83030b86 0xeac24f887510e6 0x423583990762 0x2841a58870802b)))) (q (q (q (w 0xf2c1c98977096a 0x1ac19680ed002a 0xdc088800108d6 0x56414b88ca80d7) (w 0x99c21d85eb041e 0x19ec4bd8c110bae 0xea41cc81e10c6e 0x23241d581e906e2)) (q (w 0x232408d40a1877e 0x2844bd84d90706 0x11ac1df849f037a 0x96c49340a18cf6) (w 0x1b9c2f5820f02b2 0xd3c13383cd0876 0x11ac1f0897b0f6a 0x2840f086370cf6))) (q (q (w 0x17ac107815881db 0xf3421d88cb0dce 0x25ec1a7838304ce 0xf240f488c901da) (w 0x2840f0867b08d6 0xe0a076c0310002 0x3b407ac3cb12f6 0x4050867b08d6)) (q (w 0x266c08340ed8062 0x13641a580fb8d8a 0x17ac1178099096a 0x143c30b86e70876) (w 0x23244bd81ed0706 0x19ec23583c903d2 0xc400080a10c6e 0xdc03580ed064a))))) (q (q (q (q (w 0x423580a101ea 0xc4035867b006e 0xe641d881668143 0x50a076c1e91106) (w 0xac186837901b2 0xa3c1e48871004a 0x7b207ac32101da 0x13ea07ec6270c52)) (q (w 0x9420a83fd0b6e 0x1b5c438856f0bee 0x1c54284872d09ba 0x3b407e80f510ea) (w 0x220c29680f91192 0x11ac2c683c903d2 0x52076c6fb0cf6 0x5600083bf1192))) (q (q (w 0x1224389871105c5 0x220c5c0872d0832 0xe4418681a90ac2 0x7942e1856f04c2) (w 0xff435785f7146a 0xe4c4bb8871004a 0xf2c1c185d90cf6 0x21d207ac46b01da)) (q (w 0x170c2b780f5153a 0x21c401283fd0d5e 0xe4c1c189770302 0x11ac07680150796) (w 0x56018867b0002 0x21cc438802505a5 0x11ac03580a1002a 0x50a00ac0370002)))) (q (q (q (w 0x7341bb83750636 0xde235832105ea 0xff2035c3930931 0x14d2050c023070a) (w 0xd5c26c86c51336 0x541df800508d6 0x41b8849f037a 0x6f4235853481db)) (q (w 0x142528047093e 0x11ac00a80ed077e 0x109c5af40f58002 0xefc1c684d90a02) (w 0x3b40948371051e 0x424f846b002a 0x30e454788e68203 0x1ea081c6d50e2a))) (q (q (w 0x143a580290956 0x8dc591883c80f7 0x2224135836a8217 0x3394244898703ca) (w 0x42c18786f30bde 0x335428384dd09c2 0xc0c2188d5d0612 0x20dc422883f0e2a)) (q (w 0x19ec41d87e9106a 0x40c394410b8bb2 0x148403d80d90216 0x136424c86c500de) (w 0x19ec0ab823d01fa 0x3b409480f50202 0xea41b883a715da 0x11ac2c681e9051e)))))) (q (q (q (q (q (w 0xeac1d883990062 0x541df8005077a 0x1be000849f037a 0xbec14e857d0505) (w 0x1ee4cd83df04a6 0x17442be85430639 0xe444cd86c900f6 0x46c2e1836f06f6)) (q (w 0xeac1d8846b09b2 0x541df8005077a 0x1bc000849f037a 0x13644cc85c280f7) (w 0x6f4037807b0cf6 0xc4000846b093e 0x1b940af803680df 0x73400583770356))) (q (q (w 0xde190846b05ea 0x22ca03dc2eb0ed1 0x142421886d3010a 0x7a445c80f90a82) (w 0x1fe437b846b0b1a 0x5da042c8331152 0x22e421888b3075a 0xf3c349832f0872)) (q (w 0x8f407e80850796 0x5bc1ae80370642 0x44c23582f90142 0xde235816f06ba) (w 0xf2c042c9ad0109 0x22c1c9806b0352 0xdc03d84b50f06 0x8f4235816f0142)))) (q (q (q (w 0x26b201bc2f901fa 0xb0c03dc03f049e 0x8f423580651336 0x106455f406586ba) (w 0x95c1508075168a 0x266c0d2876b0d92 0xbe423585bd1a82 0xa3c1e4823d010e)) (q (w 0x95c05e407589b2 0x2863b586c70532 0x22cc05ec4191171 0x2841d680ed8062) (w 0xc404c84d900ea 0x41ab82f908d6 0x10c42a040758792 0x1d403588b31172))) (q (q (w 0xd74235800b0b1a 0x411e86f706ae 0x134c4cd85c280eb 0x1d41e580ed0f0a) (w 0x417c846b06ae 0xc401b80650526 0xa3c14240658002 0xfbc1c983cb08a2)) (q (w 0xbe4235806512ee 0x8aa032c00106ae 0x153c3b081070d26 0x2824396856f0922) (w 0x22ac45485f70e2a 0x11ac1768157115e 0x176437b82f901fa 0x19ec1ab8037047a))))) (q (q (q (q (w 0xf2c0f48084806f 0x8c4bb839300d6 0xd5c1ae8065006e 0x3f411e806f08d6) (w 0xc4000801505f2 0x13ec37483cc806f 0x17642fb8415154a 0x169436286710062)) (q (w 0xe4c26b83cb0b6e 0x3f401b84b507fe 0x11ac01882f9047a 0xde03780150002) (w 0xd4408782f90a15 0x600a8001006e 0x184200ac32f0a3d 0x142a007c143001e))) (q (q (w 0xde235847f0a46 0x22aa032c9d91071 0x532035c8a9073a 0x33c4168876302ca) (w 0x31bc58683dd18d2 0x1be2bb819712fe 0xc445787f901ba 0x1d603288330002)) (q (w 0x1bc093408581c6 0x1d4042883b0fd2 0x1be03280010062 0x1bc41780e310e2) (w 0x1a1c13f838280df 0x1c1b482150de6 0x9242578363064a 0x1e242c68321061a)))) (q (q (q (w 0x1aec5568c6311b6 0x15dc31b8533115a 0x1bc0888001155e 0x23dc00d40078062) (w 0x17f42fc85750bb6 0x6e29986bd14ba 0x16ec586850318bd 0x39c05140758d7a)) (q (w 0x26c126408581ae 0x5c454806b022e 0x14cc0ce8b8f1692 0x144c3ea406b915e) (w 0x1db445984cd083e 0x4ec065804300a2 0x8540778379023a 0x45c22b82ff06d2))) (q (q (w 0x5c08883210716 0x2e240d9409b864a 0x2f646388ca719e2 0x22bc035809b1156) (w 0x2e3c5a4811106ca 0xc40938533033a 0x1ae03780070002 0x1c0358a370001)) (q (w 0x29c438400780de 0x4037800710ee 0x1ae321826e800f 0x97a037c34f0a2d) (w 0x8601084c5088e 0x8400d801900e9 0x125c08f86fb0ce2 0x99440b88c5041a)))))))) (q (q (q (q (q (q (q (w 0x236c3c480eb01b2 0x2ab46318ccd161a 0x23c409385770326 0x28ca00cc9db0a66) (w 0x49c55688db0642 0x18a41a783831312 0x19445680190c4e 0x6600380010062)) (q (w 0x37200dc21f1069 0x25c455d40218f4a 0xb6a032c0210f4a 0x31c4155809b82da) (w 0x29fc4bf899719b6 0x2862978577032e 0x194339867901ba 0x19e405082810472))) (q (q (w 0x19611c80650ce6 0x49a050c2e30bed 0x8601088330f4a 0x31c416d809f02a1) (w 0x25fc1558577186e 0x104a04fc19707ba 0x8e406e809f01c6 0x28e01086790ce6)) (q (w 0x27c41a82951065 0x28c41f864d0502 0x19401086730cf2 0x1c00080310472) (w 0x76404240218032 0x8e412888ab00cb 0x21204fc1270ff2 0x28dc31283831312)))) (q (q (q (w 0x34443b140a3864a 0x31c45c48c9f19e2 0x1944558ba7194e 0x28c2ec86290dee) (w 0x1fe4457809f1152 0xc451b8533024e 0x84000819d000e 0x16c06d40198032)) (q (w 0x1c00c80410043 0x22cc08680a28083 0x2a4419819d01b6 0x196051883280b7) (w 0x1c4c38885750141 0x25c394872f03ca 0x22a403285d90c52 0x19ec054805b0882))) (q (q (w 0xc45578041024e 0x1e00c80070002 0x4020c67b0f49 0x1e01880070032) (w 0x26200cc30f0819 0xc945228511005a 0xe4c016c3530756 0xefc040849e80b7)) (q (w 0x20617483fe80cb 0x1941fc81a707f5 0xf3c0ba820280cb 0xec41c282f307fa) (w 0xaf204fc3670642 0xf3c1fd83f902ea 0xc841d8838502f6 0x20c13d86108143))))) (q (q (q (q (w 0x24340d88377016e 0xe1404f83fd0dca 0x20e1b383b10642 0x22ac43880a385f2) (w 0x25c0208aa103c2 0x25e00380010062 0xfe420081b1093d 0xfea065c38f014f)) (q (w 0xbdc002849f0346 0x161c783570196 0x1061b380411536 0xd5c64c8ba902b9) (w 0x10400040cb85f2 0x33cc0188097000e 0xf442d540418062 0x5ea04bc6eb0692))) (q (q (w 0x68c10140ed8642 0x3f61d8850e81eb 0xc455088ab0642 0x406020834f000e) (w 0x10ec0fe86670905 0x2d44c9809104c6 0x1b1c3b78525081e 0xbe413386c1093a)) (q (w 0xd9c04483830c4a 0x1c1ab8041069e 0x25c443a40898202 0xd3c1b3838301da) (w 0x1c01880890cf6 0xb4c68240418082 0x2d240204089871e 0xbac23d40418062)))) (q (q (q (w 0xcb4133409197a2 0x198c0c540b58706 0x5cc05680b1033e 0x1cd420083b1093e) (w 0x7dc1758357071a 0x29c0d68200815b 0x29c175882e8163 0x2c61b38bd10162)) (q (w 0x1a080c6e501d9 0x6c408b4103803a 0xd9c04f800b0dca 0x20ca005c3b117a2) (w 0x1c058809f8206 0x2ab445540b18082 0x104081c367003e 0x27c4198001000e))) (q (q (w 0x25c1e5409f8162 0xb402d80930a4e 0xf3437281de80b7 0xd9c19683e108fa) (w 0xbd41d883210472 0x22a455688ab012f 0x104003835301ba 0x27e419809f0002)) (q (w 0x2f441b3832d014d 0x27c4198103014f 0x27e02080070002 0x29429884ff0865) (w 0x8745bf86150872 0x1b740608339066e 0x1c2402787dd0bb2 0x329c67886710f62)))))) (q (q (q (q (q (w 0x2ed463887290926 0x2c45587150606 0x21c41a88ba51152 0x44408988af0ff2) (w 0x2e053832d06ce 0x2d7c2dc856504e1 0xf2c1a4833d0b1a 0x6c404c83930a4e)) (q (w 0x2bc1fe81830346 0x2c11c800906c2 0x44c1b3832d014e 0x1040038bd10222) (w 0x2e000809f0062 0xf3c11b80571219 0xe4c2c6835116be 0x318c1fc85650b22))) (q (q (w 0xbd4343875b0d8e 0x22ac26083210762 0x193405a8aad0b76 0x64c2bb81110226) (w 0xbac000809f0016 0x13e00383670082 0xf3c1e5832f0179 0x22ac2c683210762)) (q (w 0x13c4598a0318c6 0x27c08881130062 0xd9c000800b0aee 0x22a2027c871000e) (w 0xc841b3800908fe 0x280c63188ab0b1a 0x44c0058577009e 0x1c000809f0222)))) (q (q (q (w 0x13e093800b8082 0x6a02bc715106d 0xd9c032401b8df6 0x27e1c6835900cb) (w 0x2dc1fc869301bd 0xd9c196806f00c6 0xc8433e838d07a6 0x27c50188370762)) (q (w 0x2c000804f0aee 0x312031c0070082 0x1be1b380a7000a 0x1ba04fc3570189) (w 0x2c03181110082 0x4fa037c001000e 0xcb405683f90762 0x44404f838d06ce))) (q (q (w 0x104005800100de 0xf3a003c063000e 0x2e1978349076e 0x1c40a580bf0269) (w 0x131c3e187710f02 0x4645fb80750cf2 0x280c6158a7316ca 0x33340c989970aee)) (q (w 0x1c02785330c6e 0xc4000804100c6 0xde409b88c88003 0x11c59d400787fa) (w 0x205a018c46b0046 0x22c03c4041830a 0xfb40ea8ce4809f 0x39c06b883c80c7))))) (q (q (q (q (w 0x1c609383c280df 0x21c203ac5f30001 0x426482a90d96 0x1a0c1db83d480f3) (w 0xdf41f2843b0ce2 0x103c21e82fd0176 0xe0c1b3852501da 0x23c01d8273069e)) (q (w 0xedc49a40a58002 0xbf41be82310876 0x146c21e83e50116 0xe0c1b38525081e) (w 0x23c01d8273069e 0x1634153408b8002 0x2be3658000815b 0x202c0358685090d))) (q (q (w 0x13ac27482a504ee 0x22ac1a783210de6 0x22a406d8017073a 0x4088808f115a) (w 0x2c613c896c80d7 0x23c31083830879 0x5fa05ac001069e 0xec13983831326)) (q (w 0x2ee000834f011e 0x21dc0ff8aa713f9 0x2f60008a370aee 0xcfc02a8355031d) (w 0x10ec06c84f9081a 0x290c0ff80b50c06 0x4231808f0c42 0x1fc40c8813c80ab)))) (q (q (q (w 0x2f402a887710e6 0x19c4564880680ab 0xc34379872f09d6 0x2ab455588db0e1e) (w 0x40478a370aee 0xe0c67b817e817b 0x4047803b04e6 0x5fc1368318817f)) (q (w 0x83c01d82730706 0x23d405f81d702b2 0xd3c05e8463011e 0x2bc02a8baf0002) (w 0x156052806b024e 0x1a7421d84290161 0x18840ff80b50c06 0x19aa035c001011e))) (q (q (w 0x25b4379843b09d6 0xe0c139840f087a 0x41a7808f0076 0x2be3458000814b) (w 0x434e81f3068d 0xd2419e8b5e8163 0x2f6057808a816b 0xd9c03280ed02ad)) (q (w 0xd7406e834f0706 0x146a05ec0bd0116 0xe0c0a482730282 0xd3c047803b0992) (w 0x36c05880af0002 0x22ac13681b4815f 0x22b406d80af02b6 0x15441988a9017a))))))) (q (q (q (q (q (q (w 0x337c11184a2815f 0x188452181ff06ae 0x7fc34e8001011e 0x154071808b0002) (w 0xc4400c408b815e 0x290c0ff806b0c06 0x66000808f0c42 0xc3410782e7106d)) (q (w 0xec1c180a50a36 0x20e441a801b069e 0x22c0718001011e 0x10fa00dc0af00aa) (w 0x10540ac844b041e 0x23b40eb80510c76 0x1ae426481491166 0xec0898833011e))) (q (q (w 0x13a40fc40558002 0x28f4338820b12e2 0x187421189a90d3a 0x401d808f04e6) (w 0xd9c1d5853a80d7 0x23c01d82730706 0x30a045c0010c3a 0x6a057c46b0692)) (q (w 0x15403c408b8116 0x1ac21d40558c3a 0x2d4237843d12da 0x23c01d82730706) (w 0x5c02a80010c3a 0xd1a02ac8ad1066 0x401d83830e16 0xee00d808b00aa)))) (q (q (q (w 0x202ac64b0001 0x7fc000406b8846 0x22e324800080f3 0x2058c4c90001) (w 0x17a400040bd8bce 0x3063038000817f 0x2061c6050001 0x10ac00040c58c02)) (q (w 0x37e214800081af 0x1072073c6890001 0x191c000410380ea 0x4360fa80008217) (w 0x2088c2090001 0x1a0c00041198c06 0x49603a89ca823f 0x2094c5e10001))) (q (q (w 0x2c9c000412f9486 0x4ce03a86808263 0x209ac4210001 0x32a4000405d80ba) (w 0x4e66738000826f 0x209dc6850001 0x12fc000413f9266 0x50e58a80008283)) (q (w 0x20a2cd430001 0x28a400041498d1a 0x5362d880008297 0x20a8cbbf0001) (w 0x12f40004159857e 0x59603a88cc82bf 0x20b3cb1f0001 0x23c00041698d3a))))) (q (q (q (q (w 0x5be34f8000811f 0x20b8c6df0001 0x118c00041738476 0x16603a805882eb) (w 0x20bbc2c10001 0x664000417b926a 0x5fe548800082fb 0x203ac0750371)) (q (w 0x2d3c00041818312 0x6263288000830b 0x20c5c1f30001 0x814000418f856e) (w 0x67e2e680008333 0x20b0c1610001 0x1e5c0004147828e 0x69613480008347))) (q (q (w 0x2006c00d0001 0x77400041a7851a 0x6ae12380008353 0x292000cb7d0001) (w 0x6c01d80a58616 0x3ac06c80408037 0x103c06686f28077 0x2ec21d861901d2)) (q (w 0x88c06f8411081a 0x18940978cdf0232 0x1060b4834f011e 0x1bcc00b80fd11e1) (w 0x243c31f84e70642 0x23c504896511ba 0x20ec2058409080e 0x23e00d88c70df6)))) (q (q (q (w 0x21e405dc63b17a5 0x5d403c8905005e 0x6411e88f0819b 0x21e4020823d06be) (w 0x5a4482802f0176 0x6c41d8405080e 0x3344574019811e 0x101441d808f0032)) (q (w 0x30a00cc01b080e 0xbc05d40418286 0x23e2028407120a 0x6400d80a5115d) (w 0x6407188ae8033 0x15f42e040198036 0x100c5af401b851e 0xe1412a40a587e6))) (q (q (w 0x1c2066c313075e 0x14cc03740df8302 0x164c15a87b680df 0x3e41538d01013a) (w 0x22e40598219006a 0x22a43fc883310e2 0x2cc455409d8032 0x3a600c88a910e2)) (q (w 0x54c0aa80131a12 0x2740a083ed03aa 0x37e06f83d300e2 0x18c0a983851a11) (w 0x1bc629817f106e 0x37c290853312ba 0x19c40b8406380d6 0x31c09a8b5e80df)))))) (q (q (q (q (q (w 0xc5c1d78385019a 0x18c03880bf00de 0xfd40034063824e 0xd9c1d88321000f) (w 0x1941b381010106 0xd9c0404065870a 0xeac1a98003005a 0x374031402d8032)) (q (w 0x51c23984fa80c7 0x1c603583ad008e 0x2b1a018c0630061 0x44c0c98063865e) (w 0x14e427385771066 0x1e40be40818062 0x64c2998062818f 0x18e29c84e70aee))) (q (q (w 0x18c251810d02dd 0xc407580d90002 0xed400740638102 0x3b403f83790016) (w 0xe041d88321009a 0x86a005c32f061a 0x22a426080f91342 0x1ac0c98ccd1172)) (q (w 0x3e4ae88330032 0x202c0e080931425 0xd9c520805d07fe 0xd440c0806b05f2) (w 0x6404383ab064a 0x1540188063001e 0x1764ae809c801f 0x1634190836708fd)))) (q (q (q (w 0x1744198c631156 0x3c1e9895d155a 0x2872007c0630062 0x31c37086e70dde) (w 0x19a02ec00f0302 0x19c411480c10222 0x42c1b3821b0f4a 0x16ec260801900d6)) (q (w 0xc40c9895d0aee 0xde41b380b680cf 0xd419083b10d26 0xe04186882f106a) (w 0x128a03fc019106e 0xe0403f834b026e 0x15dc0338a03106e 0x184405b40678062))) (q (q (w 0xc841d8837706f2 0x19a03fc30d0702 0x3e02e800f00c6 0x67c2bb806f0e5d) (w 0x3e0d4800f0062 0xc60878351006d 0x1cc2f8806904b9 0x58415180d7053a)) (q (w 0x3c5e880b1029a 0x31201bc01905f2 0xb9202ec0bf0316 0x18e00c84b90dae) (w 0x19e260800d10e1 0x29c1b0808b006d 0x240588066806f 0x20cc4548ccd06ce))))) (q (q (q (q (w 0xde00789e3006e 0xe4c36289d10795 0xcb41fe818301ea 0x19e5e883670162) (w 0xdc1d5800f13c6 0x22ac2c6804c80d3 0x20cc1b38aad18c6 0x278c01b832500df)) (q (w 0xcd201bc00f00d2 0x66c3b183a5043a 0x1f74260824108ba 0x19fc384800d0f9a) (w 0x2ed46388c890ce2 0x28c45583170606 0x18bc41987f9115e 0x1bdc1b3800f1166))) (q (q (w 0xcbc05040698032 0x1a41b080e9013a 0x278c1e988a906ce 0x2a3a034c037001e) (w 0x2aac45c86d5035e 0x20cc454806f065e 0x1a400c800f1166 0x3d2034c00f13c6)) (q (w 0x22c17c83ff004e 0x282013c00f06a2 0x20c1c28313000e 0xd9c19283ab0642) (w 0x2dac5b28032800f 0x19fc638828b042e 0x22ac18b87150cee 0xd9c0138871000e)))) (q (q (q (w 0x1fe445988330c5e 0xdc00789e3115e 0x1bc00c80690756 0x3c4f18069064a) (w 0x2441d880e8800f 0x3c459852f00ce 0x17c0ae402786ce 0xd7404582f907fe)) (q (w 0xce00c8367001e 0x21c407483e100c9 0x6b445480270066 0x25c00e801e804f) (w 0x291200ec3671152 0xbe4019815d0726 0xd9c007835d0116 0x114438401f8032))) (q (q (w 0x19fc38487dd003e 0x31c4644872f145e 0x15dc55688ab003a 0x6401388af1152) (w 0xd9c02d401d800e 0x641d583530006 0x20ea001c007003a 0x2bcc1fb4007811e)) (q (w 0x2d7c26c8436803b 0x7a400a824b093e 0x93a00fc0b508d6 0x9e00c800f007e) (w 0x150462683990651 0x22e421880f918ee 0x2d401888a9004e 0x18bc04582f90346))))))))) (q (q (q (q (q (q (q (w 0x22cc43881131066 0xc23586f7001e 0x266c02440278032 0x127c26c800d0d8e) (w 0xc612788e6801b 0x3617c846b0019 0x1b12019c07b0031 0xb2c05a84cf01ce)) (q (w 0xf8403688b90962 0x20cc454821919d2 0x11ac01bc0191166 0x1160078003004e) (w 0x2d7c4bb858d0319 0x1a4c1c8839300c6 0x10c40e984c10d8a 0xa14196824f1172))) (q (q (w 0x3c459846b007e 0x29459640498032 0x11ac0f4824b003e 0x1634031401f8046) (w 0x11c08385c30d26 0x8c00788b308d6 0x74c260801f1172 0x18c400f88b90862)) (q (w 0x3c45980030066 0x14a00fc0191066 0xf2c026839302ae 0x8e19283ab08d6) (w 0x1634031869301f5 0x22cc1d5846b0046 0x1eb40814023801e 0xb2c53381c512e6)))) (q (q (q (w 0x74c260848b0046 0x22e42188acd08da 0x144024801f049e 0xfc3fc88b31066) (w 0xcc0138631000e 0x11405783ab001e 0x10200fc0190006 0xf2c23f83910dce)) (q (w 0x340bc40238756 0x6ec11c808b05f2 0x1b5c54083ca804f 0xb1419a84a10732) (w 0x1bdc2188529025a 0xf2a020c0190c5e 0x22e40f4853f019e 0x21c410c83e10082))) (q (q (w 0x3c459846b004e 0x6da013c0191152 0x1162688abf017a 0x2d1405e833d036d) (w 0x133c04c80450082 0xf24058876b09b2 0x1a4c1e5828f03d2 0x11600c8219006a)) (q (w 0x9e0018027003d 0x7c01381bb0059 0x313c00c40038006 0x279406a8c0a803f) (w 0xc1c7800f06ae 0xb60938002804f 0x17c4014813f0fad 0x62414e82a30622))))) (q (q (q (q (w 0xe34058832d0dea 0xa600c80030332 0x21f2023c0e30005 0x2382013c00f004e) (w 0xc007887d034a 0x9e0138aad0093 0x22c06586d11555 0xc0078079000a)) (q (w 0x1600c83670dee 0x1fc43a8aad0059 0x18bc0028025026e 0xc04f8029004e) (w 0x2702002c01906ce 0x9e0018357001e 0xe6407c8015124d 0x83c26883350672))) (q (q (w 0x4fc17c81a30606 0x21f441f81250092 0x3c1b386f70006 0xf8c00640158032) (w 0xc1ab815f004e 0xffa006c36705f2 0x57c00680278256 0x3c1ab808b05f2)) (q (w 0x1eda006c3670006 0x143407b821d02da 0xa607c8c7d18ee 0xac00588830862) (w 0xc1e988750022 0xb600c87f106ce 0x10c46dd80f90765 0x12600c862f0dee)))) (q (q (q (w 0xb4024824f1105 0x54317800d105e 0xfc1b380050066 0x1600c86f7001e) (w 0xec419080b706f1 0x23841b3830d0702 0x1dd200ac003001e 0x24156828b0daa)) (q (w 0x864318803500da 0xcbc07640098032 0x24016c837108a 0x2cc00a83670082) (w 0x1c01a86930432 0x2600c800f000a 0x2c1e580ad124d 0x3c008802b0762))) (q (q (w 0x249a005c46b0006 0x263c12d839901e2 0x20fc00588e10606 0x11ac01a86930432) (w 0x90a005c019001e 0xc1c083b115ca 0x174c03680310596 0x11ac10c800f007e)) (q (w 0xd4349802d0032 0x64007803308d6 0xf2c18280d08023 0x263c19c8399008a) (w 0x2c02080110606 0x1a4c003800908d6 0x3c00280350432 0x32002c0190dee)))))) (q (q (q (q (q (w 0x21cc0d28c391556 0x1e00280031a0a 0x2240078a731195 0x2db2004c00306ce) (w 0xa3c09880e7023e 0x322005c3cb079a 0xe4c08a806312ee 0x23441b388cb0d26)) (q (w 0x64007803f049e 0x2db407380c2801b 0x2c14786e7067a 0xa3c5b6400b8796) (w 0x1b1408d80e7023e 0xefc24f88c9037a 0x3640a2401186ce 0x130400680110016))) (q (q (w 0x10c423681d3082a 0xd9c004824f11a2 0x1443178003007e 0x144658a2d106a) (w 0x11c00c8007001e 0xbe4013815e800b 0xc002834b001e 0x1c3c0b1803c800f)) (q (w 0x22400387031556 0x83c195800f06ce 0x1419283ab06e6 0xa003c0190006) (w 0x1ad4011400981d6 0x14741e4817b0a16 0xc9c06c8b710002 0x3c01f824f0012)))) (q (q (q (w 0xd0c2358123015e 0xc185834b0756 0x640038005064a 0x1740424001808e) (w 0x1600088ac8007 0x4a420a804308d9 0x1282003c019029a 0x42445c846d18a2)) (q (w 0x35c062840d0bae 0x584177805d082a 0xfc058814d031e 0x22c0d488b30c5e) (w 0x1c3400e40098032 0x6ac65588f48017 0x19c40a5803a801b 0x11b400588fa801f))) (q (q (w 0x18bc01d8151082a 0x2e00c800100a2 0x22b2008c001155d 0x17440b800101b2) (w 0x53404580b101ae 0x3400240158002 0x441c819310ee 0x2a006c0150022)) (q (w 0x33a446280050332 0x2e401f88f511f6 0x20e4006826d0352 0x5443b80110162) (w 0x1cba005c0190002 0x22c0028577001e 0x75c025400d8002 0x42c03588bb0182))))) (q (q (q (q (w 0x53c08e400f8882 0x3c47a805108da 0x318c38480750f9a 0x1cbc38886710cfe) (w 0x2aac63885bb1856 0x64c29988f10aee 0x6400688770c62 0x2c41c80110002)) (q (w 0x124014400b8002 0x10c431786f7100a 0x182006c0010032 0x54401d400f8002) (w 0x460008b8b0002 0xd2427481850075 0x44073811f090e 0x3c43b80bb082a))) (q (q (w 0x344628325115a 0x23d412788fb0862 0x9b40d4803f005e 0x6400088390016) (w 0x40a3803a8017 0x2c0458002801b 0x42c001400f8162 0x522001c0b10016)) (q (w 0x45c2a281d700e6 0x22a407485d30716 0xd0a008c01910e2 0x3bc0088325012a) (w 0xc4598051023a 0x674007887106ca 0x400580170a66 0xd7c00340039066)))) (q (q (q (w 0x64000862f0012 0x2f645c4887e800f 0x5ac046848b1156 0x4402881d30176) (w 0xcc003887106ca 0x18bc00587f9002e 0xfc12788b90862 0x6400180711166)) (q (w 0x4840ac40038002 0xc4194009829a 0x2c51b88328007 0x154060400f8006) (w 0x5ac455401180d6 0x21c41b28715006e 0x22e4218800702ca 0x9b416f88b30172))) (q (q (w 0x22bc00786f70352 0x44c53b839918de 0x400c800b0006 0x270c25b40039066) (w 0xf7414882cf05ae 0x260c45787f90152 0xc0058533033a 0xe2003c8330002)) (q (w 0x1cbc36987130cfe 0x22e421881cf0e56 0xfc459824f0c5e 0x22bc08981a91912) (w 0x6400180070dee 0x1a4c2c6801e801f 0x9e41e683cf0862 0x68c1cc862f1172))))))) (q (q (q (q (q (q (w 0x9b453b88b30172 0xc94438808b0352 0x44c06d8a830596 0x1c37b8191136a) (w 0x64007800b0006 0x49c001c8330002 0x1c5413e84b6800f 0x2a007c0190da2)) (q (w 0x7ea00ec007146e 0xf7441b86710596 0xc2bb8aad0e5e 0x740058007032e) (w 0x1e43f78010803f 0x7c0cb8a83105e 0xc00e800b000e 0x130c5a087628023))) (q (q (w 0x25fc38882cf05ae 0x2aac63883dd0b76 0x15dc00889e3107e 0x743f4883b032e) (w 0x460058007003e 0x59200ec3db11c1 0x239c4618431035e 0x18bc63786f711ba)) (q (w 0x394099401f8032 0x25c42bc88d10047 0x1c545018b8302b6 0x1f427e801d003e) (w 0xe64637803f049e 0x44001800d14ee 0x6400580070dee 0xc27e800a803b)))) (q (q (q (w 0x158c109860c803f 0x126c2b585790eba 0xb644408a0301e6 0x21f447089271856) (w 0xaac6378b8f120a 0x64437b83dd14ee 0x9e00c87030016 0x280c4b885790045)) (q (w 0x31bc43c88751106 0x7c0138b6b0032 0x64453b8399003a 0x93c019800b000e) (w 0x44001800d007e 0x1f4465401d8032 0xc482887d027a 0xbc446840238016))) (q (q (w 0x19c439480770da2 0xf3c1e581390d26 0x68c13c8487051e 0x1e403e808b02ee) (w 0xe641ee82cb0006 0x9b405c802314ee 0x7454181a9171e 0x44003800b0322)) (q (w 0x742011c0010032 0x64192832114ea 0x25c45c48790804f 0x4f4439802710ea) (w 0xe64011802510f2 0x29dc5c78c6f0172 0xf7416782d704da 0x2a0c00b80110006))))) (q (q (q (q (w 0x2c003801d0322 0x6a401740178002 0x2200bc011002e 0x93c422843104da) (w 0xc006883f007e 0x7c02b40098032 0x20ec1ec839902ca 0x93c422843118de)) (q (w 0x3441f862f007e 0x2c37b80070006 0x7600c80170022 0xbc4250821719f9) (w 0x1bdc0b286d10e22 0x61c00c84310c5e 0x244178d81003a 0x31bc127862f108a))) (q (q (w 0x34003803f107e 0x5c3f4883b0006 0x2600c800b0022 0x6843b181af1b19) (w 0x4f43ec8187032a 0x3600c8c6f1912 0xe001807d0015 0x203c07f82b500c5)) (q (w 0x61c007872b0af2 0x20bc5418b571b02 0x31bc00688350006 0x93c3178845000e) (w 0x32240d4803f107e 0x1fa441d86f70012 0x6400580170022 0xc0d480328007)))) (q (q (q (w 0x123c04d40038022 0x2ac15587a5132e 0x25fc1ee85bb0e22 0x15dc0cb8c711556) (w 0xc0108870800f 0x14bc45940098002 0x1c00a88768017 0xc06e80090002)) (q (w 0x22bc3fc8762800f 0xb440b6848f0e22 0x265c634872b18e2 0x29fc1ec87a50b76) (w 0x1c4568577032e 0x1e001800101ba 0x1c0058aa702e5 0xc07080dd0aee))) (q (q (w 0x2e027829e800f 0x1e00180e3000d 0x172006c3250309 0x2402c880b0162) (w 0xc06980e110e2 0x8d419d800a8013 0x62c13a813b02ce 0xcac05480e90162)) (q (w 0x34c405823901ba 0x3840028009040e 0x600180010032 0x5940d3870f0019) (w 0x37463780b10316 0x4a005c0030032 0x41400d80b50a2a 0x60c1cc826d064a)))))) (q (q (w 0x10c40058a8316ae 0x44548ca51172 0x10d4457880b1166 0x18c406980e10dee) (w 0x1c0d4803f0012 0x38c0018019000a 0x6 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h30 h56 h58 h60 h62 h63 h64 h74 h106 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,Z1658,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z315 7),Z3989,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1073 u69 69),(R u101 Z1898 101),(R Z2776 u56 56)⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,Z1235,Z2183,(R u57 Z3015 57)⟩,⟨(R u71 Z751 71),Z1527,(R u106 Z2362 106),Z3443⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3927,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z945,Z1750,Z2644⟩,⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1126,(R u101 Z1936 101),(R u120 Z2841 120)⟩,⟨⟨(R u74 Z573 74),(R Z4102 u63 63),(R u74 Z573 74),(R u74 Z573 74)⟩,(R u74 Z1320 74),Z2223,(R u121 Z3150 121)⟩,⟨Z780,Z1558,Z2414,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3949,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z977,Z1818,Z2677⟩,⟨⟨(R u1 Z402 1),(R (R Z4033 u26 26) u63 63),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1169 71),Z2011,(R u120 Z2907 120)⟩,⟨⟨(R Z646 u69 69),(R Z4130 u63 63),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1389,(R u106 Z2260 106),Z3257⟩,⟨Z806,Z1590,Z2465,Z3689⟩⟩,⟨⟨⟨Z185,Z3969,Z185,Z185⟩,Z1021,Z1867,(R u101 Z2734 101)⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4053,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,Z1210,(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨(R u7 Z714 7),(R Z1444 u124 124),(R u101 Z2311 101),Z3324⟩,⟨Z877,Z1634,(R u57 Z2503 57),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,Z910,(R u37 (R u1 Z1677 1) 37),Z2594⟩,⟨⟨(R u71 Z320 71),Z3994,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1083,Z1905,(R u120 Z2791 120)⟩,⟨⟨Z535,Z4082,Z535,Z535⟩,(R u57 Z1253 57),(R Z2193 u171 171),(R u121 Z3039 121)⟩,⟨Z764,Z1532,(R u106 Z2373 106),Z3488⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3937 u63 63),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z952,(R u106 Z1755 106),(R u60 Z2649 60)⟩,⟨⟨(R u7 Z343 7),(R Z4017 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1135 7),(R u101 Z1940 101),(R u120 Z2888 120)⟩,⟨⟨Z581,Z4107,Z581,Z581⟩,(R Z1336 u122 122),(R u60 Z2231 60),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z791,(R Z1577 u63 63),Z2427,Z3633⟩⟩,⟨⟨⟨Z157,Z3954,Z157,Z157⟩,(R (R Z995 u28 28) u148 148),(R Z1839 u164 164),(R u120 Z2686 120)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4037,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u71 Z1175 71),(R Z2035 u56 56),(R u120 Z2911 120)⟩,⟨⟨Z667,Z4142,Z667,Z667⟩,Z1393,(R Z2274 u124 124),Z3261⟩,⟨(R Z833 u145 145),Z1595,Z2472,Z3745⟩⟩,⟨⟨⟨Z189,Z3974,Z189,Z189⟩,Z1028,(R u37 Z1873 37),(R u101 Z2742 101)⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4058,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,(R u120 Z1217 120),(R u121 (R u106 Z2096 106) 121),(R u121 Z2940 121)⟩,⟨(R u7 Z722 7),(R (R Z1468 u30 30) u157 157),(R u101 Z2320 101),Z3351⟩,⟨(R Z889 u26 26),Z1638,(R u121 Z2523 121),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,Z919,(R u101 (R u65 Z1703 65) 101),(R Z2619 u179 179)⟩,⟨⟨(R u71 Z328 71),Z4001,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1100 u30 30) u150 150),(R u37 Z1910 37),(R Z2804 u126 126)⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,(R u121 Z1271 121),Z2203,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z770,Z1540,Z2386,Z3505⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,Z964,Z1773,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z365 71),(R Z4021 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1962 7) 37),(R u120 Z2896 120)⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,Z1358,Z2241,Z3239⟩,⟨Z798,Z1581,Z2435,Z3645⟩⟩,⟨⟨⟨Z161,Z3961,Z161,Z161⟩,Z1005,Z1845,(R u37 Z2703 37)⟩,⟨⟨(R u74 Z469 74),Z4042,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1187,(R u120 Z2053 120),(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R Z4152 u63 63),(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,Z1425,(R u37 Z2284 37),(R u120 Z3299 120)⟩,⟨(R u65 Z849 65),Z1604,Z2485,Z3754⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3981 u26 26),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1051,(R u37 Z1885 37),Z2753⟩,⟨⟨Z496,Z4065,Z496,Z496⟩,Z1222,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨(R u71 Z736 71),(R (R Z1472 u30 30) u157 157),(R u62 Z2332 62),Z3373⟩,⟨Z895,Z1646,Z2537,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1728,Z2639⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4005,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1122,(R u101 Z1932 101),(R u120 Z2834 120)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4092,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,(R u121 Z1279 121),Z2219,(R u121 Z3142 121)⟩,⟨Z775,Z1553,(R Z2408 u63 63),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,Z1799,Z2663⟩,⟨⟨(R u71 Z369 71),(R Z4026 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1988 71) 101),(R u120 Z2902 120)⟩,⟨⟨Z631,Z4120,Z631,Z631⟩,(R (R Z1365 u28 28) u155 155),(R u106 Z2251 106),Z3252⟩,⟨Z802,Z1585,(R (R Z2460 u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨Z181,Z3965,Z181,Z181⟩,Z1017,Z1851,(R u37 Z2714 37)⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4049 u63 63),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,Z1199,(R u120 Z2057 120),(R u57 Z2927 57)⟩,⟨Z705,Z1432,(R u37 Z2291 37),Z3318⟩,⟨Z865,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3810⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3985,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1058,(R u101 Z1891 101),(R u62 Z2770 62)⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,(R u120 Z1226 120),(R u106 (R u74 Z2161 74) 106),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z745 71),Z1496,(R u62 Z2349 62),Z3385⟩,⟨Z902,Z1654,(R (R Z2563 u58 58) u178 178),(R Z3903 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,Z1659,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z316 7),Z3991,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1075 u69 69),(R u101 Z1899 101),(R u120 Z2780 120)⟩,⟨⟨Z526,(R Z4078 u63 63),Z526,Z526⟩,(R u57 Z1248 57),Z2185,(R u121 Z3036 121)⟩,⟨Z758,Z1528,(R u106 Z2366 106),Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3928,(R u65 Z62 65),(R u65 Z62 65)⟩,Z947,(R u106 Z1752 106),Z2645⟩,⟨⟨(R u7 Z340 7),Z4011,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1128,(R u101 Z1937 101),Z2843⟩,⟨⟨(R u74 Z574 74),Z4103,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u74 Z1326 74),Z2228,(R Z3155 u126 126)⟩,⟨Z787,Z1559,Z2415,Z3612⟩⟩,⟨⟨⟨Z141,Z3950,Z141,Z141⟩,Z982,Z1819,(R u120 Z2679 120)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4034,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u71 Z1171 71),Z2022,(R u120 Z2908 120)⟩,⟨⟨(R Z647 u69 69),(R Z4131 u63 63),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1390,(R u106 Z2262 106),Z3258⟩,⟨Z811,Z1591,Z2466,Z3690⟩⟩,⟨⟨⟨Z186,Z3970,Z186,Z186⟩,Z1022,Z1868,(R u101 Z2736 101)⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4054,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,(R u120 Z1212 120),(R u57 Z2083 57),(R u121 Z2937 121)⟩,⟨(R u7 Z716 7),(R Z1445 u124 124),(R u101 Z2313 101),Z3325⟩,⟨Z880,Z1635,Z2511,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z911,(R u37 (R u1 Z1678 1) 37),(R Z2615 u179 179)⟩,⟨⟨(R u71 Z321 71),(R Z3998 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1089,(R u37 Z1906 37),(R u120 Z2792 120)⟩,⟨⟨Z538,Z4083,Z538,Z538⟩,(R u121 Z1265 121),(R Z2194 u171 171),(R u121 Z3040 121)⟩,⟨Z765,Z1534,(R Z2379 u126 126),Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3938 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,(R u106 Z1758 106),Z2650⟩,⟨⟨(R u7 Z344 7),(R Z4018 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1137 7),(R u101 Z1941 101),(R u120 Z2889 120)⟩,⟨⟨(R u74 Z583 74),Z4108,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1341,Z2232,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z794,(R Z1578 u63 63),Z2430,Z3635⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,(R (R Z996 u28 28) u148 148),(R Z1842 u164 164),Z2689⟩,⟨⟨(R u65 Z424 65),Z4038,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,(R u120 Z2049 120),(R u57 Z2919 57)⟩,⟨⟨(R (R Z674 u10 10) u142 142),(R Z4146 u63 63),(R (R Z674 u10 10) u142 142),(R (R Z674 u10 10) u142 142)⟩,Z1421,Z2276,Z3262⟩,⟨(R u65 Z840 65),Z1597,Z2482,Z3746⟩⟩,⟨⟨⟨Z190,Z3975,Z190,Z190⟩,Z1032,(R u37 Z1875 37),(R u101 Z2745 101)⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z4059,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,Z1219,(R u121 (R u106 Z2100 106) 121),(R u121 Z2941 121)⟩,⟨(R u7 Z723 7),(R (R Z1469 u30 30) u157 157),(R u101 Z2322 101),Z3352⟩,⟨Z891,Z1639,(R u121 Z2525 121),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3918,(R u65 Z33 65),(R u65 Z33 65)⟩,Z921,(R u101 (R u65 Z1704 65) 101),Z2630⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1103,(R u37 Z1911 37),Z2806⟩,⟨⟨Z551,Z4089,Z551,Z551⟩,(R u121 Z1274 121),Z2214,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z771,Z1543,Z2389,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3942 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z966,Z1787,Z2657⟩,⟨⟨(R u71 Z366 71),(R Z4022 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1971 7) 37),(R u120 Z2897 120)⟩,⟨⟨(R Z621 u5 5),Z4117,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1362 u28 28) u155 155),(R u60 Z2242 60),Z3241⟩,⟨Z799,Z1582,Z2437,Z3651⟩⟩,⟨⟨⟨Z162,(R Z3962 u26 26),Z162,Z162⟩,Z1011,Z1847,(R u37 Z2706 37)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4043,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,Z1193,(R u120 Z2054 120),(R u57 Z2924 57)⟩,⟨⟨(R u74 Z685 74),Z4153,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1426,(R u37 Z2285 37),Z3300⟩,⟨(R u65 Z856 65),Z1606,Z2486,Z3756⟩⟩,⟨⟨⟨Z287,Z3982,Z287,Z287⟩,Z1053,(R u37 (R Z1888 u5 5) 37),(R u62 Z2758 62)⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,(R u120 Z1223 120),(R u106 (R u74 Z2152 74) 106),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z739 71),Z1489,(R u62 Z2339 62),Z3380⟩,⟨Z897,Z1647,Z2541,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3924,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,(R Z1734 u42 42),Z2641⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,Z1123,(R u101 Z1933 101),(R u120 Z2836 120)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4093,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R u121 Z1280 121),Z2220,(R u121 Z3143 121)⟩,⟨Z776,Z1554,Z2409,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3946,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,Z1813,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z370 71),(R Z4027 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1997 71) 101),(R u120 Z2903 120)⟩,⟨⟨Z635,Z4121,Z635,Z635⟩,(R (R Z1366 u28 28) u155 155),(R u106 Z2253 106),Z3253⟩,⟨Z803,Z1586,(R (R Z2461 u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨Z182,Z3966,Z182,Z182⟩,Z1018,Z1854,(R u37 Z2716 37)⟩,⟨⟨(R u74 Z478 74),Z4050,(R u74 Z478 74),(R u74 Z478 74)⟩,(R Z1205 u56 56),Z2059,(R u57 Z2928 57)⟩,⟨(R u7 Z707 7),Z1434,(R u37 Z2294 37),Z3319⟩,⟨Z868,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2493 57),Z3818⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3986,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1060,(R u101 Z1892 101),(R u62 Z2771 62)⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,(R u120 Z1227 120),(R (R u106 Z2164 106) u122 122),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z746 71),Z1497,(R Z2351 u42 42),Z3386⟩,⟨Z903,Z1655,(R (R Z2565 u58 58) u178 178),(R Z3904 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3992,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1076,(R u101 Z1901 101),(R u120 Z2783 120)⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,(R u57 Z1250 57),Z2188,(R u121 Z3037 121)⟩,⟨Z759,Z1529,(R u106 Z2368 106),Z3449⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3929,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z948,(R u106 Z1753 106),Z2646⟩,⟨⟨(R u7 Z341 7),Z4012,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1129,(R u101 Z1938 101),Z2850⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,(R u74 Z1328 74),(R u60 Z2229 60),(R u62 Z3166 62)⟩,⟨Z788,Z1564,Z2418,Z3613⟩⟩,⟨⟨⟨Z155,Z3952,Z155,Z155⟩,(R (R Z992 u28 28) u148 148),Z1822,(R u120 Z2680 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4035,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u71 Z1172 71),Z2029,(R u120 Z2909 120)⟩,⟨⟨Z652,Z4140,Z652,Z652⟩,Z1391,(R u106 Z2264 106),Z3259⟩,⟨(R u1 Z814 1),Z1592,Z2468,Z3701⟩⟩,⟨⟨⟨Z187,Z3972,Z187,Z187⟩,Z1023,Z1869,(R u101 Z2738 101)⟩,⟨⟨(R u74 Z483 74),Z4055,(R u74 Z483 74),(R u74 Z483 74)⟩,Z1213,(R Z2086 u42 42),(R u121 Z2938 121)⟩,⟨(R u7 Z719 7),(R Z1446 u124 124),(R u101 Z2316 101),Z3327⟩,⟨Z883,Z1636,(R u121 Z2516 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,Z914,(R u101 (R u65 Z1692 65) 101),(R Z2616 u179 179)⟩,⟨⟨(R u71 Z322 71),(R Z3999 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1092,(R u37 Z1907 37),(R u120 Z2795 120)⟩,⟨⟨Z540,Z4084,Z540,Z540⟩,(R u121 Z1268 121),(R Z2195 u171 171),(R u121 Z3041 121)⟩,⟨Z768,Z1537,Z2382,Z3500⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3939,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z958,Z1761,Z2651⟩,⟨⟨(R u71 Z362 71),(R Z4019 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),Z1957,(R u120 Z2892 120)⟩,⟨⟨(R u74 Z587 74),Z4109,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1353,(R u60 Z2233 60),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z796,(R Z1579 u63 63),Z2432,Z3641⟩⟩,⟨⟨⟨Z159,(R Z3959 u63 63),Z159,Z159⟩,Z1001,(R Z1843 u164 164),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z427 65),Z4039,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1183,Z2050,(R u57 Z2920 57)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z4147,(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,Z1422,(R u37 Z2278 37),Z3263⟩,⟨(R u65 Z843 65),Z1598,Z2483,Z3752⟩⟩,⟨⟨⟨Z264,(R Z3979 u63 63),Z264,Z264⟩,(R Z1046 u5 5),(R u37 Z1879 37),(R u101 Z2746 101)⟩,⟨⟨(R u74 Z487 74),Z4060,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1220,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R u7 Z725 7),(R (R Z1470 u30 30) u157 157),Z2325,Z3353⟩,⟨Z892,Z1641,(R u121 Z2529 121),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,Z1712,Z2632⟩,⟨⟨(R u71 Z331 71),Z4003,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1104,(R u37 Z1913 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,(R u121 Z1276 121),Z2217,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z772,(R Z1550 u126 126),Z2395,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z968,Z1788,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z367 71),(R Z4023 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z2898 120)⟩,⟨⟨(R Z625 u5 5),Z4118,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1363 u28 28) u155 155),(R u60 Z2243 60),Z3247⟩,⟨Z800,Z1583,(R (R Z2456 u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨Z164,Z3963,Z164,Z164⟩,Z1014,Z1848,(R u37 Z2710 37)⟩,⟨⟨(R u74 Z472 74),Z4044,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1194,Z2055,(R u57 Z2925 57)⟩,⟨⟨(R u74 Z697 74),(R Z4157 u63 63),(R u74 Z697 74),(R u74 Z697 74)⟩,Z1428,(R u37 Z2287 37),(R u120 Z3310 120)⟩,⟨Z859,Z1614,Z2487,Z3757⟩⟩,⟨⟨⟨Z289,Z3983,Z289,Z289⟩,Z1054,(R u101 Z1889 101),Z2760⟩,⟨⟨Z499,Z4067,Z499,Z499⟩,(R u120 Z1224 120),(R u106 (R u74 Z2156 74) 106),Z2999⟩,⟨(R u71 Z740 71),Z1494,(R u62 Z2343 62),Z3382⟩,⟨Z899,Z1649,Z2560,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3925,(R u1 Z41 1),(R u1 Z41 1)⟩,Z935,(R Z1737 u42 42),Z2642⟩,⟨⟨(R u7 Z336 7),Z4007,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1124,(R u101 Z1934 101),(R u120 Z2837 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4094,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1282,Z2221,(R u121 Z3144 121)⟩,⟨Z777,Z1555,Z2411,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,Z1814,(R u120 Z2674 120)⟩,⟨⟨Z386,(R Z4028 u26 26),Z386,Z386⟩,(R u71 Z1165 71),(R u101 (R u71 Z1999 71) 101),(R u120 Z2904 120)⟩,⟨⟨Z641,Z4122,Z641,Z641⟩,Z1378,Z2254,Z3255⟩,⟨Z804,Z1588,Z2462,Z3668⟩⟩,⟨⟨⟨Z183,Z3967,Z183,Z183⟩,Z1019,Z1865,(R Z2722 u181 181)⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4051,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,(R Z1206 u56 56),Z2064,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z710 7),Z1437,(R u101 Z2304 101),Z3321⟩,⟨Z871,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3820⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3987,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1067,(R u101 Z1895 101),Z2772⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,(R u120 Z1228 120),Z2170,(R u57 Z3013 57)⟩,⟨(R u71 Z748 71),Z1498,(R u106 Z2356 106),Z3388⟩,⟨Z904,Z1656,(R (R Z2567 u58 58) u178 178),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,Z909,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z319 71),Z3993,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1080,(R u101 (R Z1904 u69 69) 101),Z2786⟩,⟨⟨Z531,Z4080,Z531,Z531⟩,(R u57 Z1251 57),(R Z2191 u171 171),(R u121 Z3038 121)⟩,⟨Z761,Z1531,Z2370,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,Z1754,Z2647⟩,⟨⟨(R u7 Z342 7),(R Z4016 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1132 7),(R u101 Z1939 101),Z2858⟩,⟨⟨Z579,Z4106,Z579,Z579⟩,(R u74 Z1331 74),Z2230,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z790,Z1565,Z2420,Z3632⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,(R (R Z994 u28 28) u148 148),Z1825,(R u120 Z2685 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4036,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u71 Z1174 71),(R Z2034 u56 56),(R u120 Z2910 120)⟩,⟨⟨Z656,Z4141,Z656,Z656⟩,Z1392,Z2267,Z3260⟩,⟨(R u1 Z825 1),Z1594,Z2470,Z3706⟩⟩,⟨⟨⟨Z188,Z3973,Z188,Z188⟩,Z1025,Z1870,(R u101 Z2740 101)⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4057,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,(R u120 Z1215 120),(R u121 (R u106 Z2093 106) 121),(R u121 Z2939 121)⟩,⟨(R u7 Z720 7),Z1447,(R u101 Z2317 101),Z3328⟩,⟨(R Z885 u26 26),Z1637,(R u121 Z2519 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u101 (R u65 Z1698 65) 101),(R Z2618 u179 179)⟩,⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1098 u30 30) u150 150),(R u37 Z1908 37),Z2798⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,(R u121 Z1270 121),Z2201,Z3105⟩,⟨Z769,Z1538,Z2383,Z3501⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3940,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z961,Z1765,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z364 71),(R Z4020 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1143 7),Z1958,(R u120 Z2895 120)⟩,⟨⟨Z597,(R Z4113 u63 63),Z597,Z597⟩,Z1355,(R u60 Z2240 60),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z797,Z1580,Z2434,Z3644⟩⟩,⟨⟨⟨Z160,Z3960,Z160,Z160⟩,Z1002,(R Z1844 u164 164),(R Z2697 u124 124)⟩,⟨⟨(R u65 Z428 65),Z4040,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1184,(R u120 Z2051 120),(R u57 Z2922 57)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4148,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,Z1423,(R u37 Z2281 37),(R u120 Z3298 120)⟩,⟨(R u65 Z845 65),Z1600,Z2484,Z3753⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3980,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1050,(R u37 Z1880 37),Z2748⟩,⟨⟨Z493,(R Z4064 u63 63),Z493,Z493⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R u71 Z733 71),(R (R Z1471 u30 30) u157 157),Z2329,Z3372⟩,⟨Z894,Z1644,(R u121 Z2532 121),Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3920,Z35,Z35⟩,Z924,Z1724,Z2637⟩,⟨⟨(R u71 Z332 71),Z4004,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1121,(R u37 Z1914 37),(R u120 Z2833 120)⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4091,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,(R u121 Z1277 121),Z2218,(R u57 Z3123 57)⟩,⟨Z774,(R Z1551 u126 126),(R Z2406 u63 63),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,Z1791,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z368 71),(R Z4024 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),(R u37 (R u7 Z1974 7) 37),(R u120 Z2900 120)⟩,⟨⟨Z628,Z4119,Z628,Z628⟩,(R (R Z1364 u28 28) u155 155),(R u106 Z2250 106),Z3251⟩,⟨Z801,Z1584,(R (R Z2458 u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,Z1016,Z1849,(R u37 Z2712 37)⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4045,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,Z1196,(R u120 Z2056 120),(R u57 Z2926 57)⟩,⟨⟨Z702,(R Z4161 u63 63),Z702,Z702⟩,Z1431,(R u37 Z2290 37),Z3317⟩,⟨Z864,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2488,Z3774⟩⟩,⟨⟨⟨Z293,Z3984,Z293,Z293⟩,Z1056,(R u101 Z1890 101),(R u62 Z2762 62)⟩,⟨⟨Z500,Z4068,Z500,Z500⟩,Z1225,(R u106 (R u74 Z2158 74) 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z742 71),Z1495,(R u62 Z2345 62),Z3384⟩,⟨Z901,Z1653,(R (R Z2562 u58 58) u178 178),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,Z938,(R u106 Z1749 106),Z2643⟩,⟨⟨(R u7 Z337 7),Z4009,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1125,(R u101 Z1935 101),(R u120 Z2839 120)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R Z4101 u63 63),(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R u74 Z1317 74),Z2222,(R u121 Z3149 121)⟩,⟨Z778,Z1556,Z2412,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,Z1817,Z2676⟩,⟨⟨(R u1 Z398 1),(R Z4029 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2906 120)⟩,⟨⟨Z644,Z4123,Z644,Z644⟩,Z1388,Z2256,Z3256⟩,⟨Z805,Z1589,Z2463,Z3670⟩⟩,⟨⟨⟨Z184,Z3968,Z184,Z184⟩,Z1020,Z1866,(R u101 Z2729 101)⟩,⟨⟨(R u74 Z480 74),Z4052,(R u74 Z480 74),(R u74 Z480 74)⟩,Z1209,(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨(R u7 Z713 7),(R Z1443 u124 124),(R u101 Z2310 101),Z3322⟩,⟨Z876,Z1633,(R u57 Z2499 57),Z3823⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3988,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1072 u69 69),(R u101 Z1896 101),(R u62 Z2773 62)⟩,⟨⟨Z522,Z4073,Z522,Z522⟩,Z1229,Z2181,(R u57 Z3014 57)⟩,⟨(R u71 Z749 71),Z1499,Z2359,Z3390⟩,⟨Z905,Z1657,(R Z2588 u122 122),Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
