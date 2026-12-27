import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2264373 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 1613893) (lf 17248887001)) (node (lf 385041) (lf 10994736874783114616866) (lf 712787) (lf 3358995)) (node (lf 47832446984211) (lf 97318390276241) (lf 123160135155868) (lf 3178833)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 130857454854310) (lf 3408255))) (node (node (node (lf 1409392645) (lf 12214460470) (lf 1409392645) (lf 1409392645)) (lf 94569275629730) (lf 1044953874766020804) (lf 2089087)) (node (lf 3288473613) (lf 130304007577765) (lf 1761367) (lf 3309863)) (node (lf 7895918115861830975622) (lf 169328549183508) (lf 140202833862871) (lf 3211615)) (node (lf 10671579287) (lf 96111964126363120197550110) (lf 16040960235) (lf 12886007872))) (node (node (node (lf 73735) (lf 13087801408) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 1053962173398220994) (lf 17249067233)) (node (lf 1204243) (lf 7449468967) (lf 6510288921) (lf 3473717)) (node (lf 88520954929301) (lf 12752183446) (lf 12986944728738332016672) (lf 3359079)) (node (lf 35736342700049) (lf 140200551866527) (lf 1144045712696983758) (lf 100065759117336))) (node (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678565896) (lf 647239) (lf 3482023)) (node (lf 1677893637) (lf 3288719401) (lf 122060556427418) (lf 3375425)) (node (lf 102814874558611) (lf 11585104751532957909018) (lf 7046996005) (lf 3359091)) (node (lf 106113677893777) (lf 106115691421873) (lf 1007715) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 102266124582956) (lf 1597573) (lf 1597573)) (lf 303139) (lf 112163408068740) (lf 1007707)) (node (lf 1302673) (lf 129205167038635) (lf 5839151123) (lf 3408153)) (node (lf 84023517546408279781031942) (lf 864788446912512144) (lf 1826911) (lf 3391829)) (node (lf 2214846487) (lf 35738356211759) (lf 1908841) (lf 10200743943))) (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 1044953874766020744) (lf 14093884496544902529086)) (node (lf 5435957257) (lf 8707655931444491223180) (lf 103367511432038389123694614) (lf 3457321)) (node (lf 31337759301653) (lf 1499191) (lf 140202699579551) (lf 3375457)) (node (lf 14966579351) (lf 106115691405487) (lf 15906717868) (lf 1695879))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 5436448781) (lf 141304291655872)) (node (lf 82814444134824463330082835) (lf 12819243183) (lf 1777879) (lf 3408183)) (node (lf 720660063086346376) (lf 4362543159) (lf 141302345375905) (lf 3506535)) (node (lf 87045020344130017658339344) (lf 9371810785588751483038) (lf 7449944113) (lf 13087473688))) (node (node (node (lf 10268844169) (lf 15034081376) (lf 10268844169) (lf 10268844169)) (lf 128104984289417) (lf 1695943) (lf 3211529)) (node (lf 172037) (lf 3288703017) (lf 761947) (lf 3522881)) (node (lf 981886983952621714) (lf 104466222637210) (lf 195719646969892) (lf 3449251)) (node (lf 123705863905425) (lf 869299194305052832) (lf 811059) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 117659287601196) (lf 1597587) (lf 1597587)) (lf 2751766533) (lf 15503909063) (lf 8523833403)) (node (lf 1433735) (lf 1351106279510458404) (lf 6241853509) (lf 3244315)) (node (lf 100615985504407) (lf 417811) (lf 53332690001951) (lf 3539285)) (node (lf 6375596059) (lf 69823350956063) (lf 860201) (lf 11274616839))) (node (node (node (lf 13221568645) (lf 13087752250) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 1679555) (lf 141304358887647)) (node (lf 10805715085) (lf 1433647) (lf 122060287959190) (lf 3391789)) (node (lf 31338296188949) (lf 93696104730989123407855654) (lf 1843297) (lf 3514795)) (node (lf 18144022470681) (lf 106115691372703) (lf 8523735147) (lf 15033491552))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 14832771277) (lf 3227907)) (node (lf 1220629) (lf 16040452267) (lf 15101272217) (lf 3522871)) (node (lf 972865490711117960) (lf 31339772715033) (lf 9445746397716005126304) (lf 3285391)) (node (lf 106113677910173) (lf 35738356228145) (lf 1657385142991847472) (lf 123155503644696))) (node (node (node (lf 1155085) (lf 17047347326) (lf 1155085) (lf 1155085)) (lf 1044928033423917192) (lf 6510223437) (lf 3244301)) (node (lf 83572884127876) (lf 4362477609) (lf 6510321741) (lf 3260743)) (node (lf 10478164982626875768844) (lf 106115557187757) (lf 108203214782563847118798918) (lf 3391869)) (node (lf 8265006124671624773776) (lf 1153027620231053472) (lf 8523800663) (lf 100066832859176)))) (node (node (node (node (lf 872488965) (lf 102266795671606) (lf 872488965) (lf 872488965)) (lf 368677) (lf 14564253833) (lf 25502367836)) (node (lf 927837191354318982) (lf 103915728511147) (lf 1531274456747098132) (lf 3244321)) (node (lf 118208171532435) (lf 3825623061) (lf 105785658228184424664121374) (lf 3490135)) (node (lf 10805829787) (lf 69823216705583) (lf 1908905) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 123157785346106) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 1925327) (lf 140754603065534)) (node (lf 11879587985) (lf 7449485359) (lf 1777753) (lf 3178801)) (node (lf 84628054144109948558278664) (lf 93696104730988573316399126) (lf 53332689952801) (lf 3424613)) (node (lf 35736342732825) (lf 105015911309487) (lf 110621361574202983892762670) (lf 17046757502))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 89464347826477860678582308) (lf 14832738445) (lf 3326211)) (node (lf 172051) (lf 8781505959783715651750) (lf 104576584825608357357961242) (lf 3277119)) (node (lf 50031738724379) (lf 35737953443865) (lf 876643) (lf 3441009)) (node (lf 123708011454623) (lf 1441187619047669792) (lf 1007735) (lf 94568469331996))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 14027432081) (lf 3211535)) (node (lf 30238247673875) (lf 97318524526761) (lf 6241755165) (lf 3244363)) (node (lf 121506840682651) (lf 105565801365676) (lf 131407277777095) (lf 3506557)) (node (lf 2886000675) (lf 680003) (lf 7986667575) (lf 13087604776))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 2751766563) (lf 630853) (lf 17181769944)) (node (lf 647215) (lf 10994736881380318601250) (lf 745555) (lf 3211543)) (node (lf 47832447049751) (lf 106114751766673) (lf 1008927827197264028) (lf 3211601)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 127558852591782) (lf 3441023))) (node (node (node (lf 2483134469) (lf 13893025846) (lf 2483134469) (lf 2483134469)) (lf 94569074278532) (lf 972891882010476680) (lf 69827243663455)) (node (lf 5435957261) (lf 130303739076749) (lf 103367511432038939215151174) (lf 3375401)) (node (lf 7896026205551422750854) (lf 1387139474911428628) (lf 123710025162911) (lf 3277151)) (node (lf 12819095707) (lf 96114251527134608856825886) (lf 16040943787) (lf 1105987))) (node (node (node (lf 188423) (lf 12885549120) (lf 188423) (lf 188423)) (lf 100617059360931) (lf 1679437) (lf 17249067201)) (node (lf 1543675923) (lf 7449600047) (lf 15101272279) (lf 3506485)) (node (lf 84122774184073) (lf 12282282134) (lf 12986944727638820388896) (lf 3408231)) (node (lf 53328528744465) (lf 140200551833775) (lf 1076488969238724782) (lf 102264782405656))) (node (node (node (lf 10268778629) (lf 14362001487) (lf 10268778629) (lf 10268778629)) (lf 92919941079177) (lf 778319) (lf 3514795)) (node (lf 204821) (lf 4362477615) (lf 1810525) (lf 3408193)) (node (lf 120409073885339) (lf 105015911211163) (lf 195720049868868) (lf 3424627)) (node (lf 123705863938193) (lf 141300197744817) (lf 1007699) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 105564659515436) (lf 1204359) (lf 1204359)) (lf 3020234789) (lf 1630279) (lf 1007675)) (node (lf 1433745) (lf 1053937981860438178) (lf 6241804357) (lf 3424537)) (node (lf 87421443301523) (lf 450611) (lf 53332690034775) (lf 3424597)) (node (lf 4228128799) (lf 35738356211743) (lf 860263) (lf 10201653272))) (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 1044953874766004360) (lf 14093884496544902398014)) (node (lf 3288604689) (lf 8707709976289488486540) (lf 122610110881943) (lf 3522857)) (node (lf 18143619768329) (lf 34638441930791) (lf 8265145767599913156766) (lf 3408225)) (node (lf 14966841503) (lf 106115691405471) (lf 15906472108) (lf 14362001415))) (node (node (node (lf 1237127) (lf 126456722931776) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 6241755205) (lf 3162371)) (node (lf 10134659219) (lf 16040468655) (lf 14564384921) (lf 3424567)) (node (lf 972865490711134356) (lf 3825655849) (lf 9445746397716005191888) (lf 3539303)) (node (lf 87046200935750735069642768) (lf 9371810785588483047582) (lf 7449747505) (lf 10201194520))) (node (node (node (lf 11342585993) (lf 15435874383) (lf 11342585993) (lf 11342585993)) (lf 792726454291169416) (lf 1827023) (lf 3227913)) (node (lf 86321931657363) (lf 4362477613) (lf 6241869853) (lf 3547567)) (node (lf 1286173) (lf 855787295844155546) (lf 195720049623076) (lf 3187075)) (node (lf 123708011454617) (lf 1153027620231151792) (lf 679987) (lf 126454307012636)))) (node (node (node (node (lf 1597603) (lf 123156845821996) (lf 1597603) (lf 1597603)) (lf 335909) (lf 8486466157489704943750) (lf 8255266875)) (node (lf 1433759) (lf 1351106279510458380) (lf 5973254165) (lf 3277083)) (node (lf 118208171548823) (lf 3959873587) (lf 69825498701855) (lf 3359063)) (node (lf 4228112407) (lf 34638576148527) (lf 1908967) (lf 11275395112))) (node (node (node (lf 10000375941) (lf 12482895930) (lf 10000375941) (lf 10000375941)) (lf 88858040197222780681601030) (lf 1794253) (lf 141304358887615)) (node (lf 10805715081) (lf 3288719403) (lf 118761685827734) (lf 3440941)) (node (lf 48930482233365) (lf 93696104730989123407855638) (lf 53332690051105) (lf 3539297)) (node (lf 35736342749213) (lf 140200686117047) (lf 8523735143) (lf 15435874311))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 15906513101) (lf 3252619)) (node (lf 15944596496403) (lf 12819226791) (lf 15101272217) (lf 3277113)) (node (lf 1269787) (lf 4362543145) (lf 9445746397715736690848) (lf 3309935)) (node (lf 123705863954589) (lf 35738356228129) (lf 202317522141232) (lf 126454038577176))) (node (node (node (lf 9887797112474236461060) (lf 123159664394326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044931881915957384) (lf 6510223377) (lf 3293453)) (node (lf 85771907383428) (lf 3288670225) (lf 6510321693) (lf 3342663)) (node (lf 88521223397525) (lf 106115557187741) (lf 108203214782563847118798886) (lf 3416479)) (node (lf 1335331) (lf 1153027620096835744) (lf 8523800631) (lf 102265856147496)))) (node (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (lf 303109) (lf 15637995657) (lf 25502367836)) (node (lf 1187857) (lf 97318390292621) (lf 1531272257321074708) (lf 3277089)) (node (lf 118209782145171) (lf 3422855189) (lf 105785658223678075989245982) (lf 3539287)) (node (lf 10805829783) (lf 69823216705567) (lf 1925227) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 1794243) (lf 140754602934462)) (node (lf 14027071633) (lf 4228243499) (lf 6510288983) (lf 3375413)) (node (lf 84628054252200188107210772) (lf 105015642742935) (lf 53332287299617) (lf 3457381)) (node (lf 53328528777241) (lf 105015911309471) (lf 140203773485287) (lf 85772107743256))) (node (node (node (lf 84122371432581) (lf 15435874371) (lf 84122371432581) (lf 84122371432581)) (lf 89464347790445215167578120) (lf 8707854109071898083468) (lf 3350935)) (node (lf 1946361877) (lf 1450033) (lf 14967087323) (lf 3309887)) (node (lf 10404368998033204142098) (lf 11511056563710617518104) (lf 811043) (lf 3457393)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 974947) (lf 100066027552796))) (node (node (node (lf 112711552868493) (lf 139653010145376) (lf 112711552868493) (lf 112711552868493)) (lf 32438613270563) (lf 123709085556881) (lf 3244303)) (node (lf 47830433718291) (lf 106114751783085) (lf 123709890977949) (lf 3260747)) (node (lf 103914386186389) (lf 103916332482716) (lf 131407277777063) (lf 3539325)) (node (lf 11208532131) (lf 811075) (lf 2105577) (lf 11274936360))))) (node (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 2751766563) (lf 565253) (lf 1040507)) (node (lf 9961593105864873607174) (lf 102816082665643) (lf 679955) (lf 3227927)) (node (lf 84022336846697872777953286) (lf 106114751733905) (lf 121510666272924) (lf 3244369)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 1071984270166769830) (lf 3506559))) (node (node (node (lf 4630618117) (lf 117659958689846) (lf 4630618117) (lf 4630618117)) (lf 94569275629700) (lf 1044949476048404616) (lf 69826438225983)) (node (lf 2214731785) (lf 6936768500368374268044) (lf 103367511432038939215151126) (lf 3408169)) (node (lf 1253401) (lf 169328146415636) (lf 140202833862815) (lf 3318163)) (node (lf 14966579355) (lf 96114251522628260181950494) (lf 130857723322538) (lf 1695751))) (node (node (node (lf 319495) (lf 13893107776) (lf 319495) (lf 319495)) (lf 127005338427555) (lf 5436448837) (lf 141304358772929)) (node (lf 1812111379) (lf 11879702699) (lf 15101272279) (lf 3522869)) (node (lf 88520954929289) (lf 104465886920854) (lf 141302345490641) (lf 3424615)) (node (lf 53330676293657) (lf 140200551833759) (lf 1144045712696787118) (lf 105563317338136))) (node (node (node (lf 11342520453) (lf 14362992726) (lf 11342520453) (lf 11342520453)) (lf 97318121824393) (lf 909391) (lf 3547567)) (node (lf 1946329093) (lf 35737416605737) (lf 6510321755) (lf 3440961)) (node (lf 102815008776339) (lf 855787295844155546) (lf 195720049868836) (lf 3473779)) (node (lf 123708011454621) (lf 141300197744801) (lf 1007667) (lf 13892812828)))) (node (node (node (node (lf 1335431) (lf 11543273516) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 12027664488512300269574) (lf 8523833451)) (node (lf 1695889) (lf 1053944579064422562) (lf 6241804309) (lf 3490073)) (node (lf 100615582834835) (lf 483379) (lf 69825498701915) (lf 3473749)) (node (lf 6375612447) (lf 69823350956087) (lf 7047274537) (lf 10469212167))) (node (node (node (lf 10000343173) (lf 105565599039546) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 12175328519692063703106) (lf 14093884496544365527102)) (node (lf 5436088337) (lf 8707709974640019669132) (lf 119311441649815) (lf 3244331)) (node (lf 31338296188951) (lf 34638441930775) (lf 9371954918371161129118) (lf 3473761)) (node (lf 8191210140627843104918) (lf 140200686117051) (lf 1957999) (lf 14362402902))) (node (node (node (lf 1368199) (lf 139650862661696) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 5167947789) (lf 3187075)) (node (lf 10403094675) (lf 11745452199) (lf 14564384921) (lf 3473719)) (node (lf 972861642219094152) (lf 3825655833) (lf 8302034753247350751392) (lf 3359083)) (node (lf 87046201075363972919820304) (lf 9371806279240076607646) (lf 202317522337872) (lf 13892780056))) (node (node (node (lf 11342651529) (lf 15436734566) (lf 11342651529) (lf 11342651529)) (lf 1044931881915957412) (lf 1958095) (lf 3178765)) (node (lf 86321931657349) (lf 3288702993) (lf 794717) (lf 3211591)) (node (lf 51129505521685) (lf 103366643761306) (lf 1892455) (lf 3219847)) (node (lf 123708011454609) (lf 1153027620231151776) (lf 13651140118577370775602) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 126455380754476) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766533) (lf 15638077639) (lf 25502367836)) (node (lf 1695903) (lf 1351106279510409228) (lf 6241689621) (lf 3522845)) (node (lf 118209782161559) (lf 3691405331) (lf 69825364451415) (lf 3408215)) (node (lf 6375596055) (lf 34638576148511) (lf 15638257833) (lf 11543085063))) (node (node (node (lf 11074117765) (lf 13893058618) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 1925325) (lf 141304358756543)) (node (lf 11879456905) (lf 3288719399) (lf 999917878962077846) (lf 3457325)) (node (lf 48930482233353) (lf 93696104703966975552176150) (lf 53332690018385) (lf 3375461)) (node (lf 35736342749209) (lf 140200686117039) (lf 7449927727) (lf 15436144742))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 15906480325) (lf 3285391)) (node (lf 1677893651) (lf 16040452263) (lf 1777817) (lf 3359035)) (node (lf 32437673631771) (lf 4362543129) (lf 9445746396616225063072) (lf 3375473)) (node (lf 106113677910169) (lf 35738356162593) (lf 1657385142991847472) (lf 139648178307096))) (node (node (node (lf 9887797121270329483268) (lf 126458199326806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044931881915941000) (lf 12396644407632502292496) (lf 3326221)) (node (lf 85772108734596) (lf 4362477585) (lf 761933) (lf 3162443)) (node (lf 88521223397517) (lf 103916399599773) (lf 108203214755541699262988326) (lf 3441021)) (node (lf 2617548835) (lf 565315) (lf 7986798679) (lf 105564391079976)))) (node (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 15637979273) (lf 25502367836)) (node (lf 1140957193) (lf 103915460059301) (lf 1531274456344330260) (lf 3211559)) (node (lf 118209782210711) (lf 3825508373) (lf 140202833862875) (lf 3359067)) (node (lf 12819112095) (lf 69823216672815) (lf 7449960491) (lf 12483354682))) (node (node (node (lf 7231862348606289805445) (lf 139650460008506) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 1925315) (lf 1153061708313116862)) (node (lf 14027202705) (lf 7449468971) (lf 5973401625) (lf 3391797)) (node (lf 84628054252196339615170568) (lf 104465886920854) (lf 12986944728738600517712) (lf 3506533)) (node (lf 35736342732817) (lf 140200551866551) (lf 140203773485231) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826474012186542088) (lf 1695823) (lf 3416479)) (node (lf 1946361877) (lf 3288719405) (lf 14832853147) (lf 3326271)) (node (lf 10404369013426501156891) (lf 1531963) (lf 7047241797) (lf 3482023)) (node (lf 106113677893785) (lf 11806208975238511067168) (lf 974931) (lf 102265050841116))) (node (node (node (lf 95118293049477) (lf 139653412798566) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 15101206673) (lf 3260687)) (node (lf 30238650343447) (lf 106114751783081) (lf 123709890863261) (lf 3293515)) (node (lf 121508719730837) (lf 105565801250972) (lf 128108608413863) (lf 3359103)) (node (lf 11476983971) (lf 1614019) (lf 2105561) (lf 13892911144))))) (node (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (lf 3020202019) (lf 13758931077) (lf 1007723)) (node (lf 1187975) (lf 102815948431523) (lf 6107619411) (lf 3375385)) (node (lf 84023517438318590189256710) (lf 797232803100295312) (lf 123160135041180) (lf 3375445)) (node (lf 2214846491) (lf 69823350956091) (lf 130857387475110) (lf 3539327))) (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1044953874094915720) (lf 14093884496544902529118)) (node (lf 3288473609) (lf 8707709976289488486564) (lf 103367511405016791359471638) (lf 3424553)) (node (lf 13745439023113) (lf 169328549068820) (lf 140202699612375) (lf 3342687)) (node (lf 12819095703) (lf 106115691405495) (lf 15906717900) (lf 1105999))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 6241787981) (lf 17248821441)) (node (lf 3422724115) (lf 11879702695) (lf 123709622509721) (lf 3359031)) (node (lf 119307280507017) (lf 104465886920854) (lf 141302345474265) (lf 3457383)) (node (lf 53330676293649) (lf 7084410014100092207262) (lf 7449944145) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 15033172047) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289447) (lf 1712335) (lf 3178761)) (node (lf 237589) (lf 26941055115281) (lf 6510321755) (lf 3506497)) (node (lf 981871590655615122) (lf 104466222637226) (lf 1603338648525766692) (lf 3252619)) (node (lf 106113677861009) (lf 141300197630113) (lf 811091) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 13892943916) (lf 1335443) (lf 1335443)) (lf 3020234789) (lf 12027736546106338197510) (lf 8523833435)) (node (lf 1302663) (lf 1417261) (lf 5570600981) (lf 3522841)) (node (lf 118207768879251) (lf 417827) (lf 69825498701911) (lf 3490133)) (node (lf 4228112411) (lf 69823350956079) (lf 7047274537) (lf 10470088732))) (node (node (node (lf 11074084997) (lf 12482797626) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 1695949) (lf 14093884494345342271550)) (node (lf 5436219409) (lf 8707709976289488437388) (lf 122060287959238) (lf 3309867)) (node (lf 18143619751945) (lf 93694038668630720082395158) (lf 9371950412022486253726) (lf 3490145)) (node (lf 1318945) (lf 106115691372719) (lf 7449960551) (lf 15033171975))) (node (node (node (lf 1630343) (lf 1695811) (lf 1630343) (lf 1630343)) (lf 8486322024707362447494) (lf 14027432133) (lf 3195139)) (node (lf 10403111059) (lf 12819226795) (lf 1843417) (lf 3506487)) (node (lf 972865490711134344) (lf 35737953558569) (lf 9445746397716005191840) (lf 3211631)) (node (lf 88521357631641) (lf 1581121) (lf 202317522337840) (lf 117657945423896))) (node (node (node (lf 6198790635083801870468) (lf 17046683727) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560081976655523119240) (lf 1712209) (lf 3195149)) (node (lf 85772108734610) (lf 35737416572945) (lf 6510321693) (lf 3227975)) (node (lf 10478164982626875818004) (lf 104466155389082) (lf 61029808136231) (lf 3375485)) (node (lf 8264866511433774596240) (lf 9445602264933595480224) (lf 8523800679) (lf 94569274638376)))) (node (node (node (node (lf 1089541) (lf 139649520484396) (lf 1089541) (lf 1089541)) (lf 3020201989) (lf 15638143175) (lf 3113082)) (node (lf 1695919) (lf 97318390292645) (lf 1531274456747098180) (lf 3178785)) (node (lf 100615985488019) (lf 3959840803) (lf 69825364418591) (lf 3424599)) (node (lf 6375858207) (lf 69823216705591) (lf 15638257833) (lf 12214255623))) (node (node (node (lf 11074183301) (lf 117660227125306) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 1794255) (lf 140754603065566)) (node (lf 14026940553) (lf 4228259887) (lf 122060220711062) (lf 3522861)) (node (lf 84626873552489231146975240) (lf 93696104730989123407757334) (lf 53332690018337) (lf 3391845)) (node (lf 53330676293663) (lf 140200686117023) (lf 8523735087) (lf 17046683655))) (node (node (node (lf 9739988966106397196292) (lf 15033172035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 22542605918217) (lf 15906611405) (lf 3293443)) (node (lf 1946329107) (lf 16040583343) (lf 6376087579) (lf 3522875)) (node (lf 32437539397651) (lf 3825541145) (lf 843875) (lf 3408241)) (node (lf 123705863954585) (lf 1441187619047669808) (lf 202317119488048) (lf 92369446043676))) (node (node (node (lf 95117487743109) (lf 139652339056726) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 15101206733) (lf 3162383)) (node (lf 1237015) (lf 91880723694654925561987088) (lf 761885) (lf 3195211)) (node (lf 103914654638235) (lf 106115557073053) (lf 108203214782563297027211302) (lf 3473789)) (node (lf 2885984291) (lf 581699) (lf 7986798647) (lf 11274838056)))) (node (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 15638077577) (lf 3113052)) (node (lf 2214731789) (lf 130303739125925) (lf 1531274456746983444) (lf 3227943)) (node (lf 6715326495144419672198) (lf 169328549183524) (lf 123710025195679) (lf 3490139)) (node (lf 14966595743) (lf 69823216672799) (lf 13355992209000575549482) (lf 12885426183))) (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 1925339) (lf 140203706269886)) (node (lf 7674638256168252833928) (lf 4228243495) (lf 53332287348761) (lf 3424565)) (node (lf 84628054252200188107194376) (lf 12752183462) (lf 12986944728738600517664) (lf 3539301)) (node (lf 53330676293661) (lf 140200551866543) (lf 140203773452463) (lf 94568200896536))) (node (node (node (lf 9731907717) (lf 17046683715) (lf 9731907717) (lf 9731907717)) (lf 89464347826477860678582280) (lf 663631) (lf 3449251)) (node (lf 1677893637) (lf 35737416622121) (lf 14967070875) (lf 3350935)) (node (lf 102815008792731) (lf 11585104751532957909034) (lf 6644342821) (lf 3539313)) (node (lf 123705863938201) (lf 1441187618644951072) (lf 974899) (lf 105563585773596))) (node (node (lf 112711552966797) (lf 10994520702001000833058) (lf 1008921229322190992) (lf 3326223)) (node (lf 47832447000599) (lf 106114751766697) (lf 123160135155916) (lf 3342667)) (node (lf 6936696433977169445004) (lf 1564735) (lf 130857454854342) (lf 3383707)) (node (lf 93469629776035) (lf 1630403) (lf 1908953) (lf 117659019165736))))))
set_option maxRecDepth 524288 in
private def p2264373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da439c85650aae212c2c985810856089c028825a8cd71d9c3354a3389aa1664518c06d085528be27687710c3d28b624084bb09da125c515c70f0e6228a63bc861e944f21f42fb882a944b21dc2fc882a944713142584a218642287e46a8498943b19243014a1b8c16286627986188dff1bfc21641378642237409b4a178426164413049d98aae16344da89d90ac91cde3b98736942b0c2c19a492b86860d04169892a942712c420c84b6942328144c1c9830c31283e2f285e90c3a28363478564941713542cc8a0980da109a503c5af1121281627684989407178c24c4a0186160c7a4ffc0fd01f2227a4fec21313f70c2c19149f986aa0c9a4fbc323125317ac24c46a992521aa24fac61d13e7260c24c49f18c2e27be47985d693db08e447d49eb81fe17e419949e987560d960af83648d730c0c17d809885ef0bdc35c80849283185c34785628e771854347c9410e751a2e3b4868a8ccb199434749e78cf202124f2c5570ae1278e44c832493c304540a646618cc21aa24efc0850e021dac33b49dd84820cfa353c7690d4d276e113840b0b051be637c842c91b7236c38449d9923e1a924ebc115096514ce299813a93ab13040e2813a93a707141ec49d186fe0cfa4e7c11506812736071849a939708e419f420d841a098237dc67901320ac40424655885a195437d49c980fe0aba4e3c22b07260cc2346c7310d192286450868a8cbf1afc360865f0cc21dd439d89c58c3a17842b249c3861a2322468c1d711a1270608a8342937f17dc116833091870ddc1f583f3076e230a455c60b0702185c45583d6937b010c0228334937717c4302850f09da18ac4aec95d0c311cde39b8771137315944dbc5e10c2d26d62c6822d04b11df62f285df0ef926ce071832693631dfc3894225874e0da2110c221000e08924d7c1e7060a0fc23a8c085074a19f633e87510db126b60cf80b9013126ae0888098935306bc1ec49a7871a0f5a46cc8d90da9269645a8948934709042c146f581720b2c04c464d8c9a1bd421649a1822a252a4cfc5b30a1e18b24cec30d063d266e2ab856493331db4327499785ea11cc2eb49958b2e104a4c9c30d064a264645a8616931f1da43ba498d8b42171416b82d106cd18be24084a48c5b18bc2ec862c931718441af49898bc217942b3898791320c7a331c4ed0cc526160ee81df1091198e33183250bca17ac30c849d13071dd44a1c7690e15198e35f86c30cbe198c3ba870f128507c60cd81f092e30bfc4b8498186921af24bfc5f3072e0cca4bec5e50c3125de4bb809902be0eec1b44977850a25da4bdc5b30b9925e637b842c92ef0ee41b34975877e0f0404c49738a4218ea4b8c21d04d525be143836c92670ea4499496d8a1e18aa47ac199033b0da41b6819d11e925ae17c809892d30ef41a049678b3225424b2c37f07b5258e23b855492c30ec41f4495f8c562576477876e92b70ed41db809892b309cc0fd8274920b13b42a14741920a1d024abc3a70681255611e809892a7235424d495189aa180a47ac2cf01311af61ef890f064d197635e865d11e9253e1e28340929b090413846f18ea21bc24a5c411096525263028616928f0b1c13849458c1618624a1c49d0a93178c30c41f18a9207c2492c295124a185a4a0c75d0eed24fe11c8342927b07ac269814e92770ecc31c4939802a24de1fe83ff084d24d644c856692670eac04c4931847a0ebc1a2492f84720cf2496c2c91257067404c49298cc21b02493c46708d210a234ac6650d2924963bb86b58eba1ad2491c2fd013124863ab891f8ee61cda48ec27504e607ec111491b875a0da248cc429084e113c204491789e605c248ac4810935244e20885828d631dcc35846b38d7e1da435949118b3209c2487c8870dc524363b48738906320c43ce80148efb1df41eb490b8c4e24264778728920f06940b349058efe1d52481c3970c5524062da85af11ff021421686790eda1bda47ec43f0a0523ee19f8343034e048247cc8ab07bd1cbe398872e91ef1dc43b9872a91eb1b8c1ef48f391521d5a471c8ef0ea91df631488e30ef91d163b487448da3199436848f189de06fc29f48ef8efe1df2476c7450ed21e0a475c5b30b9d23a6284862691cf1e0c365c7690d951c5e25287830ed21c5a472c1a309c1238e3bf86e091c3199436248df827a237635e88db8ee61a223b0c5ed0c321d8446cc77f0edd235e30f87750cbe1afc385831f0ac2125a46ac8b30d85234e27b861891a307a404c46678ec217b202cc08500b219dc3b58666919f057c1b448cd8bee15cc2f48334919701e4157467f8de6196e042865b0cfd2326105831e918f086418f48c583fa0942461c1e1013123060718320917f0c2c19848bd84260c7a45dc35507b122e630e88b7864222d644587749167198c38748b1861a0c82457c051017d22b61ec88ab8dc622a63b98770914f1cd4452c77f0e81228e3bf86c691431da4372489f80020214327876d0cf122760b8816f00ea055c329c6710ca3000432986509137159444cc6c1112f1d7439d489586160c82374c6650dd1224e3b98708878f022404583c691230004447c42d0ca21d9c37c488d887e1412445c65f0d7d22263058616910f1dcc35e46b98cee1dac35c488586ea0d8c155488383c6074c04c443d887a0052440c2310b6a15ca43fc2eb07ad) (q (ReplayFast.packedGroup 6 0x25e2327c76d0c9d19be3b6866e810b1dac04246ab8dd61aaa35bc6eb0d6d19ee3b4867a8cef1cc433b47198e621c6237ec75d0eb51a063ae87468b3f1dfc2cf44d98efe1362064c77f019117b63b285ec8cf71d8c2f6459f8e9a167a26cc71d09b119de38f84d8885b1bf421640c98d020322042c6770109195e33d80848003195c00046598cb20002536c6330b4217124ffc2f114d9263602189fe926f11b44c648f5812a23d248cc937123101660208058953b12f454e48818bee2202554c4c9129526561ff899483e302ec0f8497f862625fa11bc045046d08ce0228232820b010c0824235808a08d22dcc4650b71146e231851a8a33118c28c40578082015a207c047081d1036023840c88eb117c23a410980860422083c043020d29ae2338a6a954f0ef431f46f588da1bd24d6c46b135901be024806e88ff119c23f412180960482091c04b0245047e025811e918b0b34462424f809a093a126c04d0499170e23685c2849701341254251809a0942296c46b0a59170623685c08b8b11b42e2452f88d614ba295c46b0a55104e1ff84128e1f0b443874aa588fa0262551c5b30aae15ca550ca030c3119161d9864507e12a7e208857e953b120407f84a49413104450449998002266434148b989ee22e233ec311061e084432843a18c52173c17086270b9e065c179867d07412a6e2af89cc8c9f193c0004a9980ba09aa4b8c06712e12a5e3bd83610daf1bac36b46d58efe1b52496c0b912592a562f485648ccf1dfc3334a93850e0d9a548c2d701312a3e1b182a4951b189c545c509095d2a2608e8340950f001c079492992520c82542c45708b20aaa541c03901e52a0608a84b494ff026419ec04b009a0cf2389c8350e2529f6036815094f70dd453cc28906cd29de10987bc94eb059c1b44a738a2e145447f46978d2e02120e4c08503921a5e33b876b0d2d0f360458089079922e607388b894e311ac233855294df181430c4a6d85c20bcc1d1c3a30cfb19f40424a6b88a211fa534c45709fd299e18589be94cb01e40bf46c58dd60c2c362832088130ff42044a6386e20eb41f74a618216052a52fc3230d52096252ec10f0961296e240849894b311b4234858492ab0d0419f811112a9295e08a814a94ab291419f4a538c0a1afa528c1dd03d61402527c03701e527a61b989e8949b0dfc2d68628949701b40a74a4981ee1292474c5ad11d1291e0768150948b0ec41d780989487283c32f831e91930c2c4644a3b8a4212ba491c305124528de0888340945f0f0c1e28098945b04540a74a2980ce02fa446c4351119263e2ed8564911f12042534773887e13fa3b8c23f0b7e1602283c5d90c31140628384330a011ce624983248e271e7404c46bf8d7e263c30c470f8b460a2a385c21d050e0a92384c21d04760a1c0ff46fb80d609ca37bc30d06491b1e243850b094519e6302862a8c9701e40ed818484b7212425d825b0d8d171e3b5864b0001096e239847108de12ec3d08845108620fc3cf848109da096c2fd85fd0cf228bc3b987150e121cc43878a05092e171c06880e301b203a407384010fea1f143ef84210856084c20580690dee18543ba87690e7215942ed85590ab6128c000850b111d1bde2ec86090c0e128c253842d0a2203dc37b814b0eda073c37d470989da28a233cc4ed090212ec2c887f51456171e2768a05092e038c2008a330f89096e276847308de12ec12d861f09da1204421883f0f3e1dbc3b887750efe1dcc3b487130eae1c2c39c8a05092e038c06c80e908021f1426a89670fea164410985cf0aca0b842ed85570ab6212c00085930c9e10843b6840b0cf2128c288808484b713b4240846f097616b42e385cb146e28bc3b9871504b61c3c39887790e7a251430a882d0bb21784302862f0aca158c4268213080218e43fa8a33077a1f1407f881a84b728bc3b986a509da281424b840104b51b1e42484ed090228b4421879f0d8e19243848a2f0ee61cac3ab853d0a8617342eb8511057202ac04286770ed61a5c51a80e301ce0722384c6c70bfa17ec250858b0b22212c3fa870914761f141a6881b148309042c08633067d28ee27687a1108a01b413a82730402090411f881b061629043ef8a3b105a182c4a289930ee203443b981510e5606bc2a14a4181ce187c51fc8b5064928ee51d809903b6053c0a880cb024528ee1e0815f039e0da40a8837501da2472384c4ed09021c243e2806d04e6090440d830b11ad1c26276848101c62814384870f0ee61cc434487790d8618542f28323040209b413a824100a2206c07f813c8d8f13b42408a3b0b12162c2c8884b0fea28fc4b387c501c6281438387090e1e1dfc3b987310d8e1cac3bc853d128a1854284850f105a1794426863b06fe0ef44f5881a947f180c4a887c5069a206c51ec24104e610642c14a3b89da28bc3b9872b0eae14f42e685ad146d28e60368272946f14242878637109928b64248a2d08021e844228481097613b451b85890b16164442587f514721f1426a8a33141601b423780bd081628ec50280d101ce05443ef81cf01321bd4163858094771c1c384870f0efe1dcc39887130e561de42a18615035e17640a780f7094d28e627680e3146928de27682db145e1dcc35287570bae173c23785ad04b628d65158a0484b7038c3e284d514661fd4109861f0eea) (ReplayFast.packedGroup 6 0x193c376840c96430d4c59048a181be1af41ef801d11412e661668b98973b086c1914b9b82c20da2367c9eb0d9e1d9a5ccc1fd05152e5e185838d066528ee2628a3a8acf0d5c10985670bd2179c4a98322972b05bc0b8818f00ea19bc4f34b938a12154a5c8c8991365159e10985668cff19fc2064b8f8d021b32552c54f0aaa149455249ab948a0cfc1a0824913552e3610782e913b123e647c861e9063189c47185cc8e2720d43ce85250a3a256c38988310b7a18e25c5c5931076155c2c48b871713225c3bb861e970f084c2b24b618c0a16242c9883b0aae18543b787750eee229448686fd16c215925c2c949170723cc2e74b4b86b2084c4d986c1110e222c37e86e30eea2d2a5c0c509136223bc3b388370a4220f4302838d0be618aa5bfc5ad0ae12df657a8b7b912e1ddc30b4b798be2143c3134b778c2e23cc2e64b7584262dce30b8b71916a0c7a581c5f1136223bc2518b030c4d2d7e5af8b6f916a25125b6c5830afe0b541254b6b8ac6179c24b4b6985d227c2367c7190d9d242e485853c96cf120425e84ed0c2a1dd44a180e309312d9640983770fd1245625e891496b713042768b5b0c292d8e25e8a5a920b130423981c3120906c60aa81b102dd24062eb85cf08e611c44804aeb882215fc2c18aeb05aa10fc2e24b618b6617bc2e782550ae52d7e1ab899896bb13045024b5b8eea250c24f428d859e0a325a4c8671691232e18188ca96970bc45a585ce96b3156457a4b578312065429f4b53870a2d4c1ec4b558c16234a5a9c18706c1271e18989c6872b0c4c07e839496a31be42ad8650969f0b7c1c783d6969b091c2c04b4b968e185c30f83df07ae181c30484f5036a0b0c47f4b498f5e215c47f4b4785de2d160e083de96870ecc1a04b4189ea185259fc45f08c614f259ec3f907ea125a4dec9bd0f2d2cee22f84650b9908162ad82048cbb2c1c59788fe8b5f070432e420d8b5e15c2029c05304192ade1988ab706652ce60e08656966f10342ba4395872a0cca4efc9df08e92cd62d68a9e85cf0b9c1304b33844e15ca598c39f073a279a40fc8610df1081610285648a8306fc1ec44e589ca14fa223c45f08ca1752222c447088a127a18bc6ff0cb20c5c40f449b88be118c2a0444b8932112c24d4b2f87f20fd424d499981c622c2084c99902112cb60c5818d0c55073634b81cc96571194231862696530fe41fd8666962b18442898b14964f18441cc85b70c512c9658b856b08061baa590c7fd16412c8e33d8782960b038c5824b218012004c008871c95cb0e1c5724b1f849a003c0904b1d844e0cfa58dc69f046d2c662d985ef0c4d2c5e2ac8564962b0e6c3154b1384b2089c2c04b11812602241844b0f91c6173a586c5090949159e2b3873f0e7a238445983230bd62732585c3f307da0ec435c4b098b26155c41d4347844e03dc1a34ac9908a2b22582c8b1070e2c1255ec00915792c1e02180410279197632e88b0960b243c1ec4aeb95d612ca581c40b160316b42bf4aff8d021b0257ec20b0d792bee1c783910cad2be62ab858d0ac92bde44b856495eb083c2b24af3867e0d0c0d38af181960482577c1c503721fa2343c9b10d0d2bb649085ce95d7047429684ae95d3130406e84ef09312b9e169824c95cb184456c4ae38afe160c16a85c495c30364074889095bf0b2c2e1496d8be225b256ec4c915b7164c50e4ad98bde16cc3144ad78cae1bbc207453381fe120426086bb0d8626c434688b30a652b5626485930822109c0288583044e0972569c593082213242c184b3044e03dc19745338ece14cc24c4831801220c2568c46f0bad2b3e2c9858091eb23d41914acd8a1a144c47f4acb890a1262564c013002200243a64ac78822164c2bf4ac58be608ac2db833111ce18a2561c59d050300043578280958323bc3144abf8822108a418c013002220c255ec01300221c9255bc22b156d2aee4f5876706fe142431d4ab984f2227a55bc22913192ad617485d69143228409f4ab381120c1a558c5f306612abe3fd87f7113d2ab60d080cf02452aae1ba807905492a7632d87268b7716ec2d2454d8aaa18d42a64a6d86020be453f4a37874e0dc41f48a370d71265617f83e8932729e4008497988fa02fa4bbc30b0f920c8447ac8870d9123161de836e90c30c3c188865090bb057c1dd836a90b30ef41b3485580ba02fa428c37105f60c0c1b248418ab2199a40fc55b0ccd0d96499836501311fe626e836c8fc7084c3eb47c986160cca3c7c285050e110404c477f908a0a240048845050e0a24008874c8edb0dd44bb476b8c16264a3b4c08f11e91d9e2fc8a9c802b1ec400a475d8f161d723adc7990eb51d363d0874c8e8f1eb43a347318f6a1cc2392c78f0e491c7e3dc871e8e3b1e4c38e476588d226521ffc04f07fd1d8e16b8a6c8dbf0134462441388d2104a220c7a90dbd103e230840e881b1184206440f87ee103a206c3f70819004e00984408013002422040118022110200ac85900291d763e480148eb7207c00a474d908200523a3c85500291cc642e80148e4b1f8c00a471f90c2005238ec7f900291b7e4288014887710ec00a43ff87fe0052218c43100290ff61fe80148cb31b7c32c46dd8dbe1b7233ac6df0ce910b6392842c80031c9400046738e4a19ca34fc7670d3d1a163b386848ddf1d9c37746eb8eda))) (q (ReplayFast.packedGroup 6 0x2a5418f4bc78426266a5e0c19b06812e960f081d1148a2f024f7c9ef0c3d037e06f84b90992135426788370f8620e45cfcbe7172713b45154b618b2a268a5a5c5e10c29287e0718a1f0ef61dd447089431251287e071897d0c3223042f18a1e92cb132441b44ab876618ec2558340826716445a540df81be180c2c9883b0266037c3018b610fe6084c4b28b0910722e2e486877517b12d8606f87138b32180a099c0df0c0620b409988370e2620f41d98973107213b42cc8b8b0fe51c4e06f86030e2616543f9821316122cce486877512911c4e099883701be180c2c4883b0aae1c4c39a8b87160316643f9471391de229441d85ef0c0a16cc3138bc7151504ce41680df0c06162409984bd09761f0c41c81eb0b26166441d87f30aae17d410985650e6a243445287750e26138c5808b6110792c061d9893b067e27e62d68b32826720b406f8603026620e44fc84e301be13dc3ee81e50c0616643f98213161224343ba871292c703440a8471381be15542a7896308fa1c4c52bc949107927e624080df0c0620d43ce85990fe6084c58487350e7a26c445984990b26034407380e310761f743e185f503ba2f540a880f7083e2e4c317413389da28ac5f389f90f85037e06f85fd0bf604cc41686430c8e20e4276861f0ede1dd43bb88a512861bf45808a57090220da52bc83d14ae127c2008aeb107627942c5897b081611bc2104a5781a2039c07187dd0f86077452b4b01826620b4323883909da187c3ba890d128617f406f8497140a10045ef8b9f0fe526261a982130ad626245bd4133879e17ec2fe80df026614c45ec8a1d0ede1dec3ba88a511c2250c4868b01174a1fcc5ef8be584260c9a5d2c775121a1dec47085fb0bfa037c520883b0b16155c2b18401173e17ac2478320973f1dd44a184ed0932038c3e1806d146611bc5d24b018f3620bc1aa83530f861fcc0368a411076162c2ab85630aca1014100831d041209c45028227173d04ce1e785fb0bfa037c41c8641107a25243b788a502660d541a987c30fe62c0420589e5107609045f24133907a25243bd86ab0ede22941e7879b105e20cc09987c31602102c4f2883b17ca089c12087f305e209fe2c8821304b104ce4a487770dfa1dd44a1877b11c21ba43b7860501c626cc460821b041208642f485eb062221844e689f50896196435687050ac213a409986ff05c616c413f859e8b6b163c2da85d497df0b8c47f8bed8c0e185a5f5c5b70b6223fa33ec3270cfa0c825f4c481142313b45084be78902038c5024bd7805a00dc13845858b2a16121e4c63305ae0f2247bc8f70c3d2c3630a88f70a79037e58683cf01be1f0c25c8bd71072190441e85fb12921dbc3bd88a50d562c0420589e510762f9411382410fe61644178821306a609625f2c58106860cfc16b8111079127962c585ef0b662792580c9490ede23bc452860513ae20dc2f88b0106fe0cfc1138be510762a8e2c58aa297cb268c2bf87f30b5a16445f1c2f117092c0656c8629160220ea5f0c2130ad52f5e58683cf0a62192406f87c3097212ec41b8bcb822a18d61a0863509612c364168643107a1814323883901be1f0c25c89f909da12ec30a88370ede273c57588ef06fe2b6441d49f9905a164c41d8bd7161a2f2a06fc79b105e20cc06f861f0ede1dec3ba877711de1ba447089430dfa130407188390c8e1904416883d06aa27e430288c10436177c2f58861093a1c142b0840302660bd41718be082670f7c2eb81c108e9037e099882d06aa037a099c6470265037e3cd882f106604cc320883d0c0a25243bd877501be238448687f30b3212f424888c1136613a427a88370bd20c3c188821b0ac619442c586f91076166c2088ae28267130441c40df8ede1dec47786e911c22d1c5a780df0422080c09983210bbe21845f0c65715f62cb41ec413381aa04cc3288be081bf0c9c18f80df026621845f0cafb07b12f7e2c8820509da1e6c417883301c603a410980d90f8615942b58b170c9e19442ed85e10aae100c37686f90c2a20ec26a840f0ede26c436389a1106d2f7620786c6976f0d445db4bdb92920e344564965899e155c178858912ca24345c349658dca1dd43ac85cf0bae16b42d9846f107a190430f84e30aaa18e40d7896497b313b430f4b0d865217d42ab85990fe616243cd8833105a2f5c07b8b870e6a24344d888ef0eb22f6441e83b30c86120425d8b0d0c752f662d9860507412f5e41a879d17ab17fc1a08a4503ce2f4e034814e97a3106c0f3814e979f1e045e4c8a912912f0635c83ea93a72f044e94717867e0d0c1bf80f70e2e18b2042c0850cda01ca306c60d17912f3624084a29797045441b4bc98c1e23fa5e3c83b0b12102c4f24bc58bce15a25e1c2bb0ea12be61098af89783243c1904741861622f22b8c7410ae103d62f18b7881df03bc00280f4977f078418283f2977b120424c8bbb89462ee64498714976f038c29989fc976b038c4bb4b098b122c242b248db84320c9a2b3c0e30acd06e60dc849911b604ea5d9c6670d752ec6252868702752e3e2c7822d0b660cd45c785728c37186c47985d2975f182c40c4bad8cf61dd25d5c38b175306dc1ec4ba7829e05340ed80f2974b13b43ba877912861cbc502854301a206bc0a84ba381ba13dc4f98b5497430b4c16a8638973f177424084850aea) (q (ReplayFast.packedGroup 6 0x17bc2d98949170a1dbc1e88ac0820b23bc4d886050be2145426c84a90cf2063c0824a95921a2a541924c25984a1fd41aa87bc984b0d4c1ab87c4984730843fa83490fe130861a9834b103500c601884088a8b10444a58a9f095e160c571804b08da0b542918545086a0264214842100be102260fc80109761ffa60ec0e709ee306c19289f38bd627cc4be4c1b8d86222c60cc8b30eea2a8260bc47d0855305627b8b629827096c4234a4f8fce2f9c3dd40df8b2a090452c89a30b020d0c19f804f05ae069c04c8c110402037c086806704e613544968a4f02a1304613680b504e1037e2ca824113460cfc2c082d714b2013c1a181a7013212b43018a411822037c1d38c1306021bea609c37d0b8a10fc2d1836d019e059a256c04f068612b420c88fb04e209cc002800f0602088a608c35d04820cfc2ca85810686069c1e486471826304450dc30d1435304e3dd80e30ed5286e073832511161dd450d4c118fa2036c3b54a198c0a286255ec2410b2a16023f2c7e51579303e178835307ad303616782d303fd302e001802f006a02fc4ad425784ae0cd2601c5e70ac52d462ac8b5097fb0c1417e8a4501322fe60888344941b28344a44b8189d62fe2580c31f13b7179430b45bf8b7e0ed431c499b8222053a4b2c1510336053245bc2b70a8614fc05781970cad20ce1c48656905f0ae415a85728f87082410d88610c9e1e6e06b83208dcf082432843c783c2074404c4137814e02a42eb412b83ba0fca093c9bf045a17a42b940e181be20643e1834d024e17ec4ed87f3026e014409582db04ea080407086050c2e1dec47089b30f8504ae09380e10c0a185c3bd86e90f86037c40c89a7105a191c606412781be206407085f30c0a04dc02889db0fe61f0c093882d071a0f1c45188ef0c522ff45ed861702561dec19b86e9044e269c16d8272878f038406f8819024e20b41c685f3026e1f0c37083d902562ed2093c9db0fe6049c17f86e71011049e06f8819061603842f9813700a21f0c3738809024e0fcc1f8837706fe1f7406d83210d761b044518897117e089c1e346e781be206418580e10a9318144c888c6824f037c40c830b01c2181409388b90fb90f1e4ed87f304e609ac2c485950402266c41d412783ca302a070c83d01be206418580e1105a190c3e188c10d76228c4d88b010c062aec4b240e19702037c40c830b106620bc3cd80df1032038409b80a7024e152445b83c68a93274c3e143c78716187c27384f117dd049e07187c281c304dc4ed87c301be20644198c030dc21b8c37388a311521cbc1e38839038a130427685490c3225f42a180e1024e176419980a907120e2c02c4c038f861e745c0c3c710711e760e283de878f0f3c32087c301be206441a879d0616230435d88a313622aec41b84c5078d04de3e180df103220d43ce8137170220b46078c03106e131418588c111161b944d3883d0c820f1e290863b0c6e12c41e381a71521303e5c0882d10721f0c09b81c509da23e25c0c9db0fe6302c2cc8b809817302c41c4c0d980a20e25c0c7c301be206460084c511be20da57bc4ed143d295e18282fd0c86256c1f689ad0c75141e2c58af6826f300c41b8c0b107213143e180df10320c2c460888b0eea1aec4518b01180220b452b8b81096203dc09b81af07aa153c19984e30a0d295e3208a5698171f0c602c4ed0982287a2a4c8a9112613b42a48b5c98071f0c06f881911bf12f407f830b01c6237c4604b0193b62c0209bc7c301be206418580e3026d30063238602978f1c8428c49db978e20ec2c989da845308ac114889e84af095c09e49db81be20643e18c0301fe17e46008bc710760d4425e80e313fa1aec45189b1066a276c4474c03978e20ec3e180df04a6049441b8593099210444a58b6d095e003c08fc1a9023d2f1e2c680df10321f0c1a880e313fa22645e34c0181be0c2c40c4bf1899e2fc2484c62b121214fa587cb0f0c512fc63208602961313a447f44b58a42131425a4af795b216cc58749ff84aa1dec30c425586160d3c37488e10da209541eb47c398021fcc06f88190f8620b41a7830b0b22084c3a08b750d82178457b47c398021fcc3e184d501be20643cd883317e220f432186030b2620ec1a5830b042617dc1168b0913b21cd445188bf066a064c4ff4bf181be20643028c010fe60d2c5f84c019806301441c87c312ce01b42cc84d501be20641858c01107a190c4168bd906921dec470831f06420804068827502a20b6c604c1af11f1300660180df1032181430a877b0dd2238460080df10320c2c3e1806d0b321354604815101a20c94100827505fe08644044c098f86259c06f8819061601b42cc83e703ba09d43ee8201180f039c1924c01905a0d246004c03980630163e189670b32135460286410c8e20f4416860518021b8c4548616980b037c40c86030c8e0d244164c0389da20e2600c0df103217cc302838d07ae30045fe8bcf0c51300616d85f312920c2c3b7877b1146238445f831f044e2ffe100826c97fb16542d9883a97f713b430c4bf98c1218625fbc4f10c3d2f265e486e284ab0cc412a831e97eb0dfc0d783e897e70f5c1ef8bab0712071c47f4bf186162dd2288c2ef038e0f7a285c5110a1623fa2bdc3b3127615ec19f40d593ce195c327886101aa0c825efc213142e1a94443891f17ab) (ReplayFast.packedGroup 6 0x1fb41d3850f14920d02574c0dd15d21c444a188e10eea2fec548c5e506490bb617687db0b32180c267882704fa1324412848115d2250c3ba871111c203742768119040225f419242ed869a09f617687d504fa22a459a864115212cd613e88a90b32180c2678a9197b21f42378c3b3067e0fc411e83c684fb1cac13e45cb87660d6e31d83410a12292213ec2ed0faa1f343c5811905b616641ad87d304fa1f141a487c1048209cc03582dd945e0cfa13ec7c70f9a1e2c3c487cb04020b6c2cc86430c0612e426784c90ee21f443e78c4f09da120404d806b04e6256412087c10616187c3b7877b0eea1b544708943064a125c07384030f76230c1e38bbf0f7e088c1f8837305ba302c1bf80e108de182c1af853d04fa142a1adc11905da1f54100859906b61f143218603099e1f445c5851486b708041a482eb0f821efc10f821d0eba145448687750c2e187c30584f701c21eec1de837517350bb62cc8c2f02320d6c3e086050be6080416d83490f8a191c3e884ed05da1efc10f821d0eba18543b7877b0eea23bc34a890d0a2a1f4c2e5896d0c522cd43e745cb86fe0e5c070837106d22e6c1f481530f7606bc073816e85db0464617835b0f820d243e286470fa213b430285f30f8e1e243e5820105ba0bb430a876f0ef623bc470830b064a03a406c86f10c9e156c2e546f18be62cc44f386d38a2618aa2e5c6150eea24342b4848f0ec114562ab858b0ac90d6e3e6878b05b61664302851506b61f4460087c507a225243b788ef15b21f4c1208343067e09cc2c081a700d62a421adc5990a2a1814194862104a614c42768a1d0c2a0f3c3b7835b114a1b4c3788c350b9630c43e74c358a6218842cc8c47097630c6575840d13ca1f4a617c5990c06145625c84cf09921f4448487ce865b0d243e2425184e62564128411d8be2143c4d888ef0c5e0cb44b6411985b61664613826d04ea019428a811d0232180c26784c90fa21f3c61781178f9a01345d081170131172e302850f0b9530be3ea89098c0a143c27685cb92ba2de42e58b0c823317f408c45238c162fa208cc11d0232145416d859904da089c13a8c2712121f3c2cc83cf0c86191c3ea87d10c0a143c617848109da148a617c7cf0faa17c42cc8c36823304742cc82db04ea01941368227184e132408c87d318621f1432186470faa1f442768b238c0a317a4a7c5ef154504663e68241047608fc08c875c921330bc3e24117989e1f141a487c10472253c08b875c8a471854581876e8777045c04c425b8be2181428784ed12da24243c0813111262d8a08ec59918ae0b6c613826d04ea096c3108065009a04746258c5b047208f4120809918b230d4302837f0776148c070418f8b16063a291c5f106aa0c3442584810aae2c8c56c411d809a166463084cf1872312c11e809918c604742918a2298c70d544234c618b3228742648c5298af096c28a859905b609d4032826d184e318430184cf0992318c1a68c671782315c3ad4bc1809a08f4522809917820fc2633c86916ce2192630c6470b320b6c13a826d184e3184631c227047208ec6314c65869a2092631c34d0c0a209c41484ed18bd31863238065009a166463083ff002a0ff42188b6708fe1d1c264842098c3191c4dd8c5798ae1814113834d104e13b45b388250992046411f882918bf1854624c5ef189104660268251013204644a54b678c0a2d9a62bc34d104526ee323804d044e08f41208c5508d621a44368c570682284c1bf89bb10c9315e2f780f7023603d44324c55948a315212dc5150b320b6c13a806500a209b40268c2704b6315c4388c5d069a20ac11c823d148a315438f4c5d86aa213262bc59905b609d4032826d184e190c62b8c5b86aa211262bcc4b047a013462b809898970d546254c5986aa1d3262bc23906aa253c08b874c98ab30d404c425b809a166430184cf0992096c5d08c51189e314e1aa8c1298a311b42358636989f02644ad83f1189b067c31d425b90e221ec43b835501c60d345f3825b10561c4452283410cca0fc407b81af0271312e61e881a989316cc3a4c76f114a30ca07ac50f0b6630cc3a487450e321e0c07a84a48a2b0b6c2cc826d04ea309c6188514987f0c4c1cb8338986f1f143ea87cf0fa630043e885b30c0a2de44768c338aae162c2b945158b3230dc61984b90c06311c61f8c3d0c8630041a687d50fa217cc30284ed0c2a14543e98411129606a42574c478972310460087c5188b12f44234c419882310e26084bd10e531063e884bb0f9d30fe2cc804d186e30cc25c86031872026411f8c3d0c8630041a687d50fa61f442f9860509da145430a4c3d869a1f1261dcc0108fd30de25c8065009a166411c8c37047a026461cc42f08ce11a40188420986f30dc3a687c5022e130425e83411092211c0d58a22986f025425c8c01148a2a241a081170e8e12ec00a4c35822e0d02619c4b90f82206c60084c1104d30c616d8c270b3209b413a8c2f80ca01341aa83490f9a1f0411c823d04821d7404c87d3022e155c1a0894f03560eec3ea8a1301c218442f787cf061a12043338c2d8ede2522615c599185301b413a4c278b320f5603582748567071c1ea835f03ee0acc44f4ae383420482560c5ef0a2914d6208894b15c612bc089843f0a5914563bb86fd0ede23bc2c585b312f614d4313418f8c0a)))) (q (q (ReplayFast.packedGroup 6 0x179c13882270aee011c33f461b80ca005c27686190ef21cbc48284c1167e1dd44a18b3d0ede23bc18680e3143627d410085dd090a09c458a8b2704821ecc40a8657040e1942096c745022e130407083a7067e16643a281170232186c2648a89025a08f41828265124e29fa096c53b074e0cfc11e8241009a21b438b80990fd6309c09682010bd6286a30dc3a7068203dc19f8241009a16643a281170232104c479837309da0eec30c88750fce1dec07185b3037619945ad861b027210042378051084923ce1d38a3d0681230e3a281170232166430184b9099228ac46180e1074e0cfc12088f2947b089451ac0cf15c528ae1dd8c629187166430184c909721d1408b811911e609044d1833f009e29644618305148923ce0718be90a7621d2461c59911e628ac10088c29457166430184b91492045a50dc0e309da2cd2479c6f114a9230e6138bc08e8b09f431081170b321d1446184cf1802180c62d88eb0a8a09045b088e90b020cfc1a1804f077217140d388fb086a0264002840900d6305a475c355109523a61208581067e0d0c0d383c8918716643d8886910f20d54071824101be212438b80e11186132443984810be212e418680e312921dac3b787750cce250c54d48c39092180c19f876b07c62ffa13ec1170b32293c13e8c4a8e8b046429d4717874e0dcc1a0833f047a2ee418280990342089229dc5ef0b66162c28385cf06fe1d5408ec33f114a089c61941178b32045c3e884cf1802180c3e2864106921f543e0860512921dbc477811d031e1f4a08ec7d50a8a09043e7833f0b0217c452641178232045c3ea811d0c0a14c42cc853b0fa609044d18581082216b43e78c410be2143c24087168a77162c2d9841989da173c4798614823b045c3ea81190b321f042f984ed0c0a18543b7877711de047437e84c906321f4c2c588ea8633104454f88e9095d0b762088b60823b1f3c08b87d50a623104302811c822f13b45c48119022e190c3e283490f8213b430f87770dfa0c6416e85310f9a1e2c2cc8a410fa61454100865304da309c620823d013228bc54442dd822e190c3e283490f8213b408c85990c3e1dec3ba87770dd2250c37e831905ba12e452087d30aae162c2b189ef080211bc29d842b07b609944e843198f8e1e243e585990bce120c2428a410fa6162c28a85630b9e082410d8403140d0b7632187c506921f042cc8499063a145452087d2822f166430184b909921f3c24084ed1716045c32985150fa6187c2cc8603083213243e7848109721dbc3ba877712861bf424c849701ce0c6420087bb05ba0c1405e87c5084a0d243e0824109590b763e6878b0e8a1f0412082dc8e8b166430184c90f9e12043e6878b02320d2461e85f914ae256c1b9863901c216b430585cf0aba199a20cc41904ca160a329c4ed063a28d208bc5990ca61f4c28a820104da309c13a8065022d194e2cc860309921f3c24084b90f8e1f343c5878902321dc43a287c106920c2c61e8c4f0136309c30f82010ef61dd459a86b71286039c07480d9092e1eec20188c3177e1efc1b9829505220384039827b0ca51d162cc8a3d0c05141e3028506877717c41dd444b8b3209f21ddc50f025109f62678c008263037427b8a2b093104b606e84f713e904a62408129026204b45748a04825312fc276853f0e521cac4d888930c5e04a45b1425b88aa102207ac4810bea143c07a85b3044e1c5a08cc44b04b609f408c820105b60d543a28c5b01c60eec4268641109213042768a1b01c20ef419f824110962d9e28a873d121a30621ddc5990de2188432484cf1666212c12085450b0209cc1a1833f11f60b5c03583ba8e8b0b6c100874516ce2cce599851497730dcc1e383e896cf0b6c3a286470b321bc45b38869177221e25b3c6050402038c26084ed16ce27d23a2c6470c861664378887110f61d145dc887c8e8b13b426080e304021d1428a868f15411d16100870d112e145207ac5b30be230cc07a874501ee1e0c1a0837f133d2ee61208a5584e601ac52a4b678bd62cd660d8324965f13042878be715d32ee431749098822109a225c27d04b6312c3218a8d0c8e293c22584b9099224246324a8d869a20aa225c27d04b6312c3238a4f0c86046410084ed069a038c415860516ce209430a876f0eea23bc4a1890d16ba14542ee85e71052159420885c915190b661f482d9078d0bb62cc8427084201ac61d425b8b320b6c378827d0232080430184b9099e1324176844b04b6038425c8a49149f0d344134a4989da038c50dcc1b0ded096e6258373177e0fac1bf83ad126621c4432825b10d11bc6024804d04e5112e2cc86030992133c13e811905b6112c0708a4f18a5112e13e83550b32180c17684c9099e12e413e811904020b6c071830d0dee1aec36188b3089613b460d444b965e182c3d8886910ce1ebc43988490de212045b1891510f6112c27484050be2199c2ac8557062e21e4060824111f50bb62cc86030992133c25c827d0232080416d82ed01be286c43987e909020d5407184f710921264527871101c2238437b4a1b8c06132410082db1492286c0708a4f0902318a50dc6030992120450d87e6949308045244a4f874e0cfc1a083f107d607ec0cd812106e200141114a498c0612e45748a4f0fd61f9c383871106aa038c2fa89b111c21f7c37b85cb01c2) (q (ReplayFast.packedGroup 6 0xdfc39f873711c21e7c421883f10362b844fe4c8988ae060a643c48101fe129a642c5e90bb60cc2545c37f1525279645288ef13ca2c642058a8a99070a1c1ba8367001a001c0078365167a10d4204842b09aa23ea59ec2cb0b892afe2648abe915f2cf406c864e84c30a9410085d704c211bc4574b1b96362bea640c737109931fe44388a918fb27f430a80d109c6061239bc591181e1cdc3714c6386ea318c549496b801a1c2c180896a98f70a94100856498e3286c638884c9437181456c8a1b0f0131e64028b33100531de4258be790362f9c57c4c7593fa20a2283c8050a0e200a639c42b0846164c2094c71981e1b8c637c91f15f131b63028ad898d70bc44004c698c0a25b2633c801104e316c4244c65861627aa631c287001a25bc1ba807f00f2004c499897506da068c3b683cb181a0b5c15185a498c321d4599887686cb0b241b24c5f8b22162c4014be786162f9c4df436590a20f2a122c1fb03fa0914555836498b70d3c1eb890f0e813166320881698af2134320884898ab20ac320882698a71f4432087d4989f0e5c5584acd910e22a44be832091fb10d447e40e581ca21824b7c37502c625ba34ec2f305c22b3211bc69d046d312e1d68366988f0ea41b54c3f8b662bb261ec4ed16bd30ee10b8860983313b460c4c39934a0c9a61bc30d0e2d30d61078924986301f415746278c560b0c3134c2f89a6180a3b9c4350ee5309e44988a91541306610c8c0b8c161afc37b4bff850a0a925f7c16306d12fae10882030ca11a5e34b81ca97d30dd41b44aff8b1a2bfa5f3c6d10e7d2e5e2f98b9695ff155c2fb822d13fa2bfc2ba4bdf89de039c24084bb14412f060b184e0976b019c0a4429d81160a7207ac4bb01e906e606e81b896f316445ef4901869a2ed23a0c34b0e8116ae1aa89988b5313b430286190ede23bc5bc84bb136212042f8850f09461de4397896d058618bc0c98465008614fc29e80ad0cae1bbc2d9840e8a8b16a421a85aa862f0fd418b43a196560e82261c2f517dd121e2618544820b121c0824351888e240212bc35104ad2ade1a88ab6916f3144627449b893622da4e9c35513a52e961bb8ba4974311945f5450b88c6142a114c0450451049e2fb8126971f17cc5c748a186aa2282539c46314e52a965388aa4959b118c56648f5869a23d25cfc00b18a92e4e25d8be8960b0d54582436586e60d92557c791155d24ae291892a9343132c4d049bb801a26ea2dac2e10b69237e1a688de968f13045f349fd869627f21acc359168d29261808a4896d717cc61f48cb86ee232a3b4c0890ed11d9602787648827013c2094b6786ea06140c0807d02c21c7a5b1c3d707be0e0c0e38656953321c40048a9892f301e44bc420d8906121432c820c962b07f4126420d8de61bfc206820c91eb0c2c07188f5066906e627b81b895d70a141b346a984b21aa418f4ae98196053a571c96502452a7e144836c83e301b40a8842903e2053254dc8b50c3d2a66438801300221c7a14ec5c308fa154c2a581e3111901de03b8005007600bc14e8297053e0da405f845b02f2059a1eac0ad0156174a182c30507a929561d3833e9493087c54c4417896e105c2584a1b923e145247dc52311f5274611e83b9067d0bb65038a1b0a6218841ab89d11006164c17687ff147b132457549d18b6617bc61688a511de30cc113860513a22b62515c2190a29286e09281168b0b09042c24a07824a045c4f642fd87d60fb417e83c693db0d341ab87f093c708ec2c049bb801e27b2493c343034e0cfa47bcc5b0f990cb6625832c91e70ef431c48c38432278c28a47458c3a1dd44a1890d16d51c5e10c83248cff176430b45718ae21732196c32d0f81148e025804d068509f60dd84f311ee150a096c23d07860cfa094cb7b0a290176180805d0233087c13a411784fa04b408b859906aa04642918bf10252212430183b309921d12291cc5d089621ea094cbf10c86212208cc27d022e0d5409681190b3204a430185230c86290441f879f108623ac07184c109da19fa291c5990a623174437885f0f6e038c26084ed0a4621dc575887d0cff162c5b386530412086c4f785e3090612142388a07083104a608b812d097213240948b9f10ed148e5f389430eea120427687b910e22514070871702621fb2094c4c90972045c13e88c30c86318c0718523067e090447585f502522fa4284867e91871324298811706aa09f43a283b318251d163a2863a8a470ef407080e30a451d1619f83410c722e8412081a90de314ac21f85c28cff182c31f80e1067e0d04120823d146a170c2d1836e84fb045c0968a8d0b32312c321860309923194240827d01c62e4c5ae412d8c0a045c08c85990e8a04b41a682ed104a132407184ed0c2a1dbc3ba88ef12862d742ee83190c3720a42bbc58b077716cc5c242ed89820eea096c745118604b4132c5310c421922096c8c30e8a045c09682650b3215dc37884c109da0eec30c87751286038c212849f040210041368c2704ea08e44dd874707fe10c426482ec8aef16640328275040210962608a4884cb0bfc1f1857705fa0c1426085990a620eec19f8341009a08e413284250236219462a442587fe10c41fe847f084915de2cc84c109da18643bc872f167e1dbc47788a507760194482861b0bde16cc58a8b27061a038c50d89f50402) (ReplayFast.packedGroup 6 0x15fc58f408d803e0dfc4c7846908d6110c2578865068217c407b8b2f011a21a2221c98f10460c2c234846b095e2194221886d0b261cda221c0ff0aae2e3a00fc01f046f11a423584c9095d0486234846b099a12ba00fc98f10ca007c43481210f9a08dc41180f592a2164c07a886c846f263c4a8859310da1c24473899e8243219400f8869097e263c28785f1003621140908823046e1e043c288a90e32110c41a86110c2d110e432895701ee18ba11bcc6910c90486287830b0d9d007e432801b108a10dc21c846708d610bc46487cd003e023441189eb0d92221c267855303ca1f9406d89fc811b006c42288c9003e1f34432898f097a12040468835086e10e4233846b085e2e8c2218b5e811b10dc21c842f074e181445c87e506e607941f6401f84a6025c04a808d08ce10bc186830b01c2208c52a83a706820484002800f00de093420489368037263c00d85b30b1e2f8a00dc9d906a60bc442787a508ba1644302898916f22dd44f8801b003e21840548afa8037084c1a982f1109e1e941eb86e30dca221c353831f064e285c13f830f06221df400d864f0b6e08da4ecc2f1131e0e3462d498f98a221c2464c4d311911706235846d0b8125be08683428f53082c193478f8f5210dc04a808d087210bc1eb83d905b606fc15382af0fca01f43c7466b80ae19ac32b496b843e30c2220c7a9012a0234220878f043a0a9a189c313189d2376287896d17ea14fa464c1eb14e121761a589d88e6f11a4236857e8e17084c1a5825c8e130d2c533469d8b52219233bc34906160e3455845c186fe18fa1e5c621079516ee172820b0521141e1a588c88887138c3f281e50aa10c5618a80f906690bf6109898715f10b661858349055b28ac10c898684c328ac2c58aec84b70dcc5df893305f9093e1858349063d091649389d10131065612d819483ff064c09d41f3987e14520cac37515160dd4631828703e621744b58859032a10d42e081ff049e0dd410082a504260912127cc790e6e093a0ffc3a703fd093e638884a83e7065421a8375001a001c1438c63001e07cc4288c4b05562a1422985c103fe24cc0f080bf030a01a407841ff850e0dd4631800d10a20a940fd82d883e706541ba800d050e318c0f9826103fe24b4127821d12d60ab40af8c88849f098463181f30fea0dd412741ff8e1607fa130c3751525091616d850683e7084c1ba85bb1516308463b419586ea318c143800d06da057c4b58a9306fe110c0ca87f510a2312c12282a5100a200c1008a1a832b1644109844306ea2a4c1bf8287032a096c4258c7110b230845f34195801a25bc009837518c60a1c549837f0b3607cc4288c4b048a0e9c4998195069620a450d882a832b078404d81950a2a31ec2b5886b1052216c3d9887d0bd2176c2f08405080631fc36486a50eae1e0455b82610c561f4c34e867710f1065639f88e10e6a1c24414887d18ea18140ca470991de228c5338c6d1055110e1ba8c63050e0db40af896b1526110c12d824f879e07fe143880303fe080428a8c790e7e216447081291846179418f41ff86fe0a1c15281ff181a0b6c12788590a0d110e1ba8a9306fe0cde1098736842b164410a84050ad50cbe19b85df065d096e46e8213048a110c3848c2311ba096c4bcc59114862624184c2a1092a0c9a150c6c11116225c3ba89b884b723741ba828718c6096c16d82a10549096e1ba800712de0a1c631824511ba1644221881b06161c2461182a1054a0ab40ff825b044e0b1c52f830901a202e405a80bd030a115c27f8937899e164c21542a183f60a8246ec2450e12110c611837518c61fd43f8830b0e121e443fb87fb050e07cc00688dd100a0d9c1bf8975013624dc100831f0d76222c45186e50eea0f5c1ec86170c3e2fb433f82e30c1213d43e4818911fd24de15281ff05b6089c1eb86e10dc6228c454867f066123761858605071a17cc5ed89490ede1dec45188ef0dd223845cb83310c522cb41eb8895063e030c16082f5004e2aba221c2450e120dd4143885910ba091c2218acf0b260b2c2c18309082202d405e8c828ec71024639444386ea0a1c1238c6308860aaa150c245054119de03489788453091c19f419586160d2c2c880d102fe054c0c284e3054a080430a8c7f0eea1de43648757121a2cec2b58c7b07ea00a42ed85e7190a26f419980c30cb208a420181950cee1bfa122c8dd001a0a1c1ba8c6310a20aac12283f307d21d8c2fd858091bb0dd400683c707522a4a2a6c0e309da130430a877b0eea23844a189f686cb237409d42a186ea25bc1b282a1126e164c2c085830b421044009845315260a1c1ba800d12de004c54285ad043a318c1bf82d70b8a263c44184cf0a99263e2c88c1305e2319c2e787570832247c2f08c7a926f0a1c1ba844390b2164c49b858086cb0dd4006828718c60aac4288365050e216410082ab05b6110c59e8593169916ee545873688b71dd42f4890d0ac9110e42c859114f216941bf85ad1902173c3028757161e247c4c74365843a0a1c6318375055600344288b1108860a1c6318375055600344b78013152616ec1b2444383e60dd41438201001a318c155885108862b842c8821d06ce0dfc49682c90e6e0c2440d80b5017a31f42b5840108b62afc27e8c1298fb1cfc48688e10eea31f2570c5910bc2182430383670aca))) (q (ReplayFast.packedGroup 6 0x269c51bc117184927de025804f096518c622e892a89e313c40928117134d15ee2088ac7095e18c4243864889e327dc2a8812509e20d5c4f68c25135220142bd84ab0c0528be2c9860289e313c44fb8a1b8b262846264860293ef04944d38117134e0d5c2a885dd0bb220143ff84bd01c627644fa84ed100127662c98bf09377219c42b87af026526ae3c78aa4935330943218804934f17642ef87370c2d13c62788641180a267e22e880089e3154427888049327045c495489f913e220a4c7c599100925de4ba8c5692ab255443e49758c8e256e321887a92ab17d443b493790f217dc413424b83f6092a499c40118e5244e2fb87f091ef23dc489492d908e17d4425492b900617d43ff492390f217d443948f78bee23da489c8290bf221d2484c8110bea205247bc5f51049096e10c82130fdd047e08f84ae8037006c12d4245803609120cac01b032923ae00d892291cf006c5dc48d180362ff2464c01b173d227e00d8ba49137006c52b43c780360f1a441c01b161521c600d89aa8013006c004401180360042436c01b13251ae600d86b890d3006c536485180362142009c01b0025219600d8a36909f006c5224845803624b241ac01b145d208e00d8974901f006c4ad47fd803625523f2c01b14fd1f3600d892a8f4b006c468419d803606723b6c01b0ed91e7600d89328133006c04c478f8036220a3c2c065080e24223c0c81b0bee212a3bec81b0bf2211a0b4c17f030a13740b444f181c613c23a5c07f054a2a1434fc037030911e63ed85f90fcd017e02f840708f210aa2ffc0e306aa27522a8c5f30bfe15442f8882501c6131441384b90bba176450845518aa217cc2f781250bbe17fc41487f10b2a1a7c600832d0e951a7e2f985ff01c617742ec863d104d17fe2a885ef0bfe200c34f844b0bde177c475874b92921cde45a88c08d3f17bc2ff887901c617742ec863c8bff04942f885510bfe1884233869e8d9f02dc05e82728d3f04942f885510bfe1884273469d81c618f6276898316b917fe00d87ff16c2165412089bb009e23ec567833f124e001416b8099182201ac111830104e517062ef858594a60c7a1f2c3e50681097611386c10cc209722a8c35708b913c62ed85df0426164444d832289cf164c51e446d91aa0c8a234c5db08d111ae2c8856488d3164457a44678b2613143018593090d11762ec85df16e911062c9891288731a7c57d443785ea2d12217c1c707770bd41ef416d8c220d82090c1dd1329006e090846908da006c0b6886c823b03fc480401b823a211400d887108da11ac32186368037162c2ab811d00361e9422e8605129217bc2d98b3307761dbc5bb8219114a23bc057882f16322b640cb82f682db16542bf412180361ff208ec12110da047421c8822823b047441a860b0c2e1dec47086e90ede1b54186884f0f4a11741a48381115622541278b5306c20bd417180270412031444f4121823a20d430586170ef61ba4090816d08d611b421b88690c8218f4217837f135110de08e88350c16185c3b786d502420c343bd86e916a61ddc37e88e10252082410d858b109e1e9422e8997086e1f343ce82e301a910de2c5811d106a182c30b85570eea24342b1840100361ff42338a328243047441a830d0c160f3c1a488f71046048443285f50aae185c3b784810ccd05b608e883510e21104572411d82da21c421b837f071a208c438843910da17bc2d98949023a1dba25bcb1d186511065e78870886f05b421b443980361ff4120859514b110de21b882310e2181400d87fd08d211b44a4876f11de2b642c2886c886f21c430286170be60d24302876f0ef6228c47786e911c222fc31489a7049e225416082f50d9d10be233846b0aa6154425c84d309c6287c3e6416d88d211ac2368aa710460d2434e84410b820f640b685f918a221943208869096e071408787cc82db11b42358aa710460d2434e85c107b217fc42787a508ba05b444a8977111606243ba861f18a2190443484f109ce130a0b6c46d08d62a9c41183490d3a11042e083d90bfe0bac40782e305ea05b430f876f0ef6228c47086cf049d05b606881af086e10e421784e302da1f940b0837503011106236846b154e208c34e85ff05d6203c16d834908811b3e0138349109e1e9422e83d90f9222fc06181890d4f07d444f4441885e188421c898f0b82190443485a7085e10dc21c83d9037e1f941ba801b0ffa110410f878e8d3b208c1a486e10dc6228c44388a9049e2254628867f069217040138bed109e1e9422e87c9117e030c0fa86510c8221a430b860917ee1be22ffc3490b820f5a27cc2f107ad12fe27c861e88b707741f440e581ca0c9a221cbeb10c2036419042378c0a2dd200dc01b012e2114323864310d221c404a835706961f34411869d024311a423584cd150103d65f586f8812f0d4c04ac591011b084c00fc2a11602116c18f401b803621144c7801f06ae0d2c3e688231192048443480f510c9007e4c7801b108a02343e688c9024221a443280f5131e006c422808d0f9a048443285f1003e0dfc411839701c225442c4859310da2e342ab85b3045a203c2b983710e960fac35582db04fd02364c7808d012a025c2678868812f208c2f984c910ca03fc5974095812a08dc4324095811a049400f837f04a612842348097012a11b42ff8341067e) (q (ReplayFast.packedGroup 6 0x267445883d7042206da255c5a90ffd105607580ed0e8d0cbe1728afc818f181427686190ef623843b788ef063e0c9c063830f01d2193c32889e715f6144c33c41b781b206da16ac1db0f990ace007855084cf0824327424d84822344139414583ce075404c4007828a13c4159832f0a6a12ac16a84d3185e07ac00388f70a4228ec20a8552800f134c0f58c2f076618d43228523068224ec19f8267059604442e1824d013211f421a800700d21d8a16ac145056612ac26a84ab09e20cbc29a860305aa24dc27685890bb2259c293891285ab0ecc1a0893b067e18ec08a811105aa1bc2255c4f1065e17d42be8535095613c419787d30bb2180c2cc8a77025114d652c8955144a133408a86030a460d044eb8bd1109d106e0ee87e8865f164c4a88a1b09e2106c19783b30bb6176419f82410f7a29dc273c59116f6159220dca1b09e2106c26a8a2e856705142788643056629644aa8a25099a0454259804f07cb0d041f28bd3109d0ace27881450c86191c1598535099a139a29ac4d508350ace0a282b309e2190c32385fb0a6a139e27385c08a4f1cec4c94441822a255a159c6470c861104278841b129a17ec29182b310e1110643d85f110e50ace278841b03ce17641598b9301a2105e0348150856713c420d81e70bba177c43b84ed14de1dec3ba806911c2250c0a880d1064a12641008213060a307a0f8c527178105160f88417056611043c084f10afa23dc33f87770dfa1dd4486877b0bb605141a488290a2a162c354c2010ac630ac20082db15a228ca0a2c06d0b32238426685df063e05141008947185515f63e085f70fa5110615981f109e2165422087c50efa133452b4441856607c42208416828b27dc2ef86e911c20c8418f80d1040215ec0d783df05b609d40338145147915ee0a581510226019c04c447987120b8c1eb4441888216542648603088213242ca857a88831654278832f0bb201b426a8bf10cfe1dc43bd88e108820d243cc882508f22e4c413447989e20cbc06880e712ca054423c845d83b60262220c4f1065e17642ef88b9064211e406888d712ca05340258098865f1f042fc87ce856707c461182b308ba244a159c1f10566308c2ec85df08820cbc5ba87f4865f105c0f882b30afa308c419832f0c82267a197c4cd129603dc11385df0d521fec3fb87910fe219fc3b7877b11461ba4470832f085e2eac190831f0712195c013820901b21942354c5df04260bc42c886a89067164c26686028567308c22e82b28e8b2fac41942b38fe217e43ff41f1882e0acc0f887450b3228423a2c1f10e8a13345e5474583e218842788c530bf613c408b85d90bbe13b430c877b11c20c7c10088c70f7e148c09685fd0c6301ac18082748bfb026441a8a8883e313c431885f503e219044b341f189e218c42fa89670bfa07c2203c523106a1ff20f8c63109e217d42fd841300da282c21489190072101c0f888d708fd18c631889670b2a2902318c595022e09042ef867f0ef6238418f820104e230440248835067d0ace20b82b30c6215f431ac4c50a42045425846318c6a24ac49683530c6118d620b89d90567105c15986350e8a045426689c10a460d041e1883514e209323a2c4f10bb2177c61287d114ee1d1231ac5d90bbe24ac49688bd124517d63e785f50fa50ace2c98417056615f426681150c6a180a159cc13082e15f454285d909aa0acc1a987ff10022e4c07380d111ae1f5a542c523106a0cfc1a082490222026246bc069154d1d162768a84856717742ec85df08ba1fec3fb87910ffe200460f867f09da22e45c9876f0ef6235c3a287d701a203a406c86d50dd2238420088c7063e1fbc1008ab706fe0ef41eb83d901c206de0db82b2956f148c19f83410492091c088810d01321c74034807900792ac60348098954f076c0a84a279706185a20bc417144a253427885c1099a289c2ca8a578af6180a513cc23144e11744024a27984617cc22e87f0944b289c2f785f31051253651285f30be220922e0c7d50be61f0220bc4170b82295c269894d022a148c545c9c1047a1e94525494d89a625542ca824101be2d840ef804f0b0e0cfc493806d05ae02644a681510b8a1b3c01b8a81886a10245194a5789e2296416e841a8b8313c42e08a57099a29b62cc8a1c94af13c42e084c909e2119c52c45c192aa106c26a84678b2a287220bc5d9082e1fd42c88b7b1325105e20b85c11009105e2f784170b82200a20bc4170be2119c3ff85c186a611722bec4f10f7a309422e441b8faa17c43e744178c92295c20b857d0b822a0220bc955099a045430184b3009e27041a0841708360b4c12681ab001e001c5d380988b8317642ef857d0b8229b2542cb710c3117062f885c08afb133408a89c10c0615f42594a81909a17c44234a7f822a12cc02789c1068212c416981ab049a0264538c00f000e01a45d34a6d900a21ec45ec4ed06a618643bd88e1117917063ff887306a613b410985c094af13c43e887d5184a295a4aac9550bde17c443a4a598faa17bc3e94a5789da29dc2e045878b0e1d942c04a5384ee0a92522c163134d28f604c8529096126a611e8098934f004400480130029264e2ed8b868aa3091c47d44f1824a269c08b81250aa213c44d38357132628f42ee85d913da20144d483b301c625cc31e88009227244c4014a3d824a) (ReplayFast.packedGroup 6 0x119e2ff837f071a0e441c787450d16031c3d888270ec6119c19f8879044e16cc3a489488ec71ebc42b886706aa20046358763040608444a4877b0dd223841ac80d48f07221c566832109d2207a3b1c60501c60d544d986bd111607043ba8a6f16822fb458447458bfe0dfc1c684ad0d17031c3e887c10b5213b43e78add067e1f4c1138b228bff17fc06381c701c60d544dd88010d16209c399c9a511291a2e30287b108ce21e45e78ad88bff031c0e384ad86aa3012233c2410b2a2d8423384ad0489071e3e587c70f121f4430284ed14de1dbc3bd88a311de1ba447086290c562b6460785ad0a261f4c3de8abd065a1f0444a80ab049d07164608c3b136504260e284c101c60d5445d89d30dc21b8c37285e50bd60c2c187831111de221c449868b12da18ac4e689b305be071c4ea85130056042229ac595048209b2288cad90c521f4c2d68abc87f30c4429a42ef90c20c7a16fc3f907ea27343e341c7808617fc3c440c7818e21ec276872d018e21ec0e384b905be20ac426834910de217c3db87330ef62384127889501b21444177473397b221ea0e3c0c710f613b442682df1056071c396c6e30e4f22a430f41c786920c2c276849f0a6a21bc42f87b717562f643b7877b0ef2228c470872f049e225410480ab0ca20e2432b81c709360f7a288c349175614443a282548d9b2a6c46340ab804e1f2406180aa8d4f24d412746858d0a223a055c34907ae0f6445f80ab056a1a9a347c6e911c20f7c2a889368d0b1bb4207468184020b6c615467783660392137c21d047609ba31ac5570ccd03964f386570f860392316c06d12c5031e4d480c68c4724344a18bc5092d1836445824e8a6f03a420289530a35127e07484050a36235424f453581b21c9a28dc0e91739106610f821d0eb50e7e17c8bfe818f031c16f88491002209c1c682550ef625220b3c5910c2a1a3c5f0412786ce059c1b640c7818e0b7c093812510361fd46118605061622e4276839d073e1e7c41f88430a36143431282130b22106430a82f30eea2cc44868b248a3713b4302879f1086084c2c886150ef61dd43bc88e1121a1cbc4fe856b0926146a0dbc5b313ad049e06384ed0c0a0b7c3248127108e257463441278fea206c61081271066212a093c127036d041e1008514818f0b7c063812509da18143f8838d184618643b7877b0eea228c47786e911c2250c5cb86770cf218a41ec8535049e0b040e3853703ea041a2e0cba10c1a18a2083c7910ff6195c34284a7155e041c0748a5a894f0364565444380c600f2063c0c70c6a110c06341678346059a221c2df104220743cb85c0824f110c09385e5137d031e25380c6824f16cc2c78ad9088623b409344a7871a129a221c6cb0f061b34340822d0b1e188c56c42e582c22a7c00841b794ce16cc36587830c59031e16f87db18421354396850905be143c4128a5d0a2613b43028821103a1e5c30c877b0dd206dc5a780e105ca201c0ca875b002e144430284ed0c321dec3748b4f11c2195c22180c68e5b0b7c61082df09da1814410881d0f2e18643b7877b11de1ba431382130a22031a393c48514411c3648c803b084d18d61c6834f037e13bc2b745d581ce22522b7c8ad14dd146e29f86350a79129e30284ed13fd0b7e26a895505be094c177c98f14390b7e26a8adb05de255440284d510f6213443787b7065229fc43b84bb05be2554402884d10fa014403483530f720bc41098a170d4a221c48f899d145620f43b6881685bf0b7c3f642ef89aa2b6c4aa8805109a21ec43787b709aa0ca425387ed05be12ec53f887685bf13bc07381bf06a61d8c371872b07be0f6447882ef05be065c32d87510e4e0c345ef8a210906146a253c80510fa21ec4ab8a1109da21dc25d848106a6129c06880ed09321c7c38888e1116220f40ca87a9102d129e43b84bb090216340a881af094e1c544d888930e52125c4998542894f053407b887709020d4c253870d0e661cac39686ab11261bf424b840118e611bc178827f0ade1752386c48113b2125c386889717c1284608a82d493b310040a6815101ee06bc2538543081611bc21149d7914a23bc2b985e116312706086814c93531354536499f807224624aac4d514da255216ac2d5029d264e024814c87ff03b41ff4957821a03ac0a6495589aa2b6c4aa88010c0a21e41098128926711bc499495589aa2b6c26a8a7f0956135453f82130b5231823cdc00f150d17061a98a190ef61ba447085c0836f0d4c1c381b68b8317042a8c55106221e6a2e0cb4f0afa0f642e083de929b155c2c68af4928f04540a6814b01661f3249bc2ef0cad0b9630284ed0c321dec374820b05ca071c06341b7861a1ba447086d7036e0f62272c50d09c924b610e826b05f20c0404c492b9456205a494c5a910e9248e07680eb0029244e100832491ef018407688d10292073c04c48d180ce076c0a4445d839e117245ec20104e10d1619e89a90689188e2f086230ae51e060738bdf0bca2e4a3bec34315ce0d023b1c887112624a2378c367067e19161668b148c6b02b40e445f5814a1a5a2f8c0491561177e005816114ca02620b4c169034605fa172c2e507bd057627780e714b503260ae80c88b830bbc57d457d836606f432b455197d6039229ac3911751149e2308ad689e3010c023888f0f550396072831e836f))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc4778b2b0ef61ecc42d8829046b0e340c6c1b3031905c630289490ede23bc595805b00e204242988621079e148c0b8826301be09043c4816b067e0dfc0c6417182e21f4a114c1b50e890626302807112921dbc3bd877511de1ba4470890d1656062431483d707b216dc2e482f5036a04d407189b3112a086c104879701a906261c6838f07221e5c40e818883fb0c2c46041f98f66216c0c4c9b31182086c104886101aa06241dd418f80b6094c0c741b38dd223841eb83d905ea0b8c33b418f8b1616cc3028949166615dc5bb876f05ea0b8c22f88a511de2a8c314804503ea0e340fe4189836a2ce204dcc0f121e26ca02dc07100b6026c0c487fb0fee1e44302807112921dbc3bd88ef0dd2238431488bb118226cc2db81b503820c3c10d80d483130e441c789490ef61ba447088c113660c3c188821b086e2aba097c1f90469026e30282f1013604ba09ac3f507f6158a097c3d300b60624084853100e215b417886050c2e1dec37483df06b21dd448689430d560e441c7838d0b2208144f8812f04be011458d412f808204d409784450451016e302805b0ff60bc404dc591031d016e0c48071021214c418487910f7a016c04d8949031b18143b7877b11de1ba4314867907ae0f642db818d05ea1a5a04dc60501ce13dc45c88d30ade2b342f5830f06221dec3ba81bd03661b8c470894307ae0c9c24e82e300562aba02dc4d30fee1e44302837f071a1fc42918341067e04440868249048e1c7404c87a5002e026c02d8afb02a203b43eb886111710f4e178807117920f5a184c071042625e2166c4750ba50b160158860845301544ef418f9656238c2234189845201c4302818f0fe21e443fb87fb10060e3456c87870dd22384368824f0f920f6444a8189015508ce4548bed0f0507ce2c781f284530ca4310818f0f221fec4018c790c0a15dc104894905ea0b8c3b788a511de2a8c56c81fd887208ca0c7cc5f00e2084c4c482370612283a067c063148d01c61aa810900e2033c0c782c50c42134c11485950c0601b424382cd069207f21e8c46f146507f630281090f2e20743cc89490ede1dec3ba88ef0dd2250c33c86290b5a16c42db8581047e1e940a880d1028607f407687da870f300c24e418f819e063c1a48828859b0d2441242c5879e0cb2114c0cf079e308a0fdc2eb0b9d033e0fd80cf021218841e7822904c7148c12084d301be16540ef895100da2b3c0a888e904e62cf45eb8245017a2a02114c1fb019e042429181718452104c269859900da282c3868919185609c401c82c702e108a62698115151507ee06780710212148c30281fb06a61e443fb859312921dbc3bd8775134223bc37489430ffe18a433c85ad0b6216dc5678b4d0afe09240b880d103fa1f5c07583fe83fb120427b849d080629cc0de82f507b507ee0c78353100505c626887a50283052c0a881110be1033e03883cf184a18145e78510819b13a430c4071870e03841e883d3071a0dfc08483cf00e20cb43cc8c2309a603340fe80cf00da09cc0a887a503be0b1417c837d06cd033e067820103fa03442bb894910521dec3ba877711c2243437e83250bd216042b485ad0802174c2378a30819f07f40368270819b0e34269879906fe0f3c0a08263019a05440a687a503be0b341b78367019e10641be40cd84c607ec01b81430eb61b7c066836e82830e340a0817083fb165430d417189a61e640fe817100ce15dc414823f04761e9404c8a610eb505c6269879902e107f6269879900c205c60a887a5047e186a0a0c38d0c0a0dfc1e7814100da0e34269861b02871e6411f823b0f4a2ba43ad414181a203b401687db09ee18643bd869502de054c2cc827506d20dbc14c837c80e31d8c1bf833d07a2042431084d300e20d0419f8201021a07ec0a08037005e1d240a887a504920d4c63c4141887a10c421d853b164101c61bf8387021203842698341067e043403881410e920d4c0a1871d048e1bc20a1c4d3067a0cfc0a1806302a1050e3d282cd06cd05061c380e106fe0d04088810d067e0cf41e8835302821ea41a0810d03fa1c720a0c1430282134c076803300720d9c1668099045205c45cc8301055e28a423d85a684530b3458a8593182d07f611486f082e310fc53a4071870e03841bf83410222043408a833f0212134c19e860507a60e3c3e181fd0e920d4c3f787910ff61ffc1ba84810fae13dc07386190ef61dd434a894302e212740388401004a11345ca809b0132090c221871c83fb0dfc1c380e10682044408681150212134c19e860507a60f3c068814303fa0df4079803906a6207c4348c2a903f1f5c27b86190ef631cc34a847d02de02640a9828506dd1f0e1bf83410222043419f810909a60f3c147837d03be07f43a4815106a6018c38e82430be107f61c380e106fe0d04086833f07a203b40bd81fd0f53272c29dc2410a761cc20fec3530e3a07f41b7476387a20dfc1e78c25067e090429d87d283e7083c0f94749867a1ff403381e902a1042631083cf02111d160e089e68d1709dc1b345ff84ee0a42233c3fb07ea15a2037c919081201bc05b84208213031c08487c5109213042338af68b830afc2b9446785da1f120e3cbef134d0426063846701c218441c381c7160a16ac08481c1036a1aec445886710ae1ebc4778775128a2c9c5a084e90b81) (q (ReplayFast.packedGroup 6 0x6e44e589690c7e28d40d488c506d214ac1ba843f051506e609289cb12d203dc51a81b9118a0da43f483750e1d017e04184ad10ce215c3d7805f03e30e0c1c285ab038f222c03dc7750bb1017e04182c5095a1ebc42b886701c60d54194837f00b6038402f807b038a204c0f88aef06ea29ec0e341f185e20f7c35e811b8dc608444548595046501ee07088731002111c4e8859913962a241a087e50236162c00a805d0bea086415089b280bf020c256807b09720b1407088730f5e215c433837f0b362a2402f41c581c6016c197833d036a07045e1405f93a216644e583410fca017c08d801480f7020c07084ad10e60d5450f84e309ee1fa40e2807b03e2269a03dc083095a0d5450f84f70fd213d43d7885710ce1e1416280e110e61ec4071832906fe016c1fb863f0a5208a4409876d032a0dd45cd8015002e08cc34481ff0ea20adc3c181af00f6166e099880080f701ec434896b08a62152114c355010612b43d7885710ce1e14162832906fe016c1758783036a1d4416182bb067a098422341c5810612b41aa8a1f09ee1fa427a84e90f5e215c433878501c20dfc02d859b14f61be437f86eb0bea071433a82eb0d821e0c35a8229057619da1fbc083095a0d5450f84f70fd20b1407087af10ae1ec4433837f086a0fdc409876d0116170c2b68133088d0fde1aa8083095a1ebc42b88670f0a0b14194837f00b60bac3c181b50ea20ac415d85c3067a15b4223433d86aa082c2dd86b313650c3e23187028107038c1aa8007058a0ca41bf81250bba120425e8a1f09c6190431d85090cba0b7c187808305620adc3c181af067a133c55242df800e0fdc5dd82de861f001c1aa80e30cba120425e81970942016c2d787030e361c544708893031226cc46085ab122a0c3c1d2802b00021b6a32ec4bd094213c43438b068b5f0d5450f84e90f0a16ba011c02317da19ba0cbc1970f0d16be02d87510b5e222c2d545dd8a620dfc02d85dd0b92167c3ff88630f5604ca2ecc0cd0b5f0d5437287750da107fe0c581fe8b3f16645f8432d819a2242162c2c507060e141c085ab11161dd40718797103a20841e78125065a251406684f517da130c2d788fe858b0b14288838b07120f3c092832d095a07f443388570f5e222c372877517da165406684c3168a2d22288c4ad104d0b1616286090c0e178c2ec85e50a620f3c092832d06fe016c2cf8821103a1e5c62a80e31182172431d86bb0d861b0444588250a1226c434688b30dfa1dd425e85950f0e144432684c30e020b322cfc5d90bca14c41e78125065a0dfc02d8389071607f435d86c31116228c4d8868d11661b943ba89bd0b2a144425e85dd0b3e1724431459f8c12181c35845118bb2144423185c90e05144609282df01c6182430387850cb90b1629883cf024a0cb41bf805b0e8a208440e879718aa001c07185c90c7618e441285090b5a120425e8a1f0a2213d43c287870ea20aec2cf86f90c2e038c3bd877511c2250c46082c51229167e5f6876f0ef6167c47085e911811e0e50f84f501c61e0a3c3c18b03262ec23c2ca1f09ea038c0e082f50f0722841ef82330dc51d8e5f680e3143e144427a86b08e8b1d1430b436581c607f425e80ff06c91d2635d89b10ecd1d163bd88e103f91c0e2308bcd10c51b465f685950d6323fc2618b448d1f137c483466f85761bfc32686750e0219dc35887570599008e15d82c30ef61ddc35b86fd05260a442e98023089201cc3378703059919de1498291004601ca317c5a317310b3604082c30599186e284862e8bbb215c2ee885e8beb204c4088c5912e5177e0668bed0b2a23fa2eec8530b9319044b9459589ea187a066c60901990b1616289b28b031814595457f861a2ecc458456f832a1cc229dc207042f03a410b8326840f19444308207063d08c60738326845f0cc41998231045e2632293c815032a098c398451189d2120c4fa44d184322832243ca8f02fd11ee113894e888f20044ee887887fb00ec1fe4445921e15421b1c4d3000e031a023c047008a15d2078c16106c603c401b8aaa88872e6c398443d8be2108a02dc00700b50e1e2018386841b1204106443b86a61a3a03bc43300ed10e607488ae83e70ba40f9432f86a60cba0aec4bb02b90e3e2cb838e81570c74055420d8bba083203bc08900ed10de003876084ab001c12a439d873a2b120dbc5ef036d0ffe1fd8b5087bb0dd42ef42458a4609121e9c19516cd0eee00188f687230034496438f8996282208ec5f902390e362cb878486b3084c42e4311800e23d2184c00712010b96023852684c70dd4172423583ce2ed20fcc0070f9106f600388be831f191c617418d80ce09aa0c4c0d906220c820b8c2f5028706f41ef410985f20262038c1c105ea0f72020c0410be9016e0c7810900b601c4302894903121dbc3bd88ef0dd2238459589b30402050c31483d707b216dc16d81b50a6a07e20a1c37f071e0e4419f824103f104260c7805b00e20424298860512921dbc4778b2b02e2098c2ca823509a6050c30289490ede23bc5958775121a1dec37488a30c520f5c2d685c90b0204d411388bf0f2e06320a1c9490ef623841c6838f07221e5c40e83090fb601b40ef815101a203b4193814311790c2627b80e505ea06f447c42358c0a25243b788ef16561dec3c487c7046a1f02131c6051292) (ReplayFast.packedGroup 6 0x1ed403e807900fe149c4118bee895b2fb42ca80cd17e5014e17480528933184448144958c16181441d83ad10f9115643e805b1095111e11c818d080d10ae08688d1080d0fde1b088d90c2d0f760b1852687b3190c31d42df86ea0a740c1428389da1b32082c87d0402200c082859f10f213b46158219102a09663da830105f2026406b80d1080e187c414877b06921b12082c0230fa5035e26a806d12c901ce454891f041e26e2010c84d0c0a1e7c41f820b05d2185c492877b0eea1adc48682910b22096416f8b17040a0cc40828b69004216dc1ae80a305061ab435786510ce6035c0394399923e22a44e2432d83120cb212bc06d0b2e09c207dcbed0b2a033437c405981f61a1200ec0ff01c60c2c00387070e22228c470866518ca0cd4191813d027607fc15f8257003a029402c4391800e0c34308866686b7043c259431389e6187a140c73b129905561f983eb03ce1e72062c61106c2262c0aa81571571009e119802713160d84314859d03ee031414040c38466009c1cb897f0626262c31480c303ea2b0a0a1cbed170212fc47f84c302850d5618582fc867b0d24185860b1156185c3b7877b0daa1ba40d98b5305660f62198c295089a15aa197c11512d104162c8882d0c16084c129879f108620fc198832f0f8a308c1a581290c2e1dac425876f0eea034407480d901ce24343ef84d511ae15ac10285650806125432c864f07fe1bcc3418947150a103c423810510990cc61ab832f905a0c3e186860b16e90a661b4829906dd0c2627c86e10dc6228c454897d06610b7e2c88a2685bb0ea457542d197de21b20c8c39b06c2064431542b385ea0b8c34b42b185122144155429d86ea0f1c1428c468517016c01187d484b3181430b82a1152a1dd2119c39906be0af4314422182520a84548406b85d201aa0e3c8a5114616cc2c7822d1199070618588b8837308e41c841b595c60532099c04b132504c6086814a825b07a40a280c6806b088401b803506ee05fa08ec4550b4d0426608810904d9046e4a288b51161035610c81288137086c373407b919e0262038c6150bc211aa011c05b079e047462e805b023a0f3c09284ad10f604b404d882b100a263c01184cf0c0621f412082dd01be0acc4ee88e915e6249c47d8245077200140f18c1107ba088a011c11d00b6217c3db886f038e038c01185150aae162c104821b0ac6100c11986e311760f5c03881b505c601ec44580d48137038c08e805b10be21bc3db802309f2046c04d412d83fa222c3728023061203f408e805b10be21bc3db828a823b0d54071829d004612b408e8c4305a2215c43387af0f62287c0e3813309ee20043f48599025a04c44ee8241077a20d460880e104021daa098c4ad10ae1ebc4338133100221cc24087b11886038c003887907ee155c41a82b10372038208ec0e3000e0a7408e8131090212f432e82df0ada09644d8830f065e0ef4070860b061a0ac40e08b290a6e156427484f507fe1be407d86ef081e223a197c4bd09021904003835a85bf001c071829d0262197425e84810c82167c62f825913620c3c16f83c3077a038415881c10aae138c27b84cf0f6a26ac3f542df897a120400381250c7618e428485ad05be0cbc0998802865f155c19e42598d761dbc4ed88c082631eac43188530266167c3ff411d8c82038c003829d00460cdc1978481097a04740988a1f0f321fc43ed84e3099e16644d5877104b210ac2ab85ad056218e41df80e08857008c14e832f023a207400380e30cba20840e384bd143e13d419b87f1082609642ab858b0a2a133c2cc85630436100411984210eae0d1e23785cc865f008c41287ab10c6214c0fe8309111603f4197433d9362229425283470ae50a76011829d067a12b442b88670f5e1ec419b81c7100204b42fe82dd07ef21e41c1c5151456080440985990c610cf60118511095a07f418480fd10ae219c3d7888b065f01ec3728478853b14842e48a3b0c82131451181a7009e18dc16b8099053a15e430141c780461cfc48686e90eea071a168c2d1104d096612c887481bb037460a42d1823a21ca162c30b061a2062158c60b0afd0a2e23c807a84b304744144229877a0cfa0f8c8ad0c2d071e1ec83d7036a07162ca80cd098507061868a20832f20e41c088268113168c16885c28107120c24c406b8b22083c12c405f89de05ba011c05b00be1edc437885f03e2016c02f837f079e317441e84ad10f6038c003885f0f7221bc3db812500d6128424084bd032e020c4158785143e16bc27184e909ea13dc15887ed0f1e008c40b876d07a60224578834080470adc011408380b6017c00383cf18ba038c24084bd032e12b443787b707120c2c0fe80ff14421aec36184e913621a343b3813b0a32070454e406b80be016c1bf84ad10f6001c42f886f0f6e21dc0e28083107a13144e882dd0b322a2419f887d0fca089c2c5855708fa01ac214842b081610042ba88a70ac5071602f805b079e317442f886f0f6e20ac1c4838b038e07f2041c1331009017e041805f090212f40038355095a038c43388570f5e065c0e2860b070616ac44586e50eea1d8a0e2c083058a001c1aa805f090212f40718197095a1ebc42b87b110ce1284194837f107216bc50f82b109ee1fa40dc8801038a204c53d876d06ea02245f789a70a560fdc31f41b9824a))) (q (ReplayFast.packedGroup 6 0x24f40d487b505aa0fc405f879c85ab023442582a7020a02ac43c823503d609542aa855309b6138c3da83e111d62b7c2b984a10c7214ba153c235011a212c0828255015621e40f587b507e60fb416482d5102a0a9c4758099100602d405e820b02a215542a980d109c6302c2b9883b0942136c1d6852e854f07ac1f682a7031d0b560f583ed07e6063c35c82a78356069c2a9841f1279095611a80ab09a621e2046c25510060d4c0464255846a04144b3425184aa303c3bd86e317022fb425f88870aa21be211ac7d3015621e411a88030046112c42542358a22094c0464105815621e4323864108a902ae0828511020a02ac11a882906920d2c425880300da13544b3864314a221f40a8860501a22e4c128887484b301b408a856f1262051211ac4d5046a200c2cc8531046a200c055850100da0b5408a84130e1a10a461580bd14d508d61298c5f020a0d4c42585310156138c109850103460344112ca0f05420c92082c1050119063630880c2804f0c7c3088026820b30143e984d50156138c082883b128a1dec470830d118e20544ce82010236034460287d30a621ed40368c2b02a20be422e8500820b30143e980ab09c61ed408288150c3e1dec470818d00da1354463821906160c9c41480d113a211740a8418d815614c42804105820a301403687d2820b04140c68007180a1f4c29880c70c42212c1ee80ab09c630143e9801f0b12096413a418d980a1f4c05584e30a62080400f858909aa166c03685c8820b30143e980ab09c608d40828201043e0874398861f0ef6238426a806d063e0c9c18580d1138220a2082c2ff06e202ac29887b5055e041415384590a060a1426e8145044a265436f818d0f3908d61b88c050fa602ac2988457046a041447e85a6820b0bfc1b881dd024214a40828486846b02ac22b8531053e087c10e85a70ff21cc413188fc82570e9c1b340718ef21cf403840ab8156149a082c1950f6a110a055c0ab0b3a110408288290256200c26a81a30fd6039c29b41a38f6a077446b81510296213c031810d02221cc4121809882570414414844101561ed411a88750b5221f432183b3135e1ff2082c0ab09da167418581050696200c09587eb01ce2cd410081a3102a0bfc61541a389da1674185812b0fd6039c60d87168257110405581050696200c276859d02560dcc41d85ab0eea250c18d841310ea120424b816d8802282a095c0ab03ba1104082834b10060c2c276859d0f6a06040a9816d06fe068c24a88eb0c3204ac3b7877b0ef21b5c32188ef0e5e0d8443e88dd107621d41d484cd0af505b605581dd08821ed41f485791136052c43e84cd1251041618584ed0156167422085b70b761fac08283f914de16a43b788750daa1b242c281dd099a052c07b897f10760dcc0c0816d03090fe63da887d0c860fe4366881487f307741bb864b101e0fb2082c4ed0e4d02ae2ce8531000e21ac42d87b31096031c02d859f0b5e20a427683f90b6e1fac2dd80e9038a222c365824f020a1cb4220800710d6216c3d9842f175611e405583df0cae0e040d78207098620ea082c7b310b621ac0e2888b049e0bc408241c58dca1dd45d581c5095916ee60d88948b6f039c60d85d48b5f16bc2cf884b088213b42dd880309aa16642db814d05b6045461585c988261c322ddc84b09da16bc2cf844105e216de26a8c0902a116be2cf884b000e14c406380510b46200c1788b788b5713b44a245a380ce101a2cfc4d510960d2441483531006016c2ce844109da187c3ba810500da188c0a68401022a104c505459d888212e426087d30b3a12ec43a859f10960d4c1a48803105201b44f0459f897621d426087d30b3a12e4220894710520d2c401831b0fd6039c128424384860cfa261c81509860dd40c2459d8972110429884ed097621d42cd8947105216743f58a9b0ba9167618d808d9006317c046459b800e212c063805b0c3e1dec47083dd133a093c41d832f10510f7610981048637077403684cb02a105b60a9821904260c6c40a880300fa01fc09083dd06fe05b441d457f843e0e7a2bac6570aea23fa2bcc18107d2068447542358f6a045411a893f12620514464814900c21cc22bac09b162d15be2658a2c88831104293417382e60a72181c3f307da0c0c3ce4441888203442ba880309da15e425d8b930bca15ba2bcc4ed0ae721d426688030c3e1dec47086030b12084c50785728aeb259c220c0d10a4e13542ba859900da0944209899f084d0946036859904a613b4298861f0ef623842bc883b0afe1104414825106161c5c40a425186e20bfc16e82508aff001c42580c700b60cbc082824f105115e61298c190ed620541008c2b05fe212c02d81048aeb13b406888030aea20ec18689450ef623842b94575900613b406885750a522054105861f0ef6238419283270bca0c2c1a98b931052212c22088748aeb200c06887eb0aea1e6c2bc45758b521e0443e83530ae915e640188750af220a408a877c8af313b41858a9b0ae515d6321884a8ae7084c192453789da14dc4fa85eb0adf084c59a453789da17942f18b350ca62882294c0eb01da15ba293c7d3180a14463e98357022e200a03dc3770f3a0b7403d44f9941e197c603445b86e60e9c22d444380f201f43ce844285570f1c14e828502ea0aaa277c34906160a0a261c81506ea) (q (ReplayFast.packedGroup 6 0xd0c19f81150c660e32128c1330001050e128838b071210ec3bd8bed170212fc0a184450df110ee470843b0aa215f2206c7d11456086408283350d76222c45189b10eea2524011884912ea21ec00386030972132443984810b96209c527830b15750f9630b87770dfa1dec470876f14560864003860303260cd41f28269021a01a40f3801502a2093401c880118e616442378ab4866b1f444d9831186ae045c400425583460954526833e83ab0c2c3a087170c5a20020c9c8ef0992279408282d4814f08b41a5830b000e0cd43848193136a1c2c15b80a70cd503f6116855706960c2c00380e3062227ec57f8a5f01fe03f435d86c1081a229433086f3105e1c2c02a865a82ab0c0c0aa81d506b1049e0078287032a049a22ac28f0a890966026804b0ed20fa2001c00304b105ce00181728607000c181444b8006227a03dc00300f50aae00182aa85bf000c16f412d800604b2158c00305610a76001829c87fb000c1fe415580060552084c00302110f9600183e4828b000c0a2424d8006093200dc0030035110e00188ea8883000c4734431800622da1e3c003078d1026001888284d3000c134435980061ae2178c0031271095e0018850833b000c218411f8006219205bc003109d02ae00188448133000c41a408f8006208a043c003101d020e00187fc80ef000c37a406f800626b2027c00303390136001879c8097000c04c403f80060dd4228845700fa057c0bc86b90e960abc442828500ee026200bc513165a14fa006c0db1129002e08f84b28007005c2cc80170156005c00680030016012c01f80148093008c3ae4017801a002c00180170eba013400184d50812020a00bc00d0016000c00b8747010e012c026804f00921024264806e802f003400580030096005400b8bb70e39020e025804d010e013c024806f88fe108a025c4cf011e095c0258049127a000c006800b0e3a013402780830e3e02dc082806e8107003400580030096012412b893d0eba1c7400b804f01061d1c07f821312320c44116810484af000c027804904ae041448c425780060034005874d0e3a0bc41ac8016811315b4044400184ae0002209c9e3000110464ee800087f314d4000426f84de00021f0c56d0de10f762b68908871f0e3c000424d849a00021c6c58700010d3e1c6800086732b1c000431b8ada191218ccacf00010c262b68c5e85ab0c6400042a993420002153c8e900010a362df800081bf037c000427b9606000213ccb6d000109a6438800084ab2d34000424996260002123cad5000109065698000847f1dc4000423b9346000211acaa90001088e4a5800083ef092400041c5847e00020d4c23b0001068e1238000831f1044000413384820002097c597000104162c9800081e715b42e140918b060002046c56d082501360068003001602343c98091002a03cc2cc803f801a002c001874d002e013402487a30f4e00fc1388201069218340e240f3811a1e4c2cc80ab809a012413982ff04e200340018222812302343c984cf011f023c22587a0811f002c00180490096008c3c5814f0266077c079408d809e01240068003001602ac3a6805b0e3e008c3c584d5011e020c23b891918e616442c984010002155c046408f801a002c001874d00461e2c26a84350122013c02489190b26170c4fb80170b2600041168433002e1eb42fc800d0006002c00a808f0a561d3402d871f069e18fc1bf84ed061102ae055878b09aa0124001804b0016053c09981dd01e502ae2c88049020a1eb405584bd099e11dc63984010acd02ae00b81050f5a0034001800b0155041626489f6816f005c116894f18de1d0a055cbb700290236006800b00061d3400b82130d4d020e027804b096900ce2748082802f148c3cc4001811a212c11a80ab10f2063c2c4803308de068c41d860b1112000416d89f08003023442580ab10f208d40f5810507e20dfc0d1883b0c160c3423782a7031e162412a885b0f661dbc3bd88a30daa23841b0835f000220541bb87eb01ce055c37b81f7016e24f40a880cb01e6005c5bb89f105722b0a05bc08d109608d40558879083e063a000c37f061a08d4046884b015621e40f5800710b61ed43d9827904f630dc06880e901b2052c0a8800101ee02dc350884f105207e419c834b025d068e1538235015621e4046884b031e04140f5837306e21fac40a84f701ce068c1f88495074e1864414877b0616238438b41a388de162416d89ee80670a9c11a80ab10f20234425818f020a09540f585550aa6138c284803303460dcc1b887eb111a039c0d483f105aa09a405a8093060d06a6046884b000e0dfc24a83ad0c32257c43e41a3806604140558879046a023442581eb04aa15542a984db0a12138c15380070f6a20ec4a2876f0ef6228c47788e1051a052c07b81a903460fc41bf867910fa0ecc407882900ce07e41a58802834720ec11a808d10961ed435c88eb102a0dec40189c30696068c414428d907608d4046884b020a02ac43c81eb01a200b40be86f701e62234282837b0402003c22b8459051a0bfc1098802851b0fc414682a8806704140558879046a023442581eb04aa15542a984db054e1ed449e81510352032c0be80f3111a141401b803308ae0c6c1bd86b907e202fc15482cf01310c6e0558879046a023442581eb04aa054406881050aa6) (ReplayFast.packedGroup 6 0x1dec4708be4838f05a441c805b109206e60b581d5032e03c41b88bef14d2121c16e844081e307541f180f0836f07540b48839032a0a7c151836b02c2058c00a8a690d3d047e0ea8371055e272408f41ad8372015412f86a3038e06dc07b8509035906e62d9858f131a071c3aa85ce832f0dc418181d1078e0d641d483ea82d30264186860b011e2dd4400411f83aa065403e8079002a0134168400f83aa05fc1588a448017063c13c800f00150266047880106ae1f441a98099130a1fa4063c4f701ce084c2c882248133026404788010696209c1a9884906ae1f440ea828f023e20e406383e916ca2d54073877b11c2084c37b40c7811e20041a988490696209c1d883af06ae1f440ea811f1072084c3b580d10be213540a840c38c860ecc1f84099811e20041a5882706a621241ab87d103aa0d6408883b10681023e15981970fd2023c0ea828f018602644138349109226145b283f307d203c432183cd018e248c0b482d301ae012a0b4c1970fd20754061808f0132209c1a48985051e21245b283f312ee0c440978a38818f065c3f481d50186023c04c882706922614147884916ca0fcc4bb821d018e09b4188812e818f07540cb87e90186023c04c882706922614147884916ca0fcc4bb83110351026606181970fd207540038301065602644e58015043e30aa04cc1970fd207540038169018e0c0419583c30132019c0dc801507760cec5244169832e1fa40ea800706020cac061828f16ca077422d83e902d202dc00a823912e10cae08680eb11a210ac0258345075e031a180c0c3032e1fa40ea8007051e024c0e7811107760c0400a89230856031c5b289608603044410e892f088e0ec406340c383aa001c047830105fe212406180c6863b0c0417c804a832f001c159831d018e0cac0ea84070602065a18ec31d03a90cae413808f03aa0d24424831d85fe065e159819703e23072188c60506160cac18e8b328567045c0474197897205ac27b80e7032e310422e88730902023c0ea877b0eea23844a1849d0802282c04680df104e0d241858849064a0bfc0f8c2011855065e27b819710721c4c04780070c3e1dbc188859903e225d4302819283e3212450e8349065e209a0cbc08f01ce13dc0ea8c0b04020c442cc8c2b06020bfc4248a1d0187101c1a48826811f030c3f4808f10720486305830d1171023e090808f109207541b882ff074e0fac2088a5512ee089c62489488243048406187e9011e21240ea837105fe209c0cb87d101b607c41f583ad10f6070630281c083e31ccc4bb4197811e21240a281d5011e21240c0c37105b90486047884903aa0dc406187e905fe0fcc1f48977074e18140e0882681870754047884905fe05ac1bb80c31072048407883e8824307540ca8377078e0a740b081750afe0052061c30d01861f4439b888881870754047884906ee05ac17f8985024203c441c80c301a222c444587751111030e186860b06fe07541bb828f10ae1ebc0cb8079010e02dc43d88270186138c0c0815307ed030e186860b000e251408d85850ede228c36a88ef0185065e186860b030a05fc2718153152e25120b4c00501da01f40b4408f800e0f3c01187d1018e065c04787e908ba1dec3ba88e1121a1754413822902660e0c203408f800e0f3c01187d1018e065c0ea819512460dd426a80d711ae012c0478aea832f0f940cb88271072008c43388570f5e0cf20c3c60b11560fdc0f8818705650f96011805b10f61f441f288390c16075420383010c2e0fe43ba890d07050f9641c860b040226444ce433589ee2a82130c3eb03ce021a120c06704e90756409824103aa209c19a84d50432001c1308849018e0d4c40089670686101c28a858b0252243415085e50eea1c5c22e80d111ae1fa2130c4d5079e0f9443d897712ce2544400810512760ba42d6826087cb0864003860516662524082876f0eea23bc486825507c90cd6409821904820754413800709aa007c2c485910b16180c400834300da0934063431186221f42120c8130432103444c833483ab0c2c40981d50fa20d3446386c1112e10320eac81303aa200428386c11116225c3ba8813041616444dc41d590260904185886710ae1ebc0ea834905d60e2c1c48219118e1b0444586b50dca1dd414a83df013e177a0eac1d510250906409824106920d341a587d11002075610c88490616001c0ea85570a2a2ccc39f890d112e25d447087750e2e039c3f4801b1072182c2f6841b891a18720eac849061604bc26a860312ee25243bd88e10e2e0754073841a84830c2c40988c711161b9443f88130616125446386c1112e212410c82410a2a0c2c003833301ee04bc25687d118ca08d443944ad909215244ba89508483204c18585491026125418588c70d82225c400894d020a25d412089510fa109061858c65048221ca24ac30b10261b2444388c681e31fa402681e106e601e4078849502fe221426e8a68892b03c427187e9032a0eb443d804d074e209c49187d10ee6125446584570b4d12561a6830b01a2181410086bf064503c63f4804d00f206540f08373030a0b7c49180f0890f095c1ac829b02be0b7a22ec4f70c3d11660468a0a8657185c3b7877b114a23bc4708321069225dc56c832b129d037627b898301b90d6e0c7835a888b01341b4443b87c62fe422143438266)))) (q (q (ReplayFast.packedGroup 6 0xfc0ca83d303ba0a7407881750faa058401a871f043e0eec402403f807e115c0ec8a98807f00fc14e819506e206b4465804d07ca0dac14d817f070a1f540fe8041153107f61b888cb009a0f9417f8805077606e20d6c03f053a06541b88201035a080c1bf804d07560e9c03c882b02fe034401b871f01d6032c3ea8a8d13f61aec45181fd10ee0fa454c81b908a209b450980be87d3136c26484b0807f058c01f8a9884070dc4101403f832a058401f871e87cb0654157807d17361c7a1e3c4c109da038c2a685e508da280a1ddc35718090ec610c801e875f001c50a408b8ade045404587cc8753062429d438581da03ac38f43318852113c2134241823a12ba107c8f313f229520abc1f7067d03160ff83448147090402540858b3203d4301402591de1b54302820f05d216445b48b7d186a11a45ac8205066215ac5c285e90bce028c593802503222e8404280c502ae13ac31284d882af055c0ac838283db0e145d441d9886610fc2d3416983b207b40254149829205440b481ef07da0e9c09143a386ee112a1c9c24f0d82222c44b8775136e15a2183c1eb07da0fc431c837b05960c1c05e80b5045a05f40a842a386e20c0c1f581ed0099073608a81eb029e01a405b89ce81a7055c069816e803300642248074830f001c18683210d76228c1ca853313d60a8c46f8393014b02940e6408f811e061a053c08f014d03f604780fc873b023c2ba432d811e0cb200ec08f003903ee04780fa818b023c0624383811e2242117c08f045d06ce04781b281cb023c0724365811e0ffa0e4c08f03910836047820c85ef023c17b435b811e2d8a042c08f01090d1604783a2839b023c0e64317811e0c5a19ec08f16490cee047842c866f023c32a432b811e1baa188c08f13cd0c0604786f885df023c32b42d3811e2632168c1ed016d024e0498ab2859b079421142b38046202a124c257017609220c6c5f3031903f62c680fc845f17dc117401d869a0072155c2b7059908ce3088232832318440c842a586921752151c34d06c90a7e265835a852f17cc24c41fd869a3192096c34d03f9022e045812c851b14c4324427f8a6213fa13cc53108fd09b6298852c84bf14c4295400f8aa6003a12bc54f001d09262a5800e845b155400741e983d2003a0f6c1ed001d074e0e9800e83af075c00741d983b2003a108c4fb001d07ae0f5800e83df131c00741e588fa003a0f1c525001d077e28f800e83ab147400741c78a42003a0dcc4fd001d06de23b800e832f077c007418583c6003a0b4c547001d0596269800e8287191c007411d898a003a078c1e5001d03be320800e8133063c048400b820a1324005408f800e03c43e5808f01e21f2c04c80ef020903c607887fb01de001c08e88430b22050c43781558c8604144a8414388c6119422f86051061047607880970ff503c6077812f000e03c43e5808f0133180c04c80f5899e003a04cc0230132210a047c08f001e1304047800f004613b44218b3f0c861ca443788ef0b0103c64b38007011e003c27680f110de18144ae858081e303bc047800f09da119422f86431086187c3bd87770686238437e8821049e1a042e940ef88ca118422f80070aae162c2b840b38c86254204cc46308ca118422f8007098213b40718bbd10c61324301864310de1814485408f8c82191c437805b108501060b18be8807b07fc369401586e20552007c099011e200443388570f5e003c424802318d600540a1803d0dc61a9460783df08f20e2c0208a16807b221c4548189049e03342ca8bed01e900560078849000e008c3e8808f18d603c443d816910720264400886710ae1ebc413832f12d221cc07b80150e361d7c3bd80cd0b2a2fb437c86ff0caa193437786dd0e461c04059803d07be1b8c44381890cfa2fac07482ee8167003c424808f066e200201ec48103160e9428c8081095211d42da840e802b03c443d816910720ef40078849067e089c0478c6b01322004355827e801f07540b4883901e221ec1b883ad1526003c00a891b02ca0d641f580f112b5003e0078169107203c443d83ad03aa0dc4002803d06d61a3c1ec403d81e221ec321800f0fd206140b4883903aa0a1427b80f110f60eb404c808f1002298c0a287d101de31340f780b3016200f410089b30b22197a01ec18503aa05a441c828906e200f408e82ae830b05a441c81d5050a03c443d83ad030a0f9c037863a830b03c443d864302d220e40ea83710605003e0b4883903aa003c0c288cb00f506160b481b91071047e1b88257054900d61b881d1078e0d645ff400f82d220e4078887b03aa0dc41d68a93173600541e7808f1002219c3d782010b22003c14f81b710b226141e388270fa203f4321828c801f075401b81ad00fa0dc404782ab030a00d401f800e81e305a441c81d500b621241b881c704be1fa40cb80f1023e080e0d682ab07d106b614b8256823f05a441c805b1092097c0ea87e9038e18143108099011e200408f82db090e138c3b98b3d035a164410981050c2a1dec3558248835b097c3f481d502d220e40ca805b1092065c1f3837104ae0a6c1ac815f02fe248c3e880d105b603c43028099011e200443388570b1e0c6c52a882706160e741168a5f0422080c0d6425f8132023c40084f701ce097c53741c78c0a02640478801038e1fa407388d304bf) (q (ReplayFast.packedGroup 6 0xae617485ce85670d6c17182ee816f02dc1f542b18bae0ae42e642af88162dfa151cb6f1339088e328823c82e713240c78105044605cc048429791c22662130c00709da18142d486190f9e064c3b7423f857a0d7a119c0230f79003e0b2814f001e107c301411582ca07ac02585f1029e0b3414480cb1505022e08a83411686022c03480b6835b0dc400d40bb89e606b201cc4291232109c05d8038841f120425d84970a8610041e841ad837e23e20c6c4bb092d03061f683f3079a069c164804a8057182c1e782530aae162c06086170ede1ddc45288ef0dfa00ac2d985ef0c522c9c023839b015d00ae30581290b16155c30b8775121a158c01581350ede22943db8007061a08240ad866681ab050c10740c18c160352058c5b3015d021e186835d010e0dec17f80b10fda190c0c680c1111602143ba85aa831b1fb4321818d025e08fc218812f060a05541008117003d0636305830d000e1f843c68557111204a43b787750412086c4528667121a158c0adc55708060832058c2ff051e0c3400387e10f1a0f3c12989490ede1dec3bb88a30daa23bc47086fd0466064406080b1015e267419085b3031a037c3ed40c18b12162c06f87db025a1eec03684d501f9021e30580071112021c3b7877b0b16238406f87db025a1eec4b3815502861fb40c981ac810f0c34444877b0eea238448680870182006c515829b0e2e037c20080d10fb60d343dd806d02aa0e3c0d682888183021c1e782ff01621fb4321811704c20a8a058c28f11121ddc37e8775121a1dbc47786d50c160c3400387e10f1a094c0c88b27015e16b42d985b101be04bc3ed8413072e0a5c1a6836109ae1eec03087250182056c348869301360cdc201856a810f22243bb86fd0ef623843b788ef0daa228c305830d000e1f843c683cf04a60ec44ce83210036080404387ed03222c9c0c680af0fb616cc06f408785fe190c15183eb06fe021c1af80b114a50a8e1f683f3076e110a14ec2c30b8103fe07f8091044e0eba14dc2190ad50a260b281eb02a1069626f81a504bd05c61c5833281cb238437481b302e211e41c580e484ff1234333427b831a267212dc59517da0cb211ec6070c120c02057c5cf015e1732107c0f107e507f62f8856e8337066c02541c98742173c2e682b7015f02bc17b40ad882211ec19f4099825e026200bc50d0c1e139431380ad002e072200dc20f0036190c40b823d03fa09361768c04803b130400e8b468037006c3f7823d077607f200dc24d101608f40fe81250b32045c30184c91022120412d87d900362024305869c84b71e0411e424d804607f211ec20f028607f407a86030b3204143f7835704b62e4457c42298e7e2384193420f856607f610781fd041e13b4126880b0c86205c30286150eea24343df82290fde17ec0038af90479093613d87be841f1efc126816504f6202c107826a84f708a404b87ee841f155c3df82290fde164412681650f2a0f3c13d8807039a20441ee848115f21cd448688a511de1d6410788170c0a16cc1c883a0841f05941d9820f060d09ee1a5835484db0ecc1ec424d8f7e1354126826b820a180a126c7bf09da08a412687ee84cf0d2c04a424d97122be2114c599049a155c114858b04c713b430f87750eee243437e86a90a290936097822909da20343ca8967000e08f440b80b30686202c403824b8c3e0c2c1a4877b0dd2238423c8bab085e093c0c4851b04ce0c4211ec4ed0c0a18543b78193102208e624084bb0a1e09ea114c1650c0607f60778143102e016c405402592921dbc3bd87750d6e24340124039807205420fdc5ad02660e320f7c515124207ea0f4c32b178d03ee07d84cd01f604540f489470f9a02ec06881190156019c6158a330402100433141e981f60454525406781f604540f780670f9a051a033c06703d2053a08cc9cf01f704640fe80fb047208a441b823d0802080a11ec0fb0472046411489271396000c1c683c912cd03ee0fe811901f625bc2d183fd122103ee0fe81330aae089c20088530b16158c39a890d114a1dd407d867f0dde2cda101c58b0aae182c4a041fd83fa1d9450541fd8232101c22c81330d9e28ca08cc003108e016c43b406180c204620d6c7e70b521fb2041c30d1185000e04181ad00da000c2cc84d5011a1c320a3c06d02ca053a041c967028e020c11e814500da30ac4cd8442810710ec1358067016e020a0a3c147016e0f8c03381fc828f0d040888147088607f6300827483b3182c5c941ad835a019c13441ad825e09320bfc1e903ae012a0bcc8a9075203ea0bac1e903ca003a04cc1a9013105ce113814981ee0eba09ec16514f904ee2448101094902b629f80ad0a79029609d80a50279047e068871681fb09cc13a81c5040205144b1832480f325dc026c1650c0501060998a54807f16e42e8403582860a8a017c65f0e8100b61b88195005a10d421f828904c627a438f807d023e00dc0178035007e01043ea827f029101060ca802d086a10fc131871f051201f408f821f100a0dc415882010b4204ac41587b701fa0c6416e824a807f05e414e4035832a00b421a843f04c61c7c144807d023e087c402803707a6077407883bb0fa900b61b8803f090e00d40b9802d1532058c16f8079088900b60ca807f030605840af871f006e1d2c01682af050a114c05f804a806b) (ReplayFast.packedGroup 6 0x21c19982c901aa0fb4060800e8163162402d8269042604143c880b0819f005c010860502ca001c02d879f12921dbc3bd87750eee23bc470890d0dfa04dc40d80df0fea164410984e715f209a42f48105010e0c9412a8197019e0344098c1310e99037e47780170c0a001c02d80df01f6155c2c585b316322b6424083910a2e072209bc01712921dec470816500b60c2c3a087f50b3201b407e8201043a087c19282f101ce047c06540fd8b3201b44a4876f1146016c6158271063a089c0eb814701ee069c0d08b6b053220b2010c01712921dec47082191666059402d80fd00421fd406f806d10360c2c19280d101ce054408fc197010d03f610c8b33028609aa078caad06d900ae015812e802f051409b84ed002e03c41a687d5069620141a4884d0616263c30f84d500da1dec3ba88e1121a03f41f382cd020f047c0a840fd80da30a408380fc828b005c078834d0faa0d2c4b38804826f005c078834d0faa0d2c1a4898f00f103c6078858902da06ac0ad8145002e259c6158001058e089c0e183cf051a04dc0bf86c90292051a0e1c14501e206ac0ad8c2b0b12005c185884d00f20a0c16641ab8b1603c20adc0f10b12056c0b6c7d50516301407a89770c05056e07880170616080418f888b0eea1b0444b815b0d7626c445181450b12001c42f896709aa01b43868bed0c2e187c066840b031e17842f184ed065621dc2b489770e42124408181aa828b03c42c88804827f0b240434137802e0c2c42f87b7110e22a444a831f031216540668bed01d208241c140f181e21f5409b8017027e0254402806d00f2007c1d8820104ea09c416d82c7063a22ac0bf883d028e06840d38298827f005c185898f05fa041209bc0f10faa0ec404a801f100a08044b38c2b059a0a32078cc05004625dc0428017025a1b0444b8137010e008c42680f112ee038c0928329100a2be4109822509c6002c07a887706aa095a09bc023109a038c09b86c311161dd4459813f098213dc134811b0426086441e8035100904fe0718334826f225400b4119838604dc09f409989960262039cbab05dd019e0a280ca802f005c039884d00461f54033828d131e0462039c067002e20ac4028003047e1f52033c0730faa005c402882b01be019c250808d03ce20f40b6820283cf005c402882b01be019c250808d13a205fc0f3420b8b1608820f3c1650b3201b4505899f0279037e03384a102ca000c09980df025e0cfc1c681970c060a9c1dc813d048a171407681e5150101ce092807305162132045c5eb0bc626441904073802e02cc402402d861a182c5b94017812e031c415801704b21f5200bc087109a01cc164831112ee00b4070860b000e13b42c8821302ce139c11284930116005a039c84d03ba0ba410584550b2201cc3ab82b9156a16b423781e702ca25dc11684e30372084430f8a990ef6169435b85fe83cf164410584ed0c3e08943ba80d1121a0a3c0f3426989ee13e2125c0f1010d060616085cf056a0adc0de4099825e01b404c829f05e1030e3098840810f021c3eb80c304b21eea061c1810496021c3eb80c30fb60d2c18582fd02a9030e12581810c86021c3eb81550186099e5c58af88497060404387d70b221f8c3f68605049609a413384e7054217a419280d103cd099e04387d704ce1f6a134c7bb010e1f5c12cc3570129092e3f68605010e1f8c09441818fbe021c04b87d6810f1f843c680870fbe060412c80df0fb613b41254263849e062404d82ee84b3162c2ab80870fbe060401182630f75060604387df00b61fb40778084810f021c059c143010900d61668034810f166404380df0fb613b400380b30fda18141ac86148167190c05986030f76132400e87e6810f166404387dd09da06043f680b30f7608fe08b8c048303162c2ab84d116460b340d68181044e1bec12c40298bd216ac3bd877511c2243400b859117c2084c39c40178b561de4397877512861dbc47789b109da156c2ac855707f6179c2ed85e90c160a341e789f509e2125c2ae855f0052100c11f8877187a30742538017070508fe2d587790e5e1ddc37e876f13621b54276860b04d211cc15882e1144e0b0c11f42b18a162f342528b5705c909a64f88b0d05620bcc28541e789aa09a40f3841686b31dbc0c982390fcd0d5628483438e9204b20d5c519094505c6071834d030d056e20184f5169615a2081c10302e104661b1860280c30c34003860b09da1d82024c0fb1049004e3c4879702321e42004c01300110046202815a801300440048048801f0bec0d5800e8037018400d428f851e24aa016c02d003500d601a801a86670e8c00d4093851e024a00ac0150035049e093801a85330a6400d431d863a006a196c40900350c46225801a84df09bc00d407b80f6006a181c303003506060c0801a860f0e7c00d41098212006a182c28f0c5d0c0620c801a832b065400d405d80ba006a17fc77f00350bee1ac801a85f329e400d42e7851e247216fc2fb00350b7617c801a80fb01f400d4287850e006a166c2ff003501fe03f801a843f087c00d421d843a006a164c377003509b61ba801a839b0a3c1be4115851e0de202ac05505cd03ce16b80f2818705943018105039a02340f583b304da030c19f81e3058e0452142c28500350b0616082c303790af640d80fb0fe9032e0a780cb02a1))) (q (q (ReplayFast.packedGroup 6 0x1d340bf8242809f018c076815080731e7c40d8c210616146c0534029804e1f140b2826a804f00043fa835701c6084c41f879f004e10142018029108e0c9c019c4bd01c6084c2c880070d761b0c36089b11166225c0198af908d60cf402c83648053009c20080010fea0eec07a835701c6084c2c8802915f211ac082818f0bd2109c048832300a20972014c0010fea084c1ab8b90804f00043fa859104260d5c071822917c1007616981f903fe029200dc2010432042418e81c50145000600080290036009c40d859904a6259c15e803909420234153816d0821006e00084ed0052001c185801d00da135401c840b0036086430f876f0ef61dd44d888e1121a1c5c28a80d1031e053442380f70976223a00dc01d09aa01b4000801b063a035c068806f034e044c027807a80df0b740a780ab00de013c258807b905a0764423401b803a00a401c84d500da0c2c00085991856256400d827304021d34065807b029a03440e68a3f08b901ee085810f108e023425d81c5183a01960e5804a809f0c7414c81a10332053a00ec30b000213b4014883f0f3e1f1408b80e30982007408d8c27093e211c36487430d121cac482804f00ca07e407b823480cb038c27684c1184e1cac48287570d121b241e382090616127c08d800703fe0d1415b82c303020afc2e98561062a11c41118b5a809f162c2ab822f11020312014c00104ca259c013c23f0f8900060038001103602144bb8605185a22944778193015a0dfc3148ad903f500062cc830b004e045c03c800101ce11743bd88e10e2e0c9410080fc800301b408f813d01a207344ac82db129215dc3bd81a911c2244c0004027865220fc3cf804f00ca00a4416807b072e25243b7877b11c2009a03dc329009e0194014882d01ea1e7c4bb89670f8a038c096814902361aec42384e3114605cc06780f30306066c0e14065800e039c0ee889509ee259c35d888b0f8a228c4528775005625244698847019e17840b981db0386162c157404f861616640038219063e0ab435d888b114626c43ba81731292211c4bb89670f8a074c07f4029820e00a41b4836d059e019417f807f0372013c043406583ae138403d83cb008900a6083815f02c2058c18e81270e9a019403e8029009606140f280be83bb07044bb40f3838603cc0da41db819e09020e9c18f188a102c0c78c87108d073607680eb0e9900e603684d512ce1664198842912ee00e413c418384ae09240e9804a809f0614027416b82d60732043c183010d074e0e98086830b061404341b98372021a0ebc211010d073e0e7808683a30744043407d80fa021a076c0ed010d05f60be808683ab078404341cb83b6021a0e4c1dd010d071e1b9808681d703ac043407f80fe021a0b1c163010d05de0bb808682bf057c043416182c2021a0bdc17b010d005e31f8016838718dc00b41b58c76005a0d9c639002d06ae0f1801681df03bc00b419b8b7a005a0cbc3bf002d06561e0801683170edc00b4187876a005a0bfc3c3002d05e61e2801682eb0eb400b41718766005a0b6c3bd002d056e3218016814f084c05341558bce0832052cb0701490526011818681cb0d24072414783da0d6a034c02302e100e60348038828b162c0f7400d869a0032081c5f9020504ee2fc813a826f05940ba409d835a0c0a00cc09d0031000e0aa800282570cbc001407388f201ca022c1d5002d009e47786d5061a001c01388b08087010c02283af0f2d041e1368086811f0d2404740df800e182c1868b2881ab2eb430b40cf838e005a060c0070c160c3433d40b1861609ec458409f8f7a1644134408f86160e04444808f03661dea03dc1df11c9019e19f834103ee066a01dc403080a0c5a01bca3705d61f1c3c480370dc61d5c1eb83df031600ec3bd88e10d6e085c0c482070ce2019c05d842f05de0aec161867708e2174a033c03b0ef6238410b87c70f12062410387050d321dd44a186b705d600dc37183d707be062c3ab806703960bbc27b80e70576022c24e8293089a0aaa033c03b0ef61f1c3c486b705d600dc37183df013e086414a403b85d61e243e380370dc60f5c1ef818b0eae016c5f6861f11121654066845d066e0cec276869b0db21d4c0e5808107aa0e9416c85b8806f221c0bc402b81c612f424089f3144100a610f8306804b086460e402181ce236a007c2b70b9d000e00b805b000e003c3028bfb0ede1dd43bb88a511de243437e80030aae162c2d98a2b15f2011c58c8ad912f6173c289829d08e60bda001c4d5020a005c007860517f61dbc010802b0eea000c012890d0c0608e43ff8591042611ac014826901c2021c0ca807b082a235a015c01700b6211c0828238804b04bc0158363004900ae09782cd003613540368a3904de071403382f08043005c007860517f61dbc4778105004100961468602804313340104003802e003c3028bfb0ede23bc26a8003020a0086302800705a9000e2d484d50c0a2fec3ba890d0432119c3bd86b711c2016c42381050c060084255800300da001441283e70616041a010c7ab00b6211c10c82e90b2200943a0829104d203844128277010e0dcc095400580da135409782e71856001401b803b071e06d2007c02102ca033c0a18603002a03840158143002a0384186801711121dbc36a800711de064459387770dfa059430181eb0162) (ReplayFast.packedGroup 6 0x7b428d820901362abc1718146805f135409580fd0ffe04343c0804f00b21c72014c00b1846000401c87f1003a13b430f830b0ede1dec45186e911c206f421784791756093c28d818903ea2aba00ec7f70f221fc45ec838907161dec37488e1085e098a005c071005e0074014800b007e031c3f8802500fe12f43ff403f803a00bc10c802904d2031c019c3090057000c3de400b84320ca40198125069a00343608897018e145427b802b00161ffa019c21900520f3c01987bd04d2162403c403386160864014834b05fa000c04f402f803a00a44ba8033018e1fdc3c887f109ee039c0b8807f01fe1ffc0d680e1061a182c605802f01ba29da019c02912ea0c2c06387f70f2213dc073802f0f7a0d34015811b0ffe02b4070402f81ce13dc0038975079e005403c80e10b12182c60588d30412086c3b78775114a250c4868387020a055431a401d806600a44ba801d01c6052407a80e10c06020c082401d800e0074019802912ea00bc07a860302920414070855715f2020c186860b0e6a09fc140402f805225d43de87f102ca024a00ec02f00660864185834d118e1b0444b84670d76228c0928329005225d41e7801d0a2a002c3ff834313d614241bf81b4803b038c185834d118e1b0444b86610d861a3435d88a304321644035805301120a6c10280550456124400e402f80660c2c10c80690f7a1f1c1a585070b2200bc1748b8d00f6028c36084e916f210143ac8897067a2d6401f4069861608640038029000605242ab830901c2159430587350e7e243433388e10eea106c61b403380520204034897501c6049409f824b016e1fc43cb881d13da0214109859101c20b144ce8c0b09ea01ec17e8405001600cc4124069810200a4125813f0652021407089ed12ea01a406780e30236138c08e825680d300a4125813f0652021407089ed079e0c2c00380e3133201a408d86bb0d861b043ff88530f5613a427a88a30d1a225c109859100f6271c1ca8215040a2c5c24880a501f20e0a034c00701c61974034408f91120a5c3bd4081805225d4040812d011b02dc3e04081805204fc1258975000e0c2c04687bd14ee1e241a58591010a0384305899d014e290c03d82fd0d761b045a084e309d212442008405091626c433080c3062e03d4123825701021f3a046c12d005102164ba81108103142409d4029805201c6077808480df041c07480ab0095015e0bc8a88805300e43fa802901ce008c3de8165000e03bc3c887f709ee11743b7877b0eea22940728943121a1fc43018589020a09a41c385570412086c0aa80c10fe605b403884b6808b01bc0b680f306dd00fe334874f00ae0204054803e805300a404687f501de308c612811f02ca180c2c4804509c6075c0dc809716420864047822501a20242022c0ef02ca08b412b81ab008a06dc0f28b21011e012a04bc7f501de30940b286030b12308c08f87910fee138c0eb81b90c3e2c843b78775114a250c486808f012203440be8387044a04c40828209043603842ab81550181024661281411845023e0cd8090811b00041a98029805200e411987f48073025c0004029805203bc1d8858912a100a6000816501de00a4301810500720384045c60b061a155c003820301aa123c04540298052025c3f8402981de049404b87f70f22023c3f980290ffe033c04681b5026e0b5c0ca804a80530c2c24080bd0412086c01486bb1116228c3ba8103019a16545f6833707061a4c06c8101019100a610d82090616062404d825b0ede1dec3bb88a30dd21bf4081847905de0bd41ef83d707aa0dfc01440bd89020c2c003824f003e0e4c35d888b0b16100c2ae88a31362199c3ba81030c12181c11e861f03d21bbc248840f179902d60b6833e80ff25d4067807e815b033c0854093839202b40b880bf01260fb4165804b017a02d4116817d0511052e0ad83ec8293092c4ba8175038e0fb2062c10702da018c062825e827b072c0e7804b020e02aa098c16d05f102de09f80b6825b056c09f812783920fcc1f6818b05f504460ba81b507de06ac17d410f82ea06ca085c1750369042619682d101fd02de19681d103aa0bec05b40ff87d60fb416f816881fb05b41a040f3860a0cfa033c1cb009605fc03340e9832a0312055c19701550316083815f06d102fe0b881b2815b05c44ba83f081570a141b340a39116028a053c77b0eea2384051c90d17a902460bf81b2811b033c0e140898432290a043c18b030e012a004c009159101fe0b881b480631084018842880fb07241f9407b8426261c5f0402f842600ba038c5ad0b6601be0b681b280c705b400b808906cd01660838287024e058c1b64051834a0da200bc16d002d00e60838038805316b40d9402789020632000c0510052009c3e280010fea084c2c88007107e1e7c2768bd900e20254112877509aa22cc38c8c2301a203a406c890d0ad62c5c1028403092610e44a383830dda2f7442340518052000413387f4807305b41f04029804e1f1400087f50b2200a41098269023e25dc3028165000e2ccc1508949012a139c3b78c230bd223bc0278325020a034412a81308053009c3e2816500021fd4109859104d2047c0148af90e6a1cfc45188e10d5600e4301804f1666014406886f7105a05b41f0833f02f60c6c1b74051928e05440a5808d083e10740868111087a)) (q (ReplayFast.packedGroup 6 0x130417680e30ede1dec3ba8777078e2d6c31e88ef0cca243437e856107ea100c2418485160e00f408c8ba1073a003c314400b800a016c00081250c0a005c3fb879109da2fec3b787750eee1de4005800311de250c48686fd0e5e25ec2d98ac115b22c6428a85cf0a72129c04d849a802f001402d80010006001402d8001001a0b34002860517f61dd448681f10a290036002805b00021814006814301ea0864094826a801b001402d8001001a07cc001859105d200140f98095170a0d5c2d685a906721f3a006c0050c0a016c00082190c2e04a43bd88e1001a0934015400d80b600040018117005a280461c80e10082038c3e0400b8b2200ca004c14300990016006800b000a002400b83bb01b606ec27981250c3e1dec34a816f02a6056c00e8a0702e2008400c801b01c10066279861f0ef6238406d81bb0d2a245c0b7876f000e182c06f86f701a606c40ac821b0412007c00c4021822e1e4200cc4f30c3e1ddc37e877b0cca1dbc45281bb079e171c3368021020a180c1a084b901ee09f400c81388043155c1a8882f01420bda00fc56116b5007608d80e102ea006e0d68368802f0024002813f002e052c0e882fb02b60faa00bc13f03160bec0ad801a801b00740048005001a031c0ad80b7002e1f04070834b061d0036063800c803b007c002800b003a1ef40ad8599022e180c3c084c90f9d00760048005003a03840ad8014803b039c00584f300120014305830d17b21dac3b787750412229406f890d00421e4400e85570b16004621b80110ac5008616680e703e21daa00fc009000a056c09f812700360b343de4013827e0b3403e400d801204b400240098012031c002815b001a005c070400d800a0024006815b05d21644305830f144e0d5c1a585ad017e1f02006c0130039002610c8013000a002c004801f02b6007427983130f7a1dec0dd80db11c21a54605800d02de03843f881530089007e0048013000a056c097860309720092004c21900260014005800902b6005c070801d084a1ef200ec00300090026002800b02b6005c0708009043213b408b82a280130024002401b87d60fcc0ea8086802f05d40e3810f036a0fb41f5819f00ed004e0058b8b145500260ad8966800b00040048023006e0024005801305d608640df80e71302005c00e800b002600240b581bf0042259c09780e1054e001200bc2190415004e00e800b0012007c10c80010046001c01b8013022a006c07d816d09760d0420880f71456051439a85ad1362186c00b401b803a00240118037001608641758bd909da01b426a877b0eea1de437486b7128624343978291145609dc00d81af02a2013c0a780cb02f60264091819506dd006e26a83db041e0dfc412836f013205dc0274013803a002c004801f0002008c01b801b01c2001407d80130902155c030400584322ebc3b5806d09aa04a4068800501ae054405c804b00ee0b1c18c401b803a0024011803700160864175801b00422f64036859909aa06bc3bd8775009e053c35b890d12320a44515818f04ee03c2010c21905d62f643bd86e90d6e0f6c148837f0d15006e095816d0036104200fc4ef0001006e0288062801300040118008802704bc15389668013000400e800b0012162c00981170f121f1c2768bd90ef61ba4470842f0312006c3e08133016a038401482a280372f643bd88e103121ba4217801e802700242c5858900020074005801306922f643ba89430036057426a80490132063c1a7805d04f200c2009c01309e602ec30f82db0ef623840f88230803f093c04d80728027004c00dc021004e0382009cbd90ef6238412788950036034406b400980020074005825309da2f643bd87750eee1ba447086951286243437e8135132e00240df80e704d20574152805f070e245c100821b0412054c03a86710026045c07d87971856227418e80e1032a0a62009c2a50a8206241bf80130135002600480e1003e0d2408b80278c160c345ec877512861dbc4d884ed000e00bc07d84a10976120401384a709e20184061803b0aae1b1c097840b047500be5ec8775121a01b426a802f063a073c06b814f01a2044c5c98048805f13542cc806d185609cc10083010a2a03ac06581c501ae019200fcbd90eee1bf44cb8775121a04d43bd88e10dd21dbc451801f0312022c1008029008609443c4402983da026c159400980120d2408b8021820e00e402c84d5004203b4075875a8013041c02c8bd90eee1bf44cb8775121a04d43bd88e10dd2007c0c4802f0f12026c2cc80730f8205b4098802906d201bc004816100ba067201cc16d005204ac0628410805f080461580e9063900a60b68028803b007401180008053058c1b44021827a105c037401d804200e43de801d0f221fdc0058bd90ede1dd44528943121a00fc515802f0052038201fc2a90ffe05740e78066805f155c1848515040601841048010805304ac09e815d0ffd007600581af0fea308c00e88ad17b100860058029004200bc3de84d517b21dd44a1890d00a61ffc25d84810ca6281428a803f01a2038405a81f70121014e4e7805702fe07f201fc5150ed60344048817f02ad00be0008353004300a400080390f7a002c27684d50c3e1dec3ba86e911c2243401f87f302da03f4017833f021a008451581a3009e1c7201fc189085e1e443fb830d133a) (ReplayFast.packedGroup 4 0xc00383bb000e084c00184ed000a1814000859102ce2fec1cc84010ede1dd43ab890d15f2041411c87cf09920ce40c785ad068e1082000c0070426001402d80010c0a006a003c00b0007001402d800101660024006800500b6000400b8003001e1814469876f000e1ef406e81930ffd003e0a1813f049602dc00c89ed0f790026001800d000a016c0008143002e0d2c1ab80c70119000e006800500b600040a1801501c20c3430880090b12001c4a4876f0eea229406f890d000613dc1348209020a155c02380108007001400e800d000e016c0008143002a038418689490ede1b5447781910eee1bf445280090b12004c05b87910fe2003c001401d801a001402d80010286005407086110426006e0948002802f003400b800500b600040a1801501c20c34308801b129222e43b7877b002602dc45186d511de037c470879101621fc200dc00d000a016c000801702860054070830d046d005e002805b0002050c00680170036092c04e401b801a001402d8001002e04fc1258143003202dc07082c5046e023c3de4019859a0fca00bc00500b600040068017035a006c01a8019018e1fc200dc1c1000900660a18108802f0484070400f801a00142ab85b3110202ba005c00b000e0014302826117f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264373 : (runProg 6 (evenMask 217) (s2264373,get4 s2264373 0) p2264373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h30 h42 h50 h56 h58 h62 h64 h90 h92 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264373 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,Z1712,(R u124 Z3095 124)⟩,⟨(R u7 Z305 7),(R Z1046 u5 5),(R u57 (R u42 Z2067 42) 57),Z3401⟩,⟨Z509,Z1220,(R (R Z2378 u106 106) u126 126),Z3689⟩,⟨Z701,Z1554,(R (R Z2642 u113 113) u123 123),Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4039,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z912 u90 90) u114 114),(R u100 Z1865 100),Z3211⟩,⟨(R u7 Z337 7),Z1115,Z2170,Z3505⟩,⟨Z541,(R (R (R u26 Z1311 26) u30 30) u58 58),Z2414,Z3752⟩,⟨(R u71 Z742 71),Z1574,(R u101 Z2729 101),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4066,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,(R u101 (R Z1904 u69 69) 101),(R u124 Z3296 124)⟩,⟨Z387,(R u7 Z1148 7),(R u42 Z2236 42),Z3568⟩,⟨Z573,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2460 u64 64),Z3784⟩,⟨Z775,Z1595,(R Z2853 u120 120),Z3943⟩⟩,⟨⟨⟨Z181,Z4102,Z181,Z181⟩,Z996,(R u37 (R u7 Z1971 7) 37),Z3335⟩,⟨(R u42 Z455 42),(R u56 Z1189 56),(R (R Z2325 u105 105) u125 125),Z3614⟩,⟨Z631,(R Z1470 u30 30),(R u50 Z2557 50),Z3833⟩,⟨Z798,Z1634,(R u57 Z2923 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 (R u26 Z873 26) 50),(R (R Z1763 u106 106) u114 114),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z320 71),Z1058,(R u57 Z2080 57),Z3433⟩,⟨Z519,(R Z1233 u120 120),Z2382,Z3708⟩,⟨(R u7 Z710 7),Z1558,Z2647,Z3895⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,(R u100 Z1869 100),(R Z3233 u64 64)⟩,⟨(R u7 Z341 7),Z1125,Z2196,Z3512⟩,⟨Z549,Z1341,Z2427,Z3758⟩,⟨(R u71 Z749 71),Z1581,(R (R (R Z2801 u114 114) u120 120) u126 126),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,(R u37 Z1909 37),(R (R Z3314 u120 120) u126 126)⟩,⟨Z410,(R u71 Z1163 71),(R u124 (R u100 Z2257 100) 124),Z3574⟩,⟨(R Z593 u92 92),(R u26 Z1395 26),Z2481,Z3791⟩,⟨Z779,Z1603,(R u56 Z2866 56),Z3947⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4119,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1015,(R u101 (R u71 Z1997 71) 101),Z3352⟩,⟨(R u42 (R u26 Z460 26) 42),(R u56 Z1195 56),(R u62 (R u42 Z2335 42) 62),Z3619⟩,⟨(R Z651 u69 69),(R (R Z1496 u89 89) u125 125),(R (R (R u50 Z2566 50) u54 54) u58 58),Z3861⟩,⟨Z802,(R Z1653 u92 92),(R u57 Z2927 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z878 26),(R u100 Z1799 100),(R u57 Z3118 57)⟩,⟨(R u71 Z328 71),(R (R Z1098 u30 30) u54 54),(R u42 Z2128 42),Z3445⟩,⟨Z525,(R u57 (R u26 Z1245 26) 57),Z2389,Z3715⟩,⟨(R u7 Z720 7),Z1563,(R u56 (R u50 Z2660 50) 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u101 Z1890 101),Z3245⟩,⟨(R u71 Z362 71),Z1129,(R (R Z2219 u105 105) u123 123),Z3528⟩,⟨Z558,Z1363,Z2435,Z3763⟩,⟨Z759,Z1585,(R u56 Z2808 56),Z3926⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z969,(R u101 Z1933 101),Z3321⟩,⟨Z440,(R u71 Z1171 71),(R u100 Z2267 100),Z3579⟩,⟨(R Z598 u92 92),Z1402,Z2485,Z3823⟩,⟨Z787,Z1611,(R u56 (R Z2882 u54 54) 56),Z3953⟩⟩,⟨⟨⟨Z247,Z4131,Z247,Z247⟩,(R Z1020 u92 92),(R u56 Z2025 56),Z3375⟩,⟨(R (R Z490 u90 90) u106 106),(R u56 Z1200 56),(R u62 Z2343 62),Z3647⟩,⟨(R Z678 u30 30),Z1528,Z2615,Z3874⟩,⟨Z808,(R Z1657 u92 92),(R u57 Z3011 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4034,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 (R u26 Z882 26) 50),(R u100 Z1853 100),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1104,(R (R u42 Z2140 42) u58 58),Z3471⟩,⟨Z532,(R u26 Z1291 26),Z2406,Z3722⟩,⟨(R u71 Z733 71),Z1568,(R u124 (R u100 Z2693 100) 124),Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,(R u101 Z1896 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z368 71),(R u7 Z1139 7),Z2223,Z3545⟩,⟨Z568,Z1367,Z2444,Z3778⟩,⟨Z770,Z1590,Z2832,Z3938⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4090,(R Z164 u36 36),(R Z164 u36 36)⟩,Z992,(R u101 Z1940 101),Z3327⟩,⟨(R u42 (R u26 Z450 26) 42),Z1177,Z2299,Z3610⟩,⟨Z609,Z1411,(R u57 (R u50 Z2493 50) 57),Z3828⟩,⟨Z794,(R (R Z1629 u30 30) u64 64),(R u57 Z2919 57),Z3961⟩⟩,⟨⟨⟨Z287,Z4148,Z287,Z287⟩,Z1025,(R u100 Z2050 100),Z3384⟩,⟨Z496,Z1209,(R u62 Z2349 62),Z3665⟩,⟨Z682,(R (R Z1548 u90 90) u126 126),Z2626,Z3878⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),(R u57 Z3015 57),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z866 26),(R u50 (R u42 Z1729 42) 50),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨(R u7 Z316 7),(R Z1049 u5 5),(R u57 (R u42 Z2070 42) 57),Z3424⟩,⟨Z512,Z1222,(R Z2379 u126 126),Z3690⟩,⟨Z702,Z1555,(R (R Z2644 u113 113) u123 123),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z915 u90 90) u114 114),(R u100 Z1866 100),Z3225⟩,⟨(R u7 Z338 7),Z1121,Z2191,Z3508⟩,⟨Z545,(R (R u26 Z1312 26) u58 58),Z2415,Z3754⟩,⟨(R u71 Z745 71),Z1577,(R u101 Z2742 101),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z954,Z1905,(R u124 Z3297 124)⟩,⟨(R u1 Z389 1),(R u7 Z1149 7),(R u100 Z2254 100),Z3569⟩,⟨Z574,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2461 u64 64),Z3786⟩,⟨Z776,Z1597,(R Z2855 u120 120),Z3944⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4116,(R u100 Z182 100),(R u100 Z182 100)⟩,Z999,(R u37 (R u7 Z1973 7) 37),Z3337⟩,⟨(R u42 (R u26 Z456 26) 42),(R u56 Z1191 56),Z2329,Z3615⟩,⟨Z635,Z1487,(R (R (R u50 Z2562 50) u54 54) u58 58),Z3837⟩,⟨Z799,Z1641,(R u57 Z2924 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z875 26),Z1765,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u71 Z321 71),(R Z1072 u69 69),(R u42 Z2122 42),Z3434⟩,⟨Z520,(R u57 (R u26 Z1239 26) 57),Z2383,Z3710⟩,⟨(R u7 Z713 7),Z1559,(R u56 (R u50 Z2648 50) 56),Z3896⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u100 Z1870 100),(R Z3234 u64 64)⟩,⟨(R u7 Z342 7),Z1126,Z2203,Z3515⟩,⟨Z551,Z1346,Z2430,Z3759⟩,⟨(R u71 Z751 71),Z1582,(R (R (R Z2805 u114 114) u120 120) u126 126),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z964,(R u37 Z1910 37),Z3317⟩,⟨(R u65 Z415 65),(R u71 Z1165 71),(R u100 Z2258 100),Z3575⟩,⟨(R Z595 u92 92),(R u26 Z1396 26),Z2482,Z3792⟩,⟨Z780,Z1604,(R u56 Z2869 56),Z3949⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4122,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1017 u92 92),(R u101 (R u71 Z1999 71) 101),Z3353⟩,⟨Z467,(R u56 Z1197 56),(R u62 Z2339 62),Z3620⟩,⟨Z652,(R Z1497 u125 125),(R (R (R u50 Z2567 50) u54 54) u58 58),Z3866⟩,⟨Z803,(R Z1654 u92 92),(R u57 Z2928 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u50 (R u26 Z879 26) 50),Z1817,(R u57 Z3123 57)⟩,⟨(R u71 Z330 71),(R (R Z1100 u30 30) u54 54),(R u42 Z2132 42),Z3446⟩,⟨Z526,(R u57 Z1248 57),Z2392,Z3716⟩,⟨(R u7 Z722 7),Z1564,(R u124 (R u100 Z2681 100) 124),Z3900⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,(R u65 Z66 65),(R u65 Z66 65)⟩,Z938,(R u101 Z1891 101),Z3246⟩,⟨(R u71 Z365 71),(R u7 Z1132 7),(R (R Z2220 u105 105) u123 123),Z3530⟩,⟨Z559,Z1364,Z2439,Z3764⟩,⟨Z761,Z1586,(R u56 Z2811 56),Z3929⟩⟩,⟨⟨⟨Z155,Z4087,Z155,Z155⟩,Z970,(R u101 Z1934 101),Z3322⟩,⟨Z441,(R u71 Z1172 71),(R u124 Z2268 124),Z3585⟩,⟨Z599,(R u26 Z1405 26),Z2486,Z3824⟩,⟨Z788,Z1612,(R (R u56 (R Z2883 u54 54) 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4140,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1021 u92 92),(R u56 Z2031 56),Z3378⟩,⟨(R (R Z491 u90 90) u106 106),(R u56 Z1201 56),(R u62 Z2345 62),Z3651⟩,⟨Z679,Z1529,Z2616,Z3875⟩,⟨Z811,(R Z1658 u92 92),(R u57 Z3012 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4035,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 (R u26 Z884 26) 50),(R u100 Z1854 100),(R (R u62 (R (R Z3182 u30 30) u54 54) 62) u64 64)⟩,⟨Z334,Z1105,(R (R u42 Z2141 42) u58 58),Z3472⟩,⟨Z535,(R u26 Z1296 26),Z2408,Z3724⟩,⟨(R u71 Z736 71),Z1569,Z2700,Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R u101 Z1898 101),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z369 71),(R u7 Z1143 7),(R u42 Z2224 42),Z3563⟩,⟨Z569,Z1384,Z2453,Z3780⟩,⟨Z771,Z1591,Z2843,Z3939⟩⟩,⟨⟨⟨Z178,Z4093,Z178,Z178⟩,Z993,Z1957,Z3328⟩,⟨(R u26 Z452 26),Z1182,(R u101 Z2304 101),Z3611⟩,⟨(R Z621 u5 5),(R Z1419 u60 60),(R u57 (R u50 Z2497 50) 57),Z3829⟩,⟨Z795,(R (R Z1630 u30 30) u64 64),(R u57 Z2920 57),Z3963⟩⟩,⟨⟨⟨Z289,Z4152,Z289,Z289⟩,Z1028,Z2052,Z3385⟩,⟨Z497,Z1210,Z2359,Z3666⟩,⟨Z684,(R (R Z1551 u90 90) u126 126),Z2627,Z3879⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),(R u124 (R u122 Z3089 122) 124),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z868 50),(R u50 (R u42 Z1732 42) 50),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u7 (R Z317 u5 5) 7),Z1051,(R u57 (R u42 Z2074 42) 57),Z3425⟩,⟨Z514,Z1225,(R (R Z2380 u106 106) u126 126),Z3691⟩,⟨Z704,Z1556,(R Z2645 u123 123),Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z916 u90 90) u114 114),(R u100 Z1867 100),Z3231⟩,⟨(R u7 Z339 7),Z1123,Z2193,Z3509⟩,⟨Z546,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2418,Z3756⟩,⟨(R u71 Z746 71),Z1579,(R (R Z2748 u113 113) u125 125),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4069,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z956,(R u37 Z1906 37),Z3300⟩,⟨(R u1 Z392 1),(R u71 Z1158 71),(R u124 Z2255 124),Z3570⟩,⟨Z577,(R (R Z1392 u92 92) u123 123),Z2469,Z3787⟩,⟨Z777,Z1598,(R Z2856 u120 120),Z3945⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4117,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1002,(R u37 (R u7 Z1974 7) 37),Z3339⟩,⟨(R u26 Z457 26),Z1193,(R u42 Z2330 42),Z3616⟩,⟨Z637,(R Z1494 u89 89),(R (R (R u50 Z2563 50) u54 54) u58 58),Z3839⟩,⟨Z800,Z1642,(R u57 Z2925 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,(R Z1787 u36 36),(R u57 Z3116 57)⟩,⟨(R u71 Z322 71),(R Z1075 u69 69),(R u42 Z2124 42),Z3437⟩,⟨Z522,(R u57 (R u26 Z1242 26) 57),Z2385,Z3712⟩,⟨(R u7 Z714 7),Z1560,(R u50 Z2651 50),Z3897⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u37 (R Z1888 u5 5) 37),(R Z3235 u64 64)⟩,⟨(R u7 Z343 7),Z1127,Z2205,Z3521⟩,⟨Z552,Z1347,Z2432,Z3761⟩,⟨Z754,Z1583,Z2806,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4078,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z966,(R u37 Z1912 37),Z3318⟩,⟨(R u65 Z418 65),(R u71 Z1167 71),(R u124 Z2259 124),Z3577⟩,⟨(R Z596 u92 92),(R u26 Z1397 26),Z2483,Z3801⟩,⟨Z782,Z1605,(R (R u56 (R Z2880 u54 54) 56) u64 64),Z3950⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4123,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1018 u92 92),(R u101 (R u71 Z2000 71) 101),Z3372⟩,⟨Z477,(R u56 Z1198 56),(R u62 (R u42 Z2341 42) 62),Z3644⟩,⟨Z665,(R (R Z1498 u89 89) u125 125),Z2594,Z3868⟩,⟨Z804,(R Z1655 u92 92),(R (R u57 Z2929 57) u58 58),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z880 50),(R u100 Z1850 100),(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64)⟩,⟨(R u71 Z331 71),(R (R Z1102 u30 30) u54 54),(R u42 Z2135 42),Z3458⟩,⟨Z529,(R u57 Z1251 57),Z2394,Z3718⟩,⟨(R u7 Z723 7),Z1565,(R u124 Z2682 124),Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,Z940,(R u101 Z1892 101),Z3247⟩,⟨(R u71 Z366 71),(R u7 Z1135 7),(R Z2221 u123 123),Z3531⟩,⟨Z564,Z1365,Z2440,Z3775⟩,⟨Z764,Z1588,(R u56 Z2813 56),Z3930⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,Z971,(R u101 Z1937 101),Z3324⟩,⟨(R u26 Z443 26),(R u71 Z1174 71),(R u124 (R u100 Z2269 100) 124),Z3589⟩,⟨Z602,(R u26 Z1406 26),Z2487,Z3826⟩,⟨Z790,Z1614,(R (R u56 Z2884 56) u64 64),Z3959⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4142,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1022 u92 92),(R Z2033 u36 36),Z3380⟩,⟨(R (R Z492 u90 90) u106 106),(R u56 Z1202 56),(R u62 (R u42 Z2346 42) 62),Z3661⟩,⟨Z680,Z1534,Z2618,Z3876⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z3013 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,(R u100 Z1860 100),(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62)⟩,⟨(R u7 Z335 7),Z1107,(R (R u42 Z2142 42) u58 58),Z3500⟩,⟨Z538,(R u26 Z1302 26),Z2411,Z3733⟩,⟨(R u71 Z739 71),Z1571,(R u37 Z2716 37),Z3908⟩⟩,⟨⟨⟨Z87,Z4064,Z87,Z87⟩,Z948,(R u101 Z1899 101),(R Z3262 u123 123)⟩,⟨(R u71 Z370 71),(R u7 Z1145 7),(R u42 Z2227 42),Z3564⟩,⟨Z570,(R (R Z1388 u89 89) u92 92),(R Z2456 u64 64),Z3782⟩,⟨Z772,Z1592,Z2847,Z3940⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,Z994,Z1958,Z3331⟩,⟨(R u42 Z453 42),(R u56 Z1186 56),(R u101 Z2311 101),Z3612⟩,⟨(R Z623 u5 5),Z1447,(R u50 Z2544 50),Z3830⟩,⟨Z796,(R Z1631 u64 64),(R u57 Z2921 57),Z3964⟩⟩,⟨⟨⟨Z290,Z4161,Z290,Z290⟩,Z1032,(R u100 Z2055 100),Z3386⟩,⟨Z499,Z1213,Z2370,Z3668⟩,⟨Z697,(R (R Z1552 u90 90) u126 126),Z2630,Z3880⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),(R u124 (R u122 Z3090 122) 124),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z869 26),(R u100 Z1751 100),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z319 71),Z1054,(R u57 Z2076 57),Z3432⟩,⟨Z515,(R Z1231 u120 120),(R (R Z2381 u106 106) u126 126),Z3707⟩,⟨(R u7 Z707 7),Z1557,(R (R Z2646 u113 113) u123 123),Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u100 Z1868 100),(R Z3232 u64 64)⟩,⟨(R u7 Z340 7),Z1124,Z2194,Z3510⟩,⟨Z548,(R (R (R u26 Z1314 26) u30 30) u58 58),Z2420,Z3757⟩,⟨(R u71 Z748 71),Z1580,(R (R (R Z2800 u114 114) u120 120) u126 126),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u37 Z1907 37),(R u124 Z3309 124)⟩,⟨(R u1 Z395 1),(R u71 Z1161 71),Z2256,Z3572⟩,⟨Z581,(R (R Z1393 u89 89) u123 123),Z2473,Z3789⟩,⟨Z778,Z1600,(R u56 Z2865 56),Z3946⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,Z1003,(R u101 (R u71 Z1988 71) 101),Z3351⟩,⟨(R u42 (R u26 Z459 26) 42),Z1194,(R u62 Z2332 62),Z3618⟩,⟨(R Z647 u69 69),(R (R Z1495 u89 89) u125 125),(R (R u50 Z2565 50) u58 58),Z3854⟩,⟨Z801,Z1652,(R u57 Z2926 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z877 50),(R Z1788 u36 36),(R u57 Z3117 57)⟩,⟨(R u71 Z327 71),Z1076,(R u42 Z2126 42),Z3439⟩,⟨Z523,(R u57 (R u26 Z1244 26) 57),Z2388,Z3713⟩,⟨(R u7 Z719 7),Z1562,(R u56 Z2654 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4051,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u101 Z1889 101),(R Z3236 u64 64)⟩,⟨(R u7 Z344 7),Z1128,(R (R Z2217 u105 105) u123 123),Z3524⟩,⟨Z557,Z1362,Z2434,Z3762⟩,⟨Z758,Z1584,(R u56 Z2807 56),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z968,(R u101 Z1932 101),Z3319⟩,⟨(R u65 Z424 65),(R u71 Z1169 71),(R u124 (R u100 Z2266 100) 124),Z3578⟩,⟨(R Z597 u92 92),Z1399,Z2484,Z3820⟩,⟨Z785,Z1606,(R (R u56 (R Z2881 u54 54) 56) u64 64),Z3952⟩⟩,⟨⟨⟨Z188,Z4130,Z188,Z188⟩,Z1019,Z2011,Z3373⟩,⟨(R (R Z489 u90 90) u106 106),Z1199,(R u42 Z2342 42),Z3645⟩,⟨(R Z675 u30 30),(R (R Z1499 u89 89) u125 125),Z2613,Z3873⟩,⟨Z806,Z1656,(R u57 Z3010 57),Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u26 Z881 26),(R u100 Z1852 100),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64)⟩,⟨(R u71 Z332 71),Z1103,(R (R u42 Z2138 42) u58 58),Z3469⟩,⟨Z531,(R u57 Z1253 57),Z2401,Z3719⟩,⟨(R u7 Z725 7),Z1566,(R u100 Z2683 100),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4057,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R u101 Z1895 101),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z367 71),(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),Z3534⟩,⟨Z567,Z1366,Z2442,Z3776⟩,⟨Z768,Z1589,(R u56 Z2815 56),Z3937⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4089,(R Z163 u36 36),(R Z163 u36 36)⟩,Z973,(R u101 Z1939 101),Z3325⟩,⟨(R u26 Z446 26),(R u71 Z1175 71),(R u37 Z2291 37),Z3596⟩,⟨Z605,(R u26 Z1408 26),(R u57 (R u50 Z2490 50) 57),Z3827⟩,⟨Z791,(R (R Z1628 u30 30) u64 64),(R (R u56 (R Z2885 u54 54) 56) u64 64),Z3960⟩⟩,⟨⟨⟨Z285,Z4146,Z285,Z285⟩,Z1023,(R u100 Z2048 100),Z3382⟩,⟨Z493,Z1203,(R u62 (R u42 Z2348 42) 62),Z3663⟩,⟨Z681,Z1540,Z2620,Z3877⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z3014 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,(R u100 Z1863 100),(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64)⟩,⟨(R u7 Z336 7),Z1109,(R (R u42 Z2143 42) u58 58),Z3501⟩,⟨Z540,(R (R (R u26 Z1310 26) u30 30) u58 58),Z2412,Z3739⟩,⟨(R u71 Z740 71),Z1572,(R Z2722 u54 54),Z3909⟩⟩,⟨⟨⟨Z88,Z4065,Z88,Z88⟩,Z950,(R u101 Z1901 101),(R (R Z3263 u123 123) u125 125)⟩,⟨Z386,(R u7 Z1146 7),Z2230,Z3566⟩,⟨Z572,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2458 u64 64),Z3783⟩,⟨Z774,Z1594,Z2850,Z3941⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4101,(R u100 Z180 100),(R u100 Z180 100)⟩,Z995,(R u37 (R u7 Z1962 7) 37),Z3333⟩,⟨(R u26 Z454 26),Z1187,(R u101 Z2317 101),Z3613⟩,⟨Z628,(R Z1469 u30 30),(R u50 Z2551 50),Z3832⟩,⟨Z797,(R (R Z1632 u30 30) u64 64),(R u57 Z2922 57),Z3965⟩⟩,⟨⟨Z293,(R Z1044 u5 5),(R Z2061 u120 120),Z3390⟩,⟨Z503,Z1219,(R (R Z2376 u106 106) u126 126),Z3670⟩,⟨Z699,Z1553,(R (R Z2641 u113 113) u123 123),Z3881⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u65 Z1698 65) 101),(R u124 (R u122 Z3092 122) 124),Z3991⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264373 ok2264373)
