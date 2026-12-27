import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2470910 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (lf 2751766533) (lf 8560226109437932765320) (lf 7584161865)) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 8560118009301034123400) (lf 132505178579089) (lf 140203907735783)) (node (node (lf 17044108140563) (lf 1695939) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 6241869907) (lf 16577781943)) (node (lf 6375596059) (lf 11732696719620923834398) (lf 6778806307) (lf 3260687))) (node (node (node (lf 1089541) (lf 1409031) (lf 1089541) (lf 1089541)) (lf 1026915284316102788) (lf 1925325) (lf 1080992019110232232)) (node (node (lf 9961593105864873607174) (lf 11274936360) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304007577771) (lf 1728659) (lf 508966138500743216)) (node (node (lf 118209782145171) (lf 123158724870216) (lf 118209782145171) (lf 118209782145171)) (lf 4026941476) (lf 12839366271999406604316) (lf 8255152189)) (node (lf 53328528793625) (lf 1153027619828400288) (lf 486445941139456068) (lf 3227943))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 14027432133) (lf 1941613)) (node (node (lf 3288604689) (lf 15033794656) (lf 3288604689) (lf 3288604689)) (lf 7449600047) (lf 122610110881943) (lf 1007699)) (node (node (lf 119307817394327) (lf 17047347326) (lf 119307817394327) (lf 119307817394327)) (lf 1107986675685277862) (lf 123710025162911) (lf 9445881521099734106334)) (node (lf 106113677910173) (lf 13758963909) (lf 61029808136231) (lf 3227973))) (node (node (node (lf 79790579942186610048679940) (lf 10201096216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 468400752277372936) (lf 53331750395977) (lf 1080994218402152652)) (node (node (lf 1237139) (lf 139650191573046) (lf 1237139) (lf 1237139)) (lf 11215908654132681310224) (lf 53332287234073) (lf 1126035161941164210)) (node (lf 1286173) (lf 16778674330) (lf 436900847076180000) (lf 3195139)) (node (lf 2617548835) (lf 127008023060679) (lf 1908841) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 10773348921001831055364) (lf 647245) (lf 132506789404901)) (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (lf 163834346455083) (lf 132506252353681) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 15033983072) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 16846151899) (lf 1040507)) (node (lf 3468267126628559306774) (lf 35738356260897) (lf 15504023779) (lf 3227927))) (node (node (node (lf 4630814725) (lf 12885426183) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 1925315) (lf 7315742819)) (node (node (lf 1695889) (lf 125355600674856) (lf 1695889) (lf 1695889)) (lf 792728653582860428) (lf 1728709) (lf 141303419314353)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 69825498701911) (lf 8188035132)) (node (lf 53328528777241) (lf 581699) (lf 486445941139210276) (lf 3178801))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 13758931085) (lf 7584194661)) (node (node (lf 14026940557) (lf 17047060606) (lf 14026940557) (lf 14026940557)) (lf 11745452199) (lf 9076798002144061571222) (lf 679987)) (node (node (lf 119309428007049) (lf 131955757547606) (lf 119309428007049) (lf 119309428007049)) (lf 1107986125593821334) (lf 140202699612319) (lf 1153061708850118878)) (node (lf 88521223381137) (lf 13490495621) (lf 4353927054535982366758) (lf 3260743))) (node (node (node (lf 110510650499205) (lf 13892780056) (lf 110510650499205) (lf 110510650499205)) (lf 128104447402149) (lf 62128917192777) (lf 62129856929895)) (node (node (lf 12013723795) (lf 12885549120) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 14564384969) (lf 974935)) (node (lf 3394471143134332141580) (lf 4362575901) (lf 123710025179297) (lf 3285391)) (node (lf 11208532131) (lf 1646665) (lf 57731273498665) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 876623) (lf 132506789404841)) (node (node (lf 918828891648401540) (lf 131951865233436) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204227498147) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 84022336846697872777953286) (lf 15436636262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405347) (lf 1126021967331868826) (lf 8523833435)) (node (lf 10671579287) (lf 35738154827808) (lf 15504007331) (lf 3244315))) (node (node (node (lf 13221568645) (lf 1105987) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 5436448837) (lf 4501501009324950700074)) (node (node (lf 1695903) (lf 12215222326) (lf 1695903) (lf 1695903)) (lf 1062944631225090188) (lf 52232641470487) (lf 8892402629997261095088)) (node (node (lf 48380659310614) (lf 15034081376) (lf 48380659310614) (lf 48380659310614)) (lf 279253416822489110) (lf 69825364418591) (lf 69826438225983)) (node (lf 35736342700049) (lf 1630403) (lf 1062977070778040484) (lf 3211583))) (node (node (node (lf 22541129293829) (lf 16107233392) (lf 22541129293829) (lf 22541129293829)) (lf 1384489) (lf 647239) (lf 13429734148749317144652)) (node (node (lf 11879587985) (lf 109963377180726) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 1777753) (lf 2023635)) (node (node (lf 1270064574955216914) (lf 131956428636256) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 106115288604825) (lf 9371950412022486253726) (lf 141304358772929)) (node (lf 123705863938193) (lf 125907840311429) (lf 135805726941351) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 101553310987325458780586000) (lf 69826572574767)) (node (node (lf 1253523) (lf 125357211287616) (lf 1253523) (lf 1253523)) (lf 132503030849705) (lf 119311441666201) (lf 8523800631)) (node (lf 10537361549) (lf 35738356211759) (lf 1013431976446263456) (lf 3178761)) (node (lf 12013854883) (lf 48933703852041) (lf 7047274569) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 10469212167) (lf 1335443) (lf 1335443)) (lf 774711505958748292) (lf 12175328519692063703106) (lf 128108474212521)) (node (node (lf 647185) (lf 105564391079976) (lf 647185) (lf 647185)) (lf 15771984035) (lf 6107586579) (lf 62129722499121)) (node (node (lf 118207768879251) (lf 17047249022) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 6510321741) (lf 2056427)) (node (lf 1318945) (lf 106115221553312) (lf 59930162520101) (lf 3178789))) (node (node (node (lf 1613957) (lf 1695751) (lf 1613957) (lf 1613957)) (lf 96218610196643) (lf 7315497029) (lf 15906726059)) (node (node (lf 3288473613) (lf 13423181896) (lf 3288473613) (lf 3288473613)) (lf 4228259887) (lf 4353854988144777773078) (lf 1007735)) (node (node (lf 10805780631) (lf 15436734566) (lf 10805780631) (lf 10805780631)) (lf 531458844581478422) (lf 123710025195735) (lf 572024230268092478)) (node (lf 87045020344130017658339344) (lf 55530505183301) (lf 1892455) (lf 3326271))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 1695943) (lf 132507057823949)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 5973401673) (lf 2056371)) (node (node (lf 10671579283) (lf 139653278580836) (lf 10671579283) (lf 10671579283)) (lf 12013887643) (lf 53332690051105) (lf 141304291655872)) (node (lf 123708011454609) (lf 56630687899719) (lf 8781695141208057757862) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 11544002588) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 1253509) (lf 13422362691) (lf 1253509) (lf 1253509)) (lf 132503030833321) (lf 123709622395033) (lf 17114783975)) (node (lf 4228128799) (lf 69823350956063) (lf 1153045214162190496) (lf 3326217)) (node (lf 1351717) (lf 3837319128084159954952) (lf 62129454227529) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3309933) (lf 548869) (lf 548869)) (lf 6778331173) (lf 8560262138234951729288) (lf 7584161833)) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034107016) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 30238247673875) (lf 14362001475) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607913) (lf 6376087635) (lf 16577650871)) (node (lf 4228112407) (lf 11732696719070564040734) (lf 7181492323) (lf 3293455))) (node (node (node (lf 2483101701) (lf 1409159) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 1794255) (lf 1080992018976014504)) (node (node (lf 1187975) (lf 13892911144) (lf 1187975) (lf 1187975)) (lf 130303739125925) (lf 14698602707) (lf 132507192074417)) (node (node (lf 118209782210711) (lf 125357748158536) (lf 118209782210711) (lf 118209782210711)) (lf 491570) (lf 1826911) (lf 7315628093)) (node (lf 53330676293663) (lf 1153027619828400288) (lf 486445941139456036) (lf 3309863))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 15906513101) (lf 62129722712165)) (node (node (lf 5436088337) (lf 15302230116) (lf 5436088337) (lf 5436088337)) (lf 4058562945784431853606) (lf 122609976533143) (lf 1007667)) (node (node (lf 101715094462601) (lf 123159664394326) (lf 101715094462601) (lf 101715094462601)) (lf 1107986675685277846) (lf 140202833862815) (lf 1153061709118619886)) (node (lf 123705863954589) (lf 125907840344261) (lf 4353927054535982596166) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 13087473688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468400752277356552) (lf 62127843418185) (lf 1080994218401956012)) (node (node (lf 1269907) (lf 12885450816) (lf 1269907) (lf 1269907)) (lf 11216124826914795094032) (lf 6510288921) (lf 2023543)) (node (lf 51131384602653) (lf 16778608794) (lf 436900846807679008) (lf 3227907)) (node (lf 3422855203) (lf 7896134315035445444742) (lf 62129454243941) (lf 3227987)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 630851) (lf 128108608659657)) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 96218878664867) (lf 8855446076609906966728) (lf 8855513644349823500462)) (node (node (lf 47832447000599) (lf 15301640259) (lf 47832447000599) (lf 47832447000599)) (lf 450611) (lf 14967070875) (lf 1007723)) (node (lf 10805829787) (lf 35738356162593) (lf 15772459235) (lf 3277079))) (node (node (node (lf 306264566675865605) (lf 12886007872) (lf 306264566675865605) (lf 306264566675865605)) (lf 56628003282983) (lf 1925339) (lf 7449960547)) (node (node (lf 1302663) (lf 126455112319016) (lf 1302663) (lf 1302663)) (lf 1062946280693907620) (lf 1777861) (lf 132506789224625)) (node (node (lf 18143619768329) (lf 14362001487) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680279) (lf 53332690001951) (lf 7248511036)) (node (lf 35736342732817) (lf 680003) (lf 130307497681093) (lf 3244337))) (node (node (node (lf 1368199) (lf 15435874311) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 1062963875027648652) (lf 62129722662989)) (node (node (lf 10805715081) (lf 105565330604086) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 9076770979996205891734) (lf 549504032302579762)) (node (node (lf 7969822190145161576584) (lf 139652339056726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719529) (lf 140202699579551) (lf 1148555360443678942)) (node (lf 106113677893785) (lf 125907571875973) (lf 4353927053985891008550) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 101716705222823) (lf 53331750363153) (lf 69826572574827)) (node (node (lf 12013756563) (lf 13893107776) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 14564384921) (lf 974903)) (node (lf 414364153214640140) (lf 532541) (lf 141302345490641) (lf 3293443)) (node (lf 11476967587) (lf 44535120453701) (lf 7584161895) (lf 3244381)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 745539) (lf 128108608430249)) (node (node (lf 139271) (lf 139648446742556) (lf 139271) (lf 139271)) (lf 15772000427) (lf 1728595) (lf 62129856946257)) (node (node (lf 84023517438318590189256710) (lf 16107044931) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405331) (lf 6510321755) (lf 17114816747)) (node (lf 14966579355) (lf 106115288670369) (lf 15772442787) (lf 3277083))) (node (node (node (lf 1155205) (lf 1597575) (lf 1155205) (lf 1155205)) (lf 88858040197222780681601030) (lf 6241787981) (lf 16040960235)) (node (node (lf 1695919) (lf 12886310976) (lf 1695919) (lf 1695919)) (lf 1062946280693858444) (lf 47834326425623) (lf 9445818464107209818288)) (node (node (lf 48380189523976) (lf 15301640271) (lf 48380189523976) (lf 48380189523976)) (lf 531458844581576742) (lf 105784551419033653416149022) (lf 572024230805094494)) (node (lf 53328528744465) (lf 1728707) (lf 1044961022799544484) (lf 3244351))) (node (node (node (lf 22541666164741) (lf 17046683655) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 778319) (lf 132507057873125)) (node (node (lf 14027071633) (lf 12214460470) (lf 14027071633) (lf 14027071633)) (lf 35737416622121) (lf 53332287348809) (lf 2023603)) (node (node (lf 10671595675) (lf 139653010145376) (lf 10671595675) (lf 10671595675)) (lf 105565532897432) (lf 1843297) (lf 141303419248833)) (node (lf 123708011454621) (lf 15369543813) (lf 131407143297191) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 131951596797976) (lf 110511187435657) (lf 110511187435657)) (lf 128104984289445) (lf 101553901283135817486237712) (lf 69826438324327)) (node (node (lf 1286291) (lf 126456722931776) (lf 1286291) (lf 1286291)) (lf 132504104607919) (lf 15101272265) (lf 7986798679)) (node (lf 87971467575436) (lf 35738356211743) (lf 1153045214564909216) (lf 3211529)) (node (lf 15235080355) (lf 3837319128084159971396) (lf 7047274537) (lf 3244383)))) (node (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (lf 1026915284316102818) (lf 1695949) (lf 132506789159081)) (node (node (lf 385055) (lf 11274838056) (lf 385055) (lf 385055)) (lf 1053937981860438178) (lf 12470404365078690807826) (lf 508967238281003088)) (node (node (lf 100615985504407) (lf 13422420040) (lf 100615985504407) (lf 100615985504407)) (lf 1466531) (lf 53332555702301) (lf 2056411)) (node (lf 18144022470681) (lf 140750441873584) (lf 55531981545509) (lf 3195173))) (node (node (node (lf 13221798021) (lf 1105999) (lf 13221798021) (lf 13221798021)) (lf 100616656707747) (lf 7315628109) (lf 16846282987)) (node (node (lf 2214731785) (lf 1409103) (lf 2214731785) (lf 2214731785)) (lf 7449485359) (lf 4353827965996922093590) (lf 974947)) (node (node (lf 10268893321) (lf 16107044943) (lf 10268893321) (lf 10268893321)) (lf 101717107957927) (lf 140202833862875) (lf 572022031244836926)) (node (lf 87046200935750735069642768) (lf 55530236715013) (lf 61029942616135) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 11543969816) (lf 40133852274697) (lf 40133852274697)) (lf 216195324652584968) (lf 1827023) (lf 132507057823917)) (node (node (lf 3422740499) (lf 125356540198966) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 48934106505241) (lf 1859795)) (node (node (lf 14698143899) (lf 131956831289446) (lf 14698143899) (lf 14698143899)) (lf 16845725851) (lf 53332689952801) (lf 141303352131776)) (node (lf 7084274890716363292816) (lf 98530627489893313900199942) (lf 9076843046387410583718) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 100066027552796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 114912724066449) (lf 110621361578709332567638062)) (node (node (lf 1286277) (lf 13423370312) (lf 1286277) (lf 1286277)) (lf 106114751766673) (lf 1008925627905540248) (lf 17114783959)) (node (lf 6375612447) (lf 69823216672815) (lf 1859683) (lf 3162383)) (node (lf 2751766563) (lf 114912455614601) (lf 62129454227497) (lf 3342687))))) (node (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 55528088969221) (lf 8560262142083443769480) (lf 62129453998121)) (node (node (lf 95118293082253) (lf 10469629980) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 123709085524113) (lf 140203907735727)) (node (node (lf 47830433718291) (lf 14362894422) (lf 47830433718291) (lf 47830433718291)) (lf 132503030800529) (lf 4501428942933745877018) (lf 1144050110474928310)) (node (lf 6375596055) (lf 1581121) (lf 6913024035) (lf 3326223))) (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (lf 30239321546787) (lf 1925327) (lf 1925227)) (node (node (lf 1302673) (lf 117659019165736) (lf 1302673) (lf 1302673)) (lf 130303739125901) (lf 14430134419) (lf 141303419347177)) (node (node (lf 6715326495144419672198) (lf 126457259802696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 409636) (lf 53332690034775) (lf 8188166236)) (node (lf 18143888220177) (lf 1597507) (lf 468429893160960036) (lf 3326247))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 14027432077) (lf 7584194667)) (node (node (lf 5436219409) (lf 15436447846) (lf 5436219409) (lf 5436219409)) (lf 11879702695) (lf 9076798002144061571270) (lf 811091)) (node (node (lf 119307280507017) (lf 125358687682646) (lf 119307280507017) (lf 119307280507017)) (lf 9076626847213796245654) (lf 140202699612375) (lf 1153061709118619870)) (node (lf 106113677910169) (lf 112713432342661) (lf 4353927054535982596134) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318121824421) (lf 62128917192781) (lf 1067481769849749676)) (node (node (lf 1466515) (lf 13087801408) (lf 1466515) (lf 1466515)) (lf 11216124835161333678096) (lf 5973286937) (lf 1040503)) (node (lf 270233571774644236) (lf 137450900242586) (lf 436899747296051232) (lf 3252619)) (node (lf 6644080675) (lf 8486430125394151096454) (lf 7047274597) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 125905424130211) (lf 745549) (lf 128108608659625)) (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (lf 11745468587) (lf 8265082710607389065360) (lf 9372026984762365821102)) (node (node (lf 47832446984211) (lf 15302418532) (lf 47832446984211) (lf 47832446984211)) (lf 417827) (lf 14698569883) (lf 1007707)) (node (lf 10805829783) (lf 35738289143856) (lf 15369789603) (lf 3326231))) (node (node (node (lf 1122437) (lf 548871) (lf 1122437) (lf 1122437)) (lf 56628540153895) (lf 1053962173398220994) (lf 8255299691)) (node (node (lf 1433735) (lf 131952670539816) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 14497235140) (lf 9445818464107210014928)) (node (node (lf 48930482233367) (lf 14362992726) (lf 48930482233367) (lf 48930482233367)) (lf 34638307581975) (lf 69825498701855) (lf 2089087)) (node (lf 53328528777233) (lf 811075) (lf 130307766132933) (lf 3309873))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 1695823) (lf 7584194637)) (node (node (lf 11879456905) (lf 12214362166) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 9076798002144061472918) (lf 2056439)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 8265145767599913156766) (lf 141304358904033)) (node (lf 123705863938201) (lf 15369609413) (lf 131407277777095) (lf 3162443))) (node (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824393) (lf 62127843385361) (lf 69826572574823)) (node (node (lf 14161240211) (lf 117660629778496) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 123709622509769) (lf 8523800679)) (node (lf 10805813403) (lf 4362575901) (lf 123710025113761) (lf 3326211)) (node (lf 15235063971) (lf 40136939708425) (lf 62129454243913) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 876611) (lf 132506789388489)) (node (node (lf 253969) (lf 11544100904) (lf 253969) (lf 253969)) (lf 11745452195) (lf 6107619411) (lf 62129856946225)) (node (node (lf 84023517546408279781031942) (lf 16107724912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499315) (lf 53332555816989) (lf 17114816731)) (node (lf 14966579351) (lf 141300197695665) (lf 1876069) (lf 3178785))) (node (node (node (lf 13221601413) (lf 13422362631) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 7315529805) (lf 15906726115)) (node (node (lf 927837191354318982) (lf 1409091) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 52232641372183) (lf 9445818464106941382832)) (node (node (lf 396334361072549896) (lf 15302516836) (lf 396334361072549896) (lf 396334361072549896)) (lf 531458844581576726) (lf 105785658228184424664121374) (lf 572024230805094462)) (node (lf 53330676293657) (lf 1859779) (lf 1062975421309026468) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 17046757502) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 909391) (lf 132507057873069)) (node (node (lf 14027202705) (lf 13893025846) (lf 14027202705) (lf 14027202705)) (lf 62125695688745) (lf 6510288983) (lf 2056419)) (node (node (lf 10537361555) (lf 126459138850916) (lf 10537361555) (lf 10537361555)) (lf 101717040758936) (lf 53332690051161) (lf 141304291786976)) (node (lf 106113677861009) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 3293515))) (node (node (node (lf 110512261177481) (lf 139648178307096) (lf 110512261177481) (lf 110512261177481)) (lf 128105521160357) (lf 101553901350691461298487312) (lf 69826438324271)) (node (node (lf 10537345157) (lf 131954281152576) (lf 10537345157) (lf 10537345157)) (lf 106114751766697) (lf 15101272217) (lf 7986798647)) (node (lf 1302559) (lf 69823350956087) (lf 1153045214564843680) (lf 3227913)) (node (lf 15235113123) (lf 3837319124235667931144) (lf 57731273269289) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 11274616839) (lf 1597603) (lf 1597603)) (lf 1026913085091496068) (lf 1679555) (lf 1080992019110461640)) (node (node (lf 647199) (lf 13087604776) (lf 647199) (lf 647199)) (lf 97318390292645) (lf 1761491) (lf 508967238281003056)) (node (node (lf 118208171548823) (lf 13893173320) (lf 118208171548823) (lf 118208171548823)) (lf 1466515) (lf 6510321693) (lf 8255283293)) (node (lf 35736342749213) (lf 140750441873568) (lf 59930430971941) (lf 3326245))) (node (node (node (lf 1105927) (lf 1695879) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 7315496973) (lf 16040943787)) (node (node (lf 3288473609) (lf 1695916) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 4353854988144777674774) (lf 974899)) (node (node (lf 14563877015) (lf 16107823216) (lf 14563877015) (lf 14563877015)) (lf 101717107957911) (lf 123710025195679) (lf 141304358887647)) (node (lf 87046201075363972919820304) (lf 11953832472922519257092) (lf 61029808365639) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 100065759117336) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277372964) (lf 1958095) (lf 132507057627309)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 62125695639569) (lf 5973401625) (lf 1859763)) (node (node (lf 14698111123) (lf 139653412798566) (lf 14698111123) (lf 14698111123)) (lf 11946770586) (lf 53332555735073) (lf 3162371)) (node (lf 8264866511433774596240) (lf 98531217785703672605851654) (lf 9076870068535266164902) (lf 3244369))) (node (node (node (lf 7379454313395251101828) (lf 105563585773596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 85772108710020) (lf 1695811) (lf 85772108710020) (lf 85772108710020)) (lf 132504104607917) (lf 1794139) (lf 17114783927)) (node (lf 2080595991) (lf 69823216672799) (lf 6913040483) (lf 3211535)) (node (lf 55528088969251) (lf 8560262142083443769540) (lf 7047258185) (lf 3342691))))) (node (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (lf 6778298373) (lf 8560262142083443753096) (lf 7047028777)) (node (node (lf 112710479126669) (lf 13892812828) (lf 112710479126669) (lf 112710479126669)) (lf 58827026554915) (lf 132505178546321) (lf 140203773485287)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607889) (lf 14967070931) (lf 2056315)) (node (lf 6375858207) (lf 35738356260913) (lf 106993846205060452603936802) (lf 3211543))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (lf 56627600613411) (lf 1794243) (lf 7449976939)) (node (node (lf 1433745) (lf 123156577386536) (lf 1433745) (lf 1433745)) (lf 130304007577765) (lf 14698569875) (lf 141303419347153)) (node (node (lf 7895918115861830975622) (lf 131954818023496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 491556) (lf 69825498701915) (lf 8188166204)) (node (lf 35736342732825) (lf 565315) (lf 486444291670442020) (lf 3195179))) (node (node (node (lf 1122439) (lf 15301640199) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 15906480325) (lf 7315742821)) (node (node (lf 10805715085) (lf 16107536496) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 8191327264458147414166) (lf 811059)) (node (node (lf 14563877001) (lf 126458199326806) (lf 14563877001) (lf 14563877001)) (lf 1107986675685179542) (lf 122610245099679) (lf 1153061709118554334)) (node (lf 123708011454623) (lf 15369576645) (lf 4353900032388126785574) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 10201194520) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 53331750395921) (lf 1957999)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 11216124835161333628944) (lf 15101272279) (lf 974951)) (node (lf 414364153214640154) (lf 137450900242586) (lf 123710025179345) (lf 3260675)) (node (lf 3615787041520735256611) (lf 8486466157489704943750) (lf 57731273498697) (lf 3342675)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 745551) (lf 132506789404873)) (node (node (lf 918820095555379332) (lf 126454307012636) (lf 918820095555379332) (lf 918820095555379332)) (lf 11611234467) (lf 8855378520966094717072) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 417811) (lf 16846119067) (lf 8523833451)) (node (lf 14966595743) (lf 35738289143840) (lf 15772475619) (lf 3195163))) (node (node (node (lf 11074084997) (lf 1597447) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 1679437) (lf 7449960491)) (node (node (lf 1433759) (lf 139649252048936) (lf 1433759) (lf 1433759)) (lf 1062946280693907596) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 17593863946248) (lf 15033172047) (lf 17593863946248) (lf 17593863946248)) (lf 65425170161703) (lf 69825364451415) (lf 69827243663423)) (node (lf 53330676293661) (lf 1614019) (lf 1062977070778040516) (lf 3326257))) (node (node (node (lf 1122313) (lf 16107044871) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 663631) (lf 7315693645)) (node (node (lf 14026940553) (lf 13087719478) (lf 14026940553) (lf 14026940553)) (lf 1071953480082866342) (lf 9076798001593970114710) (lf 2023651)) (node (node (lf 1270031589472165906) (lf 126458870415456) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 101717107875993) (lf 9371954918371161129118) (lf 141304358904001)) (node (lf 106113677893777) (lf 13758931077) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 110512261111941) (lf 125354526933016) (lf 110512261111941) (lf 110512261111941)) (lf 128105521160359) (lf 62128917192721) (lf 62129856897071)) (node (node (lf 10537345171) (lf 123158187999296) (lf 10537345171) (lf 10537345171)) (lf 106114751783081) (lf 123709622509721) (lf 8523800663)) (node (lf 88521223397517) (lf 499741) (lf 1153045214564909264) (lf 3350935)) (node (lf 11476983971) (lf 44535120453641) (lf 62129454243881) (lf 3342685)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 876635) (lf 132506789388457)) (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (lf 15772016811) (lf 5839151123) (lf 62129722695729)) (node (node (lf 100615582834835) (lf 17046683715) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 6241869853) (lf 2089211)) (node (lf 999887088878043286) (lf 141300197695649) (lf 57731139264549) (lf 3244321))) (node (node (node (lf 1351813) (lf 13422878792) (lf 1351813) (lf 1351813)) (lf 88859811120685952352403462) (lf 6241755205) (lf 16846266603)) (node (node (lf 1187857) (lf 1597612) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 4353854988144777773126) (lf 9445818463007429755056)) (node (node (lf 48380659310600) (lf 15435874383) (lf 48380659310600) (lf 48380659310600)) (lf 531454995955236886) (lf 105785658223678075989245982) (lf 572024230804963390)) (node (lf 53330676293649) (lf 1613893) (lf 1062977070777794724) (lf 3309887))) (node (node (node (lf 40134925950981) (lf 85772107743256) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663433) (lf 1712335) (lf 130307900350637)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 53332287348761) (lf 2056403)) (node (node (lf 14698127515) (lf 131956697071716) (lf 14698127515) (lf 14698127515)) (lf 105565532782744) (lf 53332690051153) (lf 141304291786944)) (node (lf 123708011454617) (lf 1630279) (lf 9076870068535266394278) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 92369446043676) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160329) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 1286297) (lf 139650862661696) (lf 1286297) (lf 1286297)) (lf 97318390276241) (lf 14564270233) (lf 7986667575)) (node (lf 2214846487) (lf 69823350956079) (lf 9445746397715736690848) (lf 3293449)) (node (lf 8338730055520019054755) (lf 3837319128084159971336) (lf 7584161893) (lf 3293535)))) (node (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026915284114751620) (lf 1794253) (lf 1049465172316979368)) (node (node (lf 647215) (lf 109962437656616) (lf 647215) (lf 647215)) (lf 97318390292621) (lf 1794259) (lf 508967238012370992)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 4094058533) (lf 6241755165) (lf 8255283261)) (node (lf 35736342749209) (lf 140750441808032) (lf 59930162274341) (lf 3211559))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 3984911095072614285324) (lf 9224444023324234498218)) (node (node (lf 5435957257) (lf 14362706006) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 135804653084887) (lf 1007715)) (node (node (lf 88520954929289) (lf 17046683727) (lf 88520954929289) (lf 88520954929289)) (lf 828762948696850582) (lf 140202833862871) (lf 140204578824415)) (node (lf 88521357631641) (lf 11953940561512599404548) (lf 61029808365607) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 468396903785332744) (lf 1712209) (lf 130307497500845)) (node (node (lf 369322658980085779) (lf 131953610063926) (lf 369322658980085779) (lf 369322658980085779)) (lf 62126769446929) (lf 6510288969) (lf 1728691)) (node (node (lf 981871590655615122) (lf 139654083887216) (lf 981871590655615122) (lf 981871590655615122)) (lf 16778674346) (lf 436900847076180048) (lf 3187075)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 3293521))) (node (node (node (lf 7379454317793297612932) (lf 10469531676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118005452542083208) (lf 123709085556881) (lf 140203907735787)) (node (node (lf 1237015) (lf 1597519) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 6376104027) (lf 16577781975)) (node (lf 4228112411) (lf 11732417495893667069982) (lf 7181475939) (lf 3244303)) (node (lf 6778298403) (lf 7969930299079227113608) (lf 7047258153) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p2470910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cd638c86330c722cd43a14b3196620e7a59ac6d306bd2cce298852f13852cc638b82f30e9e1f340a9835d06c21b4c18d8ae30e851e563ca80a0965f03fc53b41b9814206e43cac77b10221e52596c65b042616da595c6870e852ca63a8839e899b116c22b8576898f131c36884cc8f37204c3cd4b278dfe0f842664b258ebe1ef2591c60b0b5d2c8616a82dd163f0e0452dca5b01411e064048780959b0d541cc4a478d02291c5664363851a0d761b186d906b92c760fc8980952b1b9454a4b1b8406230a58cc30b13292c5e37486eb11ad2c5618583329627183c34086b49623080c5204b0f83320e7a586c36f06412c2e185898e9613013c2024b078b1216c2582c36f06452c0e1018324960304642644aff8c8216da57ec2130b1216ca505c3430682046c5054afb847e0d02546c6e515192be607f84b8868f03fc1a349a7934e181c2f888aa934f269c44f4af7903e181c41b49db8602276a57ac6fd0e8e1d1422e86d90c760d04121868a8e93047c0a547478e921b343a34af388ba115c35a4af188d21a82577ca2b06412bb630a85ae95d71af41914ae98e121ca2573c58915992b962c4858b0d1d2b8e31e829a95c3082c14782a895bf0a3c0fb4add94560c8a56dc4950a4a12da56cc7090e6d2b5e408875d00151f0640787c095ab0adc34e4ad38406168a568c07705012b3e07f84ba8eeb203c3ba4acd8df21a042ea4acb8df2164437049e586962792564c4cb099a128c2a74ac78a3a1ca2562c36b11ed1f5e3eb8418958718cc35a4ac184460d2255fc30b066d2af636884ac957711ac1fb4ab98e32088255bc6db0bbd2ad603b84029567160c2c2897e9563041c0818764955f080c4c04aad88d20fe2555c22304c12aa608586f706692a9e1ec85c6954b0bec17580b492f30b844bc80a0952f138454b4aa3821604c23bec77d01412a862be85c2953f1b5c2bc844109592a761218340953706bc1c84a998c1216c254bc4690ac92a5637588e08fa31f4420c4a938ab204c2548c11f06852a3e02f8136951b1b9c4ae4a8b823e0d3c1a14a8983f20c92543c2d107312a1609f82789507186c35b4a8184760d023f6c3cd0b691f4e3f6876988321da43e94a7f811a0aca53ec22d0b8d29ee36b8a79878213a42564a7780be13940994a75879616ca525c5890c1a292a539c60514e311a41fb4a6f823e0d12536c5890dfe0f8430585da932b1bd44ca4a6b8082010c19b4a698dde1c245084a678b461afc3934a6586be0d7438d8a638322057a530c22d0bea097a110c31506c1086e10d80110441297e0ea830112f92976050838314b71e0440487b494b319243934a57879a12b252ac589078e182c2d94a53842a0f4c2d94a518a72128c2624a4f823602d2526c3750719292e10685b085e30bc405a4a498ca6162c2d7406d80da0f242014a478daa1d0a3e6c30705e602d2068c0d1058e02d23afc75f0f9a1062522c11f07c2132a521c66d0a521ce2520c57d0b4528fe4098760947b0f9c30983e294770d84285874a94731c244494a378e121c9a51ac25503c208ca519c6270c561682518c1930a16153a39dc3f5017e0fca39cc73b0d721ce2517c6bd0d861cda516c68505e21ad2515c6c30e5128a651280b5144f054c1b04a25851a0d7a511c3c70b5d2886336869a943f1f3c20c4a1d8dfa0d0a50dc153032d286638b8754942f14fc37d8744942b0a3c1b24a1382ae10b2508c5290e6d283e17480b4941b0a040f48282941708fc05a4a0985f2084c1414a07841a09fa502c49d0df6132a501c5890b5d28061b4839093ff190435849fd8ade15e40c781da93f7090c13f47c990121f224fcc71706cd27de1f086ff099527d61a189f38d9a0d824f8c3c70b6527be11d8317068927b611d827893d71bf43a149e98afa17942d249e7803e0ebc1d8840293cb08fc4f1c33f0da60d1a4f0c23b062e0cfa4efc2ef047e0a024eec45708b210124edc2ef016927362c689cc93b31bec26449d782a21e1c3c7c8130f1d27564ea82f505f223d24eac8b30606231a4e9c2130c3209f23d3c8130f4d27462418404939f1b6c25649cd81e2007a4e5c8f103ae25324e4c89f1246185c49349c78326057a4e2c66f0cd2270e05084190efa270640987ce937f127426549bd8b1218342eb49bb8322039c09249b98a5215824dbc1a7072126d629187329367127426449b1845a17124d7c65b05fe0acc06486b6935b137448f49ab893a13124d4c6410e4d269e2f989248ee30284032877b10221dc24d2c4dd0261268e37a85c50d8e0cda4d0c0cf04f91e163e5876f81421dbc3c2499f8a3a15824cec36b0645266e0f7824e93330bf41cf4997838e076405a4995845a0cca4c9c49d099d26460fc832092e31bd44b8498f84060c824c6c1b5071d262e04282b2931306bc1c74987894e1b824c2c617060a0a0c06786b68ecb002c050876110261df23b1c00b0eca1d8a4c1c30b06452606185832492ff002c20c8763101e1f424bec351074525ee05082e312f31dec40887a892ef07440e180b492eb074c1cf49738c22090c14044298852007a4b8c22d0b8a1b1c199496f8dee042c26b84ba92db08c433785c492d712e4364833492d30c2c1b4832292cf259c26a84df123d259e4a184d91241259626a84e310d5258e1e384ac92c325844aa85eb12ad25862fb85e512b5) (ReplayFast.packedGroup 6 0x6cc09b4bf780be18141314ab7956e133a5fac05304bd2fbe0098bee97e7007400d8013105d2fc623289c297df006c00e87f894e7017c5394bed803a006c4084beb80be13845394be98af61b2a5f2c22917c92f9e3fa853297cb08945584be388a21e141ef4be18df21a1c2ea4bdf929a17fc4534bdd920e24bc421876497b70b5c32289c297b312243a686b697af0e943f2876497ab127c29d8bba968f0bdc1748b4697a70c54147820b047607dc3678340867f0d345e8839905d62a9408d833e97a30bd41a88398979f0f4c01d866105650cfe18a833f06861b34380835f051e09325e6c28f16ae00725e5c2fd0ea60e7a5a0c31d1682006a5e4c93109c621a25dbcbb712612f1e48e84df12612f1625084ac9787218c26e881a978321d42718952977f21142718862977b25944a184dd10d92eee38d85109773254c26a894a976f13544964bb591a2139442e4bb390ea139449449ad976626b44324bb389b213944354bb1975e21b42728920975f138c26f8864975b131c26486ff07c92eae2c586e093f30c544fc4ba9863a0c6c2134ba782ae1c6c1104ba5861a0c3c3b14ba38e36056c1104ba18dca2a341238808973f1b3c1a44b9d8e3624041b04b9b862a2e2e38b835e9663019c06b4a3d8e2e0d8250fc2eb05f624524f9c6d313e5266e29385290fae1da43bf876d0b021b2a48cc8a90c9222b248ac0b51223054c1ae490d8e561c9c28b851f0e161f42484c87704062232482c30b066917662ec86cf0bb924060ae842691ff0a3414787e7016923ee01a808e91cb2b5c3b187990fa2193c10448b7855e0aa432a865b003a004c10e489d8e9e2cc200fc851003d211642288b690c7205c4314881904e2272417c82b1101206e420882e90272134409481190362042407c849101d202642a88088ffb207c3fe47f990461fe23fbc8370fed233e22c8a3c885b20f421647e590761f923ddc03d0f750ec602683b0874b20c41d248338096266a1f3c45907cd0f8e22c83e287cb11641f247e7907a1f9a1efc45107bd0f7622883dc87b711441ed43df87520f7a1eec3a907b90f6e1d483da885b20cc216401d803a10b2009c0130859006e00d842c803f245400f48b79212007a431c863003d2276467801e9103239400f482f920a007a409c911003d2046440801e901f243400f48099232007a3fec89d003d1fe645b801e8fef23ec00f47e79202007a3f2c8ff003d1eee417801e884f109c00f43b18762007a1d2c3a5003d0ece1d9801e883b107400f43af875e007a1dac3b5003d1db63dd876c8f731eec3dc47af8f761eba3d2c7bb0f491e763dd879c8f1b1eec3c647798f761de220cc7f9083102863fc80a080171fe400547df8ff21f7a3bbc7f90eed1f8e3fc87f68ecf20243b3449b901e126a3d0c80f0f411e2640787888f8f203c3e347d59026287a3b0c8130ec11efe40987be8ef720443bd45878ffa161a24dc7e309351e0e3f3849a8eff1f9424d44198faa1062050c78301411dee3bd80a08ed71dfc050400b8ed6002a3b3c76700151db63b6800a96632e2c5984b2185b62c82505c34f14152ac60208ab094530c5451447cf88aa1f3a559c3ad156528ee38d8a3a939b0ed44e64771807e1dc24fac31513e925b637a896c97170bf45c5406d89ee01b251ac03f146929062f28a40947b0ec451e4a25862a2892504c6171411277e1a589de846f010c11b4233808608ca088c041022108d6021823489370eac24d4587875a161a33dc4550cf511ce22784728cf3115433c453788a614da299c4530a6514d62298534877f0e9c1df43bd874e0ef2032c03f00c9018e01f806280c300fc03043df808a0f7a1eec04507b90f6e02283da88e3113c2384475889e11d208ac0410229044e020811295cb117457240d188ba034203ec04700f901e6023807880f7011c03d448f88ae123a246c4570919124622b84908917115c24541278092049a092c0490249266e164899a849b012c126468b88ba1a2a125c04b0495093e025824e8a9f116c2a743d5875e0f52346c45d0d19154622d85508a9b116c2a643e787620f9a1f1c3b107c51a3e22e868e87cb0ec41f2407f808e01fa571c2cb15c528c622d8a30937701244dd4b7788b6115c5bb4a13907a20cc5a18a1297331d3c1d04b978cda2e562be85c49727133c4964b918ea22e3e29f8572971b1bfc1f085d4956b0f8455a47818f02028251fc00b147e1e1a5c5c74f073d2e2637e8b878e2e1d2a5c2c30f061a08043b14b838e6a1a7416a87330d3a061c16e8a5b94b60dfa5c0c10b066d2dfe36785b496fb090416749c18a6610644e087f08ec31d840054b7b8a462b625bcc0c512f12dde2b8893096eb19b439a4b73845a097a5b8c3ad0d952dbe2ff860312ad2db634d86a10cd60b744e14b6b85220aaa5b4c17b0abd2d9e2c681f696cb1b542eb4b638d8e168a3aec00b04121d74408879896c3168c5afc6c706492d7629f848309da15ba5adc64105610bb617f82ed01692d66147835e96af1c641af4805852207da3e7c4190cf21f3c409880496ab148c2624b538e06048c1a14b518db21d125a7c36f0e512d36024804b10aa1bf41a44b4b8db20d025a4c11f098d2d1e05a8b45862a0124025833e96870c545a0c71905260d7a59fc67f0e852cf63848724967719243924b398406255a59bc65b0b6d)) (q (ReplayFast.packedGroup 6 0x4c07e4d5b9ab60cda6dcc203061e0c926dbc70b0c8e1c9a28ac5151b6b149c2b04db38fa21dfc38786ca9b6311a42af4c9d8afe32726d7c18706fd36b633685c49b57047c38184eb137d36a6324872a9b4f14746d2c36f15b9366e37c8d9a9a93145c6a44da386de0c9a6d0c6c30e4d293e3808a4e9b3f0c241904ad7895a0edc5af85a48f7b2b5c3de83bc9b3b0dbc51b4aef86de2bba6cdc6890e853666101832693f70d3c4fd4d97830e158a6cac34f0236052a6c9c34f12e5364615c85650ac203140c3876a9b1f0aec15b85c4931f1b1c4c74d8d840e34ea6c5c3211b131b1c2d24d8783fe1d8a6c2c20305c535f60e78d7c9b0719f42c78b8c9b030be453f4d7f8d8212e26bec1c1016935ee27489aa9af3162432d82130b612d4605e80bf0d4125f60e5897c81a31bf41ce839b16a203426bbc57b0b6935d601283be95cf18245734d3f9a7e1c9a661c3e1198535ce29f874d0e8135c634086f90e8535be05f80bb0ac535b664f84b69ad70f6425b4d6986160c826b3c2f90d5d35961858aa89ac7029c03d4d6183fe0c825edc2df0c9a2f6a6afc3d9097935763f885348ecb06cc09a4229845208943b24d5b84aa04ca6acc1950249354e37a810b09b60f646a94d578a7e131436b87449aab0c443be4d53866e354636484ba9a9f08b46a6c3750de22c526a5c5131a931c343944d478e521c9c21d8d458a261f426a1c1990731350616c81b7072114962958525138534fe35f85a09a7b1dac69dcba506452c463248b1096a306340c78b509a7307e459b4d37840616a269ac1f9064d34ce29786ef0cda1cca698c37706f2270a68fc5ef1a3d34b63228d2c9a5f0b5c5ed89c31a5b1c2c3934d2b8ce219ac4e14b85864e2e141914347868e04d2694c02d006e09fa693c4690bda2882692c1a9133d348e11185c89a4301742368d1c9a3f19bc34f4d1d8bda0f641fb4d1b8bc61bb43368aa0972f178c5cb4d198a4626aa68bc6bf0e49345602f830b0dea08b45308337040207ec5584b5196a20d0a689c3170e02091c1a44d1181b21d82687c4690ac5343626584c5032a342e07081249a130da41c74d078a46158a564c4cb15921b7c5a94d0187b21722325c70f1a01190e321864a9a0b0eec5d24d03893a12b2680c711138533fe07f84c699fb0b4413c4cfb8d8a170a67cc7110e652fc62378bf099ef042c26b8aa90d9212e2609c203182533d61eb84bc99e70f642e14cf188d2181434f4cef845a2e02676c3d3006e16da675c20f042e10a2674c5890bb5339e1b98ce583460e3a671c76119c31f141ed4cd98592336266fc2070649337618d8b5899b70c740aa836099af1bc466b4cd983de0a6a178c30505e1335e18583750669335634983f299a70c541a14cd187b61f1c3e847858b8a170c115878507b5333e0c68124999b12b4665c03907a933260f8824a998f1b0c39a4a4f869a0d041a18249149d331624a849712fd330e381811f137d330614c81f6997f0c5c18c83ae997b0424082876486230c441898760997714fc4d54cb98e321d3465bc6fd167d32d6116826099670dd4378873699631bbc2948732995f0b341254cad824212944fb4cab85b626da315c62b0d952716350869d08de11944e24ca98cda1bb434e82530b89329e17d898a98ff016463f8136994b0afc15d825c99470aec3e74ca18ce6170a64fc6c50b8d32763e885810ec5326e40c887f1385326616983770719325e3808591048e175a401c2c113851eb63be80a10ec21eb41728c628833194420c8802992b0b941304c93818204da648c2d9191f06c41c84c8d92ae25343a689589917068408381349913017c1fa4c878cd61cd2642c39916a62a923e9c7d30a41320e02f83f6990319343924c7f85ba030c3504c7d889e114c2af4c7b94d6209263cc44f08aa1a6a625c581189531de2c4860b0b6131d645d8821116a270a639c9331216211c4e14c718366016c09b4c6f8ef631b63d482e498d70ccc5f2833498d306c43b54c678b1a16d2632c053040a098a631c26303c20982630c23704c1112e046844a98bf0edc2da4c5d80b2069409b4c5b927a0074009801b003d3166241857498af0b441cf4c5585b6314e0da839098a30b6c4594c4f86fa0dec3be4c4d84062d82625c1fd0b4531260d08c47830604c261ec059187931160d68564980b1a84602846f0ef9310e12e802304c1310602f825e987f010401f8134987b06c409b4c3b889e115434f4c39836a30d261bc3b3076a1b8261ac44f08a6158a619c2d500be11a413082bf0d3d30c6029802904c530be3f88532947f28fc08a4c2d82f205ec39b41bd8f2a06f2615c45508a61cca5b8c3ab16e13016350869d08ca3012614c8a31851192e32587d09853004c00e801b0ff9309e2398562984b19b437687328fbf1f7c3d14c238c8615fc2d14aed87862bb2591c3c3164530862bd85a2983f088c60ec0ff06912fce4758bf29837177c49c4bed80262fb260cc041007e04ca60bcc070e8530561bb83790ed5304e2be85e90b451d7e239875f0fb1304607f8132981f18cc3454c0d836a069c4454c0b91aa0074009801b110130262ea85db059a1a32163c2c70d15301e333869c980b19ac3ea4c0387ae0fca508c6ef14212dd63768b7498031dac3e383dc97ff1bd411685e917fb15f42e34bfb8a4e14b44e14bf980b2) (ReplayFast.packedGroup 6 0x26045adc36b1195283e00b8011142a02345e64919847a390a45bc017002228541478e79063622dc4888918916f005c0088a15051e39e445482a9116e07e445685f716be2b3248cca1f05da226448c836b146e2e2c45745e3851e005c0088a1519ba2f341ae86d50e2e02343f681530bc6283c45488af16b6005c0088a15179a0234147835d02a6283c2f18cdd0daa1fb415488b703f239ea5adca1f05da22644568ae186d637c2507c01715c20bdc50745e3851e0d7466e86d5002e004450a8bcd0fda094407b816d1432178c4aa8ca911e5178e18d8cdd0daa005c0088a15179a1fb4046828f06ba03dc128816d14320d5c38b87070d9a178c478895906d639d41a081e916b61c9a2f1ccdd051e0d7407b825102da286438b85e311ee32a61b58d988bc70c6c66e86d5002e004450a8bcd0fda0234147835d02a603dc128816d14320d5c38b86cd19520d040f482a905a20bb42f18b391cf932a62be85f3159a0bb46a78ddf0c9232a2566c2af055219040fc85a294330a3c1ae8153002e2a94566828f06ba054c00b8011142a2f340468cdd0d9a1b5c18d8aa5073e0abc15488b71432111c0f484ad0692139c55c4b39967222b2741c0f706a93a061b58d689cff0dac51b4e7d9c9223d273dc8a9115a377c4554d4f92be23d44ad8d4f11bd39e61078e7705611fb6107865f0fd939de32b8e76916f0abc32e88b69cef197c00e4e7591b625546a788f09577017455d4e738bea08b41ec86f709b226542e385c90d8a1cc425b4e7186d20c9a50ac1570e362ea450a4e6f817a04da349c2dd05aa2fea11bc7110a4e1ccc349855e82031d843cf823681bf040406f4e6b8db2378a734ce6b11aa209c0e087cd1afa39a44584e6d8d6a110c3574e69851a0d740ab816f1cd20aba735c8b105fa0e64735808b01e605c4440828f06b939ae07b80fb01e60d5457088809cd3197432a8c0a9ccf185c13e4e6581160aca731c73705821cca730c0590269397e02f88d0967f1c4c59f4e5d8ca616c272dc28d0551396638d815706c12d5e31c8b56960312945804e578406239272ac529196215842b1866b0a262fc2729c7810f160452728c6c30641393e3278e4d8a321caa725c05f026939261b583269c8f08040fd87629c8b0d341a147958f2a06ea721c31b0b22082c56f4e4186161bd411683369c7f0a4c32a867d0c7d38f60ab8bba9c771b6c2d74e398bee1a7a4cdcb7113352f3e02c8764879f0f3c5e74e3180b638c2668c3a919a129163818a44973b00545ce4cc18b26330271bc04b009a176271ac45908ba17624cdc45313352e0e6158b829a5f0b7c6974b6d98f22db24e2cc3b1389364661a8d909c670da454d4ca98bde32a25e7c035179d355601f8d549c63138455d4e03874e380a695c4551a552fc62278bf08a4b114c292496b8dee25aa114c043045133de37b8cf6997b010465e4b3388a62cca619c605186531262718c4897af1eec5eb4bfb88a62fea67dc6f319f533462298cd09c2b1b6c70a491586962452708c34b1c212c462f78b109af318246bc47bd874e1ef2699c7111a6533161d58cc49937221464d4bd3869e2f4a5e6c31b179929162788a449b8b18346e2402f869600ba68fc2d51a3d360632e8d80948f1be45234b6b8cae2daa6f1c74f1bc538be37e8afa9ae71bec6b94a998b122a62660c31b19812c8e2c48b2295db19645764be3808a2f8a5d0cba1152938363818e0c9b07183c6c14be18b1e2f825f7c8bd17dd173e02585ce91f7112447d48cf809a233a1f3c04d07cd0f9602683e496d7083c5b54e259282004c7124e2d83de09326aac05900a63552715c29306c938a60678078887b11a42f683f282d310f40b44e27845a354a1ddc3bb040e1692712c941003a006c4044b9d863a00640078b9c9c4717b41ec8cfb99f612ea710c6cf0b61387e121870105dd387618a83409c371c0c55c4cd18a52149c6684ce98c3216ba177c60d19d100be4ef823f05de386c017827a87c701341f14e1b814e01ec4ef4b5396a602d270cc0cd00f609fa70bc31515f53856256803901c20ed2709cab9068538461cd839d05de35f2707c5ed0cda36fa5fec591047a175a2f3c5e717f938362528121099d382e23581b70ac938262358562954f179c2be8aa69c0f36dc6a34e0588d60fe2701c3b9077625fa700c7090e6537fe38b87429bfb0c640934cfd83f233f26fdc04900960d126fccab913f137ae13d802f0501375617b806704220a0a540c3171501327e64f84ba9573039c6ea4915862a0d0c1a0823f047637ac17a8301016a24540c88ab90535178e33686490bc61a726fbc66d196137d637683770cee1cd26f9c70916e937c63248a369bdf013c1414ded8fb211ca6f5cd7d073137a618b8319105d379e3d787d69bcb0f842014de38d0a1d0a6efc6491bbd378629687369bbf15f42f185a2972f1bb45cb4ddd88ba116c3a04ddb8c661a3a6ecc0770505375e03a82829bab06440934dd380aa04da6e8c53b0e2a1d125a7c7090a3a2d3a6e7c317048e0d1203ec07d02953736016814a8b9f173c1f24dcb862e0ec26e4c00f00320872066c27b019a09fa6e3c709158d37162c48215041a0ec42ed4bed910e2fb26e1c36b1b830b6c1c64dbf87b21bbc29485c30d7e1cca2eec6ff0c260f842ee4dbd80be138409b44a7894e038c2884dbb8036))) (q (q (ReplayFast.packedGroup 6 0x97c12e805918dd1eb62f0893d11d63a544a08e7306f6041c0fece7b17f2040c08385e1127a23f441c844d156207f43d6893500be185448e4e7b907211346218bf918dd39ce47e844d066e0cc41bd837d1aaa04ca5e6c93d04d623545e6892d0dd6116422d830b066e03fc27584c6979b23ac74a89410e121784375830b066e2f3449c8e73123a185449a857d0d9612ce25985c69bbb24f413588d5045a24e45e6c609155e24d2332c45908b611744ca8333066a24e411180ff156d09ae475893d065209ac4348af30cca24c45e6892d0dd23a544a085291d1a29a47318ddc9c8720e42268a5a9bbb20e42268bf91892296a5e6c8eb04d621a4381845908b612744d584cf09d203fc53b891c95e7116422d84d109ba2bca332c93d08ae07c422e81f284d707c449e845708ba09ac0f9c75303e509ae0f8893d08ae11740f9826b12620d34354874f1282350c4968665179a0e626a1c34d0e062d2608f8cd28ccb14a46a1856084d7116422d84d1169107ce74d86b283e324f46ee826b03e623ac49a893d03e21a9432086651c8639fc4a04d4f88b611743728d4e9aaf24b437d8d5683e724d40f8893d0c8209ac35281f3155e2352610c4f30add07ce0f98665982624e20f9c5e108b21174307870103e6177c2bd8ad283e7091c48e8e8d03e63a3422b845b0e4a15bc2ba84d103322f34547886883e7247441c844d0846109420d89310406312c2d185a90e4a15fc28e85131c062fb406c8e7a83e309ac332864108b2117474c89350bfe3a7449c820303e21c0461085d483e338d412884590166117412581f303e21754366835e9d3b24d41018a4112693a6e17e88bc9d3324f46eec65b1179133626884dd176e13344344b4996922eda266c1d70999264e101825e84d724f445e826b1326228c6ee8e979306235274ac74f1ce9264e49e8665114622f4211826b0cb624d44c9893905f21904212841b148207e4154836f17da022c07981710fce0c6c0fb86d506c937764c989390cb624d417c86411bba1a947468727148207e413d834b1bbd3a3622d845d0e122e244a04ddd85f23774393840186d623ac1a5839a84d724f445e88a30c8210041354ddd8e0e1c246ee894084d70be422e826b08b61d1c4a08e7f073623aa579c92d159b1c0c4d544019146100437386eb15e51006111893d117a196c49a842311460be43328641084a106c7468941146e0dac1b788eb17da2b3420088d4959b090c1a5893907320d742be85e502de2b32200c641127a108c45e865b126a3a344a087090e4a28dc1b588eb0ea624c4289841b084a0dbc5f686a511460be4332830b066e0d740aa8e990afe1b2c06e840103f23a5c154878302de042c74a440188b2115c52085a30b4e24e42fe83b712322474200806f0fcd3a6620d8423084a24f445e865b126a190451b836f17da19941ae830b0e121c9428c851306d623ac45182f911fa11343eb83251d2f23f441c81f903fe081c154876d02de040c74acbd110d13a363a78e8c9d27116437286e712822b9c49c4af39272090c46a426b84de09ac5794e91878e0ff26eec6fd1bb93a3e5c488d49bdf131c49649938c2238d2332c8bd0cca24f43208423084a106c14782a305420a9432d893513262bcc747874f0ea625043848a370e4a0dbc5f68e7d03320e5c5e688691792304c09b8def11453a3e3208e8d91d63a2e1b58e898e4e3a1e3618322932724f433286410d4a264c475845b08ba0dac51b8d4f8e8e25024c9c6410542196c352899311aa1bd42f089350afa23f441c844d0846109420d8e7512821c246a7861b123a0c2c3658a410b420eec51b872503fe0ee41b7839f0a022fb40cc8bcd03a621a45e381310206042c24d87671b65353e4518e751282178449a857d0b72187c1f48a410b42312c1028d4e9ceb116c22e87469a9f08b437a88390e121c9421b839f179a21a43de83138626040c19b4993926a116c22e8b89128239fc475839b0696304c4514665884a106c49e89391a9e199415089350c82116c22e8993062a1c045c489410e1239d42f0860f0d4a184448e88a30e4a3a1c475839f03322f3443484e500be04d410180ff1582097a743c45d08b62e244a08e858c8239fa73ac45d0e02116471a85d5048615ec45185ff15a5353e212865b0c12336471a499391aa24e449e8641084a106c2ca8665051e0a8c15082a51a9e228c308845d08ae1ad473a89410e1238d411184590846109422d841b0e4a39e41ba88eb0ea624c428e8bed1cfa06641cb8bcd050621a45e4804f026a03fc085892d0dfe264a73ec17302aa39ee07d87e69cf31bac58a4e7588b6117438b86f90e95353e212841b0b2a1994150893d051e235449c8641016609441258e350d4a353c4a08e438e2e1be46ee4d4f927224f471a860f123a1c2439387251a9e377e1b588ea9a9f116422d845d073e06645e6886900be139409a80ff021624b455bc6ff156d2f3621184250836075c0e589310a3a2fb25b7c3751ac92d56234869a94332dbc4564a1585da1974157433984062552198c3390d7a0cc2507c6c70d760cca45bcd1b184a0f5c5aa45e38bc6246450788b7002e004450a828f1cf233743838a1903d2091c15482b1143e19045e6872704060dac4784a1986360a3c2f1859103ee07e466e86cd06ba246407b816d14320d5c1a08bcd864e) (ReplayFast.packedGroup 6 0x235415e8d5506920d5c07f83850266016472143cb87d2002c3848b75184a061c32489350c8a19343208423084a106c192832303f608041b78bed02aa1f9c1e58d77001619b438486e50c0623f441c844d0b861b2c6688503198a270212bc00b0c9224d432082510d222dfc71083c70c41053600588bd0c9224d4320886904a2053438086ff18ee235449689ad123a042c0f8c05f026505360058649126a16242dc86450c9a180c4a087090dca1a4447e883908b2109422e85df1812088c305891d09ca017c13082dd05aa1a5434c87350e660fdc0c38b3317c5037e434800b0c0631bc67789410e121b940a68691107211642118425083622f473f8a3706de2fb40aa81f106522bcc18a8b8319ba19b4338866b0fce24e4010870104ae302455b86c7064a1b14363800b0c0623f441c844d03f6080c2c38c7f0eda037c3b74ab788b2117412b85df04462adc18f86cb09261b8255bc00b0c06097c2d1805f126a182c48e42578016180c2bd858915a624d20f8c41b08461094005860310d233bc4a08a3706de2fb40aa8e7f11d62cf445e86e504a220e422680b311aa26ec1aa830b03e20df41bd8cdd04961f9c0108d6112722adc49684dd02160cdc11282570d3a1a8433587310866331425c425785a2095c1cc81990269358638486e50016180c47e8839089a08b43368c250b8a1a7434d84ff0b060b7421989c299df116c22e8b8911aa1bac185874b0df61be44968cef127131be45e88690016180c20d871712821b941ad87070db21b5412888390846109463782d105b6358415588eb0c821c9c1b78bed02aa05bc04587e7073207dc1aa8329048e2e0c336893898df002c301871706b61b6436a80a918de0ac46ee8649126a16d401a88fb02aa1f9c0fb822304c2017c1e3891c9bbb002c301841b0e2e2504372870711fa113421184250e4e1a741b7866d0ce22fb449c8155011609ac3f3822303be091c12e82611886235418f805915620cda637c00b0c06250436686d50d221164212841b0c82198434e866d127209ac60482230c1631bc1304d6185a20aa445e4cab86da32aa55bc45908b6117455b4c77816631dc305820f049638d26aac3411c36278a6a7c34d03960e625dbce47064d29365db86fb1ac127763608c24927b16040f347ef88b202cc22e86dd0636092c2ef466583de092a0f8c665155224b2018c0ff0979002e6aa845d08ae07c449e800b0d6200c445e893110d20b4417e88eb06d6314a018c8bd1aaa21a40f8893d08ae117400586b108b202a417c87ef09a2139448e89dd07fa00c403c47ef83e224f422b845d00161ac417c88a30d5a1d344a087090ea623ac6a78d5510d20b4441c844d1bbe37745748391149a326451b8c910876069c61688d50ede1fbc40685530a421aa427984170a0213fc496891d0e6612dc1ec86789bbf07c449e845708ba002c35687531bbd355622e845703e224f400586ad0d6235543a984f511d60b44211842508ae116c20d8ddd06da2fb40e685709bbb115c22d8391033215c26aacd551179358622c845b1bb9355649e800b03e2115c22e86b10d5a355446a82fd05f223ac3ac8d611145377626889ab176d35861b58b87161635a449a81f91c412e1e22d845d170d355622d845d17123a6c3ac4bc78d7e1712548c703152126261b48988868f085c10787e683e703144e1400b917a07cc1b5893d1ce60d1c6a7800b064e081c10089350c2e228a354c45908b6139c566400b86d635544a08e7f08761c2473288d5127a1aa42a985e103e223f441e883908b2108c05880a9084a116c20d8323064e1b1c186830f174a07e40058801100e1e8c5e384171a9213fc3288bed1cc61ccc1018679114608cc15582b30c36171c045891d07b223fc706892c978f1fcc38488fd089a2f1a60dcba51ac21d8a5e3c7d10c4e377439a873306f214ca1a3c1f306d63a1c0f985e1127a24c41b583471146185c308861b126a24e448e857d0776306a1a3c1f306d624f44988e730e4e14642898e93068e18546cc8934868f24e4128893d126239ec1c285e111fa1164226891d178e187c2ca84190c52189c6ee85c5125a088c11688d51b561c0c4348357036a017c1a34e938bc224c447e8839089a18243078935123a381c101898f07762e941904e7b8dce3a4c49c89350c2232a44514e7386d62b72732c8fd107211346aa89410e120dd452687370e6a28dc574838f0c4e0aec21d84ff185a03044e14d4f8dca353c3a689409bbb178431486270c8e24d430a8609123a33cc49c46a988ae116c16886a9072206642ba4d55927a116c22e874d0e8d2f36071815e83e707c449e845708ba23ac0f988a306061acc3a9893111462f3445e4d3b8422399260dc8fd1072113469d8e06979b108c212841b179207f40798da717d92f261088033056507f641e80b101521f9c47f820b055507ce47581f1127a115c22e81fd03e624c23d6c6cd0daa116422e8223045a306a135c45908ba1b5436685de83fb154c13588d50dd623ac49e8e95128237745e68869179239cc08585e111d609ac46a86eb127a3a544a08709179a21a42a98bc91ce624b43d687350cca07f433b82bb127209843078c6f80be24720fec1070bc223f42268d5503fa097a3d6cbcd10d209ac46a85e111d61bac49e8e951282154c5e48e73020e20e4226837b0f5a)) (q (ReplayFast.packedGroup 6 0x1624642c3150dc131fe3038603124d116e19c845a98ef11744784c6f8dca2b145754c4988ba2562622c049009a132a610c6850169034606889ea9727084c4624b87830604d25bcc2b91a792dde11189e296a72ae41b04b4781d61442125c1e904952d0634085d696372224379888e962b0ebc2564b03924a136c4a34af396362252569c3d310212b2618e8844956f35642624aa592de14da545c56509fe14da527c6410b61293616d8390945336441c74a15893a1332005c00b1429276e00589da943f002c73b45e38016178a505c00b1b75245600589149383002c5a94997801638424bec00b159125de0058d7c9283002c52742f180160bc249cc00b1909004e00580128037002c00d493580162d02498c00b154924b60058b46923b002c50f401d8016007219fc00b067d2276005889c91ff002c50542ed80160bb23e6c00b0f9923f6005899691d7002c51440b5801602d246ac00b12ed22f62c4865b1445228e1b588f2878b01bc1e28de4910f1c5c18d8aca90d3080c32485a2907b023401b82a890730dac459447b8cbe20e2034c069078a11ec2034839842e0f442db47e786de0dac43e47ad842200b413e46a9807212b2140c0cf01aa0a02318c0e5063622022c3c5090dc1140e2c787191c7d1336274896288bb1af4581445b8d7a0c9222cc5fb0b45115e2b084330ac5113618a8344884b012470a442387b210f220dc2df191d1006381831515150d1e3358630829b02fc34f40b3836e0b7c1c840b188de3112054c34b1c39002e0a6840101ee002c4a0845d08b62e2446a8347061602cc0588931015220e42268869120a0cdc15e81330262312405d8b1e8167106c434800b1282116c22e8b8717121bec05988d4883703dc200c00b1282116c22e8887171223540fec36f130502c60058941068e23ac3a8800b1cea2502054c00b12820d1c475845909a229343a884cd1aad002e1a388eb00161a4439680a90eaa02c40eb855309ea2dda058c1fd00161a4439680a90eaa1164058845b0802106c48e87ad1272140c49686a91a16131a20dc42308b2115c30c8e90880307f400586910e5a02a43aa84e709e624b448e8503080107f600586910e5a02a43aa834711d6108c212845708b6106c49a86610c9228dc1b788bd110e0bd40e9857109ce13cc496891d0a0624e448c8e7d011603cc0fe426b86de2962054c70900160d1c4758423015223f441c844d0b0e24b413589350fce0d441a5886911aa20f426884e709d224c448e84690c021eb449c866d144230945ba869f0c9a1914296852706f625e43e8805b03661f041fc8dd3077d20f624e845908b6131c26287ef937627ca3f3c34711d6108c3f3839a88031eb449c426b80161c241a388eb084609ac46a8a5908021f9e17a88bc84d7002c2fb86490b0e24b424e86e50e120d1c4758423015220e4226872706de22f444382f512fa09ac49c866d0afa2dd434d869d12da0df45bc426b86160ca422c80b108b61bfc26780ff1376049419b80e9044609ac1b045878dca1c24005834711d6108c47e8839099a161c49c87ad126a29641b788bd110e0bd44be840110d22354085890506fa0dec1cf89750332395449847ad8e12108c22c845d0b1218342ea8a531c6a1b3411e87e70f5a3884320872706de336c44347ad8846084c45e44cd895e0d1c26688ea8b0f140c48e800b0cda1c2422b845b196230844984503801619b42f586e50e120d1c475842309b20f6471185c916ea03fc111832d11aa0d2c4f1434786d60d1a211c0a911450d1e1a389410a060dd41bc837711aa25042c389391cfe2504005864d0c8a108c384800b11fa20e42268c2507221ca427f8bda884725041c288fd107211340cc8423126206dc4e1851315d1140e1a389410e12002c05488a316ea24e42c388d50de228dc58a86490446140c49a4587801602a4451845904861c041778df11269140e3068e348847002c348845708b61d5c2ba434788ba116c5c48e9681bf193472640b3821624b2054c0a911aa0c2c059800b0152235437580df0c06094422c845b06c227cc36f87ef170e24e44a0822d0cda1c2419b87330b9203fc25a8b92816702a446a830b00161bac06f860304a21164059845b08ba1b5436b86cd0e0e1eb438b8337128203fc267835d125a19942ef89390cda309425a85c88153140c06f800b107a108c05880a9084a106c74685870daa27045f6836f0e4e22f43208649126a0d741a385b507a623fa4e0c83d015202c428180df06ba22f407d88fe8b0f037c1104503884a108c20d850306de161a281c00b0a0619344e080d911fa20e45db49c1801634b447e844d0846109420d87d11a92161e0798bec8a07037c3938707063a0d821e5c64d0a3e1caa06fc42301622f3407b80de84af0dac4c1414d88b6117437286eb1d1e250206fc00b0c0621a421184250836053406f88bd03f2095c4a08a3706de2fb40aa834716c224d212bc71719dd0536434825718de0534677894084af002c45e8649126a108c212841b03f20d1c0aa8da317d9053639688bd079631bc0a68cdd04ad0f2e434845908b6134457984dd137637ba12bc2510c82002c324893504ae02cc126870912722dd461281870cda1b943488423084a106c28183cb064618841b785b717da05541e987e68a0721a4005860304a20c24363830b0b8a) (q (ReplayFast.packedGroup 6 0x12c12482470a960ecc05a8069002531be63786eb0dd2342c4768e9111953a4e22f83f29d2303e408f8dab1a2639a2637c0a91a16217a5a5c21111912a5663786e5015221d4374894b152a047c371834d19a511761a7824316960bbc22e83449d1f0d3c12189e29d1b121c58942a38e2a0a8a595c713165539f62a580b49cf7130c3a54e778e2a15143a54e758e2e336a739c3d3042e16d2734c0f1076139960ea81c50169395622f83f89acf18446b34e4d848202d2721c01b10c538fe1b882d7071938a6009801b003a203a706c11f09de14fc4d940d581aa1aba6fec2470bb537ee6fd88fe940f08ec5034deb975635826b9c6671a53148c3a3407380e602d2651c2db19e12d2e1a782431a512c5e3068a529417189c651499181de20ba1e2c0f711250a8e2a2874481531b8c15180a9078a1b9c3758a0b0ea22c5c6e888dd0a7e0d2c3a2874715021b6438989911bd52c5e37586e305460f1450580a902522c5c57587510a7e2d2c1b788b110f60bd44ba4b178ea21b8c6b98b169bd738bc4e0868b11fa0c045cc4d7384860d2c5a589e30682150c6fe4b9189ce074c5c84b4b84860d2c5a5874491ab1a0430888d4919f177c46785d6991f18041f94b658c221a042ec4b5b83fe1db246acb651ae50f1657583c50dce228a1e2c3c50dd62d6a1e2c0a905461b943718ac50e2e323c3f3883909ce1274622853f09ce26ac24e83c504862eb409081230e961a242e680b511aa0bdc2b887ad019e0ec4105827c991f1ba41b588ec9323005400688128d73264413c40a981521b9c1518c8f0dd6237437186b9122b0d2c48a804b1c39374637386e9128d02a664786eb1ba202a446c4dd18dd6323c50582a31b4e02a443d80fb11621c5c48c8cdb110102a615186e3015135f636e82430bb637ac22e40a9848602a2647ca0b05461b8c37386e90dd6342c47988ed1196127412183c511ce35f44788c8f11de17f437188f50eb61924234869b0cce37fa2eec71317550f16121849d09d232b41f086130bba311426285db17c2151439f86dd0b2230dc1e280129b9718342c48a53153e1b82647c6110d0217645d084c3171131de21b83f297430c541a44a9f848611741774a79847e02d250bcd610b65282e15186e3152a2a3412180a918dd1af624e8a7888ff1c6c6b0445d8632372a151c6e518ee0a8c45786e9114a11743a88a0a88bb1b9415188a71b4e21dc45788950e2e336c2f180fb0ff90a8e63b82a30d7a11fc22e4a0b8e2e285a22ec7510dc63744094845d0a7e285c24e84e70e8e1c4c5c88c4503a62a7c505445d8dd211744a24a9f8dae14fc3a884e7153e2e8434488fc98931c4c71446bd989211fe35e871708fd307600d801e9557139c6b08d0288ff31dc15186bd0dd21b9c3a886e50dc6285c3a28743162e251c70685430d120f3423f84f30ad2247c58b8315155511fe256847f0dbe2d3447e4ba1898a15bc23b83e488ff15e4256847f0dbe2d3405a46bd85461af46474aab80be181c3718a7701fe0e7c1a482d115551af636c86d70dca1af45d088928d7b1af45824ba18dd2252c2738a950dc6285449486a901e629dc5d08c1c953f139c54f4c498dca3122706c7510dd21b9c3718b17128e27ac6e886871b77004c00d801d103530ce00d8013003a21125e0c3af0b650a8e5e0871705452f7e0fc825e90d3117c35944cd8c0e17fc49142a38dce133415186b9929e369c44742a38546133435c8bc10dd631dc43488d91c7e2542434c6eb1b4e30cc43d46b98d7221a4445826b129921a63018da710d22232266c2a317821bac3738c77099a253c46c894d17be38fc4348950899b0a8c5e086eb0dce31dc37286e3099a23744aa85ff118a21a44ad874f1bc60c544cc8b4d12ed13361518bc10dd631dc2668c331aef39a446f4c3398ee38fc22e895694e711cc2af44cd89c60a8c5e0860310d213346198922899b1bac301886911b61ba44a2849d09d232b407d880f062e2b2a151cbc10dd61ba437386e3054636ec37586e90dce1b8c6d38889111e35dc43d42a397821bac37486e70dc636ec5e086e90dce31dc26682a3128e256c3a78a1514e624926b0c3d3079a355e2168cc9803600741d74a739b7a06644cc88c485471bac37486e718ee04a437185890546383424e8cc90dc20c5446f44cd89c61ba43738a73128e127461984cd124929ce2718bc10dd604a42c482a314e630cc4684a7389c61ba437386e314e6358448f42a38b121ba46ab8a550c162c5c51182a3117d38fe3a7868113d538d600d801d0026204a714c68713d52f06372812912a62f0471486d518921b946d388930dd2252c5468a950252355c4948c3312be1824464865b0b6216bc2f18ba71686085c1e6801b101130ce37486e714e730cc5398bf91b7a06845f148698d7621a2714c6e51892323e37286e3152a2a34374894b093a323a70dc58d0dc133266f1874f0b121a0430486e10bae27ac6644e15879a197c2db4e11982226fa151c2a3173538361f1894715ce25226f7c0e101f9379612383409bbf1a0430786ac98ef1af463b899d113135f62c48d5898ef35f46858c769bbb03fc09a4dbb929e23646bb89429afb1bac37486e718de1b8c68588f311da232c6bbc5891ac312746acc7171909355e1e3860b09d20f8420183fd01f638a2685c36b15d533be00e87f6991f) (ReplayFast.packedGroup 6 0x2f866b78260931f263c2d241a383463a4447741b7836e178c4604b4b8406106257cce9715f12c961e3861507f923fe6e388888347068c07b8a6c849b10e43de41a3834603dc43b83690a3a2b720f7c0c50ac5068e07b87e7193233946e38323064e21fc40c8885061a0c3c10087611a821df20a2c31503dd036e06d88f712a6068c12684eb1296257427b892917c213444ae84f712520f6456d85f110aa0d3c07f81170236051425e84bb19f614ac36285c704462c945a588fe964b257449483d90be2215449f891710a609e413f82d105e2257c30e8469138a10f433485951a3a10e45928d7497c30f642f8834f01ee224c1b489e304463a9c2e34b7783c2171a47fc8091192051e105827905d20bdc05a413d86d2222206dc0db11de068c126813d028d145628a8844828f253c27584f7028d06de07a81b68a2b2f4c4604147828e250c268834f124217c41ec80f701f203c40d6888b108a14541b48e71047633f41c645158e62348c4f141f38ec21e7c11941b781de211206dc0db036e14a427588ec836f036c0d188f309a206dc07f811f11da13dc6af88e6836f036c0d188f3049a0d3c26884eb11da13dc47385f107b206b625b86c516ee171a06dc24d04a2068c26884f701b603fc024811f062a06b422985270a5a14a44a3883f12061c241b5872715d22d3c2ac8889072237d45ed81b7016e23fc75188be836f14b4229897a835b3a740d6884b126e228c3848ae91c0228dc6728e6317c106b674e81ad09721b244ce41ad925620fc48f870906d62ba47008df519ca14642898673138606dc70440db849a068c26884eb1d56094407b81ad01b6373c44740db865204a43f38e9d19ca145406d878906461b0c6588c2b0ce6351a0d6c1f3109624dc492888f035e0da41c88ce5071e06b4687837712f507ce74e85151d2a12e425e86c1092a114474d87370e6637d40d7836906f219cc1c8856308ae07ca28ac91f111206bc1b481ad19ca0e3c1bb85149d5703dc294834f09d6251c48f88890be206bc1b4838f0e62278c1118ea98b8a3a9e36383228a2b115c61a883f1112192c3b785150e6619cc3eb4ea587b20fd2750cbd3117d29e65a28a7913c539f632d82ed0565383618a835f068236fe1648e2c849b068c6df88f711de2d3c38488f31052238c47484d1065204a427588ed0a5229a46588e631c1a19cc28c85130faa1ec427b837f049a239a706ce630ac2157c61680c3037136fe0d18dbf12a6253c49789071086229c1b587091bea39f26dfc1a301ee13443f38dbf10a6245c4578893176f06bc514c51d153637445db8a289b7f36fc5a788769b7f134427b89a709d63a747068ea108aa36fc49b4ea18a523a5464c8ce5169e2ba451b85190a263a844474dbf9b7e246a751c6cd11d53a863848e01184a19cc20c89c304060b6474fcd6f04c53a761d483ab120614a425b4e4386d237445db8c991c8509360c18d5e83df07bc1264e9b911e3a661ec88829c1b20fc4958903111206bc1b48dd115360e3c5db8e0c9d2b010402284bc80e7011c03941ef869207bc1af4d7f86d221e2126c34906be0b2412648cf91da14a41218701119d068e6bf81a2919f233c3608af90899233e29482430e021ccc33383410dba233a6bfc70104861e2e1a78e1c8347068c47b88ef0f1629b65a7887c835b06b4704478b94da068c47788f71132134441488e90e020ca4094816109d613dc1f188ed11ce14a46bf856308d63a5c25c878b03063a54508478b81b61e2c3c087091cc53a5e36483229d2b1c2447b4d7f8c0e14a441488e91d2a3a5c0bb8d7f18593a5e74b81b89d2b3a543338e009d2f3a1c7314e958182017413182610406088c47885890bbd068e0d189531d2324bc4838843114e0dac64c8e7d81ee222c6e88bb71c8737f41c8838f1c1b0b6460a4dfd833a06ac3b54dd1861e0c8a0d1c4f703452f8628985190c4e2f843e74ce586f2339206dc11101b60c8a600c4511801068e19480f70345373e28e836d15d1068e26887e70346214c49f88af1252224c0d7899f0a3a2a6c1c781871c160b4c52e41a38346371c43b41a38b7232645a7888310fe206444284eb0e122ba473f88891962144c28c862703461f3a685c7011b9d2d2673187cf0e652a5624f8e3c951b1c04124834888b716446fe40a9952a1b9c22d894f151a1b8c05488711ba21bac70688dc88b72a546e886e70dd6237405488710dc62d2454a8dd10dce1bac46e80a910e2047c371845b069e334a5a6c1ff0ec1116e54a86e71156116c54a86e711e62a543738b4d12b61bac46e80a910e2374437184eb093a36ac07c8c4507ca0f1c30a88c5139a196c2d74b4d952a1b9c45582db1ba21bac46e80a910e2047c54686e50dc638cc4478717062a2e845a688c50bc623ac053824c995b03dc43d4c6f823e3a3a5a4c34d169101861fa873b00c12c5e73e874495d703e41d84a9f8dba2c5c54f406989e201a254accad18de2bac54a86eb06de21ec45885e31cea03e44404a87950e0982637caeb195a1ba4637834d168a342c3718b489a170dbc44488bf03960cfa656c0a9152a2bac1b7885710b6178c73a8ca381f6218a401c013003a390a0d1ca4d1b8202cc6518d2d0346200a5f0c0b313852c9e3898715003929b607b87e6948b033c3584069823e0f845228cad0c1629b45938be10946))))) (q (q (q (ReplayFast.packedGroup 6 0x8c41178ab089af135c4dc4cf78a5233da6abc6a9095a0f046ab4ded880e00b407e4cc788ae37b42b14079878e100c1fe80cf005a01e231cc3c108f2331a1b2c63906c93c2618e83b09e0f33641a44a0b946e2ba421d84ff14153c1638c8baa9e071dec3ec84748663088c1984f018cb216ba77fc71b0dc13bf61b58b849df7189c77cc5830b8517b62f685ef113d35460858d509deb07fc103836b1de93bde32e86b69deb0c8c73f8db71a920c3c4724ef381e603ec4224d519aa22aa2778c4ad0d5203cc1d74eef8da23332776c4ff1dd7125425b4ee985ae318a663c65d08951ae60858cc70d720cc272ec58b1cb93b9e30c8dcf9b9e27c2772c2d91d99116e2c48609153216bc22d803b80760eba771c49f01f20ecc3f6801c9dc31b5c38c871b1ac212b26e3c0571b8d3b7e07c801e9b130c841db8d88994703cc6514edd808a010c2e34edb8f4a203276cc64f0b413b5e38082430691331e3788cc715513b56009801d186d3ae603983fe830305dc61686c3066905f60c0817d145e0cd23cac38f071a03043ca49ed8dea27b222ec70108b917a637a85e89d631bf46fd4de58e02379255ac6131569059e15c81668fc331f43f04e7d8dd23ae2233c45508cd2bae3798aea92732d1449c41a38dda068a2dfc6ef0b7d32761d68c9c9b971c046e5445d8c1a1172711c6f31c4527860068e7c8bd317a44f04147802e051a6fdc34f1bf5379618b8de49afb1b4c6be48d58df6235255ac4f115692afe0548abe980301146004a27862a289a553c6f3154d2a7e3698a9e9ab31bf46ac4afd8c1a2bf245ec60911791fb62c687ec920b02a44824e778e063ac2546c31515192e8637d8e7696571bf45d046658dfa334a318c6f91655116e380845a88930c543184035889200d2164c2c90cc93b4e01f8043103a0b6c768c60304c13b3e34e869f086a11c216fc2df1d9b06ac1c84ecb834e3422764c6410d390c4618883349d8f0ba405a4b078c1a2c1a762cc1f026929be3818a6e99df1e841194c698036004c677479582f61e52631c19f18d131866318c609d870e9c1d685a09d831c6c66d4ebf80be09824f7c9ef0e32006a6ebc61b05e2375c11f827a9baf186c1788dd701693af639d8b329d771c2439a4eb98bbe0f5c25d4eb78c8229024e8c61b13a13ad61d483ad0b852a763808a9c9ca701047294e7d842e39f2759c65b0d6d3ac62528121099127fe33389fe9d5f017c30382629d5b191c3924a7385961a3a3f0c76f17f61f845394eab857a1712751c6670d613a5e3bc87e09d2b35bc09a4e8f974a126c365498b91d60bfc4c54e5b8446013c13e4e2d8b1616c2715c0bd004634f267fc7110a4e1cda4bec43712f92bfe0fc8afe81b733fc06d88e1158a260a6e7c0f91399371e02e822899ff33fc47780db1a9b095c46c45bf8e120dd42df890509622b622dfc30b06ea1b2c6a685bf0e693716105823d04f928ce2fe8a329adb1db43c14cff81b62c545a78cac99cb33944444ccb9996340a3c9c76b1b1a0c9a0b3c565018a1e043c9815102cd2a862f28aa09987078411a4caf842209f2637c2131c412ee61748e5a962b03dc57cc7e713052bae26985f507b235b2567c5e3094203ec1d94a798e122dc2536c0f1145303e4408446797e219e43e7880d08ce1dba0d1c66d0345261e18e898693df0c740aa8e2b003527b611685f30b92268c1eb8cfe93c308b45ca49dd9886018a1eac04100860cc201ac03507a9264607a899092fb10ec2d448ff8bb61754397c1e9195d07be06081ee8d73199c11185d8878b1b2c39785c4827b170439c40db827a036c1a788f712a603dc44981af06d20f14380824307220b447478a810682045c404830900d61ae21e2c13d11ee036c07b889306d2254c0d7834f078a01dc1c882d101e203e4193880903f227b21e2c95d06d224a41f284df1b56252c1ec834f01e203e419188090d922b3c4f040db827a22bc47b80db11fe0f144a9891710a606bc1b4897d177228a24bec1af0e02047c661849d1252132426f8523133d23fe09e88f7115e036c4be8bb9129604f447b8953127e245c42988ff07d203dc44981af06d20e441c78a4d170a35041698d910fba1dac28d852b184d25f6457895310a624fc46489170e06047c24e84c9146203dc44981af06d20e445c282d905a61dac0ba854f0e360c541b38349051a38b247fc13d11ee254c4ae85f3127e245c429892907ca137c6d5894b07b22aec07b8893035e0da41c8838f170a0b4c3b5852b030612f228ac5e31191068e2e286bf184904f609e85150345233e4ee84b88a2b03c407c8514837f3a5c25d413d83460d3c09e88cf14da23cc384882b03460d3c06d88ff07ce23b429484d5037e06b408b811b11ce373c53c48ff8e06371a09ec1a301b625f407b89ef09aa04f447f49ef93de14a43f38af9069e03e407887e706460c245a2834313c21b4458a49ef969e22224bec1a3069e036c381811f12fa27bc0788aea919f31bc47684d5119d29e661288f4839303c407c882e837f0d3c29484d5035a239c03b814b039206fc53c49fb84861c043068dc513f5371e0778dc69b9f01dc30d82f100da373a748c0771c130f1c30c84029b9f28344f34dc7869e047c4be89ef01ea0ec20d6c5f107b200c40d64cfd892612da672c88f1122383c441497d823e25f264cc1830971) (ReplayFast.packedGroup 6 0x1aaa5bcc327036a04c409b838f0722060c05e802316f1059e28e8dd11a92059a7d8c22316cd3b361b68ecc9f5f18545114fad8e1a144c3924b0f8342041c09846ab873e25dc34286af0d661d1c291845f0d562c3c2b14fab890613cc5924fa9979623120bdc1070262311c0bd896a9cc306947304fa78df61d0a7d2c2f307353e8e1cd839d05e623f27d0c4d109ba13244a34f11893e12a47884f9f954a26227cec36f1f372314738c88f1147178c07d88a2972723cc38b895d06da24dc487884b043a0ce44aa8ef5172538d66f8895a972739c4479463786c605ca19cc21d11561c1c36a847f0e4e19045c985b4843b087419c836f118a223c31b85e30daa11fc2da8217114703cc4094339864e087438387270c821b540fc847f0b6908761288955067208742ff8b60843b22ac4aa83390c8219244ad88c51b46223c7cc88a305fa178c38d87191c6a29fc01b821c9f330ce419346378c6e197c38d8e34940323cc0d38a009f2b197c32b8f3500263d4440944d389a611ac2af4f35943e319a788c6db09423cd41d94e2b834e3b2c1c8837906ee0c9c7158136955724dc487884b1556223c0d38ecb06f20ddc7938ae90722147c28b8e431a5e3c42555c90f14162aac793c4dd09ca251c50a892495570dd446e831502c2154c0948385015224dc4878ae91cfe190421d832703f23e544ad8d2d118a1f4c5a184fd0a0213fc5558d61128e2dfc2db8f2709713e56348843b0c8205842ca81f91f2a1fac40085211f2f105c3284f95921e21344258efd1156231430b8b2d08fe262a7c9c7091c0e3e466c38e488f27069c78b87929dd3106c6e88ee91f1f361c1934ee9982a0e3c774838c9f1b19242fc85a09ae71b9c2f883d91ae537360d980590aca03141314aeb8c0e1ba411683d915d63c6456d85c90a561b1c2c28583141e0cdc160810d1b99112e23b844a932320e42f1899094a3140436544a38152128c2628a510a8a036a252c6111afa2a7208cc4a50232132a6e6cabb13861df4230876100ae0fda03ecdcd00f93e2e36583bb1db3125c24a8cc51c063b62089c3370666060c0894ecd9c7e0f2c66783731eb9333e6968d490796270c6978ecc827304e40708cce99930f241e08cc89f13057c1ae4f8786d620aa7c2c3c71a6a16d27c1c42d003a004c00d83af076612b2661c2551985233e37788ce9f0319bc11585c89eff01747bec2dd04c13dee32f865717e53de63408dfe9eef148c6af476580b61d927bac3c7135216da7b9c5f51d7d3dc605d81bc9d673acc4594d73821633ec6b984bc9edf038c1b04f6d93aa34ea23fc71908fd3dae16e82d513853ab63858eac9ed31c5c1af8f230e853d9e38c86e09947328c2f1885a94171c243728ad90e6a0e3451b869514153d9629484bc9ec735544f94f618dfa0d0277dc7270e5210ec77d84189ebf396449a4ef98cd23be27aecd49071a0e3c0ce8d2e86c70d8c4bb4ebd87b23af425b4eb38bc63aca7adc29906bd3d663248e509eaf1f9c1934f558c222d0637c8b409ea7127c4b14f518cbe195c00d421b83f2086c1934e519ca21c9a10dc21b116600dc105882f01e61f9a10dc21b006e07e41938f51107203cc107882e843700dc0fc821b043a178c7a8cda310f93d3e15e8b1e9e9b139c6814f4b8e661ce415c864a9d6703ec079882e954708ec0a345378c2e3aca018c6fd0e861b640188348870706d42718561030e30d461f87810f6a1fd429b8aa307052a960da84e306da14745748c53057230fc6a4872b0e5234942b28c35086a1b043858187018a270c3c08a5d07521fd45524f49902617944074f47831a049a7a2c7150a213d0e2758d029e8306144824f198dd20f642f885c69c9b080c1314b8782f22e1a622c4370b4104b61c7812d120907d600c81f5138e0d9a5c7c36b16bb260c45848d589ce14fc24e89d90df6311465d8b8f16ba15bc0c683e50912393446a49f98dfa1c5c78c89f89e7f196435b4cb98cca2ae465c829b13f13a6e74d888895bf1b7c36d8ade9e7b1b7c24f8ed49c5b195c7164bc1842603ec1da8bc096a71c5c18a8b530cc93c9e07f8f269e4308447904b8f89ce2e3a763c61b04260f1c59b49858426196c30b8a09130a16dc1e9807a819b0334763827a9e0335847804b6584862d9274dce9b09793cee106827a887b0ea41d388f9087a243a79cc7d10e1a351a65dc4e71975361e1038d869e6f1bf411f83489e6b287c2da4c078c92301a799c2f105f2005400680170ff13cc635f84589e5f0adc1c64a83890e2a0a610c6fd18413cb64c188d89aa3260c46f46f78dee35425aec74d16b93cae3b58efd12f52d5e1af8b5719b13ca62f585c49e4f0d0c1a4826f06ad3c961ab83429e4718f4165868a9dab10b400d8ed49e43020c1564f119e2204da77bc1930a16153217fc48105fe3bda78dc1871931311e0bc8c46983b24ac78d4b278e261c540098b27183930863a687450e86150c61049c78a16271a78fc017052a02d278ec6fd171228ec4e34f1b920620fc4e14f1995c61d0a49ec64914cd0a26144893c9e2f39bc1c84de792f60b8c4168de69e2b36dc4614c2b8e1230aa789cc9d0b4908e611c81f686cb1c641b24f11817a25ea787c5ff18990f461e88bec9e1b178c4584ea39d461cca785c015001a218a617cc2b0faa30bc5a4498f8406263a4dcc333066a)) (q (ReplayFast.packedGroup 6 0x135a1f5c817002e121c785800d002a211442a83eb104e210226bc04d009226fa1f5c3c10dd61d7c6b2810b06160cdc15e8831007a14a47b2837d09ae157c25c81b30d82125465886670b8221342338c011c6e19ac1f58a3310a2182442448178ebe005c2438f0b001a00544228827102e2102425c74f0e89209e0268049098e26fc37d8a3113e5205e1e086eb002e003400a810b02f604cc09880bb0ab212e44b586c9092e0cdc15e8981004607845eb481386de20423afc3c1002e003400a875f177e03dc0fe88108ebf13441e0804d008e005c0068049002a121c7858bc309ca12744df84c7106e27dc37d852300de21543848c2510a227447d5881f155e2122371c9830781121e1e0830b002e003400a80f7160a2042225c5df10990f0e6c388488783209c0258049062a0d24413800d002a121c09480fd01560f04413875f0e0601240258b2b174e15440e986cd04421c040378b450696207c2f98841090e13743718855002e003400a8813106e205c428844b16221fe442483c31425205e3a98c588897209c024804b01562cac42a87090dc61c04037870310820f0424384dd0ebe2d141a5881f0be62e9c2a88813106e1b341108385007a005c00680150cda2e0c3fc86410896284a409c1d3106200f41ec805f07ee0fd422f84310aea1d4c3848851184a34847c08ef916651d7e3818841090e2d14380806f0dc601240258b2b10aa005c00a800d105e13740948831107600f41ab875f10221e4e1b48e2a8ebf137400b8015001a20bc2a9804d008e20c441d803d02c23e1c73f8ae908761d7c41b84f313a238244288ee910911d7e418883b0be20f6477687d30b063282243cb450092012c5958855106220ec01e8017001a005440b834d069e20bc40f8e4301ee20421e0c827168a1b8c024804b16560f0440b834d01b50f064138703108201240258b2b10aa005c0068015108a14a426a870100de1b8c3688315106220ec01e84870e1238047318d250ce620443fc8b431cb210b4256842f07820f341db883710923d2475e857d15ae0eec0ff8ed8890f04a441387031082005c0068015108a01240258b2b10aa2d14380806f0dc613ec1f48487002e0054006882f036a14a426a883110761c247008c2509ae158c22b86730a261d7c31ccd6f026d121e4138703108201240258b2b10aa14a426a870100de1b3400b800d002a0e141a5881f0be6121c4288d25102208843fc86391425121e4138703108201240258b2b10aa14a426a870100de1b8c418883b007a233c0d18a43090e042415e870f0e22296c5f881b30ac5121e026804b00923094399884d0cce1c042ef86dd06910ce6375804d00922aa442084e71722131c5bd8854843b0dbc585406780ce32ba037cf9d11ba3e3c4a7821d11e601bc0eb884d067e231210ec8c511460872182cd491a5a258210ec21d11890bc638b87430e8a0bc4571835f06ba0c744e342f180320c6c4e38360843b223c1c2806f1726337407c80f1102501be19c821d06ae09444798f8f129e24dc487884b00de256c735888f060a2554178874d12ba0dac77a832685e3212c487893710e20874479836b1cd6223c18289550f26251c24e8f8f129e139c037895b06720d4c1ab884d11aa257471584e51f4224941788483090e27f23c9c0a909ba26dc1918ecb05721b2478d8792860b01bc4ad821d11e60dac19c835306ae3a1c182406f918a39c47c7894f067208741ab88f306d60c8c3618a5912aa23144388aab12ba26140378b030e4e24dc487884b1d9635245008c4717b5087610e895b1f3a0ce45c788ab069623764c188dc843b3e3c4a78bd503a6223c10e81fd11b908767c7894f17aa0ce442688fd069622ac10e8a2511892f66181839e97ab3e3c7d4894e86730ce44558f9d17aa2f644798f9b10e2069c193839104b23c9c09b4bd99f1e253c19c88ab171e256c42687531f452f5619c8f9d1f3222aa5c7c937121e212c7ce8d2d118a228c4478d4912c30f2c5c287d0867324dc487884b1f3a0ce43488b8f12aa25847ac8649040e07fc39386bf0e1a1c2c6e885a10e5610dc4bf4b8f9c6a23cc7c7894f1f3a21c4555895d130a260c5a988dc80df3e3c4a7898507ce084c42684f30c320f1c70489f10b6e3e54037858d12022f524c2c6fb197628541f243399f1e253c7ce8e3511e621c44ad833912aa2aac4ae874d11aa0f9c7d58985171e0c5437e8e2f150232e219ccf9d1d0e3e7449b890f10960ce446288a3111e26a6323864f1ba20c8c193830d040e35244bf43399f3a1c9a182c8711f1e253c42683390c2e2aac4ae8c21060a26a45ec4e359c6a231417a839a9f4321c426e89470e063e3c4a781230a823e8271acf8f129e1d4c3a88f9d12ba38d44aa83390646231418588dd1f1e253c42682f50732289447e474980ee047c3a489e51cc93f0605d83f69f7f0d547dec31506bd3eee23782dd0d413ede3b58fb713850506732814113c93a4627b8e909f731c0c48a4fb79b0e308a5a6c981169a313a7dacd870fa13d2e6958f4b0d391d26278874886c705b41b14fb38e060d2c6694fa5873a3e944bb4f8f9b4e3e6a735c8a311892c5e37d8b169bb70d441cd4b999ba23e3c7034487890e029c30d86b51bb62a0a52fc34b06061d3c5cc86fd14be39947358eb09e7708ec79d4e8f81523a3a355c74f05fa) (q (ReplayFast.packedGroup 6 0x1ba380cd7900dd1bfe5c6806e8df3291c03746e3981201ba347ca0300dd1a2e689806e8d13360c0374687953201ba341cd7100dd1a06573806e8cfb25040374621964601ba30fcc9700dd18765be806e8c2716e44d34611962601ba307cacb00dd1836525806e8c172954037460993ee01ba124c24900dd0906120806e8ba7174c037423d847a01ba123c24700dd0f861f0806e8bbf1a0c03745db8d1201ba2ecc68700dd175e33e806e8b2316440374243848601ba2e6c5cd00dd175637c806e8ba31bfc037458f8c2201ba2c4c60d00dd1546309806e89af16e430f44878e0201ba225c60b00dd10fe307806e885b16e441943eb8b721a2a127c5b9049d0f9e2ef806e87cb176403743c38bae01ba1e0c5db00dd0d962ea806e86731a0403741f18ba201ba0b8c58f00dd04f62c4806e815b16e41f340ab8b721a3a051c5b90c3901362dc83e4809725cc03740478c1201ba01ec5b90c41005e2dc8704802b1c5c7d3400d801a0e141e08f871305003600b800d002a1b8c40983c10616011c415875f002e03dc78583390652074c00a800d0ff202443a8885506f60df45e5885102c2154c418883b00960e6417a881f0c06260401e81fb04020cb455880590145012e1e0830b008e20ac3af801701ee3c2c19c832903a6005400687f901221d4442a837b06fa05842a983950096139c420810b007b20ec01e81311ee204ca025c047105602b405583c10652074c00a8017001a1fe407b80910ea221543848bcb10a226040fc813d05261a3402581730566055c2168443088e15c47a68550809701340258171011a27cc2168a951cb2148c36e8c25089504f6154817106b902461cf839d05ea0d52024c25d017a097a023c48707820c2c09e8091002e3c2c26b884107d613a441b875f1ba612740068015108a20c441d803d03e237441908365008e012428c85130e3a0f0c69687d112fe079474740498ebe013400b800d009200542b08ae90a46202437d84ce878721441e086eb1ba220c441d803d0a32144c38e8b991092106454c86290c4e01bc36585f10efe17141178766808f37440258047106220ec01e8017001a00547d687270e5610fc385851910a21fe43e88e471b0e207c42482f91ccd0d966e88831107600f400b800d002a19047d687270e5610fc385851910a21fe43e8865b078507c60068015002e21146d3881109ae21041f584e9106e12741e086eb0ebe3e1c3fc81f10c823eb43cc8365087e214432e842d152a148c2b084570e421cf221fc04d0092343c29184cf0dfe1bec0378d2710a90d9641b8841093a005c0068015108a01340248655052621441548d0f0a46133c369817106c907c600b800d002a211478583c10dd61d7c26b884107d613a441b843f0a32144c39087230e7a07c43ccc83705a20bd417e8af715e2214239ec4e9106e0f04026804b106220ec01e8a950a4612fc2a2856310aa39642358ad91c02398c36e837d0cce270c2ef867300dd10fe2b08a970a46214454a82fd03e329fc1558293085904f658e83c08257017c5b940a387820ca440f8355150d02461e086eb0ebe005c78581f1130207e4095800d002a21140d48811036a20ac0d9819909ae21041f5804d106220ec024849d09d220dc04884cf0dfe1bec03788550be2028c1bd8d151156207a051c1b3078220c441d8e79137200a41fc83f50ab604f2048c4d710820fac274883707821bac3af80171e1607c44c081f90256040c0068015108a06a440881b5105606840d981990096011c25f80911cf2028c40f843f04fa0bd4411443f878239e40f08831107600f42f0843f1092337c4dc876d109a1f2c30883df14e2214221fc5e107820134025883110760bbc03789b900520fe430b846910a1028e1e08831107608045f2409187d6135c42084bf09d220dc24e83c1002e3c2c4c081f9020620ac0068015108a0cb404882b906f60b0440485450e2e1fe40518b8b0dba10fc424873d103e2bdc130473d809a012c0238831007a0bd4177839f055609f4037874f0c8217844288fad138910fe1e0898103f2013402580470b2a2abc40f82f5073e09f439e874f0bbe1872051c3c10dd626040fc8293085a02340b983590dc2028c42485fd155e207c17a8d8114fe3b2442840a38af6162470a806f0bc21712048c1f90156028c418883b007a00343b5888f1b0e28c42a788490956107c284817306c20d7404886dd054a16d20f8c00d002a005c4228f0b035220440da882b034206cc0cc84d710820f04375875f01560134418883b007a012419a8337057a1dec05087990f4621c441b849d03e2207c4518055130207e40f08cc3111e215445584cf0a4628c42a784fd02e602041048e010ce6270c23085190772193c21f48ab802e003400a86d30d9a0d7c72c87f905ea0a4c1cf842d1b021d52447c83b007a223a451c75f002e04cc785488f8e5a2c7a438c4d7108213a41f544d787821bac3af80171e160fac0068015108a20ec01e84af021613ec26b817b026206cc0da830b1aca3d3c19b482783663a5240bca410052168226bc3e90782042c2948cf71eca12e41bd837d0d921b0419b8cb10b82199c4268c011c6e2f3c309881e87d70f04375875f002e121c785800d002a211441d803d06160fac39684d71082042c0bd8d65066e04cc09882bd017606d458f44d78df6) (ReplayFast.packedGroup 6 0xb2c3574119977a21b407b811882870c5437e8954823302a41c28bbd10da036c08c8951118224bc483884311161d6c76688d9062a0d3c37e866517a63d8470b8c970486046c7588dff108a24b451f411982322304548865b042602a41c28bbd10da036c17c81430e02052421682aa82930d3c64b414391822a441098617166e196c17c8143051e0f4c42241438556230208cc8c11522084c30b865b1c422cdc1db80a9070a2ef443680db05f209ec4a3827d009e01ac03b81490286013465784cb02322b7c1d94caf924217c44a189671d492a465de886d129a2a441a78d4c952302a41c28bbd10da036c46082f9195e3164490825711b20c547b08a91166a088c5538942995f02a41c28bbd10da036c1b588c103f2082c1088845192e32866b488d8992f045c3324c598c3637624fdc5f70c920dac7ac8727040e07fc35f85a11ba227ec624c4370f792ef65de8b7d96fa2302606c2930cae0ac25decc0d11160db44218907125e30dc4a68bbd025209444608add07220e3c6a4851f0572060c697897b12a202f47638bb1026d2ef60948131177a28545d84c3786da0c8c36189a90e4d308609e8fae981f18544f8494f8b2208f44a74c09898a1d1c026833894eb186453a42c5858a092a33ec1d50cf92ff636c8e4497b7185c329858b1e0a39742d784a1041a00ea5ebc2c10cf52f5603b8aab041a085407889e6979716341da4ad186a22b424a3c047027a251a5e1c91d12620a7c0a9863680fb046c03e4bc1873607143e64bbf87c204625d6c3390e812ea62c783e495ab0dec3388ad51cf12e662c88487062e1b825c9cb5f08b12e4637e8dfe971f2b244808360971b222c5bec5e31de5012e12184871092012c1a2804f18212dee1a6839c96e71f6c7674b6f86a2276c5b2c11b13c52d1633685eb07b2348c4e84ac986362b225a0c4871c392cd61a788dc964700dc07e4a3f92ba25047904295873a0e6c0e2893084730c6c14a82388e930c6c1ca835f01ae3c7a150c2a10e9228fc4af8641003e03cc6ce8890947f28fc47ec36f11fa224258dc36f1aa12c5e2438ab91e0d2c4e24e85d10dc12c1e1b78726960707f4448474981f61d2251fc641146e257a3a4c89112be19046ce42a191ea0a843a88a3e801b00343a44141801a05021b1c00d06c52bf60068fa495ef003458b4a5f801a297a355c00d0d552b9e0068dce959f00347884637801a18da565c00d199100ee006803a956f00345e040cd801a033255ac00d1de12aae0068ee6953f0034771445b801a116a54ec00d1bad262e006898a953300345674a8d801a3992068c00d01a1002e006800a93b700344ed49c1801a27024cbc00d132d25de0068976950f003465f4a73801a33aa33ec00d0cf929c60068c36920300344804a55801a2ea2498c00d12610ebe00683ae876b00341da4427801a109a4f3c00d13cd10a60068428876700341d9491d801a247220ec00d0839292e0068bac867f003419f489d801a2272176c00d05d91f3600687cc91d7003447549cd801a273205ac00d0169290e00f88fd8bc6231a150c71705422e2c1ae86d306360c743a2801f0c1f03ec4e342a18e2e0a843a3874512ba1752150c00d11ea290c47e8b350a16064c62d844705422f144e3816d01ee183a150c00d11ea290c47e8193054213d42b4860f873a292c1cf42a189a223d447e852306b21c5c4a88ef70df6127400a895505960a843078ae285430034150839f033225dc4cf889091fb003438b89f306c21d0c18d8ae311fa0a944a886371b4e224247ec2a1051a23f2525c9db06a9291e28e872a948723d45cd88c705421c5c51288fd147f28fc4a848fd801a23f45944a3f918e1c5c66e8da7112239d407d801e946708f41f24a319e1a21ea509c041147d280e4658d7710f528062968c2d0ac127f627484c4937b003420e8427085226f42688f8293ef042c40d49bd937a27da4fdcdb71ba228ac394872b0642337c38681ff1cad26f600687e50f760e941d789bd10360dac7a68b79108926f60068709076a10743f287bb074a0ebc2138429076239fc1b58b6f0c8222047c18b79064e21140fc84f30b6a1fdc4078a591b32007c3fe89bd138927de404800d07660ed44ce830b1ab222024e8c66d1c4603fc4f149c58b1e121c12183c0937b17f42a980a90fca0e941ec8aa70afa0eec2e186770ce626f4765836b0e1239fc394864f1dda1f4a4dec0a90f760e9439884b70d92125c0f981ff06d60c82018cd290061269e55b84ca930b134425649738d0a1d1a2dcc95d06bd0b1e2dc82c692c316e4539495d8b723c8a037cf7900dd256e583806e92ab16e47b444a5894a01ba4a7cf5500dd251e5a0806e928316e4607443d8b7210f249bcb6500dd24962dc8e9a9233364c03746b98d7201ba487ced700dd116e22d806e91ff2ff403748f39cfa01ba46eca9d00dd233e70f806e918b371403748bd8b723392455c5b91c19228e4fd806e828b16e40a2488f91fe01ba443ca8d00dd21c6685806e90ab3794037406980d201ba428c9bd00dd213654f806e909335f403748419d1a01ba41dcd6700dd20de2dc8b1a8c6318c40374833989201ba418cddf00dd20ae6e5806e90472bf4037481f956a01ba22ec45d00dd204e2dc8dbe8f33221c037475f917a01ba281c50300dd1cf648c806e85df0bbc03747059b36)))) (q (q (ReplayFast.packedGroup 6 0xb444ba8b05110921b62e586bf08a61154434c0a90e65172e05485cb126617943df45cb8152172c49d85eb0f7d172e43488a108aa114405487bf0b9617c4111891b185621b406d88a710ce138c46c88e9127e219c06d845311df113c2b181990352227444248d989c630e2453c8a711830be445d48a780ee274c45d488b86062b42436cfab142a02b2434c0a90be61efa422c4e51905210e26c8d6a8f7f114422a85c28d4730d46c885191a8914d643f842b084222d42f189ef0caa34ec1d2452586d6138c0da8c35187e2de2258c065170d11e62b28561018a1492230c5e315322ad2218c4610a3215921f6cc471bc10c1625886ca84ab3ed420c417781e603ec20e41198e6a1ccc1bd8b3281b7046406d8cc31299036e06d830512a2230432d80470d1e095457b84ab1dc205da12ac8c1060a254406d865b0d0e085c564417791820c144a880db0cb61a1c10780470d1e00ec25081f9027a1b842438ca081b705dc4a183050232229c2f986e712a224bc483884301b623bc12a836b16fa222c5c28dfd05a608ac12e838d03f2080c160894d0b9217141ec857b181e248206dc8c1060a254408c88a7197e080c4a6865b03f2036c3a789530e120bf41c285f30dce24bc4838843147e222c1b78b85121a2ba43d988010876194431386290b8a1ccc39a822b045a36ba12ac3050232229c483884311de0dac1c88e4904a6080c1008323036f0dac2f986e70d861b1c5158ba50e4e1714400843b0c4e19420bbc843120e24bc08c88a704aa248402681b71b5621b402f847902ee08ac2188a7e82ef04644538255124201340db8dab10da017c2f9825f08f20ca42578907040207ec53b813702ee284c57b8dd085ef03043d58c6305c9026e09a8a13013602545c3838f05c906de12a89210232229c2f986e711b208b473c830b066e060c0db886d1762017c0958f73020608040fd82b919262f720dbc2f7036e253217bc119114e236412a892104060fb44f4425599920c144a888c10c2a0f1c69c8cbe81b704644538cc901b6250c17b822d11b2095450a8479809a36ac5d842558232229c17b847904aa32fa23cc119114e036c17b822b128611e46818cc901b6046445382f7045608b423c894311b21c0c1e3804d1b5626fc608886c88f3250c08c88a7118224bc483884309d621b45c6843186de2e1462e8137026605dc3b542f78232229c06d8943086213a449084eb10da017c66485f30dce097c0fc8f7305a2230418289510cb60bdc08c88a701b6250c21884e9124213ac436805f199217cc12f81f911820c144a8865b0af612ac2da42f785ee1712218c119114e332406d85f308f20f5c373894311820c144a8865b0a6a2484218886d1762017c7b9825f05a207e435183b707f2117c35986670b8a1afc608849d149626fc29186fb0e66254a351cb7f1c2114d630a83c71f5e100c03c802d139911e666486e711820c144a8865b08f224847d7857b0b8d11e608c88a707d210c4436805f11820c144a88cc90cb62ec42e48f7307ee199c1688868886333240dbc0f901e22114460820f060a254432d8c6715920a3c0d2c47f06bd036e664859511821bcc23c892107b2069406d81f9042e083c42281b716be3c620dbc119114e17cc182892f120e088c11688d9022e06dc595888b12a60dbc3848d491df5036e66484af0232229c2f9847912420f644b3843101b60edc1f9873b0a69036e08c88a7086208b446c8223034a1bcc66484af0be611e449083d912ce230418289510cb62cdc2da80db0af6170c17bc6670d660bdc15945358232229c11688d90456088c0d28cc9095e1bcc2f9847912420f644b388c1060a254432d892f1086117c29a86670d5a036c35945358de60f642e18cfb0d8a35ac0c28f030ede103421a84330ff62cf429a40db860a254446082fd0d4600c406d4431834a1bcc66484af0232229c2f9847912420f644b388c1060a254432d8f190b9215ec36286670b6a35ac1db852307e6117c35982fd0e8e036a0d2ccc9095e046445385f308f224841ec896711820c144a8865b0b2a24bc421886d00be0fdc1fa8431076e29840fc802918ce0efc3df8ef30fb604dc44581a508e9298622f805f07b217cc757825f05a20adc06286b31e06199c0848cfa88f3230418289510cb618541e38faf166e292436a858d03f2085c53082fd0d6e11e45c78c3294c3392447743ed94c20fb45ff4cc9929a0464661c8a7040632fe57b83269973006400880fc95ef2bdc4604caf8406368a5dec6491e621c92182c8c1060a2bde1b78b8c95bf0c2c10180a91b722fdc3b082dd189e31aa542c2031ca10c1608c88a7125e241c4218b7d060a222a53fcb7d1115247648e82a8947f23041598a7f01162b2451f4a83873a0704498839a947f23042f1808b1ebe211217bc0c9147d0ba617b82e901692796546823f150a2792420ca831d6e2102548cde315ed28fe222848c943b190451b4119823223bc4608b7d147e2a4418a834b143a27d40ee80b51bf61b3451249f5831a062c4fa4a1d823223bc460834b05ea0e6c18a88dd16862df405380c715be254c3a78a1d147a0fac0738f1c95bf2df4445836f1182046447782f5146e190469a82b2952323645be81fd111528fe5be888b06de046447788c105ea0e641a58f2c925b17441f08d0c8293084c32d86170556) (ReplayFast.packedGroup 6 0x1a43c2481f80d230120dec06903791f960348c6a8faf01a460a47d580d2313a3e9c0691385106603484188fa301a43e9476980d21da23cec0690fa91e0603487d68edf01a43b7477d80d21e023bdc0690ef9028603480a08ee301a43bd476b80d22f92397c0690fa1172e034876a8b0f01a4472450f80d22432286c0691641141e0348ab2898701a4558445580d22972229c0690ee1114623e8578889f003c00c82188823090c428440f8c02227a204c6cd0db237ea1e4c16101f904764b98b7a813f141c2c3409d8a1a143c3704099838e02d2039c48503b2036a034c0a900d2172c2c8811d10ce03e407887e480d301a44998073106224ea039c4110132027c04e8409081e1e7403984d5183a137c48d85cb087e1bfc6158339127d01ce03983b700d224cc3ce8453089e0f2445085ff1a6e263c391855e8793172c261891b07921e742298455089e38042af893f0a3a253c44280f30fc901ce228893b00e62a62228c069106224ca039c11d10ce13dc3ce8411081e102404f809d0132114426a8c1d093a172c0394451823a219c228886c823b01a44998831127630ac49f879d11b223a422984e311dd01ce21f88450dfe0f8430482cd0806047403944518f3a1474483406988a611540348e01127d01a6261891b078e172c305844b027a1e74208840f0812027c04e809908a213542718c1d10ce211437f881f00d21cba228c4c31236172c30581f9027a114c2288a151256260425b88d309263562436cc7d0f3b1e74453893f0e9a2cb2418c455089e24823cec92f12661e7456484c30b9622ec48d893b090620c445088c10c2221b2418c4c31236120c2e58ac9040630ac49f85430c2220c43e682ed0c8220e472849cf890613cc29c83e10d122b2c1fe492f965a1e7454c84f3078e18545248b37125e273c5764b378a0e12b2564c411081e102404f809d01321b943748ac9127d1e7654c8b2d0f3a120c2b74af788fa15ba3cecb2d08a6114422784d109ce13d4279892b10ce246c1f186e915ee24cc2fe879d097a30ac1fb810b127e017c469893711411e762fe879c95ef2bdc374868110d92cb649d88bb8822103c204809f013a026426185cb12362cb463c86030bee2284639860b042622ea596c4c31236172c208840f0812027c04e80990c8219246398a23889604f451149218c922482594c3e113f92c162b980d30add2bde2f8879d8de6114c228879c95a3120c35b4ac98a7e307254cc4c3123529fe20284030882004a530c0b50f9a177c35a4a3f98f23d2a4f2c36d1eb9046637881188097163c02549b98dea26e20d6c6ed0359274e3768b44924b136c6b94837906e24920c0c179030117d63798842825717d409541f3808607ca20fc41f1e0105f6378817c92ef0d444f2497589ee2f524b9c34d1781259e2798d5692b71bcc6b549538bde3e024a8c6051efd1bbe3778f648ecb13843b2488b8c36222a4a6c4f1177d00361a6800c92870d2c1ce475b8e9e25ca3aac6171659154e2a987548eb3154c3ac41dd8aa6077227dc55309f515de2a9875a891b154c24644918aa61242245c5530915153e2a9854e8a9b154c2a640db8aee036a2b8c57101b515d62ba80da8ae715cc06d456f8ade036a2bcc57901b507660ec80da8387070c06d41c7838e036a29cc53901b5075e0eb80da8ad315a406d44e789ce036a277c4ef01b513b627680da89f313e406d45678ace036a244c48901b515b62b680da890b121406d44838906036a2a0c54101b515ae2b580da8a87150c06d453d8a7a036a29dc53b01b514fe29f80da88fb11f406d447788ee036a3a6c74d01b507360e680da83a3074406d47538ea6036a27ac4f501b51d463a880da83a7074c06d44f389e6036a44ec89d03a61d3c4bb89730e2e378c36983610d0a005477b492f803a006c00987e4924317dc34d48458ba20f841e044c38986180442288a10b9631e432088bb11aa192449948d58426256a261c4c301b6211445083e90b9624ec2c788a7127e1d3446a83e30df123563a688d4914f02a461544c3815230ac26f8451089e229c1db84c3191e24ea453c8451142172c4538933104622ea453c455089e17f4261893b0c921a6a261c93f09be211445088a70b960ce4229845101521b2418584b711a624ac12189371712130c59548a789be30d40cc8453089e157c49f8163110a227447488d91242219a422c451089e181c3df8867108a0fcc05483b7125e229c06d492f8152114c2288f43125612dc364892188a6113c2af8c3502c6241e07b8884914f114c22884f51e9a24ac67e84ac908b02a422784510f7e219c30383e909a2137c26c80db108a21b6615893e908b172c495849d0ba2211449d8c3b05a20b6c47481d71651211629f874d18111efe30388448f3b12dc36287be82c7058c19145cb88a6114422780a90b961b1c362857d0b0a229c06d886d123617c442184df12560fcc1fb8025076e10241df8d030f8613ac3ce8867064a017c104486d90da24fc2e5857d126615ec22a8451089e02a41e38921127617ac2e4869b0c8233a42da88a1045a22ec4698217041e1f942508d58914f172c2bd857d1266229c49d8907124322ec32d8fae920f172c436893f0d8a114c054804d1236210c49586fb1975229e2e586c7114e267447448a78bd621b449f85cb0d8e115422787510d3e)) (q (ReplayFast.packedGroup 6 0xdd41be837b061629e463d832b02522d3c22b85190a26096c0cc856309660ccc0e5887911220bcc028887712420812179c4d5169e29a4195825b0666072c3758529061629e40948e0106ea0df41bd832918f6115c28c851310f22a3414681990ac612cc44882f30cce12bc30e80ad106e1bbc4418e9111190cce5348375169e16ea12dc30b06562d3c53483750646096c4c8887c84b715844c042058dd613542948e010cce2d3c195812906520c2c63d8a7914d2014443b820511060ccc6b78cb5087e0f9412d456189aa29a41be837b0dd60c2c53c832918f62d3c2948375065604a422b851306461c8c39687cf103e158443c805110ee2486484888306661d7a40fc72d0aa60e7c16887d9103e180c43b8bc311291f664488bc3118d1f3e1a883dd0aa60e72259c52908de12cc3258cb08ac303dc195445780ae06e42b043dd86a21ea2102c37b06fa0dd4294820503722b6c22b83dc865713545a786eb0a523804194830b18f629e453489810b82042c19581e1157d17066518856865714a425c8497104e0cac09987d500aa1d822ddceb310f90cae294810b104e12f4102c52906560dec1be8c0103ce16ec2e0820480a3014443b47a986060e62377c6eb09aa14a4534832b03ce1794102832d0b8212f21eec5290ee21dbc69587d30fb21f2c339847307ba158c377810b03711c467568b3d00ae192432787e0866729a429484d50dd60cca317c4f712c516f6019817281cb03947b7451b842a29d202bc0570ac10f96111832d19ea0f92269c13d0b6112ce3358d2b17e2115c2af851b0371119e3138678878b14a426a8cb51d3d0cde3b88c6c866708b42f981e7040a0cae364832b09710816102833683cf14a436281e7096d081625983c483cf1afc2de8cb0821f199c5aa40578186157a028c52909aa1bac40c887f0c0e270c02b8a1112d61ce451787110e1e043c0868333057e089449084670abe0fe421b864b127e1f3c014805080af12bc1f483e309aa206443f89c30c0e14a4375837506fa0dec02b84b90d921b0424b8495066e32c411182251242199c1f281e708d632d426983f904c610dc014876d0f86080c1df41e790fe248440c877104521ea40f384691b6234ac21b83f883cf2244172804704c60814446405786ea21f41bd837d09aa206443f89c30c0e14a4085810d06560cb442b8be103721dc405085cb1a1e115c3d4880b0c9632c465e86790d8a18bc64a80570ec6391c0f34cbd94220df465886e50a52398c40c83e9095e0f8c26c8129070a210c25b84b9065a32f443b860717c206e43b885630f520fbc64a4be18a5232d45f04cbd9122199c1a883030b1e0f941208a8d073120de29484d9095e0fa42fa88370d821b14508832d1e3132ee3a981d7074132d629481ee99430b6465a4c9d86960c0c647c75307352bae0988aeb02652f9e3b48be69907394432383211b1634140344c7d8696090c5a04c7981762142639c36f181b23241b18892923b08044c0483d863a0d840ac80b48c6f0a4c32b858b181a0aac2da82fb11f50d8e2f18363084210ac4f788090526022c01b891c86c72f0c1b1883d1c4a1c6c0ab8637011631ae52a8360907b178c046817302aa054c4048037107a00b4159828d0886035c05a4bf5840a2fd2631c0591ef9313e61b836f122e214c4d44c3b9b4630e632786470c920dbc6a48dd104a930de1b78e88986b08846a78d54986718644f84c2b8e1630543934c1d922e149260ac6290c4e302257dc667181127063818afb1381101e30d8483080d03d6014832681df03d407788089823339c6a085cb05a60dc41c648a3862e0c64404405185ba0144131445d88ba045c4514c098be233ca276c52308be15ba039c4ed00e530162d886af059a2b925a5c53b169502660e3854101b501ce241853f00e61d6c04c80da945b186c5164bff89b214a40d64be587c60d925eec45f1a0d2f5629f84c497830ce441d4bbf845a17cc08589a297631b9456c4bad85da1aca5c7c1c703b202d2096c37502592e36241840496fb029c2464b7b83a60e7a568c61b15a12de637d853f0e8901d603a827c8823121c2084b5f8876189c20c4503827a175c72e8a490ca61c6431f8503089e07ac01d407d814a01f2530c50b0a9d285e3a981d9038e29824fece5d142d273e24e85d107c227f421f89ce8f931f243fa4b4d83b20c1c1cf4b4b8baa2eb2594c5d1093a2ca25a2c3bd166f1f043974b2d8e9a0bb42a1874696430f642348d1d097612f402a84970a562c7e3b185ca95db199c1b24aeb817606f2034c0691e710956034825485ef01a417b4adf80d22b7a4fdc06913f52b260348c36935301a44d44ab380d23caa3c9c0690f252ac60348ecc82cf01a40b34a9980d22d3252ec0691f25296e0348fb693cb01a45bc49c380d22baa4dcc0691db1190e034864292ff01a47b5497b80d23e2a4bcc0691df525ce0348cce929f01a44f2493f80d225fa49dc0691bcd24ce0348f12925f01a44dc492b80d234c2490c0691b8d246e0348c628f2b01a43ca490d80d225ea483c069169523be0348e528c9701a432548e980d2390a472c069193923660348a5a837301a40dc48d380d237f2460c06912f122ee0348e06914f01a46d948a180d2380a442c0691a8d08a6034822890db01a469e486780d23312428c069163d20c60348cbc8f0b) (q (ReplayFast.packedGroup 6 0x1c450380f10ff101b644a8315166a2b6c44a8265117201dc13384af069e22cc19488210bca02b441b88c909ee01b413f861b118e2e5c336824d03f207fc13c82d107220e3471c80c306ee33bc3eb424d8642362c533830d061e03d4126427f84fe100c0fc8d8880db03c413384af015a088c11d8b970ff2231c30d806c906f22541a786fd192e2a0441b4adb95b622ca132c8b304ca2b6e07b8d7e84cb02a444a82670bfa0ca445a83230d8e0c3418783bb15b62a9c1328c0895b72254557c31516692aae1c58a8e953b0ae402f82d9170e1152377c5510ddd2a1e3a686828bf70f8430485fb135529d60b88f668bf706542a745a99b7217ec30284590b52312c3de86c719bd29be3848df68c0b19243028db9189634dc6118fad1141297e63181bc9487136c1ec8eed0976256c3ce81091ab928461a6885a89370374085849a93bf37e433249a98ea22e3c1d0499187320e6c2a98b8e92ef0484490c4e7137d22f63548dee8f1f0c547b18e1c843f0d2c4f183a11e8e07640c6800f0032087c13c8a9d00f518760c88510892305c431f4409813a1442138c61b04e1100617c8c58859f0edc749414b84ce052c0a042738f4a1e02138c07709f22e32133c40104cd075638b831506be0d844e381d484db02b412142679d4209b20dfc6e707b213640df4265857e07ca0a0c0f1028107564ae8b88828303e43fb8bd3117104fe1a785e10bd617c42f28927124604fc50488b8827f01ac09f80f10fed04fe1a7823b1e762d94799400d82820034138834f04ce04fc1cc40a3859e2a32006c00d0282028c1328b6e8147277c546861c801b31f40a0834f04e6028c006861b015a03e427b80f108120ffc3c7849103aa1872248c491083a2af4540478f98fa003405684f707fe0d3c0788477157a2a0421484271f051026078814104e600ec54381eb0c3a0754204835e814731f40a080f1117a1e3c490880914be028c10987f8924331f40a0820b041a028c52f88c88f1f22f40788c7d009a36ac3c781411242206c10588be924303c463e814104d209cc1a784d9124225dc65d89d1003d25de0a0827318fa0d3c1068cbb0145248663e834f17fd22f601b81408f1f050401b80f10fee082c45c426782820d3c13389e2860322f4449426d81e203e440d414b89b20f642f886e7193d05060a08301047e2a341a7878f029609b41cc478f860208fc546834f0236276c1cc4301869e2dbc3c7414189ea248463e834f09ee05041808b6f1d6208ec07c89768283050430e4977809a36ac078881b0fee2ffc4044921869e1e3c18b8319124100e601c8a8692430bd441bc0f90ff11e3e4bb83988c3b0d3c1cc4069988e1152013c36b1d0e213c489836b004e01a44ab816711761ca439387c10a3218743c7859d1c911e3e6c68d8a8c3b03d41de41678e5217f428c87270c8e320c6c6888480d30dac193878f03f201a4456836b02ce249c30c8f7482cf07e40b38891004e137c30e836b004e244c42789e48f1f1b0c4ce416780d222b4013836b109e3e7c0d788731556249c26f83911312059c0c3899e80d30dac191802700d2249c1b584df1226213c3618ac713ca224430ec0f710e501a6128861d004e0dac489884f12ae2ce44908e510872191c19080f5174a01a230ec25711be009c1b58913109e28544a484d51a8218745db88908c3b09441b583851226213c07b887306ae263477e87d716a6257a129c4e7093a1bec5ea4027804e224407d81e381e6290a0dbc6411d11009e30e887306d6244c42781a7036e22b401389691ba20c9c19188df03c60c24361890f0e4e03fc4d4812f00461d72013c84f122618744398ac912ae06dc456836b064e07e401385f1124e05462798c330db6258a013c36b06461b1c361832703c637444b4884f12262b240d380a907221c9c56e875d1b1e3b2c6a48b5f0046009c2e2812f02ca08cc0c1879f0f1e05420dbc61d10e6069c1b58913109e094441b859513220c8c1c883270402094c0db49918c3a21cc0d3825704a220dc1b58913109e0c9c0fc860b124e29dc27283911a12060c3c982d905a6115230ec36b1226213c30e8991142222b463f825711be231c07b889111d22e146a4895f0a1e1bf4537813d14ea0f341e98a87164e1b8425083b3153e083c123880494eb0dac489884f170a143c320883d907a16d2537c0a9124e244c0268dab1292136460a83d90e5e28be21c843507e528464c8861d06d603e4078801f01ee22446a88595124e0dac0548913069e0c5c11d8a6f12920f8c4678add133a17c41ec85170d8625e24c8c913109e255c3e7896b81ee224230ec0f70c3924864ab88ad1432263a22ec07708023a44056845c8c3b2244489884f118e18743e7895704262aaa3e7c7cf1b45187644884f5106e3d4c1e3883d1e6a187241ec20f0c3920de4568caf12ad207e25083b2890b121405a47cf987230da377c591047a211230ec0f11dbd158627984830af112ce194805109661d4c7418afc8967074c1e8420580a2206410288570216137466b890508af0df41bd8aea87a31d4c5ec433381e22042102c051040a21dc57c81d717a221e2102c20505e72abc446429d86ea282a12dc2fb12620bac36986cd13e633741af883d02b60a74149881107a22dfa102c05109ea21e407c80f110223b8466e40518dd60ca426a852914d2) (ReplayFast.packedGroup 6 0x192469b8bbd106610dc1638750885710ac18a86fd093a2e6c31e89eb0e961d442a6819306c1034638b806d0dfa018c0688473098324546d3887888e7018c03688c7062a034421784210dfa22541108b9b19b20d041a4834d142203fc55c82c7142a0bc653b88b8858f225441088c315e619242d440d1885e108437e80630ea21d142a188c7116a2084178889501a20fc443c40d1862a1d444f58b7904422dec16380d117360d3458b43f186de35245c28d2d0e5d0bc637e834b1c2e09964ed89a880df31f444a406d80da01ba08bc74f0e7e150c3e686b281371f341cf406f80c607d45f7806f11861c5c37e80630e9e1d1429186830cb2026c7d78d591172124c24e85f5117d026e031889d10f21d3c4f586670dfa378c054857b013501be031874f0dfa045c03741f58e9e1c4c65b41178e2e018c054857d0e9e1bf46f189eb0cce227443c809b9b4e1d3c3418b79171e158445f8c09117101b637e80630e9e1c543a2850b093e1bf43a78745062a22746ac81f513f1018e03188c71072026c461826510b601b445c86151a6a2b9a036c11700c6231c41c809b1186099442d806d116a0fa4303872914561cac385870d0642190420c81f90d0e01346d588bf09b20f64517414b883e2fba08bc06d00c6231c45988b51042052c0b0851d11d2232437e8116829709940a5885a84cb22cc03188c7107201b4128812906ae02a419488b5104209946488efd0fba1f5c46482f10e9a138c0da8c531b220b4c54e8ab30a3211cc6cb42f1862a3d8411186fd04a201bc5c888130be6199c2e289df0af612746ac4265916a20841c7838d1dfa0b4c17b4063907222cc0368c510c0622d44108a4d1b8205e4031826104c60af41008265192221b2132c06d1166314430180631b82098415e8a4d02f222d4410885b04ca2e142e54265949a06ac0a5c0f710f1018e459806d1b82293445a88210176018c5c287d680c701b44598a4d017637040bc8c510c060ca445a882108aa0af4160825d188607ec0318dd118aa017c3b08b7280c722cc0368c510c06370452680bb02f20ca44108455057a09740fd8c43116a052c03187731ba21d820a5c06d116602a462886031b82293405d81790652208422a82bd04ba07ec160869f188622d404d88c911860fc41f785c91ba21d843c38111027a1c5c18a8d591626124c25d88be813701b41018839064d01b6410814b11860bc445c85fd107236dc6e8806d14b23d6432486bf0e1a07fc45085a080db0ca4459806d10b6052c461826505e222e441c809b11921c5c37e88b5104202a46e88f91100e36dc2fe8895118e184433d8b2b09821e2c49b83391cf60f8a3c5c57d0b8a363c15e838c8cf7088c5ca82428c23100c33d409b916a20840548dd11f22201c3f587ab1b6e1f3c3848df1146e2ba452e864f0a4213fc28087331cc62b6433c891b0fae15f44ad83911ba602f4365830d0135183e07d87f88a4b139c68142f187d2052c461806d10b622544598329116a20841b589fb118e186c6e88f9105e2121c12184c10a4a0e3462983771192177638b8a868a4b22d416882b9131a282c24188c90e9a1842260c7ab04ca01b442d83151166208448d839105c602f46ee834885e302a41b58dd11f22201c6db83e913f617942be824d040e07fc3b0879f05e217143338403123619ec1c88a3714ba0b4432084830d61100e16082bb07190bc611982bd1e5d0996036885b09ca052c46188b3065222d4410826513f6231a132c4e51172137445f84e3116622d441089cf04ca0edc14dc57d0bca139426e80a906d627a410381ff1ba21d843e2879f04ff0f6c106c5c3041a171a132c4dd117e12744c2420d857e08ca0a5c06d10b6052c26e84e5117e285445c414b9166052c10688950c2e0c5473f864104fe099436a847f0b5d09fe30b86d1093e38ec5ed8d6084cb0c54036814b104222d4459885b0f2621e41068e7f0c82225430b80fb04ca38840fc8e4884cb1b842c680f30ff1085624e870309ce1b842c68ab4841b052c036885b118e22cc44a88b5104220e43848e7f0c8219341068e490b1207e4269420d8e4e37cc322837906ee25cc6128ae909fe14943e8414b80da216c18a88951166232437e8717029608341328215137a12842ee829a84cb232438b86fd062a09942ee827f05370d7c66c8b2b01ce0d8213fc14b112a232438b806d10561bf418a85dd041a1fe42dc8b8904fe0a6c307836684ff02bc79b812709821aa2132c89500da23240a5820d062a02a436d84930942127461987f9117e22e44d683e307a6233c2da83d90bea148c25d8b8901fe3cdc4a0420d80321634106823b198235646198239165612741f18127119e06541f58b888297232444a8617029616341068d59093e27f20a5c06d10b622cc46486fd029626f438b831504ca1d346ff8ae306bd0996459806d10b63e7c0798878829703ec43c8da7022f1d34178406d80da230c44a811708ba22e208bc14b112a045c11d822300da230c55782671e3215ec0788a530ff1052e08b8223112a01b44618aaf04ce0d3c30c86171172052c46384d901fe19944e988c8822f225403688c3155e099c1a783151ec2232408b86190c2e22e446384d913a1045e03688c3112a0d3c3c586cf14a609944f1811b022e02d43fc820d0471099644a834f00da230c3c586cf14a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eea306c06305e2216c6b085fb11921c24308849f07a60f341f486910cc6183400b8c250a462eec71e89bb10f2292c27381a90a3a2a5a306c5d1117e018c458810b173a1fe43068a77112919ee4dd8a4a8c230f4c24f8a5508fe1b842c68b9d0ff117ee24f83d3076e0bc442d84350e2a12ac2fd86110c7b29543704611893e018c45882f110b610d41f486eb027a163402687f91a1a129c45f85230216357a2fdc06311621bac45a88210baa1bec2f888bf02160f646a9822f046205ec25d81330e76125c02a8b1e8b5719042d685ab15da1a6a2fac5d506c9179e4c184b380c622c41b781e9107221e425988c88aab018c5ae4503945e1062260c06311620c2c4ce88b2889f0ce43a5443589ca0f1642d82f180c622c407b81fd10f107a61b781e910f1087e3a683390b1e1d1c37c853f07c5086638581eb8e1a1cba093c69d024e1a6a0f4c89d1071052e37585f31361047623e8bee81a31f543f2406f8c0e3102036c753073a0e6c0e387cc80c70344463806d1192018c054838500de047400689d5069612940a588b90be207a445f83d9089e2ffc2f385950ea6088c10f41e980c60d2c3818c8f0982018a0a5c063070a2754463834b094a003442d86410152186c0f48da710f2052c7dc88be83d31d4c568414b89ba19043848cb10a52199c31386770d62117c2af85630876144c0d98c2d18e90476037864100da232438480d1118e018c05488b5104222540a581e911862bcc3278647195e21e45d381eb090e047445c824d03da1c8c10c88bf196213541e28ca514021f8210cc49d09d217ea08ec6470c9e1c2403180a9070a0ca445a8821023a059c391821909be22fc5008d4310b6017c7578dcd04be0adc5fd88d915b1086638484d9196229a41e28ca51402236208ec0630ea62dec08e82d11d5e216a0f5c0a900da034446388c900de07a45798315104222544618caf10f2191c320814b0e1215f44f481eb11720bc41dd88bf154e089c4bd89b9061e210c29788a083d715f403186470c9e231c320814b00da232438480a9116a20841f4824d0e4607b40f588bf1a86216c2718dcd14021f8433b878483d713540f541ed8ea6074c2b041eb8e1232c42948a010cee1c420f4c8c70c82225418a81e903d618541e38faf0b6e07b4676821883d71654463864102961c2405488b5104222e4026844f117e12743818dab10b6139402f81eb086a106432884fd10020bc478281f90402391c6b08ba509322fa42da4435887210d41fc41eb8e0602a4314862703d61712227c8b509b20f6460a8a2f083214bc77542f180c6350c381885b00be097c0f5c223165e0d220f4c13d1842011c34385af089e116c1f1847f1625052e30385ff0be622e461088c280df01b406881e911921c240378b0710f101be03788c3062a231c72c8611112a17cc0a5406f80c617fc2f2806e83d301b4464870901a2231c0548821146e0dbc43c8725062a396417885030ce607a436786cd0e063ef466d88bf03d6230c520857d040e07fc18f85a10d9610dc43341eb8c1e0a640f58d6117de19642da41e9862a39640318915112a304c46181e90442336c4558145069a2ae424e85f48a071c2439280a9146e0c541b788791cb2231c39985030c22225431e855503d31b5438c847f17de03dc32c885b03d216d22aac895062a018c11088ab028a0d3407f885b1572285410a88b90aaa1564725463d8e12018c3668703144e22fc3e68cb10ea62dea308c8c700c60d2c48a87a902da27ca281c31500c602a41c288c314822bcc4ea834b122a19ec3668c3485e3018c4638c7d05e2052e023813d0a06052a178c8c315e62d82068c06d1192018c05480d1118617dc32482f118fa22545798b928b53188c5f242f18e12018c1c28329104237cc3368c25030e0d9a068c06d119202a40318709070a0ca445a882105e20c5406884870e0637cc3368c25117e061c658852f06ce193432287810f3a1ee43ed837f012e0af415c85c907b23b3a1b3cb830d3a1a6c15c8127818a2302068c2f1015223240688691024e19b41b3822316ae17242e2857b0dc2127445f83d911720f1c674881306bd0d9e33682f100c603441c28329116a20841a0834906960d3444a83670c9a0fc443c85a9093a04842fac2c70c1d16a655c822086cf1c240548b82824f018c09e86e11626124c25088bf0b520d2c1a6889510b613742fa834901fe2ae409388f3015e1a3431e83668beb128409e8223048e2d5c3fc83d30b6a38ec0fc844b04be017c45c45a9827a1b842508341048e1fe41e98b57006e16d2178c0630c0617ac44a848704860d2c4268340858f0c5c70d40d181a2225445a88210e361c645f7842f07e221e407b885b104222d406888950e361c645f7842f07e221e430180a9058e230c579864916c10b1e38d871917de180c38386d500c60e141948821079a03cc07d87f903d216d42d98641170619b4225868b165e22e20f4c0f301f61fe4094871b0e322fbc36686d903d607a44888349024e03fc53d82f081a31b3436c806301520d2c46e83410bd619b4111891510f20dbc754406d80da1c5c37e806306962a0400689150cca21e46d3875116f22ae44fc406d81a201b446388b5104222541638bef174e21e4239c36f08570f2c1f842c780da1c5c18a86fd00c610ac5d58af31186231c44a86031622) (ReplayFast.packedGroup 6 0x943a485548f331654273849d116e30943818abd0a46332c5258441027215c23c5cb43002d1dde73180570ef5089e2c282271b5909962a182648deb08b437a89b113461614261477387b238c43798d53021608bc1188b208e931924578471185fa005a276c7090d3613b439942ff85fe005a35ec0571cc61f82306c7c70b950bd617a80168aab0e9c59b83be8983016c1fb80c3026912ce27389aa886b22946d58858878b139c4354299913623341338860847318343ce41e983d21592112c52719f107a627f856282f70b0475540d5857a08ca030c20d00c21ddc3d1408794e6005a031c0d50919005e00b808702f60a6445c80f710b6155446180630472231c0f488c8802f05ec14c88b9078a005a031c2991172021c2348601086a018c458817b098222cc07b885b1042230c112864909662bc434d82bb161e04dc02d88c0810f05ec14c88b9010e0f1607d871902f6336c3fc871906363d6a14cc3c5053222fc26a8063116201442aa84c110420dbc43c80f710b6359408585fb957e0af422bcb0f026231e409943c5853222fc22b84dd0789115e03188b10bf6232414c88bf0aaa1304410836f10f203dc42d8d650216115a2fdc4f30aaa130445980630ea21214057836f10f203dc0e98b7b073a276c1aa429982f617ec72c80fb0d7a2fbc38c8cdb06be0a643fc456b8c0619b4116856a8df334ac51f85570d3505f60d0837d02f91a2e24e892c8a9b142c0c9c1930a9912165c785730af2150c242468182163902331c6c5137103463b080d08c5b1c2451b86470c9e0c845748d8d0b322944397462b8c9217dc69f461189061d3429f856e8c1f13cc7a944c1870a1302306c62d0c5518164b6823106e2283a144c30b157e39e40c1877b0b961e9c3b08d87051106264ee8ed082fb041c0be852d031117ee18d831d0c1d036e24180da844b0944579806301ee216c1aa8eaf044a0b440e983988b0317643a5456b8346148c4f644bf83262982259c1b5116606a443c81a1036617f42ca8821047208944648251113a231c233c64908d22bc41adc69b0576230211cc821116a018c4588595044a0944259830b09be1bac66f85fd00a21c240b382f11d5a1c9450086490c9e231c4cd80570abe398c56c8e010ede1dec1ad880d0ec208e4233822f157d0bc6289872305e112ce18584df0dd600141898103161e267409889050eca0af43b780a110a21e8c38482350afa1b2c24c84930a3215643e986731c01124e75687250c9e1e021adc30b19be016c54c42f18e122cf428c88e50d96168c5ad8782847310d411c427791ca229a11cc0631162040c1858cdf0dd622d44108323130204dc0f481ff1b0e156c46484c30432398a112c8c300c622c41858cdf0bfa10d445a8821112a2bcc585805f132636e40958605191608943b08229118e1f1471884b307bd04763d085ca810f005c46185fd104204744638649010e3c5452c8a671ba21afc38681ff11423e32043c06311620bc442d80171186047446386490bfa10d4410836f10720dac43c8087117e042c6b28abf057a08e446487170ea22dec49282d10baa305a11cc10b06de0df4575408786de21e441c81d300c622c4178885b0dd6005c461811d118e19241858cdf0bfa0fa445a8821093a139c3318bef085e03ec249875111921c2459e84bf0ae2148c2a08c250e661744333866b0fa21404365857b0b022b7c44a89db073208e40b9835d01e6021c78f87f8847305543fc831b11fe08f413a827703ee08e41ad80b5010e1d2225fc4450ad619ec0b9449383a615e422f86a105a22dea08ec06311620c2c17886eb002e230c1f488b510421a4424984bf117e139c2fd836f107221e43a981d30cc604742bc45fb8c9e191c66f8dd10642306c2cc82550432179e36585010e5112fe327864700c622c418586eb19be17f445a8821096637441908c1b03fe166410c897a8927124c26085e7097e22fa2f3c0630cc6139c5f78af708fa14fc2bc88c903a628dc1b78878897f018c2f388b089271d343a988c91cfe22ca00bc01702f7183443c401782f6232438b8017093a1bec07d80f30ff20bbe2c6831b0dc1005e0bd88c9002e018c45882f110b60fa445f82ef095a13ec07d80f30ff21e641858323124a1d4441c42ef886a1b6c24986d111921c5c03188b1117e042c1f483e311921bac4108d65157e12ec25c822307b2148c0c388f305de251c25f8667112a231c2868cf0897f1a0446380631162042c45a88211aca2afc15e82230e8a0bbc3a88895116620e45268efd123505ee00b82f110b6183425f8525117e018c458810b086a20840bd81310266016c185832306d635941bd81bc897f018c45882f110b610d400b87090c1a21e437588b51042014445f8d0301f603cc1f687f90bf6163418d8c670b6619042f08b3d1f5a146425f8bef0cb2231c2348d2715aa16245b68894897f127438d8a95097e1b82306c06303fa22c22fdc063163a22c200bc06311620bc442d83e907a635842fd88c90c221b4c366860d118e005c2e88047117e0f8c35c832b06ea22cc3a98b9d06c20d7c5a687f902b63c7a00bc0630da6005c03182f110b60fa4331868b0352396443c468b80c622c421a88c90e1213f437584310d1621e454a852315b2398c399856306fa19cc2358c748d172d3c4644663893e139c29c8a4b1376)) (q (ReplayFast.packedGroup 6 0x80c4f442a98552005a0a3c147002d0846108801686e319b402443338e1e321a17ecc73158908e6230801683d323f400f41898216044c2b281e90fe61fc428c849b047102ee0dc80bb018209820a6c3a9075a171a0a5cfad0a32326a05fc999002d026e42b810b1111012605f84630092043427786eb029627b435f85230a7e15044c1873312be0dac47b81d70ea6026a05fc463025208b42f986eb029a0ccc1b980bf0b9105362318049021a13bc2b589ed0a7e260c63988f6821b0e24086822d0be61bac2e484630252012417e814d0d3a1a7c32683ef08e23a5c0c4414d85ba053217ec259130104362318049002e04344c1836f111213d4230410d8dd617cc11683890b92011413082d50666268c0c182dd0b96097c75a810d1c8d02fe022837105b61a7c13080bf07de0bf40c442ed85da005a1c4c0ad0712005c4a4804908c6260c1b588ed03ae1d4c4cc4389802e0e241c5846300921bac2f9822d1a02095c47381d7071226643a9874d11ce16fc494438b8092118c27c8483164a17a412b88f10ea6012423188f1139626621c4c5f308c61bac1168d010bd2255c0248927078e183c1c3814f802e053c41e438781f227320a7c6570cbe316a024c04909a208b42f986eb029617a42e489a30d7e0f5c07f814f13da148c3998387140a25621c3c14b0d7e1bac02484d1029e27b42918733045a17cc4d184df0b9203fc1eb89bf0df6285449443379e6a005a0a7c22d0be6268c02484d502961bac231812909be17241998183008a15ec2f48945123e26040fc8c0f029e2522199c5f312e10bf63ba85ca809308b42f986eb13463ad40a585c912e201040c1858500920dc417e89c3021a12d419982db05b20e2c3b88cc68667310c13087631ade172a17ec5f312e201240a586c7045a268c37585c906e20dd40c18041045a17cc19982fd0efa1dbc3fa87cb02260f6c1f78983070e0982199c38906450bf665080bf00ba044c3e483da82272a2c2b14049963a01244c186f5029615ec2f98971045a268c0c180410dd61724231812905fa053c028850d022609720a7c5f304a2053c15c82dd0ede1f2c1ed83e908d200f4527869a8227052c2c186bf0be625c411689a30306010437585c91d6a118c0948113021a053c3d1850d044a25fa0a7ccf10d3e0f6c23787cb0ef20622089c2010296161436286bf0d8e17cc4b8822d1346060c02086eb0b923ad423181291c8e1d843c8878702261e8c1b784b50a0e053c289850485fb0dbc4b540498be625c411689a303060104348804903f20bf2024c25d00920ae419b42fd802e1bd432d8983029615ec231836f0b760bf415586ab051e39cc19946ab8dea196c17e82ab0be608b44d180ff08c61bac0e58ca70d5631cc7008523051a2082420ce9911111bd64c185e908c60dbc07b888c8c1b317c7024463845a17cc4d188410dd63ad45df846309c617241898041020e052c2c2897110860ae443c83db0256017c3068605155a00a437a44639082118c11685f30dd60c4c4d18eb5029617244b880410b0a183427283db0f8a24743b0460d8be608b402088430572041c30683db0f8a1f2c3b0876f00a6324a306c2b9020e01043028aab066d18160608a8e88c708b42f986eb0c0a268c75a814b18c6183402081070d7e160c272805f1ee604ac09b82d5037a1bd401483f908c61a643e985170e4918362f9822d18c61bac1898eb5029617244d18585008a210c1ed810705aa183243cc7cb17f21dba302c2db045a181475a8c6318861bd2421cf731886338a420c98306de1702039c073009a094a149c293002d1bc61b0835f12ba064e51d81930e95190e0bd88d885c315f433686f11a3625b411283db0f961f1c3d786430d361a7423782e0815f0f1442f40a7814e02bc0ee40758c3621040fc807481071c5c1b08a3b02b624041f580b501062782137c3d90bdd00c61ec83e90b2a15f457d8e6d0062135c137823f1351197632e8016878b210c38483c5158e17021e2c36b0789210e1b685c0878b21843fd83c50b811fee3848df506ee282a1e2c861102a1c2437287290a2e28dc3fd838f06f225cc4218859187621cc51b843b0c82005c384886110de10645af8ec70456235443c8733009a21ac1e28d188ff71c2437287290a2e28dc21d8641002e2054430819d035625cc3b787d310e61fec323862710de1ccc29988791086216243ccec711aa30ac432486d89e6258a433cb310169216e73f8df30c9a19141bb837912e621366128ae909fe1f42421c81510c223a239cc9af002d1b0635082bb0d35192e32d80168bdf1b9c5504465975a005a115c61718dd068e2f7866d08d211bc23282251086068c39c873304561afc360870f0c96170c3ce852b19c1210e2f7866d08d211bc23285290a5a1e142c18bfb19a2254a41cc88d002e178c07d80f3101d0fde1fb8d7507e51d7e3af80168b7b1c6c0e981570b7a31aa41bc753142e1adc2ba853d0f99083e107801690670074009801b076120ae109801685031ad473680cf891a0a0405380cf141a093a410ca1b0169098e0298262901b397c44b47db86a21f6a3fcc6e7178d1f863008af08fb7075c3a883a08a5714ac64c40c381863f023dcc7810f720dfa11bc513046e3eb23d3c7090dca19c439a82b90d3d1e8e28c8c808e9311a43ce87d30f8a0f7c39d83f7017a) (q (ReplayFast.packedGroup 6 0x174c04d82fd099e1c244da418b867e0dbc32e8bed0d22002c42b80a30332127c325888d032224e466f838514061c6c3c8864110fe1c440c589bb0a16077405b80d302b60e5c0e286b500ce088c12785d3157e07c4267809a838b138c05485e10b1e29042be892f026207fc0bd84c282b71c440ad4191867e0dbc32e8bed0e361e44325888d0c821c441108ba30cae240405a8f0f10ee0d2c0adc39b0d4a1dd2051c36f0c96223432087110d220e141cc80a314060d2c076cf0f10ed028e1b78711073e1d3c17e864100161d4c19f865d17da127c35386a507321c6c325888d06520cac1aa8889014613a444185fd16c207e40ad835d06c22eec1528a550a8e03b20adc71b0f22056c0ae8901006603b644a88668147332c34585e50afa16841db8bc51bd9002e005836f06ba0a3c536400b86de002c38d815d0f2228a2005c0e306de0e14348800b0426280c38889c702be06441cf874f05fa0814444849d09d603e426488110d9a1e42005c36f0e221a441c281d7151a0714238835d08c6057c18e80e70d8a03b45c5835f0016197417e84bf0d9a11147228a0300a2222458084cf09e201342ef80a30b9e1ac2231ca8d08e20d740eb836f0d220e14285871b0eb6195c3c882fd1406014423144598b4611642fcc5f9113d19f610983150cf925c667f852712d7398c46c49078e5228ac395870b120e0c8245cc8b9110514565be86b083db369c2dd41a98a2a07b40da88f70352303228ac51511ee1d4c0f6895d833202fa28ac1ed034e12362468892866f083c19b448d81f603cc28a88088707139c2928579076e3952025c3030696012a136cc0d11ed07b617e826d1b4e224c0f6836311ed07b613681ed115e245c4298385072222ec3ac82d112b2185c41e8755105614dc32583cd180a268424641ed84da07b4348891710a6352c4ae88f70722263416982d91dfa0e0c2e587dd182214640c38a9d184d25766d38c0c87b711f479f426d84da24a40f688530d220f6c47b8391128f10141c743db87b6256432587530e220c9c0fc80bf171e170e23882aa806700cc07e440585722a3c09b8c4700b624321edc1ed0d220c9c10183db115e23dc4c18c9d11c10f6e48b88531ba2361c3d5820307220e3c15c8e6f05c509b6054891710a604a41f484830c422564202826d095e273c2f2857d1ba209340fc820303fe081c457876105f21f143cf83db0b86171c106866704460ca435a827b0ea60d4a202c61b1b3222ba136c62112b213cc24181ed13062384193813703f2080c02788af05f21014136827c8c4313cc2418615078e2c943078a151492389405686590c4107b609484dd1766252c50a81291766138c26e894b139e256448b8691189e260c191889303da23dc1938db70b25250626e894b093a04a45d984e312820c9c101886d12b12506271875311ee04a45d984dd1296273c48b8853142a2564724898306460a6c361859f0e4d22ee6e88f91117524e61c2830b140522ee45d8e4f043124de57286b0926b1974614407d83ae01f43e68cba925b24b40a6493184ce235a496c89b045a233248ac31506c22ae40a2491183f20aca456c1e3115923ce05485e50afa23ca2c9c20303fe081c2be85e501523b741878ba50ec21eac403879f0b2623ce1c6838f1b1e03046c2459397ae03542e2401b803a006a148c593052218fa475c6171cb923560d987d4919322cc4b1401b8036004c4de8862918f1f2c2d84083888e12b200bc083002d08ae11580168803100400b436386c6005a31bc637002d096e12d8016918b39cc00b48c3965a005a45fcbc1002d22e65418016852b0a5400b48b796b2005a174c2e9002d05260a48016916b235400b48239046005a033c067002d22ce56780169163231400b473d8e7a005a41dc83b002d02460488016914f3dec00b48a19546005a44ecf51002d141e28380168a6f14dc00b48959772005a43ccab7002d03360668016908738b400b47558eaa005a41ecec7002d208654f8016900b262c00b47f593de005a3f8ce15002d1c0638080168017002c00b45e38bc6005a3f6cbc9002d1eb63d6801688f711ec00b47cb943e005a3e4cb6b002d1e4666e80168efb1fb400b47759baa005a387cd81002d1bd649c80168d8b24d400b46ab97a2005a32fc931002d196e5e98016879f0f3c00b4657944a005a32aca09002d16fe4758016854b0a9400b428b8516005a14fc29f002d0bae175801685230a4400b42a7854e005a2c1c657002d022e0458016851f0a3c00b42b18562005a156c2ad002d0abe1578016811b023400b40898112005a2b5c65f002d0aae155801685670acc00b433f8caa005a105c20b002d085e10b801685f30be400b42fb85f6005a146c1d704270cfc00b41e38426009c47a8c7d03c6237a132c587186d078e0f18b0284271b9c0f188911226213c109895706de09943168a371b460c3c32786471a920952132c02711ea078c448836f1b4e257c3a881431aa1084e013801713aa084c01388f503c622441b78da705420aac1468d5106960c544c88751069638bc1328af48a0f164c402450589ce2762042c085002d078e27783850542078c1c28f6d002d13be01388f488c72224275846288e30a3400b4463893a340c07886a9075d118615f82c11cf10fbe0c38f408717138c42e8da719590e2630c897486e7) (ReplayFast.packedGroup 6 0x1f8416e860708d21b04161805d0c6e15ac5f6871b093e137c1c2887f103206ec09e86e106120c5452a887b004203e442b805f17d61f946458be3014a1432051c2c3014629b4095cc67051e0c6c0d240a38586039444188570146061443d812b020629da0c2c85700be181c0c2822304c20b440f7c0330565061618a885701fa29dc46280ff173d028e42b82c301ca220c06c831d025621ec051822301c6038411740a390f6017c30384df00ba0e1443f881904c2097c1008e4703f61eac0f780a3012a06841728d0f030a04d2051c0a30b9507be12882bb05aa0ae44488277002e1fe439a889281472f3c0f780a3157504ae02f860709be21fc48e8c8b025607ec17382611cf22afc15c860509850b9e1168229027a1832095c87f1d5e01bc09582290d0e0b7444842c381ca220c0fc882b042e083c43b881105130c7407880e301c2260442b887b00de088c117c9f3069103961e3817904e208bc5118cb901ca07e441582171302204443d844901c603844f9835d10260d22072c3c70b6a16dc36a861501c908be0bc8cb9078e09c42b5858317da192c0bc871b01cb08bc0728810845f28544448891006e182c5378893045e1b3c36e86f0845f146c6ac8877045e21ea138c6db093e128419b8811118a15ac2c18bec845f026c720417989ee03e40788811041e2322088c1bb027a011c53a841f17d9021e6c6824c80bb21f4043888d00ba15f42f286e710fe20641b5898306460c9c6db887b0d861b24186830f1212080c1038a591b0e1d8444885930f5622143c3879f11e608341bc83d702f2215c088826704e208ba0bcc05d010e223443e836b130621fc19383231b6e1b0c52c859310320c3c6c387ab11e61f5c3fd87270b3e080c14d80b392363c5a043c0870c8205e2043c289010e02ca143ca370e121cd45d884ff16bd02ce161889310fa165402e86e710fe20643f38e7f0e122ba419380b303f2224414385b10c2e21da161c89310fa165402e86e710fe2064367858b0b1a1f9c73f870915d202cc448828710ee1d5441e84ab1ac2220c026842509fa17c44df884112f10a1e21d8b850fd6200432884170c4e148439a8d410fad021e43e805d0dce21fc40c872d010e1b5436d858d01ca204407c88570d521f9c268832315ba279436186c909ce13cc3938889110610ec6158a42810f23146ac84a11166021c250882101f908be37388831d32136425d41f1833e2aca00bc78b062a1c5c37e86570f220d840a2801701ce298a0aec46909be0fe2059c87d00ba21fc40c88931a5a39fc38487fb15d237cc326885b184a144c0c380b30fa5056618e835f06c211c40ae8159016a1b1417480890565025e77687d1086631da02ecf5700ba025c0bcc7e71d11025e2f081f90c821674269888c80bb01740fc887d012e224413b888d0fce21fc40c88911ba2361c403820703fe36dc45d81790bba224a0bcc0a90e121fec73f8ae90cf208bc2c3409780ba21dc0fc8097111a1f9c10381ff02f106ee24381f082f321fc40c864914b236dc315872b0e1a10dc6e8893e812f0a1c09e8589116a210c52987f10c821f9c5f6881f146e1c9c44987070baa18f202ec87d03f20944484827711220b6c305888304020174094805f06ae3b4411184e510fe29dc61e80ff0ed621ec243844c80bb21f40fc8251121209dc44882db0c16220c10081fb10fa21fc40c87e71b8234b44c18323170a0e44361830f0f2e22140bc876103761e7c04b805d18c10a1e2c8831b050e0a3c0fb824705132be443d428783f21cf443b82871122180c107888d0fce24f2143c28703f23d5a143c73d0636164414787e703ee091c43d8d69121209de3258686845f13fc39941f1831621ea0f2cbe30f7d06e638b8751171e1d140dc839e838b154403b86ef129a279a0dcc5430cbd06463a683390d0618c43a3871517da150c32e847d08c9062e2ea85d111260814444415b97c62fac0dc412585f22b42076c1fb061a0c82060c0c10d41029e1be8126814712d450940a1863e0dbc448800b10ae138c384881901520e14098813700460284441843100b6029405185131b69029638480510a5225ac53440a381fe094440c887f070a222405186cb014a040c7d98a02814b0794472875c814703743c1877f0f1a1ebc3b6876f0ed20454173828703c20dec33a82c281430dbc448800b10ae138c09b8023009e04c418f81f90e221c2440c887f01520e1441e861b111a0a0c03281ff06961c947d68a030a3208140818d870ece09da032c36f09c6193c323871f0e46192440c887f01522804033830f1b720c942cc859d0b3e1b2c24b849901ba124c3ce813102661de43e287770366156c0328c9b07e60f7c33b817b0e69019e05484e31402019c67f8527044a0b043bb805701421d8446c880b051208bc33c40678e5e2e9405484e314021e744cd8776801f0dbc19f865d17da1c6c3c88067001e2404635406786de192c446864101d9003e00780a3001608440338b8f00662252033c0a30016029c19f836f0cba2fb4348800b10ae028c0cc849f0c9622340c8893919be0e14501864110fe062c052818f03ba02dc0e28066814b0cfc1b7865d17762fb2033c18b13e60cfc1b7865d17da1a4400580a3093e003c1c2819114061c6c3c8871101520294069815b00ce04941cb8223049e1ad455f86830cce)))) (q (q (ReplayFast.packedGroup 6 0x54449802b10ee002c43d8c9d18fa0d2c006878b0f521e3c4fa823f03ba02ac06380d3006219040078a3680630acc13486b0801700ac43b805d0e22005444987090dca1a4400b888d070a21fc40c820506162224018800b10ae337c0be805309d2220c0b3800f00ca1c944c081ff014206cc2ac8ad90faa1fb468880fc80a700c400a88930016215c0be8017111a0c2c66f82051112127438486e500ba0e1443f88190646014c03281b30e4a3eb42ac86a91cc603f42e5814b01b215fc747400b86160174005832280a700c400a889302fa00ac43b830b0d22017419180a1130100c601588770616017438883d106462e3c0078471163a0aaa015c02b10f6005c179402b84a201743888017111a00c4609864100a60d3401589f301c62c8c0f740538732014c3668fbd0cae204c546878e80a70c5470e8cd310260d740738a648063017438881bb005601b45a08cd30732092407f8199151a215c27181308057005c4468203062a01742ff82510e2220641a688571b7200ac5b083250c82193c363830d05661694019828901c21ef41a4822317e900ae02e834d002e37245914015802e223401883390bca199c00a88890dd215f42e2822300ba1c5c015887b0dfa38741a6834b122900ae00b888d00620ce42f28667002a2224374857d0b8a088c2f78e990d0a00ac26a805d0e9e1cb41c28819061617a411888770606222c42b809b155201d405a817510a206cc09840318056005402e874f0e2e37fc3a386d30a9a0d8200ac717002e223402e874f0d061bec3a186670bde0f5c59f803117da2a442408307002a21dc4848c1313d219041db86b709ae13a41ff80cb017d00c637d82a2802b017418186fb0e9e2cfc00a80530e7e15145488bed0736197417f808904ea0aca015c05d006221dc181802b10f61bac3ed885700e6148c29f88890136137425e80811d32087a040c74f09e6120c516848480e701743a78017111a1d6c3a38b8f0cce0ce42f7807311123a6427980da806301743888251005601743a7806d073e075c1aa402b80ba07d4040853b17da11f437e802b1bc6197408b402b810214fc44486e900ba07d429d8bed00561d3c00b888d171e11442b084d1110600c40c840818dfa014e02e8717109500ae388805c804b0edc60185aa802f01740548025002e22443a987110c9600ac4158149019100ae00b88910152009402e806d0ea602fc0eb8b8f038e0d54238865706ba1c6c5e64017814a0204029802b002e28e2040c08100a7017417a882b00a634b405280a9004a21fc08686410c9a0aac2388b8f0286224c384884c82871d441cf408190f60294054802500ba21dc1b888930ea202040864053814a02a4012805d021a190438f80530056020441582f51bb60aac072c471171e0242040c87b0c8217ac3488877045a01241b886670d2a224c6ff825d0e2e2de436781f901ca00f42d8402b80a6043432686450c8202942f586910152009402e8143051a05e4449885710ee37cc3368c25044e148c0c3808100560acc168865f0d3e071c22f85748103148c43f88190101014e086864d0c8a190405285eb0d2202a4012805d10fe20643a888931be63094291818702a221ec146885702f221dc1138053010307e410b820f102203640c288890a5e25fc131893e80a701743a888930a46054443d83150bd600ac15982b1072a096c4098340805721dc02e828d10ae148c43f8819010200cc06c8185111214bc397897f127e391c6188053005506162738e7682f320ac17a834b055611c44c8415180ba0ca41b8820510ee222441582f5093a139c1558471171e1aac0a8804d14961fbc259410d814a17ac054802500ba0e1440c810d0ea2224c3848df30cda309434e818705720d9c1b88126821b02942f580a9004a01741c2881902f2224c3848df30cda309434e84ed030e0ae42738367021a049a0bcc0a50bd61a44054802500ba21fc38b8b790286222443d80e511063a6426c89251df2215c04b81d70d56345c53e887681cb21ec444805d02f2024442b809b03322692052c0e5014a1b7c2508271116e2b4a052c0a5112604f40dd80a9004a0bbc3708315063a21ec408820507a60446292888881cb029409e81bb0152009436c86d70e321c6c23f811117da14944368ee107c6220c27a86e30b1221dc2b588c50b6a03f40fc8288814b06ec054802500ba028e3a887170e0a06e2012c59500ba039444182c30c6e028c43b82f5014a192c2b58bed093e1c6c01281850376208c09e83d30c7900960728883014a192c44886010c8211a434d86670fc20b0c02e86370ad62fb47d680a310ee137c2ca838510322e8444483e3004a162409e85f4804b11a434d86c10cd2108c68e802516a21554460851916d210c20c2c89108d217c426f805d10fe206444985530e12288411b8c250cda1e9c6ed87a30c8a1a7c5fd88570e5e06cc05e87c11ba60efc0ae40c985ea0acc3aa861711f61ce42d880c90e9e24da052c05d014621dc17a82c305560acc45a812b0c6e03943f68811103e0c7407180e1147a258405288910eaa185c47d80c90d6102964498709009a1a4461283010a4627cc26740a381460394441860704a20b0c02e863709be21fc40c86410c9615ac4488bed08d21a6c33380a51a4e224c00b8ba110f6270c44440a58c96224432080e51106) (ReplayFast.packedGroup 6 0x1344256809919961c0c01c847f058d04360ab800a807304a44d687030132127427184d119961aa425680390fee061429c8c690e3237aa04cc09911ce05442688129135a12742718a57124623e441a810d01f60dac4fd892715ee1d344a0812d11a21c0c0c284b30bc60ec2086c09911ce04a44d6849d09a2054445e8a4a813304a426884e3135a052c00a849d14ae02641b7800b0bc605da04cc7090dca248c47c883514b2249c23e8753013215e43e68b8f03b21c9c4c1862d0c822344184810d02c70d2c4e0415189c604a44d6853f002a1c2437285410a46134424e8a57124623e441a836b13f604b449382ed0cba11f40a88203113e3a8c101836b0b1e1c9c2cf829a82a319741b587090dca1ccc33386b10bc209320a5c4e309ba1344094814b0ea21c5c5bc86df06360c74354881a82971d445c5814b0dfa03920a5c7511bfe0b2c0dc414989c61f4439781a71c920c8c09780231749050e2c28b76827f258c50a80c90db61284462881a822f0c8c3618a5882231c4405f800f0d8a2dec14b81c71f11043635b86b309ae177a07bc487121e3c92077c8ff146617441f140db88a215e42418c6881a709ac45640cb87b2327a064c3c70c1e0cda063cb4b0029015627880770c361a242e883e100aa128c53f40a58af615f44e240a381520fbc0c08d0e8143227c70788a4813705ec0c38126811308e43f340818a3a00ca03ec00b103e2ad203ac1b316a204da035c1fb13010176166827c802b0bf44c1801480ab17440e2401580aa01ac47b82fd002a22bc470891710a601d443a826709aa0174494807d00162b1c0d78e33131214743858431057211e203ec07501ee21d202ec015115e238403a887508ba01744ac407580d623dc60e805480d7015400a88e1115e003443a81a90aa6369c4cb800a80cb3b2c4db8c470572115202ac015122e214c17e806510ea06a4456806b12523744696805512b23d643158a591b0e0ee40f5405580ea002c0358015115e238402a813d0b12233c52983e31146139c770821480ab01d40058595002a019443a82fd00d62ecc4948327035222b417e80a91a5a3744300891710a60c8c56e86c30d920c34393843b14860d8c3ae894b0eae374c02a8199070501d600a806510ea06a445682fd015201ac5d98d2d1ba224a4457891710a635241e5832315ba1cbc36186c90f122e943938dd300aa190445a819b0266290c08a406b802a019443a81a9115a0bf445783e900d6256430c83230d860f1c3938aff064d01ae48b885313f6313c1364065802a22bc470834f00ca13e403b806b12b2313c00581cd1b2a2284077406b802a22bc032845d11c101964708015115e003447b826705fa02a448b892909b2267456e86c30d8e0c34393843b155e04fc1ec8c2b041a3bb4139405d989e00ca00ac0150919014e122828b16cd00ce07b800a80571bd4709401591c2245c429836f085609444af81a910ea00ac47b834d002a14743a981d70ac213d403e4015805623dc4af81a910ea0dbc3948707002a084a015c95f06de35246278959015200ac1698e33071a0e44160803315de1ca40fc86bf04ee17cc0bd403386de245c4298b850a3e058c39786c70c4a00ca015c36f1dca257c48b8853170a143c6a48c4f12b2234c2e5838f02fe00ac483872f0a3a2d7c312862900670c540d48875015213d431080f91dc203c449488091042181c1478b99041e3ec42e2402b8a3e05a200bc1d30015005632b8a8c8017005c00a890910ee223400588910c922e4a00ac00b00ba005442b835105ea0a5435581d7151a154c238871717160d743c886d3063a271c408874b00d608441668278802b0054005805d05ea0d744f9847105260a3c019887b00a60c74408802b03720f3c4498205022100ae005805d06ba0a3c029831d102200cc43d84e3061604a402e8385103200ac444809b040a17ec554402b8dbe1aa412884e91106138c0058891002e223402e838510322c3c638802a80a701740058891002e00cc43d835d05260bd4128888d0bee0e1443f8819147a0d8444986d70e0e1c6c1028bed11121924217803114f6220c272805300ca3eb40be812700e719ac3a4406589ce149456b8083006a2442029c2051112002c4488017111a01943cc403386ba11c417a8315069628f44c840158252002c02e801518fa0c541a58d5505ea08fc4c8866501ce075200ac12900ba005418d831d10220d6417a821100660aa200ac87b002a1b340c5835f08e2014c271800b1122005c44685f7031615f44b6830b0252017412883851032192403288930df6222404d8457155101960058891002e22342fb805d070a21fc1028d2705c1014e005889100ba005c17a888d0bee15f44b68251070a20645c781430c92224c6f9866d014d005609489bb10f600540298893040a222424e84e70992038c4e34053801601743a889550145005643d800b1122005c44685f709c60054449864900622c3c005889100ba005c5c5829308e2223438b86491f5a09442fb838510fe2064093866703261d2c51d854b138e2fb405a80d9085e02dc52d403188c21a7415b82b91cf100ae2fb8466802b04a44dd887b0016224402e801704a222342fb838510321cb4102817d097e222424e84cf09920f5c274888308d238c43248ad511821a82007c753171e02fa005c05d0e22)) (q (ReplayFast.packedGroup 6 0x26dc03282d9139104b605c84a701e614ec0058793002903f61b580b9016602f4770899d0d861c9c320898311a20c9c0fc8309106a054407e86a9095a04b4367858d1bd62ad41d7800b094e1e4c097c53b002904b641a859506d616c46ac86e1002a121c0e9885b139103f636d84a90b6902f61b580b309e6258c36d8f85133a19046d040b9816604a426884e509c6137409f8038816702cc41c812906d602cc423890b017a00543c9812d09a2139427184dd0072251438480b90d22216c0f780fd0a122ca205cc84712160dac0d380b8817b02cc4858847034e0dac6d3814907223b2c03482b9064e04dc2028c4704b2008c05e845281730e4400a81a703ea0de41b581d30572243405c80bd1ba204bc0b58165022a145c4eb41f586d60e3a034c36b12d2069c1c8841b0f263b2c16b806881fb04fc0fa849f0d5208e407e84a7016614e44a241f5804e04fc0f7c36b0166242c423894511b61c2424e8703062a216c53a8966827f183c0f5813e8293139401c84dd09a207bc09f84d109ca137401c80b306d6242c42389450c223a2424e853f0a0a03fc1b58027034a1914326814915b907be3208e8a83d715ac2c1801a83bb108420f41d98082010c55f882483ab1c5c00a41a98e121c9c394843b03aa0de43b88ab30fd21ffc1c881a9034e14820eac7090dca0a1c39441d38ff6324477e891b0fae0e3a0e6c293092106ee3a68014835310347cb41518166242c0a881a91226071447c80a90376102c1d383a906d60c9c4c181f904ee17c439d8eb5029a0fd41f98403146a1f7c23a41c58c1e13cc1e384830c2a2c945248833083e1b6c52b41bb89a2139426e80391206183c1e384830c2a12745928a4914ae20ca0d4c0b3121606a427284dd0072285448141a98012000c41680b306d6106c0d4800b034e32ac7658391064e311c15c82090f361dea0d4c0f30bc603ec1d241518166242c1b58129131a2a940da84e3001605440138a4d113620ac2f181a910861fc443c8ec1003506a630c843d0b11054605484e306d626340da839105722a94005882d07560ea40a889031d3a14ac4b78015119a115438b80b70b7d054605484e306d606d41c882d1131a2a9400580b312160e9c1d48385093a285447c8151002a1d6453c8e7f06ea0c2432088cd0e063c140d485e10c2e0fd402f889a83531adc22f856307e6148c2f88e3d1ac21a3a0a8c0a909c60dac0da839105a202cc48581510c0e17c4380889a82a30e9c1d4812907ea0fcc02f845f1136185c0a88ba10d62194c32c801a82a3199c75a833881670dac1c28151105a0e9c3158913016626340da84e307220b4415c81bb0352101447c41bb89c6244c1d583a9015204a44818e9d097612dc4b7801501fe148c46686fd0376113c36c80f6837710541d380090152179475a814d131e2f5c76d82328353138c1d683a7015213a40d485e513d23ad40a685a1131e07e433382230c82226c30d86b10d5e09f422f875907f6158c37d8d18835313a424e843f16520f84304852301fe158c09a845f161105460a880b3870a3a2c32484ef016639220a8c36b036a138c61f88ba81671a4410180b309ba139401c81a906d602a432786470b32167c6e88151114a20744e78f9104aa0a6c10c830b0bcd05461b580a90b3a37442cc86470c9e190405984e50072120c34881ff040e080c26e81a905f2186c09286b10e9a199c00a87090ff6054439a8ae90e660de40f984ff0b8a30ba0d4c36b01520e9c481862b1226273c24185e513d2080c44d82f90c363ad44ff8ec281670dac09480b3105a0e9c3158913133a1b0c1858727119a190419381f90406226c0d481a71d960e4409b8c47057202f448641a985f2002c29a88050e1e1c6c00d40b3933a0dac0598326807f00fc021825e81670dac361872714560c346db8dd10406081c60c8f910b0e13f427f81a9002a1fec5d880b30fad06a61b586c30e4e080c320838514b213bc1858db70e5a1d342c985d5067222fc59f88c30d6611f461441a588260dac6a5870d015229640d281bb038a1c9c6e8872909fe140420d8323064e260c60c86c7061a1d740118029026e04cc0cf81a9071a0b5c34b86950d32246c47783f90f4212dc11985c5180106a6054836b0e1a29640d2872706461b1c32081a9039a100c15e8f29116907360d4841306d6352c3868a59034a06ec39386410836260c60c8c4708aa216c45a41a988260dac6a5870d015229640d281bb038a06a40058729070a074c45284ff0a0212e40858897021203fc0948357039a207420d8455062a216c07b41d389ce08e20e6c3771c7e005444b831516a61c5c10a41c586d6106c12882db0c0637045268ed31dfa1f7448d8403057a3afc76741bb89ca00e426e84d106d6352c38687270c8204fa0dcc53f002906a61b58d48834b0dac6a4883880c7018c35641938b06231204fc09f095639da0c8c7530d1e177c2eb8b8f1ac220dc24480b50a7a12ac2b9418b858a14541254185859218fa0c0cba7001505fe3d9837e811b02340054179893e0c5477f41698e1232c20a5c98306de00ca04cc5390cf6144201cc4e3013204a401c8bb5029600540a888e71306055e1b7800b0b7a178c07d87f50fed05461b5812c829704a401c8099135a127427186fb0a7e094c282804d13763d1463487130b0100e609489ad093a) (q (ReplayFast.packedGroup 6 0x23c4145886f08e6255c3a984308517211c485883901b622a447488f1051a0f5206dc0db07aa0e8c14583d501b6051e013886f069e03c40a380f9101d0a2e1ea80db05160e8e478834384b20d2c188c2f507350a2e06d83d503ea0c540dfc923004e21bc133834f10720dbc46e834301fe06fa092c12500ee0a2c20340db921620e4454884708e6255c1d183d504b207d4388842f10de10c41f484f309060c441df812f045e08ac5c780da886320e4485884708e6255c491895d02a110be1a68cba877f096438886b3067e19741df856e874722a447883d5085e211c485883908e632344ab802710de0e8c08f80ad090613e40fa81d5063609a4117822b04b604bc5658eb8823f047c0de442f908e242c41c847312ae0dbc49184cd170a143c6a483a3009a0cac4a284d9034a0f6428143a3844e0e8a1eac83903fa236a1a0c1f5062a0f541a080ff0446032a215c01704b20e72211c1cf038205b605a847102da0d72210c2f506960e621dfc12f1c51056e2718bf90ede1f0c53b83831b7a20c41df815b0872349a20fc6350c661bfa20dc10d00160a941ae42fd85ea0bf220bc7090a26149c1c7441589ba042c206c1d3185a04c2202c36102a602d2201c4e703722bdc66543fb8dd62e021f2c39d0382197c1cd43e1839e02d2188c957191a09a457b831087ab07d41a143d183aa0f3a1b3c1d506cd04fe12a813e879f054c1b043a392160dac1d188db053a08540dd83b983aa098a1d1c02710de242c42383a3062a2cd445488e900650e8e0ea81bb06350e5e2738abd09650e56298852f16661dbc3278c4509250e3e50086bc84d7089c135438d804e23b21c1c05f02b90de610a8255041206141f3437784b20e821b3c47106bd08fe18a823f1ec6385a1b1c1cf07310d6636383ba81db03b444c41638612058a19cc211041231a2197c1b9040a09aa195c1b9040a12ca18dc1f504c50c6627385d1134d006e00d8bf2862308441048e28860f07d41344301842a1b54108820910660d920cac1950c390bfe1cd839f151a0d5217ec35103960e8a179c28f05770aec3c8423b8cb607220a3c23b00ee2d940a342ed844e2ea20dec49d09ce08140dc81bd14950b960fe85ba820303cc41740ed85da23c42ff820301da20a412640ed85da23c410185ff05ca217c47188290642017c58580ed0d8e0c3c726806f07760adc08042ed85e60944172835710be0bb451188e700be04f4462813d02660c9c4c1832301fe07e4465830910e216d4243882f103e11fc0a48dea85e7190454288f103da238c414864b114e23d424f8a37025e0844239810d0a210bb642f84d10072137422588ed07c201e214fc00b053e0d72172c2e511ea0bb40198caf11e204f44628277041e03c441742ed8c820b9447a8a850c9623c2173c8e3105211cc2dd42e591c620a4239803285c303ec40f42dd87b2136c1fa42d98c8220ac2d842d781e60b5607d882e859716e416542d382ee1682165c1d5002909c6265819504e10b26333825e858b055420e42c383aa09a215dc6d503ed09961b78db71b4632bc6e881ff04c90a8e19f8464853708bc13141db89e6159c35981db0d6d09be333826f044d0a5e32e8bf28517120c2b0861b0ade063c0978f3315862b2a0edc4d7044d05ce333819311d905860b081da811f0584047415f82c2057a005c1730015070e0e1800a83a3074400541c18382002a042c0850015022e045800a81f703ec005416d82da002a0e7c1cf0015072e0e5800a81e703cc005415382a6002a0b7c16f001505560aa800a85131cb42a942878e5a1d6213ac72d0ead09c6396854e81571cb4055426d8e5a1a3200ac74b002909ae3a0801484d31d1400a42638e86005212fc7470029096e2a1801484b31d4400a42558bb20052129c5490029092e2a28014848b152c00a42398bb60052117c685002908ae33f8014844f0ce400a421f8e9e005210ac5d50029084638a801484131c4c00a42058df600520fac6fd002906f627489b282b7056c0de41f194021dda0f7c6f31485079e372862c83a7306457541cd9dba1e120d1c6ed034506d619783e4836315f440b41ad89b206b204fc319013d0446210811083530db452341a787aa0c42065c6f3019506963748c14833f1bb40f341938de630220aec60102b904ae107812a82ef0e9c5a2416b841e231a0b2c7110fb105462728a8e82931c6c4c3413f8e320732029c20f00a504b617c8536805f003401740bd8b16064a05cc64b045502ce0f18a188073139401c40698da2159c666406584ce233c25783e2804f0dac01380b9036a30fc0a889e4804f02a405c8151016616541b5806500d2009c60c899d064e260c36381f904ee17c405e8391071a06c40cf817b0352115205ec065015202e40598069133a009c1b5832703f209dc2f886c7183205446c780bd036207c205ec0b906d601a460c894700c901a6032806906d605440d280bc81fb19343e8406986d602e40a881a71d9630641c88069080902f66968e890c9a1f4456e4065817a20d405c8151016616541b5899d064e260c36181f90e4e190407e84ab18ce16dc2da858b025a31a40bb800b00d20192096c0b906d60c9c0fc80b3133a1b0c393864101fa12ac2da86d50b6e319c05e8add08760c344c188351ba205442ca84fd025a109c01080fb127e002c32280658f26) (ReplayFast.packedGroup 6 0x7540fa834b1c2e088418a8153080a276c1b1410f90a2069c3bd40c5843e0754145839f04d2063c1f04093804e217202ac11f004e047c08d805b01b6043c02a836b037a1704019836d0a3a06a4515859d06410156034826304d6193c323803306da06bc1c88989057214740f182511a9628ac19081f900aa024c47c82971199024e3c087cf0f5e024c171405586da14740548a2b064207e40d7839113120ae40f182f904a229ac67387cf121a23e406280770c36159413e84d50446240c0a68054852f0d3c200426b86d639443958727040e146428986bf0e160b4a131c25104c6191c327826b0b82094413186470c9e00cc135c4df0a3a06bc1b68a9b1312267c7058d4b0572061c49d42658e3a02a41858a6b16e2059a131c1a90b8206a4019410f823e016c06d82630d2215dc2fb864906d6394431587271b52095c103870d0e16146442e8177021e0e8a131c0330a3a0db46d441678e461c740b3423986b61a82115c2e51195071e506803a8387017c762806e8237046c08f81c31f3e016a0e1c11b02da047e0f6805a8237046c08f80db10b2207444d8ac9006506f6523859d1b45047e0e1811b8b76036c47188290f9d03961738898819b25b43e940b381b617dc059405b8236016c1a180cc8107020c66640cd8236016c12c8311037a0d440ea825901ca02441af81c70da6033408f41bd84b2049617a8278823f09640ea80e506be0d7418e815e8237046c02d8259023e06f445687110456097c11781248457016c0de88ad0e2209641cf812f04b609645c7856d045e11941518934837b016c12c80db045609ac32485f7025206f4131422b8d22207444d825904b6197c13c80d30d861c3466f8264823f016c12c811f045608e4135c1d5060d08e606d805b04b2096c32f8caf04f108ae02d82590456097c3338239171e0e7c38888df0092085416142398cce08bc11c804911bd08ae12c825b025e197c1cf8b8f0ada08ac46f822f08ca0a8c32e8c0a8457096412d865f0455098e12c81d5073603947df422b83fa09e208fc0db0bfe016c12c8649023e06f40ea8657024906f612c81bc823f046c06d812900b608ac1aa842a8237047c02d826304b2225c42c81f5069a075c08d4263823e016c12c80db04c621741358279018221cc14b81c7171e08bc18d825f0dae084410485690ada12b4401844708c90a5e06d805b04b209ac13c80c1017e21ca13cc017073d09ae2ff825905a2197c388825b10e6301c12f426380b608760eb8259043908ae101836f1eb1087627a839f0cbe096c2b9411f823e016c12c80db043a216406081d709ea22b42b9805b04b211440978c29041208ac13185611ddd087606d821d023f0ca408f41db873e197c12d82c2837b0b4432f869d04b60b220dcc4e70371046e1bb865f04b6046c5fe8306837306e40de81390ae504965c7839e823f016c00b82590066024208bc20907d5018612c809080b7016c013806080d3205443087cf0b810186030881510c2036c3e785c100c309e4054805b06d601a412880db022e078c0dd8033024a0184257811f05322094564406183760be4128893107c600240ed82270b1e09ac1768443067e0c0412180c7181500262f2857d1dba2b241d4800300120e9c47c84d900c109e612b805a824b13d4092426f8cce0052135c2270b1e1ad20e8c3d103a10336097826880b7036c41488e30f9e016a060c649186d016e06d80690066217c02d88f503760a5c4738039018223b41f1826f019a09ac46540cd81520c2c1fd810b0446097c7bb8ba8818306ec201405b90be20a432485f704d6232c1a9830b19be016c47384f301123d64315872b1ba207fc624405b84d6232c018830b1052139406688ed15520fec085822304360304027805b04f221440ba82e8818304d45c3885108da0302066c4e507d209ac46581d5105208140dc832b037a0f5c02680ff0982241455f88510446086c00a81750b9a0332135c1d50f220c541b0815505a9076e113883a832b02a418f87210d9501a606d81db113201a440e889b1591038e071886282c332bc06d401b837206f424e84e715ee09ac00d8211032a15cc582816084d70824115832e83b7036c657806980d22264019802710b101a60e1806883a30d9c05a41c39952036a0b6c0f301f60a6c4de406987aa00cc42f80db04060a5c47383b90c823abc1688069038607440b6406983aa06ec03484e703b60e342ba845f0f7e0f6410a826a80d306ec22885790ae6122412d8069051602d214bc1bb0ac2120c27981c303a215bc05a812f045e0a8c14b8464877306ec5208215044e0ee21eac8f5077f036c3248f0e8747075418d429b83aa1e4214ac0db099a17e4456428b83aa0a6a0a3c21f0529036e06d8da71071036e1ea80db028e06fe1a5800d084208fc5c74147837e0f5406d814711e1036e0df883901b622a4279890b108e11cc4ab848305161d4c384836f015215bc2918a371b4a145c5af87328517036c41c890b108e23a447841bf87aa20e41b7890b108e248c14581bf11e2003443780391ba20c8c186832704a21d7421081991ba506fe145892307aa036c41c836f1216009c4378267069e2ba428f85171cfe06fc34882f90832069425241bf87aa036c491828b004e21bc13384d9062a0d3c4ab81bf13a6121a145c847121620e406d88a911d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c13685a90af61b5422c83bb032a3ef40ff8663050a0d1a053c07700560c2c0538d6507f6199c39881b48107036c07d80f316c21ff40fc8791051e1b5c0418ccd011a0ac2052c00901ee002406d86490056040405284f3011228da080c1bf0012036c324802b070a02942798a3706de076403b85510e7a170408386670136029e06d802b0c9217dc01880a70201041e07980fb076a0ebc1d88abd06c9040618580db0c9217dc01586e51d8628dc1b78b3d066a2b641998d650206041c27f85330fa21fcc6c3897c814b002405280f781b600cc3248d9d0055029601580a5004e0f12052c00901b600ac3848a5906de029441480770e7a0b5a06ac471110e2ae41ae40a5801206fc0ec80770e7a036c01587090dca29641b785f70c92170407980fb013600e41d883b300620c644fb840c813703cc0c4407781b600ac37285f70c921c242be866d1be6026c6124009801201dc40e889b027200ca03bc00910b201dc0138898812f0d541cd4077915a1d4c3888009103a226c06d87cf04f100d607883ae8013002401a809704ae036c466882500ed025e01a812501b620a447180778f9e00ca004c03509ea22b417c834f0012186c03b840101e2071c2034009806a099c257834f024a22b417c80db07c6029411d80090b1e121c48c8243109204ec1a2400986d60d3c1338329025200ac37280db028206b40048aa70326010c15f87310f2900d60158125115a02bc01a809701aa03dc01380ae81ef23b401588cb09ba042c41488e31aca04e41be837b03a5035630d848307d20be44e780d50056036c2f2857d0dca1c240498cb306ea3aec33386730d62190439285a1036213fc21b817681ab273c46588e301b6179401586e50afa3b742798100812f00ac09280af004e22b40928035012e0ca430d84f309060be447188ed01aa090c18a873d0f5a20bc07080f682731f3c06d40d580561b9438480db0afa179405683fd076e27a42d086410c8e193c35886671d76171439981e10a5e09cc06a409781b6273c2f2857d0e06186c241802b0dca0be418a878b012e0f5c2e3822306921eb409083b104160bca04bc4f31af60ff429c8aca806b04944568097006a08d401580af01b615f40138220806b00d42e8858f093a139c01586e50e121cf409c809319660dd42918ebb1496199c07f842506620f0a09cc829045100d606d85e500561b94057857d1dba013424e84e70e1208a40498cb306ea148c7658397149600d44dd8139001508a6273802b0452036a11ac58f07c600ac057838d046a024c1ba86b8846b00ac05780390dca1c244658d6503fa042c1bd840c844300e437288e711da232c1ec819302160882114c8e311960406185808903cd025e09288ad012e090c2c7802b015e0be406d802711c620a43e7873d0f5a040204bc329005602bc01c86e50e12036c2be85e51dba08a41c6802711c6239c3e7819307760f6433b8673012e2cf432782350a5e0e5439784c1174a0c1211ac3d90dca2b644ad84bd092a04243dc422981b6179401586e50afa02bc01c8edd009a1c242738703137e2b3407f85231cc6009c47187cf0819088625e87310ded04964568385024a327406d88cd104a1f3c50141258ea607f409241a98056036c1858cdf0dca15f42f281e70352144c28c8723148216840ff81770f7a19cc0818a931c0106a6185802b0e12036c372857d0d962cf4756864f082e0e3c3978cd1093617bc3988334834309c4262418d8a4621a20bac0b508e20d720afc77b0b961d843d08235062504d637f841f108a0b34136411d8ea6005c2b0410f81ba04c2073c23f023d03461898103046a1d9408e40c58dca0c2c035891d01a102ce1bd845280d303ec079801e80b707d417a81d519a60c5463e822107320634165850b01ce057a02ac1a10366157411c402b8056369c02d402b80d2036c02a805b018a051c059802b040636e41518203028e0e14489826305a2197c0d4825d1c9a31940ba8a0300b208a2015c129021e07d40ea8315044207440e7802a821f138c0a388ad0c923b0c151820703fe098c0ec80a9070a0b4417a865f0d3a225c0ba84610616043a062c06901b6015406285f70c92313402a842302690ae60b7835c826b015409a834b03aa0a6c154c22102aa03ec3fe413581b601a402a80c5052e0a8c0fc869102520d5417a829b026a021415982a905261984221800b16620b12151c6490bee2d8209ac0db00b601541c2829b05ea19242fb8ec30d220744184831d19be2d840fc81ff026a02d423888950556023404584290cc104d614d8175026a062607d8880826b02a42718031021f049c08781b308de2d440c48134821f130c08740c582520314128835508460a660d4839f043e075414d822102aa03ec00f41a985f60c540e840c5915a087c0d481c1039e02d411783a30e2204a40624297903a0d2c0ec4147843e1c441cd406981b601a40a380db00b600cc28e820315dd051e02a805b01b606f428e8297028e21641b782f51b5222b410f839a828f015402d80db0a3a0dbc6d4814711590a5e0de805501b60a5c43088150f9d0a5e1a8889b103a1f3a135c22f0d5d098e2118398837b00cc2e040c5843e031404886d3039e07420d7c1cb0353087c05f41a796c6168c35d8c7b11c905c610a817104aa0f0a0c7c7110189047e0e083e08237) (ReplayFast.packedGroup 6 0x134c000420787120002101c589000107fe4678000827b04f400041f1916600020f3c44b00010786305800083a71d7c0004047808e00020e3c337000106f63808000836b116c00041b188fe00020d4c89d0001069e0038978825b04b4000419598ce00020c8c8430001062e3aa8000831320f4000407980f200020bfcee1000105de6b0800082cf11ec00041618f9200020a9c77d000104ee4f880008273001c20c413594a60002098c655000104962c18000823b16cc000410f8b5a0002083c56b0001040e1e6800081cf0f4c00040dd8b5e000206dc5b1000103662da8000818b16dc00040b38b1a000204ac64b0001021e30b800081070f1c00040778c320002039c50704da0f9a033c001027a16d41bc8d6080af000410a813d008e192c113827703ba062c1e1404b800204f4511844b0ebe04d201fc211025e127c204402b84120072010c0010ea6011c325871103221aba004ca150001001e2ca800080072334372830b14f100060048da7000200ac0018001000b009c2dd4003806602ba000c001074e036c001800506e6226a002c04b0009000e000800501b6104c20583a7000e000c4168c7d113617fc1018932800b00ac3848001119a00ac37283ad07560c2c365400180561c240de800909c61b9406d800506520e1400085ff040636e401f82a300421c947568a011b9a019c32789710fa6319415b8bf48043036c2ff8203007e01cc626400180561c240de800909c61b940028329070a036c010857d0bca3b740418a0100960004293805712e1000606d802b001206f42be86e50bca3b74384838501061c9432786411d5a01dc456871109c6124c397879d0f4a1f1c0f885290002019c5d280d9064a07e4062404b809606f2000c57d00020eec13f408381b600ac004857d0dca179476e870909c6144c28c80730e4e29040d881ff032a0fb406e886915b2398c33987b880e7002428c851301b6191c0b38723010e1cba010c1bd000a04a40108073103900860158009037a1c2427186e501b600141c2802101061c9475688ad0c82193c388804b012a17f4059806701b203141878a88818b0acc155808b051e1ff2059c35919bd0256004802b012a0e3a025c12900e5008606d802b001206f438484e30dca001419483850a26012c01080b3146e03142bf85a303fe081c0ca83ed01ba2b6473188d9036618e206ec00909c600ac2948559021e35b2062c02b00121464289870909c61b943b4872f0f6a031456c8e63188e0dfa062c7c70056002406d80b3146e138c29485570ab203141ef889f07e62d84098859b032a03746c340b380121464289802b0e121b9406d86490c8e059c5a48095818a227a010c0db005600240de85190a261c2427186e506520e142f085f70bfa227c0598a37018a380456c8e631692199c2bf861f004202541de85a7032a0fb40bf88d91b0e037441340958f861f043bc817f012a12c2010c02101a303cc3fe40c5801200ac291852916522292059c0db0e461674193404b80560024271834b07ca012c14440738696039c2104005818a00ac38481bd0012138c37280db070a07640028a030bee192404182370f460fb403a86f8800b00ac004870909c61b9406d805102fa0c2c66f80050afa01dc0d486cb00e6144c28c8265148207fc6b68103062604c43b282310ab21f4c339886880e70c2c015870901b61b94004857d0d96138c0d48cdf02fa2cf475680670c9e040c18984990eca08c43e9400580120014039851301b617f401580090616337c0be80510e12138c372898103fe165c36580b31ad901ce06d802b167a16744c0400580e6036c01580090616337c0be80510dca079c083800505e2019e06d802b00121c2459e8ead0c9e019a002c0090056001408180d106f62412083c30b0056036c0f3800919be05f408e85130a321c8c0838b60823b036c01580090616337c38484e30dca2cf4756864f00ce105c081879d02622354482407381b600ac004830b19be05f4028870909c61b942fb8649046e1e8c03982a3020f07fc08340c5805606f406d80090bfe138c1c282031b7207641518a03161624740628dcd0a26146439181a6820f0024271802b020e02ce0818131120a04cc0d980b2820f036c47287bd0b4104060e081cf0cbe02d423882b9055d01ce01587090012036c3248469046e00c43d180a300e61a6a07bc2fd0d220a2206ac0fb01e6218a053c1cb0425029632f8153053d020e01587091676036a004c00901b632a406a80330012029c01580af01ee13cc47380a5010503de05380db001202246cc40a781aa00cc05340d582c20022069c329070a0c545c183490ce2088c52f40a78012036c2ff8203014a32bc053811d07d2213c12680fb01e607a2053c0db001232bc0528165014e21cc060c75304f1029e0b2800904f21d4c0418926814b0efc004408381b6080c0378043064a036c2ff82030d8e16941d38eaf00de05441dd82b7174a0bda004c02b01b60024052808315c22262041c08301ee0022041c08309e6029400480db0182029c3c580d30f220aa2069c6d70e36355a053c0a510b2002401580db103a03041c280770bee1b9404184f30c921c2444b80310d1610544524083814a00243488295113e216401580db0c921c241c2881d0072188c52c8b3d01a601dc04184e7114a029c44b848701aa)) (q (ReplayFast.packedGroup 6 0x1c0058021020e049400581d5000e121c79e8007090e04f46424021827a09dc24383150052007624f881f02a6091c10785070039002e0058861000e009c4718c7d1136008401d8047874e0ea447c803900e90086005800710c2009c4718c7d11360e9c1d4804b09c601d447c401f83f20362005c007003e002c0578c7d10b22054010887308e61702005c027003e02a4003803b0016239c0238251046a06f40ff827f115a199c13a83e30c82180427384ec808f001c076835706de215416b400b815200ec01c8709004e121c09e8c7d0042028c0238641020e049451b836f02ae0a8400b80fb01e630640318271062e091c10781f7013a0a940054063875e109c3fe852514ee05446dd80ff0212034a023c487027a09dc18a804706de0c9c0fc80d9020606c40bc812b0d8a29c2023c13d007609dc079812b027a0c5463e8487075e1ff43fb80d914ee07e407f806e8077020c11c81e703c213cc0648257020e049410b82b100f1007e00f8b4f0b81007e01381ed000e31f4013804b175e121c09e8da7003e190404a8107024a2cf40518519054200ec27d81791f0500ee07d86411f5a1c2401380a9000e0ca424e80470076018c0d44047890e0064138403b8f761ff45c18fbb07da34aa00fcda70096001c09e827700760f8c023828901e60c5463e801f090e04f406c83af00a6091c039404781e606d201dc13d000e09dc6d38c7d0096021c01d804701e6007e10781f90ffa007c3fb8bf70202315a031c0f3084d011e09e8315162606c406c403b890e04f402381dd046e018c06e820f0bae00ec04f8176810f04f418a8b130512011c0d880dc80df2b04037404b800e121c04381e103ce08e409e804b020e0494107821710d60ac45768168810f020c0138257010e16ec1b780ec810f001c0e9828903c2085c107881f0472049408381d303ce121c09e8b4f05620f9412483c106761b8203ac6071911001e03a8215000e23344308b1d074e0ea409e81e1046e23e401c89130c020fd402f889b04061cf401a813502920e9203ac003000d009604381e2800f00940fc800700020a7c1aa80751302237c4128093112e232c239842a80eb04f402381dd044e06ec03a8301018d00960038001023a024c4658825046e009446f810f08e6225a08ec007000208dc08e835309de05541b7812f01da009c40a8ab0825f078410a813d040604d470c8035047a084424f803f025e2d1c21341558002001c08e85c1004e03ba08ec1fd0049043e10a813d040604d401a8a55007d009612c81e1042a04f41f281b906aa0f8c101813504ae03cc1e0823d075d001e00080071b4e009410782171102055418e81d506c100960f088d10716024c465885d1b4e085409e823711be1804234802506aa225c1c183b701b219043f082d104c5009613f802504ad03be14d82d6800f2c740034075842e083c14f8215027a223c1d881a901ba05dc1048255030a05c2014c1d50dc1001e00081e1175e085409e823713060dbc2e080fb01e607a400380a3005203bc03a8177021e0ebc1048255052101d606c81c70c821fdc3fe803100ea29dc48e806b098503be1088791084d00a608e803501ce084424f863c800f04f4101813504ae03cc01a83af04221e42000c007000200a427a808901de232c4128033146e23a4320827f112d03be0ae830b01de2874105415d84060a74076402980a2001e00080af004e08aa000c029000e057446f882500660dbc2398001112d05760a5800681df07e45868032814731fc16288ac800304f41018001146d01465a78032806b04740c881768053001c023813d012a08dc13b80dd041e00d200cc71b0485001e00381f91b46001c10781f91302026a003c2b7054e1c240778355058607940ef815d0bc207640958641021e09c400c849f146212b42e084d101462604018838501520a24028817d00ea22e4014800702bd057615b82a701de0b0c0f283550e1204f4105811d02d619041db8019058a28c402880a3802e106a028c0310512014445c84df08d2057405183f316a22f8a162cc7f081d0066008801903d21c9a161c36f03b22ba428f8b1b07e20afe0fe889683cb0adc13682a701de0afc2f08385027a036432082a101e602a40f28525135a170404d80fb061626043fe881b0216356a0f2c355051222e42e0809b01f6138423480a300ea014401881e50ff90afe09e811d04db039c07983ae81df04f4101813504fe0bd412b81910c8203bc1d78d9d01e503be10180ef1162358c13642a7810608e40f081e704ae041c09282a7041e085c1aa82b100f213cc15cc28907350ac641983b1056208c215bc021046e083c023813d012a037401d82b1969e03ca124c487027a0f041b282490c7609b2000c2d90001056e5e58000800f001c0ad41dd83ba0002157ca57000102f605e8000838b071400041eb83d60002032c065000104ae0958000804b009400042a991d60002151c3db00010326064800080a7014c0004217842e000214fc82b00010a561c38000850b001c1fb40b98172000213fc8b5000109de462800084e71fc400042718f9600020a7c14f000105ae0b58000841f083c000426590da000212bc82300010936163800084870bbc00042399446000211bc277000108d620880008463183c0004229800e2d7a110c0070eb9084e31780008417) (q (ReplayFast.packedGroup 6 0xdbc28e847301be34b46a58ac7003e02c444b86bf07de033200ec0010bd600241c288f911a2227c2398049045a390458c866f0306214428680b71f7609740e8864103f21b7406d4015853e0bd4032836f0a3a1cac320801d0d55001e00080570d22000c0048385175e076421e800706aa00f401884690076369c00a403b8002217442c8d1f045a390458c89510075005600081d9001210f40038031000211a40ec800900aa225c40683831a3a0edc46b8001040a17ac0ea806f0c82041c092869b002a302a037c0c5020207e41cc82d117ed01560008469001217ac21e83850ee600d4452820503aa098c168865f0d3e0914137403180120e1443288d1006a227a003cda700de001c2e04015849609ba003c1d9002a07540388107024a001c6054015800211a412885eb070a075403886410fc200c434d866700aa148c1f7801511821b4c05b81d080ab000423485eb1a1e01542af40718f220bd414f82b302b2022c0ad83af01b101be17a800903aa01bc0838125000e31a2037c791053e0acc0ac808b0fed01960e586aa80af000c02b8065001a01ae1a6806a80cb015c001806f1636000c02b806f043e019404a871106de1474515832103f2170c17f40658002087c0048351004a0c0c0328281045e2a32037c001025200241c28a03035e078c42788ad124e028c7208049045a137c58c82c1030602ec1c088510f6e2aec23587e307b2044a032c21f06a20c0c1d040579b4e0004001805700122ebc1c2806f04a201944938873007a0a840048baf005e09b40fa80c501ba07e436e82990332070a037c1f5031e22b2032c21f012a1c441cf8199023e08bc3598bdd04bd015e6d38009175e000c1c28a0303b200844568913006a21ca010c14706aa0094032401d855611c45464003800601cc00e807100060004376866d001217b475a870902d238043d180210142247c41f8cf10d261914693402180021bb43368e010a461a441448009175e2d3c1f287090f46013424e8703099e03fc19e81230cbe0e7c08f82b500a6015c6938641004201ba02bc0010dda19b4700852d044a17b475a8865106a227c02b8bcf0c8a1f4a038c00300e201ce5a780a680e3000400e800900e200f46d3806980d223f450e802e80e32d3c001801d012a01bc038800909f6025407d812b00f901c604a8021012a04aa010c00901f61c0c2e080f30fee0ebc0ad8a7700be008418a8c1e80df04ac07d80d0805f02cc10780da803b0074001834b0d220a245a783e4803b0024001800d0696078c0128303005e000414f818b0262025415480e700f602ac5224003969e00cc0018b4f06aa00741758711023e0a241ce401d85720254080801c80072d3c00180f70006078c0e583dc800701bc5a786910512024414f811f000605bc44a406f969e00940f1806580020c0c004809503160a7c15980e705560214216807b04f900a6018812680130024032828d000200a40328083040e08c40e28295029e17ac373806f03b224b4239406f840e0afa016cb8f0726170a004c001001202b4032802909e608c4041826509420f2401683ff08ee02f47c140378106099436d84a1079200dc06c836f036d01ae00081f503aa22aa033c20f032901966d3802880c7096413c82eb0cbe096c183811704bd00a6014808309e6032417084ac805300cc01440598f9a09ac05a405182360d2c11f811f12861ea4144403b8306214201ac0010dce17cc48e806b045a012458c8e41062611840c184c30ec21d8c02c81b30f6209843518673070100a6014803b00a200d202bc00103462882028c0830302071a025c915000100d600086e7006a0ca41c280fb01e6170460c881f083a1ff421383b10be62fe4025870907da014440d870309d20682028c0010dce067c3218a68809707d418a878b03aa3b5201dc083007613446818964807700a4041803b041e071c00381948077035400086e701f6026c079830b13020e943fe820103f6356c4ca8bf900920b04261403589c60352014c07701060a7c09d82730322031436786d50dba001c76a402181ba03642f08bde803f227c6d888ac8027059c009401d814a0e6200cc753017d001e086841b0007073c0e081748003000c0008215027a0c540bc81d50dc2007405e8277020e004a001c001000e000c00f84f501120084076800709ea085409e80190052041c0928f82805304f4003821509ea006413b813f02ee03640e381f9103e3a041578c0a8033127c0a4801901f2109a010c2150069007e0008003004213bc10a803501ca0dac0ea8215000e04f414d802904ee04fc40f86e1061229541908177003d00d609e8203026a0a7c12b873d006a05241d74021837a074c02b4003842a001c00181d7001709640ed400380060dbc01980068007000c0058007027a07543c8802100520f8c13b8f09162500860018215000e04f40ea8791005209dc010881f03f2367c37040298c8202043954021842a04f413b80670292109a005c215000e04f40f381e1111e083c10b8e6880070854003813d06a2080c09a829f05ea00d4141827b093e08440388241047a1b8405a8a8d084e03ac0748253032d000600380010006121c09e800b09ea0224010806501da39fc3208277062a00740bf86e08043001c10382391d0a03b2005c051000d000e000867d000d00060018000800f) (ReplayFast.packedGroup 6 0xf640d682dd0a5e0edc000800311c61a4404a81a706de019c00182d680271c0c016400f800602bc0068007000600043488025038a00242f8804d012a062c05c829f05f200bc1db80e701b60ebc2bd8977071a0b7472d8f18801b000c05780270017000c0f64007800600040578007038a00e4004800b001a0e341ec800f01260dd437b400f8006000446586811131003600180af004e000c27388cb06160224191400b8002000c0578007038a00242f8835300160e34000818b02620edc02782dc8017001c000849d09ce071402680b91a19001e0018353015e0a1c00380270006138c46588e3105200d444c40098006009c473400780021a440128189025a062c17c8441019d000e0018007043a000c003800d0686000400585eb0012000c0038011001e0dbc69683cb009a0cac00e8013002a11cc014883e802700041b788591136004c452400f801a002c34880070006018c000400d8002002c0048003000e0134006836f079634b4195800f002e07f442e401780020dbc0fe88cd11ae004e1918add0d9207ba007c1fd11a100360018017000e0182005c0090006001c006801303ea003c493887302a20664005400f83ea096400740138006001c006825106aa09641f2806d16350046000804d065626b2006c8ad0006001c12c800d03ea003e145800e801b000c00388ad001a0afc010400d812a0964012812d01720a7c244805904b609a436a80da800f001c00680030002004433685f304a21b9c0048eb500660dbc00f847300621364014401180021c242f986e7001200cc1b78a371a922ba400c884f124e244c5c28229034e1fcc75d873307b2061c2994007800200342f98009002a001c25789ad002200a42398012805300040208043019620d2009c001001200341288015000e00443368709184a14bc29886e71be61a4401e8371095e26b40018385002600a40ab83d91a42388c4a9804111b100a60b3802880271c243948d2d01fa28da008c0010012001c25789ad001a00542f987090dce00441b78a370e52352421d8139034e08a40d28629008a3aec399886502f62e1429884b51cc2172a008c001001200341288003002200f403440118ea61c4413c4007800200240068251002a1c2400180070d220dc4612803d0a460044009836f0061004e2918691009206043c58dbb002600a60a980f30839004634881d911ae11cc02440078002000c004804d0022001c2688039135a21cc24e8acd0ea60abc29c81111005001e0008011001a000c004804d000e00a44a4870310e600b6597892080531c4404a8753062a0e6c05f800f00a600b40cc84710cae07e410b835d0d9a070c0714015808e2182008c00d04a2000c004835500da252458d81650075001e000800d04a217cc37380030012219447c8927123e1d4c3888097000e09e41b78da50a2e28dc1918c4718ba08a436381cc800f000438180090e121b9c02680070e6d00360018011001a075c00a80010bd619b437380090e121aac44f84d907b22dd471185c9065a225c1a689d28033075c00c400d8002002400884af135a1b9c1c2800d0cda17ac75a8029113e207442c8ebb07b234cc71181931df2172408581090b0a0af411981270f3e19343ce4029800200440068009000619b4014836f130606fc00088d11d4e064a014c001001212bc4d68709184a14c4297866d0dce17ac75d82f51d6a0e1400b839908420a5c014885d11a20f6471181930b9204142c282bd03e623640618dd28053000400b866d05ea0e6414b8709053e17ac004838500521904322864d0566046439787d1011a1f04574815707b211b4142400d8002002400888ad001a0dbc025889f11362ba451b81a50a2e147c09c404b8e2202540018753001200940c5812d053e1abc244800101ce0aa403d805d015500460018011009600cc1b78051113600c2028c1d70d5500c600087090cda1b9c75d8c251a9234b41e5803080970044001804b0002229433687091be621a40c3805103fa06fc46b405180020e1445282f5053e20fc2f5866d002e108446b80290c820acc1558071011a0a4c38d8dba8097012c00880010006002402680010e121274273866d10d2148c26386a901c20f22025c0010006004433686910e1221a42918049802e0024273849d00760abc2b882fb091d00ee000804d09ce127415786a900fa05847c1853909662b3436680988063061c5f340118006004400ac1d7003222b2008c001115a1c440018753001201340088039135a216401280b9053e0a8c25982a90a72200a008c001001a22b40018009002a247c45285f100210056000800d000622b4004804d002a17c4008889b0e120dbc5748a3703fa352444b822909ce0634566401180021c4404a8753004a062c096829f0d5e0a8c1db845f09120fe4027813104fa0d2c21682cd049e0ab4008808e802b1d4c004889f06de04b40fe83230912058c468400d915a1c4400180c0800f148c2594003800e000c006806b0029007e004801d91f220d4239889e802b369c000800900ae0034348803d000e000c348800103ea00240ea83150302051432b878b0f22012c1e781d10026048408f865f010a01fc20e848b01ad003600380570d22000c1a5805b000e003402840078002015c34880030012001c00a803d03b2007426f8033000210f40ec85eb0d22)))) (q (q (ReplayFast.packedGroup 4 0x134473800f119636ac6f488ed07b20c8c36385c700230a3c11182ba801f052c002400d800a000c44c8b150476232a005c00502822342004c0051b4e00ca003c129000b000400680090dce001c002836d0026218440a800b0bd62ac423988591a9234b41e5872f0f420c9c007804d10ca0cac43583d902860834363899c801f001c11881eb001d002e001800100262054430800700120db400686e7000a13bc0e281bb0022219400d85f110d60f640058d4910b2069c5c28219145e143a009c027000d003e14f808300ee0312006cda7001300242e0400b83160b3c0964009800e00140b6400780060024003882911c611cc001800110be002400580070bd620a4471836f13060c8c186830f064e34b46a483cb04421e0401b802301ea1e3401c88e7026e04cc16e819b02290026002800301dd001e0018009000e23d442f8005001606ec0e2801b0072239c47680010006217c44c8e27119617cc002835706810026001800111ea0be414f8025000e0254002818901b60134473857b1b4e06ec19581730d5d001e00185ba800b000c057802700060004057800711ea001433688e31b4e0dbc0188323006e1b1c0c98008800b000c05780030009001e0018007015e00340078357004e000c00081c50dda00242f8804d0e12226402f8013071a) (ReplayFast.packedGroup 3 0x56c00484f50e4e07c43208213095a036c1db803d0016004c13384d907b233540c9401380060014000800d000e00cc1b4832703f203e40f882130bd62c5434880f102b60c8c36187270c82036c01e800b001213d425683af1a920f2c69686e70d8e3b7418682df119a1cbc4a7817f04861e840bd892b040a08cc78c8930800f000c0028007000200cc00683690dce002427781c5009a004c44d8613113e0c8c58a86c3112e352421a801587b2069a009c005004a00cc006836901e203e40ad83230d861c9c193864103f2036a006c0050006000410d81c901f200cc00685f31052238c373800909ea022423984ef038a)) (q (ReplayFast.packedGroup 2 0xc8c18486c3064e07e40f880d9055e0ebc00880151a92004a00ac005001213d415781f5007e00ac12640138002233400a88d68023234419c81f50dc1002e00085f30dce0c8c18486c71dba0c9c47481f9029a00441d24007800600140008033001a0da4003832703f217ac19186c70d862c5434880f101f2) (q (ReplayFast.packedGroup 1 0x1b1c0ce81ab1dba370c0bd84550cda3ad44744003800a000c000800909de0714026800d006603e4078800706d2002c1958095001e17cc0ad86e709ea) (ReplayFast.packedGroup 0 0xa0004373800d0066001c2f9800305b60dac19189830722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470910 : (runProg 6 (evenMask 217) (s2470910,get4 s2470910 0) p2470910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h26 h28 h58 h60 h62 h64 h74 h93 h94 h95 h106 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470910 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z878 26),Z1867,(R u60 Z2664 60)⟩,⟨⟨Z247,Z3967,Z247,Z247⟩,Z1021,Z2053,Z2837⟩,⟨⟨Z494,Z4084,Z494,Z494⟩,Z1225,(R u37 Z2281 37),(R u121 Z3040 121)⟩,⟨(R u7 Z720 7),(R Z1577 u29 29),(R u57 Z2497 57),Z3386⟩⟩,⟨⟨⟨Z35,(R Z3901 u22 22),Z35,Z35⟩,(R Z916 u90 90),(R u101 Z1892 101),(R Z2698 u124 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3988,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1106,(R u121 (R u106 Z2100 106) 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z535,Z4107,Z535,Z535⟩,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R Z2351 u42 42),(R u62 Z3168 62)⟩,⟨Z765,(R Z1657 u95 95),(R (R Z2562 u58 58) u178 178),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u101 Z1932 101),Z2753⟩,⟨⟨(R u7 Z342 7),(R Z4010 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1149 7),Z2203,(R u57 Z2924 57)⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,(R Z1389 u95 95),Z2415,Z3258⟩,⟨Z787,(R u106 Z1749 106),Z2613,Z3635⟩⟩,⟨⟨⟨Z162,Z3946,Z162,Z162⟩,(R (R Z995 u28 28) u148 148),Z2022,(R Z2800 u126 126)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4049,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1203 u22 22),Z2241,(R (R u121 Z2945 121) u122 122)⟩,⟨Z652,(R (R (R u93 Z1496 93) u94 94) u95 95),(R (R Z2458 u64 64) u176 176),Z3319⟩,⟨(R u1 Z814 1),Z1799,Z2647,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z887 u22 22),(R u37 Z1873 37),Z2674⟩,⟨⟨Z289,Z3972,Z289,Z289⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2057,Z2850⟩,⟨⟨Z500,Z4090,Z500,Z500⟩,Z1235,(R u101 Z2316 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z728 u143 143),Z1609,(R u121 Z2516 121),Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3909,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u101 Z1899 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z322 71),Z3993,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1123 u94 94),(R u106 (R u74 Z2152 74) 106),Z2903⟩,⟨⟨Z546,Z4113,Z546,Z546⟩,Z1341,Z2388,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3928,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,(R u101 Z1938 101),(R u62 Z2764 62)⟩,⟨⟨(R u71 Z364 71),(R Z4016 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1167 71),Z2219,(R u57 Z2928 57)⟩,⟨⟨Z592,Z4143,Z592,Z592⟩,(R Z1393 u95 95),Z2424,(R Z3262 u95 95)⟩,⟨Z795,(R u106 Z1753 106),(R Z2619 u179 179),Z3647⟩⟩,⟨⟨⟨Z180,Z3950,Z180,Z180⟩,Z1000,Z2028,Z2807⟩,⟨⟨(R u65 Z427 65),Z4068,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1209,(R u106 Z2251 106),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z676 u142 142),(R u26 Z1512 26),Z2468,Z3324⟩,⟨(R u65 Z840 65),Z1818,Z2651,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R u37 Z1880 37),Z2680⟩,⟨⟨(R Z296 u69 69),Z3976,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1056,Z2061,Z2859⟩,⟨⟨Z514,Z4094,Z514,Z514⟩,(R u57 Z1250 57),(R Z2325 u110 110),(R u57 Z3117 57)⟩,⟨(R u71 Z742 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3913,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u37 Z1906 37),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z331 71),(R Z4000 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1127 u94 94),Z2183,Z2908⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4119,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,(R (R Z1362 u28 28) u155 155),Z2401,Z3231⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3608⟩⟩,⟨⟨⟨Z153,Z3932,Z153,Z153⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R Z2776 u22 22)⟩,⟨⟨(R u71 Z368 71),Z4038,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,Z2223,(R u121 Z2937 121)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4149,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1437,Z2434,Z3300⟩,⟨Z799,Z1757,Z2638,Z3665⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,Z1008,Z2033,Z2815⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4073,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,Z1215,Z2258,(R u57 Z3012 57)⟩,⟨(R u74 Z683 74),Z1558,(R Z2483 u110 110),Z3351⟩,⟨(R u65 Z851 65),Z1836,(R u60 Z2655 60),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z911 u90 90),(R u37 (R Z1888 u5 5) 37),Z2689⟩,⟨⟨(R u7 Z306 7),Z3984,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1067 93),(R u57 Z2083 57),Z2875⟩,⟨⟨Z523,Z4102,Z523,Z523⟩,(R u121 Z1277 121),(R u62 Z2343 62),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z758,(R (R Z1653 u94 94) u95 95),Z2548,Z3488⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3918,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z944,(R u37 Z1911 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z337 7),(R Z4005 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1137 7),(R Z2193 u171 171),(R u57 Z2919 57)⟩,⟨⟨(R u74 Z573 74),Z4123,(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R Z1366 u28 28) u155 155),Z2409,(R (R Z3235 u64 64) u191 191)⟩,⟨Z779,Z1724,Z2594,Z3612⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,Z982,(R u101 (R u71 Z1997 71) 101),Z2791⟩,⟨⟨Z387,Z4043,Z387,Z387⟩,Z1199,(R u60 Z2231 60),(R u121 Z2941 121)⟩,⟨⟨(R u93 Z637 93),Z4157,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u93 Z1490 93),Z2439,(R (R Z3313 u124 124) u126 126)⟩,⟨Z804,Z1773,Z2643,Z3689⟩⟩,⟨⟨⟨Z188,(R Z3961 u22 22),Z188,Z188⟩,Z1017,Z2049,Z2829⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4079,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,Z1221,Z2267,(R u121 Z3036 121)⟩,⟨(R u7 Z713 7),Z1563,(R Z2487 u110 110),Z3359⟩,⟨Z864,(R Z1844 u164 164),Z2659,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z879 26),Z1868,(R u60 Z2665 60)⟩,⟨⟨Z285,Z3968,Z285,Z285⟩,Z1022,Z2054,Z2839⟩,⟨⟨Z496,Z4087,Z496,Z496⟩,Z1226,(R u37 Z2287 37),(R u121 Z3041 121)⟩,⟨(R u7 Z722 7),(R Z1579 u29 29),(R u57 Z2499 57),Z3388⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3902 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u101 Z1895 101),(R Z2699 u124 124)⟩,⟨⟨(R u71 Z319 71),Z3989,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1109,(R u121 Z2102 121),Z2892⟩,⟨⟨Z538,Z4108,Z538,Z538⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2382,(R u62 Z3178 62)⟩,⟨Z768,(R Z1658 u94 94),(R (R Z2563 u58 58) u178 178),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R u101 Z1934 101),Z2754⟩,⟨⟨(R u7 Z343 7),(R Z4011 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1151 u151 151),Z2214,(R u57 Z2925 57)⟩,⟨⟨Z580,Z4140,Z580,Z580⟩,(R Z1390 u95 95),Z2418,(R Z3259 u95 95)⟩,⟨Z788,Z1750,(R Z2615 u179 179),Z3641⟩⟩,⟨⟨⟨Z163,Z3947,Z163,Z163⟩,(R (R Z996 u28 28) u148 148),Z2023,(R Z2803 u126 126)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4065,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R Z1205 u22 22),(R u60 Z2242 60),Z2999⟩,⟨Z668,(R (R (R u93 Z1497 93) u94 94) u95 95),(R (R Z2460 u64 64) u176 176),Z3321⟩,⟨(R u1 Z819 1),Z1813,Z2648,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,(R u37 Z1874 37),Z2676⟩,⟨⟨Z290,Z3973,Z290,Z290⟩,Z1050,Z2058,Z2855⟩,⟨⟨Z503,Z4091,Z503,Z503⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2317 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z733 71),Z1614,(R u121 Z2519 121),Z3427⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3910,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z924,(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z327 71),Z3994,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1124 u94 94),(R u106 (R u74 Z2158 74) 106),Z2904⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1353,Z2389,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z772,(R u37 (R u1 Z1677 1) 37),Z2573,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,(R Z1957 u110 110),Z2765⟩,⟨⟨(R u71 Z365 71),Z4035,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2220,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z597,Z4146,Z597,Z597⟩,Z1425,Z2427,(R Z3263 u95 95)⟩,⟨Z796,Z1754,(R Z2620 u179 179),Z3651⟩⟩,⟨⟨⟨Z181,Z3952,Z181,Z181⟩,Z1001,Z2029,Z2808⟩,⟨⟨(R u65 Z430 65),Z4069,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1210,(R u106 Z2253 106),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z678 u10 10) u142 142),(R u62 (R u26 Z1513 26) 62),Z2469,Z3325⟩,⟨(R u65 Z843 65),Z1819,(R u60 Z2652 60),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,(R u37 Z1882 37),Z2683⟩,⟨⟨(R u7 Z303 7),Z3979,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u93 Z1058 93),Z2064,Z2862⟩,⟨⟨Z515,Z4095,Z515,Z515⟩,(R u57 Z1251 57),(R u62 Z2332 62),(R u121 Z3142 121)⟩,⟨(R u71 Z746 71),Z1649,(R u121 Z2532 121),Z3446⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3914,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z938,(R u37 Z1907 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z332 71),(R Z4002 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1128 u94 94),Z2185,Z2909⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4120,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R (R Z1363 u28 28) u155 155),Z2404,(R (R Z3232 u64 64) u191 191)⟩,⟨Z776,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3609⟩⟩,⟨⟨⟨Z155,Z3937,Z155,Z155⟩,Z971,(R u37 (R u7 Z1973 7) 37),Z2780⟩,⟨⟨(R u71 Z369 71),Z4039,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1187,Z2228,(R u121 Z2938 121)⟩,⟨⟨(R u93 Z628 93),Z4152,(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R Z1443 u90 90) u124 124),Z2435,Z3310⟩,⟨Z800,(R u106 Z1758 106),Z2639,Z3666⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,Z1009,Z2034,Z2817⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4074,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,Z1217,(R u106 Z2260 106),(R u57 Z3013 57)⟩,⟨(R (R Z702 u94 94) u110 110),Z1559,(R Z2484 u110 110),Z3352⟩,⟨(R u65 Z853 65),(R Z1839 u164 164),(R u60 Z2656 60),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z912 u90 90),(R u101 Z1889 101),Z2692⟩,⟨⟨(R u7 Z314 7),Z3985,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1072 u69 69),(R Z2086 u42 42),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z525,Z4103,Z525,Z525⟩,(R u121 (R u93 Z1279 93) 121),Z2344,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z759,(R (R Z1654 u94 94) u95 95),Z2551,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3919,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,(R u37 Z1913 37),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z339 7),(R Z4006 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1139 7),(R Z2194 u171 171),(R u57 Z2920 57)⟩,⟨⟨(R u74 Z574 74),Z4124,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1369,Z2411,(R (R Z3236 u64 64) u191 191)⟩,⟨Z780,Z1728,Z2600,Z3613⟩⟩,⟨⟨⟨Z159,(R Z3941 u22 22),Z159,Z159⟩,(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),Z2792⟩,⟨⟨(R u1 Z401 1),Z4044,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1200,Z2232,(R u121 Z2942 121)⟩,⟨⟨(R u93 Z641 93),Z4158,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u93 Z1493 93),Z2444,(R (R Z3316 u124 124) u126 126)⟩,⟨Z805,Z1787,Z2644,Z3690⟩⟩,⟨⟨⟨Z189,Z3963,Z189,Z189⟩,Z1018,Z2050,Z2830⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4080,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,Z1222,(R Z2274 u124 124),(R u121 Z3037 121)⟩,⟨(R u7 Z714 7),Z1571,Z2488,Z3382⟩,⟨(R u26 Z866 26),Z1851,Z2660,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,Z880,Z1869,Z2666⟩,⟨⟨Z287,Z3969,Z287,Z287⟩,Z1023,Z2055,Z2841⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,Z1227,(R Z2299 u173 173),(R Z3050 u124 124)⟩,⟨(R u7 Z723 7),Z1606,(R u57 Z2503 57),Z3390⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,Z919,(R u101 Z1896 101),Z2700⟩,⟨⟨(R u71 Z320 71),Z3991,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1112,(R u121 Z2106 121),Z2896⟩,⟨⟨Z540,Z4109,Z540,Z540⟩,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2383,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z769,Z1659,(R (R Z2565 u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,(R u101 Z1935 101),(R u62 Z2755 62)⟩,⟨⟨(R u7 Z344 7),(R Z4012 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1161 71),Z2217,(R u57 Z2926 57)⟩,⟨⟨Z581,Z4141,Z581,Z581⟩,Z1391,Z2420,(R Z3260 u95 95)⟩,⟨Z790,Z1751,(R Z2616 u179 179),Z3644⟩⟩,⟨⟨⟨Z164,Z3948,Z164,Z164⟩,Z997,Z2025,(R Z2804 u126 126)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4066,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R Z1206 u22 22),(R u60 Z2243 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z673 u10 10) u142 142),(R (R u93 Z1498 93) u94 94),(R (R Z2461 u64 64) u176 176),Z3322⟩,⟨(R u1 Z821 1),Z1814,(R u60 Z2649 60),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,(R u37 Z1875 37),Z2677⟩,⟨⟨Z293,Z3974,Z293,Z293⟩,(R u93 Z1051 93),Z2059,Z2856⟩,⟨⟨Z509,Z4092,Z509,Z509⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2320 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z736 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3430⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3911,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z926,(R u101 (R Z1904 u69 69) 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z328 71),Z3995,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,(R (R (R u106 Z2164 106) u110 110) u122 122),Z2906⟩,⟨⟨Z553,Z4117,Z553,Z553⟩,Z1358,Z2392,Z3211⟩,⟨Z773,(R u37 (R u1 Z1678 1) 37),Z2579,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,Z1958,(R u62 Z2767 62)⟩,⟨⟨(R u71 Z366 71),Z4036,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),Z2221,(R u121 Z2935 121)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1426,Z2430,Z3298⟩,⟨Z797,(R u106 Z1755 106),Z2626,Z3661⟩⟩,⟨⟨⟨Z182,Z3953,Z182,Z182⟩,Z1002,Z2030,Z2811⟩,⟨⟨(R u65 Z431 65),Z4071,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1212,Z2254,(R u57 Z3010 57)⟩,⟨(R u74 Z679 74),(R u62 Z1516 62),Z2470,Z3327⟩,⟨(R u65 Z847 65),Z1822,Z2653,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R u37 Z1883 37),Z2685⟩,⟨⟨(R u7 Z304 7),(R Z3980 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1060 93),(R u57 Z2076 57),Z2863⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,(R u121 (R u93 Z1274 93) 121),Z2333,(R u121 Z3143 121)⟩,⟨(R u71 Z749 71),Z1650,Z2541,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3915,(R u65 Z68 65),(R u65 Z68 65)⟩,Z940,(R u37 Z1908 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4003 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,Z2188,Z2910⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4121,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1364 u28 28) u155 155),Z2406,(R (R Z3233 u64 64) u191 191)⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3610⟩⟩,⟨⟨⟨Z156,Z3938,Z156,Z156⟩,Z973,(R u37 (R u7 Z1974 7) 37),Z2783⟩,⟨⟨(R u71 Z370 71),Z4040,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1189,(R u60 Z2229 60),(R u121 Z2939 121)⟩,⟨⟨(R u93 Z631 93),Z4153,(R u93 Z631 93),(R u93 Z631 93)⟩,(R (R Z1444 u90 90) u124 124),Z2436,(R (R Z3311 u124 124) u126 126)⟩,⟨Z801,Z1761,Z2641,Z3668⟩⟩,⟨⟨⟨Z186,Z3959,Z186,Z186⟩,Z1011,Z2035,Z2821⟩,⟨⟨(R u74 Z477 74),Z4075,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1219,(R u106 Z2262 106),(R u57 Z3014 57)⟩,⟨Z705,Z1560,(R Z2485 u110 110),Z3353⟩,⟨(R u65 Z856 65),(R Z1842 u164 164),Z2657,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3899,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z914 u90 90),(R u101 Z1890 101),(R Z2694 u124 124)⟩,⟨⟨(R u7 Z315 7),Z3986,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1103,(R u121 (R u106 Z2093 106) 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z526,Z4104,Z526,Z526⟩,(R u121 (R u93 Z1280 93) 121),(R u62 Z2345 62),(R u62 Z3166 62)⟩,⟨Z761,(R (R Z1655 u94 94) u95 95),Z2554,Z3496⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,Z947,(R u37 Z1915 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z340 7),(R Z4007 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R Z2195 u171 171),(R u57 Z2922 57)⟩,⟨⟨(R u74 Z576 74),Z4125,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1370,Z2412,Z3245⟩,⟨Z782,(R Z1734 u42 42),Z2606,Z3632⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2795⟩,⟨⟨(R u1 Z402 1),Z4045,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1201,(R u60 Z2233 60),(R u121 Z2943 121)⟩,⟨⟨(R u93 Z644 93),Z4161,(R u93 Z644 93),(R u93 Z644 93)⟩,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2450,Z3317⟩,⟨Z806,Z1788,Z2645,Z3691⟩⟩,⟨⟨⟨Z190,Z3965,Z190,Z190⟩,Z1019,Z2051,Z2833⟩,⟨⟨(R (R u74 Z487 74) u90 90),Z4082,(R (R u74 Z487 74) u90 90),(R (R u74 Z487 74) u90 90)⟩,Z1223,Z2276,(R u121 Z3038 121)⟩,⟨(R u7 Z716 7),Z1572,(R u57 Z2490 57),Z3384⟩,⟨Z868,Z1865,(R u60 Z2661 60),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u26 Z884 26),Z1870,(R u60 Z2667 60)⟩,⟨⟨Z288,Z3970,Z288,Z288⟩,Z1036,Z2056,Z2843⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,Z1228,(R u101 Z2313 101),Z3105⟩,⟨(R u7 Z725 7),Z1608,Z2511,Z3424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3906,(R u1 Z41 1),(R u1 Z41 1)⟩,Z921,(R u101 Z1898 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z321 71),Z3992,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1115,(R u121 Z2109 121),Z2899⟩,⟨⟨Z541,Z4110,Z541,Z541⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2385,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z770,(R u37 (R u1 Z1666 1) 37),(R (R Z2566 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R u101 Z1937 101),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z362 71),(R Z4013 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),Z2218,(R u57 Z2927 57)⟩,⟨⟨(R u74 Z587 74),Z4142,(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1392 u95 95),Z2421,(R Z3261 u95 95)⟩,⟨Z794,(R u106 Z1752 106),(R Z2618 u179 179),Z3645⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,Z999,Z2026,Z2806⟩,⟨⟨(R u65 Z424 65),Z4067,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1208 u22 22),(R u106 Z2250 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z675 u10 10) u142 142),(R (R u93 Z1499 93) u95 95),Z2466,Z3323⟩,⟨(R Z833 u145 145),Z1817,Z2650,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,(R u37 Z1879 37),Z2679⟩,⟨⟨(R Z295 u69 69),Z3975,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1054 93),Z2060,Z2858⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2322 101),(R u57 Z3116 57)⟩,⟨(R u71 Z740 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2525 121),Z3443⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3912,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z1905,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z330 71),Z3998,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1126 u94 94),Z2170,Z2907⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4118,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,Z1359,Z2394,Z3226⟩,⟨Z774,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3551⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z367 71),Z4037,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1177 u95 95),Z2222,(R u121 Z2936 121)⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z4148,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,Z1428,Z2432,Z3299⟩,⟨Z798,(R u106 Z1756 106),Z2630,Z3663⟩⟩,⟨⟨⟨Z183,Z3954,Z183,Z183⟩,Z1005,Z2031,Z2813⟩,⟨⟨(R u74 Z467 74),Z4072,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1213,Z2256,(R u57 Z3011 57)⟩,⟨Z680,(R u62 (R u26 Z1519 26) 62),(R Z2482 u110 110),Z3328⟩,⟨(R u65 Z849 65),Z1825,Z2654,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,(R u37 Z1885 37),Z2686⟩,⟨⟨(R u7 Z305 7),Z3982,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1064 93),(R u57 Z2080 57),Z2872⟩,⟨⟨Z522,Z4101,Z522,Z522⟩,(R u121 Z1276 121),(R u62 Z2339 62),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R Z754 u95 95),Z1651,Z2545,Z3471⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3916,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z943,(R u37 Z1910 37),(R u101 Z2734 101)⟩,⟨⟨Z334,(R Z4004 u22 22),Z334,Z334⟩,(R u7 Z1135 7),(R Z2191 u171 171),Z2911⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4122,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R (R Z1365 u28 28) u155 155),Z2408,(R (R Z3234 u64 64) u191 191)⟩,⟨Z778,Z1712,(R Z2593 u122 122),Z3611⟩⟩,⟨⟨⟨Z157,Z3939,Z157,Z157⟩,Z976,(R u101 (R u71 Z1988 71) 101),Z2786⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,Z1191,Z2230,(R u121 Z2940 121)⟩,⟨⟨(R u93 Z635 93),Z4154,(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R Z1446 u90 90) u124 124),Z2437,(R (R Z3312 u124 124) u126 126)⟩,⟨Z803,Z1765,Z2642,Z3670⟩⟩,⟨⟨⟨Z187,Z3960,Z187,Z187⟩,Z1016,Z2048,Z2824⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4078,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,Z1220,(R u106 Z2264 106),(R u57 Z3015 57)⟩,⟨(R u7 Z710 7),Z1562,Z2486,Z3357⟩,⟨Z859,(R Z1843 u164 164),(R u60 Z2658 60),Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z915 u90 90),(R u101 Z1891 101),(R Z2697 u124 124)⟩,⟨⟨(R u7 Z316 7),Z3987,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1105,(R u121 (R u106 Z2096 106) 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,(R u26 Z1293 26),(R u62 Z2349 62),(R u62 Z3167 62)⟩,⟨Z764,(R (R Z1656 u94 94) u95 95),Z2560,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R Z1931 u166 166),Z2748⟩,⟨⟨(R u7 Z341 7),(R Z4009 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),Z2202,(R u57 Z2923 57)⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,(R Z1388 u95 95),Z2414,Z3251⟩,⟨Z785,(R Z1737 u42 42),Z2607,Z3633⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,(R (R Z994 u28 28) u148 148),Z2011,Z2798⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4046,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1202,(R u60 Z2240 60),(R u121 Z2944 121)⟩,⟨⟨(R Z647 u69 69),Z4164,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R u93 Z1495 93) u94 94) u95 95),(R (R Z2456 u64 64) u176 176),Z3318⟩,⟨Z811,Z1791,Z2646,Z3694⟩⟩,⟨⟨⟨Z191,Z3966,Z191,Z191⟩,Z1020,Z2052,Z2834⟩,⟨⟨Z493,Z4083,Z493,Z493⟩,Z1224,(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨(R u7 Z719 7),(R Z1574 u29 29),(R u57 Z2493 57),Z3385⟩,⟨(R u26 Z873 26),Z1866,(R u60 Z2662 60),Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470910 ok2470910)
