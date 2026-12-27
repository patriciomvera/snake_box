import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11275567144) (lf 155653) (lf 155653)) (lf 15235113123) (lf 96114251522628260181950494) (lf 15906480301)) (node (node (lf 147335631970308) (lf 139650191573046) (lf 147335631970308) (lf 147335631970308)) (lf 26940786663461) (lf 1053962173398220994) (lf 974935)) (node (lf 3556941829) (lf 4228259887) (lf 5973286937) (lf 3211535)) (node (lf 981871590655615122) (lf 29140413874196) (lf 9003074085041038983332) (lf 3318163))) (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 55530236715013) (lf 9372022478413690945710)) (node (node (lf 647215) (lf 15033958464) (lf 647215) (lf 647215)) (lf 128104447402121) (lf 1712209) (lf 1007723)) (node (lf 30238650343447) (lf 35737416622121) (lf 1576329145188204574) (lf 3277089)) (node (lf 6375612447) (lf 12282388647) (lf 8781695141208057757862) (lf 1277959))) (node (node (node (lf 7231862348606289805445) (lf 105564659515436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063557) (lf 127008023060679) (lf 1153051262549885104)) (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (lf 129205167038635) (lf 14698569875) (lf 572024230805094462)) (node (lf 6715326495144419672198) (lf 106114751766673) (lf 1153045214564909264) (lf 3211569)) (node (lf 1297054836638023696) (lf 105565197238424) (lf 128108608659657) (lf 13422362631))) (node (node (node (lf 40134926082057) (lf 13893009460) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 8560262142083443769540) (lf 2056439)) (node (node (lf 3422724115) (lf 139652339056726) (lf 3422724115) (lf 3422724115)) (lf 97318390292621) (lf 4353854988144777674774) (lf 3162371)) (node (lf 10805780617) (lf 3959840803) (lf 15369789603) (lf 3211591)) (node (lf 123708011454617) (lf 35738356244511) (lf 7181459499) (lf 10470227992)))) (node (node (node (node (lf 1161947396767268868) (lf 12483526714) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 29139809902627) (lf 4362584096) (lf 69826438324327)) (node (node (lf 112710479126669) (lf 12482895930) (lf 112710479126669) (lf 112710479126669)) (lf 57727649128487) (lf 13758931085) (lf 8523800631)) (node (lf 86321931657349) (lf 4228243495) (lf 123709622509721) (lf 3326223)) (node (lf 86322065875085) (lf 16443154581) (lf 61029808365607) (lf 3178861))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 112713432342661) (lf 16040927441)) (node (node (lf 1433745) (lf 13423370312) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 15101206733) (lf 8255266875)) (node (lf 84022336846697872777953286) (lf 35737416572945) (lf 140202833862871) (lf 3309861)) (node (lf 6375596055) (lf 12282405017) (lf 1908841) (lf 11543085063))) (node (node (node (lf 319495) (lf 13892943916) (lf 319495) (lf 319495)) (lf 125906229502117) (lf 1646665) (lf 974899)) (node (node (lf 9731940489) (lf 14362992726) (lf 9731940489) (lf 9731940489)) (lf 1053937981860438178) (lf 5570600981) (lf 140204578824415)) (node (lf 1253401) (lf 12953460905) (lf 9445746397715736690848) (lf 3195187)) (node (lf 123705863954589) (lf 549473243359428634) (lf 128108608430249) (lf 1105999))) (node (node (node (lf 110510650499205) (lf 126455917625396) (lf 110510650499205) (lf 110510650499205)) (lf 96218610196643) (lf 8560262142083443753096) (lf 2056419)) (node (node (lf 3025491222364862709779) (lf 126459138850916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 130303739125901) (lf 9076798002144061571222) (lf 3227907)) (node (lf 155033153003538) (lf 12550840499) (lf 59930162520133) (lf 3162443)) (node (lf 2617548835) (lf 69823350956087) (lf 9224444023324234498218) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 1278031) (lf 1597573) (lf 1597573)) (lf 55528894275619) (lf 140750441808032) (lf 16040943847)) (node (node (lf 918820095555379332) (lf 125356808634426) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727649128457) (lf 663631) (lf 17114783975)) (node (lf 702645114753925252) (lf 11879702695) (lf 123159866572952) (lf 3326231)) (node (lf 87971467575444) (lf 34638307680279) (lf 4353927054535982596134) (lf 3244399))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 99517145063587) (lf 918844288368394372) (lf 15906709713)) (node (node (lf 1433759) (lf 1835203) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 14027399313) (lf 16846250171)) (node (lf 100615582834835) (lf 106114751783085) (lf 122610245099679) (lf 3227943)) (node (lf 14966595743) (lf 12953493673) (lf 7047274569) (lf 12214255623))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (lf 8412526037914533249156) (lf 3837319124235667931144) (lf 811059)) (node (node (lf 10805715081) (lf 15302516836) (lf 10805715081) (lf 10805715081)) (lf 59926672416811) (lf 1761367) (lf 1153061709118554334)) (node (lf 18143619751945) (lf 1466419) (lf 7181475939) (lf 3244351)) (node (lf 88521223381137) (lf 102816283967642) (lf 15638012073) (lf 1835015))) (node (node (node (lf 92919001391241) (lf 13087719478) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 1679555) (lf 1859763)) (node (lf 10403111059) (lf 1062946280693907620) (lf 1777753) (lf 3293443)) (node (lf 120407194837147) (lf 12282388643) (lf 486445941139456036) (lf 3293515)) (node (lf 2886000675) (lf 34638576148511) (lf 7315742765) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 15302099044) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 1859779) (lf 17114718383)) (node (node (lf 385041) (lf 109964048269376) (lf 385041) (lf 385041)) (lf 468400752277372936) (lf 1712335) (lf 16577781943)) (node (lf 1237015) (lf 16040452263) (lf 1126021967331868826) (lf 3277083)) (node (lf 1302559) (lf 531458844581576742) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 125906229436579) (lf 56630687899719) (lf 1153052362330144944)) (node (node (lf 1187857) (lf 13422420040) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 679955) (lf 2089087)) (node (lf 118209782161559) (lf 12953460911) (lf 9371950412022486253726) (lf 3260715)) (node (lf 999887088878043286) (lf 105565331554472) (lf 7047258153) (lf 12885426183))) (node (node (node (lf 40134925950981) (lf 105565196386356) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 119310502125765) (lf 2056437)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 486415151055323172) (lf 52232641372183) (lf 17249067201)) (node (lf 396334361072533512) (lf 3557187603) (lf 7181459491) (lf 3178821)) (node (lf 123705863938193) (lf 1126002723126591642) (lf 7315742819) (lf 15435874311))) (node (node (node (lf 6198790635083801870468) (lf 117659958689846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6715398561535624495238) (lf 1925327) (lf 16443539636)) (node (lf 1677893651) (lf 1062946280693858444) (lf 5973401673) (lf 3211529)) (node (lf 102815008776339) (lf 1482805) (lf 9003074085041039229092) (lf 3244369)) (node (lf 3615787041520735256611) (lf 69823216672815) (lf 15906726061) (lf 15033630744))))) (node (node (node (node (node (lf 286725) (lf 11544002604) (lf 286725) (lf 286725)) (lf 8338730055520019054755) (lf 1581121) (lf 130307497500845)) (node (node (lf 86321394720901) (lf 105565599039546) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 14027432133) (lf 974903)) (node (lf 86321931657363) (lf 7449485359) (lf 729113) (lf 3244303)) (node (lf 981886983952621714) (lf 3557064724) (lf 1892455) (lf 3342687))) (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 55528357404677) (lf 6778560517) (lf 16040960233)) (node (node (lf 9961593105864873607174) (lf 125357211287616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15637815465) (lf 184723389923344) (lf 1007675)) (node (lf 47832447000599) (lf 35737416605737) (lf 123710025195735) (lf 3326241)) (node (lf 2080595991) (lf 1107986125593821334) (lf 9076843046387410583718) (lf 1278087))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (lf 125906229469349) (lf 7896134315035445444742) (lf 1007735)) (node (node (lf 3288604689) (lf 126457259802696) (lf 3288604689) (lf 3288604689)) (lf 102816082649251) (lf 981902380672499858) (lf 572024230804963390)) (node (lf 7895918115861830975622) (lf 12953460909) (lf 1013431976446263456) (lf 3260721)) (node (lf 1297071879269629968) (lf 1531963) (lf 128108608659625) (lf 13422878792))) (node (node (node (lf 79790579942186610048679940) (lf 117659824472116) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 2023651)) (node (node (lf 5570207763) (lf 15302656100) (lf 5570207763) (lf 5570207763)) (lf 130304007577771) (lf 122609976533143) (lf 3187075)) (node (lf 14563877001) (lf 3959840787) (lf 15772475619) (lf 3227975)) (node (lf 123708011454609) (lf 69823350956091) (lf 16846266603) (lf 92369177608216)))) (node (node (node (node (lf 1106053) (lf 12886179904) (lf 1106053) (lf 1106053)) (lf 55528088969251) (lf 35738289045536) (lf 69826438291503)) (node (node (lf 95118293049477) (lf 13893058618) (lf 95118293049477) (lf 95118293049477)) (lf 57727112241161) (lf 15906480269) (lf 7986798679)) (node (lf 99516339658901) (lf 7449468967) (lf 119311441666201) (lf 3211543)) (node (lf 88521223348365) (lf 1098977826827436180) (lf 56631493189671) (lf 3195245))) (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 88255274414894044026257412) (lf 125907571875973) (lf 16040927409)) (node (node (lf 1695889) (lf 1597519) (lf 1695889) (lf 1695889)) (lf 32438613270563) (lf 14027432081) (lf 17114816747)) (node (lf 84023517438318590189256710) (lf 11215841098488869093392) (lf 123710025162911) (lf 3326245)) (node (lf 6375858207) (lf 12953510057) (lf 7047274597) (lf 11543830572))) (node (node (node (lf 581639) (lf 117659287601196) (lf 581639) (lf 581639)) (lf 125905692565637) (lf 40136939708425) (lf 1007715)) (node (node (lf 10805715085) (lf 1835087) (lf 10805715085) (lf 10805715085)) (lf 1053944578930204834) (lf 729109) (lf 9445881521099734106334)) (node (lf 18143619768341) (lf 11879653521) (lf 1153045214162190496) (lf 3309875)) (node (lf 106113677910169) (lf 549471593488007194) (lf 15638241481) (lf 1695879))) (node (node (node (lf 92919001325701) (lf 139650057355316) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 876623) (lf 2056403)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 97318390243469) (lf 9076770979996205891734) (lf 3252619)) (node (lf 155035032076315) (lf 12148170915) (lf 59930162520101) (lf 3195211)) (node (lf 2885984291) (lf 69823350956079) (lf 1941613) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 1695900) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 1614019) (lf 17114718443)) (node (node (lf 918828891648401540) (lf 126456320278586) (lf 918828891648401540) (lf 918828891648401540)) (lf 216195324652584968) (lf 647239) (lf 17114783959)) (node (lf 810733705035423890) (lf 16040468655) (lf 14967070875) (lf 3162395)) (node (lf 87971467575436) (lf 30239992635415) (lf 4353900032388126785574) (lf 3285391))) (node (node (node (lf 13221568645) (lf 15033761832) (lf 13221568645) (lf 13221568645)) (lf 125905424130211) (lf 1026930679425286276) (lf 17248886961)) (node (node (lf 1695903) (lf 15302418532) (lf 1695903) (lf 1695903)) (lf 10994736881380318609451) (lf 15101206673) (lf 16846119099)) (node (lf 118207768879251) (lf 11879702701) (lf 140202699612319) (lf 3260711)) (node (lf 10671579287) (lf 12953493657) (lf 7047274537) (lf 12214919222))) (node (node (node (lf 1630343) (lf 139649520484396) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 3837319128084159971336) (lf 679987)) (node (node (lf 11879587985) (lf 15435874383) (lf 11879587985) (lf 11879587985)) (lf 59926403964965) (lf 52232775721031) (lf 1153061708850118878)) (node (lf 396334361072549908) (lf 3691421747) (lf 6778806307) (lf 3277119)) (node (lf 106113677893785) (lf 137451504287914) (lf 1049465172316979368) (lf 1835143))) (node (node (node (lf 110511187435657) (lf 109963377180726) (lf 110511187435657) (lf 110511187435657)) (lf 100617059360931) (lf 1794253) (lf 1728691)) (node (lf 7748434236364146507923) (lf 8707655931444491223180) (lf 5973401673) (lf 3326211)) (node (lf 102814874558611) (lf 12282388627) (lf 468429893160960036) (lf 3342667)) (node (lf 3422871587) (lf 69823216705591) (lf 7315693613) (lf 10201194520)))) (node (node (node (node (lf 1597603) (lf 15436316774) (lf 1597603) (lf 1597603)) (lf 55528894308389) (lf 1613893) (lf 140203773485287)) (node (node (lf 647185) (lf 12885549120) (lf 647185) (lf 647185)) (lf 468400752277356552) (lf 1695943) (lf 16577650871)) (node (lf 17044108140563) (lf 1450033) (lf 1826911) (lf 3326235)) (node (lf 2214846491) (lf 531458844581576726) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 11074183301) (lf 98967589650476) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 12027664488512367419398) (lf 1071986469257216176)) (node (node (lf 2214731789) (lf 13893173320) (lf 2214731789) (lf 2214731789)) (lf 129204361732267) (lf 5839151123) (lf 69827243663423)) (node (lf 118208171532435) (lf 106114751766697) (lf 141302345490649) (lf 3309867)) (node (lf 1318945) (lf 105565331554456) (lf 57731139051561) (lf 12886007872))) (node (node (node (lf 22541666230281) (lf 13087703092) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 128107668906183) (lf 2007267)) (node (node (lf 1204243) (lf 15034138710) (lf 1204243) (lf 1204243)) (lf 486415151055323148) (lf 4353854988144777773126) (lf 141304358772929)) (node (lf 10805780631) (lf 3959873587) (lf 13060772241828668530722) (lf 3227973)) (node (lf 123708011454621) (lf 1126002723126591642) (lf 7315742763) (lf 15436144742))) (node (node (node (lf 7379382255801213173892) (lf 15033876534) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486285992611741450374) (lf 1794243) (lf 2023543)) (node (lf 3556941843) (lf 1433647) (lf 48934106505241) (lf 3178765)) (node (lf 120407194820755) (lf 29140480991253) (lf 8707908163813707907236) (lf 3211615)) (node (lf 11208532131) (lf 69823216672799) (lf 130307900350637) (lf 125354526933016))))) (node (node (node (node (node (lf 286727) (lf 12080873524) (lf 286727) (lf 286727)) (lf 1351717) (lf 35738356162593) (lf 1067481769849749676)) (node (node (lf 95117487743109) (lf 13087752250) (lf 95117487743109) (lf 95117487743109)) (lf 57727112241189) (lf 15906513101) (lf 8523800679)) (node (lf 99516071190675) (lf 4228243499) (lf 5973286937) (lf 3260687)) (node (lf 88521223397525) (lf 12148170901) (lf 61029942616103) (lf 3195235))) (node (node (node (lf 4630585349) (lf 102265856147496) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 1459221259681832964) (lf 16040960209)) (node (node (lf 1187975) (lf 126456722931776) (lf 1187975) (lf 1187975)) (lf 8560081976655523119240) (lf 14027432137) (lf 8523833451)) (node (lf 47832446984211) (lf 26941055115281) (lf 140202833862875) (lf 3178789)) (node (lf 4228112411) (lf 12953510069) (lf 9076870068535266164902) (lf 11274616839))) (node (node (node (lf 73735) (lf 109962706092076) (lf 73735) (lf 73735)) (lf 125905424130181) (lf 8486430125394151096454) (lf 974947)) (node (node (lf 5436088337) (lf 139651399532616) (lf 5436088337) (lf 5436088337)) (lf 129205167055019) (lf 680005) (lf 572024230268092478)) (node (lf 7896026202252887867526) (lf 11879686289) (lf 1153045214564909216) (lf 3309873)) (node (lf 88521357631641) (lf 549473243359494186) (lf 15638257865) (lf 647175))) (node (node (node (lf 79791760605864921497911300) (lf 15033860148) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 2023635)) (node (node (lf 1812127763) (lf 15436873830) (lf 1812127763) (lf 1812127763)) (lf 95119232770189) (lf 9076798002144061571270) (lf 3195139)) (node (lf 7969714099905612644488) (lf 92484965266054652776169490) (lf 15504007331) (lf 3260743)) (node (lf 8265006124671624741008) (lf 35738356211759) (lf 15906726059) (lf 94568200896536)))) (node (node (node (node (lf 1204357) (lf 1597596) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 4362469408) (lf 13503516619794991923246)) (node (node (lf 112711552835717) (lf 117660227125306) (lf 112711552835717) (lf 112711552835717)) (lf 26940786647049) (lf 1062963875027648652) (lf 7986798647)) (node (lf 99516071190661) (lf 7449600047) (lf 123709622395033) (lf 3227927)) (node (lf 720662262378037388) (lf 1499191) (lf 61029808136231) (lf 3309933))) (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 88255274414894044227608580) (lf 125907840311429) (lf 16040730801)) (node (node (lf 1302663) (lf 1695939) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 15101206729) (lf 17114816731)) (node (lf 84023517546408279781031942) (lf 11215908654132681342992) (lf 140202833862815) (lf 3162407)) (node (lf 10805829787) (lf 12953510041) (lf 57731273498697) (lf 12080021511))) (node (node (node (lf 1122439) (lf 15033794604) (lf 1122439) (lf 1122439)) (lf 125906229436549) (lf 3837319128084159971396) (lf 1007667)) (node (node (lf 11879456909) (lf 1835215) (lf 11879456909) (lf 11879456909)) (lf 1053944579064422562) (lf 565269) (lf 1153061709118619886)) (node (lf 13745439023113) (lf 12953460881) (lf 1859683) (lf 3162431)) (node (lf 123705863954585) (lf 4501284809600976371738) (lf 15638241449) (lf 14362001415))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 22146793550) (lf 2056371)) (node (node (lf 12013707411) (lf 139653412798566) (lf 12013707411) (lf 12013707411)) (lf 130304007577741) (lf 9076798002144061472918) (lf 3260675)) (node (lf 87421711769747) (lf 12148170899) (lf 59930162274341) (lf 3244363)) (node (lf 3422855203) (lf 69823350956063) (lf 7315742821) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 14362574934) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 1630403) (lf 17114718439)) (node (node (lf 139271) (lf 139650460008506) (lf 139271) (lf 139271)) (lf 468400752277372964) (lf 778319) (lf 17114783927)) (node (lf 810731505810817156) (lf 11745452199) (lf 14698569883) (lf 3195163)) (node (lf 86321998758028) (lf 34638307581975) (lf 4353927054535982366758) (lf 3309935))) (node (node (node (lf 10000375941) (lf 125355600674856) (lf 10000375941) (lf 10000375941)) (lf 99517413499043) (lf 1026932878448541828) (lf 15638077617)) (node (node (lf 1695919) (lf 15436636262) (lf 1695919) (lf 1695919)) (lf 10994736881380318601250) (lf 1728595) (lf 1007725)) (node (lf 100615985504407) (lf 106114751783081) (lf 140202699579551) (lf 3326247)) (node (lf 14966579355) (lf 12148088985) (lf 57731273269289) (lf 12482723847))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 3837319128084159954952) (lf 549504032302579762)) (node (node (lf 14027071633) (lf 15436734566) (lf 14027071633) (lf 14027071633)) (lf 59926672416805) (lf 52232641470487) (lf 1148555360443678942)) (node (lf 396330512580509704) (lf 3959857203) (lf 7181492323) (lf 3309887)) (node (lf 123705863938201) (lf 137451504287898) (lf 1925227) (lf 15301640199))) (node (node (node (lf 110512261177481) (lf 12214460470) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298467) (lf 1925325) (lf 9224480056518695862450)) (node (lf 1220629) (lf 1062946280693907596) (lf 729175) (lf 3350935)) (node (lf 120407060603027) (lf 12550824099) (lf 486445941139210276) (lf 3178833)) (node (lf 6644097059) (lf 69823216705583) (lf 1639370194860933164) (lf 13892780056)))) (node (node (node (node (lf 873787397950718084) (lf 17046929534) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528088969221) (lf 6778593349) (lf 140203773485231)) (node (node (lf 253959) (lf 13893107776) (lf 253959) (lf 253959)) (lf 11342766217) (lf 1827023) (lf 2056315)) (node (lf 30238247673875) (lf 26941189365801) (lf 69825364418591) (lf 3178785)) (node (lf 2214846487) (lf 531454995955236886) (lf 9076870068535266394310) (lf 10200743943))) (node (node (node (lf 13221666949) (lf 100067101294636) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 12027736546106405347334) (lf 1153052362329948336)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 102815948431523) (lf 14698602707) (lf 69826438225983)) (node (lf 118209782145171) (lf 97318390276241) (lf 141302345441489) (lf 3326251)) (node (lf 35736342749209) (lf 100067639099544) (lf 7047028777) (lf 1597447))) (node (node (node (lf 40133852274697) (lf 109963242962996) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 128107668906181) (lf 2007251)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 486415151055273996) (lf 4353854988144777773078) (lf 17248821441)) (node (lf 10268893321) (lf 3691405347) (lf 15504023779) (lf 3293509)) (node (lf 106113677861009) (lf 35738356244535) (lf 7449960547) (lf 17046683655))) (node (node (node (lf 7379454313395251101828) (lf 125356540198966) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486322024707295297670) (lf 1925315) (lf 1040503)) (node (lf 1677893637) (lf 3288719403) (lf 5973401625) (lf 3326221)) (node (lf 120409073901723) (lf 3557179428) (lf 9003056068993060733092) (lf 3244383)) (node (lf 11476967587) (lf 96114251527134608856825886) (lf 15906676941) (lf 126454038577176))))) (node (node (node (node (node (lf 286739) (lf 12215091254) (lf 286739) (lf 286739)) (lf 24741763391523) (lf 4362584112) (lf 1957999)) (node (node (lf 95118293082253) (lf 109963645616186) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 15906480325) (lf 8523800663)) (node (lf 99516339626131) (lf 7449468971) (lf 123709622509769) (lf 3293455)) (node (lf 88521223397517) (lf 12148056213) (lf 61029808365639) (lf 3309923))) (node (node (node (lf 2483134469) (lf 105564391079976) (lf 2483134469) (lf 2483134469)) (lf 88253503491431971867082756) (lf 125907840344261) (lf 16040960177)) (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 114912724066449) (lf 8523833403)) (node (lf 47832447049751) (lf 35737416605713) (lf 123710025195679) (lf 3227941)) (node (lf 4228112407) (lf 12282405033) (lf 9076870067985174806694) (lf 11275395112))) (node (node (node (lf 188423) (lf 11543371820) (lf 188423) (lf 188423)) (lf 99517413499013) (lf 8486466157489704943750) (lf 974931)) (node (node (lf 5436219409) (lf 14362001487) (lf 5436219409) (lf 5436219409)) (lf 129205167022243) (lf 679957) (lf 572022031244836926)) (node (lf 7896026205551422750854) (lf 106114751733905) (lf 1153045214564843680) (lf 3326257)) (node (lf 106113677910173) (lf 549473243359494170) (lf 15638257833) (lf 1695751))) (node (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 2023603)) (node (node (lf 3422740499) (lf 17047486590) (lf 3422740499) (lf 3422740499)) (lf 130303739125925) (lf 8191327264458147414166) (lf 3219847)) (node (lf 1269787) (lf 12282405043) (lf 1876069) (lf 3342663)) (node (lf 1335331) (lf 35738356211743) (lf 16040943787) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 13423050824) (lf 1335429) (lf 1335429)) (lf 55528357404707) (lf 17248559281) (lf 13503584176538449985582)) (node (node (lf 112711552966797) (lf 15033909306) (lf 112711552966797) (lf 112711552966797)) (lf 57727649128485) (lf 1695823) (lf 7986667575)) (node (lf 99516339626117) (lf 11879702699) (lf 119311374549144) (lf 3277079)) (node (lf 720662262378037388) (lf 34638307680295) (lf 4353927054535982596166) (lf 3211631))) (node (node (node (lf 9463472261) (lf 13892911144) (lf 9463472261) (lf 9463472261)) (lf 95119098552483) (lf 1026932878649893058) (lf 17248919785)) (node (node (lf 1433735) (lf 14362894422) (lf 1433735) (lf 1433735)) (lf 58827831861283) (lf 123709085524113) (lf 17114816699)) (node (lf 87421443301523) (lf 97318524526761) (lf 140202699612375) (lf 3211559)) (node (lf 10805829783) (lf 12282306713) (lf 57731273498665) (lf 12080701492))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (lf 8412490009117514285188) (lf 3246987285079943315464) (lf 811091)) (node (node (lf 14026940557) (lf 15301640271) (lf 14026940557) (lf 14026940557)) (lf 1417261) (lf 48384015106068) (lf 1153061709118619870)) (node (lf 18143619768329) (lf 7084346957107568115856) (lf 6913040483) (lf 3211583)) (node (lf 123708011454623) (lf 138001260044443) (lf 128108474212521) (lf 14362402902))) (node (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (lf 127005338443943) (lf 1695949) (lf 1859795)) (node (lf 14161191059) (lf 792728653582860428) (lf 9076798001593970114710) (lf 3285391)) (node (lf 102815008792731) (lf 12550856883) (lf 486445941139456068) (lf 3260747)) (node (lf 6644080675) (lf 34638576148527) (lf 59930565189677) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 1835164) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 1728707) (lf 16040911023)) (node (node (lf 253969) (lf 13087801408) (lf 253969) (lf 253969)) (lf 468396903785332744) (lf 909391) (lf 16577781975)) (node (lf 810733705035423876) (lf 16040452267) (lf 16846119067) (lf 3244315)) (node (lf 87971467526284) (lf 279253416822489110) (lf 4353927053985891008550) (lf 3252619))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 125905692565667) (lf 1630279) (lf 1153052362330144976)) (node (node (lf 927837191354318982) (lf 17047249022) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218878664867) (lf 712787) (lf 999532)) (node (lf 118208171548823) (lf 11879702697) (lf 8265145767599913156766) (lf 3162411)) (node (lf 14966579351) (lf 12953395353) (lf 7047258185) (lf 12483354682))) (node (node (node (lf 22541666164741) (lf 102266661453876) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 114912455614661) (lf 2023669)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 216197523944275980) (lf 47834326425623) (lf 17249067233)) (node (lf 396334361072549896) (lf 3557187619) (lf 6913024035) (lf 3350935)) (node (lf 106113677893777) (lf 137451504222362) (lf 7449976939) (lf 15301927012))) (node (node (node (lf 110512261243017) (lf 13893025846) (lf 110512261243017) (lf 110512261243017)) (lf 127005875364007) (lf 1794255) (lf 16443547829)) (node (lf 29138736029715) (lf 1062944631225090188) (lf 5973401625) (lf 3178761)) (node (lf 120409073885339) (lf 12550824083) (lf 9003074085041039229124) (lf 3211601)) (node (lf 6644129827) (lf 69823216705567) (lf 15906726117) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 94569274638376) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 4899512325) (lf 140203773452463)) (node (node (lf 647199) (lf 117660629778496) (lf 647199) (lf 647199)) (lf 15637749927) (lf 1958095) (lf 1040507)) (node (lf 47830433718291) (lf 35737416622125) (lf 1576312102153994270) (lf 3211553)) (node (lf 4228128799) (lf 531458844581478422) (lf 9076870068535266394278) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 102266124582956) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 12027736550504854511622) (lf 1153052362061512880)) (node (node (lf 3288473609) (lf 15034024008) (lf 3288473609) (lf 3288473609)) (lf 129204227498147) (lf 14430134419) (lf 572024230805094494)) (node (lf 118209782210711) (lf 11879686313) (lf 141302345441441) (lf 3178801)) (node (lf 35736342700049) (lf 105565331456152) (lf 15638257893) (lf 1597575))) (node (node (node (lf 40134926016521) (lf 12080242740) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137507) (lf 128107668971721) (lf 2007219)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (lf 97318390292645) (lf 4353827965996922093590) (lf 141304291655872)) (node (lf 10268876937) (lf 3691405331) (lf 15772459235) (lf 3342661)) (node (lf 123705863905425) (lf 35738356244527) (lf 7449960491) (lf 17046757502))) (node (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 1925339) (lf 974951)) (node (lf 3556974613) (lf 3288719399) (lf 729161) (lf 3162383)) (node (lf 120409073868947) (lf 3557179412) (lf 9003074083391570215076) (lf 3277151)) (node (lf 11476983971) (lf 96114251527134608588390430) (lf 15906676909) (lf 139648178307096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23be46d84f9117d 0x23c626e86530735 0x9742c886510731 0x11f623e801c91e7) (w 0x7247ac1fd0592 0x2da47bc2310482 0x120247cc1d90392 0x174a47dc6ab0d5a)) (q (w 0x1cfa47ec23b0492 0x28c19586ff0f32 0x98447fc0c30e7f 0xe64203840904ba) (w 0x240e45c87c11203 0x221c482c6a30d6d 0x24260bb83d8920f 0x242e152825d1055))) (q (q (w 0x243600486f50de5 0x1ada487c31b080d 0x1e5c3b649118bd6 0x244e004846d0dd2) (w 0x13ba48ac35306fd 0xd541be4917897a 0x246e11088c09233 0x24375c6eb0dd1)) (q (w 0x1b943cd8700923b 0x15c248fc0090146 0x248e2a78921842e 0xb32492c4b30a8d) (w 0x249e17c82f503fa 0xdf2494c35506fd 0x1a54367492b8436 0x24be2ff8578925b)))) (q (q (q (w 0x15e2479c68d11e5 0x133a498c5ff0492 0x9741cc49338836 0x15e43128546926b) (w 0x12dc32a854f1182 0x73c0f180b6926f 0xdf410288bf126e 0x24de45e87c31176)) (q (w 0x1adc0d182d31205 0xe6c1e283c706fa 0x1a4c49b889907ba 0x1a8c36786570cc6) (w 0x1854461868d0c32 0x24b443983530da2 0x24e60b183ba9207 0x153c49dc4c70ca9))) (q (q (w 0x1adc2f585791182 0xdfc1be82050d1a 0x24f6439885d06a6 0x246a49fc545117d) (w 0xcfc31388450af2 0x246e10286630cae 0xa942088939127d 0x94c12e882b1236)) (q (w 0x181c49e864b0b22 0x81433186570d1a 0x21cc42e835306fa 0x24f61a184109273) (w 0x3441ea81ad016d 0x974415891b054a 0x814325859104a6 0x1f0c45d837d126e))))) (q (q (q (q (w 0x195c1a9868d0c0e 0x242a49bc6670cc6 0x1adc325859104a6 0x35406886410bd6) (w 0x24bc42240d58d1a 0x81410d82131182 0x24be0ff827c9217 0x24bc15281610775)) (q (w 0x6b41ed890b1056 0x81418d80d5016e 0x24dc44c837d081a 0x199c34989390376) (w 0x1f0c45d86570cc6 0x185446186190c0e 0x24b443983530da2 0x1b3c42e8903110e))) (q (q (w 0x58606482f881ab 0x1f0c03d802f05f1 0x80c0bc801c9207 0x5e41ea490b87b6) (w 0x1ac48582bd003a 0x22a40b080b71206 0x199c33187c31176 0xa841be8221108a)) (q (w 0xdf20b0c5cd1182 0x32c05b42a18442 0xf5417c8411035a 0x1204046801c9207) (w 0xbe40bc817d057a 0x22ec45483d507a6 0xa8442286670f86 0x21c06c408d86a6)))) (q (q (q (w 0x2dc40781d11217 0x21143e188bb011a 0x240c1dd83530542 0x23040b082a1108a) (w 0xd4c3e188bb0b9a 0x236333887310ba 0x17d437087990f11 0xdf410c82130012)) (q (w 0x84c1be41618d6e 0x15542ab81609207 0xe742c881250c96 0x20ac2e9825d0ace) (w 0x230c34687c1011a 0x22f4439885d06a6 0x8141be408d8d26 0x21741a9808d02c3))) (q (q (w 0x73c45f408d90e6 0x1c0405180b9016e 0xe6c37283f10dce 0x98425d84d70012) (w 0x8442c785910caa 0x22ec45c87c10a9e 0x1a8c1a9868d0f86 0x72c0ee80b68dcf)) (q (w 0x9741ce81230fe2 0x1b9c46085cd1056 0x22f43e188bb0822 0x1a341be837f0052) (w 0xb4c48041cb86a6 0xe6c1e28409033a 0x72c44c83dd0d6e 0x23444386a306fa)))))) (q (q (q (q (q (w 0x22e43e086cf0d26 0x1a3430986190c0e 0x21741a986151186 0x18ac314892d10e6) (w 0x23636880d50c46 0xe6c204819d1201 0x1bd438440d58d1a 0x7763b381cb8146)) (q (w 0xe72311c08705f1 0x18a634685910ca2 0x241f380e10735 0x18a4130825f0146) (w 0x1bdc37186e10dfe 0x55c0a9802100ca 0xed43f8812309fa 0x1a3445c87c10376))) (q (q (w 0x2e413f88c310e6 0x12cc28785488dcf 0x226437383b5117e 0x133a373c8bd0762) (w 0x5bc1ea46f58ca6 0xe6c1ee88870e13 0x1bdc03280250dea 0x203c05186ff0dc6)) (q (w 0x1f040a98155037e 0x6660cc827f1172 0xf541c5817911ed 0x1bfc3cc86f691ef) (w 0x23da032c0a300ca 0x1bde07a87c31152 0x221c1ad83dd0735 0x22620ccc1990dee)))) (q (q (q (w 0x18a413081990762 0x230c346812309fa 0x6641da87f08333 0x1f0c45d86e7016e) (w 0x21cc45e86670cae 0xa5410285788333 0x1b9e18d862b0c4e 0xf4c12482390591)) (q (w 0x221c407810b0716 0x1fc41d9889907ba 0x153c09183991182 0x9742c886290ca2) (w 0x1a4c45e81991056 0x181c36786570cce 0x21cc34686130c32 0x1b4430a88c3125a))) (q (q (w 0x16cc415408d811a 0x230a0ccc8c3076e 0x185404686f78b66 0xc9c48f48f78da2) (w 0x674130825f0052 0xdfc203840901ba 0x3541cd839906fa 0x2da06ac3530d1a)) (q (w 0x24bc152425f83be 0x5f405b807107a6 0x15e424384810a32 0xdf4102891b0afa) (w 0x199c06a83dd110e 0x1b3c32b86630cca 0x21742d583531182 0x1f041d783b510e6))))) (q (q (q (q (w 0x1f0c45d88a91172 0x22642d488c30c26 0x186430a808d0332 0x23647b882b0da2) (w 0xd1417c80cf0c81 0x9742c840d58bfe 0x9862ae859e8333 0x50247bc51b0d7d)) (q (w 0x167a480c1b301e2 0x1daa48dc55d0b86 0x11b438089378f36 0xfcc36149398146) (w 0x25060da8180927f 0x209a399c7930e65 0x219a4a1c3b3076a 0x1e4c39c49458b96))) (q (q (w 0x1edc00e47398e32 0x16ac2b94947910a 0x12b423349498a9e 0xed41db88589297) (w 0x253e11d884e929b 0x254611f85cf0549 0x254e19f83491081 0x13a238ac79b0e29)) (q (w 0x1b7432049558d26 0x255e2ff8343095a 0x13d44acc4b7099d 0xcd619a80b692b7) (w 0x257624c849b08cd 0x1a0c4afc3530731 0x258e34a86cc92c3 0xa921c0c3530701)))) (q (q (q (w 0x19841ea496584d2 0x25a62cd86d492cf 0x1a7c4b5c5f30d6d 0x110434b84ea92db) (w 0x1d963c9876492df 0x1fda4b8c619016d 0x19fc34087fd0882 0x25d61f486c092e7)) (q (w 0x15da4bbc2350715 0xdd400e49798aba 0xaf4178497b86ee 0x12b4286854a92fb) (w 0xb742ed82b492ff 0x7540b242dd85ae 0x260e15e83d89303 0x2da4c2c66b09d1))) (q (q (w 0xfcc453498782de 0x14a434986ce9313 0x26362f083cc9317 0x64a4c7c16f0371) (w 0x90c1c5499185d2 0x26563b5846c9327 0x261a4cbc5610af1 0xae41e949878572)) (q (w 0x266438480b69333 0x260628689809337 0x267634483f30735 0x267e0e981d51141) (w 0x268630c83370c7d 0x197c32c80871335 0x192432686c29347 0x269e35383c4934b))))))) (q (q (q (q (q (q (w 0x1b1636386430d89 0xebc01780c900f5 0x1bd41bf402f854a 0x32607f850100f7) (w 0x30622880c10899 0x15ba363c4b709b9 0x168a4d4c5d70bba 0x26ae220896f0cde)) (q (w 0x110a4d6c69f0d6d 0x1b924d7c4470b92 0x153c2b849b18f36 0x4e422084ea9367) (w 0x1b8c3b4846c936b 0x34c18980b68dc7 0xd3419c80b68627 0x26e633486cc936f))) (q (q (w 0x26ee2fb855f0aed 0x101a4dec337016d 0x12f427249bf87d2 0x158c2ce49c18a46) (w 0x14b436949c38c22 0x1854348863f136e 0x1b2c2948442938b 0x185434888fb0b3a)) (q (w 0x272606980b6938f 0x1e4c3a949cb8362 0x1d4e05184010e0a 0xe0a4e6c36f07a9) (w 0x16d414b49cf81fe 0x97414a49d184ba 0x192c35b49d38b5e 0x1241ce49d58ae2)))) (q (q (q (w 0x1a3449a49d7808e 0x11042e085a2926b 0x97a4ecc55d0d2e 0xd54481425f839a) (w 0x2776215857c93b7 0x277e030850502a9 0x278618a81ff0599 0x278e12c83ef0731)) (q (w 0x1dba4f2c08f05f1 0xa6a377c46d0dde 0xa9c1e5476f842a 0x133a4f3c2f702ce) (w 0x23c0cb49e981fe 0x27b607a819693d7 0x15e24f7c5c30af1 0x27c633486590b9e))) (q (q (w 0x5624f9c67f11d9 0x27de28089f580c2 0x27e62b9864f099d 0x13aa4fdc2530529) (w 0x19ac33089fd8272 0x28062a7856e93ff 0x22023b6c76d08d9 0x16fc2bc4a038d06)) (q (w 0x281e244857e940b 0xbda504c2490715 0xc8c20642f7811e 0x1c0638080a29417) (w 0x28361a08331016d 0xe6a507c4390b25 0xa62508c1230d1e 0x10745004a1384a6))))) (q (q (q (q (w 0x48408e891e9403 0x285e1a9837c942b 0x28662aa85571225 0x133a50dc07708c9) (w 0x12dc2798a1d883a 0x424081801c943f 0x288e33785a69443 0x25aa512c0f502b1)) (q (w 0xd4c1ce4a278d46 0x28ae12983a29453 0x11b2516c3690715 0x18542ce4a2f8ee6) (w 0x4740aa4a318d22 0x1d6e3cb875a9467 0x1b863cc86e10011 0x28d604381d1032d))) (q (q (w 0x64251bc69f0d85 0x7407a8a3982e6 0x814117823d0702 0x28f615e82029477) (w 0x24b251fc5e70591 0x220c453886f0d5e 0x1abc44288fa925b 0x23ee3db80b6910b)) (q (w 0x1b2a520c55d1461 0x19241bf4a438c2a 0x18542df8260948b 0x24d412988e50d22) (w 0x172c2bb42618732 0x292625b84de948f 0x16062c0865b0af5 0x18fa525c3490821)))) (q (q (q (w 0x1b42526c49f0932 0x362368c6d30cc2 0x10e426f46d380e2 0xd1c19a4a4f896e) (w 0x127c24e86d0866b 0x18dc30a88a494a3 0x285a529c5a90b66 0x16f43e14a558426)) (q (w 0x1bdc4154a578f4e 0x1ff425689c48def 0x1fd42de85b30fe2 0x16a436d87e30f3e) (w 0x16f42d8883694b3 0x12a44e346f78dee 0x14420a849b138a 0x16fc2ae859f1462))) (q (q (w 0x271e30a86910db6 0x296e11082131069 0x27ca52ec60711ed 0x181c36049f38cfa) (w 0x29862e6858094bf 0x15ee11f855d0af5 0x15ca531c13309d1 0xf4a264c64f0992)) (q (w 0x1ac42404a658582 0x29a622084e494cf 0x294a535c205142d 0x26143674a53895a) (w 0x261634985290a0e 0x1b42536c3531255 0x17e431e4a6f8c32 0x6ec2084a718c26)))))) (q (q (q (q (q (w 0x171430a863e94e7 0x1e8c4c0879e94eb 0x10d253bc04f009a 0x180431e44358826) (w 0x242e258890a94f3 0x29ee340868310f1 0x236a53ec98705e9 0xd4c49a4a7f89ea)) (q (w 0x2a0e10d884e9503 0x280a542c5030ff1 0x19b41e84a038cfa 0x2a1e15c83d787ae) (w 0x26e630a89b91461 0x1c12544c4d90b25 0x28840c647058f26 0x5bc1eb82bd05c2))) (q (q (w 0x1a5c22084ec9443 0x139c33284ec9517 0x13b630d86cc89cf 0x2a362ff823f0b01) (w 0x2a3e37f87990e39 0x169a548c4ff117d 0x1b52549c55d0d2e 0x28a54ac6af0d26)) (q (w 0x185431c4a8f951e 0x1b642084a978db2 0xdd451f86cc9533 0x5bc1eb83d50cce) (w 0x1abc19c86d9136e 0x2a7636e84109537 0x147449c4a9f8686 0x2a8e2e6882e9543)))) (q (q (q (w 0x160254dca9b0821 0xaf400e4aa58bfe 0x2aa632c857e954f 0x1b32555c20505e5) (w 0x1ac45324aad8c26 0x23ea557c36f14cb 0x4e427348fb9116 0x1f7c34a83a29563)) (q (w 0x1fda559c04f00a2 0x1c8255ac4f50a06 0x150a390c7430f26 0x1e3a3a1c50d095a) (w 0x11b4306876b0f36 0x2437587168ed7 0x68c08086eb82d2 0x24a41be81eb01ca))) (q (q (w 0xd4c1cd83c5078e 0x2ae63418ab78d46 0x3ca485c0731215 0x40c55dc12f0982) (w 0x2dc00e848102de 0xae415e82c112f6 0xbe417889e50116 0x2afe35883d2957b)) (q (w 0x2af617c80871579 0x12040bb899107ad 0x2af24c8c6010bf2 0x227444b899102c2) (w 0xbba0b0c3530f76 0x299a4c3c193130e 0x25ec1eb83d302ee 0x2b0604582e914cf))))) (q (q (q (q (w 0xbd40818109154d 0x64a553c087146a 0xb945334a7d94fa 0x2a9c53e808f0116) (w 0xaf41e94a7d957a 0x5864cf8160954f 0xdf415385eb1555 0x63c0b383cb0d6e)) (q (w 0x1a8c1a9837f01ea 0x2af626589289557 0x228c45285bf0b01 0x28642f582050862) (w 0x1adc1be897f0ad6 0x22c45386d70caa 0x40407d84c7011e 0x2ae41bf8aab07e6))) (q (q (w 0x1a0c44d88970f72 0x267c45086a306a6 0x29f20b0c1611106 0x5a41e549919322) (w 0x11b41f885e114fb 0x1d5c3b986a3156e 0x1ba43cb87170de6 0xd4c1be81ef0012)) (q (w 0x178649480fb0202 0x1ba61a28333016d 0x1eec0b088971442 0x22c53346f3913a) (w 0x1ba238bc08f05c2 0x1eec0b086f3038a 0x178432a4161913a 0xd4c341837f098e)))) (q (q (q (w 0x226c3dc85e18d46 0x151c31686d08de7 0x1bcc44147738a5a 0xf520b0c86f02c2) (w 0x12044bd81730d66 0xaf4160808b003a 0x1bce17889e505f2 0x1204018848501b1)) (q (w 0x5dc0b985e5022a 0x261c0cb819305de 0x261e0478ac092f7 0xae4510c8f91141) (w 0x1bcc4c382ef12f6 0x225c1bc8381040a 0x1fb407f87bb113a 0x64c0b786e894cf))) (q (q (w 0x2ade3dd889d1557 0x1eec44e83331441 0x299c38b8ab71443 0x299e3dd889d112e) (w 0x14a425685070a81 0x299c2f08882956f 0x21bc44d87b902c2 0x264440541619016)) (q (w 0x299e3dd889d112e 0x267e533899f1015 0xdf40f785d91225 0x1a8c1aa86550d6e) (w 0x19ac4b483a294cf 0x14a44aa84e70ce6 0x227c45281390a12 0x19f4340867f114e)))))))) (q (q (q (q (q (q (q (w 0x131c53349698cf6 0xd541bf810101f6 0x1e643c485f494cf 0x299a3b4c46d0ed2) (w 0x25a64b4889b0f72 0x267c44188a102c2 0xec0b98114933f 0x220a55cc1970326)) (q (w 0x261c4bd4ac19252 0x5dc1e846f38de6 0x2ae404782e50902 0x25ee1b78aaf0de6) (w 0x225c1bc880b1582 0x3fc0b087bb113a 0x15c24c3c99f0fda 0x180417a4ab98ca2))) (q (q (w 0xf4424081871587 0x23e44cd82b90d66 0xdbc55788a103b2 0x5843dd889d112e) (w 0x167a1e8c80b130e 0xf4456049878cd2 0xf464cf87ed01fe 0x80a4cfc67d14cd)) (q (w 0x1c5c5554ac18ac2 0x225c44e87bb07a2 0x2aae36b897e8e2f 0x1fb4562c0ff06fd) (w 0xd540b088a112d2 0x64a0b0c7171106 0x584405471793ce 0x56e0ad83a282c3)))) (q (q (q (w 0x202c0b08a2107a1 0x21ec2f0888e82c3 0x15d21e8c7d11196 0x25a62dc85e1883a) (w 0x26424f3c41d0899 0x146c36a49919162 0x2b1e15f82f09443 0x6e24c8c99107a1)) (q (w 0x97414b4ac98a4e 0x104436e89909597 0x26460b083ad02c2 0x151a566c41d08a1) (w 0x12744668acf8dba 0x5844c88ad18932 0xde451d86f29323 0xde443d83bd1162))) (q (q (w 0x5821e8c99107a2 0x28da1e8c3d1153a 0x22379c7ff0a36 0x24dc3bd46e58dca) (w 0x28ee28f893788da 0x15fa569c0ff1251 0xe7256ac6630cae 0x2b440b04ad78246)) (q (w 0x1b7445843d187a2 0x5841bc897b0822 0x1fe21e8c3d11322 0x223c4bdc92901fe) (w 0x291607f8a4495a3 0xf461e8899115a1 0xd641ab82191239 0x58454e83d09323))))) (q (q (q (q (w 0x1a5435786d487a3 0x2b6636e88cc95a3 0xf461e881610822 0x205a56dc6dd12fd) (w 0x26c43854a9d953a 0x1c1405149b18012 0x2b7636e88168e0b 0x58250dc4411435)) (q (w 0x13720b0c3d1153a 0x2a7625b83d18246 0x2b7e34b84410b39 0x1b6c570c5290a89) (w 0x2b962a7859095c7 0x28fa480c04f1201 0x13c0a24a3f862e 0x111620a8444828b))) (q (q (w 0x110a310c49f0c41 0x10542234443882a 0x14de24e8536888f 0x10ca29cc49d0a71) (w 0x104c21744338826 0x130e20b84c2885f 0x9e213ec05104f9 0x14413d427980a2)) (q (w 0x24be18a892e84f7 0x51a0a0c04f0281 0x13c0a14147809e 0x1e602680788287) (w 0x10c203ec04d00f9 0x12744e544318826 0xc4e24f83129397 0x4aa498c6771261)))) (q (q (q (w 0x11c096412b808e 0x128e24884a2825b 0x10f221dc04b0875 0x12c21f443d8096) (w 0x18e0228062887f 0x147a290c4950a41 0x125c306451f892a 0x183e24b860e8c1b)) (q (w 0x4a2132c04904c9 0x1241314129808e 0x99e024826684c7 0x26724abc5cb12ad) (w 0xdbc4cc499d86b6 0x26be20a89ae9333 0x2b6a4d9c5ab1365 0x170c2bd4adb83c2))) (q (q (w 0x2b9e1a18a988af7 0x2a724d5c6971355 0x1140324a9d89ee 0x2ba62d7892280cb) (w 0x266a3b5c4970ed5 0x1b6c4e2499b86de 0x28560238a14938b 0x2254dcae71535)) (q (w 0x1bc400446ed8dda 0x1bc638180a28013 0x28a37fc6ff0145 0x1d241b240a38e0e) (w 0xd963a583648e07 0x156a236c77108d9 0x1e1c2ad47078f0a 0x1c4e3cc87128ab7)))))) (q (q (q (q (q (w 0x1cda396c7990e59 0x1e643a647378f32 0x1bfe3cc86fe8e93 0x1b923a5c79b0f15) (w 0x1e6c4ca46e58f36 0x1c1e3cd87068e9b 0x1d8a381c79b0e05 0x1e5c38647638f2e)) (q (w 0x1c9e3cb87268e1b 0x1bb2398c7970e61 0x1e043ae46ed8f26 0x263c080088ebb) (w 0x11b2051c7810145 0x1d5c37e446d8f02 0x1c463ab87108dfb 0x1c8a38dc7570e35))) (q (q (w 0x1d5c39547238eae 0x1cd63ab87348e57 0x1d1a39ec7570e79 0x106400e47478eae) (w 0x104e209801c8833 0x72238c4710039 0x105400e4417882e 0x11ee23d801c882b)) (q (w 0x723abc7bd0039 0x22b400e47719156 0x1e16454801c8f03 0x723c3c8430039) (w 0x22dc00e478b9052 0x1e5e459801c8f27 0x723ccc80d0039 0x22bc00e479b916a)))) (q (q (q (w 0x203642d801c8f7b 0x72414c8970039 0x1fbc00e484390e2 0x76458801c8fdf) (w 0x120200cc0190901 0x6c24040118022 0x12063df84808037 0x10f221dc4930875)) (q (w 0x124c21f443d8926 0x1e063e58780887f 0x110a222c49b0889 0x126c22344438936) (w 0x1efe028892e888f 0x1d5a20ac0530829 0x1f243b847578086 0x12063e584808ee3))) (q (q (w 0x1e1242dc49b135d 0x1eac3c347858f86 0x1e2e3d3878a8f0f 0x1e5a3c9c7df0f25) (w 0x1e8c3cc47978fae 0x1e6e3ed879a8f33 0x20323d1c7cf0f79 0x1eec41447bd8f5e)) (q (w 0x20a63d98842901b 0x723f7c79f0fdd 0x1a3c54e401d8fa6 0x21c636c8a9a9087) (w 0x17fc00d801104a1 0x225e17a82ef0bf2 0x2da454c0390121 0x22ae15c82bd0f02))))) (q (q (q (q (w 0x16920bfc17f08f5 0xe6a2d0c5a10cc6 0x86c40c45a586a6 0xdd41ec48ad9002) (w 0x22c60b783d6915f 0x154c32a48b3816e 0x22de3338966916b 0xcc619883411165)) (q (w 0xf4a1a0c06701b1 0xf52497c36f0d5e 0x24720bfc6b302fe 0x27324b3c35706b2) (w 0x3624cac1770d66 0x273603989af8962 0x2a6e1bb837508f5 0x139c27486970889))) (q (q (w 0x1ffc28288c4953b 0x2bae359851895cf 0x62576c65907a9 0x6a577c37714ca) (w 0x247a578c2bd157e 0x158c2f44af38ee2 0x72c3c14af58c36 0x68428f80c315ef)) (q (w 0x2be651b8409080e 0xe7408c829d02c9 0x1b5c320429d84a6 0x1b5c2a54afb8966) (w 0x1f4448f4afd8966 0x57c1524aff9196 0x6cc078814682bf 0x2c06416891e828f)))) (q (q (q (w 0x2c0e47185b91065 0x2c16348861b0b39 0xaa41cc86430789 0xe62154c35b04b2) (w 0x121c2184b078d12 0x10fa584c57d0af2 0xa5a585c49303ba 0xa62586c255040e)) (q (w 0x2c3e50a8259063a 0xaa2588c2551429 0x1dfc28f42a987de 0x2c4612c8b109627) (w 0x2c5600d80190f31 0x2c5e00d8019128d 0xd6c4ce8b110731 0x101a58cc3f30d12))) (q (q (w 0x6c3c34b1b8646 0x41c0c14b1d8032 0xac20c1c1970326 0x139a58fc0090e76) (w 0x16ec5664b21886e 0x12fc00d8416959b 0x139c2748053097a 0x2c9608781969647)) (q (w 0x1ce60b487390561 0x2032593c8431119 0x2ca600d80190022 0x6c00c80110f79) (w 0x2c760088b1c9657 0x3a625c811d01d1 0x7e2596c057052d 0x13ba597c2ab0aae))))))) (q (q (q (q (q (q (w 0x4458b4a239446 0x16ec20e89f8962f 0x16bc2a785929663 0x10f2599c68d04ba) (w 0x2cde3788b358ec6 0x244a59cc41d0ae5 0x644144b3b8202 0x2cf643b801b0022)) (q (w 0x2caa59fc41d08a9 0xfb43784b2b90c2 0x84c1c14b4187d6 0x11c02281549687) (w 0x2a0e1098a82968b 0x2cc258ac0111629 0x169c46a45018a02 0x2ca644e8b289663))) (q (q (w 0x2d1e12981190745 0x2d2621385c10aed 0x1b0a523c427148d 0x643c543f787ee) (w 0x1b0a5a5c0110036 0x181c2cf4b4d87c6 0x2d2e4178b4a969f 0x82c2a984c90ca9)) (q (w 0x125435f44c986c2 0x2a3c0e14b51892e 0x67c0d086c296a7 0x12e421284ce96ab) (w 0x1bfc38087590dca 0x1a9c0d483f696af 0x2d664d8812c87ef 0x54a5adc4b70972)))) (q (q (q (w 0xfde3538b5507ee 0x101a5aec77b0a3d 0x5525afc32107be 0x10940008057025a) (w 0x1bfc38287590e1e 0xf842044b61968a 0x147c3614b63837a 0x2d9635383f31422)) (q (w 0x2d9e397877b04ce 0xb45b4c6e50e5d 0x15c016829a96d7 0xd8445a842496db) (w 0x28bc371890d0eb2 0x26364c6865496df 0x2dc620b84190ce9 0x2dce1c58367077d))) (q (q (w 0x2dd6023804502ad 0xa5a5bbc5570b25 0x2e40494b7980c2 0x2df61f18b1a96f7) (w 0x2dfe426824911c5 0x2e06083810f0fdd 0x8e14a80230531 0x2e0e11a89e50035)) (q (w 0x2e1602d81bf02b1 0x251a5c3c1a702a5 0x15c25c4c107021e 0x259c3b64b8b8416) (w 0xfec1fc8700971b 0x2e4618d8410971f 0x1b1a5c9c4ad0a8d 0x141c5714b958d02))))) (q (q (q (q (w 0x2e662548546972f 0x2ad25cdc3250535 0x2b862788a8515c2 0x54a515ca2b0531) (w 0x46e28180f90236 0xe6a5cec0e50795 0x132448e4b9f87e2 0x163a5d0c0f901fa)) (q (w 0x81414d4ba38cfe 0x2e9607a815116e6 0xa625d3c08f0919 0x19f41fb4ba984ce) (w 0xa6c0f482989757 0x1025d7c91d175b 0x87414d4bb18116 0x14a43684bb380ae))) (q (q (w 0x2dc0438182976b 0x2cfa5dbc52d0a4a 0x20416b4b3f80c2 0x15fa5dcc2070556) (w 0x2ef62188bbb8ac2 0x1bc25dfc5290a8d 0x2c441cd4bc1837e 0x95414a4b118732)) (q (w 0x1dcc4db4bc3840e 0x15c3b747738822 0x2f165e1891d0edf 0x15125e3c4bd0ce9) (w 0x1f5449c4bc98a0e 0x3d44994bcb919e 0x24e2499cb730afe 0x24e25e6c8470f52)))) (q (q (q (w 0x17042bc4bcf968a 0x154c5c54bd18aba 0x275e4eb87b09717 0x2d925e9cb6d0849) (w 0x2e5c4394b6586b6 0x1a0c53d8a0310f6 0xe2c124883c972f 0x20a25eac35106b6)) (q (w 0xe2c0458bd786da 0x20f44038249032e 0x2f6e030845297b3 0x205c083810f0039) (w 0xfc41f7893897bb 0xfc602d80571622 0x69c5efc1a3078d 0x191c25c83f1025a))) (q (q (w 0x1094267895b0ca6 0x28bc37187110eb2 0x11421f8c0570a06 0xf8c3604be180c2) (w 0x1b5c4754be38cfa 0x128c2294be591c6 0x2d84585877500c2 0xf1426783e10dfe)) (q (w 0x191c34086830cfe 0x140c5c28b450c92 0x172c4f284309617 0x15fc2bc8b618c66) (w 0x2f740878be78ac2 0x205c4268b7f16e6 0x2f9c3c94be98cee 0x9245b98107021e)))))) (q (q (q (q (q (w 0x2fa436b8853103a 0x17b45f18be50cee 0x17ac35185f10bae 0x2f8c36b88d697d3) (w 0x10325f5c4971196 0x2fbe1948bed837e 0x24e25f8c7d11271 0x137c51d4bf38fba)) (q (w 0x1b0c0a589390096 0x2fcc33e83e30812 0x2f3c2638bf10dae 0x2fa45b18beb17de) (w 0x140c3518b5f0d6e 0x19dc1248b729477 0x256c08f8b6e97d3 0x1b0c02b851f096e))) (q (q (w 0xfd44fb815302b2 0x2eac33e8bcf0386 0x1dec51787230a06 0x153c5b34beb8e9a) (w 0x24741b184b90caa 0x30c0ac4b679766 0x43c5f3880c9767 0x19dc1248b73020e)) (q (w 0x17c42f688411146 0xd8c5ce4be78bd6 0xb4c10a890d173b 0xa6414d8b670bea) (w 0x5640aa80c3175a 0x2eac5f5809900b6 0x1d34517867d0a06 0x1e36236878d0eda)))) (q (q (q (w 0xf2c1e281a502d1 0x24341b0865503ee 0x1e3407c80fd098e 0x19f45f38a2f0e36) (w 0x202c45086d7114e 0x28ec44d87b90d6e 0x2d9443d41f78d46 0x239c33e8bab074a)) (q (w 0x232c3a686d90ef6 0x1e4a5b2c6dd0a06 0x22c1c5836d06d6 0x214c0cb86770492) (w 0xe2a5b3c81d11d6 0x19dc1248bd906d6 0x20f25d5c3a510fa 0x1b041f98bab074a))) (q (q (w 0x2d9e36c8b670cfa 0xcb25d5c3a51405 0xfcc1e6432d8e8a 0x2f661f986c08e8b) (w 0x19f436083f310f5 0x1b7436c88e7074a 0x24325f5c6a30bae 0x232c5d58a2f0992)) (q (w 0x2eae36e86d90fa2 0x2eac5b384970ed1 0x2d9407a80f901fa 0xd8415583ca96cb) (w 0x3f40c8890d02ce 0x28bc3c680f501f2 0x1f44465881711ce 0x100c5b286dd0db2))))) (q (q (q (q (w 0x1a8c0fb890517d6 0x2d961ad893483ef 0x2fbc5f185d71271 0x21644358b5f16c6) (w 0x217c43286dd0dae 0x1a8c56986b70f5a 0x2eae10486e496cf 0x24e20fbc1f716cd)) (q (w 0x101c2eb8b550652 0x19f41f18be30812 0x1adc3fc86d70ffe 0x1fcc3ce86a316be) (w 0x2e041c54b678fda 0x2fae33b86710ac2 0x27e25fac6dd0ff1 0x2d9a5fbc423043a))) (q (q (w 0x2d6a0fbc1f717ea 0x277c4fb84cf033a 0x167a5b3c503083a 0x2fe634c856504ea) (w 0x23c4a38175162d 0x2e240cb81910116 0x22c0cb4bfb9116 0x2ffe0de811a97fb)) (q (w 0x15844988b610afd 0x9245b9810f1712 0x223a5b0c5ff0cee 0x7dc4d688950dae) (w 0xc841f584069803 0x6f41f684089807 0x2254602cc031272 0x22243da888f0dae)))) (q (q (q (w 0x30262f68c0797de 0x301c5b085f1107d 0x224444187eb1012 0x7dc44187eb1812) (w 0x4840a94b619802 0xe5414c4c0196aa 0x302636e888e980f 0x4b25b0c1f716c2)) (q (w 0x67422988930872 0x277c4fb84a30b7e 0x106c212858100c2 0x1de438587590bd6) (w 0x1b8444886b713d2 0xd641a989670dca 0x82410d864d0ca6 0x2e1456282050432))) (q (q (w 0x3fc28187b50706 0x302e1a181608ef3 0x30244414c0d907e 0x1fac5b088570ef2) (w 0x14a45e441f783ee 0x2ca4047818296c3 0x13ba5e4c5250a5a 0x114c25e8119086e)) (q (w 0x2ca4349806113be 0x12b4254850f1132 0x2f242a385450942 0x29c41998bb69793) (w 0x157c2bf4c098a8e 0x107445186770492 0x226403084550836 0x17e460484a1095a))))))))) (q (q (q (q (q (q (q (q (w 0x1eec44e85031792 0x194c25c8a7c9793 0x1584607c93314fb 0x2dfc33b8b7317ba) (w 0x1c642ed85ed11c6 0x1f44465870517e2 0x562608c5eb0d46 0x15c5b683c9080a)) (q (w 0xd841b1891d02d2 0x1c6453e84cf0caa 0x2d1458586f10e0a 0xd841e54b0b8a06) (w 0x1bc448e81671827 0x2fa440c87d50322 0x2c2c07a80f901fa 0x11ac2ec85db0bda))) (q (q (w 0xccc5c14c158d46 0x151c6048525176e 0xe345b388b9095a 0x43c3b881e7077e) (w 0x140c5a28b73020e 0x231a60bc7c9091e 0x22e434084ad177e 0x133c2b4841d0caa)) (q (w 0x234c2948a42977f 0x193c25b858f118e 0x195c24b84930c8e 0x18545da4a438cb2) (w 0x136c46988c71833 0x2efc2b486490b1e 0x125424b8493099e 0x27e41028c16977f)))) (q (q (q (w 0x2fdc5df84c51486 0x303a521c5eb0a06 0x1dc40f385610562 0x1c4c39b8107021e) (w 0x19dc124878916e6 0x20445218bcb0bea 0x1c4e2f58503179e 0xa6415884050791)) (q (w 0x1240028b750e7a 0x1649c8a2f008a 0x1b3c3668619176d 0x1cde5b986570cb2) (w 0x160c881670009 0x14521c7a11271 0x252453a88d2977f 0x22e410282eb095a))) (q (q (w 0x20442268737032e 0x1244249848f0f92 0x13345f48bcb177e 0x1a8c60a871301ea) (w 0x2fbc5af8b631822 0x5a460947138a06 0x2c2c07c80fd123a 0x17642ed85ed0e32)) (q (w 0x1ea45e686f10e0a 0x1c4c5dfc6a3108e 0x1c4e5f78b5f16c6 0x303e3b685531239) (w 0x228c10285ed0ae6 0x3f42668be90e6e 0x21045e480f501f2 0x22743dd880b1142))))) (q (q (q (q (w 0x7dc389889b0f72 0x3d40024713920a 0x2fbc3518a43179e 0x162818b6316be) (w 0x2f2624b8be311ad 0x2d8c5df8c150009 0x1a8c5e48bef16be 0x2efe2eb8be2800b)) (q (w 0x12b42548bbd1019 0x2fa42a38107021e 0x228c28d86770492 0x17ac2eb85ed0d7e) (w 0x1db45d0878c9823 0x229c33e8c110ed2 0x1ee440588a11082 0x7dc38980051136))) (q (q (w 0x22e2002c9050d46 0x15e420d85cb089a 0x8e42b087138afe 0x1e3624984910cee) (w 0x2e86083810f0ee1 0x3c41d1869511ad 0x93414a877104a6 0x2e840c88b73040a)) (q (w 0x204443a83670f1a 0x1e3633b8ba5179e 0x15342ae8ba311a5 0x1c4a5d0c4970926) (w 0x1e32389c4930922 0x2c6c5e5840d07ba 0x2d7c5b1832316fa 0xfc23c6c50317de)))) (q (q (q (w 0x140c0ac815313ee 0x3f45dc891c87e3 0x70c18e83f101f2 0x1c8c37e876d0396) (w 0xd8c4864ba3945e 0xf241e380570556 0x6740cf819b02aa 0x2ee6517850307e2)) (q (w 0xaac1e581a50789 0x3e407e891d06c2 0x552155c76d1772 0xd8c07c83cb01ca) (w 0xa6c1698215121a 0x2e8c02d8325175a 0x226c3dc8a2f0556 0x142f985f10f1a))) (q (q (w 0x24142f585030d46 0x19f434183fe800b 0x15641578655079a 0x1b943aa816906c2) (w 0xabe38080a30e2a 0x20f42acca9f10f5 0x19541ad878d874a 0x271a5dcc3a5172e)) (q (w 0x21f443d887f0892 0x1a0c33f8b971406 0x277c0ce89f69823 0xd6c0908b9e982b) (w 0x2c4260bc78d173f 0x11ac1ad83ef87de 0x306e1ad89e29623 0x263260ec3a51821)))))) (q (q (q (q (q (w 0x12e408e80e507fe 0x1c943a486e106c6 0x261446e43ff8456 0x230a3a4c8e31182) (w 0x1d241308957138e 0x239c4ab88c484c3 0x214a130c26111d6 0x1eac424884d0ee6)) (q (w 0x1e341ca825d04c2 0x133c4ad84550ca6 0x140c1bc83ff16da 0xa6c5d681190806) (w 0x1092130cc1d0532 0x2d6c39484cf0eba 0x18242c743ff8456 0x1d94399843b04ce))) (q (q (w 0x256c327812d0e1e 0xffc0008b6d099e 0x155432a412d8a06 0x1cb4370826706c6) (w 0x13145b6822b0e4a 0x2eb4281812d08aa 0x15ba096c2990536 0x2c443c643ff8aa2)) (q (w 0x1a0c5b38bb88e5b 0x140c5a286450c8e 0xd6c05083ee8c8f 0x2f3454f88ca87df) (w 0x305c3c683ef179e 0x140c5fb86470a06 0x9242ff871287df 0x2f2c5e68ba10cee)))) (q (q (q (w 0xd6c4f18503179e 0x191e60e8c170f1a 0x233c22689571171 0x1cce2488493108e) (w 0x10923a4c3030ed5 0x1c7c3ac81c3182a 0x2d143a686e307e2 0x6740aa475d8a06)) (q (w 0xfc43ae80570386 0x140c3a6871f168a 0x1d960cd83c68ebb 0x133c0e18653033e) (w 0x1d341f8875d0e3e 0x15fa3aec503168a 0x2f845cb498d8492 0x1a0433f843f074a))) (q (q (w 0x13145cb8b6e93c7 0x1c10589f90a02 0x16c51940078a06 0x1c1f7878d123a) (w 0x2fdc5a2876d074a 0x2a7c42340078a06 0x1a8c00383ef9196 0x1e48285f30bda)) (q (w 0x140604e81c316e9 0x278c264891d012a 0x1d343b687610e3e 0x3f407c84030a06) (w 0x17b435184cd07de 0xc0c14a43ef8be6 0xfbc48249e38616 0x12e432a4007800e))))) (q (q (q (q (w 0x29f2588c36307df 0x1cb415787010e2a 0xd6c1e542af8806 0x1c7c38a878d02d2) (w 0xabc02b81590386 0x70e2818b450806 0x30c1308bd90259 0x16c0aa8159018a)) (q (w 0x176c58881c30132 0xde43b485d70bb2 0x140c60e8c17168a 0x26c2358646825b) (w 0x2e7448e412d825a 0xa6c0aa82d3042a 0x1d74061805b175a 0x140c5a2876d07e2))) (q (q (w 0x2d443b988d68387 0x1f2446583a51822 0x4b42f881c3091e 0x1c48284030d46) (w 0x21f433b8bd4825b 0x17641d2865506b6 0x1da439988ca84c3 0x2e8a130cc1d04c2)) (q (w 0x1c7c28185010556 0xc945d742ab8e9a 0x1db4155809500b6 0x19041a68092855f) (w 0x9342e584ad148e 0x65c33b87131172 0x233c5d088cb089a 0xabc24884931022)))) (q (q (q (w 0x131c13082cf0be2 0x17ac20186a3099a 0x3f407c80f50a06 0x144828007025a) (w 0xd8445a400583ee 0x4b61c382f8800f 0x194c218808f0e2d 0x15fc08789330b96)) (q (w 0x9245f48beb0af2 0x17c43fd87e50cee 0x9862f586a30bda 0xfc61f087650811) (w 0x1fdc5da813f12e1 0x1a541d18119172a 0x14063fa879f06ce 0x94c28083dd0fd1))) (q (q (w 0xf8c14c87ff0a42 0xca42068407017a 0x2d7c3ce89390172 0x1fcc3a6877b0ff2) (w 0xac40cd83c88a03 0xfc458d840906c2 0x28bc39e850107c2 0x1adc1308b5f0fe6)) (q (w 0x66e3f686a30fc2 0x1ffc28d867d1699 0x66c2788ae10a8a 0x66e35187ed0ff2) (w 0x9862f88a9f0fc9 0x1e7c1f987730ffd 0x68c0b443c98fea 0xf241e3839b01ca))))))) (q (q (q (q (q (q (w 0xd6c1308a2f0e36 0x1fe41d287e90d06 0x66c3f986a30d6e 0x1b92002c1f7000a) (w 0x3e407e81691826 0x17642ed85ed1616 0x2d8c38089390e2a 0x217c42c8bef16be)) (q (w 0x1a8c56986b70f5a 0x3e407e82ae8337 0x1adc2f985f10386 0x2a7c41d41a38d46) (w 0x2b4c42f88650346 0x66e002819b0806 0x1ffc3fb8c190ff9 0x1fe44cf86810cfe))) (q (q (w 0x1e743f987e714ce 0x160fb80050336 0x2edc0a182730745 0x222c3db85290a5a) (w 0x66e34a836b002e 0x151c25488850d9d 0x66e44586950336 0x22342a3852b0305)) (q (w 0x12dc23984a9011e 0x15fc49985cb0862 0x19dc2ff85611262 0x1b320d1c235001e) (w 0x2fec0e1c6130d56 0x23f20cdc6950336 0xb94256863915ea 0x302430986ab05d6)))) (q (q (q (w 0x2fec0cb87370bf2 0x98644587b71712 0xd7c5ff816b01d1 0x24345fb889081d3) (w 0x3d407481e70346 0x21b413082350e6e 0x222c3db81f70336 0x220c3f585030f6a)) (q (w 0x3a638d80051012 0x5ae5f481a31711 0x24820cdc087032d 0x1edc3b941a38aa2) (w 0x277c5e942619116 0x2f1425c811d099e 0x2f3a157c5030eb6 0x30041578325063a))) (q (q (w 0xabe3b686830a06 0x140c2f6816b1121 0x2fbc602416b8fd6 0xbac074889485d7) (w 0x1ed40fb816b145e 0x202435b88831112 0x5ae00287eb111e 0x2434280c4b9099d)) (q (w 0xa54030820717a6 0x24e45d283090532 0x22440de87590cee 0x101c3b786e3145e) (w 0xc8c2f885f3081a 0x22243da816b107e 0x140c35b888317de 0xb6a0b5c0050fd6))))) (q (q (q (q (w 0x6f40408939060a 0xc8c20684070ede 0x28bc37d80e9107e 0x22243da888f0dc6) (w 0x1a843f5888317de 0x140b5869f112a 0x223a074c16b0d6a 0x5ae4d6889504c2)) (q (w 0x223a323c4a1167d 0x5341ce4713953e 0x24341ae8b0d04aa 0x225415780f901fa) (w 0x1ed44478a2f04c2 0x1a0c2f985f11112 0x1ad40b583a510da 0x3a40b58713107e))) (q (q (w 0x3a600287eb03ee 0x1edc4e782131819 0x215c3bc816b9106 0x1600287eb01d2) (w 0x24c2074c6d71769 0x228c45281f78aba 0x18da157ca3b04c3 0x2c0c25687138c2a)) (q (w 0x1c5e2d488c111d2 0xf440d81070f35 0x24c4552855d0ac2 0x23aa396c24917d2) (w 0x233c38b8769177e 0x17ac13082af0e5a 0x1a8c2d482cf0d6e 0x9862dc85bd0b66)))) (q (q (q (w 0x2394157c4411481 0x1b5c396c8db117e 0x1cde2208a308e67 0x65a3aeca3b1145) (w 0x24c2098765820e 0x15dc523824d0472 0xaac2ae8bd10172 0x2294405884117ce)) (q (w 0x28ec44d87bb1132 0x19dc2f586a30b52 0x16cc13089050eba 0x1d7600285b90b7a) (w 0x1de645f844111b5 0x1e3625685070a95 0x221647388c511c2 0xd3a45ac8cb17e1))) (q (q (w 0x18dc31c84b30622 0x23f62ae86150b3e 0x16f444c8a531141 0x21342f888b49267) (w 0x23f634888fc92e3 0x1f6451dc5f11271 0x25c447e885111a6 0x24cc5f78b5f16c6)) (q (w 0x16f42dc85a90e2e 0x214a38bc5eb0b66 0x2fca499cbcd177e 0x2f244998b7d0be2) (w 0x1a8c5f78b5f16c6 0x19f452e86369267 0x229c45084ad1726 0x16a438b89331132)))))) (q (q (q (q (q (w 0x24142f586a30b7a 0x98600282610eba 0x1ffa38bc6d70ff1 0x1fb438b875d96fa) (w 0x25c628d86d09267 0x11043fb84b709b6 0x1854518843712e6 0x1d76499875d15c2)) (q (w 0x1fb42ae89310fca 0x9843fd87f10ffa 0x16cc2de85b90b52 0x3d44ad4261800a) (w 0x19dc2ff8bd09267 0x2c0c45f88e516fe 0x65a4b9c6dd059e 0x8e405c8bdd0126))) (q (q (w 0x2f4452382ab049a 0x205c35b85eb0be2 0x22fc47286770aba 0x25cc42688cb1606) (w 0x16cc20186a30dba 0x21ca4b9c5b90b7a 0x1a0c53d887f055e 0x141c42188dc855f)) (q (w 0x2e4c43e854b0a36 0x230458183a5095a 0x8e419c827894a7 0x1a442bc859f0c72) (w 0x297633b855d0c2a 0x23943ed88d50ee5 0xe9435b85eb14ba 0x221252ec6a30b52)))) (q (q (q (w 0x23da533c67d0d02 0x21343b48b930bae 0x2b86423884510a6 0x2f741558b7b032d) (w 0x1e4a155c8cb102e 0x24c35f881d0eca 0x18dc28d834d0c0e 0xaac2568b930c82)) (q (w 0x8e41268403148e 0x65a155c6770af2 0x10c408387658912 0x8e4155880f0f0a) (w 0x19dc2bb8579049a 0xce431042ab94ce 0x239425686410c6e 0xaac2ae855f0dee))) (q (q (w 0x1adc2f58ae10be2 0x24f45298a5d14ce 0x16f42dc85a912e6 0x1bca155c6a30b66) (w 0x1fe452c8b930792 0x2fd41d287e90d06 0x16f413082ab0fe2 0x17c45174261800a)) (q (w 0x6400884148557 0x2ed445e8b930a4a 0x2fe42fe85f70936 0x157430a88fd1462) (w 0x1bdc5b088de8793 0xabc39683c90de7 0x62157c5a90d02 0x18440198413084e))))) (q (q (q (q (w 0x167423389c108c2 0x141c4ec844104ea 0x2314470855d095a 0x27cc50187df11b2) (w 0xf2633d867d0d02 0x15da3aec75d0fd9 0x2b4c43348fd8cba 0x12b45da88bc92e7)) (q (w 0x17fc37986150c6e 0x16a4399872d055e 0xf2447342af8d02 0x16a433e82af0de7) (w 0x1ccc5b08862855f 0x10f4290886b09b6 0x1e0c38a8be314fa 0x1c042eb85db0ece))) (q (q (w 0x2d7c5b189390396 0x217442c886517de 0x2b4c35b87ad10be 0x16e42d48973055e) (w 0x140c35185b30b7a 0x12743e78772855f 0x1cce36c8b9316c2 0x1cb439989c70ded)) (q (w 0x19f434086f30b52 0x1afc43546f38b52 0x151c4e286070a36 0x17ac25686dd0c6e) (w 0x218442e886910ca 0x1bcc56986b70f5e 0x16e42d482af12e6 0xabe35185b30b7a)))) (q (q (q (w 0x1ffa379c7170e25 0x17fc3798713933e 0x1fcc3ce875d0fca 0x1fec2ae87f9095a) (w 0x16a42d987fd0b72 0x1c4a379c5bd0fe2 0x1f9c3fc86f314b2 0x984157879d0fe6)) (q (w 0x17dc58b4261800a 0x2e4c31b85250bfa 0x12b444586d70c2a 0x1adc2f882ea855f) (w 0x141c59346f38d3e 0x2e4c2a5886d0a36 0x1bcc44186dd074a 0x223c25682af112a))) (q (q (w 0x22243da8931107e 0x223a379c55d110e 0x2d0420342af855e 0xdfc10c828f12ce) (w 0x22540b58bef0706 0x1bcc42b80ff055e 0x1fac44888871126 0x16cc13087b51112)) (q (w 0x142d485b90b7a 0x5ae2ee8654800b 0x2562130c1070715 0x12fc4b7428f89ee) (w 0x43c41442af827a 0x9343c345dd900e 0x1c4e36e878c8de7 0x176c0b4871b145d)))))))) (q (q (q (q (q (q (q (w 0x39438bc3c5078e 0x24c238dc3c701cb 0x924552472d8ac2 0x1d7618c82788e67) (w 0x28523c6c5f31241 0xe7414c8215064a 0x1a3412e89d1161a 0x1b0a4acc0610b6a)) (q (w 0x25be34f83e90d12 0x2ab230ec61d0d99 0x25ce35886d70d2a 0x267e1a284ab14f1) (w 0x27061ae835f0dc9 0x68a4e2c4bb1225 0x193436041a38bde 0x271e25684688bdf))) (q (q (w 0x163c12d81dd0875 0xfa41cd41dd8b22 0xd2c4de4a5386a6 0x26f60ff82c88697) (w 0x29661bb817307a9 0x26f252ec375154d 0x129424649bd862a 0x1b943b0843a94cf)) (q (w 0x29f632e84e494f3 0x4aa553c3190d99 0xe6437681a70e1e 0x1a8c43646ed873a) (w 0x2ab62ae85a28e1f 0x44e089800d022d 0x45e212890d0ebd 0x10c23afc4390b1d)))) (q (q (q (w 0x193c2c74ae1807e 0x2c2e08c84e695eb 0x2242593c4b709b5 0x20259fc8570436) (w 0x15da37dc6ff0df6 0x9d41d14ae195c2 0x251a5a6c3710d32 0x27f25b3c2370496)) (q (w 0x4a25b6c66f0cc6 0x26441bf4b6f81ba 0xfb449c4b7b8706 0x86c14a4b7d87d6) (w 0x2e5e55c837c9713 0x1b944b380f706fd 0x15ba5cec7010de2 0xa041be4ba18c96))) (q (q (w 0x2e8e1a984070732 0x2e961f4868912bd 0x1b925d7cc0702ad 0x5545dac0f901fa) (w 0x1a340918a4e976f 0x17b41058912949f 0x2efe32984de9773 0x251a5e4c9c10e01)) (q (w 0xe725e9c36b06da 0x13ec21c84df0ca6 0x55227dc68d0246 0x1dec2904bd58506) (w 0x2f9e108837c97c7 0x2fa635085f10d6d 0x14625f5c33f0c71 0x7bc2c9417182e2))))) (q (q (q (q (w 0x14660928439123a 0x2fc630a86910d99 0x2fd629486d70d95 0x29025d0cba10d6d) (w 0x12242184a418b7e 0x15ec17c8bfb8072 0x2da5ffc5ff047e 0x276444641c7838e)) (q (w 0x301619f89e49803 0x302630885630b3d 0x3036308856315bd 0x7da0e3c1d7038d) (w 0x84448e41d78b7e 0xdf4328857283ef 0x304e328892a9823 0x164260bc4ff099d))) (q (q (w 0x1ea60ec30305fe 0x28da60fc41d09fe 0x187c3664c2187d2 0x308e32686b68c3f) (w 0x309e2f98c2586fa 0x1a4430f4c298442 0x303e2a88c0e8c3f 0x15ba150c3530541)) (q (w 0x1ada615c4cf0c9e 0xe72616c6a10bda 0x17e45634bd597aa 0x13942848140985f) (w 0x1e8c294869309de 0x6400d8417082a 0x1a4c48b41418902 0x11ec3d18415009e)))) (q (q (q (w 0x281e2458a069863 0x2f1e3568693178d 0x2c524e4c1ad1391 0xda41ea48139026) (w 0x3400b8250962b 0xce019843484a3 0x1b3a21ac5990889 0x50a2ccc5250d5a)) (q (w 0x1aa41e341438366 0x1c1438c893902d2 0x126c01984608367 0x1b2a354c46f0932) (w 0x1b32619c49f093a 0x11042324c358c32 0x1d1e3a38a2e88cb 0x30de1b883731019))) (q (q (w 0x30e63cb81071031 0x50a61dc4870c81 0x130c33a40f181e2 0x30f635786cc8287) (w 0x30e640c810f1871 0x283a61fc4211225 0x652507c5ad0a9e 0x4f42774c4182e6)) (q (w 0x106c2be4c43897e 0x110e0298442988b 0x13a2556c5c31559 0x2ab222dc4ef08b6) (w 0x15e2556c2710d32 0x137a623c6630cae 0x340bf4af595ea 0x12320bfc377002e)))))) (q (q (q (q (q (w 0x216042803f05ce 0x236400d80190f25 0x72c3c1852085cf 0x108411285729893) (w 0x17c02c891e8843 0x13ee12e84fa80b3 0xf625b2c3dd16c9 0x16b459c4c4b8582)) (q (w 0x15c5e44b398a9e 0x7fc13d4bc980b6 0x271e28689c6989b 0xb9e46c801105cd) (w 0x64404581730f25 0x8dc5634c4f832e 0x11160298444958f 0x216a223c053088d))) (q (q (w 0x1224454485b80a6 0x2f4e1b48bd29153 0x2c5a21ac0510869 0x212458e4b179116) (w 0x2c162b18b04963b 0x30325c0c10b1701 0x1a6c6214c0d8b8a 0x2e5627a8b949887)) (q (w 0x2d22523c5fd148d 0xdb41304b498aba 0x28162ae8a0484c3 0x2fd24fec69b13f9) (w 0x1b6461a4bf58d26 0x1aa6354895c98a3 0x2b1a2d6c5ad1401 0xd845974a018bf6)))) (q (q (q (w 0x26e634889b8958f 0x293a597c6011809 0x142c4da4a4f89e6 0x2bc61ba8af0936b) (w 0x290a580c7a51601 0x235c5f94a439022 0x2d6e0238b5a97e7 0x2bca57ac68b15e9)) (q (w 0x1a1c35f4af38eae 0x2a8624a8aa0980b 0x2f22478c68f11e1 0x1b743b94bc9808a) (w 0x146602385188ee7 0x314e24d849f0b41 0x315602880530b41 0x1abc35586ad162d))) (q (q (w 0x5fe009817e98af 0x2ffa4dac69b1369 0x1a3428c4bff867e 0x23f633788fc8a33) (w 0x17a262cc17715d5 0x316e16085f90c22 0xe8a5a7c253169d 0x186431c4aa7954e)) (q (w 0x294e3448a5298bb 0xd4c346825d0739 0x15941178a3c98bf 0x269449a4c6186ea) (w 0x2a3e54781c0934b 0x15944b1861f04f1 0x1a442d0859d0cd2 0x864104891c98c7))))) (q (q (q (q (w 0x319e030815698cb 0x21f23c6c5af0f19 0x28e2634c8eb07d2 0x298a635c10503aa) (w 0x20c0cb4a63897e 0x17962f28abe8107 0x1acc55fc17707a9 0x31be15c82ee98db)) (q (w 0x22ba638c5f70af1 0x19a436748af8d62 0xb1616283d298e7 0x28c3ca4c758d62) (w 0x1b0c18686be98ef 0x2f5e1b58bd698f3 0x1263dc08b05f1 0x276c42a4c7d8766))) (q (q (w 0xd24411886d18fa 0x21ea63ec83d0822 0x5bc63e8c7f8dba 0x31fc2084c7d8322) (w 0x21dc63e89b71903 0x8e41c54c7d8f66 0x321611083829907 0x146c21b84db10f1)) (q (w 0x12b42e284630e26 0x107436e88731726 0x21fc43d841b098a 0x16e410b892313f2) (w 0x1fa441185031406 0x43c08583b100f2 0x3d42f98c8510aa 0x1e643b87b310e2)))) (q (q (q (w 0x15840fe8aa907a9 0x122424582c906ea 0x64c01a809308ea 0x26dc19c816f1166) (w 0x21dc03c887d1902 0x1e663e883d0f66 0x21b463e80f51251 0x14411448b80f2)) (q (w 0x122c42a810b0762 0x30aa03cc07918fa 0x16dc245c41d09fe 0x248e2f589ac9167) (w 0x1e4554c34d0821 0x624096407998fe 0x1e62ac8078825b 0x21ea0c4c44509dd))) (q (q (w 0x18e203cc07903b6 0x31422acc63f090a 0x17ac4824c7d8d5e 0x320604782f498ff) (w 0x10c2642c0fd17ed 0x2a6c4c14c878b9e 0x2c1a4c1c1770d66 0x32c0494b0787e6)) (q (w 0x136a644c191032a 0x164c2ca864f0d7a 0x10e434784f9126a 0x6a645c5b504ba) (w 0x180444b4c8d8c06 0xd4c508489785ea 0x32362fd8c8c991f 0x2bc2630c26b18c1))))))) (q (q (q (q (q (q (w 0x540078983011e 0x2e262dc8b8895e3 0x2dba5d1c6831745 0x26c608080fb1362) (w 0x324632886450731 0xe5a649c5290885 0x27ea1cbc39f0c92 0x17e400d439f8636)) (q (w 0x27ee00a800f1306 0x5bc4fd86e905e9 0xaf4578801b115e 0x3e00a800f1306) (w 0x5bc457c6e91585 0x5415e8af107ae 0x4044b3400f801e 0x2724188815a9307))) (q (q (w 0x219c2dc882082b7 0x27ee4d688d89393 0x2c1a445cc7f1115 0x1a5c5114ac386b6) (w 0x2bc63488c329447 0x127c35786910da9 0x1aa445d4b07893a 0x1e02619c4f109fe)) (q (w 0x64c0cb8173021e 0x17ac58389fa98ff 0x27ea583c8d51116 0x4741ce4c9595a2) (w 0x29444fd4c9786be 0x18be2f5862f1933 0xefa64dc6d111b1 0x1aa42318163192a)))) (q (q (q (w 0x16b42b788bb0836 0x126c24c849d093e 0x234441785af0a9e 0x14fc63f8812993b) (w 0x11dc23c846f119a 0x21846118ac48a7f 0x118c03b87f50a7e 0x15bc45d841b0d52)) (q (w 0x126c24c85ab0b5a 0x3274468854f0bd6 0x222c15e85ff0bd6 0xba61718a4d05d2) (w 0xba429fc6d913f5 0x17ac171862f149a 0x17ac29f42e3960e 0x1bea174c5eb1932))) (q (q (w 0x2ec0cf83e5042a 0x101c16c82db10ee 0x1a7c46c8ad1081a 0x127424f86b70646) (w 0x233229fc7c7091e 0x127c368862f8dae 0x1aa64df88d9093a 0x18fc4d6862f11b1)) (q (w 0x126424f86a90636 0x14fe29f882f0b9a 0x227429f8c9510ed 0xb8c424860505d2) (w 0x1274237849f1116 0xb8e15385eb08f2 0x24e2174c5c718a5 0x1dc4ae453f864e))))) (q (q (q (q (w 0x1aa606e839c8c5f 0x1a7c58b8ad111b1 0x1274237849f0d46 0x2c5a37dc47708f2) (w 0x1adc34e86a307a6 0x222e23b847908de 0x222c333866d0da9 0x248c46c849d093e)) (q (w 0x2b0a171c2e30bd6 0xb3c302488b84ba 0x127c33e8c9a8c0b 0x7842a34a4d893a) (w 0x126424e88cd0dba 0x84c1d2886095a3 0x172c45d80610536 0xc6c4d685f311a2))) (q (q (w 0xd0c4248a5111b2 0x2b443fa85a90dba 0xb8c24f86dd0c7a 0x294644e88cd0932) (w 0x1fd2568c6d90da1 0x172c1d988bb00c2 0x85c10988d110c2 0xc6c2d482950532)) (q (w 0x164a583c3431092 0x17cc4d944d789ae 0x235412e8b069847 0x27ea63fc8770b7e) (w 0x85c4e988d515e2 0x21dc63f88d10be6 0xd0c424831b0dba 0x94c12e8b3093a7)))) (q (q (q (w 0x1984334849b093e 0x18f443b89d3160e 0x127c52888cd0dba 0x274e44e82e30932) (w 0x18f24fdc23d18f5 0x274c417834915b2 0xb8c24c849f113a 0x294612e839693a7)) (q (w 0x127424f86d70da1 0x10340dd854695b3 0x126424e831b0c66 0x22ec3af88d48c67) (w 0x17b446885cb0b7e 0x2bc62d485d90bae 0xe2c178810f1155 0x2cc05586770492))) (q (q (w 0x7542a140b38f96 0x17b417587f50a12 0xf8c58b80b311a2 0x11bc4648af91886) (w 0x11dc23c8499093a 0x23343e3849b091e 0x1fd2059cc0306ce 0x2bc4175c2eb0752)) (q (w 0xb8c3e3848f0166 0x23343198ad911b2 0x21245f482ea8167 0x2b6446c88130166) (w 0x11dc23c846f0d6e 0x1bec46687c7091e 0x293436b88d88167 0xe9c41742eb8cfa)))))) (q (q (q (q (w 0x274c46682eb0166 0x2d5406189388167 0x26b420485d70606 0x1a7c1f489bf0d82) (w 0x1f1c2478ad911b2 0x19dc1248a2c8c67 0x2cc31988768df7 0x2ce4e988cd05d6)) (q (w 0x1b0435f83ed0a3d 0x18ce3b685d715e2 0x1da44b38be71239 0x14244648af10eda) (w 0x204c3fa81d50a86 0x127423780fb01fe 0x123c23b84790932 0x23644d682cf0f8e))) (q (q (w 0x123c3194a4d95b2 0xdfc4b3877d0d3e 0x23644d687c7149a 0x2a8c468463395b2) (w 0xe0a526c2250432 0x18cc5268aa38202 0x2cc43088cd05d6 0xfb402c463393a6)) (q (w 0xd5c1ac84070536 0x300c10989030646 0x17342e5882f1176 0x2b6461488d911a2) (w 0x23342d487c7091e 0x2cc43086331092 0x8dc3c0405993a6 0x2e2446840b38496)))) (q (q (q (w 0x2d4129827b140a 0x311a319c82f05c6 0x26fc43b47818166 0x1e0453e857893a7) (w 0x104c1a780b30ac2 0x1b431784e70266 0x22ec464895d08c2 0x13c461984ff09ea)) (q (w 0x126c05a80ab093a 0x18dc36e863b0f96 0x2ce24f849905c6 0x127420681bb0a85) (w 0x227418d849d8932 0xba613882e88c5f 0x235421c85b108a5 0x24e405e80c505d2))) (q (w 0x26fc5f483eb10ee 0x123c2068b55080e 0xcfc424869f0f8e 0x1264171863b0636) (w 0x174c8bb093e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,837761900406308905),(3,4501537034272000925731),(4,1823976541990731780),(7,927844339186688157),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,123156175143044),(17,468400752277372933),(23,4706014259377751952948559950749830),(25,125358017388681),(44,1908943),(49,9740061028098951421956),(50,193140408490553001469529890820),(60,106115087179830),(61,48383075459092),(62,900812294115631236),(65,720662261975359621),(66,62871706564247692854304901),(70,77380661420835825108852808),(81,14942214005766452543494),(89,1044958822500868185),(96,3837319124235667931153),(100,40136738250777),(106,9445777926758532939921),(114,2474723866150409149111769376186391),(116,140203706294487),(120,117658147291287),(137,98966516727957),(139,30225802132279410737332228),(141,17594266624019),(148,10256632915856673923090),(149,10256777031044749778962),(150,71333301871346456875720853),(160,42373889006630359676255567456345555030),(161,619044377583625478490983645330),(162,963870386017198226),(163,117659959255191),(173,4989982849109420586449462732464262),(175,70124191552762045392953493),(176,6494033124651220598837),(181,4501537039771236974642),(184,9224371956382669463709),(191,14698373267),(193,65893320173032214063456396),(196,74357424408490929508909206),(204,35667370430758769427669033),(205,779210707002622097),(209,481942341511651369),(217,1582181471483202401127201115340806),(225,140754603131115),(227,7600927848764735201414),(229,15089787958356128956422),(235,127008962420909),(238,1315893708236805254329856215789287278739849222),(251,119989614077765957342773252),(296,1026919682362613907),(303,8301962670360853946502),(304,1098977825887854739),(305,10846928735012546469922),(306,10847144907794660253730),(307,10847144912193109418018),(316,819750800968704162),(317,1035923583082487970),(318,1035927981531652258),(327,47833319415828),(334,4381418948600595886251992049705010),(336,55529028624429),(340,265742617739108393),(341,224307687571501),(343,8523368657784315240595),(354,1126029112009703599),(366,737829794609565677363315097612),(369,1941711),(371,1144042962843959422),(372,4706031595675978238039972867924033),(373,15101190263),(379,8707786535833684967581),(393,1076457628526428294),(406,14905257468874591666192),(408,510089633756252594936701231238),(410,7600927850414539522182),(416,62870636635070970534658181),(421,927838841360072838),(434,122103647846613067556470802),(448,30240126828564),(459,34088551759894),(463,797228950245154852),(484,9371990950467184025672),(488,35666780062882019517325337),(491,12550750362),(503,549504032302317587),(504,549474892626935839),(507,38387748600715076633305108),(511,486447590608248900),(521,887298196832829572),(522,109412279795844),(523,950348591616016516),(524,1022406185653944452),(528,3837377684774920298501),(535,125358017413317),(536,112163609419908),(537,125357748953220),(538,128106528039079),(541,179226167279687),(542,179227241021511),(543,179227241136199),(545,14362935495),(546,15436677319),(547,15436792007),(557,74357535088955371766227094),(562,70126220906306276448305288),(566,27179958350),(568,923326993851793540),(573,986377388634980484),(574,1058434982672908420),(576,128657491853447),(581,486445941139251220),(590,1013428677306228784),(593,22549241872),(609,119861130453138),(612,302093036734689081968336068629),(619,292185285143130405016711774231),(627,999917878962077846),(630,9445881521099734081767),(637,3800421132487614603289),(640,48383075188755),(652,65965048916467174889412824328619352068),(655,192420910907422),(656,192422991355934),(667,1008928926708973726),(668,1144036915530088606),(671,262466864780280534803291553798),(684,1153052362061488304),(685,14905446649199623692322),(701,8707903660212067082409),(704,1062977070777794724),(716,1153061708850012379),(720,1071984270166769830),(722,531458844581601302),(726,59380540940361),(750,6715430083433273114678),(752,486445941139251236),(754,130307900006578),(759,572022031244574771),(770,1067481769849749549),(774,1648378493627318318),(775,1648386740300103726),(782,9445881521099734081711),(783,1153061709118496943),(784,1144045712696983726),(785,8707655931444088512657),(788,4058752127205888016406),(791,1013428677307269297),(793,604177307281288831285569429552),(803,63170211452543651740459033),(852,4353679326865300561939),(866,69826371108926),(867,531476438982516758),(872,140754603065566),(873,62870636635070971071570060),(880,1751918947952803844),(881,26106216526),(882,1769933346462285828),(883,604186980938614244832480403494),(884,927838841628508294),(885,1254513719845685608452),(886,19607857361241940465230311890937233412),(887,26911522894),(888,14610172612439680614406),(889,69217681669002059599462444),(890,48383075442708),(891,126457260343401),(893,1031427131153162388),(894,3350797),(895,14351918195407746891782),(896,14462598659850004201478),(897,118779101842672837326028818),(898,14794640053176776130566),(899,14499618279578013556770),(900,1126002723126501533),(902,3252503),(903,102266796204086),(904,3350807),(905,1013428127148810400),(906,3219739),(907,302090315692188616834932785170),(909,302090315692188616834932785175),(912,2498849),(913,3350817),(915,3252517),(917,3350821),(918,1044961019779457187),(920,3252519),(921,1044961020786155693),(922,3350823),(923,9408884439714182652105),(924,262457192598933338478252089362),(926,3350827),(927,193133457167108237248782532614),(929,1013431975439237273),(930,38387896044061079367925786),(931,20469071950),(932,61030009716785),(933,3219821),(934,26374651982),(937,2555776747748960717202868393869318),(939,89070240825351),(941,3252549),(942,1076460377775333538),(943,35667370430758769427931209),(945,3252551),(946,923346236244992148),(948,490950640211181612),(949,61030009716782),(950,26575978574),(951,3837138964855463813125),(952,89070240825423),(953,9408852900770680668294),(956,1040454672580264008),(962,900808995714924616),(963,774708206148550700),(965,756693807639068712),(966,463926293533401129),(969,1144003375592931454),(971,1026909785281298532),(972,89070912028804),(973,1035916984536039526),(977,963859390498111574),(990,810737003167514676),(991,126456052408487),(1015,729666712316706840),(1030,864780198695960640),(1033,128657491853468),(1044,819744202422255670),(1057,51682885427225),(1069,128107467563177),(1080,77076621928288521381191814),(1090,9445876968014029176904),(1093,572013781484757033),(1099,539804123449756548447537004684),(1108,108312365498509),(1109,463041867043928677747883294852),(1110,1026913084486623269),(1111,62267243654439828041334918),(1112,102815747006621),(1113,59380406493204),(1114,1008864593734516752),(1115,16577421466),(1143,123159665246297),(1144,3468384250457521315862),(1145,4058752127206357917737),(1146,52594619603403980974112900),(1147,1004372544080232558),(1148,8301962670360853979270),(1149,837765198806908986),(1150,1062977070777917636),(1151,193133457167108237248983973894),(1152,100065961246871),(1153,29140413947945),(1154,884795),(1155,109963645911112),(1156,9224358427989453914269),(1157,60755016468759768793817233),(1158,1841990940500213764),(1159,11878801470),(1160,1941626),(1161,3911061043090265522180),(1162,3691421716),(1163,9076798003793328914582),(1164,3959857188),(1165,9076870067985375895718),(1166,1787947744971767812),(1167,193132550029958606017521565700),(1168,3984965149814423920681),(1169,1941631),(1170,1153045214564450449),(1171,71335257271255916770336908),(1172,3959857172),(1173,55528894382121),(1174,77379443674465396205240374),(1175,140200283398314),(1176,1044961022799421613),(1177,9999933508),(1178,463904850171019305),(1179,23556079694),(1180,3911061049688140677126),(1181,549504032302317589),(1182,140750441783456),(1183,4686022498754260066359),(1184,1004422574141300882),(1185,99516070494248),(1186,1049449226176331828),(1187,837758600931737658),(1188,56631627382820),(1189,8560302678878136615048),(1190,92919000727604),(1191,8412530542063915925548),(1192,69218419556783805007446152),(1193,97318120980524),(1194,9408839395470833500310),(1195,1031448023216431277),(1196,2089281329887176148009814791102489),(1197,5839028244),(1199,531458844581601318),(1200,34088551882790),(1201,1153061709118554295),(1202,70124191579785292424700040),(1203,1787958192546824196),(1204,486444289992499236),(1205,8188108845),(1206,8523653165),(1207,69825297129527),(1208,140754603065439),(1209,1148547112696766647),(1210,4686022498755333857335),(1211,9002826357370961289364),(1212,9003074085041173471428),(1213,123155503341621),(1214,8707705472689861066915),(1215,1153045213155164313),(1216,68009493651589786521206920),(1217,1787958192546947078),(1218,9445881507353758081174),(1219,9261373541367982907558),(1220,9371810715761507786807),(1221,1153061709118447831),(1222,73753182891143743202042029),(1223,8191196629828961018006),(1224,14646953513345932894214),(1225,9003042531802678108308),(1226,120409074098333),(1227,9003074085041038721187),(1228,1126002723462176941),(1229,619032286222306828269533659270),(1230,69822948237334),(1231,1153052360249286801),(1232,9445881511201578803369),(1233,74054307352222653897351302),(1234,4685936917165052977193),(1235,571991241496346666),(1236,499958389490360388),(1237,70126220906306276448059542),(1238,1040492),(1239,7416383839136319111304),(1240,133713543764444681722424107014),(1241,59380540940324),(1242,8523364151435908800665),(1243,927847637989965958),(1244,1153061707910537414),(1245,1099007517265797316),(1246,128654404575399),(1247,69823350890544),(1248,1769944893548969988),(1249,1108014716520554694),(1250,32039744327098150898679812),(1251,8560302670631463493768),(1252,1026919682362122292),(1253,1004400035360940166),(1254,7416383839136856023180),(1255,3557064729),(1256,3800358072196287201288),(1257,932345186947178544),(1258,59380608049188),(1259,100063477383175),(1260,1040457422434017446),(1261,32439150157865),(1262,73753035317191153861034117),(1263,328785314464317460),(1264,128655344099495),(1265,499956736397221924),(1266,8707786537483153735837),(1267,3837377679277832085574),(1268,396361851749179417),(1269,923333042105458836),(1270,87971467460629),(1271,73753182900152593737392292),(1272,9261328500421825994916),(1273,17047535735),(1274,3246955742287815188500),(1275,328785314934104084),(1276,3837377679277026476052),(1277,8707655931444424056965),(1278,7969961829224420925593),(1279,9261238420732495978649),(1280,1058471818326024355),(1281,17047142519),(1282,1099008066954502308),(1283,9003042556543501631629),(1284,9003042531802678141076),(1285,35737148137504),(1286,7600927850414807957638),(1287,4353895527688249614374),(1288,391847256133091353),(1289,752158315597078536),(1290,193135270555792614949463916548),(1291,3691421732),(1292,3800475178429438803972),(1293,574474001664461016664517189785),(1294,454911946379567124),(1295,55531176271892),(1296,1148555360443678815),(1297,71939609662749817773015190),(1298,671084725137514504),(1299,6778478637),(1300,531454996156563478),(1301,609121814252370951897644081160),(1302,1098981125563646100),(1303,27381284942),(1304,1148545463832297670),(1305,3246874668697624141832),(1306,779209057466744977),(1307,69826907979838),(1308,842261101785809043),(1309,32946106483764467584860166),(1310,68311208692245968312369315),(1311,131403183644834),(1312,140203236565190),(1313,702619819073323024),(1314,7986389017),(1315,1099004218328064201),(1316,531473140380385302),(1317,140750441750688),(1319,463918595274367001),(1320,463904850170945558),(1321,571992890495377430),(1322,30240126902313),(1323,109962438172777),(1324,137451504115859),(1325,1026913077574344741),(1326,137451504246947),(1327,1076430138118160446),(1328,1062975419295539364),(1329,9076798002144061104275),(1330,129205167079597),(1331,1062962225491771532),(1332,74357461301979627019452617),(1333,11073413173),(1334,55529028624425),(1335,140754602934447),(1336,9445881512850846253229),(1337,140750441807905),(1338,9445881510651823202480),(1339,1013420427010170904),(1340,25994561772635407880601604),(1341,14362787959),(1343,15034138713),(1344,463904850171043881),(1345,1026915276597567525),(1346,15033630809),(1347,102816082665626),(1348,292185285143130409415026720791),(1349,8523395679932774949014),(1350,1044961020786090153),(1351,23575750731575332173905926),(1352,15034024025),(1353,8781690636508180562086),(1354,1148548761763111099),(1355,9408902454662783312048),(1356,140200685994144),(1357,986391134744920196),(1358,67103352950441143751065734),(1359,123708011552928),(1360,38387305910397899165007878),(1361,3557064709),(1362,1044961020786090148),(1363,633902378359595156338608824470),(1364,140750441676945),(1365,1148541613527793817),(1366,1040457421293019305),(1367,129205167120557),(1368,8191327264457341984921),(1369,100617260425342),(1370,14362542169),(1371,1153061707440644297),(1372,486445941139071012),(1373,66195256380948201331654803),(1374,5973172277),(1375,1126020315916681373),(1376,8449410519962276364451),(1377,69822948237350),(1378,3557179417),(1379,3800295016303744548899),(1380,8302021209459294158998),(1381,3837386668332527419400),(1382,3726638659793410400264),(1383,1013431975909269664),(1384,140203706269889),(1385,3959857177),(1386,1112518865702125732),(1387,4353823444802960932889),(1389,123708548587673),(1390,17248559260),(1391,8781695141208057897161),(1392,604186074354943536046485864613),(1393,9408852906269715472544),(1394,4353927054535982620710),(1395,1144024266716463193),(1396,486445391383207977),(1397,999919527893885082),(1398,134702725218458),(1399,8043708269823339634835),(1401,3286111874179291240596150509764612),(1402,33249297426088779860983830),(1403,12949965645805820968966),(1404,314472436463356518572298190854),(1405,9408902454662380519569),(1406,1148541614534426769),(1407,67701543152012896275398660),(1408,415961757322706005379592093700),(1409,125359359328361),(1410,1148547113166889158),(1412,73753035317191153793925252),(1413,999917878962077719),(1414,3837170490052855488520),(1415,141570425727713258927646348601890483273732),(1416,549504032302391315),(1417,219908701601822),(1418,137451504312474),(1419,1053962173263855674),(1420,314460346208932596312183013380),(1421,35738289020969),(1422,1053962173263740972),(1423,262457192598933338477446610948),(1424,999917878961684551),(1425,4990052185540049432698621602742404),(1426,815239504021520517),(1427,531476438982516806),(1428,1053962173263904832),(1429,1053962173263806516),(1430,3837107435809445978117),(1431,923333042709495965),(1433,463926291654434857),(1434,218259903807559),(1435,252563344724350988826827685894),(1436,56631627423780),(1437,32039412150572645177507846),(1438,1053962173263822902),(1439,8412553066102185599013),(1440,119688341966159519812812806),(1441,29140078370836),(1442,48380189507591),(1443,1107986125592780823),(1444,9003074084491283243209),(1445,1053962173263708200),(1446,127005875265686),(1447,9076843046387409870887),(1448,69827176611919),(1449,23576414872910430543675398),(1450,572024230804463647),(1451,136127569858535245814340611962074212384772),(1452,212942008510163922423170252804),(1453,3062402729309374701572),(1454,215510655090718),(1455,35738087710761),(1456,9445881507353758081184),(1457,35738087579673),(1458,463906499706937385),(1459,8449446550408495513658),(1460,1328580582979977220),(1461,10883889772206170980358),(1462,8375794705194437501081),(1463,10256632915856673923093),(1464,619044377583409274917980520580),(1465,73751559361460586662789268),(1466,48380659310599),(1467,4353900032386247475235),(1468,3837251552646923583513),(1469,1787958191875850246),(1470,38387305833824612012654598),(1471,1008905833407086636),(1472,815240603533221912),(1473,4787228088294237820824163638861981),(1474,3246919713490326421521),(1475,3246910701343672049684),(1477,486445941138989091),(1478,3911061053537840578564),(1479,118479416146543790589607942),(1480,140750441676849),(1481,1153045214564786336),(1482,6308945942),(1483,486445941139087396),(1484,1153045214564819104),(1485,3837125451857222836232),(1486,1582159184632895982664006456360964),(1487,531457195313979417),(1488,59380608049220),(1489,292768064330965033),(1490,571992890495377446),(1491,8707800064226498027677),(1492,5963285945831363328468749115473928),(1493,118778917316677056522665988),(1494,468400752277348360),(1495,2109588495269298967992738181750792),(1496,59243748473242993550229637),(1497,3246847647099859902472),(1498,1769933346932170758),(1499,118780208557230421998370822),(1500,269901456819034912740255776772),(1501,9003074083389556687011),(1502,604186074244150467317208473732),(1503,4353827965996116631574),(1504,980472087565787576298069237766),(1505,3837170491702391414819),(1506,8052374120802385627220989945462790),(1507,9408938480160462266546),(1508,193135270740314107678650736649),(1509,8412192734150725451792),(1510,6346157368208307503120),(1511,262469887574431397696359268368),(1512,9003074084491283210404),(1513,99517815881786),(1514,2393542227302386215730607370190868),(1515,819754649997312054),(1516,4686022498755333808183),(1517,31435318297265438485454873),(1518,123157450342549),(1519,4501284809600976281623),(1520,31435318265738591692202009),(1521,215512735539230),(1522,141302546022500),(1524,876589),(1525,9445804952208547356841),(1526,35737349333009),(1527,35736879570961),(1528,140754603163879),(1529,9371513501274704429072),(1530,1148555359906701527),(1531,3837377679275214405637),(1532,1071984270166646947),(1533,13423386765),(1534,779210707002622085),(1535,1040457421427155113),(1536,69823915596856384637550650),(1537,69823350825001),(1538,572024230268092503),(1539,31434395847458016481959944),(1540,1108014716520554662),(1541,7121222423157345353781),(1542,129208120172745),(1543,3726688202134600597508),(1544,468429891147571236),(1545,55531981414441),(1546,328785314866995220),(1547,45084876242964),(1548,1153061707843379415),(1549,531457195314110505),(1550,4353900032388126613551),(1551,55530236583956),(1552,572022030170857527),(1553,56631627194404),(1554,7248191524),(1555,55528894341156),(1556,6778429485),(1557,3984965149813753020436),(1558,876645),(1559,1058442681066487971),(1560,77077212341178725563400278),(1562,1153061709118619823),(1563,864791745782644800),(1564,1026920231715643492),(1565,9445777915215808602288),(1566,1153061708850118843),(1567,262473816583466763872196771846),(1568,842259451914379404),(1570,9003056068993060470853),(1571,1112518865903722660),(1572,38084668550540885533786118),(1573,9224430485583491866778),(1574,1035923583283822759),(1575,628930063622343284177279025278),(1576,1148555360443310255),(1577,127558852665510),(1578,130857454854279),(1579,140204578537530),(1580,999919527893885085),(1581,9224430509775969018029),(1582,9445881513402212679855),(1583,463901001746030614),(1584,1040434329870999715),(1585,77380661366798129219289256),(1586,14646953507848106164230),(1587,3246955742287815188502),(1588,9371972910221762240575),(1589,8301877105815956168851),(1590,120409074057373),(1591,6899875013320668119180),(1592,9003069581441411858596),(1593,1153061708850028766),(1594,129205167079599),(1595,13540261456164526620678),(1596,572024230804963375),(1598,1148553157863235759),(1600,8707786537483153784989),(1601,9003042531802678059156),(1602,3837377679275214446597),(1603,8597214174826726760580),(1604,7527046287531403542660),(1605,38387195193896963911598121),(1606,8744788135113588580515),(1607,391847256133115929),(1608,54429986775078),(1609,1148541615004516551),(1611,531454995149824019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c2ec854f0ed1 0x123c35b84070d7a 0x12dc21c84db0d3e 0xa5410286328f03) (w 0x1a642ce82530cb6 0x1e0446a8c5317f2 0xc6c24d83a910c2 0x16f436b88d905d6)) (q (w 0x18ec05a834f059e 0x227441780b30156 0x126417186370dba 0x22ec17489d3093e) (w 0x18bc284850d1192 0x1b5c44e88d90166 0xc6c46686dd05d6 0xb8c02c86370c76))) (q (q (w 0x104a055c49f0932 0x1cb437d842b020e 0x26444e740b38e66 0x19540598861016b) (w 0x147c26884b70a1e 0x175c2f686bf11a2 0x2c5c3c1874d0bb2 0x2d0440981cb0e02)) (q (w 0x26b45f78b5507c6 0x12742068c03080e 0x123c23b847908de 0x1fd418d87cb0f8e) (w 0x1b7444e82eb0156 0x18dc36b88d90d3e 0x16431d833f105e 0x2ce1718499093e)))) (q (q (q (w 0x101c5f483eb1271 0x212420681bf037a 0x1b5c44e88d90166 0xc6c3e3848f0dba) (w 0xb8c02c86370c76 0x2ac3fa849f0932 0x7fc13c4059919a 0x22c08481968157)) (q (w 0xb8e33b8a088167 0xf2a174c1250dc9 0x22c0ca42eb8562 0x7a448f446f821e) (w 0x11e621c84da88ef 0x123e0048729044d 0x10ea24cc33b02c1 0xf74203449b8ec6))) (q (q (w 0x127e1f18408893b 0x18be2e284ad08c1 0x316a319c43708a1 0x11a23c0c5630d62) (w 0x129e0348429094e 0x23c177803b032d 0x1bc21484648f07 0x1f1e02c88f888cb)) (q (w 0x266a05bc059016d 0x16412f47cb80b2 0x1fd602c89a284bf 0x1ba2417c059136d) (w 0x16443846e980b2 0x6e02c801a9093 0x2c8a198c0590661 0x164506486180b2))))) (q (q (q (q (w 0x21de02c8aee90e3 0x4200cc0590031 0x1643b9401180b2 0x227602c8b828ee7) (w 0x71a1a5c0590695 0x1640a041c780b2 0x225e02c88968283 0xcd245dc0591919)) (q (w 0x164457433580b2 0x56e02c815a915f 0x15e2007c059001d 0x2a0c40f40598bd6) (w 0x18542cf48c994b6 0x23460fd8278919b 0x188a02cc20500b1 0x69c0ab48d58bd6))) (q (q (w 0x23e630c80b691b3 0x247e36786cd0a6a 0x1cda4aec01b0f09 0x171451847378b8a) (w 0x18542e286369323 0x110c52088de9337 0x26de49588dc9347 0x29a24e9c6491346)) (q (w 0x18540744a098a0e 0x283630a8bf481d3 0x110430a85c518c5 0x443cd4a4d8db2) (w 0x258a534c0190036 0x24f442849638c2a 0x1a0432489b694fb 0x16f42dc88c095b3)))) (q (q (q (w 0x2bc6324892a95df 0x64008801b0039 0x6400d87a2960f 0x32c0f24b238022) (w 0x6be0c88195035e 0x2c1a598c36f0745 0x16435b4b8382ee 0x166321864906fa)) (q (w 0x2e2633f868111bd 0x158e30d85630b4d 0x167a4c3c98717e9 0x261a42dc5a710b6) (w 0xb9a4c3c6150b8e 0x28d43e54be78a46 0x1d262eb874897f3 0x15ca039c073016d))) (q (q (w 0x86c20e8c338c8a 0xa407d8baa9887 0x2eae324837f06fa 0x168a4b8c60712e1) (w 0x1abc5fc4c5384ea 0x18dc06b863897f3 0xd140e8890a81af 0x12b40ef85489217)) (q (w 0x1114274866b123e 0x4e4284852909ce 0x318e004879498b7 0x1e5a0a0c0110281) (w 0x31ee00880190036 0x1fba0e8c1d1016d 0x4245d84c7f8032 0x1ab429786ca9763)))))) (q (q (q (q (q (w 0x2fae2e38bea991b 0x1b5264ac6af14b1 0x13b2297c6ad0a5e 0x133431944ed8d56) (w 0x19740b289fd00aa 0x13fc1bf805901ea 0x238450181390c92 0x19f452287ff0d02)) (q (w 0x20e447383c90b7a 0x280c2ae85bf075e 0xf2633e8a450ffe 0x23aa319c90b0f95) (w 0xf2633e83c915e2 0x20e41e4850911cd 0x29143ff8a03075e 0xf2633e868111c2))) (q (q (w 0x2072485c67d11cd 0x1ffc1e4890b03aa 0x114a1e4c67d148a 0xde41e0490b80be) (w 0x1132578c27f13fb 0x326e31d8c998942 0x4264ec68111b5 0x14d420b80b7094e)) (q (w 0x12f4028827704ea 0x17044ec8a8b160a 0x4e422089b5055e 0x14d43748c9a894f) (w 0x13a442684cd0bd6 0x10dc32e89030d6e 0x16fc520805918aa 0x22fc2de837f0c2a)))) (q (q (q (w 0x19ec09c84a71522 0x2bc41e486430c92 0x1a0c43d8c9d0aba 0x2da29acad900b3) (w 0x2db4518464382de 0x107445f87790b8a 0x2c0c471821b1866 0x2bc413f83c90d02)) (q (w 0x1a0c43d853500b2 0x268c0ea8aaa80b3 0x1a0440a83c90cfe 0x14d63408649136e) (w 0x25564aa866b1419 0xf2429a85290272 0x1aac356801a8a6b 0xde429a83b89347))) (q (q (w 0x166578805904fe 0x274a29ac5bd1885 0x29143fb8c9d0a1a 0x1641e486810cfe) (w 0x142c29a88be936f 0x14d652287f911c6 0x1641e487370a21 0x128a39bc55d136e)) (q (w 0x133421f844d0182 0xdfc5d587610eee 0x1f4445f89d38b7a 0x19fc32487370a16) (w 0x26dc02c84f10d02 0x14d64db80590a6a 0x141c3ce89d30fe1 0x13c44db85350a12))))) (q (q (q (q (w 0x19fc522864900b2 0x6c63f40598d02 0xf42be45358022 0xeb452287f88c93) (w 0x1e4403473780b2 0x16439b8683136f 0x14240f08ae28e6f 0x1a0c5228a7b0fd2)) (q (w 0x274e02c83c90e6e 0x274c1d68c190fed 0x291402c87370db6 0x129a02cc3c90d02) (w 0xebc41844a78a16 0x291434087f700b2 0x274e02c88328e6f 0x19c436a84e30745))) (q (q (w 0x171c2d0859f0cd2 0x1cdc1e4867b0c2a 0x1a0c43d89d304e2 0x2a460b980f293a7) (w 0x4e4294850912a9 0x1a0452287e31062 0x1664e980590792 0x16439b8271130d)) (q (w 0x16633d83c913a6 0x274c02c80e914f5 0x1b5c62d40598792 0x4e429484e700a6) (w 0x2e24284868310fe 0x27cc33d8a450ffa 0x16602c867f11ca 0x1c6a074c56518a5)))) (q (q (q (w 0x9dc1d143c997be 0x4243d1467b8d32 0x1dac35f471b8206 0x864551473798f2) (w 0x12c52487cc92ab 0x2c3d14987808e 0x27ce2498b3693a7 0x2dbc09480e706fd)) (q (w 0x2aae080891c948b 0xe0c1ab83591675 0x2b66109890317d2 0x1b02571c1090f79) (w 0x9344064af18d3e 0xc5413d4b378472 0xf4a59dc3a307a6 0x1ca0ffc3a303fe))) (q (q (w 0x10e44074073809a 0x2cea5d5c81b16df 0x30c2034b3b83fe 0x2d7c1f88a8f07c6) (w 0x127e3538355093e 0x6325efc0bd151d 0x161c32a4c19838a 0x1d343858a449867)) (q (w 0x10241948a8e948b 0xc546264c43880e 0x314e37482f8989b 0x8e400e4c558bfe) (w 0x7140e84c5b849a 0x74621c8450838b 0x31fe082810d0f45 0x326e08481030039))))))) (q (q (q (q (q (q (w 0x101c061831f151d 0x1e3c3074c9d8812 0x2cee1b78b3a993f 0xbd23c6c54f0f19) (w 0x6540cb83cf02b6 0x1ac43598b07011e 0x17ac51a87cb0cc2 0x56e1b787d3135a)) (q (w 0x3062650c3a910c9 0x304c2b94c1982de 0x328e15382029827 0x223c0078c9b02b5) (w 0x205c56c849f109a 0x21943e888cb0292 0x56e1d488a11066 0x1e5a24fc4b108cd))) (q (q (w 0xebc0ad4ca58206 0x10ac1258bb082b7 0xd6407d837e9763 0x3cc33583d4994f) (w 0x56c4734ca982e6 0x2a4625f8a9082b7 0x2cde33b8b370715 0x32ae1f483e310d9)) (q (w 0x1e2a656c24d1051 0x1642657c24d0472 0x211235dc6550d76 0x15ca658c84f083a) (w 0x94c2d04cb38846 0x8142b94cb58c0e 0x29446488a88996f 0x2a2612e85b3134a)))) (q (q (q (w 0x1d7265cc0c5151d 0x1d762d1859d03f6 0x2a461bb81331521 0xe5a656c2391959) (w 0x283a65dc0470092 0x40c5484cbd84ba 0x2a44656838a9523 0x2ec265fc10b06d2)) (q (w 0x9343cd4bb180da 0x91c1c54cc18472 0x32ce10e8cb29987 0x15ca4bec23512f9) (w 0x331e2668cc5981e 0x2c2a572c25d15c9 0x16cc2ca8629086e 0xae405b4b0b84ba))) (q (q (w 0x5cc62580189993 0x4dc2734c4b86ee 0x333607a89149997 0xdf2499c41b1265) (w 0x31ba667c967041a 0x8bc4144c6f865e 0x1254362422f847a 0x3ec28046c5892e)) (q (w 0xc0c5aa8a8e8a03 0x1b044df84090186 0xfa43e888cb0292 0x16243604cd18d3e) (w 0xd4c1f48655174a 0x56c668887a8b13 0x135451b415b9142 0x1a7c1f485890b4a))))) (q (q (q (q (w 0x16263b0843c89ab 0x257c06182ff08ed 0x292223bc4070812 0x4343c945898b12) (w 0x56c473495f820a 0x2e962ec86b682b7 0xa42d280dd08ed 0x996304826488ef)) (q (w 0x2d02668c4b70ca9 0x175c11486c117de 0x1b843b6872517d2 0x26b4016856d12ce) (w 0xd5c1ac838313d2 0x2a141bf869f0ca6 0x1fe446587d101fe 0x12e40b44cd382b6))) (q (q (w 0x2e365c6837e99ab 0x188a66bc05702b1 0x22d266cc7cb068a 0x2fa45c64cdb8bae) (w 0x86c1098768971b 0x14fe5f4853e99bb 0x1acc0bb8a9b07a9 0x334e66988a099bf)) (q (w 0x10fa670c5cb0c75 0x113e22784550b62 0x3c083810f0f15 0xa6a22ac801103e) (w 0x264a671c0610b7a 0x4f427449938cee 0x17fc3204ce5897e 0x33a61258c5499cf)))) (q (q (q (w 0x335a44bc2b9112d 0x41c20c4cd781fa 0x3c37d8931021e 0x33b60c582f899d7) (w 0x1e9458083610365 0x232c07c8cc68367 0x9fc5818c850fa2 0x56c54287f911c6)) (q (w 0x15c21b0c4030d72 0x2e1449c85510bda 0x232c58188e306c2 0xfb41f5827f0fa2) (w 0x1ae40ad8a850ff2 0x2fa445a43618806 0xfb41f5884d17de 0x3c5ee86fa8aa3))) (q (q (w 0x219440b83610aa2 0x223c0ad87f919a6 0xd8635c840307c6 0x106c0cb80d10081) (w 0x2bfc5da84b9099e 0x1f2c00e80b90e02 0x1fd4642820b14b2 0x2dcc58188e30cb2)) (q (w 0x205c0078bdd0df6 0x1fe43e887d31196 0xfac542820504fe 0xf8c447836107da) (w 0x334c43283e910f6 0x154420186b902b6 0x1ae4201815b0ff2 0x19ac2608c4a81a3)))))) (q (q (q (q (q (w 0x6bc62080f3011e 0x8e44cb40f382e6 0x2b0c5a786c0835f 0x267c2fc8b0686c3) (w 0x5dc0f280d305f2 0x22c237819702de 0x100c079801d048e 0x3c5ee800f06d2)) (q (w 0x181c35c84030dbe 0x2fbc66d86b681a7 0x34c4478b631806 0x219434f88170d82) (w 0x56c3fc80d119a6 0x2c6c42684030d72 0x6fc38040d181a2 0x13061d3887a81a7))) (q (q (w 0x22c00e455187d2 0xda40dd819701e6 0x56c40b800f17ba 0x100c6698865109a) (w 0x121c02046df8d72 0x17940f28b0700ce 0x11bc0cb82f902de 0x3164079801d0116)) (q (w 0x197436f840b0636 0xda40078bdd145a 0x28dc28d88170476 0x20cc426815b0aa2) (w 0x100c669886501a2 0xc0c39f40418d72 0x2d8c20384090186 0x1a7c3608041111e)))) (q (q (q (w 0x1fe42a887d11196 0x2194068883302b6 0x10635c840319a6 0x2192033c67711c5) (w 0x1ae42018cd30aa2 0x14fa068c0d11066 0x101c204831f037a 0x1fe43e888cb01e7)) (q (w 0x10435c840302b6 0xc7c29f404181a2 0x91c11a878a81a3 0x9043c341e5903e) (w 0x7960f2823b0462 0x11e2118c243195d 0x102e25b824189e6 0x252a23cc5091561))) (q (q (w 0x40c57144f38ba2 0x1b7e26683828aa3 0x1c6e40a800f0e35 0x300c20481a11885) (w 0x252e0ce84768feb 0x201c13085dd1459 0x312c3588018932f 0x23c1ea86b315c7)) (q (w 0x259a5a7c1731882 0x2d45624b63805a 0x310e0308298816b 0x312e02280490531) (w 0x64404581730f79 0x64a657c00f032e 0x331e1eb82b90f8e 0x28b41238b4f0f2d))))) (q (q (q (q (w 0x2064427800f1872 0x11545164cd386d2 0x2ea65d68ba899b7 0x2a3a5e0c1bd1781) (w 0x23c5714cef8342 0xe1c4148c419882 0x20f40078997048e 0x33ac41e4cf1900e)) (q (w 0x274a679c7b3100e 0x924675872d04c2 0x33c24e9c8151096 0xa5a675c36918da) (w 0x1c0438181ed03e6 0x792381cbef1806 0x207c66d84551882 0x12546024c039002))) (q (q (w 0x2572602c8c7092e 0x2b124aec0190022 0x6f40694c4186a6 0x31640478b2a81a7) (w 0x33c62f5863699b7 0x17ee30185fb1655 0x2f7a301cbef1271 0x2d1c0ab4bdf808a)) (q (w 0x33de33b8b7299eb 0x1f9a3fac7f50d85 0x19dc65f4cf9874e 0x201c42a8879197f) (w 0x10340df8b7c99f7 0x98c5b584ce99fb 0xd642c7859109a6 0xdfc1c1865106ae)))) (q (q (q (w 0x292428f4263896e 0xc0c29f88fe89a7 0x1b0420384090a3a 0x2be229fc69f146e) (w 0x1b0429f84070606 0x2914363453f8d3e 0x1b1e27a86bd0bae 0x102448a894b142d)) (q (w 0x27041cd48ff94a6 0x13c09f80b69297 0x294e1ac837e948b 0x297457cc0b31051) (w 0xd9c5eb4b6b94b2 0x2ae18a80aa97af 0x158a074c69901d1 0x1a4427643158d22))) (q (q (w 0x158e34a8b3089db 0x14ba646c6931919 0xdbc33d452f8d26 0x33fe13f86f68cf7) (w 0x33920d7c677035d 0x42c2a84ce58d36 0x169602c85a48aa3 0x1c22507c68b141d)) (q (w 0x12c4f9470986de 0x102e345840a93e7 0x1192680c0591451 0x142c50d44658b92) (w 0x32a61bb8ca89437 0x2b9265ec68f1979 0x2c67445af8b5e 0x1613f800495cb)))))))) (q (q (q (q (q (q (q (w 0x247a627c00f189d 0xdc40ff491f8d2a 0x135634384d483ff 0x274a65cc4911971) (w 0x1a1c54449d38cee 0x17262e48a1a8d0f 0x17822d7c68d0b5d 0x33ac40345e18b6e)) (q (w 0x2a263468b0a9437 0x33ba0d9c82d0365 0x2c2e20484070186 0x6745aa864d0735) (w 0x2244600888699d3 0x19245844c019126 0x29643cd46498716 0x4400d8b7099d7))) (q (q (w 0x66e3e3819a99df 0x55c030805b13e5 0x2dca681c4f71492 0x17bc5084b73840a) (w 0x8ec51645ef8d12 0x5cc0f3878a9a0b 0x65c0c88b01006e 0x20a201bc1bb037a)) (q (w 0xe8a580c1970116 0x164a683c69904e2 0xa6a684c04b0092 0x31941be4d0b97be) (w 0x2abc63685349a1b 0x1af42c74d0f86de 0x263a688c4390816 0x10ac4e3498f826a)))) (q (q (q (w 0x10324e3c5cb00da 0x342e1f583ed1a16 0x3a4689c03f0825 0x15742df8a050aee) (w 0x31c62af8c709a2b 0x48c2f78cb5072d 0x2e9e3008ba6996b 0x2efc5084d178952)) (q (w 0x34663008640977f 0x2efa1b0c68906c1 0x15542c74bbf8246 0x2d45e04d1b8bae) (w 0x21ec27d88e49a3b 0x195227dc8bf11b6 0x30fc2284d1f8e06 0x1af430484db0976))) (q (q (w 0x16ec507858f04ae 0x2e3225dc4390a9e 0x16ee07f80c9083e 0x26b21e7c3cf0329) (w 0x3d45bd47498e92 0x34861028382987f 0x1e6a691c039032d 0x3496428800f15c6)) (q (w 0x1da2693c56d13c5 0x148c4304d298bae 0x1034062844e9a57 0x1f8c3b0832900be) (w 0x17b467c874d16fa 0x1a7c27f841d0d6e 0xea43ce87f30fe2 0x12ec5d44d2d86f2))))) (q (q (q (q (w 0x1f8c194805f0e5e 0x16dc67c8b7d0e9a 0xfa43f987f1185a 0x19f427a898707d6) (w 0xde469683a909a2 0x31ac0078b008977 0x20f440381d50216 0x1fa4696ccab19f3)) (q (w 0x12ee1f4896d0976 0x16e42db83af1055 0x1f2c1e782f69a5f 0x10cc005803f007a) (w 0x2df40478d170172 0x1f842f585ed1a1e 0x1fac3f2869f0d6e 0x25b41f1879d0fe6))) (q (q (w 0x3c2a88cae85ef 0xf3e41d880503aa 0x2ce421082111225 0x27fc59d44218a9e) (w 0x1a6c1d785090272 0x34242228421117a 0x108669785830a9e 0x1cda2a8c21b1825)) (q (w 0x27fe5a8874d16ba 0x19f434f8b510842 0x40465982628843 0x28bc363890d0d7e) (w 0x2d442a7865506ae 0x13444c384b7194e 0x15ca131c4f50cfa 0x404607865506f6)))) (q (q (q (w 0xdee25b841d143e 0x1c2c21e812909bd 0x98c1bd874d0ec2 0x134425b84f5130e) (w 0x2d441e78ca70842 0xfa434f8c2d135a 0x19f469783eb07da 0x98e1d788248253)) (q (w 0x215c2db841d0aa2 0xf8c17b8129110e 0x2cba094c4bb12da 0x21e459e8a91045e) (w 0xdec35886b31046 0x201c0ea8b6b0aa2 0x13fc20e869f0a02 0x21d43d8883d0b6e))) (q (q (w 0x1fa443988551956 0xfa433e896d0252 0xea43fd41298976 0xebc41a422f90fa) (w 0x1f543fd8ad905ef 0x10ca1bdc87d119e 0x23c68b81970212 0xdbc5578c6d18f6)) (q (w 0xdec427442183aa 0x206411788670842 0x4a43fd887d1122 0x331a094c3e907c6) (w 0x1fbc009822f82e6 0x3c0478d170852 0x25b43f287e11a1e 0xfa43f483e30fd6)))))) (q (q (q (q (q (w 0x32ac4b68cf886f7 0x4a41bd83e90752 0x10ce1f48d2c8843 0x207c46483291a15) (w 0x12ee1f583ed179a 0x154610d86df0aa1 0x65c214810308e1 0x31b45a5808f1a2e)) (q (w 0x1e9c40081d5001e 0x2d4425d8aaf0aa2 0x1a7c33e86b70bda 0x14e225dc36f075e) (w 0x23c4da819302de 0x18cc3a18b4b0cd6 0x20043c081d518da 0x16e441b87a7103e))) (q (q (w 0xebc1e784bb0b56 0x98a25dc6b906de 0x16e413146338aa2 0xf8c25d88570c66) (w 0x40c414426392da 0x23c68b81970852 0x2dac35886b3167a 0x20f440381d5001e)) (q (w 0xfa41318cab12da 0x98e210812906f6 0x20d446787d515b1 0x65c2148ca486f7) (w 0x31b463d808f1a2e 0xdec427800f155e 0xea4433881903aa 0x21f4448836f075e)))) (q (q (q (w 0xf8c09482630ff6 0x19f4020412987d2 0x1fba094c12904c7 0x14fa1bdc0130016) (w 0x1a7c33e84218fea 0x1fcc3ce81290977 0x217c3d684ba8a7f 0x1b7e2dc85508c67)) (q (w 0x2d5419587210381 0x101c20483030186 0x1a7c4b687218d82 0x18ca3fac6df0cfa) (w 0x14fc09487f50752 0x2dc421480108a7f 0x19ac25e862f01d2 0x26d415784410ce6))) (q (q (w 0x12ea074c69b181a 0x4a429f87d5119e 0x10a62e8863e855f 0x3a64da865d01d1) (w 0xabc36287b10975 0x1b1421042af8252 0x4a434f867d1976 0x19f43904129855e)) (q (w 0x106c60b87f0855f 0x15840d7857f0b96 0x33dc25c80f51702 0x2eb41028215121a) (w 0x19dc13f879d0536 0x65c12680928843 0x1ff45c08a051692 0x16f42d981af0fe2))))) (q (q (q (q (w 0x2e415584210b52 0x6ec5ef8a8f0bd6 0x100c33b8a0b135a 0x1f843f9879d0252) (w 0xc8c16783eb07da 0x1086201827f0782 0x132c1c1821f1719 0x10b411784708a7f)) (q (w 0x3c6878d17011e 0x333c48e422f8f3e 0xc10f82dc8c5f 0x1db439e80bb0c5e) (w 0x2fa420682ab1272 0xb760688ca7135a 0x10843f183a70fce 0xfa43f4822f0fca))) (q (q (w 0xfac09487e10fd6 0x1e743f983e307da 0x87c1c1422f84c6 0x12ea210c62f0202) (w 0x8be3f9879d045e 0xfac1f683e305b9 0x12ec1d787b08977 0x21d225dc22f07d2)) (q (w 0xed442a4633875e 0x8bc31984bb075e 0x14ac0c044bb87d2 0x3c23f83db0e86) (w 0x111c3df801706ea 0x166c12f827d0c42 0x18ec27989510632 0x1434256807713e2)))) (q (q (q (w 0xcfc11f85ff0b9a 0xbe4045843084fb 0x2a9413e8807165e 0x20f42ff823f067e) (w 0x173435c83af0f66 0x8bc1f484bb0252 0xebc436427d84c6 0x8bc1f183e904fa)) (q (w 0x12ee33e8b5084fb 0x2d540e0874d0e3d 0x101c2048be9064e 0x2d44279c69f0cfa) (w 0x9f4319c69f0cfa 0xabe34f82ae8d8b 0x9f6362827d04fe 0x1e9439181c11415))) (q (q (w 0x9f416e82ab012a 0x2d441f583ed07c6 0x1b1633e89ad0d3e 0x1cdc2c685b30531) (w 0x1d0c28d8b270d7e 0xc8c50581d517be 0xfac1f68821100a 0x28aa38fc67d16a2)) (q (w 0x2f7c2d981390d36 0xc8c50589ff10c6 0xdbc1d488210e3e 0x1a7c5a883eb07da) (w 0x20a238fc67d17d2 0x201c42a8c6b035e 0x26b42f586c50e3e 0x4a44e385cb04fa))))))) (q (q (q (q (q (q (w 0x1b161f4822f04c6 0x4e42bc86591675 0x34ac5a5471f8d36 0x7ec38f85fd0bee) (w 0x2a441d1878b0ac2 0x20c409c869b01d2 0x172c28687a71002 0xe0a390c36f138e)) (q (w 0x98c39082130996 0x13d4094827d045e 0x1ec429f44cb8d8a 0x12ec36283e90996) (w 0x17ac38f44cb8d3e 0xe8c35b856103f6 0x2a4409c869b0f7a 0x1ebc402886301d2))) (q (q (w 0x1a7c13e836f0752 0x4a44e385cb0a1a 0x4a467d822f04c6 0x13d426583e9045e) (w 0xb7442b40e98d8a 0x32ac1d487b51112 0xf8c1f683eb01d2 0x1d0a074c633045e)) (q (w 0x1b1c0ea86bf0a36 0x7ee33e8b511002 0xca45a0898316f5 0x146c3a181bb081a) (w 0x1b1c2ec86bf0caa 0x4a42b382630ed2 0x2d441f683e9045e 0x261c0fd84b70cfa)))) (q (q (q (w 0x9f4117826309a2 0x7ee33e83ed07d2 0x7540078a390f45 0x132e42588150e36) (w 0x13a4430842711f9 0x17542eb86bf0a36 0x1a6c29fc7690bd6 0x2d442b386c58272)) (q (w 0x2a44414471f8cfa 0x1c7c41e8807001e 0xfa4286869f0996 0x32ac362888c8e3f) (w 0x2d444d681fb0e3e 0x172c286869f0ace 0x98c094867d138e 0x7ee1f180e9045e))) (q (q (w 0x26b2362c00f0f35 0x1c7e4e385cb0e3e 0x4e434d853f0d6d 0x12ec38f8cab111a) (w 0x1a7c2b381fb09ea 0x19f44e385cb0a1a 0x3a411782630252 0xea467941fb87c6)) (q (w 0x8bc0948263079e 0x32ac1d488568a7f 0x172c29f471f87c6 0x1c7c1f480e90252) (w 0x1d0a074c22f03f6 0x28dc204851b0376 0x34a44d641fb8cfa 0x19f409485670d82))))) (q (q (q (q (w 0x3c41e453f8d3e 0x1a7c25d853e8e43 0x8bc07481fa8977 0xea443140e984c6) (w 0xea441041fb90f2 0xfb41f5882305ba 0x1e9427983e307d2 0x261c56c42dd905a)) (q (w 0x19f426884f5180a 0x16cc4ff44f38d3e 0x2d445f48bdf0536 0xc8c34f867d081a) (w 0x13cc10983eb07da 0x1cd421c826689e7 0xaac2298299175a 0xe2a29fc85d0b7a))) (q (q (w 0x201c6358cad0216 0x14fc33b83a906d2 0x2f7c4c389ad1972 0x134427a8c05081a) (w 0xc8c34f867d0252 0x1c7c1f583ed07d2 0x3a413e82dd09e6 0x284a29fc22f04c6)) (q (w 0x1a6c42e83a30b7a 0x1c8e1b783a90272 0x1cd64038cbf10a9 0x217c5058bdf0e45) (w 0x14fc0fd87350752 0xfb41f584f30e3e 0xb74191812907d2 0x18cc117827d01d2)))) (q (q (q (w 0x104c081819683f7 0x2d2c68b8489085a 0x3c1b78aaf18da 0xf8c1f488251046) (w 0x200440f81d5055e 0x8bc09482630f4e 0x104a13ec1fb04fa 0x15dc1eb824b02e6)) (q (w 0x19a432c82b90af2 0xabe00787cb016e 0x2e451a8c3f1681 0x1afc28d898f055e) (w 0x1f0c40786c703aa 0x8bc0948263108a 0x19f45a883ed07d2 0x2da45d442af8bd6))) (q (q (w 0x10346858bdf0432 0x329c1f583ed07d2 0x2d045558b7a85bb 0x34441ab82dd0652) (w 0x159c3b485d90caa 0x12dc6538b510252 0x16f433e84d1130e 0x2e466482f085bb)) (q (w 0x10346858a8f040a 0xe0a279c3eb07da 0xca41408b411556 0x16444c786e909e6) (w 0xabc2d485bf1186 0x13444c385eb194e 0xf8c44388450f86 0x98c117880f03aa)))))) (q (q (q (q (q (w 0xfb436386bf0a36 0x176432a835707d2 0x4a42b382dd0ed2 0x21cc33e84b716a2) (w 0x1e12140c3e905ba 0x3c0ea8a910166 0x2ce422880f117a 0x132c38d81d517f9)) (q (w 0x2da157c84b102a 0x150c22284b30cf6 0x144284898f1562 0xdbc09c869b0746) (w 0x34a435f42dd83aa 0x13ce5a884cb8a36 0x9d45b8842d1025 0x12f447e88030f02))) (q (q (w 0xb74222865d0cd6 0x13cc6728ab1153a 0x14428485eb0ace 0xdbc09c869b0746) (w 0x10d4265847884eb 0x4e434d83a304ea 0x2d442b3836f055e 0x281213ac67d0d3e)) (q (w 0x13a45b384450cba 0x1afc28d8ce51562 0x142409c869b0bae 0x9d441f888d0ed2) (w 0x1a7c5a883e30ace 0x2be213ac5eb0cfa 0x21e400781d51522 0x9d4655883d100e)))) (q (q (q (w 0x4a413189ad0502 0x7ec074869f045e 0x221a13ac3e904fa 0x2ce27a84ff0166) (w 0x1c7c1e783a90865 0x98c1f180b304ea 0x12ec0fd80e9045e 0x2b842bc40b383f6)) (q (w 0x7ee2568ce081d3 0x336a13ac377169d 0x3be13a819301de 0x1f1c0bb86e9112d) (w 0x1ebc65781950392 0x5cc3e380ee84fb 0xfc17a87bd0572 0x2cac68b8b2f011e))) (q (q (w 0x21541b78aaf18da 0x1b0435f83e90a36 0x3c3d7833f0cfa 0x22c1238c5281df) (w 0x66c45542818016 0xb941c5419b8572 0xb760838ca8855f 0xaba172c0bf0e7d)) (q (w 0xda458a83d70cb2 0x15cc5dc856e855f 0x9a410143cf981e 0x10b603a80d884d3) (w 0x7e2219c213139d 0x176c5ab84250dea 0x1d6c5e78c2d0bb2 0x335c4fb828d050e))))) (q (q (q (q (w 0xfac1f6873f1682 0x10340ac80bf16ea 0x2d4221ac503135a 0x19f421a84798d3e) (w 0x336425480848977 0x31ec3cb83d30f96 0x1f5c63682dd0cb2 0x2abc1b4881919a6)) (q (w 0x16e46078d1e810b 0x132e1f683e90cfa 0x25f437d808518d1 0x33dc0f386f2810b) (w 0x200c42786e505ba 0x4640a684cb010a 0xf0c35c84030292 0x147a042c0f506f2))) (q (q (w 0x175c35f85911a06 0xa4466285f50bb2 0x2140ab828d050e 0x1bfc380877f0f12) (w 0xfac1f6873f0e0a 0x1a7c07e80f916ea 0x26b42f584c7099a 0x104206831b0976)) (q (w 0x300a042c67d0a06 0x207c63687cb0cb2 0x2fbc3d388011046 0x21216ec3690172) (w 0xfa416e869f16a2 0xc21240858cfa 0x47c38183650b7a 0x1d6c1f683e9029e)))) (q (q (q (w 0x1092001c3eb1782 0xc4ef8155004a 0xfac5a28bc10eb6 0x115437d88348007) (w 0xa3c32a8003103e 0x1dfc35f851f096e 0x28c61685d90bae 0xde45a28bcf0e0a)) (q (w 0x1a7c16e83eb07da 0xfa40428503135a 0xa4a012c67d0786 0x247432a81f303da) (w 0x19f426585f50bb2 0x65c0478b4a823f 0x208c40f8c6d155e 0x1d2c08f414f9002))) (q (q (w 0x10141f58bc101a6 0x1bec2dc87d4823f 0x47c02487a90532 0x3f40a884c7029e) (w 0xde401280f501f2 0x6ec4d6869f080a 0xf0c1b483e9010a 0x9633e869f16a2)) (q (w 0xc9c4168a3b1359 0x140c2068b751416 0x2bca042c3eb07da 0x5cc14982d703e2) (w 0x93411c803700fe 0xe2c0cb8191040a 0x3d407c80fd02a2 0x290c5e58bcf0cee))))))))) (q (q (q (q (q (q (q (q (w 0xda42818be912da 0x6fc0dd83eb07da 0x960128085080a 0xae440387b30c85) (w 0xbc41d382af00ff 0x20f208fc23b05f2 0x7b608f8151874e 0x3d405c89ad0bd6)) (q (w 0x2dd425d831b0e7e 0xfac1f683e9081a 0x140c23c802504fe 0xe9c40341f38cfa) (w 0x8ec19f811f0c46 0x30e433b8996823f 0x3d45e78c2d074e 0x8ec19f897d023e))) (q (q (w 0x6fc4d685eb02a2 0xfac1f683e903e6 0x19f42818479004a 0x7ce5ba80d0823f) (w 0x3d44c942af881a 0xabc0df8bcf1796 0xfac1f68be912da 0x19f42818479004a)) (q (w 0x1ef2012c11f06d2 0x20ec00789fb04ea 0xc6c07a80ff100a 0x9423c840d086a) (w 0x47e33e89ad0bd6 0x3fc4028caf1075 0x2d8c4e7427581ea 0x20ec077880485bb)))) (q (q (q (w 0x12dc147865505ba 0x175c3bf86bf0a3e 0x2f3c5e087050bb2 0x6ec0df8275168a) (w 0xfb423c8041023e 0x17ac34f802507d6 0x3be33e8503135a 0x140c33e8479055d)) (q (w 0x3fc3d68b7c823f 0x2fa408f81bf179e 0x19f4281847901de 0x3be01283eb07da) (w 0x9f40478aaf1655 0x201441d836f18da 0x10d407a80ff10aa 0x19f423c8041010a))) (q (q (w 0x21601280ef07d2 0x195416e80031041 0x1afc28f84b7051e 0x30b42ec85d70efe) (w 0x2f3c5e087050146 0x26b434f8479168a 0xfb41f585030cfa 0x1eb451d4003837e)) (q (w 0x6fc00180ff04ea 0x11e407780850376 0x9433e89ad0786 0xbc2001c3ed07d6) (w 0x79402189fb0336 0x9fc18d873f179a 0x25b44c98bca804b 0xf3a012c369004a))))) (q (q (q (q (w 0x2f2c3c587570b72 0x2164be86fb0116 0xc8c5e5803719ed 0x940428bcd12da) (w 0x65c0c8816f02e6 0x3d407c80fd099a 0xc0c2eb8bcf1486 0x1a7c4d686c10bd6)) (q (w 0x11e402084030292 0x6ec20380c30636 0x140c0018409037a 0x1eb406840258cfa) (w 0x175c5e780ff04ea 0x1a7c4d686c10606 0x6ec20380c308f2 0x140c0018409037a))) (q (q (w 0x2092001c0250cfa 0x30b43018025874e 0x11e407a82e31122 0x1ed41f583ed0cfa) (w 0xc1f18cab06ce 0x6ec0028024806f 0x52441f8037086a 0xf8c655867d08f2)) (q (w 0x34467e40258006 0x2f0201bc3ed17d2 0x2b1403d843505ba 0xdc012885701fe) (w 0x11e41f183eb0f6a 0x96001867d0a06 0x34201bc7470655 0x19bc22284e5130e)))) (q (q (q (w 0x18ec2bc8a050a7a 0x17341218c470c72 0x10418d81fb0cee 0x6cc41240418cfa) (w 0xdc4b68bcb0082 0x145e780f901fa 0x146c30383030bae 0x26b451b86c10bd6)) (q (w 0xc23c81490d3e 0x6f40dd84070186 0x19f428180250812 0x3fc3d689388007) (w 0x1b042eb8303179e 0x6f434f89ad0006 0x9420384090186 0xe33e850308f2))) (q (q (w 0x1da435a8c0f0ca9 0x212c51f8bf4804b 0x205201bc853109a 0x207440b881b141a) (w 0x13402882a48083 0xae4020816f016e 0x8b42b785a9006e 0xf4c0fc8597040a)) (q (w 0x1adc34e864b07aa 0x131c227843b004a 0x1d8413f80b9099a 0x24340f3872b0e9a) (w 0x48c1ae8095145e 0x100430782b3072a 0x1d3c3c7873d121a 0x3e41e1874d145e)))))) (q (q (q (q (q (w 0x9604a850301fa 0x131c32a839103d9 0x1a8435b85eb0bb2 0xde4012403781ea) (w 0x55c05c803706d2 0x103418d80bf018e 0xf4a012c5030006 0x19641d383d500fe)) (q (w 0x1a0c0a8823b145a 0x2e407a8369004a 0x1abc3e583be804b 0x200441c881f0f4e) (w 0xdc194840c806f 0x100c0a480b9004a 0x9fc1df40258006 0x2dd43a9838d0e7e))) (q (q (w 0xc2018149081a 0x9601285030786 0xda417183a710f9 0x1fe36b898a8083) (w 0x213442580858d5e 0x30b43a6409590a6 0xcac3a080950082 0x53a020c0f504fe)) (q (w 0x200401b883303b2 0x1abc4c5403786d2 0x23744758be511c6 0x31e1b4809505c6) (w 0xdc1468291198a 0x10407a8403099a 0x5242068b9502ae 0x140c07e80f90006)))) (q (q (q (w 0x25c1f381a70356 0x562012c025013a 0x140c2068b7505ca 0xe341df4037804a) (w 0xdc13f84030292 0x25e02381528083 0x2e1404b80410ea5 0x941e18003006e)) (q (w 0x942818b870a06 0xde28d8842804b 0x1032020cc2d1271 0x9601280978602) (w 0x3be28183e703e5 0x47e200874d0e9d 0x21e20a7c3a71069 0x1b5c5fa86cd0d2a))) (q (q (w 0x20ca0cdc4c102a3 0x22020cdc19b02a2 0x66c0d9c839074e 0x1db448e81e7147e) (w 0x2fa4167836907a6 0x140c0a980f901fa 0x6ce35781b28337 0x69c0d58b950335)) (q (w 0x2fa41e1811f013a 0xc19180ef0366 0x9604b840d004a 0x25e32281f50739) (w 0xf9c42189370a41 0x9c04040ef8006 0x19d2013c2db05b2 0xf4c2618a3f0402))))) (q (q (q (q (w 0x1abc6368a590d9a 0x1e4c0478b248103 0xb046368a5905ce 0x47e429881d14ba) (w 0x64c075810f0f25 0xb9c007808f189e 0x1ac43598853103a 0x2244f6419b8d5e)) (q (w 0x50400a80b7179e 0x1b5418b85e7147e 0x24e20f2c6930a52 0x5bc0f241ed8f9a) (w 0x7b463683d507a6 0x2fa445a8a4317e6 0xda4001838d07ca 0x940df81bd0376))) (q (q (w 0x720f2c2cf0a06 0x22fa0f9cbdd0106 0x291c08c80f513be 0x80400d81ff19ee) (w 0x20cc0f981fd058e 0x17cc4718677074e 0x2fa451786fd004e 0x21ec3a982fb016e)) (q (w 0x1a4c03f87d30fa2 0xf4c15383c30292 0xf540b78a5918da 0x43c04141f586d2) (w 0xbec3d180b70107 0x2acc34a875303fe 0x7d443c87cd01e2 0xf0c0a48a5902de)))) (q (q (q (w 0x20520fac36907aa 0x7d40fcc81700fe 0x6f40dd80030806 0x7940128405037e) (w 0x7ee126838a83eb 0x2312116c677021e 0x46452380f513be 0x8040ff801b19ee)) (q (w 0x8b43c988f5058e 0x23ac33b83a71072 0x28bc37e80270be6 0x296434d82fb17d2) (w 0x2074470875318da 0x7d43ee87df1102 0x100c0a483d3054e 0x6f41b483c30006))) (q (q (w 0xb3c0128405037e 0x2b5404041e583ca 0x1b5c33b8cad0836 0x17cc0a5887d099e) (w 0x14840138b950bd6 0x1d34517877b0dfa 0x12dc26882cf06d2 0x11f20fac50317d2)) (q (w 0x7fc05b82c90106 0x6ec0fa8ab30d2a 0x134407883d3059e 0xf540b78a590292) (w 0x7fc0f941f586d2 0x1f4c43d80b70d2a 0x6ec52c816f03ea 0x13441b483d501e2))))))) (q (q (q (q (q (q (w 0x25cc16441f38292 0x205c403869503fe 0x6fc0de800303e6 0xf5407883d3059e) (w 0x7ce0a484d106d2 0x106c47a8ad51675 0x19dc1d3822d1a2a 0x52c21b88eb099e)) (q (w 0x2e5459385eb0be6 0x1dec37e8521004e 0x20743a68a2f14b2 0x3c40f987df1102) (w 0xc0a483d507a6 0xb3c0df81bd06d2 0x1a045f484b709a2 0x1d4c17d83050a06))) (q (q (w 0x1a044c38be901de 0xf0c00181e509a2 0x9420281bf037a 0x2fa43a640278a06) (w 0x310a077c3e50e02 0x291c46281e58b7a 0x6cc35b85f311d6 0xb9c07787530612)) (q (w 0x1abc35886b30fba 0x9c33486590d3a 0x6fc0de83c30006 0x252013c025080a) (w 0x1fc3d140ef8006 0x23c0d9c197021e 0x10406341f38282 0x29740f987d117ba)))) (q (q (q (w 0x296463683d30582 0xda40cd83d502de 0x6fc0de80ef03f2 0x31e00181bb0336) (w 0x134442189871891 0xe341f28683018e 0x940df81bd0006 0x2c92063c0270a06)) (q (w 0x1f2c52c8757010e 0x1ea43d087b114ba 0x17744f540ef8086 0x6ca0a0c87b0282) (w 0x50455987cb010e 0x5bc52e83d30582 0xda46368a5907aa 0x2f740cb41b38336))) (q (q (w 0x2acc3e580870366 0x25452e82c10282 0xf546368a5902de 0x7e41b4819b07a6) (w 0x5060dd80030336 0x7fc05b80830f0d 0x296441e8ab30d2a 0x20e1b483d502de)) (q (w 0x2dc20d9c5dd1601 0x21c0cb810f0712 0x6cc55986950f96 0x66c52c808314ba) (w 0x1b5c366408386d2 0x158c1d38c4d0c2a 0x20c40b88070d2a 0xbec0a084d101e2))))) (q (q (q (q (w 0x52406380ef0ea6 0xf540df81bd0786 0x6ec013819b07a6 0x47c1b48003004a) (w 0x6ec013819b07a6 0x961b48003004a 0x330a013c6010501 0x144c4a04083821e)) (q (w 0x3be3408b26818f 0x140c0778085118d 0xc46b8493092a 0x9601288cb023f) (w 0x249a0a0c34b0859 0x2dc59e80870c02 0x1ecc30c86130dd2 0x7240ec88fa8337))) (q (q (w 0x224c52788871726 0x1b3c36886910c32 0x2024421851b0dae 0x1fc012886d111a) (w 0x3445f689388367 0x14b40cd41f397d2 0x1b5c36786cd0b32 0x6c56480b68337)) (q (w 0xafc15b818b010e 0xbe409685dd028a 0x2cbc1c5826105e2 0x201c3d9823b067e) (w 0x199c32b83bf028b 0x17ac0f9883d0336 0xf7435b8875100e 0x6cc35183df07c2)))) (q (q (q (w 0x52403f8a7b130e 0x66e28180250806 0x66c0d9c025111d 0x7fe1ee887a83eb) (w 0x23e20cdc19b03ea 0x1b5c36786cd0a5a 0x2dc08c8aa683eb 0x1b3c28d852d172a)) (q (w 0x2e40fa422d8d2a 0xc559838d0ea6 0x1ed40cd869506ce 0x223213ac0251112) (w 0x69c0d58b9500fe 0x504412427d804a 0x2240dd8887000a 0x2c5c20688090872))) (q (q (w 0x185430980ef1126 0x29c259888d0a36 0x262c36786cd0b32 0x140c0a486d703ea) (w 0x1a541b380031566 0x9413e82750602 0x9d6012888f0336 0x1413ec0d10e7d)) (q (w 0x109c40742918172 0x104205848d1032 0x32c40a881b1026 0x12cc05c829103b2) (w 0x124c59388c68197 0x20c404481408523 0x2d2a157c0a71646 0xe9c20d881f1a2e)))))) (q (q (q (q (q (w 0x2e540a5828f03e6 0xd9c0018ab3055e 0x2002157c1bb0966 0x143c15782b3874e) (w 0x10340dd800515fa 0x1adc2f582910196 0x18543098b89130e 0x1b3c36685990a36)) (q (w 0x52436b81f51316 0xd9c0018ab30a06 0x33b2065c6a30d2a 0xb8a157c2e30492) (w 0x1044718b7f19da 0xe9c4198329000a 0x1f4446583670636 0x20ca16cc84d102e))) (q (q (w 0x6ec00282dd874e 0x1f440f982d9081a 0x52435b85eb1196 0xf8406582e58d46) (w 0x940cd827507be 0x10415788ea8197 0xe9c41c8329000a 0xd9c46b87dd0636)) (q (w 0x207435186b70bd6 0xe9c41c419b912a 0x66c20681bb000a 0x1f740a481f310a6) (w 0xf74440800311ae 0x66e44a83df07c2 0x32e01280030196 0x198433589850311)))) (q (q (q (w 0x18643e341898a52 0x174a13ac6d10a8e 0x9dc2ac863d0bfa 0x143c2a587c70622) (w 0x1ba464042af8952 0x12a413a43038c02 0x18540278188860b 0x1b5c29486d1060a)) (q (w 0x146c3db8304864f 0x2024193888d1086 0xcae36b886d18ae 0x1ab459e8327100d) (w 0x1ba431e43658d56 0x14b4364883d0723 0x1adc18281f30bd6 0x1ecc3d884a9100e))) (q (q (w 0xf841ee8b3d10ea 0x9436b832b07be 0x32c35586ad0d3a 0x315c19388088657) (w 0x140dd8a0a87d7 0xe9c1818825107e 0x2e5408c83a313c2 0x2024182851b0a5a)) (q (w 0x52462b83eb111a 0xc55986ab0cc2 0x204a1f6c6d70cda 0x6ec633427584ea) (w 0x290c2ec854703ba 0x206c33f85b30d6e 0xc9c3d088111002 0x46430384d10d3a))))) (q (q (q (q (w 0x14a436886150312 0xe9c13a85030dae 0x62452280b90966 0x14a436886190c2a) (w 0xc55986ab0d5a 0x20d20c4c6d70cda 0x18f20eec81f12d6 0x143e383111222)) (q (w 0xabc1818a4703ba 0x10320eec4a913c2 0x1adc2f5863d0636 0x2e5441880050376) (w 0x1b240ee83a30232 0x524182851b0a5a 0x1a7433086590cd2 0x19b40018ab30d56))) (q (q (w 0x77625483a70dae 0x1b5c29686c90721 0x291c287854084eb 0x30b4401881904ea) (w 0x1e8440881f30bd6 0x20045f786b71486 0x19a40a484a903ba 0xc559869d0cb2)) (q (w 0x6241d386d70cda 0x31ec4c68b1c8313 0x72c02085eb0556 0x1d5c3b88bef0d6e) (w 0x2d2c4d180190826 0xf841d381890022 0x19a401283ed07be 0x1aac356869d0cb2)))) (q (q (q (w 0x32c33680031566 0x7fc44740cb8656 0x6ca0ffc0250313 0xf8417241b38196) (w 0x940ff81b307be 0xc012819b0196 0x1eb40208866804b 0x231c0f640cb90be)) (q (w 0x270404b86548337 0x184c62c8b2a812f 0x1b3c36883050cca 0x48c5ca851b100a) (w 0x1abc36b898b10c6 0xf7462087af10ae 0x166459e41b3804a 0x175456a86d71a2e))) (q (q (w 0x2e34489887d107a 0xb420d856d0bd6 0x273c03d86b7040a 0x19341ab8359100e) (w 0x21d43d880ff06fe 0x140c01281b310aa 0x21ec62088648367 0x6ce01281b303db)) (q (w 0x20ec2ff85cb15f5 0xc6c18080d10196 0x7fe05c87ad10be 0x201404481410781) (w 0x21740ff840d0376 0x21a459581a70872 0x185430980ef172a 0x29c25988630a36)))))))) (q (q (q (q (q (q (w 0x16644c586cf0d9a 0x100c0a486d703ea 0x943d781b30d2a 0xd2c2ac41ff8a06) (w 0x4641d183c1053e 0x146c29686c9172a 0x1b5c193830510c6 0x2cac33687af0d2a)) (q (w 0x7fc40286ad0d56 0x940d984030292 0x9d60cf8b8683ff 0xa7e27b84d1130d) (w 0x8a2155c4950521 0xc2418085bb03ca 0x1d6420084250142 0x24370874f0e52))) (q (q (w 0x1adc016856d0dca 0x273c13a8b4500f6 0x19341aa835706b2 0xe34001850306fe) (w 0x260ff80ff0366 0x21320f2c02510ca 0xb42f58b8d19b2 0x273c03d86b7040a)) (q (w 0x19341aa888f102e 0x232c07f850306fe 0x34620ffc7d10fa6 0x792157c4ab068a) (w 0x6ce00481b303fe 0xb960da85130a6d 0x1abc0f28ad3111d 0xb9a004c0090366)))) (q (q (q (w 0x214c2ea8d1718da 0xb420d8b8d1226 0xd6440e89cf00f6 0x140c562835106ae) (w 0x239c07f88d70fba 0x9443581b38006 0x2b4c0018009112a 0xc012800910d6)) (q (w 0x81c12b8ac68013 0x79600c8cee804b 0x792181c08316e1 0x102c42e41e58902) (w 0x212c4c5884c864f 0x22d408f81f28657 0x32ec04a831f17d2 0x102420381bd037e))) (q (q (w 0x7204ac0090006 0x297404187a300fe 0x2561b48a59012a 0x21ea08fc98b10f5) (w 0x21e408f81f38dae 0x79204ac1f9012a 0x47e36586131732 0x254446807f111d)) (q (w 0x6ec36b8b98812b 0x223444785290812 0x2404a86af18ae 0xe6c1e486b6812b) (w 0x21e453d835b03f3 0x1a8c004898b118e 0xf7e00484088723 0x7c42ed82d10e71))))) (q (q (q (q (w 0x101c35b811d05fe 0xe6c1cc83c7078a 0x1a8c0048683173e 0xe4404a41f186b6) (w 0xfb60f880948723 0x201c59e85290609 0x1ab41f688790f66 0x7e21c8c3910d56)) (q (w 0x21ec465835b0d06 0x25400486a30722 0x2540f881f283f3 0xbfc57b409583f2) (w 0x210c1cb84930a42 0x13dc4c38123177e 0x143c2a241f389a2 0x2f5c0a241f99726))) (q (q (w 0x17ac002882313f6 0x20f450d870f0d6e 0x21d4403887b01a2 0x6f40df831b03e6) (w 0x261c20484070376 0x2400181490d02 0x25604a84f709a2 0xc0a044c0890305)) (q (w 0x24bc52c8081057a 0x2061b386950d5e 0x51635581dd1645 0x184c0ec80891645) (w 0x2040a286cd03ea 0xc55985290a5a 0x51634a859906ce 0x1f1c1d380051695)))) (q (q (q (w 0x1b3c30986190d5e 0x16640a286d1060a 0x1a5400181491566 0xe9c3d3414586ce) (w 0x51636b81448307 0x5c09e85630599 0x33c08880a914e2 0xbe401a8c4d0122)) (q (w 0x9241718b9905e2 0x10440c85ff03ae 0x1b5c1d388010642 0x6fc18d80d11006) (w 0x102420381bb037a 0x20543d088110a52 0xd9c0048149028a 0x21c4d1891e806b))) (q (q (w 0xb8c17c89e517ba 0x1044718b7f0bfe 0x6f418d8321109a 0x10242038bef1636) (w 0x1f4446583670012 0xb62048c7d3102e 0xb8c1788bdd057a 0x1045f28b7f0bfe)) (q (w 0x6f418d8321109a 0x10242038bef1636 0x232c3e882dd0122 0xc0a4803511b6) (w 0x2d2a01ac3670012 0x2243098091874e 0xd9c11686cd014e 0x1a540c180810b32)))))) (q (q (q (w 0x774048408989a2 0x166404080890d56 0x2420481bb09a2 0xacc36b86950306) (w 0x1b5c35789628103 0x1abc1ea80f11676 0x524040827f000a 0x6ec26883670d2a)) (q (w 0x2dc2040c0090812 0x20c00786af14b2 0xb74068884d000a 0x20446588170fa6) (w 0x102420381bb037a 0xd42688681130e 0x1a5400481490a06 0xfaa01ac09506ce))) (q (w 0x1b5c4c5836503e2 0x17f42e586368103 0x6f40df827c8113 0x2460048409080e) (w 0x40c0850101 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8523358233),(2,102265320046633),(3,4501537034272000925731),(4,4362592281),(7,102815948365981),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,123156175143044),(17,468400752277372933),(18,463903200232415267),(19,7563980316871830511749),(23,4706014259377751952948559950749830),(25,125358017388681),(26,1148552057545302041),(27,122601385418777),(32,3726593608951045160966),(44,974901),(49,9740061028098951421956),(50,193140408490553001469529890820),(51,134705208270948),(57,905319193217540233),(60,106115087179830),(61,48383075459092),(62,900812294115631236),(63,140204511600855),(64,9408852905717744017433),(65,9002826357370961240197),(66,140202833797307),(68,9445804948358646309065),(70,77380661420835825108852808),(72,2877984834765921132550),(75,7971289067271029301775216597319684),(81,14942214005766452543494),(85,100067035119783),(89,8523358232),(90,1787958191875891206),(91,95668115996806),(96,3837319124235667931153),(99,122606016749714),(100,40136738250777),(101,8412525974134871801872),(104,2877984836415524159494),(105,118477608307068424572575750),(106,9445777926758532939921),(107,1153052362330144913),(114,2474723866150409149111769376186391),(116,73753182904656193365049544),(119,51682952798278),(120,117658147291287),(121,2877984843562349699078),(137,98966516727957),(139,30225802132279410737332228),(141,17594266624019),(143,42540468498610616692500909568696926368),(148,125352848924696),(149,10256777031044749778962),(150,71333301871346456875720853),(160,515043811100873989199422914694),(161,619044377583625478490983645330),(163,117659959255191),(167,1026921332501938216),(168,9408965508355697852470),(173,1144037463540572278),(175,70124191552762045392953493),(176,6494033124651220598837),(181,4501537039771236974642),(184,9224371956382669463709),(191,14698373267),(196,1008908583326720063),(204,35667370430758769427669033),(205,7895683892390276612112),(209,481942341511651369),(215,1062977070777671843),(217,1144017114051813401),(225,140754603131115),(226,783714856385847430),(227,869290396399935622),(229,15089787958356128956422),(232,31435871735624143573909512),(235,127008962420909),(242,75566940623005555088785586),(246,123157517598745),(248,35738087776281),(249,2555875790205806043770473943343120),(250,9408965512753744838790),(251,119989614077765957342773252),(252,9445746397715602079896),(253,9003042531802677936261),(255,1126023064426291225),(279,83571407069208),(280,1031423831544315944),(288,4353895523839958990921),(296,1026919682362613907),(303,1013405584475758726),(304,1098977825887854739),(305,15033425985),(306,727947130590235460932083179554),(307,10847144912193109418018),(308,68310876637340193592213667),(314,396351403905458196),(316,819750800968704162),(317,1035923583082487970),(320,8707678449441822711941),(327,47833319415828),(328,963835197752279119),(334,4381418948600595886251992049705010),(335,64877024714759),(336,55529028624429),(340,265742617739108393),(341,117655663738959),(343,1153049061714403473),(354,1126029112009703599),(369,1031423832416952468),(370,123160269340827),(371,1144042962843959422),(372,118780171758322814623465476),(373,6044460151296494579917000215379994),(379,1026921330622890024),(393,1076457628526428294),(394,1148547113099509926),(403,7379508334047905112116),(405,9445881521094766805036),(406,14905257468874591666192),(408,58337570675921678262050950),(410,869292046204256390),(416,62870636635070970534658181),(421,97318121750662),(432,4990047236500343923828955613192247),(445,89070643503128),(448,30240126828564),(459,34088551759894),(463,797228950245154852),(484,36876259239769118265982999),(487,257522056426302709380226793476),(488,35666780062882019517325337),(491,12550750362),(495,4362338329),(501,9408970004807829372986),(503,549504032302317587),(504,549474892626935839),(507,38387748600715076633305108),(511,486447590608248900),(517,56631157776457),(521,887298196832829572),(522,109412279795844),(523,950348591616016516),(524,1022406185653944452),(528,1787958192144269318),(532,9445804936813304217769),(535,125358017413317),(536,112163609419908),(537,29140078370841),(541,179226167279687),(542,179227241021511),(543,179227241136199),(545,14362935495),(546,15436677319),(547,15436792007),(551,98530701312902803938115592),(557,74357535088955371766227094),(562,69823436044571310682349701),(566,27179958350),(567,815246650847215749),(568,923326993851793540),(571,19607695126727539442308243745109352454),(572,8523792463),(573,986377388634980484),(574,1058434982672908420),(576,128657491853447),(581,486445941139251220),(583,128759063745601487286313205764),(588,58337054131051668133380149),(589,218258830065735),(590,35738087776304),(591,8560262138234951311496),(593,22549241872),(595,77077544427637189358575769),(608,123157450399798),(612,302093036734689081968336068629),(617,105785363075771796050657302),(618,4685936913316963606581),(619,292185285143130405016711774231),(627,999917878962077846),(630,140754603040999),(637,69521499733066483058941977),(640,48383075459091),(652,65965048916467174889412824328619352068),(655,192420910907422),(656,192422991355934),(663,140203706245335),(666,1053962173263577112),(668,1144036915530088606),(680,57181383073833),(684,1153052362061488304),(685,14905446649199623692322),(689,1148520721598955670),(701,8707903660212067082409),(704,1062977070777794724),(708,118479084213250600917860374),(720,1071984270166769830),(722,34088551882774),(726,59380540940361),(727,495452590638030889),(740,8523364146487770816665),(752,59380406493220),(754,130307900006578),(759,4685968438514153873433),(765,8744788135111843749940),(770,1067481769849749549),(774,1648378493627318318),(775,1648386740300103726),(782,9445881521099734081711),(783,1153061709118496943),(784,1144045712696983726),(788,4058752127205888016406),(791,14646953510045854253060),(803,63170211452543651740459033),(804,604184865318429931880976892068),(835,4685936913316762279977),(852,4353679326865300561939),(861,2576158204948905274243567503949862),(866,69520134489333801914761318),(872,140754603065566),(873,62870636635070971071570060),(879,6778429481),(880,1751918947952803844),(881,26106216526),(882,1769933346462285828),(883,604186980938614244832480403494),(884,97318390186118),(885,1254513719845685608452),(886,19607857361241940465230311890937233412),(887,26911522894),(888,14610172612439680614406),(889,69217681669002059599462444),(891,126457260343401),(893,1031427131153162388),(896,14462598659850004201478),(898,14794640053176776130566),(899,14499618279578013556770),(900,1126002723462045853),(902,3252503),(903,102266796204086),(904,3350807),(905,1013428127148810400),(906,3219739),(907,302090315692188616834932785170),(912,6899902028320287932460),(915,3252517),(918,1044961019779457187),(920,3252519),(921,1044961020786155693),(923,4686022498755065725022),(927,193133457167108237248782532614),(930,38387896044061079367925786),(932,69826438283313),(934,26374651982),(939,89070240825351),(942,609136625549358428175966994597),(943,35667370430758769427931209),(945,3252551),(946,923346236244992148),(948,490950640211181612),(949,61030009716782),(950,26575978574),(951,3837138964855463813125),(952,89070240825423),(953,1148541612990922886),(956,1040454672580264008),(960,129208119943341),(961,61963942288379895728021637),(963,774708206148550700),(965,756693807639068712),(966,56631627194409),(969,1144003375592931454),(971,1026909785281298532),(972,89070912028804),(973,1035916984536039526),(990,810737003167514676),(991,126456052408487),(995,1013405584475791494),(997,75564763632451740893315206),(1015,729666712316706840),(1030,864780198695960640),(1033,128657491853468),(1044,819744202422255670),(1047,106114751643782),(1057,51682885427225),(1060,9408708775135029731462),(1069,74357719596934553090203814),(1080,869292046472691846),(1083,981896881503576211),(1090,9445876968014029176904),(1093,572013781484757033),(1102,584378428746742609997659922589),(1108,108312365498509),(1110,1026913084486623269),(1111,7563944286425543966854),(1112,102815747006621),(1113,59380406493204),(1115,16577421466),(1117,1067479020399337635),(1126,9408947490659057287334),(1128,819750800968704165),(1130,6494033126851788021869),(1132,3246910701343672049672),(1143,123159665246297),(1144,3468384250457521315862),(1145,4058752127206357917737),(1146,52594619603403980974112900),(1147,1004372544080232558),(1148,1148549307223376006),(1149,837765198806908986),(1151,314472436168150064948052402182),(1152,100065961246871),(1153,29140413947945),(1154,884795),(1155,109963645911112),(1156,9224358427989453914269),(1157,31435318297265438485454865),(1158,1841990940500213764),(1159,11878801470),(1161,3911061043090265522180),(1162,3691421716),(1163,9076798003793328914582),(1164,3959857188),(1165,9076870067985375895718),(1166,1787947744971767812),(1167,77380661420831975677231238),(1168,3984965149814423920681),(1169,1941631),(1170,1153045214564450449),(1171,71335257271255916770336908),(1172,3959857172),(1173,55528894382121),(1174,77379443674465396205240374),(1176,1044961022799421613),(1177,13221666903),(1178,463904850171019305),(1180,3911061049688140677126),(1181,549504032302317589),(1182,140750441783456),(1183,4686022498754260066359),(1185,99516070494248),(1186,1049449226176331828),(1187,837758600931737658),(1188,56631627382820),(1189,118781315487992126812241924),(1190,92919000727604),(1191,8412530542063915925548),(1192,69218419556783805007446152),(1193,97318120980524),(1194,3557105669),(1195,1031448023216431277),(1196,2089281329887176148009814791102489),(1197,5839028244),(1198,1053962173263970376),(1199,9371761230047717007486),(1200,34088551882790),(1202,70124191579785292424700040),(1203,1787958192546824196),(1204,486444289992499236),(1206,8523653165),(1207,69825297129527),(1208,140754602025055),(1209,1148547112696766647),(1210,4686022498755333857335),(1211,9002826357370961289364),(1212,9003074085041173471428),(1213,123155503341621),(1214,8707705475438841536675),(1215,1153045213155164313),(1216,68009493651589786521206920),(1219,117655663738887),(1220,9371810715761507786807),(1221,1153061709118447831),(1224,1148544913740734662),(1226,120409074098333),(1228,1126002723462176941),(1229,9445881513402145833161),(1230,69822948237334),(1231,1153052360249286801),(1232,9445881511201578803369),(1233,140204578537635),(1234,4685936917165052977193),(1235,571991241496346666),(1236,499958389490360388),(1237,70126220906306276448059542),(1238,1040492),(1239,7416383839136319111304),(1240,133713543764444681722424107014),(1241,59380540940324),(1243,12953501750),(1244,1153061707910537414),(1245,1099007517265797316),(1246,128654404575399),(1247,69823350890544),(1248,1769944893548969988),(1249,1108014716520554694),(1250,32039744327098150898679812),(1252,1026919682362122292),(1253,1004400035360940166),(1254,7416383839136856023180),(1255,3557064729),(1256,3800358072196287201288),(1257,70126147110307387849490476),(1258,59380608049188),(1259,100063477383175),(1260,1040457422434017446),(1261,32439150157865),(1262,73753035317191153861034117),(1263,328785314464317460),(1265,499956736397221924),(1266,8707786537483153735837),(1267,3837377679277832085574),(1268,396361851749179417),(1271,73753182900152593737392292),(1273,3763460089245669244944),(1274,3246955742287815188500),(1275,328785314934104084),(1276,3837377679277026476052),(1277,8707655931444424056965),(1278,105564391800885),(1279,38387896309801498419314718),(1280,1058471818326024355),(1281,17047142519),(1282,1099008066954502308),(1283,9003042556543501631629),(1284,74357461315493724436447433),(1285,35737148137504),(1286,1148555359436939479),(1287,463926292795432998),(1288,391847256133091353),(1290,193135270555792614949463916548),(1291,3691421732),(1292,3800475178429438803972),(1294,454911946379567124),(1295,55531176271892),(1296,1148555360443678815),(1297,71939609662749817773015190),(1298,671084725137514504),(1299,6778478637),(1300,531454996156563478),(1302,1098981125563646100),(1303,27381284942),(1304,1148545463832297670),(1305,3246874668697624141832),(1306,779209057466744977),(1307,69826907979838),(1308,842261101785809043),(1310,68311208692245968312369315),(1311,131403183644834),(1312,140203236565190),(1314,968374536876777616),(1315,1099004218328064201),(1316,531473140380385302),(1317,140750441750688),(1318,9408879927316784357544),(1319,463918595274367001),(1320,463904850170945558),(1321,3556933651),(1322,30240126902313),(1323,109962438172777),(1324,137451504115859),(1325,1026913077574344741),(1326,137451504246947),(1327,1076430138118160446),(1328,1062975419295539364),(1329,9076798002144061104275),(1330,129205167079597),(1331,1062962225491771532),(1332,1053968771273293926),(1333,11073413173),(1334,55529028624425),(1335,140754602934447),(1336,9445881512850846253229),(1337,140750441807905),(1338,9445881510651823202480),(1339,1013420427010170904),(1340,25994561772635407880601604),(1341,14362787959),(1342,9445768899767195975724),(1343,15034138713),(1344,463904850171043881),(1345,1026915276597567525),(1346,15033630809),(1347,102816082665626),(1348,67103352950386161659338793),(1349,8523395679932774949014),(1350,1044961020786090153),(1351,23575750731575332173905926),(1352,968376734759198867),(1353,8781690636508180562086),(1354,1148548761763111099),(1355,9408902454662783312048),(1356,140200685994144),(1357,986391134744920196),(1358,67103352950441143751065734),(1359,123708011552928),(1360,38387305910397899165007878),(1361,3557064709),(1362,1044961020786090148),(1364,140750441676945),(1366,1040457421293019305),(1367,129205167120557),(1368,8191327264457341984921),(1369,100617260425342),(1370,14362542169),(1371,1153061707440644297),(1372,486445941139071012),(1373,66195256380948201331654803),(1374,5973172277),(1375,1126020315916681373),(1376,8449410519962276364451),(1377,69822948237350),(1378,3557179417),(1381,3837386668332527419400),(1382,3726638659793410400264),(1383,1013431975909269664),(1384,140203706269889),(1385,3959857177),(1387,4353823444802960932889),(1389,123708548587673),(1390,17248559260),(1391,8781695141208057897161),(1393,8043699253277296402579),(1394,1031419433027993733),(1395,1144024266716463193),(1396,486445391383207977),(1397,999919527893885082),(1398,134702725218458),(1399,125357748199465),(1400,69826908110910),(1402,33249297426088779860983830),(1405,9408902454662380519569),(1406,1148541614534426769),(1407,67701543152012896275398660),(1409,125359359328361),(1410,1148547113166889158),(1411,128657894621388),(1412,73753035317191153793925252),(1413,28714866200691005316071430),(1414,3837170490052855488520),(1415,141570425727713258927646348601890483273732),(1416,549504032302391315),(1417,219908701601822),(1418,137451504312474),(1420,314460346208932596312183013380),(1421,35738289020969),(1422,1053962173263740972),(1423,262457192598933338477446610948),(1424,999917878961684551),(1425,1053962173935091798),(1427,531476438982516806),(1428,1053962173263904832),(1429,1053962173263806516),(1430,3837107435809445978117),(1431,923333042709495965),(1432,1107988324952621206),(1433,463926291654434857),(1434,218259903807559),(1435,69218087537911223741988928),(1436,56631627423780),(1437,75566940559929319433240726),(1438,1053962173263822902),(1439,8412553066102185599013),(1441,29140078370836),(1442,48380189507591),(1443,1107986125592780823),(1444,9003074084491283243209),(1445,1053962173263708200),(1446,127005875265686),(1449,23576414872910430543675398),(1450,572024230804463647),(1452,212942008510163922423170252804),(1453,3062402729309374701572),(1455,35738087710761),(1456,9445881507353758081184),(1458,463906499706937385),(1462,8375794705194437501081),(1463,900805694293991495),(1465,73751559361460585857450021),(1467,4353900032386247475235),(1468,3837251552646923583513),(1472,815240603533221912),(1473,8634085144975337824411),(1477,486445941138989091),(1479,118479416146543790589607942),(1480,140750441676849),(1481,1153045214564786336),(1482,6308945942),(1483,486445941139087396),(1484,1153045214564819104),(1485,3837125451857222836232),(1486,1582159184632895982664006456360964),(1487,531457195313979417),(1488,59380608049220),(1489,292768064330965033),(1490,8188158051),(1491,936861435589664925),(1493,1035937875927687239),(1495,2109588495269298967992738181750792),(1496,8449514104402369257605),(1497,3246847647099859902472),(1498,1769933346932170758),(1499,118780208557230421998370822),(1501,9003074083389556687011),(1502,604186074244150467317208473732),(1503,35666558697440188184322073),(1504,119686534126683053747281926),(1505,3837170491702391414819),(1506,8052374120802385627220989945462790),(1507,9408938480160462266546),(1508,193135270740314107678650736649),(1511,262469887574431397696359268368),(1512,9003074084491283210404),(1513,99517815881786),(1514,2393542227302386215730607370190868),(1516,4686022498755333808183),(1517,31435318297265438485454873),(1518,123157450342549),(1519,2877899259225504415753),(1520,31435318265738591692202009),(1521,215512735539230),(1522,141302546022500),(1523,76775423635187974798934142),(1524,876589),(1525,9445804952208480247977),(1527,35736879570961),(1528,140754603163879),(1530,1148555359906701527),(1531,3837377679275214405637),(1532,631405944069898464147633504390),(1533,13423386765),(1534,779210707002622085),(1535,1040457421427155113),(1536,56221175390534871540105274),(1538,117656267997263),(1539,31434395847458016481959944),(1540,1108014716520554662),(1541,7121222423157345353781),(1542,129208120172745),(1543,3726688202134600597508),(1544,468429891147571236),(1546,328785314866995220),(1548,6899798442230055862412),(1549,531457195314110505),(1550,4353900032388126613551),(1551,55530236583956),(1552,572022030170857527),(1553,56631627194404),(1554,7248191524),(1555,55528894341156),(1556,6778429485),(1557,3984965149813753020436),(1558,876645),(1559,1058442681066487971),(1560,77077212341178725563400278),(1561,36876591429803774273183794),(1562,1153061709118619823),(1563,864791745782644800),(1565,9445777915215808602288),(1566,1153061708850118843),(1568,3691421721),(1569,3837251556495415623705),(1570,9003056068993060470853),(1571,1112518865903722660),(1573,57177826205703),(1574,126455314186407),(1575,76773689407023226968768638),(1576,1148555360443310255),(1578,8449387998665067561094),(1579,140204578537530),(1580,999919527893885085),(1581,1031447472118210706),(1582,9445881513402212679855),(1583,463901001746030614),(1584,1040434329870999715),(1585,1652839756150652932),(1586,14646953507848106164230),(1588,9371972910221762240575),(1590,120409074057373),(1591,6899870508621260685452),(1592,1099007517265797284),(1593,1153061708850028766),(1594,129205167079599),(1595,13540261456164526620678),(1596,572024230804963375),(1597,1053967671761666148),(1598,1148553157863235759),(1599,7896021704150952878166),(1601,9003042531802678059156),(1602,3837377679275214446597),(1603,8597214174826726760580),(1604,7527046287531403542660),(1605,38387195193896963911598121),(1606,1153061708313092311),(1607,391847256133115929),(1608,54429986775078),(1609,1148541615004516551),(1610,140200283185299),(1611,531454995149824019),(1612,7711207445555250249796),(1613,1008895387510186133),(1614,23576451838462769070538758),(1615,1765480330611736622),(1616,123157584486452),(1617,8338730053320861573163),(1619,434195),(1624,1026930677746540588),(1625,468429893160738821),(1626,574474000999981850562608422937),(1627,743151119899574340),(1628,2988579723667761725446),(1630,3800484190580187258921),(1632,8486533697737938059366),(1634,257522056426302706631447724036),(1637,8191327264457341788313),(1638,9999671349),(1640,549504032302620722),(1642,155036709797915),(1643,396339309344661509),(1644,619041353165953937988813824134),(1646,4021867632513694113829),(1647,986391133268525188),(1649,328789163828871193),(1651,9445777926760881848493),(1652,4686004453566807547935),(1653,75566350070450431110185062),(1656,1153052362061512813),(1658,609121814252091692985545334792),(1659,69218087537905727257641108),(1663,126457259827241),(1664,30240126844950),(1665,2393576899294745189339999823405078),(1666,9002853380617993003156),(1667,1040432131183288470),(1668,531481937547378695),(1670,14646953512796176924678),(1673,887299847174111366),(1675,1013422629254963357),(1677,4353922552585689817158),(1678,193138293128650120546627035142),(1680,11073396756),(1681,887297098059513989),(1682,569518312055557765267955957804),(1683,33551713352943919494979625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2564318c4110f1 0x2a64348c8f10fd 0x10e4077851b0a89 0x323c43940cf89ee) (w 0x6ec05480cf10ba 0x524287809507be 0x310440340a98012 0x307a09ec805019f)) (q (w 0x21cc43e814581fe 0x6f40df81f310aa 0x290453d8409080e 0x20422180950152) (w 0x20600480030dae 0x7cc42b808510c5 0xc34181f11882 0x10240df81bd080e))) (q (q (w 0x149459e40858012 0x20f45c98d1714e2 0x3fc03d80d10836 0x21442a87b110ea) (w 0x101c0dd81bd0636 0x12b436b85030812 0x7b4040813d0012 0xf02042c0350103)) (q (w 0x100c0a4809104fe 0x1ada048c7ad10be 0x192c2a785550ed2 0x25460e8090812b) (w 0x102420381bd01a2 0x2174434867f0b62 0x246004885f0f5a 0x2a637880b50e7d)))) (q (q (q (w 0x12f45fa861303c9 0x291427786730cd6 0x3cc25480a905f6 0x111434a89250a8e) (w 0x6ec20385290dae 0x2a60048409037e 0x2b14357835507d5 0x1b5c02180b5923e)) (q (w 0x2a43e480b4827b 0x10240dd8925027a 0x6f429486d70012 0x2e72054c0090812) (w 0x6f40df8c1d083e 0x19441ab84090192 0x22f456284070b62 0x2a446f87cd118e))) (q (q (w 0x2142054c0590012 0x2d644987db0f96 0x79421c8973110d 0x2eac0798c57016a) (w 0x3bc1a883550926 0x146c29284a9158a 0x6ec2a2854b15fa 0x1b5c34a80090812)) (q (w 0x143c02c829f09ee 0x2440a480a909a2 0x2a636b8b608123 0x1ef4043806901b1) (w 0x215c00787cb14b2 0x1ebc402869d0d46 0x307406540699076 0x17ac32085a90b96))))) (q (q (q (q (w 0x34404a80690d6e 0x6ec0de81bf0636 0x21a433f8409080e 0x1a6004885f0f5a) (w 0x1adc0fa820511a9 0x3cc357884b139e 0x2b143268355111a 0x1f3446388150f9e)) (q (w 0x24203831b0d2a 0xb42b68116816b 0xd644e7807b0d6e 0xa7c562864d06ae) (w 0x16422480b509ee 0x10240dd80a901fe 0x1b5c55b40c98012 0x1b5c06480688197))) (q (q (w 0x2caa048c091095a 0x28346468b990d56 0x45e30a86d70a52 0x52c09ec51b1729) (w 0x219c20e895b0a8a 0x143c22188631482 0x1b5c0a481bb022e 0x45e004840910ba)) (q (w 0x45c256890f14e9 0x336208bc6d70012 0x1f5c42788910d5e 0x17ac16a8a051032) (w 0x1ec35b82050ada 0x101c3268355139e 0x3fc0048503158a 0x21401a8091022e)))) (q (q (q (w 0xd54357888e8123 0x45e4328ac503fe 0x45a0c1c5330d9d 0xd601a80850122) (w 0x2efa042c07508c5 0x1f1c2a340918d1e 0x21b20eec6190c4a 0x236a0f2c35306aa)) (q (w 0x116c22241ed991e 0x1a540fa41ff89de 0x21ec0f68864845b 0xd432c807e83db) (w 0x104190840680ff 0x9f61ef81bd037e 0xa7e32e86571411 0x6fc2038c1d0081))) (q (q (w 0x153c2d583df037a 0x1132159c0090cfe 0x1d8c3ba843f0946 0x30b40df876d0dc6) (w 0x2420e85b70812 0x22fc3bc899085b3 0x238c15988e505b2 0x1fc28188cb0fa2)) (q (w 0xd433b84d10cb6 0x20403f811685bb 0x30d405b407f85ba 0x13745a3859085bb) (w 0x2922181c6570cbe 0x181c1814305887a 0x195c36786cd0a36 0x1b5c5f843038cb2)))))) (q (q (q (q (q (w 0x237415988df06cb 0xe4603f80350cb2 0x21f4159836510fd 0x261c203839103e6) (w 0x6f40df86770556 0x2400183df0102 0x29ec28180350cb2 0xbfc203408180fe)) (q (w 0x6f40df8041072e 0x19dc09188e307be 0x236c46587d110f6 0xd4040800903da) (w 0x18540a8408180fe 0x236c040838d0cb2 0x231c3e682b311be 0x19dc46e807f006a))) (q (q (w 0x54603f803510c6 0x16cc0348677029d 0x2542a583030a1e 0x2acc0fa84b301a2) (w 0x195c32f80030292 0x6ec25b80810cb2 0x261c15583df037a 0x544340840700fe)) (q (w 0x1b5c00480350a06 0x146c0fc40698b06 0x23a433b8868829f 0x143c57e822c83db) (w 0x7b452089910fae 0x53c077843700d2 0x196432d81490dae 0xd41ef81bb0102)))) (q (q (q (w 0x1a603f850302a2 0xd40348067022d 0x2cd43b640698102 0x3bc0a58a1f0566) (w 0x261c616814f172a 0x5241ef81bb0556 0x1fc36b86810a06 0x216a0a7c06902a2)) (q (w 0x101c190883304e2 0x6fc47280410c2a 0x1f441ef82b3037a 0x24034814f1196) (w 0x1fc01a86570cb6 0x148407740698102 0x1d343b1877b087a 0x2020a7ca1f0eda))) (q (q (w 0x1a403f88db016a 0x1f6c21c87c2816b 0x2bf428d822d01de 0x110c0dd85451482) (w 0x19e41ef86d70a1e 0x19640a481170192 0x204281807f006a 0xd605a806906f2)) (q (w 0x3c04182610f25 0x101c06888530476 0xf7c44a81bd06d2 0x1f74004888103e2) (w 0xd4001881d11ae 0x1f7400480f280d3 0x1fe001803511ae 0x2252034c3a700d1))))) (q (q (q (q (w 0x21ac56283550366 0xd400180690103 0x100c0a483be80d3 0x2ef43c940b580d2) (w 0x17fc124810713ca 0x10404188eb05c6 0x6f418d832110a6 0x10242038bef1636)) (q (w 0x20e440e88d70fba 0xd4001800900d2 0x104a064c0b506ce 0x924399872d04c2) (w 0x172c03f88530106 0xd4001881d0fbe 0x20e06480b506ce 0x235c3ee800904f9))) (q (q (w 0x347205ac003006a 0x21ac20383df0642 0x20e405a88eb0106 0x235c3ee800900d2) (w 0x2f9a034c003006a 0xb64462829f181a 0x2cbc616814f11c2 0xf7c42981bd0476)) (q (w 0x2074473850300fe 0x235c3ee82b311da 0x19dc47580b51072 0x1fe001803500d2) (w 0xbfc1d383971101 0x6fc0a58041080e 0x20e41ef807f037a 0x2433b88eb016a)))) (q (q (q (w 0xc03488d70fba 0xd40018081006a 0x2665b838a8007 0x195c02984ef0f9d) (w 0x149462c40358cba 0x1fe15181ae80d3 0x2da040c53302e1 0x7da041c927010e)) (q (w 0x19bc51e40b5844a 0x17f432040c98ce6 0xf9418f840681e7 0x53e0718654822f) (w 0x54624b8c770c1d 0x164a0b8c19f11b1 0x6ce34084390b62 0x101c17e82d10e7d))) (q (q (w 0x1a8c35b83c507e2 0x30b45f4884e837b 0x7c65138824837f 0x7ce10b85f313a9) (w 0x18542d341f78b72 0x210410b8826844b 0x1a44112422d9146 0x9860708654844b)) (q (w 0xb2a13ec5cd19cd 0xa7e334855f07aa 0x171c159c6911199 0xf1418386c08597) (w 0xb1c1e942d187ea 0x11bc0d6819685b3 0x71a140c2810116 0xcc417a42ff950e))))))) (q (q (q (q (q (q (w 0x31b443b43038582 0xf141298ca2860f 0x1da218fc35b0732 0x2f7a1b2c6b71a36) (w 0xfa447f4391833e 0x1b043a4840687bf 0xf521f5c69f0cfa 0xdac4bb43ed81d6)) (q (w 0xe741868bc887eb 0x109612e8a510b5e 0xb7436781b507a9 0x10b62da8c4285bb) (w 0x10f402d8bb70ec1 0x97412c81ab13e6 0x210c1ce8a1104aa 0x10d609184b709be))) (q (q (w 0x195222ac6151879 0x1a9c5ec445b8d46 0x164340886288c7 0x12ae355861c88df) (w 0x177c0f580df163d 0xa44d383c70d82 0x69c09544bb85a2 0x13aa095c39d0732)) (q (w 0x1db2099c4bf0266 0x132e31784c397d2 0x27ba274cca70202 0x13d407744f38aba) (w 0x14de65389128a67 0xdf207bc0f714a5 0x2b1229ec20906ae 0x195229fc9e90ca6)))) (q (q (q (w 0x10741e745978bb2 0x67c1848bde8b33 0x16ee20382950536 0x1840ab80c50945) (w 0x179e5868b0e8bbb 0x17d62fb85fd0021 0x15fc0ff879b0a46 0x19cc1b6836b0afa)) (q (w 0x8141c586710cce 0x179c19288e50536 0x7b420d85dd0232 0x2b34228845311d2) (w 0x2ed43b08777087e 0x234c3ec80f501fa 0x140c586886909a2 0x20dc461806119fe))) (q (q (w 0x14dc263859683ff 0x1776494835500b2 0x179e35986b114d1 0x1e6a301c2ff0325) (w 0x1ff230ec247046a 0x18ce08586238006 0xfc450b847706fd 0x39435b464386b6)) (q (w 0x1a0c1cd83c707e2 0x39635183dd06b6 0x1d24360467b91a6 0xea43fe46c78d3e) (w 0x23a237ac8a50006 0x187442881f71982 0x1bf600180b28c3b 0x1bd237fc5f31741))))) (q (q (q (q (w 0xc3c16446f5874a 0x108c48e42df85be 0x108e34986cc861f 0x262a331c66318e5) (w 0x23c2381c6af0db6 0x4840a982750342 0xecc28187fc84eb 0x206c0ed80048e37)) (q (w 0x1c7e1d888370766 0x55c0ff81bb14f9 0x1bd443f837913be 0xec441b88c300c2) (w 0x206a0ffc3b30ffa 0xc6c208872383b6 0x1840ff83950532 0xecc3fe88c30dee))) (q (q (w 0x1c6c36e83b1106e 0x20ba0ffc6f510fe 0x1b7420885490a56 0x1c8c38dc507095a) (w 0x206a0ffc7db03fe 0x277c08c81b902de 0x85c0f6838b01ea 0x20bc4618ce3040a)) (q (w 0x104438d88510636 0x1ff41bc87db153e 0xda436e88370766 0x1a0c0ff8a370a36) (w 0x1c0c47686f510fe 0x7fe39183b10e3e 0x206c3ed81db0ee5 0x4f45cc470391da)))) (q (q (q (w 0x20bc0b783d50bce 0x1b743ed81db0822 0x48c4ce889306d2 0xecc3fe81ff11be) (w 0x206c38186f510fe 0x7fe353893e827b 0x224a09ec13d11c9 0x229437a887f0cf6)) (q (w 0x188c45246f5827a 0x296430e4623827a 0x23b4357881b106e 0x229431181490166) (w 0x178230ec6f5027a 0xed430e47038be6 0x28d4428461d8c46 0xed416e883703ee))) (q (q (w 0x18741c5865703da 0x2cc47686af0dae 0x23941b483790fb6 0x206c09e88a50c66) (w 0x4f631181490dea 0x34920f6c10d0715 0x1f6c045808f19be 0xd541e542dd90a2)) (q (w 0xae40c382f48c3b 0x2962311c1c705fe 0x22c047879b0bce 0x18ce10d8c268bcf) (w 0x1b1608181090d89 0x10420c2c18505fd 0x44c0c2816f10e2 0x1bd605a876c8227)))))) (q (q (q (q (q (w 0x40403d802d0705 0x179e00785e680f7 0x15fa38dc36f07a5 0x2f4229471f8496) (w 0x1ca60078cea8e47 0x180a25dc6a70975 0x1f6c2f381970226 0x206c0ed89291126)) (q (w 0x239409e886901fe 0x44e3fe8003114a 0x21fc10983ab106d 0x4f44348c41139e) (w 0x179e3fe8003114a 0x2144089840f02c1 0x1f6c40d81db0bce 0x229409e886911ca))) (q (q (w 0x3172089c7fd0006 0x295441b440f8666 0xdd406383d48bcf 0xddc063472b802e) (w 0x1cac51f83d307ae 0x1cae35786cd0d9e 0x1032399c0b311d9 0x25fc67f47358b76)) (q (w 0x7540a488d30e6a 0x239436b81131036 0x4f443482130646 0x306457287288e73) (w 0x1ce442882dd0d8a 0x1ca6357881b0226 0x4f447486df10d1 0x65a394c8370e52)))) (q (q (q (w 0x30a442882dd0d8a 0x4f4434881b03aa 0x315239cc11311ca 0xb74362823f1832) (w 0xb7608987db10a2 0xd2c57d88f90c71 0x77436546c58dae 0x29a403485250cca)) (q (w 0x1abc3ed85f70bfa 0x23d2034c8e50dae 0x311c09783db048a 0x5bc0fa81b90cce) (w 0x1b1405880a70a5a 0x173416e82cf00d2 0x1abc394873911d2 0x44c40d81d50fb6))) (q (q (w 0x44c0a4873311ca 0x4be274837e80d3 0x224c33d83af10fd 0x17720eec11300d2) (w 0xdf408081f58412 0x77441b837f0d6e 0x1a444983550d46 0x4f443488d30fb2)) (q (w 0x24640fa86b680d3 0x329c26541dd8d46 0xedc2f3887e83eb 0x1f6c6058851075a) (w 0x239408988a503c2 0x1a6034813d10d2 0x72089c01b0599 0x4f600a800b0026))))) (q (q (q (q (w 0x2032166c3ad02b5 0x4c3cf83ad0166 0x158c3ef80150016 0x2032059c04f00a2) (w 0x2c00982dd8006 0x2b3a1edc0b3002a 0x10e403084530942 0x1b745c944cb83b6)) (q (w 0x2cc27e84cb0f86 0xeac3d385b30f9e 0x14e40ed869900d2 0x13c0288563132a) (w 0x4f43d983db0d36 0x2b405280af11f6 0x5400580130f32 0xf6e001837a8167))) (q (q (w 0x23ec1b780b30745 0x2b40528051009e 0xb72059c7b3015e 0x4c1d4837b074a) (w 0xb763d980150016 0x2cc16e8ad30f5d 0xb741d6879e85bb 0xebc3d342dd8f66)) (q (w 0x10c1bf810103ba 0x2cc1aa87b30f92 0xf6c3d983a90f5e 0xb743dd40b3802a) (w 0x2b6c3dd40b38166 0x14a43ef8a3707d2 0x1f0c3cf84e70a36 0x13fc28187cf0fa6)))) (q (q (q (w 0x1a0c029804f09ea 0x13aa16ec4f10166 0x2b2a1edc6570cba 0x1f2407244cb80c2) (w 0x23c0bb848089d3 0xa5a240c1970322 0x1eba05fc295017e 0x7e409e45638766)) (q (w 0xdec421851b09a2 0x76c36e80b3002a 0x543cc83790ac6 0x7e609e800b0026) (w 0x540278b811301 0x4c3cc879f009a 0x13600180150016 0x102c12e89710b29))) (q (q (w 0x1b5c52080690872 0x1343e180b300a6 0xed43d380b30d06 0x2034001879f027a) (w 0x5400580130f26 0x153432d80088ac7 0x1f6c072822517a6 0x158c3eb841d197a)) (q (w 0x1f0c02980510f92 0x4f41da87a7009a 0x1e7c05987991702 0x1e4c0fc880d0006) (w 0x1bf400a800b0026 0x4f402683b514ae 0x7e440680030f3e 0x2600a80130016)))))))) (q (q (q (q (q (q (q (w 0x136029804f07b5 0x17cc20883430f0d 0x14ec28387c31166 0x19dc01a804d0fae) (w 0x76c00487cf009e 0x4c00a8799027a 0x301c4ef41f98016 0xec43d38a5700c2)) (q (w 0x112405984110636 0x76c1d9837b0dba 0x2c00980150f32 0x2cc341813d146e) (w 0x89438987c2844b 0x76c00487cf0a36 0x2c00980150f32 0x9742164225827a))) (q (q (w 0x104418d83490f4e 0x4f41edc0b30dba 0xf4c54f8a3e8a77 0x13bc337866b0b4e) (w 0x1f0c29d87db0d2e 0x2f4c11284e70a0e 0x14c028804f11f6 0xdec05780ad014a)) (q (w 0x76c00487cf0766 0x2c00980150f32 0x177c3a640a5827a 0x1dec38a8169079a) (w 0xfcc231851f023a 0xd6c5cf899d03fe 0x1f2434f80b30d06 0x241d9837b014a)))) (q (q (q (w 0x47a052c7bb002a 0x30c427786730cd6 0x14a434986db015b 0x13c0fc80a50f26) (w 0x76c00487cf00a6 0x4c00a8799027a 0x2b2052c7bb0016 0x14a434986db006a)) (q (w 0x2c02780130f26 0x76c3e78053002a 0x1440278a22806b 0xf6c03440ad80a6) (w 0x139c28387c3015a 0x7fc231851b0c0e 0x2c0278013128e 0x2be0598053002a))) (q (q (w 0x13bc51f866b07a5 0x1f5c34b80ad0df6 0x295c26585990fb6 0x13c27385070f86) (w 0x3e402987c90086 0x1e9c1c5820501fa 0xd405783690762 0x1f3c1d9837b03b6)) (q (w 0x2cc341813d0012 0x2c00980150f32 0x2b63dd80a501ea 0x2c5498a9f049d) (w 0x47e0298051002a 0x16cc14a86dd1721 0x181c08f806904ba 0x1e9c056851b0d7e))))) (q (q (q (q (w 0xe2c1d882050d3e 0x3d401a80af06d2 0x4c3cc81db014a 0x541d9837b0016) (w 0x4f400487cf0f76 0x1e9a01ac0b30d06 0x1f0c2db83b10b32 0x19dc02687d70a0e)) (q (w 0x29407c80fd006a 0x543dd83b306f6 0x1f3c09e87c90086 0x30843ef40358012) (w 0x1424273851b0a52 0x1f3c01a80030f3e 0x1a0c029804f0012 0x1e9a004c13d0166))) (q (q (w 0x1ec3cf83b703ba 0x1ebc3e480431882 0x251c05982dd0012 0xd600a80130016) (w 0x2ca026c19d0811 0x2c009894709d2 0xd43dd40a5802a 0x2a7c3c34035814a)) (q (w 0x1e7c1db87a71206 0x4c3cc81db1882 0xd4c09e80150016 0x1eec05980090f5e) (w 0x2c0098798814b 0x1e44307400b802a 0x29241ca85190b2a 0x29dc3e184390b62)))) (q (q (q (w 0x4f420483e51882 0xdf401480f5014a 0xb741a9837f0d06 0x4e05980090f5e) (w 0xf941c88cb908a5 0x10e42d881a108ee 0x310453b87c30816 0x29409e87c90086)) (q (w 0xdfc07a868306fa 0x243d782dd06a6 0x1ae42ea80130166 0x14c028831500d2) (w 0x3104284879e8027 0x4c3e7852909ce 0x1ebc09e8053009e 0x1f7a009c0b30012))) (q (q (w 0x1f24021801307be 0x2cc34180090f5e 0x7541dd4013814a 0x4f40058403071a) (w 0x560598009014a 0x1eac3e4804303e9 0x3d401480150902 0x2c009837f06fa)) (q (w 0x243d78353006a 0x17dc31b40098166 0x4e35784228017 0x111200ac5bf00d1) (w 0x160c31040358b06 0x13e2c184468087 0x1a2028c55d00d1 0x167403440538c2a)))))) (q (q (q (q (q (w 0x2b62d18068814b 0x1a2057c59f00d1 0x169c03440b38b42 0x4f62c1827a823f) (w 0x1a20fcc5830f7d 0x170403442258b8a 0x9ee34c8068849f 0x1a216ec5830ba5)) (q (w 0x171c03443158b86 0xf3634b806886f7 0x1a21edc69100d1 0x1594034427184e2) (w 0x108e308806887bf 0x1a2222c61b00d1 0x110403444478c2e 0x9ae13580688883))) (q (q (w 0x1a2240c59b00d1 0x9dc034426f84de 0x139e4ec806884ef 0x1a2274c9ab00d1) (w 0x29d403445199462 0x15762bd80688a77 0x1a22b1c5830ded 0x2a5c0344565960a)) (q (w 0x166e5e880688af7 0x1a22cecb4900d1 0x2904034459f8ef2 0x168e5f880688b43) (w 0x1a22d3ca0500d1 0x303403445bf9812 0x170e5a680688b83 0x1a22e2c9b900d1)))) (q (q (q (w 0x2ffc03445c795be 0x75e0eb80688ba7 0x1a22f3c61f00d1 0x1e04034461198c2) (w 0x185e54580688c2b 0x1a230dc5831899 0x1724034446588ca 0x187e50680688b93)) (q (w 0x1a2310ca4d00d1 0x266c03446739322 0x1a464bc80688cf7 0x1a2276c4ed00d1) (w 0x246c034469797d6 0x129e25380688d33 0x2cea362c75d00d1 0x2ab403446f78b06))) (q (q (w 0x1ca668380688e27 0x1a2399ccb500d1 0xd8403447399386 0x13ee2c184fa86c3) (w 0x1a2159c2b300d1 0x13cc03442cb8596 0x1a622a806889e7 0x2162e884b10109)) (q (w 0x21ba22ac0030fdd 0x11c5ac4583936e 0x21b439088068e7b 0x1cfe21d8b768e43) (w 0xe7421a8763142a 0xa5c18e8bc90de2 0x1a342d9825d052a 0x1d0610b85e0852b))))) (q (q (q (q (w 0x97a05bc009016d 0x244e5425f8012 0xbe004802e8e87 0xc4a3a3c009105d) (w 0x2437443138012 0x1d2600488488dd3 0x2a720b0c00902c1 0x24238474b8012)) (q (w 0xcc6004833088e3 0x11f220bc009082d 0x2423d447d8012 0x1066004841888f7) (w 0x21c2209c0090825 0x2454d47538012 0xd2e004834a8eb3 0xcd20e3c009038d))) (q (q (w 0x2445743358012 0x1d760048bf88eb7 0x5023b9c00918a9 0x2404141418012) (w 0x126600484988107 0x7123bac0091a25 0x2417f41c58012 0xc0e004830285ff)) (q (w 0x188a301c0090c05 0x240c246238012 0x260048c0a830b 0xe8a3bcc2211365) (w 0xb0c134478184f6 0x404607426986ea 0x48c4ce42c38a02 0x13602684768f0b)))) (q (q (q (w 0x11de20682130b75 0x4cc215826b0039 0x167c1e685c909ce 0x22fc27884f514fe) (w 0x1e2634a8c3c8b93 0x2ca0c1c183016d 0x14c365479186f6 0x43608681fa8f33)) (q (w 0x7b20fdc4410265 0xdb400e41ed848e 0xaa44ac479b86d6 0x5bc30142a986b6) (w 0xcc6198875305c2 0x1e7e00a80510565 0x12ac30c8559160d 0x1e9e2b084188f47))) (q (q (w 0x1f4450b821f03e9 0x2a120fac84d1196 0x183a2e4c4ff0b92 0xeac43d47ab861a) (w 0xc45047af83ea 0x1ebe3fc87af0f67 0x1fe2163c2c708f9 0x71c3a444338866)) (q (w 0x1ebc21988328f6f 0xc8c23b4433909a 0xeb41d788a11066 0x20ca3d7c1491196) (w 0x21343d785b3075e 0x1eee21981f510f6 0x11042858b6d0ce5 0x22fc2db87ae8ce7))))))) (q (q (q (q (q (q (w 0x16f43d746738ce6 0x129c1d788bf1066 0xf52253c67311c6 0x223c34a86d505ca) (w 0x129c02983a113b6 0x10cc1d788330f3e 0x1eec42681f510f6 0x20cc4ed888f0d5e)) (q (w 0x7d443d884d075e 0x2c0c3d743a18866 0x10cc42683a1075e 0xb321d0c1f510f6) (w 0x21ec21983a100b2 0x42c40b41f583ea 0x10ce0fa8ca08743 0xfcc4ce83c91359))) (q (q (w 0x56a1e4c69f06b6 0x10cc43d86830766 0x1b12253c1f510ca 0xecc4324673844a) (w 0x127444747af83ea 0x2134191843310f6 0x85c033838a8f77 0x2ec15382d7040a)) (q (w 0x45c1f38a8f07a6 0x1abc1b48b1b1416 0x1ebc45083230f76 0x52442688cb0fa2) (w 0x10cc43d8833094e 0x2342033c1f510ca 0x1442bd85790622 0x1ab42d142d78f3e)))) (q (q (q (w 0x10ce0288a47160e 0x2c1c253cc8d0885 0xb5c2fb84330bfa 0x5402880530a32) (w 0x21941da806685af 0x173c4ee406783ea 0x21941d080668867 0x9ac165406783ea)) (q (w 0x26b447342cb87be 0xa5c16a842c8743 0x16cc42688bf00c2 0x146612e80670ff2) (w 0x7d42bdc3b110c9 0x10d431088da8f5f 0x85c55c8741117e 0xb5c4718b030be6))) (q (q (w 0x140c42687d10db2 0x1a0c03387f91066 0x1d0421a42d790f6 0x1b123ddc6831572) (w 0x14400a8173116e 0x1efe0fa886518b6 0x238c2f98b030f75 0x205c26f84370f7e)) (q (w 0x223c3e884b70246 0x140c465884d0792 0x1a0c03387f91066 0x19ca3dfc20510f6) (w 0x248445f859f0a9a 0x238c58185f30e82 0x236c1e68833109a 0x106c2fe86908ce7))))) (q (q (q (q (w 0x16f40308451160e 0x19d421b859f0d62 0x5425f817f0d8a 0xf343398c5b00a2) (w 0xda41c587bf11b6 0xb5c47383c9111e 0x1ebc41985031196 0xe9443d80670ff2)) (q (w 0x4a2cfc1f510ca 0xfec30388e70db2 0x4844478a510c52 0x1fe42d9825d173e) (w 0x1caa339c68300ce 0x1cae36c8c7d0f6e 0x2f1414c805b0de1 0x81c15482948e83))) (q (q (w 0x10440dd8cd715fe 0x4743a0831b064a 0x223c1ad8c1b073a 0x1f4436c86930e56) (w 0x16cc12e884d1196 0x1a0c03387f90a06 0x15c14a42a98ce6 0x81414b84cb017e)) (q (w 0xf2444783690716 0x1f4433982a911ce 0x16cc12e884d1196 0x140c3d788330b3e) (w 0xe9443d80670ff2 0x239a14ac1f510ca 0x18a430386bd15a2 0x210c091851b14a2)))) (q (q (q (w 0x16cc12e829511b6 0x20cc1d2887b0b3e 0x1fe40fa88650f5e 0xec4419429580ce) (w 0x19dc47185f315d2 0x7d4432884d052a 0xe8436c85a28b3f 0x19dc47185f30cb2)) (q (w 0x7d4432884d052a 0x172c62242958b3e 0x158446d84fb12b6 0x3d45ee8239074a) (w 0x1e344718677052a 0x219442680670ff2 0xaa41d044fb83ea 0x21941d2887b09f6))) (q (q (w 0x6bc5ee42a983ea 0x1e3447185190b96 0xa5442682a90bd6 0x21ea154c1f510ca) (w 0x20cc15483a1874a 0x21941d881f510ca 0x256c46d42a983ea 0x19242be84e70836)) (q (w 0xe1407a8051002a 0xa541c482a9070e 0x46a27dc1f510ca 0x1cdc48989ff0342) (w 0x2fdc5c581a30f76 0x238c58185f3042e 0x20cc42688cb0fa2 0xb5c473869f0d06)))))) (q (q (q (q (q (w 0x21ec1c482a90762 0x19c3fc8503074a 0x7d4432829501ea 0x1acc48481108237) (w 0x26f4583803d02fe 0x17dc2be84fb148e 0x14400a86490b4e 0x239c1e4888f0236)) (q (w 0xe241d8887b05ae 0xaa41c283a5070e 0x7d443288cb052a 0xfa41f5411180ce) (w 0x1fe408887b28237 0x1304432406780ce 0x190a088c0590d06 0xebc432887b0312))) (q (q (w 0x232c3e88111076a 0x223c35180030ff2 0x374631860e8223 0xe742c88c2d07ca) (w 0xdfc014821112c2 0x1642d5854f142e 0x2ff400e418986a6 0x3d440b81c5192a)) (q (w 0x1fe40ad806706fe 0x9bc1a980590806 0x1f4412981890596 0x164201815b0d72) (w 0x238c1d7887b0222 0xd020c4c0030ff2 0x31bc31880b7038a 0x22c4fd82a51832)))) (q (q (q (w 0x3c64a801d00d6 0x6241bf80f5102e 0x56c033833f0222 0x21ec1a980590806) (w 0x62600187f9075e 0x285c1bf804d0735 0x622026c35300b2 0x1fe41d7887b14d6)) (q (w 0x23bc0e841898006 0x68e45f85b111b6 0x13ac09980c9082d 0x58c0ae80350346) (w 0xa9402a806b00ee 0x56c19f81110f3e 0x16420180030ff2 0x17fc6238aa50836))) (q (q (w 0x19c0c4823f0b9a 0x326178806680ab 0x18ec21b85c91931 0x3240fc80530b42) (w 0x1fe40ad833f075e 0x106c2ff84030006 0x8fc02a85cd154a 0x22fc02c80670312)) (q (w 0x32664a801c80ab 0x5762158817001e 0x1fe40ad811100aa 0x2a9402c84030006) (w 0x19c0c4823f0b9a 0x22fc2d885d280ab 0x2a9402a815d00ce 0x56c0c4823f0b9a))))) (q (q (q (q (w 0xc3fc840300b2 0x219202ac0670222 0xc3fc8055076a 0x1541db88a080ab) (w 0x154450857b12f6 0x18042fc8b828223 0x576033862305fe 0x19c450833b02c2)) (q (w 0x44444783b110ca 0x15640b80551142 0x2da088c6ad0305 0x21ea0b1c33d065e) (w 0x11745d341838752 0x1e8c583851108be 0x1a4c29784eb0956 0xe7446d84b50232))) (q (q (w 0x1a8c1ad88430caa 0x181c537888f0a36 0x16440e3815d086e 0x205c12e893d0b26) (w 0x16cc33f80670686 0x228436c80551066 0x223a0c4c7f90006 0x24f407f892902ba)) (q (w 0x19c1a183a510ca 0x68e00188a10db2 0xe7466b811d1431 0x62449e86510376) (w 0x1b640d1887b04ba 0x228440b88cb0fa2 0x19fc54280670006 0x6263fc80551066)))) (q (q (q (w 0x63412381730039 0x3c300808f13ca 0xc1c00e418d80ce 0x65c033800f0116) (w 0x21941b48bdd031a 0x205c007815d0012 0x57603388a10686 0x222c43d83a51141)) (q (w 0x1fe4001815d111e 0x154419818911ce 0x62456988648313 0x1fe4001815d111e) (w 0x1fe4001815c8313 0x154002883282bb 0x191c471418d82ba 0x89400a863d117e))) (q (q (w 0x2c1c3d186010b52 0xf6c2f384ab0d5a 0xd0c02a88330db2 0x111c03380031142) (w 0x27dc07c85988347 0x13341e741c599ae 0xe820e8c5b901f2 0x564432805b1632)) (q (w 0x15441988cb1252 0x21940eb88e283eb 0x335c0fa80ff03a2 0x6ec0e381a311ce) (w 0x232c3e88a85031a 0x228440b80551066 0x62403387f90006 0x1d720aec15d111e))))))))) (q (q (q (q (q (q (q (q (w 0xb34033800f1936 0x98c0e980088313 0x205c03388e702b6 0x4041bf418d82ba) (w 0x232c3e881a383ba 0x7461aa80551066 0x62633f8189111e 0x740458c190ee5)) (q (w 0x3d4102800f192a 0xdfc50b888f11c6 0x21ec1a981d114da 0x205c033818d0312) (w 0x154419867f02ba 0x5bc0138b068313 0x2c546368a65003a 0x1abc033800f192a))) (q (q (w 0x19fc0ad802786d2 0x1c262894882b7 0x30b465989130416 0xa043cd82e311c6) (w 0x1adc04a85eb1622 0x1f440ad888f0d46 0x19fc03382cf1196 0x42c02a88330b66)) (q (w 0x205c0c488650766 0x2a640c6400782ba 0x74c1d9886500b2 0x57440b80670686) (w 0x6261aa81a282b7 0x22fc064cbb10191 0x1544198b030b7a 0x3220c6c067001e)))) (q (q (q (w 0x2b92064c067001e 0x2a4400e808b1832 0x326c2d080c90886 0x238a00ec067001e) (w 0x223c0c6801d0aa2 0x7602a883303a2 0x239c00e802710c9 0x1c0ad88a104c6)) (q (w 0x392013c15d102e 0x9c44781831196 0x98c473801d10ca 0x574003815b1142) (w 0x112c5994007902e 0xd8200ec94913a2 0xfe4550402787e6 0x1da202ac6c10d7e))) (q (q (w 0x86c61240678dea 0x246403389048193 0x124c24b858e82b7 0x97c296854882bb) (w 0x172c320840f0dd2 0x1b5c2ff84ad0a1a 0x6362828bda8307 0x68e02c85b302b9)) (q (w 0x1b5c4d0825f0151 0xedc44d40a9895a 0x13c05488d70dfa 0x143403b84ad08ce) (w 0x32c15540a98b9a 0x1c05487f30a06 0x22e423c805911ae 0x20b402c815d0b62))))) (q (q (q (q (w 0x16ac0ae40cb8346 0x32e02c80cb119e 0x18a0aec05908f1 0xa437282830df2) (w 0xdfc5628ca708a6 0x16c427f837d0b2a 0x124c24880591172 0x194404d87c5092e)) (q (w 0x226a031c0cb0aae 0x255c0d1c7f30006 0x240c41641838306 0x194456287f30152) (w 0x235c0318183108e 0x32c2a788cf02ba 0x16f40c64063800e 0x32e335861e8153))) (q (q (w 0x46409c8a2910e9 0x16414180cb0e96 0x32e294850900c6 0x246444486af0c3d) (w 0x16423c88d70196 0x114c155800700c6 0x16f405487f309fe 0x1124249849100b2)) (q (w 0x171464986d08197 0x57446b86d700a6 0x20b4224806306f6 0x2b2065c0070196) (w 0x1dc209cc3cd0882 0x57600d80190022 0xf5430c801305c9 0x29bc3578c510cce)))) (q (q (q (w 0x1d240ed86d9038e 0x60e0ed80068027 0x1a0c6c6db000d 0x76400341d18dba) (w 0x7560ea800683b3 0x1a0edc6d7000d 0x14a400341dd8952 0x97e292800683eb)) (q (w 0x1a131c527000d 0x14ac003426f8a5a 0xa5625680068503 0x1a154c4af000d) (w 0x143400342cd8966 0xb96283800685af 0x1a183c509000d 0x148c00341e183c2))) (q (q (w 0x73e0e78006865f 0x1a0e6c1cd000d 0x78c00341c98392 0x77e0ef800683c7) (w 0x1a19ec54b000d 0x151400343418a82 0xe162a3800686c3 0x1a1d0c543000d)) (q (w 0x173454640078a92 0x117636c8a6e881f 0x7fa044c4a50111 0x1a2423141ff8d12) (w 0x7ee28581fa88bf 0x132a0a0c0a70281 0x1a2c12044638b6a 0x12960cf8ce88483)))))) (q (q (q (q (q (w 0xb4224cc4030931 0x100c00442d18d4e 0x15634480548013 0xcf2212c68d0849) (w 0x18fa254c2d703c2 0x12ae05b8747088e 0xd0419e81b103c6 0x125424985328363)) (q (w 0x12be0fa8ab0895b 0x1244259c5b713cd 0x68a260c4ff0926 0x19020d1c3a50752) (w 0x19f423c44c5852a 0x13ae11c87708997 0x2a227dc4cb11ad 0x235a282c4930922))) (q (q (w 0x127a265c4cb03b6 0x4dc039c0b700e6 0x141e28584410c2e 0x141c285828100e5) (w 0x139c02885c70632 0x231a039c24f0882 0x125424980730a66 0xc310889a80e7)) (q (w 0x1fcc256819b04fe 0x26c050809f00e6 0x11e218cc4fb08d6 0x11940ae44798d06) (w 0x139425e84bf082e 0x11e446b856503ea 0xeac135887505ca 0x66c1e6844109ce)))) (q (q (q (w 0x28404f809b095a 0xc44d824f08d6 0xc6441680730fe6 0x168425385f480e7) (w 0x21d423c88d700a6 0x90c5848579074e 0x19dc02884cb062a 0x1cc45c80cb10be)) (q (w 0x9ae12684ea82bb 0x9ac18ac0150af9 0xc1c0fa841b14c6 0x1fcc1ed82ab089a) (w 0x1a0c23c850511ae 0x13fc02884930922 0x16f4065885f0cee 0x1cc45c815d105a))) (q (q (w 0x68e0d1885e82bb 0x57443a88b90196 0xa54230407380e6 0x1182065c44105ca) (w 0x1254148844105ca 0x66a0aec295044a 0x27c04d84f50196 0x32e112846b0142)) (q (w 0x235c0cd84410b89 0x27c04d867d0d02 0x894265846b0142 0xcf43a1834084d7) (w 0x301426088b905ca 0x14c22388d70d3e 0x132c24386370c82 0x1392148c073119e))))) (q (q (q (q (w 0x3bc46342ab85ca 0x124c23384410633 0xb9418c4465892a 0xa44217803308ca) (w 0xa4603984950926 0xa4411284c11171 0x22e2148c073119e 0x12442d4822513ce)) (q (w 0xc6603988cf0926 0x16dc20e8cf10add 0x9ac46b88b900a6 0x233c26586450cfa) (w 0x233a135c31900e6 0x22e218cc0730982 0xa44135831902ba 0x12cc45c415d852a))) (q (q (w 0x233c249849102ba 0xa04189415d80e6 0xd0419e86370c82 0x32c2338033090e) (w 0x22e42208225052a 0x13c427a84ff0336 0x28404f809b02ba 0xce03984cb08d6)) (q (w 0x1ce01980630345 0x26e15481e3000d 0xcc03183b110bd 0x16cc12e8594813f) (w 0x19fc24b84930143 0x27c41640cb8066 0x27e03988750196 0xc3f983b51059)))) (q (q (q (w 0x226c019806310be 0x1cc43a80a1013e 0xcc33f84970926 0x18e0e780b68067) (w 0x2102039c243129d 0x2863f2809f8006 0x29ec3f483dd063d 0xdac11a8003074e)) (q (w 0x143f140cb8d46 0x20c04084bd0196 0x8040c581131346 0xbe44f282b7057e) (w 0x8d411787ff05e2 0x41c3f7800f0fd6 0x2060858003021e 0x3c20681bb0009))) (q (q (w 0xc6c08781070fde 0xc08587e30102 0x1faa040c081067e 0x41c3f7800f120a) (w 0x17ac0858003021e 0x20608580a10102 0x1dec39882650e99 0x7fc185851f0efa)) (q (w 0x2e7c5618a1108be 0xcc33e835b07e6 0x16ac39688a28107 0x173439640cb8b52) (w 0x2c44016848e8227 0x153c33f89b31856 0x1ee41bc82cb0196 0x1a8c281827f03ce))))))) (q (q (q (q (q (q (w 0x44c451800f1106 0xe9c041886e8197 0x9fc0f380cb114e 0x2272041c00f1106) (w 0xe7203fc8bb00fe 0x48c32a84df0b16 0x32e3418503096e 0x1fc0d782a31401)) (q (w 0x3d4041407f9176 0x284083810f101a 0x20e08580810fda 0x6bc5dd8473190d) (w 0x116a03fc23500fe 0x12dc28184cf0ad2 0x1fc451835b0d02 0x3d41c483a710de))) (q (q (w 0x43c406800f1106 0x2043f680a1020e 0x227c04185eb0216 0x4644ce407f8102) (w 0x2f1c29888a70372 0x21c15b8201016e 0x4b417c82f10316 0x8d44a98c2f113a)) (q (w 0xe24007888306d6 0x43c40683a710de 0x20c2f5807f020e 0x1fe040810b0142) (w 0x20e28a85170ce9 0x2034007810b0009 0x44e4138107021e 0x2dc15b86e905dd)))) (q (q (q (w 0x44c0c581c903b2 0x41c087880d046a 0x42c050808100fe 0x9d4212815480ff) (w 0xf3a089c0330246 0x16e43d484cf0972 0xe4c2c9412d8066 0x2b143f0415d8ca2)) (q (w 0x66e13886988317 0xe120d1c1dd0679 0xcc03242658502 0x9ae0198a1480cb) (w 0x1bc213ac0331431 0xcc3b642918066 0x28e01980a28547 0x1c1215fc0330e01))) (q (q (w 0xcc0e542cb8066 0xbbe0198a2e8397 0x1bba18cc0330e99 0xcc371431f8066) (w 0x1096019846c8713 0x1da2217c033179d 0xcc49c44658066 0x11b60198b8e88d7)) (q (w 0x1c5a23cc03316a5 0xcc4e244878066 0x12460198bc8891f 0x303a249c033151d) (w 0xcc64e44958066 0x129e0198cdc892f 0x2f7a068c03301a1 0xcc58544ad8066))))) (q (q (q (q (w 0x12f60198bc08967 0x3312069c03301a5 0xcc02044c18066 0x132e01989128083) (w 0x2521e7c033079d 0xcc0de40958066 0xe460198390837b 0x130a1b2c03306c9)) (q (w 0xcc29b44c38066 0x13ae019873489bf 0x39227dc0330bb9 0xcc2dd40e58066) (w 0xb0e01982c28a0b 0x4ba23bc03308ed 0xcc1e4412f8066 0x141e01987408793))) (q (q (w 0x712026c0330099 0xcc0c441c58066 0x19e01980668313 0x11e2019c03302b5) (w 0xf6c3cc415b817a 0x14360f18aa88a13 0x1a42005c4230015 0x73c2554511802a)) (q (w 0xcf2255c1d103c6 0x229c0e88515852a 0x89417281b08a33 0x78428c4523852a) (w 0x2232292c2d7114e 0x18ea293c86313a6 0x175c2324529888e 0x132c2ad814e8a57)))) (q (q (q (w 0x9ec0cd414f884a 0x1954071837e8337 0x16405a856b06b2 0xd6603a82a481c7) (w 0xf140d280df0dd5 0x82425385db0c3a 0x7d436741a58052 0x174426244a78d26)) (q (w 0x102406181bc8a5b 0x60c20841bd893a 0xc74192826a8a5f 0x118c2168b0d042a) (w 0x1a298c25d00c2 0xa542334537859a 0x73c0f180b688cf 0x78e374863c839f))) (q (q (w 0x9742d981230c51 0x150e32c838a8a83 0x1a2a2c2e50681 0x7d404d845d00c6) (w 0x1a742d14063852a 0x142612f85088137 0x151e36886630dcd 0x18a2031c2e500c5)) (q (w 0x2f40a882bf05d2 0x8c5e18be907ce 0x103458d81170532 0xafe19185b304ba) (w 0xba62bb84830c6d 0x132241c1d9016d 0x16c43af454987ba 0x12f4014891c8a97)))))) (q (q (q (q (q (w 0x24a407b82fd03d6 0xf1420384091232 0x40c3c940f786aa 0x214c0078c4f0212) (w 0x24a44b388950986 0xc3ff87dd06fe 0x165c01941eb80f6 0x22541aa86a3120a)) (q (w 0x1643ee8853189e 0xcc31784c28067 0x7540f580f5098e 0x1f74653807b103a) (w 0x1e4a019c0030ffe 0x329c21041eb9522 0x12f63ee84218986 0xae016802b0705))) (q (q (w 0x5422a8c319193d 0x3040d4830b1352 0x102c5248a0f0b1e 0x30621c854f083a) (w 0x1ffc00183b1114d 0x90c638455b876a 0x17642eb854a8acb 0xc0e2fc83028ad3)) (q (w 0xcf2240c4810c75 0xa540ea857b85ae 0x165e02880ae8b1f 0xb9a2ccc21d1659) (w 0x61c0bb82b90eb6 0x313c17f81ad038e 0x121406c80b6838f 0x1e0c01882f90572)))) (q (q (q (w 0x5cc0b787930076 0xbfe007808f0326 0x180c045875907a9 0xbfc17386b302ee) (w 0x61619881c7030a 0x2b8c3c9808b0605 0x3c0c2847508fe 0xf540bc80b6830b)) (q (w 0x954372417986ee 0x27044a58399023a 0x9ac3b1873e838f 0xbfe09181210522) (w 0x2b9a181c1dd0861 0x2c4a198c4f10a32 0x12160d48399863e 0x56e0a9815b02a9))) (q (q (w 0x1aea026c3e90099 0x10ca26bc39d09ae 0x3b41f64433848a 0xfb60b7874681db) (w 0x29228cc2950c6d 0x77422180e90cae 0x542ff8637052a 0x4bc40184d100a2)) (q (w 0xf5a2cfc7a106a6 0x2b742cf45bb82fa 0x46c405459f8c0e 0x29b440c411b8b3e) (w 0x5ae352816a8b3f 0x136a08dc11b0b3d 0x135c327858709ea 0x16cc12e89350d7a))))) (q (q (q (q (w 0x46e1a986830236 0x200c40581e10011 0x1a7c360812f07d2 0x46c1a987a10d06) (w 0x8345f484de8237 0xdfc1be80290f42 0x1264401420d86a6 0x202a106c1e1041a)) (q (w 0x46c400820d009a 0x30c249404d8f42 0x1024360860b094a 0x1a0c1f483eb137e) (w 0x202a08dc69f0f42 0x20140a4811b0766 0x181c02a404d809a 0x206414a85ed0c7a))) (q (q (w 0x16c03086fb101e 0x6ec0a9815701ea 0xd0c1d884111002 0x20243d085eb03a2) (w 0x48c4ce880b0d3e 0x1a7c27e80558d6e 0x11e208dc04d0fc2 0x338c681820d864a)) (q (w 0x2844065843507f2 0x13f409187a10d06 0x1343f088430a3a 0xc9423c81568197) (w 0x124e6718061063a 0x12961fc89e30bdd 0x12440ab820d0535 0x48c3d080cb094a)))) (q (q (q (w 0x210c28e869f09fa 0xe5a065c04d0fc2 0x2f54248828307f2 0x8141c580f502aa) (w 0xa5425583848537 0x203c2d485b303a2 0x147414d84930196 0x1e8434188430a36)) (q (w 0x200408d880309fa 0x267440483690762 0x202c02687e10246 0xe5c2c683ea8237) (w 0x46c1f480910bde 0x1343f0812309fa 0xc1d8880a8237 0x32a14dc04d0fc2))) (q (q (w 0x1343f08003042e 0x206414d88010b72 0x200a065c11b0cee 0x1a7c00180cb00aa) (w 0x15602687e109fa 0x2f5422580bd00c9 0xe040aa8153005a 0x12dc4f480ff1492)) (q (w 0xd4c27e81230d06 0x48c2d283fb07f2 0x154402804d0fc2 0x1560e88a4a805b) (w 0x143a032c1dd0709 0x32e1c28361052a 0x181c2c283cd0b2d 0x241208dc2530b52)))))))) (q (q (q (q (q (q (w 0x25432a429b89f6 0x77c0e680b687d7 0x246425d8928839b 0x129618384ae8923) (w 0x19f436182d10965 0xb461aa83e30d4e 0x119a257c2cd01b1 0x2f8a233c07705ae)) (q (w 0x110c08f44bb8632 0x119e2e8846689af 0x19a2c2c51b000d 0x12c40a045878bda) (w 0x16162c2840a8283 0x2822c6c0b50545 0x76c2d145978752 0x165e2cb883a8b3f))) (q (q (w 0x1bca2d2c1db094d 0xebc05045c58472 0x76c29d45c9903e 0x1776357859e8a77) (w 0x2542a586af0655 0x20fc3c480690c0e 0x1a542c788450312 0x1ea437e880310a6)) (q (w 0x1724420859700b2 0x214a04fc09f0fca 0x27c42086fd03b6 0x11740e78384813f) (w 0x26b4429432b8db2 0x1726482883e8b2f 0x2de22f3c1d10a59 0x1d1c29745ef8b7a)))) (q (q (q (w 0x24a441f87090c07 0xeb43f280ff1006 0x182e04f83a51076 0x64a30bc7470821) (w 0x20fc1028a0707da 0x1f9407f88031252 0x27c1d2883b075a 0x338c523884487db)) (q (w 0x60c297831b07da 0x19a432c86b1163a 0x20fc40189950c16 0x3fc1d5881f1252) (w 0xe9441d83ad0fca 0x2a0c4e743ed813e 0x1f941d5881f07da 0x27c1d2883b075a))) (q (q (w 0x207a04fc09f03a2 0x16a42e680150332 0x1a0c1c082050b02 0x17642f5809f107a) (w 0xe062f6884f0bae 0x4460ee81111639 0x7d4195845d059a 0x16cc40f432b8d26)) (q (w 0x16a42c0869100e6 0x29821f6c84f0cee 0x664288407380e6 0x19dc1f68073103e) (w 0x17ac34183811076 0x175c2ec809f107a 0x147a039c5ed109e 0xe0635f86c107f6))))) (q (q (q (q (w 0x5141f6c3b11075 0x245441d4511908a 0x187e172833c8c17 0x60c0968cb1052a) (w 0x52405081d11006 0x212c2dc8bf70ace 0x48c0898304825b 0x1a0c232812d143e)) (q (w 0x27c41e82a30ec6 0x254c2f385108227 0x17ac089881f08ca 0x44e0a480a10006) (w 0x31641c281dd1639 0x12d40e888030306 0x1afc267883f0a36 0x27c41e868308be))) (q (q (w 0x212a096c1490142 0x28436c828f0656 0x106c09688530292 0x175435085d700e6) (w 0xecc42040738226 0x44e04f883d01ca 0x18c32a84b71095 0x19ec2a780e51082)) (q (w 0xd6c0ed8683052a 0x2d2096c09f107a 0x16dc4fc883b0972 0x21146588113143a) (w 0x1f942f587a9025a 0x133a089c56700e6 0x194c1ae835f061e 0x14845ca884a825b)))) (q (q (q (w 0x1a0c1cd83e7094e 0xa3e429809f107a 0x168c425854f19a1 0x27c41e8683094e) (w 0x20fc357830583b6 0xa8c232812d0226 0x1ea404f883d10a6 0xedc3f241138d6a)) (q (w 0x11942b381291082 0x15ea096c11300e6 0x12e41e7430f852a 0xc3c4228cb1143a) (w 0x16e45fb81d103c2 0x4a4420812d103e 0x1ea408984650ace 0xfba089c0730fca))) (q (q (w 0x19dc41d412d86be 0x195420d83530aee 0x27c41e8683099e 0x10dc250890a8657) (w 0x1dfc27280070596 0x212c1c08307079a 0x5419584b5096e 0x1ea42de819900a2)) (q (w 0xfec1fc86bf0a36 0xfa442081e103a2 0x27c41e86830d82 0xa5416b80068597) (w 0x7440f082cb108a 0x1b0428d83e91082 0x27c41e86830d7e 0x1a8403987e50bd6)))))) (q (q (q (q (q (w 0x17b442785d70bb2 0x16cc0cc42cb8226 0xc4408841998d06 0xf6c31c80d70c6e) (w 0x76c029879f002a 0x44416588528223 0x17b442785d50bd6 0x17642eb881f0332)) (q (w 0x44604f883d0226 0x20f408883b50c15 0x1ce03987e5013e 0x60c00280130b2d) (w 0x1cc40f88030142 0x4462e2838a8027 0x442089c0731359 0x19dc40183691472))) (q (q (w 0x42c2e481119076 0xb2e48a88031076 0x163c42288b3109e 0x754089885303b6) (w 0x20f403988030026 0x24541f64013813e 0xc46009809f107a 0xc1c1b081d51005)) (q (w 0x76c0fa83110142 0x163c1658cb08623 0x2844ad880303aa 0x76c039809f107a) (w 0xedc039c3111096 0xdc06540138026 0x27c41e80130fca 0x4e188884b03b6)))) (q (q (q (w 0x11743f2851b07a1 0x1cc00981cf03c2 0x1a0c188884b096e 0x214a009c09f107a) (w 0xfaa009c0130226 0xed40504073898e 0x76c14741138762 0x1abc009835f01ba)) (q (w 0x20f4072883f10a6 0x192c182428f813e 0xa3c1e78cb30ca2 0x16e461683190ef6) (w 0x39441f88530d5e 0x13343d4809f107a 0x4b41e7428f8026 0x15bc65986b50597))) (q (q (w 0x4a414743058a9e 0x39441f8111109e 0x284001880303aa 0xde400980f51082) (w 0x27c41e8113103e 0xa3e1d987e48143 0xa5a188c35f0d51 0xa3a010c0210052)) (q (w 0x1334009428f81f2 0x3f407c84c08657 0x1ea419583b30fca 0x207c2dc80a10026) (w 0xa3c1e7432b8226 0x207c2dc80a10f52 0x4c19580290226 0xcae35082a2851f))))) (q (q (q (w 0xa3e00984cd051d 0x1218ac0510629 0xecc40181830222 0x213c089881f06f2) (w 0x4c07a80a1051e 0x8245d2814e8143 0x1ea432a827506fa 0x27c41e83530d06)) (q (w 0x444686832a8223 0x3ec08083530f52 0x27c41e8a6d0026 0x592088c0a11076) (w 0x1ac08c884505ae 0x4ac3c38d010366 0x1c340b981e703d2 0xcac41f84cb06fa))) (q (w 0x64432a86a30d42 0x1ea426381d504ea 0x20f41a980f50d06 0x1f9407d8101013e) (w 0x89c80301fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,532505),(2,102265320046633),(3,1153043564894748832),(4,106114483224629),(5,9445791439210440949862),(7,102815948365981),(8,128657491853445),(9,94563905929236),(10,15638241382),(12,128657491853459),(13,128657491853475),(14,3800484182882397790244),(16,468396903785209861),(17,468400752277372933),(18,463903200232415267),(19,609136625364445089288950341687),(21,4630945797),(22,85770430505015),(23,574464631271698236443916009613),(25,1143983580490768437),(26,13423403111),(27,122601385418777),(32,454888853145255942),(33,1144045712696524903),(38,702645663032860727),(39,14362927207),(40,15369789542),(41,17114718310),(42,12953395360),(44,974901),(49,1153061706769440961),(50,140752388202656),(51,32947139532957243425308678),(52,1153061708849700966),(57,4501537035369364946965),(60,106115087179830),(61,5906014213),(62,900812294115631236),(63,864790644794761260),(64,7084364962158684413996),(65,9076897086833690034331),(66,905332389907341457),(68,1153052361860161737),(70,77380661420835825108852808),(72,3247018808627530489881),(74,6913024044),(75,7971289067271029301775216597319684),(77,140754602123366),(79,12282331180),(80,99517345759276),(81,1823983139865886726),(82,9076870068534930620518),(84,360328107062009881),(85,100067035119783),(86,9076843043636752203878),(87,9076870068534930358374),(89,1071984267951915110),(90,14647169687227289714694),(91,11678236816),(95,468396903785332753),(96,2555875795345253617333719280459782),(99,122606016749714),(100,59380406329385),(101,1153043564760137880),(103,100066027544601),(104,292760916834107398),(105,14462540113055049785350),(106,9445777926758532939921),(107,1153052362330144913),(113,119990389093253818997841926),(114,4362559543),(116,73753182904656193365049544),(118,137451504050323),(119,51682952798278),(120,117658147291287),(121,9445777926760882086064),(123,36874635854231388117213190),(134,9003042531802677977221),(136,774667519922634793),(137,6346441126321517330453),(139,35737819275309),(141,1031442519617773607),(143,9076870065234516426854),(148,125352848924696),(149,688330328327437770552456183826),(150,549504032302358547),(151,29140413947910),(153,9076770979995400216723),(156,8560307181928007909478),(158,783718705347706983),(160,905316444572622988),(161,619044377583625478490983645330),(162,55530236583961),(163,117659959255191),(167,20273120522527317585367888183882203140),(168,38085258972452033805811718),(173,217896791424576338964512931846),(174,35667149065308140458106903),(175,70124191552762045392953493),(176,792728652910952501),(177,97318390276254),(181,4686004480508332490802),(184,396351403905458184),(188,1126002722857967760),(191,14698373267),(193,12953329821),(194,9371815286988483043454),(196,32439150125062),(197,85772107948082),(198,17249067201),(204,495452590436704297),(205,1071982617677865062),(209,140751985549472),(210,2474723860407679424011610045456390),(215,1062977070777671843),(216,9445777919614056407142),(217,463924643527991334),(222,19647332230745482013769734),(223,15302230123),(225,140754603131115),(226,257522056795260108853494358022),(227,973056536477631513292521390084),(228,10805829789),(229,1841997538375368710),(230,11678261401),(231,12953436321),(232,2105537),(234,10805813401),(235,125906229502054),(236,10805813393),(237,2105599),(238,1712333),(239,10805780625),(240,12953329817),(241,9445804952206936744094),(242,102266795630643),(245,628938526619589418995833405566),(246,9002826357370961207429),(248,837761896446009384),(249,57181383008297),(250,17114587351),(251,6778363945),(252,100067035111527),(253,9076766468696171503718),(255,69825297080375),(262,158471136067122093701191680006),(274,15638012006),(278,8412580083309285474341),(279,83571407069208),(280,1031423831544315944),(288,463922444504809545),(295,128108474212454),(296,1026919682362613907),(303,17114587355),(304,4501537032622733172755),(305,14967070879),(306,1153039716066787487),(307,10847144912193109418018),(308,8338770590665645785251),(309,16624427273292065200537604),(311,17114587295),(312,100616656707686),(314,463925188652744708),(315,100617059360870),(316,819750800968704162),(317,16577388646),(318,9445764404414980137129),(320,14967038111),(328,1783450743219552262),(330,1712329),(333,4501271295502485340164),(334,4381418948600595886251992049705010),(335,69219378796482287537242266),(336,55529028624429),(337,3244138),(340,14027399313),(341,9076798001593970139334),(343,1153049061714403473),(345,1148545463496261734),(351,311992022949797139016659050502),(353,30529029796950135313440774),(354,1126029112009703599),(355,1058448728246075524),(357,20273120517575255123065563471660761092),(358,1712273),(360,4685765761137155178502),(363,14564270233),(364,1126029112009703587),(366,1049464070926041191),(367,1053939631060721826),(369,1031423832416952468),(370,14564384969),(371,1144042962843959422),(372,633899053370824349284533289165),(373,6044460151296494579917000215379994),(375,3342442),(379,1026921330622890024),(383,1315885541293216791160971296212535760111321092),(385,114912388489348),(386,292185285143143905368354398214),(387,14564384921),(391,140750978547865),(392,531454995149791251),(393,131403519107230),(394,1099004216314462310),(396,3219562),(399,3285098),(403,7379508334047905112116),(405,3244155),(406,14905257468874591666192),(407,14967070935),(408,9371666648956171657280),(410,106114751733918),(414,140751985574048),(416,140752388292816),(421,11879653534),(428,70125113921492577663877265),(432,140752388292768),(434,36876591398278578089541676),(445,15637749862),(450,140752388227232),(452,3186794),(456,283752067506569225),(459,34088551759894),(460,58280492318750),(463,797228950245154852),(464,122060287901856),(484,8523309111),(486,16577650790),(487,31435797858550563729358852),(491,12550750362),(493,17114783846),(495,15235047526),(504,549474892626935839),(506,1098977826491883668),(507,38387748600715076633305108),(511,486447590608248900),(517,56631157776457),(519,125907236135081),(521,108312768168068),(522,109412279795844),(523,116009349562500),(524,124805442584708),(528,3557138438),(529,16040943718),(530,3317866),(532,9445804936813304217769),(534,3800358068347996520473),(535,32039781053926723222142992),(536,112163609419908),(537,9003042556543233237125),(538,2393542236974604492444426670645254),(541,179226167279687),(542,179227241021511),(543,179227241136199),(544,118210990497894),(545,14362935495),(546,140203773485158),(547,16040452198),(551,98530701312902803938115592),(554,729666712316706881),(557,531478637602889778),(558,140202632290479),(559,69826370822199),(561,3800358072196287201305),(562,59930498072620),(563,110514207531161),(565,477406851282108422),(566,14462819345579271913478),(567,14362771575),(568,112710814679172),(571,31434469625427112334008344),(572,2361390425161636904966),(573,120407396073604),(574,129203489095812),(576,71335183583371458252169318),(577,95668317438109),(578,58280492318743),(579,36876259167709874356469778),(581,486445941139251220),(583,3911101602426020478980),(584,314472435577827228043444584454),(585,14622988728005068130677325702851903494),(586,454917989398003716),(587,2398355977500163768326),(588,869289847181017141),(589,218258830065735),(590,35738087776304),(591,8560262138234951311496),(593,22549241872),(594,1148536115768516761),(595,140754603163863),(596,1153035867306598553),(597,1044949475712573542),(598,207183726814363657),(599,792721505079361672),(601,3505174142068541554694),(605,69276346867742),(606,139646432878637),(608,31435797858547814950289412),(609,3244077),(610,1153051262549827760),(612,302093036734689081968336068629),(613,477400253406953476),(617,105785363075771796050657302),(618,4685936913316963606581),(619,74357719574409956944035942),(623,477410699841159172),(627,1031442525658071142),(628,70125667499472766603804774),(629,3837215527698396643352),(630,140754603040870),(633,9003074083387744747622),(637,36876259154195775865536516),(640,48383075459091),(642,31434469602905265302413336),(643,141566604055250987158212760531816375533574),(644,1153061709118398566),(646,17181450385),(650,140751985516704),(652,1153052362330144969),(655,192420910907422),(657,1153039715597295718),(658,1144024816539385920),(659,70126147110251854257618988),(660,8707908152265480200294),(661,61030211026988),(662,1153051260469248169),(663,140750441808029),(664,257522660704686531363129729047),(665,6308945990),(666,1053962173263577112),(667,1153043564894355601),(668,1144036915530088606),(669,1148532267679088742),(670,3557105699),(671,48383075459097),(672,4058747614810167648281),(673,1130503024219029652),(674,1153043564827640009),(675,5192928281707787777645264549257254),(676,292766415063523334),(677,4353927053985891147849),(680,69276682502190),(684,1153052362061488304),(685,139650124816510),(686,8707894634869326946406),(689,109962437927015),(690,9003069581441411489961),(692,4353922552585622577225),(704,1062977070777794724),(705,12214337590),(706,77379222385612800043704393),(707,32946955065516506329792518),(708,118479084213250600917860374),(710,3911164636328330674182),(711,140750978523289),(716,3837377653436489867269),(717,9003074083389892231270),(718,9003074083390160969830),(719,17114808422),(720,140203102093414),(721,140754603163750),(722,17114808535),(723,1099008066819752038),(726,59380540940361),(727,495452590638030889),(733,120409073991839),(735,1108014716520022118),(736,129207046316134),(737,100616253915238),(739,8781695138458540515430),(745,1031434277441839206),(750,17114292326),(752,59380406493220),(754,130307900006578),(755,1062960025931481257),(759,328785315336847385),(762,130307497607301),(765,8744788135111843749940),(769,140750441660573),(770,1067481769849749549),(774,1648378493627318318),(775,1648386740300103726),(776,842268249416818790),(778,129205167038566),(779,140750441676958),(781,94019519832167),(782,549471593689333786),(783,1153039716067123360),(788,4058752127205888016406),(791,14646953510045854253060),(793,55528894341161),(804,604184865318429931880976892068),(829,9445881513400602271846),(835,4685936913316762279977),(840,9003074085041038983270),(843,9445804952204587901030),(866,609136625364764877852272533606),(867,572022030707703857),(872,140754603065566),(873,62870636635070971071570060),(879,6778429481),(880,1751918947952803844),(882,1769933346462285828),(884,11879686302),(886,19607857361241940465230311890937233412),(891,75566940366272335426273383),(893,1031427131153162388),(894,1040449),(895,57181383196717),(897,55530236518436),(899,14499618279578013556770),(902,3252503),(903,102266796204086),(904,3350807),(905,1031433178601300070),(906,3219739),(909,137451504328874),(911,73753182891143743201976453),(912,819744746271850540),(913,31435318297265438485389329),(915,3252517),(916,824256599686299750),(921,574464024742419781414476505113),(923,4686022498755065725022),(924,1108014716520284262),(926,25993897523213369436422148),(930,38387896044061079367925786),(931,12953460894),(937,106114751766686),(939,89070240825351),(940,120409074065540),(945,3252551),(946,923346236244992148),(949,61030009716782),(951,3837138964855463813125),(953,1031419433430794380),(954,108312969625746),(956,486445391383273517),(960,824256599484973158),(962,572004985391734809),(965,756693807639068712),(968,1071965574308085862),(969,1144003375592931454),(971,1026909785281298532),(975,140203101831270),(979,125909316288644),(981,1648386740300103743),(990,810737003167514676),(1015,729666712316706840),(1030,864780198695960640),(1033,128657491853468),(1044,819744202422255670),(1057,51682885427225),(1090,9445876968014029176904),(1093,572013781484757033),(1108,108312365498509),(1110,1026913084486623269),(1112,102815747006621),(1113,59380406493204),(1115,16577421466),(1144,3468384250457521315862),(1145,4058752127206357917737),(1147,1004372544080232558),(1152,100065961246871),(1153,29140413947945),(1154,884795),(1155,109963645911112),(1158,1841990940500213764),(1162,3691421716),(1163,9076798003793328914582),(1164,3959857188),(1166,1787947744971767812),(1169,1941631),(1172,3959857172),(1173,55528894382121),(1174,77379443674465396205240374),(1176,1044961022799421613),(1177,13221666903),(1178,463904850171019305),(1181,549504032302317589),(1182,140750441783456),(1185,99516070494248),(1186,1049449226176331828),(1187,837758600931737658),(1190,92919000727604),(1192,69218419556783805007446152),(1193,97318120980524),(1194,3557105669),(1197,5839028244),(1198,1053962173263970376),(1199,9371761230047717007486),(1200,34088551882790),(1202,70124191579785292424700040),(1204,486444289992499236),(1206,8523653165),(1207,69825297129527),(1210,4686022498755333857335),(1214,8707705475438841536675),(1219,117655663738887),(1220,9371810715761507786807),(1228,1126002723462176941),(1230,69822948237334),(1231,1153052360249286801),(1234,4685936917165052977193),(1238,1040492),(1239,7416383839136319111304),(1240,133713543764444681722424107014),(1241,59380540940324),(1243,12953501750),(1245,1099007517265797316),(1246,128654404575399),(1247,69823350890544),(1248,1769944893548969988),(1252,1026919682362122292),(1254,7416383839136856023180),(1255,3557064729),(1256,3800358072196287201288),(1259,100063477383175),(1261,32439150157865),(1262,73753035317191153861034117),(1263,328785314464317460),(1265,499956736397221924),(1273,3763460089245669244944),(1274,3246955742287815188500),(1275,328785314934104084),(1276,3837377679277026476052),(1278,105564391800885),(1281,17047142519),(1285,35737148137504),(1291,3691421732),(1294,454911946379567124),(1296,1148555360443678815),(1298,671084725137514504),(1302,1098981125563646100),(1305,3246874668697624141832),(1311,131403183644834),(1314,968374536876777616),(1315,1099004218328064201),(1316,531473140380385302),(1319,463918595274367001),(1320,463904850170945558),(1322,30240126902313),(1325,1026913077574344741),(1326,137451504246947),(1327,1076430138118160446),(1331,1062962225491771532),(1334,55529028624425),(1337,140750441807905),(1340,25994561772635407880601604),(1344,463904850171043881),(1348,67103352950386161659338793),(1354,1148548761763111099),(1361,3557064709),(1362,1044961020786090148),(1367,129205167120557),(1368,8191327264457341984921),(1370,14362542169),(1372,486445941139071012),(1373,66195256380948201331654803),(1374,5973172277),(1375,1126020315916681373),(1376,8449410519962276364451),(1377,69822948237350),(1378,3557179417),(1385,3959857177),(1387,4353823444802960932889),(1396,486445391383207977),(1397,999919527893885082),(1398,134702725218458),(1399,125357748199465),(1400,69826908110910),(1402,33249297426088779860983830),(1412,73753035317191153793925252),(1414,3837170490052855488520),(1416,549504032302391315),(1418,137451504312474),(1421,35738289020969),(1424,999917878961684551),(1425,1053962173935091798),(1427,531476438982516806),(1428,1053962173263904832),(1429,1053962173263806516),(1432,1107988324952621206),(1433,463926291654434857),(1435,69218087537911223741988928),(1436,56631627423780),(1439,8412553066102185599013),(1441,29140078370836),(1442,48380189507591),(1445,1053962173263708200),(1450,572024230804463647),(1453,3062402729309374701572),(1455,35738087710761),(1458,463906499706937385),(1463,900805694293991495),(1465,73751559361460585857450021),(1477,486445941138989091),(1482,6308945942),(1483,486445941139087396),(1485,3837125451857222836232),(1487,531457195313979417),(1489,292768064330965033),(1490,8188158051),(1495,2109588495269298967992738181750792),(1496,8449514104402369257605),(1497,3246847647099859902472),(1498,1769933346932170758),(1505,3837170491702391414819),(1506,8052374120802385627220989945462790),(1514,2393542227302386215730607370190868),(1520,31435318265738591692202009),(1522,141302546022500),(1524,876589),(1531,3837377679275214405637),(1533,13423386765),(1536,56221175390534871540105274),(1544,468429891147571236),(1546,328785314866995220),(1549,531457195314110505),(1553,56631627194404),(1554,7248191524),(1558,876645),(1561,36876591429803774273183794),(1562,1153061709118619823),(1563,864791745782644800),(1565,9445777915215808602288),(1568,3691421721),(1571,1112518865903722660),(1573,57177826205703),(1575,76773689407023226968768638),(1583,463901001746030614),(1586,14646953507848106164230),(1588,9371972910221762240575),(1590,120409074057373),(1591,6899870508621260685452),(1594,129205167079599),(1596,572024230804963375),(1597,1053967671761666148),(1599,7896021704150952878166),(1601,9003042531802678059156),(1602,3837377679275214446597),(1604,7527046287531403542660),(1605,38387195193896963911598121),(1608,54429986775078),(1611,531454995149824019),(1619,434195),(1625,468429893160738821),(1637,8191327264457341788313),(1638,9999671349),(1642,155036709797915),(1643,396339309344661509),(1649,328789163828871193),(1658,609121814252091692985545334792),(1659,69218087537905727257641108),(1664,30240126844950),(1666,9002853380617993003156),(1668,531481937547378695),(1680,11073396756),(1681,887297098059513989),(1683,33551713352943919494979625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c32a8ba50545 0x20f434183530656 0x4043d4891d013e 0x4c050883b01f6) (w 0xdf40f7893a851f 0x1a0c00983530d3e 0x27c41e80a11076 0x44c04d4381851e)) (q (w 0x4440f7881f0caa 0x214c26381db06fa 0xd4c341828f0702 0x28441d809f107a) (w 0x26e27f80138026 0x902050c0530da9 0x7442c741118a36 0x4a600181288227))) (q (q (w 0x27e04f80e51079 0x4a0f7c3e70735 0x1692120c84b09ea 0x1bf4429828f8d5e) (w 0x27e120809f107e 0xa8a120c1db0b1d 0x26b42f6837d01c6 0x2fc17f40e38d3e)) (q (w 0x2704186820b073a 0x10ec3b081c70dca 0x9742d78b33192e 0x21020e3c5b90d06) (w 0x26c422809f0226 0x200c00985030fca 0x26e05583d28027 0x27e358837505b1)))) (q (q (q (w 0xc0a089c90109dd 0x72424142d9852a 0x114c06281568607 0x126c148405d80ba) (w 0xabe15780128703 0x1f9a1cdc3430025 0x3e424a43d18006 0xfb638f801287d7)) (q (w 0xac21f7caa50025 0x73400342fd85fa 0x10245aa80d0800f 0x1a0c1f4869f137e) (w 0x1abc2d2886288a7 0x39442b845310d6 0xd02241c7ad10b2 0x34224ac29503b6))) (q (q (w 0x126e204840d07ce 0x12d60d0819d1729 0x26fc402824110d5 0x34c3f384b501a2) (w 0x1eb424183190936 0x34e42c811717d2 0x126c062c0c50e45 0x168c2d8843908d6)) (q (w 0x215c43586af03b6 0x45c1ee83e907ce 0x34c42e84f917d2 0x9063d688590906) (w 0x6760d0819d11e1 0x10240ce8003092d 0x34c42e84f90482 0x34e3d688590906))))) (q (q (q (q (w 0x10dc2c783270b41 0x17cc43380ef100a 0x8fc00941a18d6e 0x90600187f6847f) (w 0x238447584e71189 0x110402980b2864f 0x16a43cf88c111ba 0x24c400944838b7a)) (q (w 0xfa408d86c0892f 0xc3fd44b58d3e 0x4400c8414898f 0x8dc00944e58036) (w 0xe141318746846f 0x14460e884ab0c82 0x552254c2950951 0x20520aac12309ee))) (q (q (w 0x13de2fb8b2318da 0x115c290c34d0c75 0x108c16280b302f2 0x1a443ba817f1646) (w 0x300427b8c47035e 0xf3445e8a470792 0x120c19386670cc2 0x94c02886770b72)) (q (w 0x5e62d4825d0b7a 0xda4359808307a9 0x291c59183c91802 0x16e424183270272) (w 0x5e42de85bf0cee 0x16a412e805104a6 0xf5c0b9880e8107 0x93411c8415147e)))) (q (q (q (w 0xf2460083690c92 0x5e405680af0106 0x16a402886771262 0x16f42dc8483064e) (w 0xf52041c25304ba 0x1afc600851b0226 0x1a0c1c6869f08be 0x5242de8483064e)) (q (w 0x19c43378669079a 0x110405986070272 0x20c57785b911ba 0x20e12985a904ba) (w 0x16e4577844111b9 0x52404183bc8227 0x2ca041c27f071a 0x228c0898c6914be))) (q (q (w 0x120c193869f0b52 0x149a0bcc5bd0b72 0xfa424e8b1b1746 0x5e419385a9096a) (w 0x20c14485b90906 0x16f4129838d0d06 0x139c44f42c584ba 0x20c0bc82c51132)) (q (w 0x9742de8683071a 0xdf442e408384a6 0x20c3f882850766 0x1a0c360838f0b7a) (w 0x16e424183270d3e 0x97412984e70236 0x94c27388990b7a 0xc3a08dc25d0b7a)))))) (q (q (q (q (q (w 0x22f40bcc1e103a2 0x20c08d889f0fee 0xc9c14489bf0b7a 0x9742de85b90906) (w 0x127c05b411b84a6 0x111c3cb813700da 0x2cc09984e907be 0x44c28583cd0272)) (q (w 0x16a457787fb11ba 0x94c041811b0b72 0x1a0c4ba406d84ba 0x6bc51f40838d3e) (w 0x221c20883d30c4e 0x73c0e8893108be 0x14430380831132 0x2172041c8c5088e))) (q (q (w 0x199c3308083142e 0xa1422180b3015a 0xacc03684d10b7a 0x97402882530b52) (w 0xd0c2ff84c48107 0x10f45da87608227 0xcc40918a4902aa 0x95402485250ffe)) (q (w 0x1b42de86830516 0x20c02882530566 0x162208dc25d0b52 0x130a09bc123176a) (w 0x1a0c524843d0ec6 0x1b427a825d0b7a 0x1834383878e850b 0xe4c360865502d6)))) (q (q (q (w 0x5ae34f8683072a 0x95412c84b7050a 0x46c03685b904ba 0x44c00982950956) (w 0x100c041825d0b52 0x12ec5ca411383a2 0x2c6c5f483e7072a 0xcc43589310026)) (q (w 0x16a41598113114e 0x13d412e805104a6 0x5f4575411b80da 0x2dc1f48b291106) (w 0x199405c86c1148e 0x181c22384230cae 0x147405980ad13e6 0x29245ca84370a36))) (q (q (w 0x46c34f816b133a 0x16a412a825904a6 0x1442dc85bd0d06 0x12dc089808304ba) (w 0x282041c06d09ea 0x1b427a80ef0a36 0x10dc159866907b6 0x16a412e80530166)) (q (w 0xa244df40a184a6 0x16e404180a111d6 0xe1401b87fa8143 0x12ac0e882950952) (w 0x2bbc14a80a11146 0x16a42dc806d0106 0x30d40e6406d84ba 0x1e14a80068107))))) (q (q (q (q (w 0x4a050c0d50025 0x93c4ee40b98bfe 0x92400940d5849a 0x44e11285c681df) (w 0x46e0ed81f50da1 0xba20b5c99f0025 0x93e00a817d8bfa 0x95623482e5009d)) (q (w 0x6f61ad83dd0379 0x96614a82250955 0x1fb2142c10117ed 0x13fc3f84289845e) (w 0x18e0e880630517 0xace34f88f71511 0x1a0c55a80630ffe 0xdac641406389e2))) (q (q (w 0xba60e88410858b 0x49426580230636 0x1f843b081830876 0xe743ce84490632) (w 0x11aa092c6830ca2 0xa641158301064a 0x374267844b13a2 0x1c2c392812b0002)) (q (w 0xe740d383190712 0x1a0c2d9893504ba 0xc4437640018872 0x409287f0864f) (w 0x155c32783790f3a 0x16cc328825d0aaa 0x16bc03181990b2a 0xefc12e85b30d06)))) (q (q (q (w 0x252000c27f071a 0x18e1a981991206 0x9aa000c0010fce 0x52c0108baf0602) (w 0x8c53c4125829a 0xc941c04023885a 0x8c18080950a62 0x155c3ea81230242)) (q (w 0x16bc47986290b2a 0x16cc3418c970332 0xcb20a5c00104ba 0x3fc11540a38146) (w 0x27d401086e10e4a 0x10144fa414d8186 0x14c40a681250146 0x11c12e85b308c6))) (q (q (w 0x2eca051c3010242 0x1b940e580570042 0x28c21d87610ece 0x11c01183010242) (w 0x155c28185b304ba 0x18a40cc859511e6 0x9742d98683192e 0x1504000814b0ace)) (q (w 0x16cc47940018002 0x28e21c85948047 0x2262092c86310ba 0x2520a5c80b0b1e) (w 0x24f20a6c4d5057e 0x40a6814b03c2 0x16cc0cc825d0146 0x72e52a80130d06))))))) (q (q (q (q (q (q (w 0x136435f814d114d 0x317c0cc85950c96 0x16cc34181d103b6 0xe344eb81cb04ba) (w 0x19020a6c3530d06 0xc9a0e5c2950b96 0xd4c1be89150432 0x8ae0e8893c8433)) (q (w 0x1a0c0cc85570431 0x1f34000814904ba 0xecc000414d829a 0x4c2568a0a8603) (w 0x151c14c826f0dd2 0xa62193c5b30636 0x16cc1918a0b095a 0x17fc4be8c7e865b))) (q (q (w 0xcb40098249145a 0xf9444688e1064e 0xc0444f80e507d2 0x18a40d386770292) (w 0x16cc12e800111e6 0x227c1f488e0834f 0x23cc0d381d103b6 0x16bc46e41a78b66)) (q (w 0x69e0a68863034e 0x74418084a90249 0x412e85b30d06 0x2540cc4125829a) (w 0x926092814d01a6 0x19444eb831104e9 0x12dc0cc84cf0042 0x16cc341838d09ea)))) (q (q (q (w 0x172c230841b04ba 0x6660d3804f052a 0x2c540858105018d 0x76c35786fb011a) (w 0xfa415f88c50026 0x22640728023110e 0x97405180010f82 0x662046c6830b66)) (q (w 0x4124808d05ae 0xcf2046c125034e 0x4c1e982b9039a 0x76c15f83690d5e) (w 0x39463483e91122 0x1f5445182d7052a 0x8c2d788671182 0x69c0518125011a))) (q (q (w 0x16cc341838d029a 0xdf2046c00104ba 0x28e1a982190412 0xfa442b828f10d5) (w 0x18c046802316ca 0xc1c34182b2818f 0xd82082c001011a 0xc1c082886b03ea)) (q (w 0x40f08063011a 0x18c063885903a2 0x31e00083b300c7 0x8c082c3dd1311) (w 0x25f44af4125818e 0x4c2ff86fb0dd2 0xf945448281065a 0x52412e802307ce))))) (q (q (q (q (w 0x18c000808d060e 0x49444a80c7114e 0x8c2d788ea8047 0x23418386830566) (w 0xc1c54440238002 0x23401181f50002 0x8e1d988a68003 0x18e4ed80731251)) (q (w 0x2b0c08283b310d6 0x1a8c1ad893504ba 0x1d4c20840738d06 0x218c27a81a0811b) (w 0x234351801313b6 0x1b4428d81f504de 0x2162046c1e1031a 0x18e351808d00c6))) (q (q (w 0x12dc27a8c33164d 0x46c368889f0a36 0x1cc046c60703b6 0x41ad8b650d46) (w 0x1cc03183b30d06 0xd6c5b280010c0e 0x2fa42a840638d06 0x1f84091881480e7)) (q (w 0x7d413787530a5e 0x234063c18d0da2 0x8aa046c6070d06 0x234082881d0306) (w 0x1a8c1ad80730026 0x306c5b2800100c6 0x24d412e839d1586 0x185a031c68306b6)))) (q (q (q (w 0x2582039c1d10502 0x4a046c30b061a 0x18bc15141058572 0xf141e382ad01be) (w 0xdf410f837f0d46 0x49624c801281bf 0x53625981ab0975 0x4a0ccc30706c1)) (q (w 0x10dc39941a192fa 0x15c37240918122 0x10f409b876102aa 0x10d4524835d06be) (w 0x3e451941558246 0xa6416a86b6834f 0xa42104c0610bde 0xc9418e891d02e2))) (q (q (w 0x10b4586821514a2 0x97403084630a62 0x1af40d583fc82e3 0xd6c2c9843b1086) (w 0x1d3c3b080030ca2 0xc942834219861a 0x8641ce812104d6 0x325c10a86e5061a)) (q (w 0x10ea090c20704ba 0x32441cb85930246 0x81c37287610242 0x48612e8c97042a) (w 0x29441ce89c10431 0x2fc4f1805705fe 0x140c0b88121052e 0x9742d98c970002)))))) (q (q (q (q (q (w 0x107418240578d06 0x5c602d8b9a8243 0x86616989050569 0x294408c8b2102b9) (w 0x8ec009415d926a 0x8ae19f8012843f 0x4a11dc24b0025 0x8d40094247848e)) (q (w 0x8f611e8012846b 0x4a124c6010025 0xbe4009424b8bf2 0xa06178801284d7) (w 0x4a047c08f0025 0xbcc00942ad85ea 0xad616782c88567 0x24a15cc2cf069d))) (q (q (w 0xcec0094093859e 0xaf615e8012857f 0x4a045c08b0025 0xccc00942c18582) (w 0xb561a280128593 0x4a170c2e10025 0xadc00942ed85da 0xaee15d8012856f)) (q (w 0x4a043c0870025 0x266400942f192a2 0xbd6557801285e7 0x28fa17cc6e90025) (w 0x58400942ff859e 0xc063a9801282c3 0x26f2185c93d0025 0x2974009430d859e)))) (q (q (q (w 0xc9e62780128623 0x4a171c2e30025 0x3c009432d8df6 0xcc63b98012801f) (w 0x4a199cbb10025 0x31bc009433b881e 0x8b6167822c867f 0x4a1a1c3f50025)) (q (w 0xb3c644427d84fa 0xa7e167829e868b 0x4a0dfc2cf037d 0x1a5c00942cf8ba6) (w 0x75e0eb8012869f 0x4a004c0090025 0x1844009435d8c2a 0xdae2ae801286bf))) (q (q (w 0x4a0b1c1630025 0x78c00941ed83da 0x6160c2801283c7 0x4a1c0cd050025) (w 0x31c009438f8bf6 0x1fe03f880a8027 0x1152063c4c71145 0x1fa21c9c0190022)) (q (w 0x7b21cbc86f0006 0xecc406888306d2 0x10741e741ed8686 0x6c1c943438b72) (w 0xf5407886f68727 0xc3f840f186de 0xf9c1f28040878b 0x49c0f743c79922))))) (q (q (q (q (w 0x100c1a9858283df 0x24541d5888087bf 0x3ce0ee80f287cb 0x229c1f2c0ff07c9) (w 0x61444a43f58006 0x2b4c40e84058426 0x229c1fa8839139e 0x24a420243f58006)) (q (w 0x15c18544058706 0x103e00188a70fba 0x140c3ee81551109 0x229c0e88183081e) (w 0x133422844158006 0x1f743728761087e 0x20e403085bd0a06 0x2c34185444b8ab6))) (q (q (w 0x55c0d381230896 0x10542de806113ea 0x60c5018881081e 0x74466b881d074a) (w 0x20e40018503114e 0xfd61fa886b0ab6 0x112e2ad81f71071 0x16e40e3825d0b31)) (q (w 0x280c20a8880838f 0x11462ad8839074a 0x1a4407483870ec9 0x14400a86770b4e) (w 0xd140ba879288af 0x5d61268239070e 0x2c2418a803d1a45 0x17f42fb82e702ea)))) (q (q (q (w 0x75c00a805108ae 0xe9441c8881081e 0xfd40dd855b0cee 0xf600188a703a2) (w 0xcf41c2832f0a1d 0x22041d5883882eb 0x21ac07f8915080a 0x229c224803d05cf)) (q (w 0xb9a01ec81d0006 0x229c40e803d08a2 0xf94435403d8006 0xc45342e78ab6) (w 0x69c1e742e785ce 0x10740308503190a 0xe945018881082a 0x229c47585b90fba))) (q (q (w 0xf417388390006 0x61440e4315903a 0x2e5c48c85f3112a 0x229c18a886b0436) (w 0xb9c41c85b90006 0x1a201ec03d11d6 0x1bf4205881d07b6 0xc1c28d880f102a)) (q (w 0x7740d1838505ae 0xb9e32f8aec830b 0x78400487a10841 0xff20c5c3550316) (w 0x2a0404680a3024e 0x19fc000825d18be 0xdf46328750811b 0xeb44038353011a)))))))) (q (q (q (q (q (q (q (w 0x200420187a10fc2 0x1a5425380f0811b 0x5246208807031a 0x20743578ca7011a) (w 0x28a046c18b1012 0x9741de87a10292 0xde433f8807005a 0x602046c08d1002)) (q (w 0x291c0d6828104a2 0x186c40983d70492 0xe8c33486590d66 0x28e17a836f0dee) (w 0x28c33082f3039d 0x54c4fa8119101e 0xde41cd80090376 0x2340c588091002))) (q (q (w 0x1f82051c0ff0a06 0x23604680a3075a 0xeac06740a3876e 0x108404680a30fc2) (w 0xecc402408d8f42 0x97c40940a3811a 0x2341d28804819f 0x15c1d88800824f)) (q (w 0x28c3f08127100e 0x28e04688050f42 0x7d40098b951029 0x201c22e86190a36) (w 0xe6c20883a5039e 0x23440280a30766 0x71a009c81d031a 0x15c4d6852b0242)))) (q (q (q (w 0x1f842d98001005a 0xe941d98801100e 0x23440280130762 0x183a009c67f0f42) (w 0xc643c783051a4e 0x16cc000852b0bae 0x24ea046c6fd0cfe 0x329c48a80a384ea)) (q (w 0x48633f807b06a6 0x200409083b51009 0xc3f087a1011a 0x23635a80131016) (w 0x20c3678185019d 0xc3f081db0386 0x1bf440e86950d5e 0x23440380131016))) (q (q (w 0x3ec08080a28107 0x23633f835506fe 0xf74051c3a9100d 0xc3f083f1090e) (w 0x28a067c0131016 0x1f8458880cf06b6 0x202404688050006 0x19fc3d086b50106)) (q (w 0x20e04a80131016 0x4046c3b51001 0xea440381170c1e 0xc643c78421100a) (w 0x1f843d080830be2 0x4c40586fd0006 0x1bf4147881c8107 0x202c04184f5102a))))) (q (q (q (q (w 0x18c0de40a38026 0x2af440283a9100e 0x1e8404180a31012 0x4c40580030fc2) (w 0x20740fa84948107 0xc3f083070dfa 0x2072051c0131016 0x19fc0ae83e9152a)) (q (w 0x33e00086070b66 0x146c0fa896f1039 0x3ec067808c81f7 0x202400187e1060e) (w 0x4c4058083120a 0x129437e881c819f 0x28c01a80cf100e 0x4c40580030fc2))) (q (q (w 0x1a8425d40a3900a 0x102c52486b70352 0x20c33f880f16de 0x4c40586fd09ea) (w 0xc1d487e0819f 0x3ee40280131016 0x1e3c00087ab1269 0x48423388008243)) (q (w 0x1adc32686a10632 0x3ec403804d019e 0x1f840518815009e 0x20c009880b0006) (w 0x33c0278466809b 0xc3f0812b09a2 0x7a4400870d0cfe 0x31941bf81010452)))) (q (q (q (w 0x329c19580b50e4e 0x19341be87a10842 0x4c40580830d6e 0xebc40340a3809a) (w 0xdf463288010146 0x329c35b864d0656 0x1f843d08083009a 0x4e009880b0006)) (q (w 0x2052026c22b0a59 0xf6c1e6881d005a 0xe0c2668c108107 0x28e13f8819115a) (w 0x1bf440e81db00d1 0x201c13d83ad1016 0x1f82067c01306a6 0x246440480cf139e))) (q (q (w 0x7840b040cf86fa 0x207207dc4030736 0x3ec40586fd0b3e 0x22a413541218026) (w 0x202c1cd81d10142 0x196409087e10006 0x84c1f780b90af2 0x14400a80cf040a)) (q (w 0xc2a050c0130146 0x202c0e882590842 0x203c00987a10006 0x33e10980ce8147) (w 0x207414a81db0cf5 0x2e407d880b0dfa 0x203c05187e1019e 0x2842dc85bd1032)))))) (q (q (q (q (q (w 0x12ec26d40a18026 0x205427a84b70d02 0x2074029880f0226 0x46c22140a38026) (w 0x168421b80a30892 0x1bf40cf881d00a6 0x75c5f48b1b1416 0x78a051c01300a2)) (q (w 0x204c137824903ba 0x168c27686d10d5a 0x33e40e81db00a6 0x16e40f980130252) (w 0x28440280a31032 0x7143f040a39016 0x1e8420883b30376 0x44e27f81d10b72))) (q (q (w 0x44c40782590821 0xe6a089c1d10026 0x20142dc811303e6 0x204a089c0a30142) (w 0x46e2d184ed0d5a 0x203c10285ef0fc1 0x17f42ce85a70766 0xf4c28b86b11026)) (q (w 0x9fc12980ab07ae 0x124a090c3690cee 0x1f842f783fb072a 0xecc27f82050d82) (w 0x2bc40786490c0e 0x20541b4812109ce 0x20c013802d1012 0x1a7c33e83a5100e)))) (q (q (q (w 0x19dc02884030f42 0x9e00981d7002a 0x14c36c824f0235 0x14433b8027103a) (w 0x4c05181131032 0x2002013c0a1100a 0x2012016c0270756 0x9c40083b11882)) (q (w 0x1f82016c02d100e 0x9c400802d076e 0x1f84013808c805b 0x9e016880b0006) (w 0x201437e8421019d 0x1e84016880b004e 0xf8c07b40138026 0x38a013c2d10d4e))) (q (q (w 0x250c410402d86aa 0x1ffa041c403076e 0x112c475408d807a 0x2040ea83268143) (w 0x4c00187ff0806 0xea444080e5112a 0x20605080030ffe 0x232050c1830025)) (q (w 0x20604088a70766 0x232051c6770589 0x1b428240cf8752 0xc8c10283910526) (w 0x28b45058b1b022e 0x19dc0728895065a 0x23408581490102 0x20e406788810026))))) (q (q (q (q (w 0x8e04680230ab6 0x1f74036c4210011 0x74c040c02310d6 0x229c009803d0ffe) (w 0x8c25e886a807b 0x3c0f588e0819f 0x624019889509ea 0x8c43587dd0666)) (q (w 0x21ac27f8032801f 0x3c46280e38046 0x137a07bc013001f 0xdf4015811386ae) (w 0x86c2dc8c11185a 0x21ac3ee80f711d6 0xadc560402b8046 0x33c01540f784e6))) (q (q (w 0x2202015c08d007a 0x2340158839075e 0x4c19388948057 0x3d43ee82a10a92) (w 0x8c435802b122a 0xedc07188a6807b 0x2592067c30f118a 0x754009411b8466)) (q (w 0x229a067c0cf0243 0x4c0ea81d1007a 0x1dc178403d819e 0x13c4462822b053a) (w 0x75401980e30842 0xf447580590fba 0xd4c06781d1114e 0x21ac015891501ea)))) (q (q (q (w 0x229a019c0130046 0x4c0ea8081001e 0xac53688eb14aa 0x8c43580331072) (w 0x8e284800f811a 0x3a015c2950a75 0x101c18d802b12da 0xae2db882b0b56)) (q (w 0xf7400785dd1049 0x16ac411802b07d2 0x76c03481f08057 0xac13d896d001e) (w 0xc413402b8b56 0x5a42ef87448067 0x147c3bd87150632 0x8f419f403d86b6))) (q (q (w 0x206069885480d3 0x1082046c1d10c05 0x1e9409740cf8faa 0xce415a88b081a7) (w 0x1ee421040e3811a 0x10820aec859024f 0x90444f41818f3a 0x6161e288988307)) (q (w 0x62610d841d1821 0x20d20c5c4ff12b9 0x228a0c6c5ab0b66 0x1ca41e041ad8252) (w 0x71619785448387 0x71e433848b10b9 0x17a20e9c32f0331 0x10ac1f641e98576))))))) (q (q (q (q (q (q (w 0x7c61d987f083d7 0x299a0f9c6fd001d 0x14a405b4229811e 0x26c09c423d85f2) (w 0x1e209cc65b0cb2 0x1e600983a502aa 0x3c33e83b30ff6 0x272446e84f50faa)) (q (w 0x74412c852300da 0x9fc46088a30faa 0x16e42d985bd03e6 0x5541d2882880db) (w 0x6c00c85350eae 0x93e27a800f0cfa 0x15f203cc4f500f1 0x1fbc11c80a31266))) (q (q (w 0x1e4002867702fe 0x19dc02880d50cfa 0x93c4c383b304b2 0x19f426884f50766) (w 0x19dc52380d5001e 0x74414a800b00a2 0x9640e8861e849f 0xda427b4251852a)) (q (w 0x93c59180050a22 0xa540058259148e 0x14412883b303a2 0x16cc2de85a90cee) (w 0x1e40f8424f80da 0x25720f8c7c10cfa 0x992139c0e90bee 0x3cc0ee87470956)))) (q (q (q (w 0x1acc1e9426583a2 0xc340e9800506d2 0x7441c28625015e 0x17dc050832f079a) (w 0x22f413280e904e6 0x16f4007824f03e2 0x16cc02884970cee 0x14820e9c06d0b52)) (q (w 0x109c11441f18962 0xc2c4c384208453 0x13c4172800f0cfa 0x74412c8295067a) (w 0x18e422381ce849f 0x10841cd80b90012 0x1b40e8824f0f82 0x93e2d485bd0b66))) (q (q (w 0x24a448c81a51209 0x23400941a586aa 0x17f4595838504c6 0x74414a800b04b2) (w 0x38c2e183bc811b 0xe142548005036e 0x74414a825904fe 0x72c009839b0e8e)) (q (w 0xa540e8800b011a 0x16a40e9824f10ba 0x23603685b30b7a 0x7541d085130321) (w 0x4c14a82d70216 0x6de1b48c6c81c7 0x111c13b827b015d 0x141e4830310de))))) (q (q (q (q (w 0x4c07181b71106 0x19dc5238b29001e 0x14e41d040e380a2 0x116418182b9014e) (w 0x9ec2df873904ee 0x29e14a85c108fe 0xf2444181730689 0x18ec08380a710de)) (q (w 0x6bc40682950026 0x38c21185f71376 0x19dc24b80d5148e 0x29e028800f04fe) (w 0xd74071c1a51105 0x69642c87b902ba 0x1d62071c7b901c5 0x5dc55f82e703d6))) (q (q (w 0x1a7c02880e30d66 0x8a459480130172 0x21640ae80b90026 0x29c0d2c69f034a) (w 0x7cc2d4808d1132 0x1b400785b30b7a 0x23605585e880db 0x150a053c1970025)) (q (w 0x31b400940ab8cda 0x6de0e8850c832f 0x23040aa825111b9 0x15c281868319c6) (w 0x247426141558faa 0xa0c64b41d38faa 0x1dbc0aa81d3034e 0x1b45e186830a06)))) (q (q (q (w 0xc9423686c680db 0x1a0c1d987fb00da 0x3c3ea84531146 0x1b618c8a5510ce) (w 0x15c0aac3b30ff5 0x1f5422988a300da 0x6fc52a8867001e 0x54405e829880db)) (q (w 0x412e818d017b 0x1ae413f87d50bba 0x45c5f4889107ce 0xc8c24e8a0b080e) (w 0x7d4007406d80da 0x114024829682a3 0x69e0ed800e808b 0x8141468a250715))) (q (q (w 0x74e2fe85a6837f 0x11da029c053001d 0x7e415941d58646 0x12468087b083b7) (w 0x1642484049808e 0x77461d41eb86aa 0x7d612f800e83e7 0x4a114ca21001d)) (q (w 0x394412424f8606 0x7f60fe82de84b3 0x9f20fdc3cd03f5 0x19dc086425f8456) (w 0x9962e68564821b 0x179a005c0150015 0xebc2b142738692 0x35602880d484eb)))))) (q (q (q (q (q (w 0xa7a07bc23701ed 0xb5c00342018402 0xae2dc802a800f 0x152a0f7c68f03dd) (w 0x1a042b4427d8d16 0x6760cf819c8507 0x26c2146c6770c91 0x19f435f428f808e)) (q (w 0x75600181d48527 0x14c2060c68b0181 0x86415842978b6a 0xa7634784348433) (w 0x4da0adcb4502b5 0x1abc00741378d1e 0xac634a800e853f 0x3a15bc693001d))) (q (q (w 0x1ab400742bb8d56 0xb461ed800e858b 0x3a16fc6d9001d 0x184c00742f18d92) (w 0xc1630c800e8607 0x3a18ac445001d 0x1b44007426f84de 0xcb6366800e864f)) (q (w 0x3a197c6cf001d 0x1ae429c400f8d96 0x10e35c80428667 0x4a0b9c1730025) (w 0x5b40094187830e 0x5be0b7801282db 0x4a0bbc1770025 0x42c009408f811e)))) (q (q (q (w 0x41e08380128217 0x4a081c1030025 0x424009410f821e 0x22e04580128213) (w 0x4a043c0870025 0x72400941d983b2 0x6460c880128393 0x4a0cac1950025)) (q (w 0x64c009418f831e 0x37e1aa80de8027 0x20340c9c17307a9 0x1ee4210823b046e) (w 0x246444186590cbe 0xd1633b8859040a 0x9f21bcc305016d 0x9f630380530a9e))) (q (q (w 0x78a1c8c3050659 0xd2c21443cd8496 0x17440f9808487b7 0x7cc12a40858696) (w 0x2dc1a5808500ea 0xe1203ac5d1052a 0x72405b408583b2 0x196432b832e83e7)) (q (w 0x424081880c84ab 0x544205889e87bb 0x41c40643e38a36 0x19a410143e5821e) (w 0x2dc0ec89ae8407 0x2034037808b00d2 0x5bc0b981630622 0x132a034c65905ce))))) (q (q (q (q (w 0xe0c1be810106ae 0x6561ee819486af 0x20321f3c607064d 0x146c00743e982e6) (w 0xd840a8889e87db 0x8a1fac4f109ea 0x17f42fb8b29135a 0xfee2f580c91146)) (q (w 0x2e5a1fec9ad0589 0x17f452d88a30b72 0x9fc1fe8b290492 0xfee1fd85e30bd6) (w 0x29a1fecd210b4d 0x15dc07480f50912 0x624451801507fa 0x52c09084490b7a))) (q (q (w 0x6261fd86690cb2 0xc1c029816f0665 0x68c0be8385031e 0xfc16c848908e6) (w 0x4842d3857701d2 0x29a01fc051002a 0xd1421083ef17f6 0x246407a8883007e)) (q (w 0x5409087b90706 0xfe1fd814b0892 0x38c188816f0329 0x2fec0b082f90656) (w 0x8141098c6507de 0x52c2248ca7007e 0x5409081890f72 0x14041428342807f)))) (q (q (q (w 0x16e40a584ff083a 0xfe3dc803f1146 0x3a616880530659 0x5bc00982e107ad) (w 0x58417c80e30313 0x48434f87b90842 0x9fc4fe803f034e 0x38e10d89ce807f)) (q (w 0xbe20cac2250a31 0xa1632083850392 0x8f60e481d90479 0xb861f28087014d) (w 0xc42199c0870025 0x16ea101c2bd0406 0xad623f80b1056a 0x5ee00c817b1575))) (q (q (w 0xd1664b8c1b0a0d 0xaec1fdc4e50149 0xff61688669058a 0x9ec33086670135) (w 0x1016158800e8137 0x103e16282bb18f5 0x10121c9c3931651 0xb441fd4405834e)) (q (w 0xfee0d383fd0046 0x47a145c5030515 0x139400d80190832 0xac419640118022) (w 0x54415b800e8033 0xb1415d895c801f 0x10560a883268037 0x1b643e806d1145))))))))) (q (q (q (q (q (q (q (q (w 0x108e193826f0e8d 0x209a214c003045d 0x5cc0c84435807e 0x12fc2198416888b) (w 0x4141e944178cba 0x22c08480a68897 0x14c16f832c88a3 0x294007844288a7)) (q (w 0xaec046811e88af 0x227a046c2d1062a 0xdd43de44598006 0x39443e445d86ee) (w 0x137402983ec88c3 0x199c2b7848f0a9e 0x54419743ed8cda 0xc1c1378cca88d3))) (q (q (w 0x14c1fe845288e7 0x1c44095447785a2 0x4ae3b087671382 0x2da241c6fd10b1) (w 0x2da243cc7b02d6 0x5bc1ea4489810e 0x4ae095843a8917 0x122a21dc29f0895)) (q (w 0xa7c074444b853e 0x7d424340e9834e 0x4303832704de 0xf4c16081a701d2) (w 0xda421d829f10fa 0x100c0d684611122 0x3a41da883481d3 0x31c1d48403018e)))) (q (q (q (w 0xea403640e98806 0xed441a840301d2 0x2da036c403018e 0xf9a063c1cd0a6e) (w 0x3a62708af50a36 0x14c160c55908ed 0xf9e3418ad687a7 0x2da243c9051121)) (q (w 0x4e2245c3d502de 0x22c3cb4139844a 0x56c5aa8152891f 0x124e1b4843a8923) (w 0x122c35986b118f5 0x10441c2833903ba 0x124219cc0a1036e 0x13f4091819101ea))) (q (q (w 0x1d1c63c88dd02de 0xce4208851b00e6 0x228c05083690d06 0x28430b433980da) (w 0xb4224ac16f0923 0x73c182832d00ae 0x228c14f82df0faa 0x4029449980da)) (q (w 0x126430b449d8c0e 0xb7c24e832704de 0xce224cc06d1146 0xec441a84990d3e) (w 0x1b445183a510fa 0x126605084108673 0x1b445181d10671 0x9740a78bd48673))))) (q (q (q (q (w 0x81c10a8345023a 0xa8c0b88325178a 0x306c5cf835b08d6 0xec441a86a30faa) (w 0x228c1d2887d0d06 0xce4243414f80da 0xce40a7889082e3 0x53e28181710be2)) (q (w 0x5c61cd81d10931 0x53e03688a3029e 0x1f54128807911b9 0x20d42de8aef0d06) (w 0x53c0c683a510fa 0x55403688a30762 0x219a036c06d1146 0x284451806d0012))) (q (q (w 0xe3423040099146 0x29c0b9848e80f3 0x4243cb414f8322 0xa7c188814f01da) (w 0xbdc3fd40ed8242 0x273416e414f8006 0xbe463d8087055e 0x14c13781f5016e)) (q (w 0xcb41978303060a 0x53c13f82b10242 0x3b4448807910fa 0xc3fd8403035a) (w 0xbc40f140798012 0x9240ee838504de 0x100c0d68079081e 0x2400187fb0242)))) (q (q (q (w 0x100c0d680ec80f3 0x3b600480030ff6 0x22440138be500f1 0x219c3ea800901da) (w 0x1b443380cf00da 0x9e16f83d28013 0x2ac202ac0a100a9 0x6a4147406d82a2)) (q (w 0x1e137800680f3 0xb02067c26f0709 0xe42076c2df044a 0x2ce401f414f853e) (w 0x2441388990436 0xfc224814a807f 0x2ac196403f834e 0x17842d6820505a2))) (q (q (w 0x12e465983ce82ab 0x12740aa418d8c9e 0x6a61d4886e82ab 0x51a0d6c1a702aa) (w 0x51e1b0816502a2 0x23459482c50045 0x16e400e85730a9a 0x2361c681a7104e)) (q (w 0x2342b5821d0595 0x1f40a383070886 0x644043808f0116 0xe3434186b5014e) (w 0x209c2dc87b90242 0x17ac44c841d034e 0x209c44c81ad0352 0x21640d3830f0216)))))) (q (q (q (q (q (w 0xfe0908009007e 0x69c381830f1131 0xfc11680090242 0x10ec24480a6807f) (w 0x112c05b407d8896 0x5cc3de408d8926 0xc420a3c29f0622 0x178442e41ad853e)) (q (w 0xfb40a1422d942e 0x218c2a680db01ba 0x15bc1e782d10046 0x13fc2d6800f07fe) (w 0x21740e3829f083a 0x86c10e8b3f0f5a 0x12745c58905045a 0x69c00485b90d06))) (q (q (w 0x309442a41438cf2 0x8b614f8018838f 0x8b4612890510ad 0x71e4d98053038e) (w 0x2414029822d10ad 0x86c42e88550b5a 0x69c0048143038e 0x3c13c84d68287)) (q (w 0xa7c188814f0a9a 0x7442b857305a2 0x285c42e80e5083a 0x16e424e838d034e) (w 0xd0c35a812c803b 0x8743d6885d038f 0x1a0c00e821b0ad6 0xca41f88040803b)))) (q (q (q (w 0x13ac3518b5f0ca2 0x14c11688570ae6 0x217442a841d1672 0x69c2dc86df0f5a) (w 0x11bc0a88198851f 0x287407086b50caa 0x217427f818d079e 0x15b42b5821d0f5a)) (q (w 0x50c00e828f0436 0x242dc81210292 0x5ac008401d834e 0xd7404682790046) (w 0x124c14f8311045a 0x14c16881a706d2 0x444b489068023 0xb7406b40e19366))) (q (q (w 0x69c1b48011011a 0x7bc143844e81af 0xca402083c70946 0x1d843bb84eb0642) (w 0x15cc328831913ae 0x1a0c1c6841d09fe 0x39444341438b72 0x127406b814302d7)) (q (w 0xb5432040d78012 0x4404682dd059a 0x2e520a1c1a706d2 0x130421f814d01ba) (w 0xf2c010844d0f6a 0xca417e82670946 0x64427581670642 0x1d8439787770e76))))) (q (q (q (q (w 0x192c2a98319084a 0x2ce44fc85730ca2 0x4840a4841d09fe 0x862f6810b0b72) (w 0x50c01083a910e5 0x3842f585ed01ae 0x8600e81490012 0xb7416682d50c7d)) (q (w 0x69c1b48011011a 0x35c0aa888681af 0x69c004849d120a 0x2414008886c81af) (w 0x2406b88730b5a 0x13fc4c381c68023 0x1274007816b0d06 0x59c17540d7834e))) (q (q (w 0x64439d836316be 0x21b438784250996 0x15ac0a180d70f62 0xea400885eb0bda) (w 0x81410e820b0156 0x48400e810b0042 0x4840d3830f0012 0x1c941134011807e)) (q (w 0xa42a982c30712 0x22cc2ba856f07fe 0x7627f841d0b6e 0x208460885010169) (w 0xea441140218f4a 0xa8c010814304b2 0x13fc00e85eb0bda 0x2441585b7083a)))) (q (q (q (w 0x4600887a5007e 0x8616b81a70a29 0x13aa008c1210022 0x1bfa014c2170646) (w 0xc3c41540ab883a 0xa409081a70156 0x52401f80110056 0xb8404640118012)) (q (w 0x141b4829f0622 0x1fb407180088053 0x3f41a1402b8022 0x1ee420e89f901f2) (w 0xfe2dc87ed0a06 0x18fc2f589b30449 0xbe405b830503c6 0xa5401481c903b2))) (q (q (w 0xfe0d3803f1132 0x55c4fb80dd0685 0x1ee403080290376 0xfc10e87ed0a06) (w 0xe5c1ad829c807f 0xb140078019113e 0xf3444182490726 0x2dc182849303c6)) (q (w 0xa5401481c903b2 0x1ee4281803f1132 0xac42c81a70fda 0x115200cc0110012) (w 0xc422a4029821e 0xccc06c80a701d6 0x23417c8087059a 0xda414f83110896))))))) (q (q (q (q (q (q (w 0xca4020402b800a 0x1fac204840d07c2 0x76405b82fb0926 0x1f9c01581bb0392) (w 0x64001879d0dbe 0x240fb80110012 0xae01987e28033 0x1a008c0110032)) (q (w 0x92424640078162 0xc618283268033 0xe02019c225015d 0xfe034831107ca) (w 0x140460885870039 0x52c1fa85b7083a 0xe12058c7b90242 0x2ca40fa808503e6))) (q (q (w 0x18fc1258249060a 0x22642e88295009a 0x2c43f6814501af 0x2c64a9827f10b2) (w 0x133a046c3690119 0x33540b480d981f2 0x1a0c1ad8b9f0796 0xe9c43740dd8a06)) (q (w 0x23444186a301ba 0x9ac38c82a7010e 0x17ac2f6831f0502 0x1fb43dc841d003a) (w 0x35c13f821f1286 0x4400489530162 0x35e029834e8163 0x2532058c1a70161)))) (q (q (q (w 0x242f985e10442 0x37600880b10296 0x30413e82710f21 0x1ee444c84430b6e) (w 0x38627a84d10012 0xcba06ec1a701b9 0x54415b80e3853e 0x1e00383da81d7)) (q (w 0xfaa0a1c29500a6 0x1784459856f0446 0x1ee420e85b70be6 0x52e14a8340828b) (w 0x5a60a8815585ca 0x7240ec837907b5 0x227c14a80370196 0x21bc0a2889902d2))) (q (q (w 0x4405880dd0fda 0x32a01bc1a70012 0x18120b4c1c904de 0xc0c182805300ea) (w 0x5a41a583db0a5a 0x4444f80e1052a 0xde01b80dd0162 0x5440a281551131)) (q (w 0x1fb40588009006e 0x1b4a01bc1a701ba 0x58c05b80870552 0x1d6090844b0876) (w 0x2e5c35b80b50655 0x19c50b40b1994e 0x21ca05ac87900cf 0x2d427a80c100ce))))) (q (q (q (q (w 0x2c42f5804d01ae 0x1360248ca7185a 0x4840438071095d 0x10ec05b40678456) (w 0x5bc0c740718896 0x53c084808b016e 0x215c038866708ba 0x484026885501ca)) (q (w 0x2572026c3b500ce 0x924187801b0046 0x16ac2db80d70496 0x952011c121009a) (w 0xebc011404d84de 0x329c616858c8047 0x17ac00e4067942e 0x21c0a0826b078a))) (q (q (w 0x8ac3f5808d03b2 0x1f9c10f827f037a 0xc3ce87e900ce 0xd5c10884ca80cf) (w 0x1f9c653807b185a 0x2361d380030f3a 0x8c120806709ea 0x4841b04023834e)) (q (w 0x8c0d3830702a2 0x19e0048011006e 0x6f40d380eb0fd5 0xc3ce827f0fd2) (w 0x13c40a5828a8163 0x19c05881a7011a 0x44004802302a2 0x1f042104023806e)))) (q (q (q (w 0x19c14a800680cf 0x8843bc85e100a6 0x1e0d385f30102 0x1a033c5b70155) (w 0x4400483af076a 0x2360d38142800f 0x862003c0070045 0x2ec61182db041e)) (q (w 0x14cc0688041087a 0x1d8c0a6819d0e76 0x130c616849b084a 0x17cc3ce87e9022e) (w 0x2ad41d3800300ce 0x440c087e70482 0x1c00480230006 0x69c0a54011806e))) (q (q (w 0xf14008815105ca 0x24011800700ce 0x6f43f54007806e 0xda424a83d48023) (w 0xc2a011c2df053e 0x1c01bc0a105be 0x19e050830a8083 0xcb2055c1510fed)) (q (w 0x2c616882bb062a 0xb7c208849d0845 0x208205ac0070142 0x2d43f183b30542) (w 0x2d602080070012 0x2205dc3b310a9 0xeb405d40c18c66 0x10400380b50182)))))) (q (q (q (q (q (w 0x3061d688228177 0x2ee05a80070176 0x1f9a068c6330fc5 0x2ec3f480d1074a) (w 0x10405a80070012 0x17bc1f388bc816b 0x110c334811f04a6 0x2ae416880ed065a)) (q (w 0x17cc16f849d15d2 0x17ba05dc2170b72 0x21cc334811f04a6 0x14c076832d0886) (w 0x1d1c05d8ae905a2 0x17cc16f826f02a2 0x2ee0048007042e 0x3461938ae900a5))) (q (q (w 0x1c2f982df0176 0x143c0d140bb8012 0x2dc166863d0c0a 0x110c08f8277039e) (w 0x14c22982250cd2 0x1d1c57480b1004e 0x52416f826f02a2 0xac400480070be6)) (q (w 0x34405a80410176 0x1042f9800705be 0x210c41840b18012 0x9a05dc51b02a2) (w 0xe12013c5a90b56 0xc140e784110c5a 0x1c16f80bb064e 0x1d1c0138b968177)))) (q (q (q (w 0x26cc029402784de 0x20841108027064e 0x2c405d8823074a 0xb7c00480410be6) (w 0x1262013c0b5000e 0x9c00382df0692 0x9e15b8468800f 0x974599812d0255)) (q (w 0x77c03840418a9e 0x18467a85ee8163 0x1f6058807c816b 0x20a2014c1070051) (w 0x21c045807106de 0x70a043c1ad04d6 0xa451640b18232 0xebc04040bb835a))) (q (q (w 0x35e14f832c81a3 0x37620183a50b05 0x51a070c18707ad 0x3b605381910116) (w 0x10441ea816f0e8d 0x17cc4d68006823f 0x197c09c412b8012 0x140c048412d871a)) (q (w 0x10e18b80428123 0x29c0c8808b07d1 0x4e639088288117 0xf20a0c6610745) (w 0x26740ff845f023a 0xba201ec785173e 0x4ac0b8411d8736 0xf633e803c8287))))) (q (q (q (q (w 0xf94082824f0115 0xfa0a2c1a10502 0x741c988990d66 0x5142f582490496) (w 0x87c3dc803d1106 0xa24004869f12a6 0x4a441383b5072e 0xe9c0a1812b000e)) (q (w 0x1c0948143104e 0xfe1ee808a803b 0xdbc136814105e5 0x220c0a981190776) (w 0xa2428180ff005a 0x5840dd8121049e 0x1ee4095800912a6 0x4a40a18859104e))) (q (q (w 0xe2a00ec007003a 0xf2087c247021e 0xa2409488830d4e 0x27da0a0c0070286) (w 0x8f207cc34301f2 0x10ba0a2c295044a 0x95c26480bf07ee 0x140c00485b90cfa)) (q (w 0x15b426580070d4e 0x5142a78b11079e 0x1a9c09585eb0bda 0x226412782fb1106) (w 0x19f464281bb01f2 0x1ee414485b90a06 0x1c0948009003a 0x2dcc2b840bf8286)))) (q (q (q (w 0xca0a2c54d0cb6 0xce13d8277088e 0xfdc0ac805b0521 0x15bc58884cd123a) (w 0x2e2c0a280330a9e 0xbec07c8899017e 0x1a9c64281bb049e 0x1ee4016885900fe)) (q (w 0x19f413f88830256 0x742dc82890a06 0x4a40a0886f0012 0x740028143000e) (w 0x41407082ac805b 0x4ac127802d0592 0x1acc58a885880b7 0x92c1c980c902ee))) (q (q (w 0x4ac02d85eb0492 0x4a400e8009005a 0xf3a02dc143000e 0x140c642818d01b2) (w 0xf9404540bf8b72 0x6841cf820281b3 0x38606c8369046a 0x17ac2b689cf10b2)) (q (w 0x2fc02d802d0256 0x50c3dc82890b72 0x24003801d0252 0xe4c047801881f3) (w 0x36418886b30d62 0xa5407c80c910b2 0x2fc20d841d1132 0x4ac144802d00b6)))))))) (q (q (q (q (q (q (w 0x50c3dc8009003a 0x117a00cc0070252 0x306c44580070ed6 0x19f400e88830352) (w 0x4a442c80090bda 0xb600c8143000e 0x6341e78261099d 0x16e410e856b0ada)) (q (w 0x4843dc85b901c2 0x17ac34f867d003a 0xb400c812b0012 0x50c003812910b2) (w 0x4b40fd81ec80b7 0x10205fc3c30256 0x6a405f854f1966 0x13fc27a8899113e))) (q (q (w 0x2164085802d00b6 0x4a43dc85b904fe 0x7434f80190292 0x50c00480070cfa) (w 0x2a8c089892a8033 0x1ee42f680190436 0x2400e81290286 0x1e00389ad000e)) (q (w 0x1a004c1890601 0xaec59540198ace 0x173c003401d858a 0x1062138006805b) (w 0x1a02dc677000d 0x173400340bf8486 0x2e605c80068193 0x1a06cc497000d)))) (q (q (q (w 0x158400340e18abe 0x44e2c0800681f3 0x1a094c57f000d 0x15dc003412b8af2) (w 0x5062fe8006825b 0x1a0a1c42b000d 0x8e400341458b96 0x52e1268006828f)) (q (w 0x1a0a6c245000d 0x15f4003414f8466 0x5562fb800682a7 0x1a0acc0191289) (w 0x64232416987de 0x61e523800682d7 0x1a0c4cc47000d 0x2cdc003418d8662))) (q (q (w 0x6660d780068323 0x1a0cec231000d 0x33dc00341a1851a 0x6a619d80068347) (w 0x1a044c089000d 0x641b241af84be 0x70e1008006837b 0x1a0e3c5f5000d)) (q (w 0x2b0400341cf859e 0x5600a800683b3 0x1a0efc4e7000d 0x166c00341d783ae) (w 0x146028800683db 0x1a0f7c4f3000d 0x43400341f38e26 0x7de2198006821b))))) (q (q (q (q (w 0x1a0fdc265000d 0x64295400b8016 0x66e0cd80068033 0x1a0bec17d000d) (w 0x35400341ff871e 0x80611b800681ab 0x1a0e5c1cb000d 0x3bc003420b86d6)) (q (w 0x83e171800681df 0x1a108c23f000d 0x3dc00342178476 0x46e08d800681ef) (w 0x1a079c0f3000d 0x74c00340a38146 0x6960d2800683a7 0x1a10cc417000d))) (q (q (w 0xf7c48140078f4e 0x8762de8be08437 0x9aa10fc21103dd 0x215a110c16917f6) (w 0x1082111c8550792 0x2fc0f742278092 0x22423b41ef80b6 0x8c6112805305be)) (q (w 0x2c9a0b6c16d0371 0x14c05284370452 0x16602c82d100a2 0x4da114c92304e5) (w 0x56c3b080fd012e 0x292428e83f9087a 0x12dc09188430122 0x1204152409189ea)))) (q (q (q (w 0x1dc14a84670456 0xc11782110172 0x25e1bd88590102 0x4bc03480b9043d) (w 0x10a41cb87b906a6 0x5741af803e80d3 0x25c37e80690242 0xfcc0ae81ea807f)) (q (w 0x21bc3dc803f1106 0xfe11480970dfa 0x1a6562879d025d 0x117204bc03f0461) (w 0x215c03a865f03ee 0x215400187e701ca 0x1d602888590102 0x54422082190555))) (q (q (w 0x1fda07ec2d100a2 0xa7c1bd8c4100b2 0x3f455a8075072e 0xe5c1a98069035a) (w 0x4202cc08d00ea 0x9fc56287ed0f3a 0x16404681e5072e 0x4601f809700ea)) (q (w 0x4c5fd82ed0415 0xfe0b0816302de 0x1ee402cc353025d 0x20437e807590de) (w 0x2360088055039e 0x115a04bc3d110b1 0xb440288053034e 0x69c0be83fc81fb)))))) (q (q (q (q (q (w 0x3f432c805100a6 0xdec008808d01fb 0xe6c05c86408023 0x582046c1d1052a) (w 0x441de412f8012 0x1a20adc179026f 0x1bf421a406987be 0x440ad81638906)) (q (w 0xc1c039836082b7 0x2ca0b7c1d10142 0x5402880a50136 0x189c362812a8137) (w 0x125424c88b705ce 0x7440b784430136 0x4dc1118051002a 0x256a04dc15b0022))) (q (q (w 0x34a052c41f0202 0x1082059c3531206 0x26c0b880b30f62 0x26e00881630022) (w 0x2ce00a823101f9 0x14c0d380b90329 0x40600a80fc81a7 0x3b422881030f79)) (q (w 0x4840728857035a 0x2cc42c8081012e 0x2ca076c09b10aa 0x34c08040b38136) (w 0xc010818081a7 0x6040908101086a 0x2cc06984350006 0x46008809b01da)))) (q (q (q (w 0xfea04dc0b90441 0x3f414a80890016 0x1440298015034e 0x2ce49181ee80a7) (w 0x42069c6fd10dd 0x2443f140b38166 0x19f43d289431062 0x112412884030d3e)) (q (w 0x1112048c0510342 0xda4048819d070e 0xf2441240918142 0x24c00940918122) (w 0x68406a8495036e 0x2840a4800506d2 0x16c02881d303a2 0x3d44ad87f681db))) (q (q (w 0xecc0d0838b04a2 0x1440a9841b06d2 0x284076800500b6 0x7f41eb40ed8766) (w 0xa5400584950932 0x5cc009400b83a2 0x144096877517f6 0x29c0db809281fb)) (q (w 0xe1c00580fd0282 0x52c0a380a100b6 0xecc07680a1000a 0x1112048c1d70122) (w 0x5404840ed820e 0x3f637e88268123 0xda437e83c91105 0xefc085805b0716))))) (q (q (q (q (w 0x40600880b30122 0x4b637e80ed1019 0x48437e83c91106 0x4040a3814b077e) (w 0x4605980110122 0x4600889b701a5 0x2461b68107041d 0x14a059c02907c9)) (q (w 0xdbc0cb40118022 0x50c10b811281a7 0x5cc1638b2a8203 0xb9c02081430e36) (w 0x8940f681130cb2 0x2caa005c00b01a6 0xdbc00585e50282 0x1dec269400b81a6))) (q (q (w 0x1cdc023804b013a 0x26b42f884210632 0x6c2023c69f0cfa 0x11c27881d1052a) (w 0x284214800b025e 0x14410400b844a 0x2841d5800b0097 0x41e5698824813b)) (q (w 0x27409bc0050fc6 0x28400883ab0016 0xec0b981148017 0x24053801304d6) (w 0x7fc17a8b2b011e 0x11e2004c0d30142 0x181c02e86c10612 0x14405680af086e)))) (q (q (w 0x55c00a8b5504a6 0x82412987810232 0x1a7c2de80610012 0x1eb43f3882110ba) (w 0xdbc214867d04f6 0x4ba004c3ab0516 0x240508429008e 0x2d5423c40098516)) (q (w 0x19f467180b50186 0x2841d5804a8077 0x11c092404b8012 0x24025828b026e) (w 0x2600880a10016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,60480052191273),(1,532505),(2,102265320046633),(3,15234908292),(4,869293694330593382),(7,1153058959533990014),(8,1491046),(9,10738679948),(10,1908838),(12,7449976876),(13,1130515670078832712),(14,1130515668736655412),(16,110511657263230),(17,106115422920830),(18,463903200232415267),(19,140754267332734),(20,815240603197677633),(21,105564391800872),(22,15638012073),(23,574464631271698236443916009613),(24,140752387956862),(25,1017924028986679398),(26,13423403111),(27,12953042988),(29,22472628434450447136212247504315484227278104371206),(30,572024226845220889),(31,495232539231939222807163346988),(32,13758963909),(33,1076488965278654567),(34,57177356402695),(36,12214247431),(38,140753931329662),(39,14362927207),(40,1859686),(41,1032294),(42,1581225),(43,3800277001905436303366),(44,30240126902278),(45,2007221),(49,56628808704041),(50,140752388202656),(51,17181450284),(52,869294793841614893),(54,7969961822626344280190),(56,842270996517863468),(57,122609976484000),(58,864791188308664365),(60,28713980702916877089955861),(61,5906014213),(62,6899884008423616921644),(63,864790644257194028),(64,864791196093284397),(65,106113140162600),(66,140752388227217),(67,584364222318759058223760064556),(68,140753461944521),(69,58035339153456878255079468),(70,127556839284780),(72,12147908652),(73,918813498284212269),(74,6913024044),(75,105565197107252),(77,1044945076525236268),(79,15772115107),(80,1581217),(81,12148039828),(82,47833655189509),(84,360328107062009881),(85,1004386288243752984),(86,9076843043636752203878),(87,9076870068534930358374),(88,58035191660578977744732183),(89,864790645130330261),(91,11678236816),(92,1941548),(93,604171263131792586657776541740),(94,171520758116787425317332887002969255690246),(95,12148088997),(96,869287097327337512),(98,3837319124235667644433),(99,9445732883615500714137),(100,1908905),(101,1153043564760137880),(103,1153035864554856574),(104,7084360465156395139117),(105,14698373303),(106,1098988822144786534),(107,1153056760510505086),(108,127558516908076),(110,12953493558),(111,279255616047128582),(112,1925347),(113,1153056759436763262),(114,4362559543),(116,5192608855091876609677809118920726),(117,140751918293118),(118,102816485212307),(119,12148056108),(120,619044376476645174438402392167),(121,140753059291312),(123,824256600089059372),(124,1859747),(125,106113140170796),(126,105564391596072),(128,1062977068898230316),(129,10268876947),(130,102816082649132),(131,837761893224742937),(132,10268876933),(133,12147957909),(134,99517748945029),(135,1098977826827182124),(136,1004359347591594057),(137,129757942939812),(139,35737819275309),(141,8560081979954259320968),(142,12953321516),(143,9445858971761555947680),(144,1319065),(147,105557411668013),(148,1099008066618687652),(149,1099008067021586596),(150,58035339239026371492610175),(151,7121285473547430830124),(153,9076770979995400216723),(156,6715272440947533070380),(158,783718705347706983),(160,1941709),(162,1908937),(166,11342749829),(167,11342749859),(168,14967038078),(169,1099005867595432100),(170,1941739),(172,128106594992180),(174,105565196386349),(175,70124191552762045392953493),(176,792721499642830892),(177,864790095776964710),(180,127556503502892),(181,7315734572),(182,999887088878010515),(183,14429986969),(184,1581100),(185,12550627475),(186,9445719368420316938392),(187,14698373275),(188,13490462873),(189,70729687520766035332595859),(191,14698373267),(192,83566440849432),(193,117660630319190),(194,109964048924744),(195,134155586871497),(196,135805525622948),(197,1053962173263970393),(198,90170557825068),(199,87971266199692),(200,7084364973703490060352),(201,137451504287891),(203,14698373298),(204,129757942816931),(205,130854166012006),(206,99516876472360),(208,8560307173680328622244),(209,7084364968207005712532),(210,60755606796077179257487401),(211,2105470),(212,13154721836),(215,140751448383532),(217,463924643527991334),(222,4501537035922677743660),(223,4949356131385674711609538165080089),(225,1022414983424852013),(226,1153041915560198345),(227,15906586757),(228,1319071),(229,140753327694000),(230,11678261401),(232,2105537),(234,468410098931572777),(236,801734203301724323),(237,584362711161498060632718368812),(238,1712333),(239,118210990227558),(240,12953329817),(241,9445804952206936621100),(244,75566645439072129009442860),(248,8781713156154645291153),(249,108863933456486),(250,14967070846),(252,100067035111527),(253,134156190654633),(254,128654740119717),(256,11074297900),(257,6899884015571516547116),(260,36876074749801035976720409),(262,158471136067122093701191680006),(263,99517748903980),(264,11342749740),(267,11074052140),(269,869294787197771817),(270,3246955758233149841433),(273,837769598329675828),(274,15638012006),(275,12214247469),(277,11879653420),(278,1153052359041409150),(295,1425569),(300,837761894030172200),(305,14967070879),(308,8338770590665645785251),(309,1062946280089681964),(311,14966579326),(312,100616656707686),(313,129755862540457),(314,900820541056557159),(317,16577388646),(320,1062946280492531756),(321,490951190168395849),(322,9445795942809598558252),(324,105563317854232),(325,13423018073),(329,69827176546398),(330,1712329),(331,31132533327434184111890455),(333,4501271295502485340164),(335,16845856894),(344,16577388670),(345,8707655929794820931628),(346,986391133604274221),(347,16577650814),(348,7084346957107299483693),(349,16846250110),(350,102815814148140),(351,106114751733804),(354,16846119038),(358,1712273),(362,11879456812),(363,14564270233),(364,14027366532),(367,17248559230),(375,3342442),(380,11879563308),(383,131403116462125),(385,16040943742),(386,16040452222),(387,14564384921),(390,128654337433645),(391,140750978547865),(393,131403519107230),(396,3219562),(403,140753462083710),(405,3244155),(407,1153058960070918270),(410,106114751733918),(414,140751985574048),(415,6899870506421901688876),(421,11879653534),(428,70125113921492577663877265),(445,15637749862),(450,140752388227232),(452,3186794),(457,1053962173263904920),(459,105565331324982),(460,58280492318750),(461,12953460780),(464,122060287901856),(484,8523309111),(491,12550750362),(494,864780199165861952),(497,8228112617279060516928),(499,391843407506751513),(506,9445597744837132230720),(514,1126030763625996414),(517,56631157776457),(521,108312768168068),(522,140753462026366),(524,124805442584708),(528,3557138438),(530,3317866),(532,10201587777),(534,3800358068347996520473),(536,112163609419908),(552,87971198967852),(556,117660629778457),(557,531478637602889778),(561,3800358072196287201305),(563,110514207531161),(566,14462819345579271913478),(568,112710814679172),(569,968382782207369342),(572,2361390425161636904966),(573,120407396073604),(574,129203489095812),(578,58280492318743),(581,1126002723126624400),(584,17181450398),(586,140750441898139),(588,17181450416),(590,131400095686697),(605,69276346867742),(613,477400253406953476),(623,477410699841159172),(629,3837215527698396643352),(637,36876259154195775865536516),(670,3557105699),(671,48383075459097),(689,109962437927015),(705,12214337590),(706,77379222385612800043704393),(754,130307900006578),(779,140750441676958),(782,549471593689333786),(835,4685936913316762279977),(891,75566940366272335426273383),(894,1040449),(903,102266796204086),(909,137451504328874),(926,25993897523213369436422148),(931,12953460894),(939,89070240825351),(951,3837138964855463813125),(965,756693807639068712),(981,1648386740300103743),(990,810737003167514676),(1030,864780198695960640),(1115,16577421466),(1153,29140413947945),(1154,884795),(1158,1841990940500213764),(1162,3691421716),(1163,9076798003793328914582),(1164,3959857188),(1166,1787947744971767812),(1169,1941631),(1172,3959857172),(1174,77379443674465396205240374),(1187,837758600931737658),(1194,3557105669),(1198,1053962173263970376),(1234,4685936917165052977193),(1238,1040492),(1243,12953501750),(1255,3557064729),(1263,328785314464317460),(1275,328785314934104084),(1285,35737148137504),(1314,968374536876777616),(1316,531473140380385302),(1319,463918595274367001),(1320,463904850170945558),(1322,30240126902313),(1337,140750441807905),(1385,3959857177),(1400,69826908110910),(1402,33249297426088779860983830),(1416,549504032302391315),(1421,35738289020969),(1425,1053962173935091798),(1428,1053962173263904832),(1429,1053962173263806516),(1432,1107988324952621206),(1441,29140078370836),(1445,1053962173263708200),(1453,3062402729309374701572),(1524,876589),(1533,13423386765),(1546,328785314866995220),(1563,864791745782644800),(1568,3691421721),(1573,57177826205703),(1594,129205167079599),(1605,38387195193896963911598121),(1619,434195),(1638,9999671349),(1643,396339309344661509),(1668,531481937547378695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480832 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10dc22c80b11491 0x140c13881f303be 0x19f4494888306de 0x10a442c828901fe) (w 0x694413400b8022 0xcfa005c4290016 0x7241278313005e 0x66c1bd803f0422)) (q (w 0x220c00583c104e2 0x1ee407f84211252 0x4400488590512 0x42004c0530852) (w 0xebc0b18009075a 0x1f2004c0110012 0x24029400b86de 0x140cc812c8013))) (q (q (w 0x35411289ad0bd6 0x144019824f00b6 0xbe1d283a701fa 0xc240a982050075) (w 0x181c10e8af10836 0x94c05680af086e 0x14400a80d90412 0x19f41b3805b04f6)) (q (w 0xbc0c285bd0d3e 0x1ee428183a701fa 0x4421483a50512 0x4400483a90012) (w 0xc74106400980a6 0xa7c07880088023 0x19a432c8186802b 0xd6418683d8805f)))) (q (q (q (w 0x9a41ba848b068e 0x1acc23f802d01f2 0xc341eb403382ee 0x11ec19a806f054a) (w 0x11fc0168033056a 0x11ea019c17702fe 0x5fc019814f029a 0xfe17f81f08067)) (q (w 0x1eb43f380571041 0x122a023c00910aa 0x31d42f2871b007e 0xfe1b7809f0d62) (w 0x66408981010825 0x12e07780b9028a 0x19c407c810f0831 0x1082028c09100b6))) (q (q (w 0x17641080538f4a 0x2084030c02d0119 0x7d4019822280df 0x5540a083851656) (w 0x284139829503a2 0x20841d5882100de 0x1a403083bc8067 0x1a60a2808c80c3)) (q (w 0x18403483ab00a5 0x4bc00240338066 0xbc59540618806 0x34c1b7803f023e) (w 0x5640e88047000a 0xcc034827f0142 0x11e14f811e807f 0xfc10989cf0301))))) (q (q (q (q (w 0x1232019c03300d2 0xbc5a5403f8082 0xda408f86b30d62 0x1060e883b10142) (w 0xe140e8826f0c2d 0x74402088250792 0x26dc05083b1052a 0x71c0494041874a)) (q (w 0xe140da82630026 0x18dc31f8747069a 0x160c00086070112 0x100c14a81d1028a) (w 0x10403480090142 0x4e0bc8033074a 0x24158829f0ded 0x844064809a8067))) (q (q (w 0x208400982bf0083 0x1be02a882080d3 0xa4c36081ab0731 0x2fa42f586390c0e) (w 0x2433f869f135a 0x14c1a480c903a2 0x2152037c17100de 0x4c42e87e7149e)) (q (w 0x1741d582270012 0x1a202ec17100de 0x164060406981f6 0x20c03483b70f4a) (w 0x4fc248405980ba 0x1a6c0e8836f0746 0x174050800480bb 0x824129825d10aa)))) (q (q (q (w 0x217443187e702e2 0x1642d9869f0026 0x114210405d8012 0x1740b880458426) (w 0x17600480590b66 0xcf2030c0a100c1 0x12840e880a10a1e 0x217421c87e70152)) (q (w 0x4c02e84d100b2 0x18402c405d8012 0x16cc02e804500ba 0x47202ec00900b2) (w 0x19440d9406183c2 0x9740b788631916 0x24009885d10aa 0x17c14c4069875a))) (q (q (w 0x2412e846d064a 0x184022806880bf 0x17402c80090b66 0x7416f8026808b) (w 0x745278862803b 0xeac42a801310ba 0xd2407980091042 0xb7c41087e70192)) (q (w 0x31044114059808a 0x17602c80550fc6 0xb7c0a880e3020d 0x41c158801480c3) (w 0x1743f182b100c2 0x56022805900aa 0xb7c0a880650039 0x143c2c2401d8142)))))) (q (q (q (q (q (w 0x218c21c80a90942 0x11416f80a1003a 0x243f3801310ba 0x11c002401d802a) (w 0xb7c033890306a2 0x7402280150142 0x7613f8082802b 0x6cc3278111064d)) (q (w 0x105443140478012 0x208412e849d008e 0x4c42e82df003a 0x7a200ec00910aa) (w 0x6e00d895d01c2 0x2c8c07082bb03d1 0x77405b801b008e 0x9bc05c81e3059a))) (q (q (w 0x181c19381f502a2 0x6e004825d0002 0x1661838473018d 0x146c0a8840b1061) (w 0x37a02ec009064e 0x13e457a8595072a 0x186004867f0872 0x184418815100b1)) (q (w 0x1e9402e8607060a 0x9bc33380e280bb 0xa7c24c8747023e 0x174412406185be) (w 0x242b180351056 0x29540f082df00c2 0x741db80370026 0x17410d882280bb)))) (q (q (q (w 0x11400e83b7006e 0x5600a83ad002a 0x7600980551055 0x7f40d086350709) (w 0x47c1eb86690d62 0x1cc1b48499092a 0x293c1e48831104a 0x4c1d881d10fc6)) (q (w 0x740508015136e 0xde00a83b30012 0x243e080570fe1 0x26943438484808b) (w 0x8243ce805f14a2 0x16cc34f8319008a 0x4304825d0026 0x100c2c181710012))) (q (q (w 0xecc00a4037806e 0x19a40134037806e 0x16c0098bfb0252 0x3a2022c2df002a) (w 0x16c433f84390246 0x114135405d8012 0x4aa022c0b90736 0xc9c334862b0c4e)) (q (w 0x16c24c8151004e 0x1d1a013c2df002a 0x12fc24c84ef0276 0x54415b8027033a) (w 0x1543f1805d1062 0xd416f828b003a 0x2401b80150026 0x9e15b80d6803b))))) (q (q (q (q (w 0x5202ac7eb0fee 0x105445e40238046 0x8c443835b07ce 0x4303825d0fe2) (w 0x8e004801305be 0x16c1b48a73037d 0x11202ec31b002a 0x1743da888d00ae)) (q (w 0x974231842d040a 0x181c02a800905be 0xdc14582df0002 0x2aa022c0090026) (w 0xe7400d8327052e 0x8c023804506b6 0x412e860705be 0x19fc01b8013003a))) (q (q (w 0x37400a40138012 0x4e00a83b30026 0x4ac0c48669065d 0x541d28012803b) (w 0xa04082824e8027 0x2e4108822b02c2 0x3fc49488830782 0x25c14487b90842)) (q (w 0x36200ac0130852 0xda40cb402380a2 0xe9c437803d1106 0x2cc1c540378026) (w 0x504441819906d2 0xdc43783930792 0x10a434f8289074e 0x32402d81fb017e)))) (q (q (q (w 0x83a01bc013002a 0x4c1df836700fe 0xbc0e183d8807b 0x1ac41ea402f830e) (w 0x5fc0b9802f1652 0xbe009836700b6 0x2fa426581bb19ad 0x220c0128045800a)) (q (w 0x140c0c880db005e 0xf402b839706ce 0xdc01587b90512 0x4c00480150852) (w 0x2cc4918198804b 0x4c00a8145004a 0x5cc45b803a804b 0x11400983670f72))) (q (q (w 0x68c0c8820501b6 0x1ee402b839706ce 0x82412b825b0a06 0xf42d98025030a) (w 0x10a4144869f002a 0x2400980370056 0x1954073873c805f 0x3145ad84390b16)) (q (w 0x277c00884790ede 0xbc07a89f7182a 0x614104825b04ae 0x1a7c2818685004a) (w 0x5401e80570b66 0xdc01587b90512 0x4600980090852 0x8c20d853f10b1))))))) (q (q (q (q (q (q (w 0x1fb428180c90352 0x9bc17c40158026 0x51414a81cb050a 0x32a011c1a70172) (w 0x27dc1f181bb01d6 0x24a44418023030a 0xf40d3885901fe 0x443f68015104e)) (q (w 0x33a00ac0130012 0x69c19b834b049e 0x71412780ca804b 0x5541c9830503ea) (w 0x9432080f30c7e 0x4c00881a7052a 0x2454569892c804b 0x3fc012818507c6))) (q (q (w 0x440d387ed10b2 0x72015c0090026 0x7605f805b0022 0xc14312824f02e9) (w 0x60a017c011034e 0x1014007886f149e 0x5041c982c5005e 0x940c283e3003a)) (q (w 0x324015805b03f6 0x2400881a70fda 0x7d4042400f8026 0x7401f8b28803b) (w 0xc0c18282b9019a 0x5140d381cb0c6e 0x93a00ec013052a 0x7d42028385060a)))) (q (q (q (w 0x5040aa8393058a 0x440d38295003a 0xaec202401d8026 0x245c1c9402b8606) (w 0x32c16681dd148a 0xc4127802b070a 0x740c2803507c6 0x209c02b886f0562)) (q (w 0x1fb400a87b9001e 0x240098011034e 0x560088022801f 0x541e0822b0081) (w 0x3c00180970302 0x3941cb40158026 0x3bc05d87eb074e 0xc00a801100b6))) (q (q (w 0x93a00ec013001e 0xa4002836701ee 0x740d187e3077e 0x16c00880ef0176) (w 0x4c0078003002a 0x960168024803b 0xe2c0d080f90051 0xe5c07287eb06d2)) (q (w 0x16c0648025074e 0x5405f800f0006 0xf0c00240158026 0x2640008400800b) (w 0x1c7400881c10f56 0x10943ca87550712 0x1458d819f17d2 0x1f8c00e8a0b0376))))) (q (q (q (q (w 0x240078003002a 0x2082002c1490007 0x3e009800301a2 0xa008c2591045) (w 0x16cc0ea4015876a 0x10e40de401d8012 0x11a012c00910f2 0xa6004825d093a)) (q (w 0x412e81170179 0x16cc203819f1896 0xa92000c0090646 0x844035803903b6) (w 0x10a016c0030012 0x2fec21882b308ea 0x138c1d0402f8012 0x46c02781cd02ca))) (q (q (w 0xbc03b82d708ce 0xb640d7863b034e 0x8ac0d4802d0826 0xc05c80c90422) (w 0x484045402d8012 0x209c43780631106 0xbe00480030026 0xde05c81450201)) (q (w 0xa442b802710c5 0x12740d3885d01ca 0x6e0d3801a804f 0x18da014c0130771) (w 0x127400d8295028a 0xa200dc1a70172 0xebc0014029805a 0xc0908450805b)))) (q (q (q (w 0x59c30e88828073 0x94c28d81b90406 0x164435f85db026a 0x25400c816b05f2) (w 0x19fc34f89ad02c2 0x2400180130402 0x10e403c8a488077 0x164494889f0816)) (q (w 0x226403e83e31106 0x69c1fa830f006a 0x79c07b81cd0076 0x16cc01c880d186e) (w 0xe3433f8859104e 0x240028029005a 0xa6a01cc0030026 0x21c48e89470656))) (q (q (w 0x62c17c807b0a7a 0x5a40948145009a 0x11ec003838d0172 0x104c23e84710eae) (w 0x329c0d3802d0f16 0x251c1a8807c800f 0x1c102891906fa 0xe401487bd0dfa)) (q (w 0xb5403840078006 0xe3405c836f010e 0xc183806c807b 0x10635181bc807f) (w 0x10e004867f10ae 0x464018813d1662 0x102c21c8a490a36 0x19fc42e84ff10c6)))))) (q (q (q (q (q (w 0xfc15881a704ea 0x1160018009006a 0x10e400580411049 0x9d433f882b1062) (w 0xc0048035007e 0x12dc1aa845a8017 0x2433f88bd110e 0x13ec141888c8083)) (q (w 0x2474177832b0d6e 0x10429e8047921a 0x329c04a803d1a12 0xc00482750cfe) (w 0xfc022800b009b 0x85c01b80350dfa 0xa40168007003e 0x1642003c0090072))) (q (q (w 0x7643038253012a 0xdc410082bd045a 0x10e442e401f8012 0x10dc01f88630046) (w 0x20842d9801f0086 0x2437e81a70cfe 0x10e4aa804c803f 0x8c01a800b007e)) (q (w 0x1c10086fd003e 0x24014802d0072 0x7600e8052800f 0x1c014c2270101) (w 0x4c09340398026 0x4c0ae8006809b 0x860108002809f 0x217401f840b10c5)))) (q (q (q (w 0x67c25d8021006a 0x10340dd8b1b17d2 0x2437e800f0646 0x13c007c02d003a) (w 0xa02003c0070072 0x844115815f03f2 0x7600180090172 0x21644378ccd000d)) (q (w 0x333442c40218026 0x8201cc01310de 0xf72027c003075e 0xc00981210076) (w 0xdbc1c18205007a 0x4c07a89291106 0x209c5a180090b66 0x3d442c8021009e))) (q (q (w 0x72010c013000e 0x1bf400d401d8192 0x7401088551042 0x42409c401d800e) (w 0x3d448a837f06aa 0xa4003801d0006 0x1bf4022401d8026 0x8400f87bd006e)) (q (w 0x209200fc01d005a 0xe0c102803d0086 0x1bf4016837f06aa 0x1bf40118035007e) (w 0x8400380f5003e 0x740078009003a 0x4840b040078042 0x2da00ec0030456))))) (q (q (q (q (w 0x7e16681dd02f6 0x4c42c80750039 0xe4017401d805a 0x295400e8007002e) (w 0x74413885910de 0x146c0b6401d8026 0x640b086bf05f2 0x19fc34f89ad0242)) (q (w 0xe1200cc0090006 0xf740158031003e 0x8c44c83e30242 0x4c400b8019034e) (w 0x24009800306e6 0x1c42c801d009a 0xb640d740198026 0x9c410401d8352))) (q (q (w 0xa7c0c9401f90aa 0x86411825906ee 0xc18382b70265 0x14f435084de804f) (w 0x21cc43c8025014a 0x158c33f80210036 0x69c00e801f0092 0x8c01a8027001a)) (q (w 0x2400380190dfa 0x11a00dc0130052 0x10427f853d00f6 0x40c684800b0066) (w 0x4c406d867f012a 0x9d400681a7003a 0x240118035007e 0x8c00e80450006)))) (q (q (q (w 0x5c00686fd034e 0x3c00d8019000e 0x22003c0190036 0xea4001400b8b66) (w 0x3e0098826801b 0x2200bc0131105 0x158c00440198cfe 0x4e00981908037)) (q (w 0x2200ec10d0005 0x484001400980c6 0x860858002803f 0xa002c00509d5) (w 0x11440014023861e 0x2fec209818d0392 0x28c05c804b0252 0x8402d80510122))) (q (q (w 0x1a001c00701de 0x3b40094015802a 0x7c003802106d2 0x4c00480168027) (w 0x2400685828013 0x260038015001e 0x3e00f80230035 0xda400e80ed0f15)) (q (w 0x7c00380210146 0x5e19180048027 0x1bf40d3800f0026 0x81400480150006) (w 0xda4010805b0716 0x54008400f800e 0x4a45fd818e8023 0xf2c2a6802302ce)))))))) (q (q (w 0x17ac1698b1106c6 0x21b438789050996 0x81c10a8be90002 0xc8c50580051896) (w 0x16c00c80110016 0x69c00f80070042 0x24001800f0dfa 0x4400580168003)) (q (w 0x3c0048001040a 0x3800d0006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  intro h28 h30 h33 h42 h46 h56 h58 h60 h62 h64 h92 h94 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3960 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z856 65),Z1579,(R u120 Z2795 120)⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z4049,(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,Z971,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u42 Z460 42),(R u7 Z1137 7),(R u42 Z2238 42),Z3384⟩,⟨(R Z647 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2593,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3981,(R u1 Z37 1),(R u1 Z37 1)⟩,Z882,Z1728,Z2858⟩,⟨⟨(R u7 Z316 7),(R Z4072 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1006,Z2011,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z499,Z1187,(R (R Z2406 u45 45) u48 48),Z3472⟩,⟨(R u7 Z714 7),(R u92 Z1369 92),Z2643,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z87,Z4002,Z87,Z87⟩,Z904,Z1799,(R u120 Z2911 120)⟩,⟨⟨(R u7 Z341 7),Z4108,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1058,(R u121 Z2109 121),(R (R Z3233 u64 64) u191 191)⟩,⟨Z540,Z1222,(R Z2482 u110 110),Z3546⟩,⟨(R (R Z780 u14 14) u48 48),(R (R u92 Z1446 92) u124 124),Z2676,Z3915⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,Z935,Z1865,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z395 1),Z4146,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1105,(R Z2195 u171 171),Z3317⟩,⟨(R u92 Z589 92),(R u57 Z1253 57),(R u121 Z2523 121),Z3644⟩,⟨Z803,Z1556,(R u37 Z2719 37),(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3964 u14 14),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z866,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2817⟩,⟨⟨Z288,Z4054,Z288,Z288⟩,Z977,(R u101 Z1938 101),(R u57 Z3012 57)⟩,⟨Z477,(R u7 Z1146 7),Z2256,Z3390⟩,⟨Z683,(R u92 Z1330 92),Z2607,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,Z887,Z1751,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z321 71),Z4080,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u120 Z2051 120),(R u57 Z3123 57)⟩,⟨Z514,Z1199,Z2414,Z3495⟩,⟨(R u7 Z723 7),(R u92 Z1423 92),Z2647,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z908,Z1818,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z361 71),Z4117,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1072 u69 69),(R u42 Z2126 42),Z3251⟩,⟨Z546,(R u120 Z1226 120),Z2486,Z3555⟩,⟨Z788,(R (R Z1471 u30 30) u157 157),Z2683,Z3919⟩⟩,⟨⟨⟨Z180,Z4029,Z180,Z180⟩,Z944,Z1870,(R u121 Z2939 121)⟩,⟨⟨(R Z410 u137 137),Z4153,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1112,Z2219,Z3321⟩,⟨(R (R (R Z621 u5 5) u14 14) u45 45),(R u121 Z1268 121),Z2547,Z3661⟩,⟨(R u1 Z814 1),Z1560,Z2748,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3969 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z873,(R (R Z1656 u94 94) u95 95),(R u120 Z2833 120)⟩,⟨⟨(R Z295 u69 69),Z4059,(R Z295 u69 69),(R Z295 u69 69)⟩,Z989,(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121)⟩,⟨(R Z488 u106 106),(R u71 Z1161 71),(R (R Z2275 u106 106) u124 124),Z3430⟩,⟨(R (R Z701 u94 94) u110 110),Z1353,(R Z2616 u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3991,(R u65 Z63 65),(R u65 Z63 65)⟩,Z892,(R Z1760 u106 106),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z330 71),(R Z4090 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),(R u120 Z2056 120),(R u121 Z3149 121)⟩,⟨Z522,Z1210,Z2421,Z3501⟩,⟨(R u71 Z740 71),(R u92 Z1431 92),(R u60 Z2655 60),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4012,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z914,(R Z1842 u164 164),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),Z4121,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1080,Z2170,(R Z3261 u95 95)⟩,⟨Z557,Z1235,(R u57 Z2493 57),Z3609⟩,⟨Z795,(R (R Z1494 u94 94) u95 95),(R u120 Z2692 120),(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z184,Z4037,Z184,Z184⟩,Z952,(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨(R u65 Z424 65),(R Z1124 u94 94),Z2223,Z3325⟩,⟨Z629,(R u121 Z1276 121),(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R u1 Z823 1),Z1565,(R u62 Z2762 62),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3974 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z878,(R u101 (R u65 Z1704 65) 101),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z305 7),Z4067,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u121 Z3040 121)⟩,⟨Z493,(R u71 Z1174 71),(R Z2325 u110 110),Z3446⟩,⟨Z705,(R (R Z1363 u28 28) u155 155),Z2630,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,Z899,Z1773,(R u120 Z2907 120)⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,Z1051,(R u57 (R u42 Z2074 42) 57),Z3211⟩,⟨Z529,(R u120 Z1217 120),Z2434,Z3522⟩,⟨(R Z754 u95 95),(R (R u92 Z1442 92) u124 124),(R u60 Z2662 60),Z3909⟩⟩,⟨⟨⟨Z157,Z4019,Z157,Z157⟩,Z922,Z1846,(R u121 Z2931 121)⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R (R Z1098 u30 30) u150 150),Z2188,(R u120 Z3299 120)⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1245 57),(R u57 Z2506 57),Z3632⟩,⟨Z799,(R Z1498 u94 94),(R u37 Z2706 37),Z3929⟩⟩,⟨⟨⟨Z188,Z4042,Z188,Z188⟩,Z964,(R u101 Z1896 101),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨(R u42 Z444 42),(R Z1128 u94 94),(R u60 Z2231 60),Z3352⟩,⟨Z637,Z1288,Z2589,Z3691⟩,⟨(R Z833 u145 145),Z1571,(R u120 Z2783 120),(R Z3953 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3961 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,Z859,Z1606,Z2798⟩,⟨⟨Z284,Z4050,Z284,Z284⟩,Z973,(R u101 Z1932 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z467,(R u7 Z1139 7),(R u60 (R u42 Z2239 42) 60),Z3385⟩,⟨(R Z651 u69 69),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2594,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,(R u42 Z1732 42),(R u120 Z2886 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4073,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1014 92),(R (R (R Z2035 u38 38) u48 48) u56 56),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z503,Z1193,Z2409,Z3475⟩,⟨(R u7 Z716 7),(R Z1393 u95 95),Z2644,(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z905,Z1813,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z342 7),Z4109,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1060,(R Z2112 u106 106),(R (R Z3234 u64 64) u191 191)⟩,⟨Z541,(R u120 Z1223 120),(R Z2483 u110 110),Z3548⟩,⟨(R (R Z782 u14 14) u48 48),Z1447,Z2677,Z3916⟩⟩,⟨⟨⟨Z162,Z4026,Z162,Z162⟩,Z938,Z1867,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z396 1),(R Z4147 u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1106,Z2214,Z3318⟩,⟨(R u92 Z592 92),(R u57 Z1254 57),(R u121 Z2525 121),Z3645⟩,⟨Z804,Z1557,(R u101 Z2734 101),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3965 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z868,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2824⟩,⟨⟨Z290,Z4055,Z290,Z290⟩,Z980,(R u101 Z1941 101),(R u57 Z3013 57)⟩,⟨Z478,(R u7 Z1148 7),Z2258,Z3424⟩,⟨Z689,(R Z1339 u94 94),Z2610,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3987,(R u1 Z44 1),(R u1 Z44 1)⟩,Z889,Z1754,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z322 71),Z4083,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1028,(R u120 Z2053 120),(R u121 Z3142 121)⟩,⟨Z515,(R Z1205 u56 56),Z2415,Z3496⟩,⟨(R u7 Z725 7),(R u92 Z1425 92),(R u60 Z2649 60),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4009,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z909,Z1822,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z362 71),(R Z4118 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1074 u69 69),(R u46 (R u42 Z2130 42) 46),Z3258⟩,⟨Z547,(R u120 Z1227 120),(R Z2487 u110 110),Z3560⟩,⟨Z790,(R (R Z1472 u30 30) u157 157),(R u120 Z2685 120),Z3920⟩⟩,⟨⟨⟨Z181,Z4033,Z181,Z181⟩,Z947,(R u37 Z1880 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z418 65),Z4157,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1114,Z2220,Z3322⟩,⟨(R (R (R Z623 u5 5) u14 14) u45 45),(R u121 Z1270 121),Z2548,Z3663⟩,⟨(R u1 Z817 1),Z1562,Z2753,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3970 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z875,(R u101 (R u65 Z1692 65) 101),(R u120 Z2834 120)⟩,⟨⟨(R Z296 u69 69),Z4060,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121)⟩,⟨(R Z489 u106 106),(R u71 Z1165 71),(R u101 Z2317 101),Z3441⟩,⟨(R (R Z702 u94 94) u110 110),Z1355,(R Z2618 u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3992 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z894,(R Z1762 u106 106),(R u120 Z2903 120)⟩,⟨⟨(R u71 Z331 71),Z4092,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1047 u5 5),(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨Z523,(R u120 Z1212 120),Z2424,Z3503⟩,⟨(R u71 Z742 71),(R u92 Z1432 92),(R u60 Z2656 60),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,(R Z1843 u164 164),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),Z4122,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1083,Z2175,(R Z3262 u95 95)⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1239 57),(R u57 Z2497 57),Z3610⟩,⟨Z796,(R (R Z1495 u94 94) u95 95),(R Z2697 u124 124),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z185,Z4038,Z185,Z185⟩,Z954,(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨Z436,Z1125,(R u42 Z2225 42),Z3327⟩,⟨Z631,(R u121 Z1277 121),(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨(R u1 Z825 1),Z1566,(R u62 Z2771 62),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3975 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z879,Z1712,Z2843⟩,⟨⟨(R u7 Z306 7),Z4068,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u121 Z3041 121)⟩,⟨Z494,Z1182,Z2382,Z3449⟩,⟨(R u7 Z707 7),(R (R Z1364 u28 28) u155 155),Z2639,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,(R Z1787 u33 33),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z336 7),Z4104,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1053,(R u57 Z2080 57),Z3226⟩,⟨Z532,Z1219,Z2467,Z3524⟩,⟨Z758,(R (R u92 Z1443 92) u124 124),Z2663,Z3910⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,Z924,Z1852,(R u121 Z2932 121)⟩,⟨⟨Z387,(R Z4140 u48 48),Z387,Z387⟩,(R (R Z1100 u30 30) u150 150),(R Z2191 u171 171),Z3300⟩,⟨(R u92 Z578 92),(R u57 Z1248 57),(R Z2511 u33 33),Z3635⟩,⟨Z800,(R Z1499 u95 95),(R u37 Z2710 37),Z3930⟩⟩,⟨⟨⟨Z189,(R Z4043 u48 48),Z189,Z189⟩,Z966,(R u101 Z1898 101),Z2999⟩,⟨(R u42 Z450 42),Z1129,Z2232,Z3372⟩,⟨Z638,Z1296,Z2590,Z3752⟩,⟨(R u65 Z840 65),Z1572,Z2786,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3962 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,Z864,Z1614,(R Z2804 u126 126)⟩,⟨⟨Z285,Z4052,Z285,Z285⟩,Z974,(R u101 Z1934 101),(R u57 Z3010 57)⟩,⟨Z469,(R u7 Z1143 7),(R u60 Z2243 60),Z3386⟩,⟨Z679,(R u92 Z1317 92),Z2601,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,Z884,(R (R Z1735 u33 33) u38 38),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z319 71),Z4074,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1019,(R u120 Z2049 120),(R u57 Z3116 57)⟩,⟨Z509,Z1194,Z2411,Z3488⟩,⟨(R u7 Z719 7),(R u92 Z1421 92),Z2645,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z906,Z1814,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z343 7),Z4113,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1064,(R u46 (R u42 Z2122 42) 46),(R (R Z3235 u64 64) u191 191)⟩,⟨Z543,(R u120 Z1224 120),(R Z2484 u110 110),Z3550⟩,⟨Z785,(R (R Z1469 u30 30) u157 157),(R u120 Z2679 120),Z3917⟩⟩,⟨⟨⟨Z164,(R Z4027 u48 48),Z164,Z164⟩,Z940,Z1868,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z398 1),(R Z4148 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1108,Z2217,Z3319⟩,⟨Z594,Z1256,(R u121 Z2529 121),Z3647⟩,⟨Z809,Z1558,(R u101 Z2736 101),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3967 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2829 u56 56)⟩,⟨⟨Z292,Z4057,Z292,Z292⟩,Z982,(R Z1957 u110 110),(R u57 Z3014 57)⟩,⟨Z480,(R u7 Z1149 7),Z2267,Z3425⟩,⟨(R Z699 u94 94),Z1341,Z2613,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,Z890,Z1757,(R u120 Z2895 120)⟩,⟨⟨(R u71 Z327 71),Z4084,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1032,(R u120 Z2054 120),(R u121 Z3143 121)⟩,⟨Z519,(R Z1206 u56 56),Z2418,Z3498⟩,⟨(R u71 Z733 71),(R u92 Z1426 92),Z2650,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z910,(R Z1839 u164 164),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z363 71),(R Z4119 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1075 u69 69),(R u46 (R u42 Z2135 42) 46),(R Z3259 u95 95)⟩,⟨Z548,(R u120 Z1228 120),Z2488,Z3606⟩,⟨Z791,(R Z1473 u157 157),(R u120 Z2686 120),Z3923⟩⟩,⟨⟨⟨Z182,Z4034,Z182,Z182⟩,Z948,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z421 65),Z4161,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1118,Z2221,Z3323⟩,⟨Z626,(R u121 Z1271 121),Z2560,Z3665⟩,⟨(R u1 Z819 1),Z1563,(R u62 Z2758 62),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3972 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,(R u101 (R u65 Z1698 65) 101),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z303 7),Z4064,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u121 Z3038 121)⟩,⟨(R Z490 u106 106),(R u71 Z1167 71),(R u101 Z2320 101),Z3443⟩,⟨(R (R Z703 u94 94) u110 110),Z1358,(R Z2619 u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3993,(R u65 Z66 65),(R u65 Z66 65)⟩,Z895,(R Z1763 u106 106),(R u120 Z2904 120)⟩,⟨⟨(R u71 Z332 71),Z4094,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1049 u5 5),Z2064,(R u62 (R u46 Z3166 46) 62)⟩,⟨Z525,Z1213,Z2427,Z3506⟩,⟨(R u71 Z746 71),(R u92 Z1434 92),Z2657,Z3907⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,Z919,(R Z1844 u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z369 71),Z4123,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1089,Z2183,(R Z3263 u95 95)⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 Z1242 57),(R u57 Z2499 57),Z3611⟩,⟨Z797,(R (R Z1496 u94 94) u95 95),Z2700,Z3927⟩⟩,⟨⟨⟨Z186,Z4039,Z186,Z186⟩,Z958,(R u101 Z1892 101),(R u121 Z2945 121)⟩,⟨Z440,(R Z1126 u94 94),(R u60 (R u42 Z2226 42) 60),Z3328⟩,⟨Z632,(R u121 Z1279 121),(R (R Z2567 u58 58) u178 178),Z3689⟩,⟨(R u1 Z827 1),Z1568,(R (R Z2776 u38 38) u56 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3979 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z880,(R u42 Z1726 42),Z2847⟩,⟨⟨(R u7 Z311 7),Z4069,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u92 Z1004 92),(R u101 (R u71 Z1999 71) 101),Z3105⟩,⟨Z496,Z1183,Z2401,Z3469⟩,⟨(R u7 Z710 7),(R (R Z1365 u28 28) u155 155),Z2641,Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,(R Z1788 u33 33),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1054,(R u121 Z2102 121),Z3231⟩,⟨Z535,Z1220,Z2478,Z3525⟩,⟨Z764,(R (R u92 Z1444 92) u124 124),(R u60 Z2667 60),Z3912⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,Z926,Z1858,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z389 1),Z4141,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1102 u30 30) u150 150),(R Z2193 u171 171),(R u120 Z3310 120)⟩,⟨(R u92 Z580 92),(R u57 Z1250 57),(R u121 Z2516 121),Z3639⟩,⟨Z801,Z1554,(R u37 Z2712 37),Z3937⟩⟩,⟨⟨⟨Z190,Z4044,Z190,Z190⟩,Z969,(R u101 Z1899 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u42 Z455 42),(R u7 Z1132 7),(R u60 Z2233 60),Z3380⟩,⟨Z641,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2591,Z3753⟩,⟨(R u65 Z843 65),Z1577,(R u120 Z2791 120),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3963 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,Z865,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2806⟩,⟨⟨Z287,Z4053,Z287,Z287⟩,Z976,(R u101 Z1937 101),(R u57 Z3011 57)⟩,⟨Z472,(R u7 Z1145 7),Z2254,Z3388⟩,⟨Z680,(R u92 Z1328 92),Z2606,Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3984,(R u1 Z41 1),(R u1 Z41 1)⟩,Z885,Z1750,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z320 71),Z4078,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,Z2050,(R u57 Z3118 57)⟩,⟨Z512,Z1196,Z2412,Z3491⟩,⟨(R u7 Z722 7),(R u92 Z1422 92),Z2646,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z907,Z1817,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z344 7),Z4116,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1067,(R u46 (R u42 Z2124 42) 46),(R (R Z3236 u64 64) u191 191)⟩,⟨Z545,Z1225,(R Z2485 u110 110),Z3551⟩,⟨Z787,(R (R Z1470 u30 30) u157 157),(R u120 Z2680 120),Z3918⟩⟩,⟨⟨⟨Z179,Z4028,Z179,Z179⟩,Z943,Z1869,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z401 1),(R Z4152 u48 48),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1109,Z2218,Z3320⟩,⟨Z599,(R u121 Z1265 121),Z2541,Z3651⟩,⟨Z811,Z1559,(R u101 Z2742 101),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3968 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,Z871,(R u92 Z1650 92),(R Z2830 u56 56)⟩,⟨⟨Z293,(R Z4058 u48 48),Z293,Z293⟩,Z983,Z1958,(R u57 Z3015 57)⟩,⟨Z483,(R u71 Z1158 71),(R (R Z2273 u106 106) u124 124),Z3427⟩,⟨(R Z700 u110 110),Z1352,(R Z2615 u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3989,(R u65 Z62 65),(R u65 Z62 65)⟩,Z891,(R Z1759 u106 106),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z328 71),Z4088,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1041,Z2055,(R u121 Z3144 121)⟩,⟨Z520,Z1209,Z2420,Z3500⟩,⟨(R u71 Z736 71),(R u92 Z1428 92),Z2651,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4011,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z913,(R Z1840 u164 164),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z364 71),Z4120,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1076,(R (R (R u42 Z2141 42) u58 58) u170 170),(R Z3260 u95 95)⟩,⟨Z551,Z1229,(R u57 Z2490 57),Z3608⟩,⟨Z794,Z1493,Z2689,Z3924⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,Z950,(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨(R u65 Z422 65),(R Z1123 u94 94),Z2222,Z3324⟩,⟨Z628,(R u121 Z1274 121),(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨(R u1 Z821 1),Z1564,Z2760,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3973 u14 14) u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z877,(R u101 (R u65 Z1703 65) 101),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z304 7),Z4066,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u121 Z3039 121)⟩,⟨(R Z492 u106 106),(R u71 Z1171 71),(R u101 Z2322 101),Z3445⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z1362 u28 28) u155 155),(R Z2620 u179 179),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3994,(R u65 Z67 65),(R u65 Z67 65)⟩,Z897,Z1765,(R u120 Z2906 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4102,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1050,(R u57 (R u42 Z2067 42) 57),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z526,(R u120 Z1215 120),Z2430,Z3517⟩,⟨(R u71 Z749 71),(R u92 Z1437 92),(R u60 Z2661 60),Z3908⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,Z921,Z1845,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1097 u30 30) u150 150),Z2185,(R u120 Z3298 120)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1244 57),(R u57 Z2503 57),Z3613⟩,⟨Z798,(R (R Z1497 u94 94) u95 95),(R u37 Z2703 37),Z3928⟩⟩,⟨⟨⟨Z187,Z4040,Z187,Z187⟩,Z961,(R u101 Z1895 101),(R u121 Z2981 121)⟩,⟨Z443,(R Z1127 u94 94),(R u42 Z2227 42),Z3351⟩,⟨Z635,(R u121 Z1280 121),Z2588,Z3690⟩,⟨(R u1 Z830 1),Z1569,(R u120 Z2780 120),Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z3980,Z35,Z35⟩,Z881,(R u42 Z1727 42),Z2850⟩,⟨⟨(R u7 Z315 7),Z4071,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u92 Z1005 92),(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z497,Z1184,(R (R Z2404 u45 45) u48 48),Z3470⟩,⟨(R u7 Z713 7),(R (R Z1366 u28 28) u155 155),Z2642,Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,(R Z1791 u33 33),(R u120 Z2910 120)⟩,⟨⟨(R u7 Z340 7),(R Z4107 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1056,(R u121 Z2106 121),(R (R Z3232 u64 64) u191 191)⟩,⟨Z538,(R u120 Z1221 120),Z2480,Z3545⟩,⟨Z775,(R (R u92 Z1445 92) u124 124),(R u120 Z2674 120),Z3914⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,Z932,Z1861,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z392 1),Z4142,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1103,(R Z2194 u171 171),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u92 Z586 92),(R u57 Z1251 57),(R u121 Z2519 121),Z3641⟩,⟨Z802,Z1555,(R u37 Z2716 37),Z3938⟩⟩,⟨⟨⟨Z247,Z4045,Z247,Z247⟩,Z970,(R u101 Z1901 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u42 Z456 42),(R u7 Z1135 7),(R u60 (R u42 Z2237 42) 60),Z3382⟩,⟨Z644,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2592,Z3754⟩,⟨(R u65 Z849 65),Z1578,(R u120 Z2792 120),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
