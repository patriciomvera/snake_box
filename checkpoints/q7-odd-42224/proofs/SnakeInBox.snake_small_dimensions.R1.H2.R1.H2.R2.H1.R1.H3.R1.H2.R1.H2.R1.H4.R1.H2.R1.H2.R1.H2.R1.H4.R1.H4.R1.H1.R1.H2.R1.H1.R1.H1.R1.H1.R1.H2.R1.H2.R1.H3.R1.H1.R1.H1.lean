import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2436605 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 9371806279240076607646) (lf 3244303) (lf 141839281831940)) (node (lf 819742003801809042) (lf 14430036119) (lf 3457381) (lf 819742003801809042)) (node (lf 11476983971) (lf 15772475619) (lf 126458870415456) (lf 11476983971)) (node (lf 12282405043) (lf 811091) (lf 12282405043) (lf 12282405043))) (node (node (lf 95118293049477) (lf 1884359) (lf 3424565) (lf 95118293049477)) (node (lf 10805780631) (lf 68725987057755) (lf 3506547) (lf 10805780631)) (node (lf 127005875364007) (lf 1071983720075411622) (lf 127005875364007) (lf 127005875364007)) (node (lf 12148162724) (lf 8523849851) (lf 12148162724) (lf 12148162724))) (node (node (lf 10403094675) (lf 15906611405) (lf 3408201) (lf 10403094675)) (node (lf 990879889489035404) (lf 1008927827197264028) (lf 3506559) (lf 990879889489035404)) (node (lf 1062946280693907620) (lf 7315693613) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1126004372998078634) (lf 16846119099) (lf 1126004372998078634) (lf 1126004372998078634))) (node (node (lf 99516339626131) (lf 14698602707) (lf 3424599) (lf 99516339626131)) (node (lf 53328528777241) (lf 1144036915530088606) (lf 1835104) (lf 53328528777241)) (node (lf 12819226791) (lf 8523735087) (lf 12819226791) (lf 12819226791)) (node (lf 69823216705583) (lf 115457138711704186634616894) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 10872832132) (lf 12752126112) (lf 3424537) (lf 10872832132)) (node (lf 1253401) (lf 1843353) (lf 3457383) (lf 1253401)) (node (lf 55528894341157) (lf 1603336999258325028) (lf 138553901154406) (lf 55528894341157)) (node (lf 12550856883) (lf 2056419) (lf 12550856883) (lf 12550856883))) (node (node (lf 1433759) (lf 180325276237832) (lf 3359031) (lf 1433759)) (node (lf 32437539397651) (lf 8389402717) (lf 3375485) (lf 32437539397651)) (node (lf 32438613270563) (lf 8255299691) (lf 32438613270563) (lf 32438613270563)) (node (lf 31339772698647) (lf 8523833435) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 1220629) (lf 663629) (lf 3195211) (lf 1220629)) (node (lf 4228112407) (lf 69825498701911) (lf 139648178307096) (lf 4228112407)) (node (lf 4228259887) (lf 68726792429613) (lf 4228259887) (lf 4228259887)) (node (lf 33539064504365) (lf 14020102025499227553852) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 99516339626117) (lf 186922480205844) (lf 3359067) (lf 99516339626117)) (node (lf 10805829785) (lf 12987084341976450596896) (lf 2080894) (lf 10805829785)) (node (lf 3288719405) (lf 131407344877742) (lf 3288719405) (lf 3288719405)) (node (lf 11732412989545260630046) (lf 140203706269886) (lf 11732412989545260630046) (lf 11732412989545260630046)))) (node (node (node (lf 11074183301) (lf 827461) (lf 3244315) (lf 11074183301)) (node (lf 31338296188937) (lf 104576584825608357357961242) (lf 3375473) (lf 31338296188937)) (node (lf 99517413499013) (lf 1062975421309026468) (lf 99517413499013) (lf 99517413499013)) (node (lf 12550824083) (lf 137454121795762) (lf 12550824083) (lf 12550824083))) (node (node (lf 5435957257) (lf 1925325) (lf 3359035) (lf 5435957257)) (node (lf 120409073868947) (lf 8389369933) (lf 3473789) (lf 120409073868947)) (node (lf 102815948431523) (lf 15906726059) (lf 102815948431523) (lf 102815948431523)) (node (lf 104465887019174) (lf 17114833147) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 1946361877) (lf 663569) (lf 3375445) (lf 1946361877)) (node (lf 10671579287) (lf 52232909938719) (lf 125354795368476) (lf 10671579287)) (node (lf 7449468967) (lf 139104127590573) (lf 7449468967) (lf 7449468967)) (node (lf 68723570860077) (lf 139105000063196) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 47830433718291) (lf 12618104422856248672326) (lf 3440993) (lf 47830433718291)) (node (lf 15100813469) (lf 15101304993) (lf 123157516910646) (lf 15100813469)) (node (lf 97318457409680) (lf 1657395038864932912) (lf 97318457409680) (lf 97318457409680)) (node (lf 17114325179) (lf 8658067553) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 24740957921293) (lf 1630279) (lf 3309863) (lf 24740957921293)) (node (lf 10330428900450345598984) (lf 16846151899) (lf 3482023) (lf 10330428900450345598984)) (node (lf 1368103) (lf 13208400238163494748198) (lf 1368103) (lf 1368103)) (node (lf 11363464596172608782372) (lf 7986798679) (lf 11363464596172608782372) (lf 11363464596172608782372))) (node (node (lf 11879587985) (lf 100344827939109294114897932) (lf 3522875) (lf 11879587985)) (node (lf 121506572230805) (lf 139103053766813) (lf 3383707) (lf 121506572230805)) (node (lf 1417261) (lf 8389501035) (lf 1417261) (lf 1417261)) (node (lf 31339772813337) (lf 17114816747) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 3557007381) (lf 745555) (lf 3490133) (lf 3557007381)) (node (lf 14966841503) (lf 140202699612319) (lf 1474612) (lf 14966841503)) (node (lf 16040468655) (lf 7449960551) (lf 16040468655) (lf 16040468655)) (node (lf 68723570810909) (lf 16980476124) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 47832446984211) (lf 14967038163) (lf 3539297) (lf 47832446984211)) (node (lf 2886000675) (lf 7181475939) (lf 123159664394326) (lf 2886000675)) (node (lf 3557187603) (lf 974899) (lf 3557187603) (lf 3557187603)) (node (lf 17114325167) (lf 3449251) (lf 17114325167) (lf 17114325167))))) (node (node (node (node (lf 1204357) (lf 12752126112) (lf 3293455) (lf 1204357)) (node (lf 963857191877664914) (lf 999917328870719638) (lf 3506533) (lf 963857191877664914)) (node (lf 1351717) (lf 1876069) (lf 139653010145376) (lf 1351717)) (node (lf 12550840499) (lf 811059) (lf 12550840499) (lf 12550840499))) (node (node (lf 918820095555379332) (lf 5436399685) (lf 3473717) (lf 918820095555379332)) (node (lf 720660063086346376) (lf 8389369947) (lf 3252619) (lf 720660063086346376)) (node (lf 100067236438178) (lf 1892581) (lf 100067236438178) (lf 100067236438178)) (node (lf 12148162708) (lf 8389615723) (lf 12148162708) (lf 12148162708))) (node (node (lf 14161191059) (lf 15906480269) (lf 3424585) (lf 14161191059)) (node (lf 4228128799) (lf 1826911) (lf 3539327) (lf 4228128799)) (node (lf 1062946280693907596) (lf 8389501005) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1126004372998078618) (lf 2072701) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 86321931657349) (lf 5570600981) (lf 3473751) (lf 86321931657349)) (node (lf 53328528777233) (lf 1843297) (lf 1867876) (lf 53328528777233)) (node (lf 16040452263) (lf 13503584176538450182190) (lf 16040452263) (lf 16040452263)) (node (lf 69823216705567) (lf 140204511707358) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 1089541) (lf 12752126112) (lf 3473689) (lf 1089541)) (node (lf 31337759301641) (lf 15034138776) (lf 3506535) (lf 31337759301641)) (node (lf 55528894275589) (lf 13134568224772871192612) (lf 139653412798566) (lf 55528894275589)) (node (lf 12282388643) (lf 2056403) (lf 12282388643) (lf 12282388643))) (node (node (lf 11678236816) (lf 180325276221448) (lf 3408183) (lf 11678236816)) (node (lf 50031738724379) (lf 6510321693) (lf 3391869) (lf 50031738724379)) (node (lf 58827831877675) (lf 109412288176133265261609002) (lf 58827831877675) (lf 58827831877675)) (node (lf 93696104730989123407855654) (lf 8523833403) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 15944596496403) (lf 6510223437) (lf 3244363) (lf 15944596496403)) (node (lf 10805829783) (lf 53332690001951) (lf 1277980) (lf 10805829783)) (node (lf 7449485359) (lf 139104127639781) (lf 7449485359) (lf 7449485359)) (node (lf 33539064504349) (lf 14020102025499227422780) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 702645114753925252) (lf 1531274456344330260) (lf 3318163) (lf 702645114753925252)) (node (lf 15100813471) (lf 12987084341976316379168) (lf 139649520484396) (lf 15100813471)) (node (lf 3288702993) (lf 1657395038999380048) (lf 3288702993) (lf 3288702993)) (node (lf 12819325111) (lf 8658083965) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 1122313) (lf 565253) (lf 3440925) (lf 1122313)) (node (lf 10330320810210796666888) (lf 14967087323) (lf 3408241) (lf 10330320810210796666888)) (node (lf 125906229502117) (lf 1892455) (lf 125906229502117) (lf 125906229502117)) (node (lf 1482805) (lf 8523800679) (lf 1482805) (lf 1482805))) (node (node (lf 10805715085) (lf 1925339) (lf 3391803) (lf 10805715085)) (node (lf 981886983952621714) (lf 6241755165) (lf 3506557) (lf 981886983952621714)) (node (lf 129205167038635) (lf 16040943787) (lf 129205167038635) (lf 129205167038635)) (node (lf 104465887019158) (lf 16980599019) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 1677893637) (lf 6510223377) (lf 3391829) (lf 1677893637)) (node (lf 12819095707) (lf 140202833862875) (lf 126454307012636) (lf 12819095707)) (node (lf 7449600047) (lf 139104127393965) (lf 7449600047) (lf 7449600047)) (node (lf 68723570860061) (lf 16980590828) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 30238650343447) (lf 12618104422856248672278) (lf 3473761) (lf 30238650343447)) (node (lf 10805780625) (lf 1013431976714698912) (lf 126456051843126) (lf 10805780625)) (node (lf 1466419) (lf 1007735) (lf 1466419) (lf 1466419)) (node (lf 12819292335) (lf 3195139) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 24740957888517) (lf 6912925767) (lf 3309867) (lf 24740957888517)) (node (lf 10330428900450345582600) (lf 14967070875) (lf 3539313) (lf 10330428900450345582600)) (node (lf 56628540137507) (lf 13208400242012120989734) (lf 56628540137507) (lf 56628540137507)) (node (lf 11363464596172608782356) (lf 7986798647) (lf 11363464596172608782356) (lf 11363464596172608782356))) (node (node (lf 14027202705) (lf 14832771277) (lf 3211583) (lf 14027202705)) (node (lf 121506840682645) (lf 139103322218701) (lf 3408255) (lf 121506840682645)) (node (lf 26941055131685) (lf 7315742765) (lf 26941055131685) (lf 26941055131685)) (node (lf 94905178124558541550665770) (lf 17114816731) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 3556941829) (lf 679955) (lf 3539285) (lf 3556941829)) (node (lf 1318945) (lf 140202699579551) (lf 1490998) (lf 1318945)) (node (lf 11745452199) (lf 8523735147) (lf 11745452199) (lf 11745452199)) (node (lf 68723570745373) (lf 2089087) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 100615985504407) (lf 14430134423) (lf 3375461) (lf 100615985504407)) (node (lf 11208532131) (lf 6778806307) (lf 126458199326806) (lf 11208532131)) (node (lf 3959873587) (lf 1007715) (lf 3959873587) (lf 3959873587)) (node (lf 17114325151) (lf 3514795) (lf 17114325151) (lf 17114325151))))) (node (node (node (node (lf 1335429) (lf 1556656) (lf 3522835) (lf 1335429)) (node (lf 963870386017198226) (lf 1843415) (lf 3359079) (lf 963870386017198226)) (node (lf 29140078338083) (lf 1603340847750594628) (lf 138553766936676) (lf 29140078338083)) (node (lf 12148170915) (lf 679987) (lf 12148170915) (lf 12148170915))) (node (node (lf 148437157003280) (lf 4765294601) (lf 3506485) (lf 148437157003280)) (node (lf 1269787) (lf 6241869853) (lf 3449251) (lf 1269787)) (node (lf 126455515504802) (lf 1884388) (lf 126455515504802) (lf 126455515504802)) (node (lf 12148048020) (lf 8389615707) (lf 12148048020) (lf 12148048020))) (node (node (lf 10403111059) (lf 1712209) (lf 3457353) (lf 10403111059)) (node (lf 6375612447) (lf 53332690034775) (lf 1245208) (lf 6375612447)) (node (lf 1062946280693858444) (lf 8389500973) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1126004372998013082) (lf 70926889607261) (lf 1126004372998013082) (lf 1126004372998013082))) (node (node (lf 99516339658901) (lf 186923151409220) (lf 3490135) (lf 99516339658901)) (node (lf 53328528744465) (lf 12987084341976450695248) (lf 1884262) (lf 53328528744465)) (node (lf 16040583343) (lf 140203773485287) (lf 16040583343) (lf 16040583343)) (node (lf 69823216672815) (lf 140204511707326) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 4630814725) (lf 1441952) (lf 3490073) (lf 4630814725)) (node (lf 31338296188949) (lf 6376104027) (lf 3441003) (lf 31338296188949)) (node (lf 99517413499043) (lf 1603340847750348836) (lf 139654889193596) (lf 99517413499043)) (node (lf 12282388627) (lf 2056371) (lf 12282388627) (lf 12282388627))) (node (node (lf 2214731785) (lf 181426532859980) (lf 3473719) (lf 2214731785)) (node (lf 10404368998033204142098) (lf 68725987057741) (lf 3416479) (lf 10404368998033204142098)) (node (lf 10994736874783114616866) (lf 16040960235) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 93696104730989123407855638) (lf 8255266875) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 3556941843) (lf 794705) (lf 3293515) (lf 3556941843)) (node (lf 12819112095) (lf 69825498701855) (lf 100066027552796) (lf 12819112095)) (node (lf 3154468903) (lf 139104127639725) (lf 3154468903) (lf 3154468903)) (node (lf 68723570860085) (lf 14020088513050138345532) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1237015) (lf 186923151294484) (lf 3375457) (lf 1237015)) (node (lf 10805813401) (lf 15101321437) (lf 102266795671606) (lf 10805813401)) (node (lf 11879702701) (lf 1657395038999380016) (lf 11879702701) (lf 11879702701)) (node (lf 12819325103) (lf 70927023841377) (lf 12819325103) (lf 12819325103)))) (node (node (node (lf 1677795333) (lf 6778626117) (lf 3522845) (lf 1677795333)) (node (lf 10330428900450345598996) (lf 16846135515) (lf 3441009) (lf 10330428900450345598996)) (node (lf 125906229436549) (lf 13208400242012121219142) (lf 125906229436549) (lf 125906229436549)) (node (lf 31339638579221) (lf 8523800663) (lf 31339638579221) (lf 31339638579221))) (node (node (lf 11879456909) (lf 15705260236) (lf 3440955) (lf 11879456909)) (node (lf 1286173) (lf 8389369885) (lf 3539325) (lf 1286173)) (node (lf 129205167022243) (lf 1941613) (lf 129205167022243) (lf 129205167022243)) (node (lf 100617260679318) (lf 16980599003) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3556974613) (lf 1728595) (lf 3424597) (lf 3556974613)) (node (lf 14966579355) (lf 140202833862871) (lf 139648446742556) (lf 14966579355)) (node (lf 11879702695) (lf 1067481769849749676) (lf 11879702695) (lf 11879702695)) (node (lf 33538661785629) (lf 16980590812) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 47830836387863) (lf 12618104419007622332438) (lf 3490145) (lf 47830836387863)) (node (lf 15100813457) (lf 1859683) (lf 138550679928886) (lf 15100813457)) (node (lf 3691421747) (lf 974947) (lf 3691421747) (lf 3691421747)) (node (lf 12819292319) (lf 3227907) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 42334217805837) (lf 179227241136199) (lf 3375413) (lf 42334217805837)) (node (lf 88520954929301) (lf 1810525) (lf 3359091) (lf 88520954929301)) (node (lf 56628540203047) (lf 16040911047) (lf 56628540203047) (lf 56628540203047)) (node (lf 11363446580124630417428) (lf 7986667575) (lf 11363446580124630417428) (lf 11363446580124630417428))) (node (node (lf 82814444134824463330082835) (lf 15906513101) (lf 3547567) (lf 82814444134824463330082835)) (node (lf 720662262378037388) (lf 139103322218653) (lf 3441023) (lf 720662262378037388)) (node (lf 97318390292645) (lf 8389501029) (lf 97318390292645) (lf 97318390292645)) (node (lf 94905178124558541550665754) (lf 17114816699) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 86321931657363) (lf 6107619411) (lf 3359063) (lf 86321931657363)) (node (lf 53328528793625) (lf 1008928926708973726) (lf 1523770) (lf 53328528793625)) (node (lf 12819226795) (lf 8523735143) (lf 12819226795) (lf 12819226795)) (node (lf 1564735) (lf 115457138711704186634747998) (lf 1564735) (lf 1564735))) (node (node (lf 118209782161559) (lf 14967038151) (lf 3391845) (lf 118209782161559)) (node (lf 11476967587) (lf 7181492323) (lf 138552827412566) (lf 11476967587)) (node (lf 3959840803) (lf 1007699) (lf 3959840803) (lf 3959840803)) (node (lf 140200551833775) (lf 3547567) (lf 140200551833775) (lf 140200551833775))))) (node (node (node (node (lf 1335443) (lf 1556640) (lf 3408153) (lf 1335443)) (node (lf 963870386419851410) (lf 1761433) (lf 3424615) (lf 963870386419851410)) (node (lf 29140078338053) (lf 1603340847750594596) (lf 139653278580836) (lf 29140078338053)) (node (lf 12148170899) (lf 13651140118577370775602) (lf 12148170899) (lf 12148170899))) (node (node (lf 1302673) (lf 180325276237892) (lf 3522869) (lf 1302673)) (node (lf 32437673631771) (lf 6510321741) (lf 3219847) (lf 32437673631771)) (node (lf 32438747504683) (lf 7449960547) (lf 32438747504683) (lf 32438747504683)) (node (lf 1499191) (lf 8389615675) (lf 1499191) (lf 1499191))) (node (node (lf 12013723795) (lf 6510223437) (lf 3490121) (lf 12013723795)) (node (lf 6375596059) (lf 69825498701915) (lf 126454038577176) (lf 6375596059)) (node (lf 3288719399) (lf 7315497005) (lf 3288719399) (lf 3288719399)) (node (lf 1126002723126591642) (lf 14020102025499227553884) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 99516071190661) (lf 186923151409172) (lf 3539287) (lf 99516071190661)) (node (lf 10805829789) (lf 12987084341976450695200) (lf 2064508) (lf 10805829789)) (node (lf 1450033) (lf 140203773452463) (lf 1450033) (lf 1450033)) (node (lf 69823216672799) (lf 140204511576254) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 11074117765) (lf 630853) (lf 3522841) (lf 11074117765)) (node (lf 31337759285257) (lf 6376087579) (lf 3211631) (lf 31337759285257)) (node (lf 125906229436579) (lf 15906676901) (lf 125906229436579) (lf 125906229436579)) (node (lf 12550824099) (lf 1728691) (lf 12550824099) (lf 12550824099))) (node (node (lf 3288473609) (lf 1794253) (lf 3522871) (lf 3288473609)) (node (lf 102815008792731) (lf 68725987057693) (lf 3441021) (lf 102815008792731)) (node (lf 102816082665643) (lf 15906726115) (lf 102816082665643) (lf 102816082665643)) (node (lf 93696104703966975552176150) (lf 8255135803) (lf 93696104703966975552176150) (lf 93696104703966975552176150))) (node (node (lf 29139004497941) (lf 6510223377) (lf 3440973) (lf 29139004497941)) (node (lf 14966595743) (lf 69825364451415) (lf 117658213859356) (lf 14966595743)) (node (lf 4228243495) (lf 139104127590605) (lf 4228243495) (lf 4228243495)) (node (lf 33539064438813) (lf 14020102025498287898684) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 30238247673875) (lf 1761367) (lf 3408225) (lf 30238247673875)) (node (lf 10805813393) (lf 123710025212065) (lf 117659958689846) (lf 10805813393)) (node (lf 11879686289) (lf 1657395038999150640) (lf 11879686289) (lf 11879686289)) (node (lf 12819325087) (lf 8658083937) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 1677860873) (lf 6778560517) (lf 3211559) (lf 1677860873)) (node (lf 10330428896601853558792) (lf 14832853147) (lf 3457393) (lf 10330428896601853558792)) (node (lf 1026915284114751620) (lf 13208400242012121219110) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 33538930286613) (lf 8523800631) (lf 33538930286613) (lf 33538930286613))) (node (node (lf 11879456905) (lf 6241755205) (lf 3473723) (lf 11879456905)) (node (lf 85837127663781805736230924) (lf 139103322218715) (lf 3359103) (lf 85837127663781805736230924)) (node (lf 1053937981860438178) (lf 7315742821) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 104465886920854) (lf 16980598971) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 29139004465157) (lf 712787) (lf 3473749) (lf 29139004465157)) (node (lf 12819095703) (lf 140202699612375) (lf 1409068) (lf 12819095703)) (node (lf 12819243183) (lf 1957999) (lf 12819243183) (lf 12819243183)) (node (lf 68723570810925) (lf 139105000063196) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 47832447000599) (lf 12618104422856248573974) (lf 3514795) (lf 47832447000599)) (node (lf 2617548835) (lf 6913040483) (lf 139650191573046) (lf 2617548835)) (node (lf 3959857203) (lf 974931) (lf 3959857203) (lf 3959857203)) (node (lf 17114325175) (lf 3252619) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 95118293082253) (lf 1753287) (lf 3391797) (lf 95118293082253)) (node (lf 10268893333) (lf 6510321755) (lf 3391859) (lf 10268893333)) (node (lf 1324114368627269666) (lf 16040911015) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 11363464594523139899412) (lf 2056315) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 10134659219) (lf 14832738501) (lf 3227975) (lf 10134659219)) (node (lf 990879889489084556) (lf 139103053652125) (lf 3473791) (lf 990879889489084556)) (node (lf 130304007577765) (lf 7315693645) (lf 130304007577765) (lf 130304007577765)) (node (lf 855786745484361882) (lf 16846250171) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 99516071190675) (lf 5839151123) (lf 3408215) (lf 99516071190675)) (node (lf 18143888220177) (lf 1144037465621479582) (lf 1753174) (lf 18143888220177)) (node (lf 16040452267) (lf 7449927727) (lf 16040452267) (lf 16040452267)) (node (lf 69823216705591) (lf 115457138711704186634747966) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 118209782210711) (lf 14967038103) (lf 3424613) (lf 118209782210711)) (node (lf 15235063971) (lf 6913024035) (lf 139652339056726) (lf 15235063971)) (node (lf 3959840787) (lf 1007667) (lf 3959840787) (lf 3959840787)) (node (lf 140200551833759) (lf 3211535) (lf 140200551833759) (lf 140200551833759))))))
set_option maxRecDepth 524288 in
private def p2436605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3840d684e100ee022e14284de80d71374045806b09b104ee19f844a811713142ba84d70bb205dc02a849b09c20a1426f8257027e0c8c2728399043617041d5835d09220b0c17982450116059c10581dd07be130c21c841f0ace04ec0cf408b84ae04fc19184e504360e642c485db0116154a248c39907560d74295408b84360e64248857308ba022c13a4589883a108c22e844d04e216fc2ed413f80aa138c2d88211027e067a24dc5cf02ee17642ba84d7049a01542ed8491093614c420f819f0b620c8c27285890b8317042744589875616222edc37106de0cd41a083d109c615dc191835d09c917660e481f5840e08340fa84d68baf07dc10345d5866e0be418345d384b20a7c13345d183c60f82299c53306d90f5e1d9834b07ad173e0b3820c8aeb083410381f583ea162a09fc42507f615d2035c13f00d515ce10d83990922125422e844304e216fc114406b83020f641ea85c303460ecc1da830f00220d5408b8243000e03ec03581b50ae602fa24bc13f092d173619683688b9706c40da80d70b9300fc041449389260db22e3c3ab0abd0016003800500d517161d585b88b8706040d0452b87ba14ac13845c18aee07dc1e883e504160d2c0ac83688b1316242dc45bf85860914179455f872a157a2dcc39306ba0f7a100c139041a0804103459f858e0b3429d456384b6099a09fc3d907aa0e34106813f034102961ec83d5073e0ecc1da81bd014a02fc12182348aa701540cd44b986821602205c405081512b60c380610345129e1ea83d907660ed4252c3530469128e2bb83d48943049c28e449f866a0f6224cc21304d9125e1ea8207041a0ec4100c15704021236013817081a30e5c0d5404581a201140434465832216e411a41ad82ea06b40cd842b8a1e10aa0e1c3c108ca070a244c3bd038102be0b6816f015d11de19e84e2815f07b401580af037d11ae0c781c6835b05d40d6446982ea06aa232c0b1001110fe1cd855284e70e74139422d88d608b2012c46b004910f6251843e83df129c0f74001894e000201ec43d0079110e2528442880712b42014433895a10ca227c47708c9111e23b8446889b126424b444589321222202c49908890a4625c8290870f12841c34403893e0e1a195c48d06550a4623482908473113c11c422d889a08b201ec405007900962018024880310040124553841e167a2a3c17b0ac50b160c2855282bf057c16243f38b320f2a139c25700ee09ca000c3f3000110e621e8438893b1074218c4b90861104601c854687eb12e424e413182620702056c0ad00020fd4208407f80fe06ca2dec38d07cd0a5614a829307cd164e2c9819a8b1f163c1e545bb865a0f8a2dcc3bf026607022dbc3bf065a0f92131c26304c9088e172822304e107161b283e4837f07141c681be8413156c015816d0411098e1c08263061116d612b82668b6707d40f9802a8b63042427141fd83fa07fc01545af87960df4132446184ae09d21bcc24d06e10cce1bc83770b590b16199813684bb0974162827087f30fe423045ad833616ae29382668b530154203c09b080e066a2d3c24f045116962cd8565079515460e685508b47095c10882690b431524182459f8426167418c831502360d64289459d85fa0bfc289459b8552099a2ccc37d04cd01ce039806f0a39165e0ba819c8a4707342914119823206d22c1c2110b051656126822a8b270e141334591879a163e2b282668b1b01dc1ce81ac8b1705bc0b6802a89031204182454f81c20baa240c54f0901102620484a508e21612207c4a508110ff61fe840e87ff0ffc01240d581aa02ca11dc23d04760f622c4c1dd040d161e013802901b205c41024585849a0baa225c44b0459160e17b83048b0308441864573808a15ca2bfc0590af515f610885448af70aac2bcc21104d915de1d884e88aeb0154134457381a202ca206c477081908661b7822706ae0864190445d897211722b8c0cf007200aa2b7c07b005514a62948430896f12dc25c841c8adb00e40ac802a8ad7094c1b8456987420f222b3c3ab037515962578455894a11522b1c39703be06b22b0c37f079511261ae836a83df112411641ed83da07ba2afc2c907c115761d983b50469156e0fc81fb005515661f882a905d5155e0f581b28aab149c0cf4553821a06822a8c3a70795153e24c84b08a9b07dc1f2454b8a360c220f7c1ef00551526240849908ad151e0ab80cd005510561fe84148927124c23ec4ad08f90fe61fc84708a8b095c134454383b20ad41e6453785d6114e29b84528a83061c02f81a286a30d441e9453f8306068223fc4a508fd14f61a5842686230f74298846c847f0c4411f83d88a77009411683ff094e112229cc3b107a511d623b8474895712ac29bc4ad08dd14d629084928a6714c42484487894a121a217c3fd085d14c625c84b68a5f06040d9452d876e0e42295c4bd094a1182213c34f0469107e1fe8426880f107c25684068a5312e4254452787f61092292c2b50795127624e838688b305dc1e6819b084212ba1fdc3fb08b1148e0bb819a8a4312b4255448589721212214c4b90851147e0018007022d1476000802507e6129c1ff43f780020fd61fb83f48a37108c28cc4990901098613082828a2f05d40cd4515895a114a289c001045a0fd4251844a88430fe42104511874e0f22287c4ad083d) (ReplayFast.packedGroup 6 0xaa42b04489868a0f2223cc211067a0994239c565078d11c60b385bc81a305ec068446d8b0211fc24a824d06d503260648094862f0c5c17b40af815e050a235c3b707a511160ba858c887f0d3411a443b867a0c3220bc3b108170f4c12083d481a3077c06842098306068a00fc0bf003e08221ebc1f109110c5e1ae8492826b04d418b43c1830a105a1dfc3490422171a1d7c5150a4217e218bc3bf08d50a2e1da82b907a909be15a85dc84cf0aac02c82570b5902961cb80a48133005c04c424f877608cc2ca41ff87d6177a0d5c3af0355032e0ff80ca80070f0400141018202049209bc41d084a1214223843f026d08a61fa847a8133093c0728229081602620e1c34d07a506461f883ce826f093411340b1869a0f62001c0b10322001c0018233038604dc0e342558436117424285ed04e907a602a81e1842209a2047c1eb031206c2046c3dd09b20234047819786461392047c055043a137c1ae8393011a023c27383a1049a069c1f782a9032e15cc1888339068a0d0c16382cd09ae07bc21d81e903c20baa0f4c46d08de11cc24285150a421134133855106de0e0418b81e883c3077406d80e50872167c0c481e109b9023e19184e504420154047822b87b20f5c1ea408f843a137c12683ef053a023c17580e109960afc15c823501270ecc1a583d2811f0d741c9824d07de11b423c846f08e6121429883fd0a2a1134136826706de09541be838102ce16e4188831503ba0b0c112820b01260a0a046c42d09c6022412683ef05c608ac09d84e709960a2c137808f08e21254046829d07b20f5419a83b706e201ac0b385f0811b0234175407f8b6601fc01543f9857e0f620cbc2a9074209341f7839306ba16e429a83110976130425f8339068614542908475088a11340cb85bf06de0e0418b859e87bb13641c3c1b909b508ae1f783a1094908761ae83ef07b904ee07082ab0a6e01442bd408f84220934221845508fe08ac113808f043a17dc2e9813a81230fe413b408d8422024404685c080c3134403480608657113c1c3412b86b204ac19545ff841a08140fc80308bfb095c15a80510b21074e1f881d28bf70b8c1454405842210122e0c5c10af117460c680828b8f0f34257845508fe17422e2c1d70212067a2d7c5150a4216ba24bc49704e914ae0bb8055055214aa0cbc3a10552065a25ec4bd0b37077c2e3406180120184268452b8a56067a1ffc1df0b8904de0ae813687970e5c0f283ff059a0f8217bc2f7060d065e2cd81970795024e03680db012514ae212842107f612bc1f9443d856a16d2172c43d05c90f7610d839505920f741bd83810a5517e62cc83c68bef09a41c083048beb093417242fb85f20bea18bc14b028e0c5a018c0ef01ce00aa017c02f00620dc22f9c1f7040e0814065856c8b2b0a4c14a859507c516f606d820c88c707741024087873601dc10d846304ea0e141c081af010e0c62231c39b08ce118c2178445035e0e0c18c412382c2048a299c39b00ee086c230445f8b720d7429943a5874a097422f83ca8a6b0e84224c3c70a6a112222fc52108bd032e06580cf0b7916ae07780e70b66114a2b0c0550ac212d4257841f08aa164a2b0c0550ac20f2c2a9837d0b5517c610280ef0b6515a61f585688b4b095c15485a48bab093422445c18b8208aa2b9c24d05520e841e384af096212cc22a844d08ea0dac2df82eb06c20d6c04680dd0ba9129619e8211094a023c2b945ef843608a2111c47504460992255c3c709560b922dec5bd0365114e2c5820485d30934174424b854e083c125843d88a6099209dc43d066e04ea2f6c381062917ae1c0830a8b2b07e41b443dd862a122c243844f097a09c41be83dc880b15e422b84050b2911261f784488bd30aac2f3c25704ce09c42f2c51508bd178e22784248bc30c142a482648adf061408781a087230ec41c8418f82c2058c1f24131831e04c22abc1890aad10b618983248103032c0404087888a10b2023c047010d10060d881b3024215ba168c27504ee097c1fb844b05a210022efc5690a6a0db22eec3cb0aca16d2207c40f08e1176e28c84b107910f761ca82c907b917661e4853506d5175613685d3041e14ea2e8c305070209922e7c2830102035c103431186220b92252c2a9094a0f1a2e0c40508ad074e0e984ab0b1116fe12980e50ab10c9e19383f48b13093407085588ae70aa412683c70456110c257452588aa11fc186830502060e040d2804904d11296257845504d9127612d82688937081c106816f0ab5074e1d381d30a49125e1c0831885f7112c17d83f6814b07bc0f280a50a75124608981a08873080c03f858a884f0d0c1e34417830e00221ebc3d7076a109a039c5d500e60cfc0f7411980da04620f3c1770aa507960f381e507fd038e07182ea880f01841efc06900110a460c081a28497092c15382e4846f099c11b82688003000420b41ab84b202ac15281ab05210a360ee85b883570964146826683370eac16685d0827f0eac0f080a586c20f7a039c5d5061a08540f7406b89ce137403584db092e128c1d581df072e05ec26284d90372015405284cb0396066c0d6841d085210c429881ab0ace0f7c0a880f9027e06e402a8407002a005c03940a5898a136402a83d907aa0ecc1da80a50392091625284d6814b066c24e80a4827f06e40ef83970396)) (q (ReplayFast.packedGroup 6 0xbc427042eb85de1382169c2d309c10b5616a84e085770aec27042bd857a1382144c2ed09c103c607884e084d70a242704247848e0ab417540978422025c13543cd80b2084413685270a4506be09281b082bf0734288413d8a7e07c40d783bd040a0f9407e813d02bd0f2615a84730665047e06c820680df04a404e400181a2151c08f806f00010f1e0e5819e877306a418d426384c6016c17d43af802e169a1d6c45d090a125a074c29b014e03a42c5409d839e02721cac04f03b2145a1bfc2b500b207641be819f084a10841fd84af0b320f321bec37f070a1642132c2a907e2084419e826506fa0c4e1c0839480fb01f427240c9862603221d4c3130b990c96189832481a70c4c06943a5894a139210cc21909c9048609084e486cf0d9c272431d863a1392092c31302490da6189836884430c4c110426584220fc41548479011f023c132439b839607aa020c041005909f61d3827c86cb075c1a28568812f0e0404b425b898211d412d429b841a081c0b781ec84fb074424441af83060f5a0cec34f0ab9053e1b284b881ef037c05b40d58556153a061c1bd0a520f2204bc33d060900b614d80d4804b01dc02a8175003e114422d842908ba107c1fe8445035e11840ce8097012a030c0a7802d004a086c20c80f681e7007c0bb83ab07e9029e106820501e607b204ec3ab037a159c05380a90941021601f80848103027401f8080843f09f410f405380a612620acc5e30a65048e2a5819e80fb0564091807c872b12041e342278b5e089a1c1c2b506b2038423782b50b090d6628a852107e5078e0f181bd018e0f8218ac35906290dce0bb810903920662064c1810192172a117c22f04660d521b2c5490af90cee19a83ae85330a64170433380a210f2192c22105050a9e084858083fb0a9c0fe416182ea05dc27640c982c20492061c0c3019105f62f5826a825305f4094856686170e0c18541618302172c01481610b9214ba18ac2fd06290c8e261842f061d06d607d81b48313007c0c4412b867604aa190c18309210a8615083a482b707640ad425587320952095c3ad02550c7e0e6852a835b007c0d6424f8482093a187c01f08d10c060ba8552821b12b408681a1034a06141ef41c184220cf42ed843a8087070429f82090086004400441ff86ba07fa086c4d702220434004413b849a04ea10ac3b707a907f610a826c82030404237417982f207f216cc3a9058e0f8214bc067001103de07b811e83fb01340fe4263809a127212dc2c9015d088e026856280cb019410441fd84b616b20f5c0590a2d071618783d28383060c296408f88ae0dec047418f8172071a0c4c0590bd1056e02c826706fe1692080c50f0a2a164a069c189038206c40ad8100817b008406980bc82670aac02c85b4825f084423e851504c615e2057c3ef0be9028612b84bb09821454227822280fb0ee40e2407b884a0fec2bf401380260124051403181e603a4015401f86020a24180801f03fa063c143813300621194057801f03fa063c18082a9025e0ddc1b983f10b1e016416c80ed0bad00c60fe8301050e007c0c7812f076201ec0c581f70762175c0508031036d01ee0fb81b30a9a06c41f3807d00f6058c192418f83d6063a0fec301050e0a5c1808231051207dc24f838d077607f40d88027063e0b741f44301803e131214bc01f052e0a1c262429789d20e5426f428587760b5c1f142278882089a127c4cb087e135a118c4db073a137a0fec1fd080107ae143843907260e5427d418f89920e4c263415986ca0c0419041318762127a045c51b0615007e045801f06460fb40c782850a020e6c03f84f080730a14270401f8646007c14b803903d5007e127801f0646063c118807f02b204c2118c08b02b214320c7c323052d056602a82a9066500c60c78124803f0c8c171808b049e00c400f8464807301fc1c3401f811600c403f808b006204c40e684dd03e2081c1028039077a0f940ac817106d208c400f407f83ee175c1028039093e0e340d8815500fd127e2f9854c88cb02bc0e681d909ba0b641de81f107ce0f94102820702b2039c192c36904660b72018c50d0a1600c40ec839b09aa13dc2d58574849f0c8c192808b0aee0f5420583d3069607ac127823486470c8c268808b0aee0f4c19a837706ea12fc252434d869a135a1f6c5030a160a141f6443f857210fa21cc50b07db0e6427f426185ae09821cbc3b107a904c6284839b09e904be097813085b3133c1cc84d2852f13941cc84de826714041cc84f8825f0e6c097413189e60e7427d40af815e13f2097c39909dd02be1cc8508806313ac0eb850c804302f406082970165007e0f583e700420a6c16b829505b206fc09780af03b204c4018801e826313341ce84ce815f13d41ce84fc80430f941cb81d90042133411a839b06ca134a010c4650262002411a8021026616dc057439789ea08d41cd83650a1107ae274808b81160e5c26d408f8a320c12045c39309ca0e54045849f072a0ddc1b984df09c2139c1f680550552163c0ec81cd03ae132c26e84d70312023c0f58121006210e224fc4e106ee0dd41f7824d094a07a4108813b08ae132c28c8305066a127c1fc83d305720ecc11a44d186ee0dd427384e308ee12fe0f482110b41129619184e284a701b42ab40e384a6038a224c24d05520e841f884488927) (ReplayFast.packedGroup 6 0x11d4064c589007102c629f820903060f6c013800501fa02c42738215076e063a058c209009214fc081856f09c600cc132814f013f00e426f4067866a0d141a084e704ba138a032c26b0989004e1cc8012808f08440cf8123084a0e041fd81e0804f13a402380c904d60c0c01384d90066019414384dd00ce136c1a083ef0422149425e84de80cf0a440c085c300ce027c0da8116804f011c27480c904d60a1c00f83ef0606137c126821104ae0b24172829d0556085426584dd004e02c4145824507b101e6116841a80cb00cc0328078819309ac023826509cd02861f581c0804f05dc1d582c9078616c40e4835f099603b4145820d040e00a40ee815707c200ac0508035053a009a023c4e304d613a41438197043a137a022c045038e06fc06b8046817b0c04258409b86860ab40c8402f81ca00bc04d404180820bba05dc0f10995008601080bd0052080a057c15106da051c0a4830e815307d401881f302da0812045c519054d000e23580030a790226204809a810b056417140818692084402a8109010207a41c2838101161712040c1090692116c22b841f0a320c2c2e2405f84a61372003c007031a06ba019c0c90066017c040403380661312040c2c5052d018617b831708f6010e0b38531051a0812019c0a9008606841c68033053a0aa41ea84e68067010c0d0838d00c200cc054808107a60f541f7813b049d020618984e6808701841088033058a032402480a9020602042bc812f08ae11bc25d851906120c3417a837505f2010c19e84e68087010c26e83ef080a02bc09f833f002e167a040c0a9053a0aa403fc37909cd0186030842d0749018605480890bf600cc0648113035a0bf412f81970b860e3c0c384e7017613741ae8393010a0aa41d3832505860a0a019c2c5019202a403f8033080e141c26a819d04be139c0e984dc806701fc04482c5019202a4174813d0196137404085fb0066065c0868061016a074c2828577065500ce054808901920ba406585fb0102036c0888049085a044c0d6819d071e139c05d832505860b6c173817f08de081419d803280ff0224054807f0bf502ee1f884e680ff02a406683f10606139c2518577085a13a406480a905d201fc04080bb021a0caa088c29d0552128c273410d850a0c7413040cd8152043409d84ca815302a406682e88193068c0d28111078102a616280a9034606940c38111001102a601c826b09be00e427484c5019202a408684cb09c608bc26d819709ce14cc2f2833281930324117c1c306de0de2064c10d0996139c15a831281530b140c081f5019202a42e541c38766070a09cc397082e0f4c160813905260a540cb823f07c502160428081050209ec13f85ce827304e41174079827201e2066c0cd09ad032e06584d6833b067426b406b80d6135a019c03309ad00a609c802881d303a426b41c38386135a14dc29b09ad09d609c851e84bf0c8426b40b18162135a001c139000506b624884d682ff162c26b416d82da135a0b8c13906a9045e09c811682df04e40b841438286135a0b2c35309ad05060a084d68223044426b412182de135a054c12103d9012e0b28368807b05fc054804b04be00f42338274809f013c0dc81ac85fb0bf426b415386d607bc29d848f005e17bc1b1415182a2054c187432b87aa102c1604271865609c20b1c16302490e262d9820486e70a9c28d837286f3129c26b422b8456024c1b7c2b7057608d2089c11309ad0b1616284d682970dc40a5836a84cf07541334351883e079a17ec03f06a104ae17e812a86530ab421340d582f6077c2b3409581c2014406a840f01290c4e10883a107d60cf4189847885d3126c26b409181220ba200ac21b088e0ebc1cc808700ee046c08e8014864f0d741b685b902ce118a18cc16b0ad50c0622685d4805b00b405f42dd87c60f940fd82dc84bb00fc1e9424186520c9a109c2bd07a9043e109851281b303641804079842a11ac120810e80df0e7422e8485075a097418c80790b39006e00d801902f601ba1afc13300b215521acc2b704690c6e0bb83c686030a4c16e42e1856a0d6216fc059029d0a0e1268310847f05941d44127824e14ea119c3f106f101b60eb84928027086c25484af08ba110c22a84610bde16d4036801284430744288414585760f42087c35504660b02066c0eb01ea162c2ad8204819707dc0658452806705140a08033019a043a0f6c0eb01ea00aa0cec57706a104661d38458821f0574015406b8536081407a81ec802b086c1268447089e17bc13a8277002a097c165851c807f067411f83b1076a0ecc1c5838d00d604540878113046a068c0cb8221007d02ce10d838d090a095408c831a807f00241708541007e17ec141858705bd01ae1db84dd033a15dc1da83b307b2136411a83f90576132c0e581970202064c26240278182009c077806b017e017405942f381ea16ca0c9c28705e6137a080c05903260fbc12682ab011a040406a423f876a0ecc1c4853d047e08d2014c02909190bce10e826a82d30d7c0b4836e85c30aec1ec42998aee0f4a08fc2e107aa0a64067811e85c30adc175811f05c10bc60e7806e804b06e401240c3874e030a0f1c3ab03c50a9e1a082a685c706e418042c185c60b0216fc2e305bd0b7617182dc85df0bcc27040f581ea1382075c0eb09c10ade15b84e085db))) (q (q (ReplayFast.packedGroup 6 0x10341fd8519089a174c183802f015e01cc1bd83ca8023081410680cd0b65002614380450011002e005820701a20432005c0b302fe00aa002c005001600cc27380310016017400884e3009600942bb807d03ea03bc01180a2804b0aac26c857709b6131414c8387004a025c26f80ab006e030a025c57705320d3404b83d50526012a01bc09d09ba01ec1cd4031801615dc14c842d012e0f5414980c7018602840598031006d017600584e70aee023a005c00300ba002c0084005800a004202ec0670aee136427184c5010e03dc02e838701b5019e2bb806709ba0274053805d040e00a42b6406780ce13640bb84e301920042033c5770022032c10383d5010e019a058c12b090e0c52015c205041a0334015409b80e2027402e80c3040e0814067856c812f059404d408f87a6093c1ea4067818e0a1c06c4041836217440db402381420302008c011004615dc1038067016e0bac1ea4023805603d41068023024100b606b802d008202fa011c0110aee0f54011808787a6102c1968170810311ac205817080cf081c10280eb0ad900d60c581b28023000c273808109b2021c04084e70022136c03e80fa802313640ec84e308ee0ad402c808f098a06e4008806709be137401a80710161023e02c82b501d213741d38543095e115423f80968103000c27384d9011e03cc04084e2811f03cc04784e681b70dcc26e408f89c613642628287021e13741d3834903ae042426f814f011e07041b9805b009a0a8c15882fb01b503ce05d80f282270cf40e6815f06a212d2088c10905bd036e1088257003e168c2f08305032a0f14114409b869a08d2047c2570692084404783be8133036c123406988a2179c16180ef016e0d5c03440878b620d141bf401580ee0054043821b091612cc08e82a100ea0c5404c809b0a75043e05d809d040d04360bf820481e7083410380b302fd02e605d829a814715c4102401d8566007410782370492115411c406384ae179c13882a50566167200cc21b003e00f412b841d084a108407983fb02560bfc00c8545046e043a02ec09d0181009602a8024806f05fc1064025804a16d2004c0cb014e081c0ab816f006e028c031805d017204d4004410381ae0f6201dc03b01dd03fe0fa82f301f503f60fa80d1019a05fc1c440fb840a081c0b681ec80470a24063400f82860504007802281ef01f406040f180fa082a058c09d018500ae05980b1005503be03e80c281bb13740e484d88193042402c857b03aa1552048c0c907b101d603a80dd05960242076c3570586031a073c2c306ae02da06fc1b304fe030a025c0c70096030a05ac14b02a5008e05a8022817f02fc26540d7857a132a068c0e7099502e605c84ca80c7018c26540cd81de132a065c0ed0995017602e84ca81930afc26540c787c613a2061c3e709d103061f284e8816f0fa427440b383f613a2058c1f909d102ae16b84e881430d9c274409d83e213a203ec1f709d101e61dd84e880e30ef42744069873202ca01ec0710079019e0e6811880c306e41ca404f87e20ca2024c1d9009d00ee16984e8806b0b54274402d8182132a013c0d108560e6a010c2b90995006e0dd81bd025a02ac03c401980a206aa008c05504ae0df42d6400b89ce001613284e2800700cc00184e9000a139c2bb8539082e0e5c098800b02720a2c11a834b065e0cb416e83e304f2087c1c8842d030a01f2005c2b7051216ec11a4005800613a409e84dd0066019c0e883a7000a0fc401c826b09be131412b85fd099612b42ff80f1040e156c01a803b004201242c8829d005a0bba002c00309d204f426e803300ce088425884b3089a11d400282a90b0a11c411940058066019c00184e9027a137411084b1089a12a422e8431074e074401c826b09be131412b85fd099617fc07881670bae081c1b6837109b608c40ee8251049205ec13980c303760904063828f024d000e019800309ba0eac00581850ade06842718103000a139c0e880a0800b0f6c013800b030a068c002856f006600441f78039023e084c15e80f107660f64177823d02e10046005856f09c606140d18049034203ec07f8103000613741d5803300ce018425c8211029e11ec241847f09be14c422383fb092a00e40fe82690ba611b4126837706c20d6c10c819b02d614ea005c01b09ce002c00c83db004e131400d84e7001601a41f78103000600cc2718275022e004400781a3071a0f5409d84b9053a132c241802108ea036c2c24069806608ac08b8069002201440d184cb071a084a034c03909be040c019814f09c5006601f81c48017006c273800307b600cc0d085c3034a05cc1c6818709b601241ea8009053a002c03484cb00320fbc17682008033000c26e8033039e077c1d583db004e1314033801905e210d421b843308aa113425d826d064e08441d240198066037c00c816b016e117c20983a50422149200dc00309ba0f6c01384c5006607441f5827d095212d42188415016206842e181a502e6061c26d80490012077c00580690252132c15a809d003603da058c3eb0066000c26e81d10756040c05881150382138a058c033000613741f5827d096611d41d583db004e13140338009095a132c1e480c909bd000e1ed8027098a00cc03382090a7e00440588009022e12b400184cb09ce0ad40ed83a107d60f3c1e484b309be) (ReplayFast.packedGroup 5 0x2410a802306b100b6008802509b20e841f581d7068a0d940ff80430951009600084e7002e1364012805907420fac0ec826f013d0096262800109ce0fac26c801701fa0e1c26d8055005a02e426e4017898a005c26c802509b20fbc12680330043139c00d83d50046102c0108234806700441ae83a10065005e262824d07de13640468017008e040404a81cb00bd011e07e8017802e00042734017811a13640238011074209341f7835d003e136c02a82a908920c4419c82cd058e07bc00b859f014a079408e8322802f039400b8088808f00441d0804f068602f201fc049083a077422e825501ce09da017c485007d00b6016802e808b06dc0c58162807f004410d83b904a900ee008845d00de047408d81a905a100de02b8107063500ce1a281d70bb100c6008807d00e2034a017c3ff002100b625b85228013006c0048144805707540f540278036035c1ea402583aa0402000c2fd0001008e0498000803700fc0004011832e0002007c34b000100261a78000800b01e401d400180020044271826500030024000826b098a00cc07f83dc800309ac00480010172003c26e80090066136400284e3098a0fac089400f8012000401184e680030024000806b01f6104414d400189ba138c00082b500060f3426c4001800a138c00484c500a200b40e581e7083a1094211842908620fec28c800f09ce00ac14e802f004e03540a680f900360094000810b042e05f200dc4e3067e0cdc00d402f83ea136a00dc177039600141d5800903be009c06a814d003500ae0048378801f002407581ed01ea05fc273802b056e0aec0178097001d00be004815d01f500ae004807e804b160c271401b81f2006a008c011000a002427184e7098a0fbc09d80238386023c1da8097012208d2008c0090066136400f800509c60fbc10880e901520a1c26e816109b6137c1d581df04ae0b242cd802f049612ec14f85150806098c2be400980061364004800507d60e8401584e28013136400484e709c6008c01c811109bd002626c84e300120a9c2a4857e801300141f7800909b2138c1a0824d09b60a9c23f849506e2059c008400989b2002427384e3021205d401181d5004a06640458422804b06e403240238176035c081821507aa0ecc0128170801313640ba84e30192139c0188005034e13641db846b042a02041988009098a0234011403189b2037400284dd03be0eac1f7817509c6042400f82a708f6011c2188531009a016c0f18129037a0b64056402584760092017c3ef04b6157a016c00309b100ae08481d703810096121802c804701542718109000a0fbc1a08597083a109421184290a62)) (q (ReplayFast.packedGroup 4 0x3840008175055600ac0ea842502f216b42d483fb04b209b4112813680170044006800b09b2001c0ec83f1002e137c10d8059031209bc161839f01dd003600583f1000e136400881d9055e007c26f84db049a086c0ba805905c20d7c2d2813302b6089c237800d0746114410780e30075002e26c800703b20fc4143805907061312003c00b0026009c00a826b000e007427340078022004c13580150176002c00b807d01e200a40208155000e04940418034803b13640eb801109b2006626284df010a136a00ac03900270084005801707e2006400a803109ba09f400e80cb0025007600884d907e2002c00b80150062137413e84b308ea12c422684af0886007c03e801903ae0d1426284df049a08cc10d816700ea0a84058820b013202d200ac01907e213640058017002a032c04d84dd04fa004e00884df049a0aa4009401583ae007c00884c509b6137c1ee801480330fc426c800b002e0a1c00c803109ba00441a2827d0962113418c84b308ea12bc22a83a7098a0934154831f095605a42ac805304460414062851c80330a1c1f8800b09b213141ee806c8017002c00bc011032613140088025002e136400f802d09ce009c02a81d50072008c26f84dd0436095c0bb83ab003200f4058819f006e041403183f7059e112c1a3801c8047) (ReplayFast.packedGroup 3 0xc00b80010016001400384e70036002407782350512003c1e840078022136400b800b000200e426f821b04d61314003805900fa007c15a80690665000600884d9000e0034005826b0026139c00081d50031004e00b800b04d6003400384d90022007c26f84db098a086c0308077007d003601c800b8022004c00b800d0016001c26c84e709be006c10d80ef05860622009c00d0016004c00d84e68027004400b807d01de03dc06f827f00890036008800d0016001c00b84d9003e139c26f84db0036000410d81750266099c0c4845101da00ba006c011000e136414380590016131427384db07ba))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436605 : (runProg 5 (evenMask 217) (s2436605,get4 s2436605 0) p2436605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h32 h36 h42 h44 h56 h58 h60 h84 h92 h94 h100 h122 h123 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u96 := (R (R (R Z3984 u20 20) u32 32) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u124 := (R (R (R Z3996 u20 20) u60 60) u84 84)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2436605 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1605,Z3385,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z540 u67 67),(R u108 Z2205 108),Z3780,(R Z540 u67 67)⟩,⟨(R u65 Z849 65),(R u121 Z2525 121),Z4148,(R u65 Z849 65)⟩,⟨(R u121 Z1265 121),(R u57 Z2926 57),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z290,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3566,Z290⟩,⟨(R u108 Z579 108),Z2332,Z3840,(R u108 Z579 108)⟩,⟨Z961,(R Z2646 u123 123),Z961,Z961⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z3106 57),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1939 101),Z3653,(R u65 Z418 65)⟩,⟨(R Z704 u94 94),(R Z2377 u106 106),Z3885,(R Z704 u94 94)⟩,⟨(R Z1124 u94 94),(R u56 Z2766 56),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1495 u94 94),(R u121 Z3150 121),(R Z1495 u94 94),(R Z1495 u94 94)⟩⟩,⟨⟨Z472,(R u121 Z2102 121),Z3719,Z472⟩,⟨Z771,(R Z2434 u103 103),(R (R Z3992 u20 20) u84 84),Z771⟩,⟨(R u71 Z1172 71),(R u56 Z2815 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1568,Z3234,Z1568,Z1568⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R u96 (R Z1656 u94 94) 96) u128 128),Z3434,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z546,(R u124 (R u108 Z2268 108) 124),Z3789,Z546⟩,⟨Z882,(R (R Z2565 u52 52) u58 58),Z4160,Z882⟩,⟨(R u121 Z1274 121),(R u121 Z2939 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3572,(R u71 Z330 71)⟩,⟨Z605,(R u42 Z2341 42),Z3873,Z605⟩,⟨Z1028,(R u37 Z2714 37),Z1028,Z1028⟩,⟨Z1349,(R u57 Z3117 57),Z1349,Z1349⟩⟩,⟨⟨Z440,(R u56 (R u36 Z2023 36) 56),Z3663,Z440⟩,⟨(R u7 Z722 7),Z2388,Z3959,(R u7 Z722 7)⟩,⟨(R u7 Z1137 7),Z2771,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1505,(R Z3180 u58 58),Z1505,Z1505⟩⟩,⟨⟨Z483,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3733,Z483⟩,⟨(R u96 Z790 96),(R Z2460 u44 44),(R (R Z3998 u20 20) u84 84),(R u96 Z790 96)⟩,⟨(R u56 Z1186 56),(R (R Z2855 u103 103) u120 120),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z1574 u32 32),(R (R Z3262 u123 123) u128 128),(R Z1574 u32 32),(R Z1574 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u42 (R u36 Z1726 36) 42),Z3445,(R u65 Z69 65)⟩,⟨Z563,Z2299,Z3826,Z563⟩,⟨Z907,(R Z2592 u122 122),Z907,Z907⟩,⟨(R u121 Z1280 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1892 101),Z3589,(R u7 Z341 7)⟩,⟨Z644,(R u42 Z2346 42),Z3877,Z644⟩,⟨Z1054,(R u101 Z2736 101),Z1054,Z1054⟩,⟨(R (R Z1389 u92 92) u123 123),(R u121 Z3132 121),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u42 Z453 42),(R u56 (R u36 Z2030 36) 56),Z3707,(R u42 Z453 42)⟩,⟨(R u71 Z742 71),Z2395,Z3974,(R u71 Z742 71)⟩,⟨(R u7 Z1148 7),Z2797,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1509,(R (R Z3205 u122 122) u128 128),Z1509,Z1509⟩⟩,⟨⟨Z497,(R Z2191 u44 44),Z3760,Z497⟩,⟨(R u96 Z800 96),(R u108 Z2474 108),Z4043,(R u96 Z800 96)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u56 (R Z2885 u52 52) 56),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u96 Z1583 96),(R u56 Z3278 56),(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨Z261,Z1765,Z3505,Z261⟩,⟨(R Z571 u44 44),(R u101 Z2316 101),Z3830,(R Z571 u44 44)⟩,⟨Z917,(R Z2618 u52 52),Z917,Z917⟩,⟨(R Z1310 u58 58),(R u57 Z3013 57),(R Z1310 u58 58),(R Z1310 u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z1931,Z3596,(R u71 Z368 71)⟩,⟨Z685,Z2365,Z3881,Z685⟩,⟨Z1076,(R u56 Z2755 56),Z1076,Z1076⟩,⟨Z1397,(R u121 Z3142 121),Z1397,Z1397⟩⟩,⟨⟨(R u42 Z459 42),(R u57 (R u42 Z2070 42) 57),Z3713,(R u42 Z459 42)⟩,⟨(R u71 Z751 71),Z2424,(R (R Z3981 u20 20) u84 84),(R u71 Z751 71)⟩,⟨(R u71 Z1165 71),(R u56 Z2807 56),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1519,(R (R (R Z3210 u94 94) u122 122) u128 128),Z1519,Z1519⟩⟩,⟨⟨Z509,(R u108 Z2197 108),Z3764,Z509⟩,⟨(R u1 Z823 1),(R u57 Z2493 57),Z4140,(R u1 Z823 1)⟩,⟨(R u57 Z1245 57),(R u57 Z2922 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u96 Z1588 96),Z3333,(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 (R (R Z1653 u92 92) u94 94) 96),Z3388,(R u65 Z21 65)⟩,⟨(R Z541 u67 67),(R Z2222 u123 123),Z3782,(R Z541 u67 67)⟩,⟨Z864,Z2541,Z4152,Z864⟩,⟨(R u121 Z1268 121),(R u57 Z2927 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z295 u69 69),(R u36 Z1819 36),Z3568,(R Z295 u69 69)⟩,⟨(R Z593 u92 92),(R u42 Z2335 42),Z3854,(R Z593 u92 92)⟩,⟨(R (R Z964 u67 67) u84 84),(R u124 (R u116 Z2675 116) 124),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z3110 57),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),(R u101 Z1941 101),Z3654,(R u65 Z422 65)⟩,⟨(R u7 Z713 7),Z2382,Z3886,(R u7 Z713 7)⟩,⟨(R Z1126 u94 94),(R u56 Z2767 56),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1496 u94 94),Z3158,(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩,⟨⟨Z477,(R u42 Z2126 42),Z3721,Z477⟩,⟨Z773,Z2435,(R (R Z3993 u20 20) u84 84),Z773⟩,⟨(R u71 Z1174 71),(R Z2832 u39 39),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1569,(R (R Z3258 u123 123) u128 128),Z1569,Z1569⟩⟩⟩,⟨⟨⟨Z35,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z3436,Z35⟩,⟨Z554,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3791,Z554⟩,⟨Z884,(R Z2566 u58 58),Z4161,Z884⟩,⟨(R u121 Z1276 121),(R u121 Z2940 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3574,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z609,(R u42 Z2342 42),Z3874,Z609⟩,⟨Z1032,Z2722,Z1032,Z1032⟩,⟨Z1363,(R u57 Z3118 57),Z1363,Z1363⟩⟩,⟨⟨Z441,(R u56 Z2025 56),Z3665,Z441⟩,⟨(R u71 Z736 71),Z2389,(R (R Z3960 u20 20) u84 84),(R u71 Z736 71)⟩,⟨(R u7 Z1139 7),Z2784,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1506,(R Z3181 u58 58),Z1506,Z1506⟩⟩,⟨⟨(R Z488 u106 106),(R (R u42 Z2142 42) u58 58),Z3756,(R Z488 u106 106)⟩,⟨(R u96 Z794 96),(R Z2461 u44 44),Z4016,(R u96 Z794 96)⟩,⟨(R u56 Z1198 56),(R u56 (R Z2880 u52 52) 56),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u96 Z1580 96),(R u56 Z3266 56),(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩⟩,⟨⟨⟨Z141,(R u42 (R u36 Z1727 36) 42),Z3454,Z141⟩,⟨(R Z568 u44 44),(R u101 Z2304 101),Z3827,(R Z568 u44 44)⟩,⟨Z908,Z2594,Z908,Z908⟩,⟨Z1288,(R u57 Z3010 57),Z1288,Z1288⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1901 101),Z3591,(R u71 Z362 71)⟩,⟨(R Z651 u69 69),(R u42 Z2347 42),Z3878,(R Z651 u69 69)⟩,⟨Z1058,(R u101 Z2742 101),Z1058,Z1058⟩,⟨(R (R Z1390 u92 92) u123 123),(R u121 Z3136 121),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u42 Z455 42),(R u56 Z2031 56),Z3708,(R u42 Z455 42)⟩,⟨(R u71 Z745 71),Z2411,Z3975,(R u71 Z745 71)⟩,⟨(R u7 Z1149 7),Z2799,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1510,(R (R (R Z3206 u94 94) u122 122) u128 128),Z1510,Z1510⟩⟩,⟨⟨Z499,(R Z2193 u44 44),Z3761,Z499⟩,⟨(R u96 Z801 96),(R Z2485 u128 128),Z4045,(R u96 Z801 96)⟩,⟨Z1235,(R u57 Z2919 57),Z1235,Z1235⟩,⟨(R u96 Z1584 96),Z3319,(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩⟩,⟨⟨⟨Z264,(R u36 Z1773 36),Z3524,Z264⟩,⟨(R Z572 u44 44),(R u101 Z2317 101),Z3832,(R Z572 u44 44)⟩,⟨Z932,(R Z2619 u52 52),Z932,Z932⟩,⟨(R Z1311 u58 58),(R u57 Z3014 57),(R Z1311 u58 58),(R Z1311 u58 58)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1933 101),Z3608,(R u71 Z370 71)⟩,⟨Z691,Z2369,Z3882,Z691⟩,⟨Z1077,(R u56 Z2757 56),Z1077,Z1077⟩,⟨Z1469,(R u121 Z3143 121),Z1469,Z1469⟩⟩,⟨⟨(R u42 Z460 42),(R u57 (R u42 Z2074 42) 57),Z3715,(R u42 Z460 42)⟩,⟨Z758,Z2427,(R (R Z3982 u20 20) u84 84),Z758⟩,⟨(R u71 Z1167 71),(R u56 Z2808 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1520,Z3211,Z1520,Z1520⟩⟩,⟨⟨Z525,(R u108 Z2200 108),Z3775,Z525⟩,⟨(R u65 Z840 65),(R u57 Z2497 57),Z4142,(R u65 Z840 65)⟩,⟨(R u57 Z1248 57),(R u57 Z2923 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u96 Z1589 96),Z3337,(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z3410,(R u65 Z22 65)⟩,⟨(R Z543 u67 67),(R u124 (R u108 Z2255 108) 124),Z3784,(R Z543 u67 67)⟩,⟨Z869,(R (R Z2562 u52 52) u58 58),Z4156,Z869⟩,⟨(R u121 Z1270 121),(R u57 Z2928 57),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u36 Z1822 36),Z3569,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z599,(R u42 Z2336 42),Z3861,Z599⟩,⟨(R (R Z966 u67 67) u84 84),(R (R u116 (R (R Z2696 u84 84) u100 100) 116) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z3111 57),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z2011,Z3656,(R u65 Z424 65)⟩,⟨(R u7 Z714 7),Z2383,(R (R Z3940 u20 20) u84 84),(R u7 Z714 7)⟩,⟨(R Z1128 u94 94),(R u56 Z2768 56),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1497 u94 94),Z3161,(R Z1497 u94 94),(R Z1497 u94 94)⟩⟩,⟨⟨Z478,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3722,Z478⟩,⟨Z776,(R Z2456 u44 44),(R (R Z3994 u20 20) u84 84),Z776⟩,⟨(R u71 Z1175 71),Z2843,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1571,(R (R Z3259 u123 123) u128 128),Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z3437,(R u1 Z45 1)⟩,⟨Z558,(R u37 Z2278 37),Z3805,Z558⟩,⟨Z895,(R (R Z2567 u52 52) u58 58),Z4167,Z895⟩,⟨(R u121 Z1277 121),(R u121 Z2941 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3577,(R u7 Z339 7)⟩,⟨(R Z621 u5 5),Z2343,Z3875,(R Z621 u5 5)⟩,⟨(R Z1046 u5 5),(R u101 Z2729 101),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1364,(R u57 Z3123 57),Z1364,Z1364⟩⟩,⟨⟨(R u42 Z450 42),(R u56 (R u36 Z2028 36) 56),Z3668,(R u42 Z450 42)⟩,⟨(R u71 Z739 71),Z2392,Z3963,(R u71 Z739 71)⟩,⟨(R u7 Z1141 7),Z2788,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1507,(R Z3183 u58 58),Z1507,Z1507⟩⟩,⟨⟨Z493,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3758,Z493⟩,⟨(R u96 Z796 96),(R u108 Z2462 108),Z4034,(R u96 Z796 96)⟩,⟨(R u96 Z1210 96),(R u56 (R Z2881 u52 52) 56),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u96 Z1581 96),Z3267,(R u96 Z1581 96),(R u96 Z1581 96)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R u42 Z1729 42),Z3458,(R u36 Z156 36)⟩,⟨(R Z569 u44 44),(R u101 Z2310 101),Z3828,(R Z569 u44 44)⟩,⟨Z910,(R Z2615 u52 52),Z910,Z910⟩,⟨Z1291,(R u57 Z3011 57),Z1291,Z1291⟩⟩,⟨⟨(R u71 Z363 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3593,(R u71 Z363 71)⟩,⟨Z652,(R u42 Z2348 42),Z3879,Z652⟩,⟨Z1067,Z2753,Z1067,Z1067⟩,⟨(R (R Z1391 u92 92) u123 123),(R u121 Z3137 121),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u42 Z456 42),Z2064,Z3710,(R u42 Z456 42)⟩,⟨(R u71 Z746 71),Z2414,Z3979,(R u71 Z746 71)⟩,⟨(R u71 Z1161 71),(R Z2802 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1517,(R (R (R Z3207 u94 94) u122 122) u128 128),Z1517,Z1517⟩⟩,⟨⟨Z500,(R Z2194 u44 44),Z3762,Z500⟩,⟨(R u96 Z804 96),Z2488,Z4048,(R u96 Z804 96)⟩,⟨(R u57 Z1239 57),(R u57 Z2920 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u96 Z1585 96),Z3321,(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3563,Z267⟩,⟨Z573,Z2329,Z3833,Z573⟩,⟨Z935,(R u116 Z2626 116),Z935,Z935⟩,⟨(R Z1312 u58 58),(R u57 Z3015 57),(R Z1312 u58 58),(R Z1312 u58 58)⟩⟩,⟨⟨Z410,(R u101 Z1934 101),Z3620,Z410⟩,⟨(R Z699 u94 94),Z2371,Z3883,(R Z699 u94 94)⟩,⟨Z1103,(R u56 Z2764 56),Z1103,Z1103⟩,⟨Z1470,(R u121 Z3144 121),Z1470,Z1470⟩⟩,⟨⟨Z467,(R u57 Z2076 57),Z3716,Z467⟩,⟨Z765,(R Z2430 u103 103),(R (R Z3983 u20 20) u84 84),Z765⟩,⟨(R u71 Z1169 71),(R u56 Z2811 56),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1553,Z3232,Z1553,Z1553⟩⟩,⟨⟨Z529,(R u108 Z2201 108),Z3776,Z529⟩,⟨(R u65 Z843 65),(R u57 Z2499 57),Z4145,(R u65 Z843 65)⟩,⟨(R u57 Z1253 57),(R u57 Z2924 57),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1597,Z3339,Z1597,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z3433,(R u65 Z31 65)⟩,⟨(R Z545 u67 67),(R u124 (R u108 Z2259 108) 124),Z3787,(R Z545 u67 67)⟩,⟨Z881,(R (R Z2563 u52 52) u58 58),Z4157,Z881⟩,⟨(R u121 Z1271 121),(R (R u57 Z2929 57) u58 58),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3570,(R u71 Z320 71)⟩,⟨Z602,(R u42 Z2340 42),Z3868,Z602⟩,⟨Z1025,(R u37 Z2712 37),Z1025,Z1025⟩,⟨Z1341,(R u57 Z3112 57),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z427 65),(R u36 Z2022 36),Z3658,(R u65 Z427 65)⟩,⟨(R u7 Z720 7),Z2385,Z3955,(R u7 Z720 7)⟩,⟨(R u7 Z1135 7),(R u56 Z2769 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1498 u94 94),(R Z3179 u58 58),(R Z1498 u94 94),(R Z1498 u94 94)⟩⟩,⟨⟨Z480,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3724,Z480⟩,⟨(R u96 Z787 96),(R Z2458 u44 44),(R (R Z3997 u20 20) u84 84),(R u96 Z787 96)⟩,⟨Z1182,Z2850,Z1182,Z1182⟩,⟨Z1572,(R (R Z3260 u123 123) u128 128),Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u42 (R u36 Z1723 36) 42),Z3439,(R u65 Z67 65)⟩,⟨Z560,(R u37 Z2291 37),Z3820,Z560⟩,⟨Z899,(R u116 Z2580 116),Z899,Z899⟩,⟨(R u121 Z1279 121),(R u121 Z2944 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1891 101),Z3579,(R u7 Z340 7)⟩,⟨Z628,Z2345,Z3876,Z628⟩,⟨Z1051,(R u101 Z2732 101),Z1051,Z1051⟩,⟨Z1365,(R u57 Z3124 57),Z1365,Z1365⟩⟩,⟨⟨Z452,(R u36 Z2029 36),Z3674,Z452⟩,⟨(R u71 Z740 71),Z2394,Z3972,(R u71 Z740 71)⟩,⟨(R u7 Z1146 7),Z2796,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1508,(R Z3184 u58 58),Z1508,Z1508⟩⟩,⟨⟨Z496,Z2170,Z3759,Z496⟩,⟨(R u96 Z798 96),Z2465,Z4042,(R u96 Z798 96)⟩,⟨(R u96 Z1222 96),(R u56 (R Z2884 u52 52) 56),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1582 96),(R u56 Z3272 56),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R u42 Z1732 42),Z3500,(R u36 Z159 36)⟩,⟨(R Z570 u44 44),(R u101 Z2311 101),Z3829,(R Z570 u44 44)⟩,⟨(R Z913 u84 84),(R Z2616 u52 52),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1300,(R u57 Z3012 57),Z1300,Z1300⟩⟩,⟨⟨(R u71 Z366 71),(R u37 Z1910 37),Z3594,(R u71 Z366 71)⟩,⟨Z678,Z2358,Z3880,Z678⟩,⟨(R Z1072 u69 69),(R u56 Z2754 56),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u121 Z3138 121),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z457,(R u57 (R u42 Z2067 42) 57),Z3712,Z457⟩,⟨(R u71 Z748 71),Z2420,(R (R Z3980 u20 20) u84 84),(R u71 Z748 71)⟩,⟨(R u71 Z1163 71),Z2806,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1518,(R (R Z3209 u94 94) u122 122),Z1518,Z1518⟩⟩,⟨⟨Z503,(R Z2195 u44 44),Z3763,Z503⟩,⟨(R u1 Z814 1),(R u57 Z2490 57),Z4049,(R u1 Z814 1)⟩,⟨(R u57 Z1242 57),(R u57 Z2921 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u96 Z1586 96),Z3322,(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3564,Z287⟩,⟨(R u108 Z576 108),(R u42 Z2330 42),Z3835,(R u108 Z576 108)⟩,⟨(R (R Z940 u3 3) u20 20),(R u116 Z2627 116),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1313 u58 58),Z3105,(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1936 101),Z3645,(R u65 Z415 65)⟩,⟨(R Z702 u94 94),Z2375,Z3884,(R Z702 u94 94)⟩,⟨Z1115,(R u56 Z2765 56),Z1115,Z1115⟩,⟨(R Z1494 u94 94),(R u121 Z3149 121),(R Z1494 u94 94),(R Z1494 u94 94)⟩⟩,⟨⟨Z469,(R u57 Z2080 57),Z3718,Z469⟩,⟨Z769,(R Z2432 u103 103),(R (R Z3991 u20 20) u84 84),Z769⟩,⟨(R u71 Z1171 71),(R u56 Z2813 56),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1566,Z3233,Z1566,Z1566⟩⟩,⟨⟨Z538,(R u108 Z2203 108),Z3778,Z538⟩,⟨(R u65 Z847 65),(R u57 Z2503 57),Z4146,(R u65 Z847 65)⟩,⟨(R u57 Z1254 57),(R u57 Z2925 57),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1598,Z3384,Z1598,Z1598⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2436605 ok2436605)
