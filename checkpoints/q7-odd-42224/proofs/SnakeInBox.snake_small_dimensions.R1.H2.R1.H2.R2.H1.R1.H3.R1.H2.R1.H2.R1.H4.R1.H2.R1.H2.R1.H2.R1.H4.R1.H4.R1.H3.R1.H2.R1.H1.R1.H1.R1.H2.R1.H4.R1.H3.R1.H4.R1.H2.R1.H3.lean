import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 1351717) (lf 128107132035271) (lf 13429720636300764741676)) (node (node (lf 7379454313395251101828) (lf 125357211287616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 132506252353737) (lf 1007699)) (node (lf 1946329093) (lf 132503030849709) (lf 105784551419033653416149022) (lf 3227907)) (node (lf 10805813403) (lf 12953510063) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 876623) (lf 1957999)) (node (node (lf 1302673) (lf 15436636262) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 5570600981) (lf 2007269)) (node (lf 84022336846697872777953286) (lf 450611) (lf 53332622835744) (lf 3326223)) (node (lf 10671579287) (lf 17248559289) (lf 7047274537) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 100067101294636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 7315497029) (lf 132507192058031)) (node (node (lf 9731940489) (lf 15034081376) (lf 9731940489) (lf 9731940489)) (lf 3288719403) (lf 9076770979996205891734) (lf 16577781943)) (node (lf 17593863946260) (lf 30239925518358) (lf 15369789603) (lf 3227943)) (node (lf 53330676293661) (lf 4899512325) (lf 128108608430249) (lf 1105987))) (node (node (node (lf 40134926082057) (lf 109963377180726) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 1827023) (lf 508966138500743216)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 14967070931) (lf 69826908110942)) (node (lf 7969822186296669536392) (lf 105565532897432) (lf 9003074085041039229124) (lf 3227973)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 16040960235) (lf 16107233392)))) (node (node (node (node (lf 548899) (lf 94568469331996) (lf 548899) (lf 548899)) (lf 3020202019) (lf 128107668971721) (lf 130307900350637)) (node (node (lf 112711552868493) (lf 13422362691) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034107016) (lf 8265082710607389065360) (lf 679987)) (node (lf 86321931657349) (lf 106114751766697) (lf 140202833862871) (lf 3293443)) (node (lf 10537312397) (lf 17114341535) (lf 9076843046387410583718) (lf 3277151))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 1679555) (lf 69826572574823)) (node (node (lf 1433735) (lf 17047249022) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 5503483924) (lf 974935)) (node (lf 118207768879251) (lf 3691405331) (lf 141302345490641) (lf 3277079)) (node (lf 14966579351) (lf 1153027619828400288) (lf 7047258185) (lf 10200743943))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 1679557) (lf 8855513644349823500462)) (node (node (lf 11879456905) (lf 15436734566) (lf 11879456905) (lf 11879456905)) (lf 495422350444281894) (lf 123709622509721) (lf 8523833435)) (node (lf 101715094462613) (lf 64874877337622) (lf 8634112179769926238370) (lf 3178801)) (node (lf 53330676293649) (lf 97926681079912863791333380) (lf 132506789159081) (lf 1695751))) (node (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663461) (lf 62127843418185) (lf 141303419314353)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055115281) (lf 1843405) (lf 17249067249)) (node (lf 1270064574955225115) (lf 1400987) (lf 9003074083391570215076) (lf 3260743)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 15772442795) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 8560226109437932765320) (lf 16175177933)) (node (node (lf 918820095555379332) (lf 1695939) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 745555) (lf 2007251)) (node (lf 1237015) (lf 132504104607917) (lf 140202699579551) (lf 3211529)) (node (lf 6375612447) (lf 2089135) (lf 62129454243941) (lf 3178861))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 1026915284316102818) (lf 1925327) (lf 69826438324271)) (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 130304007577765) (lf 531476438915366982) (lf 8523800631)) (node (lf 100615985488019) (lf 1466531) (lf 1859683) (lf 3326235)) (node (lf 53328528793629) (lf 811075) (lf 7584161833) (lf 11274616839))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 1679501) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 123159866687640) (lf 2007277)) (node (lf 101715631349909) (lf 12282290327) (lf 57731139018789) (lf 3195197)) (node (lf 87046201075363972785569808) (lf 125907840311429) (lf 1080992019110232232) (lf 14362402902))) (node (node (node (lf 110511187370117) (lf 139650191573046) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277372964) (lf 53331750363153) (lf 9445818464107209818288)) (node (lf 1946329107) (lf 35737416572945) (lf 1826911) (lf 17248952545)) (node (lf 10537361555) (lf 532509) (lf 4353927054535982596166) (lf 3195211)) (node (lf 6644097059) (lf 44535120437257) (lf 62129722712109) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 3020201989) (lf 647245) (lf 15906676909)) (node (node (lf 647199) (lf 15033983072) (lf 647199) (lf 647199)) (lf 129204227498147) (lf 14698602707) (lf 1859795)) (node (lf 47832447000599) (lf 132503030800529) (lf 1843297) (lf 3211535)) (node (lf 423355959239458838) (lf 1581121) (lf 7584161895) (lf 3244399))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1053962173398220994) (lf 132507192090855)) (node (node (lf 5435957257) (lf 139651399532616) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907596) (lf 119311441748167) (lf 17114783975)) (node (lf 1253401) (lf 303125) (lf 7181492323) (lf 3277089)) (node (lf 18143888220177) (lf 1859779) (lf 128108608659657) (lf 12214255623))) (node (node (node (lf 40133852209157) (lf 139649520484396) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 778319) (lf 508967238281003088)) (node (node (lf 10134659219) (lf 131955757547606) (lf 10134659219) (lf 10134659219)) (lf 1958063) (lf 549490837693284378) (lf 572024230805094494)) (node (lf 119309428007049) (lf 106115288719513) (lf 468429893160960036) (lf 3326269)) (node (lf 123708011454623) (lf 1630279) (lf 8255283307) (lf 15301927012))) (node (node (node (lf 110512261177481) (lf 12885549120) (lf 110512261177481) (lf 110512261177481)) (lf 101716705222821) (lf 101553901283135817486237712) (lf 974947)) (node (lf 1946361877) (lf 91880723694654925561987088) (lf 53332690001951) (lf 1157564758318907584)) (node (lf 981871590655615122) (lf 1581239) (lf 4353927053985891008550) (lf 3342667)) (node (lf 15235063971) (lf 468418346611146760) (lf 62129722466349) (lf 13892780056))))) (node (node (node (node (node (lf 286725) (lf 131951596797976) (lf 286725) (lf 286725)) (lf 24741763391523) (lf 128107668906183) (lf 16175177963)) (node (node (lf 86321394720901) (lf 126456722931776) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 123709085524113) (lf 1007667)) (node (lf 237589) (lf 106114751783081) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 10537361557) (lf 12953510047) (lf 9076870068535266394310) (lf 3162463))) (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 125905424130211) (lf 876635) (lf 62129856929895)) (node (node (lf 1433745) (lf 16107044931) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 671812) (lf 2023543)) (node (lf 84023517438318590189256710) (lf 417827) (lf 6510215200) (lf 3162391)) (node (lf 1302683) (lf 17248559281) (lf 7584161893) (lf 3187075))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 14027432133) (lf 140203773485287)) (node (node (lf 10805715085) (lf 15301640271) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 9076798002144061472918) (lf 16577650871)) (node (lf 13745371906056) (lf 64874877435942) (lf 15772475619) (lf 3309863)) (node (lf 35736342700049) (lf 6778626117) (lf 132506789388489) (lf 1597575))) (node (node (node (lf 79790579942186610048679940) (lf 12214460470) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486285992611741450374) (lf 1958095) (lf 132507192107241)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (lf 62125695688745) (lf 14967070875) (lf 572024230805094494)) (node (lf 7969822190145161576584) (lf 101717040758936) (lf 9003074085041039229092) (lf 3342661)) (node (lf 106113677861009) (lf 127008023060679) (lf 15906726115) (lf 17046683655)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404707) (lf 128107668906121) (lf 15906726061)) (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 8855446076609906966672) (lf 549504032302579762)) (node (lf 85772108734610) (lf 97318390276241) (lf 123710025162911) (lf 3326211)) (node (lf 720662262378037388) (lf 1499311) (lf 9076870068535266164902) (lf 3293535))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1794253) (lf 62129856897071)) (node (node (lf 1695903) (lf 13422420040) (lf 1695903) (lf 1695903)) (lf 7315234853) (lf 557076) (lf 974903)) (node (lf 100615985504407) (lf 1499315) (lf 15101272273) (lf 3326231)) (node (lf 1826975) (lf 565315) (lf 7047258153) (lf 10201653272))) (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 15906480325) (lf 9372026984762365821102)) (node (node (lf 11879587985) (lf 16107044943) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 119311441666201) (lf 1702429936633856090)) (node (lf 119307280507029) (lf 12416639143) (lf 1876069) (lf 3309873)) (node (lf 87045020344130017658339344) (lf 125907840344261) (lf 1080992019110461640) (lf 1105999))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 22542605918217) (lf 62128917192781) (lf 9445818464107210014928)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 1843357) (lf 17249067233)) (node (lf 1270064574955216914) (lf 12013887643) (lf 9003074085041038983332) (lf 3293511)) (node (lf 8265006124671624773776) (lf 1646665) (lf 1071986469458690218) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 2751766533) (lf 8560262138234951729288) (lf 16175177901)) (node (node (lf 918828891648401540) (lf 14362001475) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745468587) (lf 679955) (lf 2007219)) (node (lf 17044108140563) (lf 132503030833297) (lf 8265145767599913156766) (lf 3227913)) (node (lf 2080595991) (lf 2089119) (lf 7047274597) (lf 3244397))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 1026913085091496068) (lf 1794243) (lf 69826438291503)) (node (node (lf 5435957261) (lf 125357748158536) (lf 5435957261) (lf 5435957261)) (lf 130303739076749) (lf 531476438915366934) (lf 7986798679)) (node (lf 118209782145171) (lf 1466515) (lf 6913040483) (lf 3178785)) (node (lf 35736342749209) (lf 1614019) (lf 62129453998121) (lf 11275395112))) (node (node (node (lf 1630343) (lf 125355869110316) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 1695823) (lf 62129856946225)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 1433771) (lf 123159866572952) (lf 17181868268)) (node (lf 101715094446217) (lf 16577388695) (lf 59930162274341) (lf 3244349)) (node (lf 88521357631641) (lf 1026932878649893058) (lf 1080992018976014504) (lf 15033171975))) (node (node (node (lf 110512261111941) (lf 12885450816) (lf 110512261111941) (lf 110512261111941)) (lf 468396903785332744) (lf 62127843385361) (lf 9445818464106941382832)) (node (lf 172051) (lf 62126769446953) (lf 53332690034775) (lf 17248952513)) (node (lf 14698127515) (lf 4362444829) (lf 4353927054535982596134) (lf 3244363)) (node (lf 3615787041520735256611) (lf 468418346611163204) (lf 59930565189677) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 6778363941) (lf 745549) (lf 130307497500845)) (node (node (lf 647215) (lf 15301640259) (lf 647215) (lf 647215)) (lf 15772000427) (lf 14430134419) (lf 1859763)) (node (lf 30238650327059) (lf 132504104607889) (lf 53332689952801) (lf 3244303)) (node (lf 10805829783) (lf 4362477601) (lf 62129454243913) (lf 3285391))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 25841275035683) (lf 1679437) (lf 140203907735787)) (node (node (lf 3288604689) (lf 14362001487) (lf 3288604689) (lf 3288604689)) (lf 1062944631225090188) (lf 9076798002144061571270) (lf 17114783959)) (node (lf 18143619768341) (lf 3355738132) (lf 6913024035) (lf 3326241)) (node (lf 35736342732825) (lf 1613893) (lf 128108608659625) (lf 12214919222))) (node (node (node (lf 40134925950981) (lf 105565330604086) (lf 40134925950981) (lf 40134925950981)) (lf 100617059360931) (lf 909391) (lf 508967238281003056)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 1827035) (lf 69827176611950)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 486445941139210276) (lf 3350935)) (node (lf 88521223381137) (lf 56630687899719) (lf 7449960547) (lf 15435874311))) (node (node (node (lf 110512261243017) (lf 13893107776) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160357) (lf 132505178579145) (lf 974931)) (node (lf 1677893637) (lf 91882494582086001678942224) (lf 69825498701855) (lf 3162371)) (node (lf 1286173) (lf 1581231) (lf 128108608643239) (lf 3178833)) (node (lf 11476983971) (lf 119310502125765) (lf 59930162339885) (lf 117657945423896))))) (node (node (node (node (node (lf 286727) (lf 139648178307096) (lf 286727) (lf 286727)) (lf 2751766563) (lf 128106595147913) (lf 132507057873069)) (node (node (lf 95117487743109) (lf 131954281152576) (lf 95117487743109) (lf 95117487743109)) (lf 8560118005452542083208) (lf 132505178546321) (lf 811091)) (node (lf 172037) (lf 132503030849705) (lf 123710025195735) (lf 3260675)) (node (lf 10537361549) (lf 17114341559) (lf 9076870068535266394278) (lf 3211615))) (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 12175328519692063703106) (lf 69826572574827)) (node (node (lf 1695889) (lf 16107724912) (lf 1695889) (lf 1695889)) (lf 7315234859) (lf 671764) (lf 1040503)) (node (lf 84023517546408279781031942) (lf 417811) (lf 15101321433) (lf 3211543)) (node (lf 14966579355) (lf 141300197695665) (lf 62129454227529) (lf 3219847))) (node (node (node (lf 73735) (lf 11543273516) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 1712333) (lf 131407411994799)) (node (node (lf 14026940557) (lf 15302516836) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 9076798001593970114710) (lf 1144050110474928310)) (node (lf 17593863946248) (lf 64874877435926) (lf 15504007331) (lf 3260715)) (node (lf 53328528744465) (lf 5167947781) (lf 132506789388457) (lf 13422362631))) (node (node (node (lf 79791760533807327459983364) (lf 13893025846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322024707295297670) (lf 1712209) (lf 141303419363561)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (lf 62126769446959) (lf 1843419) (lf 17249067247)) (node (lf 7969822190145161560200) (lf 105565532782744) (lf 8707908163813707907236) (lf 3211591)) (node (lf 123705863905425) (lf 7896134315035445444742) (lf 15906726059) (lf 17046757502)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 6778298403) (lf 8560262142083443769540) (lf 16175177957)) (node (node (lf 112711552835717) (lf 1695811) (lf 112711552835717) (lf 112711552835717)) (lf 1342097980676988962) (lf 1728595) (lf 2023669)) (node (lf 85771907383428) (lf 132503030833321) (lf 140202833862815) (lf 3350935)) (node (lf 1302559) (lf 1499295) (lf 9076870067985174806694) (lf 3318163))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 1925325) (lf 69826572574767)) (node (node (lf 1695919) (lf 13893173320) (lf 1695919) (lf 1695919)) (lf 97318390292621) (lf 1761367) (lf 8523800679)) (node (lf 118208171548823) (lf 12282388643) (lf 15101206689) (lf 3162395)) (node (lf 1318945) (lf 581699) (lf 57731139051561) (lf 10469212167))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 13758931085) (lf 9372026984762097385646)) (node (node (lf 14027071633) (lf 16107823216) (lf 14027071633) (lf 14027071633)) (lf 1450159) (lf 123709622395033) (lf 2105589)) (node (lf 119307817394327) (lf 12416639127) (lf 59930162520133) (lf 3326257)) (node (lf 87046200935750735069642768) (lf 112713432342661) (lf 1080992019110461608) (lf 1695879))) (node (node (node (lf 110510650499205) (lf 126456051843126) (lf 110510650499205) (lf 110510650499205)) (lf 26940786647049) (lf 53331750395921) (lf 9445818464107210014896)) (node (node (lf 1677893651) (lf 139653412798566) (lf 1677893651) (lf 1677893651)) (lf 62126769446957) (lf 1679517) (lf 17249067201)) (node (lf 87421711769747) (lf 11946770586) (lf 1892455) (lf 3342663)) (node (lf 1335331) (lf 44535120453701) (lf 1941613) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 6778331173) (lf 8560262142083443769480) (lf 132507057627309)) (node (node (lf 385041) (lf 14362894422) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 6107619411) (lf 2023651)) (node (lf 30238247673875) (lf 106114751733905) (lf 9371954918371161129118) (lf 3326217)) (node (lf 6375596059) (lf 17114259615) (lf 57731273498697) (lf 3309933))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 1026915284114751620) (lf 1925315) (lf 110620845065368920025317422)) (node (node (lf 2214731785) (lf 126457259802696) (lf 2214731785) (lf 2214731785)) (lf 792728653582860428) (lf 531472590289027094) (lf 7986798647)) (node (lf 6715326495144419672198) (lf 417829) (lf 7181475939) (lf 3211553)) (node (lf 53328528793625) (lf 1630403) (lf 7047028777) (lf 11543085063))) (node (node (node (lf 1122313) (lf 126455380754476) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 663631) (lf 62129856716849)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 1433767) (lf 1794139) (lf 2089087)) (node (lf 119309428007061) (lf 9076626847213796245654) (lf 486445941139456068) (lf 3277117)) (node (lf 106113677910169) (lf 918844288368394372) (lf 1925227) (lf 15033491552))) (node (node (node (lf 92919001391241) (lf 13087801408) (lf 92919001391241) (lf 92919001391241)) (lf 468400752277372936) (lf 62128917192721) (lf 9445818463007429755056)) (node (lf 15944596496389) (lf 62125695639569) (lf 69825498701915) (lf 17248821441)) (node (lf 10671579283) (lf 368669) (lf 4353900032388126785574) (lf 3260747)) (node (lf 11208532131) (lf 468414498119122952) (lf 62129722662989) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 6778298373) (lf 876621) (lf 15906480301)) (node (node (lf 9961593105864873607174) (lf 15302418532) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15772016811) (lf 14698569875) (lf 1728691)) (node (lf 47832446984211) (lf 8855301943827497287824) (lf 6510329936) (lf 3260687)) (node (lf 1319071) (lf 4362469408) (lf 62129454243881) (lf 3309935))) (node (node (node (lf 13221666949) (lf 131952670539816) (lf 13221666949) (lf 13221666949)) (lf 30239321546787) (lf 5436448837) (lf 132507192090799)) (node (node (lf 5436088337) (lf 14362992726) (lf 5436088337) (lf 5436088337)) (lf 1062946280693858444) (lf 8191327264458147414166) (lf 17114783927)) (node (lf 13745439023113) (lf 1499191) (lf 15504023779) (lf 3178789)) (node (lf 53328528777241) (lf 5167980613) (lf 132506789404873) (lf 12885426183))) (node (node (node (lf 22541666230281) (lf 12214362166) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 1712335) (lf 508967238280806448)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (lf 26941189365801) (lf 1794259) (lf 69827176611934)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 125909316706469) (lf 3178821)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 8255299691) (lf 15436144742))) (node (node (node (lf 6198790635083801870468) (lf 117660629778496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447385737) (lf 114912724066449) (lf 974899)) (node (lf 1677893637) (lf 97318524526761) (lf 69825364451415) (lf 3187075)) (node (lf 2214830101) (lf 1581215) (lf 131407277777095) (lf 3211601)) (node (lf 15235080355) (lf 128106595147973) (lf 110016382146554406048989228) (lf 123155503644696))))) (node (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (lf 55528088969251) (lf 128107668906181) (lf 15906726117)) (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 132506252353681) (lf 811059)) (node (lf 86321931657363) (lf 132504104607919) (lf 140202833862875) (lf 3285391)) (node (lf 10805813397) (lf 17114341551) (lf 8781695141208057757862) (lf 3244383))) (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 1695949) (lf 62129856929839)) (node (node (lf 1302663) (lf 17046683715) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 5503483924) (lf 974951)) (node (lf 100615582834835) (lf 3691405347) (lf 15101321425) (lf 3227927)) (node (lf 1302679) (lf 141300197630113) (lf 62129454227497) (lf 3277179))) (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 30239724199971) (lf 15906513101) (lf 140203773485231)) (node (node (lf 10805715081) (lf 15435874383) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 123709622509769) (lf 8523833451)) (node (lf 17593863929864) (lf 531454995955236886) (lf 15772442787) (lf 3309867)) (node (lf 53330676293657) (lf 6778560517) (lf 128108474212521) (lf 13422878792))) (node (node (node (lf 79791760605864921497911300) (lf 117659958689846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 53331750395977) (lf 132507192074417)) (node (node (lf 14161240211) (lf 131956697071716) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 1794205) (lf 1153061708850118878)) (node (lf 1269787) (lf 1466539) (lf 9003056068993060733092) (lf 3227975)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 16040943787) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 3020234789) (lf 7969930299079227113608) (lf 132507057823917)) (node (node (lf 112711552966797) (lf 1597519) (lf 112711552966797) (lf 112711552966797)) (lf 1342130966160048171) (lf 712787) (lf 2007267)) (node (lf 85772108734596) (lf 106114751766673) (lf 140202699612375) (lf 3178761)) (node (lf 2214846487) (lf 2089143) (lf 1908841) (lf 3342687))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 774711505958748292) (lf 1794255) (lf 69826438324327)) (node (node (lf 927837191354318982) (lf 117661166649416) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 52232641372183) (lf 8523800663)) (node (lf 118209782161559) (lf 12282388627) (lf 9445746397715736690848) (lf 3244315)) (node (lf 18144022470681) (lf 680003) (lf 7584161865) (lf 10470088732))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 88859811120685952352403462) (lf 1941709) (lf 9372022478413690945710)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 123159866687688) (lf 2105581)) (node (lf 119307280507017) (lf 16577405111) (lf 55531981545509) (lf 3178813)) (node (lf 87046201075363972919820304) (lf 125907571875973) (lf 1049465172316979368) (lf 14362001415))) (node (node (node (lf 92919001325701) (lf 131953610063926) (lf 92919001325701) (lf 92919001325701)) (lf 216195324652584968) (lf 62128917192777) (lf 8892402629997261095088)) (node (node (lf 1677893651) (lf 139654083887216) (lf 1677893651) (lf 1677893651)) (lf 62125695672337) (lf 123159933714588) (lf 141304358904033)) (node (lf 10671595675) (lf 532525) (lf 61029808136231) (lf 3162443)) (node (lf 2617548835) (lf 44535120453641) (lf 62129722712165) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 8560262142083443753096) (lf 15906676941)) (node (node (lf 647185) (lf 15033172035) (lf 647185) (lf 647185)) (lf 11611234467) (lf 5839151123) (lf 2023635)) (node (lf 30238650343447) (lf 132504104607913) (lf 9371950412022486253726) (lf 3162383)) (node (lf 6375596055) (lf 1144019870683611294) (lf 57731273498665) (lf 3211631))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 1026915284316102788) (lf 1925339) (lf 110621361574202983892762670)) (node (node (lf 3288473609) (lf 131954818023496) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907620) (lf 531476438915268630) (lf 7986667575)) (node (lf 7896026205551422750854) (lf 417813) (lf 6778806307) (lf 3244321)) (node (lf 53330676293663) (lf 1728707) (lf 132506789404901) (lf 11543830572))) (node (node (node (lf 22541666164741) (lf 131952938975276) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 647239) (lf 62129722499121)) (node (node (lf 3025491222364862709779) (lf 126458199326806) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452263) (lf 8255168603) (lf 69827243663455)) (node (lf 119309428072601) (lf 106115288719529) (lf 486445941139456036) (lf 3309885)) (node (lf 123705863954585) (lf 1026932878448541828) (lf 7449976939) (lf 15301640199))) (node (node (node (lf 110511187435657) (lf 109964048269376) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277356552) (lf 101553310987325458780586000) (lf 1007735)) (node (lf 1946361877) (lf 62126769446929) (lf 69825498701911) (lf 141303419248833)) (node (lf 14698111123) (lf 173727132516380) (lf 4353927054535982366758) (lf 3293515)) (node (lf 11476967587) (lf 468418346611163144) (lf 62129722662957) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274378863047984037892) (lf 745551) (lf 8855504637150434525356)) (node (node (lf 1187975) (lf 15435874371) (lf 1187975) (lf 1187975)) (lf 15771984035) (lf 981902380672499858) (lf 1108019663920054450)) (node (lf 47832447049751) (lf 1466419) (lf 6510329888) (lf 3293455)) (node (lf 14966595743) (lf 12953526449) (lf 7047274569) (lf 3342703))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 7315529805) (lf 140203907735783)) (node (node (lf 5436219409) (lf 15033172047) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 9076798002144061571222) (lf 16577781975)) (node (lf 18143619768329) (lf 30239992635415) (lf 15772459235) (lf 3211559)) (node (lf 53328528777233) (lf 6778593349) (lf 132506789404841) (lf 12886007872))) (node (node (node (lf 40134926016521) (lf 13087719478) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 1695943) (lf 508967238012370992)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 62125695688749) (lf 1794203) (lf 69827176546398)) (node (lf 7969822190145161576596) (lf 105565532897448) (lf 130307497435301) (lf 3195205)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 4501501009324950700074) (lf 16107044871))) (node (node (node (lf 7379382255801213173892) (lf 123158187999296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 132506252353741) (lf 1007715)) (node (lf 204821) (lf 106114751783085) (lf 69825364418591) (lf 3195139)) (node (lf 144131132739452940) (lf 2089153) (lf 135805324288167) (lf 3244369)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 13429734148749316948012) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ad625084a295670f644ee470d884a1c3439d4aa5954a0272558c51d07da12c2557c7d109e212f2556c53d0d7e1632555c23d03e52aa6310858c954f02740e58aa58e2e1e8c39949398d7e24e2551c60f045215aa550c6210cd92a7e07f8804953b118422e852e89870eec53d44bd897a1a5c2614a9b8d7e0f8c2614a9981fe129254bc111152b01540ae4a93847209144ec88548e3b1e6c38e4a91895e15d2547c44509152a3623a82f50cbd2a2e1008a289513080448b4a0d8d4a2832543c21510a529e653c84aa950b0c844904a838d521aac4334927890a249a540c08703150f5e1d983d694ff07a44c24a7d86ba0ea253dc48f094529e61dd856a94ef069c0744a758116089c15d44a18d0a12842ac4565845214f42b24a73822226a2538c5990b5e22d2537c4dd09b612ea4fbc6a513ed29b61c18381015d29ae10d820f107124c649885b50b3e20ea498c931105d29a63d985b50f8d299e0818a1692bb0c544ae4a65890614ba531c12f02c5298624783db0969297e34686e694bb118c22e86728ad715ac347856494b7123c25a4a5988de19824e9c07313a5295e08884f1097d2956350822b0ac5294e11082970569294614b81fe892b125427984b0949f1e8c37d800a8ec31e843b04a4d8586196a525c07b050d29261dd84a28e271e843894a478d7218fc2c145e5876e1a4436984dd0bc9291626084c3093214523bcc7790849290e10a85a704ed290623883f692bf0d5416a895e947f1a642c64a3d81ee051a51dc0ff028d28e624783bf094d28de03d8412946b166c1e08a330aea15c41248623122128ce29c853b122128c634084a4945f045c08a8702945b085448b4a0b877e282a515c46f07f128a619d86890949289e08c86b706890bfe18782ff015d1d2617c8749013928960de85228e331c6404e4a238a6615c2510c21b1289287e07b833a943b023c15d4a1b813a1dec3d18716943318744f54a17891e129250ac2e704ed284e2db856293fb03e44fe4a1188de148a507c13306a9283635588708ee71dcc2124a0b8a661552504c12f098116961df85a50ab5281e11c8270940b071c0a04a03820627fa500c5590d0a129a4ffc3bf095527f60de89f893f70eec25549f980c2051a4fbc6a711d927d62dd856293e703fc25349f181fe0cea4f7c3170ce927b62e486748eeb1a9c35588ed10e204bc4b84707884a1c1c3ba49eb811e0af24f4c0610285279e1e7856693cb19fc2ab49e38cbe0fcc31083d90b19278614d82ba938b14f42dd89c493bf08ac14285630ace112c01983d49267075c49949dd8b6611bc1fb49db825e0d524ecc53d0d7e0f8c2dc858892431ad449049d78b760a024eac04700920d1a11bc597048a09c2118c231002208da2f2c44f0bca10e206dc0db09be05e24e9c22b0509067e0cf80cb015d274609684be939f18ec4e6c6030cd5272e31c85430b05141628289c9893212ea4e3c321068927161118562860b0c14057476f8a7e1582183c31b060e02ba37ec6fd0ede10924e1c12f07c613024e0c629137f13dc36f49bd8a66155a4ddc3450686047412582490e0526e63d286fe936f0bdc4dac4750cc126ce1f485c107c926c62f082d90c9526be1f189710d3216224d6c0b7016a0e724d5c1a509c614524d4c48f0965269e1fa80b907e51b8634484a68dbf1b8433b86de934b19f434186dc9347021c4cf41df83ba077c43f4991861226424c6c4cd1319268624684be933f0e2c1c680ae86070c0c4cec2d5050d266e314865893331bb4369499787c613124cac7710849264e2e08882921b0e444864991844209fa4c7c29706d926360ef815c93171cac212870d8e1a1de24b1c37b12c5262627b86dc930f0bf40574985870e0e240574983850e07d41444981860a0a1a4bfc30d04520a224bec223050925ee48b882692f318642b149778c1a158a4bac30d0c2619d24b9c25905091da63cd876892e30f8c35f84c092df2514440496d84a20cb41aa496b803e25a61d983b50825259e355896586420d0a4b1c37d015d2586166895f833a02ba4aec303015d256e2fb8660846b0a2414381f50469256630986d292af1054209844307ad255624086f70ce9254e35d84be92a317dc2d1855a929f168c2ac494d929a0c241868884929b210c18b885692971a8430c86d2929308a42e38282928f0d74184827e928b14cc2c985589287123c25349418dd621fa3a2c79b0e8924fe18b86728e471e8c391493d8c56188c49dc09d084a1c643d28770927314f42dd8584926f13dc28f49358bda1b4a499c1e5015d24c62d088b4925f027403387170f461c3a496c6b50ae61a1c1a3492b810e0af2494c76d0e4302743868720924f021c068492583f60992491c1d903d202ba490c2450685247e1dd84a692071ad4481491d863201d4143491b8422155a381c00b013a1bfc3d287188e03002c381870092331264262491786420cea48ac5330436155a489c3c31223002c21287010f421dca487c487063219ca385c00b0e1a1c2a486c393015d242e04e82fb0e931c5c3d1874892130da415c49078b7e09641434905877e128a21ac435003d240e122857312031a1c1a148ff823212d247ec24b0c5615ca47dc11f09f223e62598689068923de235852291eb21b42cc886e91e723cc472859911cd23ce2d1859311d523c643585a310dd) (ReplayFast.packedGroup 6 0x2e0621e84aa96ff1e7431b4b7d8c32239a5bdc2f307392de61db83b90d3d2dde005875696eb115422c852096e711042554b7188d614725b7cb450e3a1e2450b850096db1bd437988e096d72d142804b69875e0eac2534b258d7e16e45924b6796ca221c374888496cb1bb437988ee96c71bfc3c2850096c30bc40e1839c96bf06cc0cb814089b3124427a84d896bb123c2498b5b937204925acc719160e1bfa5abc1910db9073e55281ce96ab116c22c86d8963b198432d846b16392d4e31686da96a32d1c2ad83c30ebd2d3e2038562969720cc5a54aa984722aa25a6c5f50ee52d2e009801d00361e6a59ecb3d08f12d2631486ad0db12d1e2f785350aad2d1624884a49687197c28d86de968318942f7865a967f0f2c2dc8560967b1cac3c04b3b836a050259cc3a907060bfa582c87b16092bc60098af0950f083c5434b37808e01140a14b35877611942084b3387b218842c14b318a66165c2ab4b2f838e06ec40d4b2d90ca0074009801b10592cae07c84a496530b541314b278b06162416b864a964b0f8c29e89d90b060b5c32582610bc207d42b14b2381e604144884b21877e156258fc47108ce2c4a58ec6250ebd2c6e29e86610cbe17b431085610b060eec1ec83f293131abc4c44ad78d5a2b5a58cc7090ece0f7a58bc6b5048a165c58b43fb87f6162258bc5330ae92c561df8a00962713d427d893a962301740e28146961f01842d98276947f28fc26240d78926045406b4b0d909a215c3088af780262bda585c2f504ed2c2600d87a2960f124c2524b05803a006c0098810960717dc2d24b01813a1e7431a4aff8c1617aa57ec46b12752bee25e84bf00a6126424d801d076d2be627883d909792bde00d801d0f192bd634c84ba95e717b43304af1803a006c3d249a189e22682577c06113b92bae1208aea95db13c428f4aeb847a28ba574c45712520f8251ac6b90c86160a519c8dd0b5620da0d0c1a101be04da4ddc087056926ce32185430bd526561958297044209440ff869506aa04ac1c580af00ea0c2c13f4925897a12fc35f83e691530ccc1988432914b01dc24280d091430c8c1928700913b1a944fb825d0f4122661878962912b0cc41b64891900e085440e45878b0e1a542c5488f82ee10ca445c293052e1e0c057485f85720ad4302860f003a004c11948478d6a26ea3bac4cb0ee9007e3f0801e8fe71f5442f47ab8f561fca416c7bb108d20463df882c8f5f1f4440847a78fba1e9a3d2c7af0f491e8e3ec87a28f431f943d0479b8f661e6a3c6c7b70f191e2e3e3878a90eb117c4d944398f9a10e23adc7cb0eb50ed602983b48f87014449243e988be0fa21f2c45f07c90f9e22f83e68f071f343c143e188ae0f821efc45707bd0f7622b83dc87c30eb41f043df875a0f7a1eec3ad07b910e63e18438803b007421c4013802610e200dc01b0871007e452801e90bf226400f47f38fe6007a423c85f003d20b643a801e9023225400f47a79142007a3d2c811003d1e8e44e801e8f4322a400f479b905a007a3c6c847003d1e2e445801e8f07224400f475b911e007a219c433003d0ed61da801e876f0edc00f44298852007a1d9c3b3003d0ee61dc801e8eb31d6c3ac474d8eb61d3239dc75b0e751cc63ad87308e571d6c39547158eb61c52212c78d084902763c6809c80171e3400547778f1a1e2a3b5c78d0ed51c163cd87048e831e843a047278f421c9a3b3c7a10ecd1d7e3d289948dff1e9437f47518f4a1d7a396c7a50ea11c5e3d187168e3f1e8c396471b8f461e0a365c7a70d9510963bb8424813b1c7c04e47178e2e0272384c71b0139002e384800a8e0b1c1400549bb877a28d2359c6b3137528be0238a2e93bf004c4ef48fb8d6e23ea3b8c45b0ee126c61d88a3292d3118c4d847758d4a1dd24abc96912ad24be022892e935f1afc4d748fd8d6a23f22b2c5bb0ac9278630589e0939f1ba44e74ae78b2626f24d9c3b5136525fe2e2897e849f01241274121808e0482126c049049911e622a847887930eac1e4463588b618d231bc45b0c6d140e22c85028a0311642804067808a019a032c04500c9018e022806287c3012c1f043df80960f7a1eec04b07b911de22a8476824b011c0924123808e048a547c45d151d067e230819e87ab0ecc1ea4081809a020203ec04d00f901fe026807e89131174244448b88ba122a09bc04f026d04d60278134924b0b44492426380a2098a324c4630c910986028826084cb0144132451588c2145224fc3b7093d0f4e1d983d28c97118c325464d88c619322a4c3b90a91145e23085168a27118428943e9876a0fa21f2c3b507c9193e231864e87cf0ed41f340db8306036a4d5c46113552b963148ae38a6615ca570c6bf07c6160a51bc3e3146d2b7e394871d8e3a02724dcc00b13721c9256ec4930d152b6e34a868d0ad11bfe37f800a95b301ac13f4ad78c521b6a56ac5ab0b62239a569c299056d2b461df855a92c3032c4b0473d8a8207fa37dc6870aad087e005821f0df61e8c39e4acf8aae1a1c19d430186260c04057492780ee249a566c4f10db91dc621286350ee21e943cb4acb802a013c006804d021a056a564c7e9042a1ffa563c445089e19c2562c0ff14512b0e0758a28958301bc0ad4abf8c1e15aa55ec4910d152a5654a8276957715ac55685d095731a342c64ab7877e)) (q (ReplayFast.packedGroup 6 0x7400d87a08bbf195c2ef44e18356138428a417782ee0ccc00c843719920db2223c5c7079e3364223856a8cab0c5432a4cf78c320af256cc22715b1331e64d8cc699eb13dc27a8c1093a7171c4e94cc784b217046634cf38b8216123b7c5c70edd33c66158a6c984316ec6104cab8c0e1b4a160c20d05810f9602983e48b2317dc2c8459b8b3618a46554cef893604cc2624ced88e207242914ceb88e20fe2674c4f713121a0425841a7834e0d52673c1ab0989339601e83d499c7044452d4cd3885a334a670c5f70436164266fc04f00a20d5266ec28100620a1a66dc30b00d6089c1444cd980e60f3c2084cc7998e0a1c03c8a6c99af1ab431986da99ab01cc1158288888f111c2454cd3886e13ba668c6210b0d333e43e82ed109d333644182ed10a9332e1f1841299930b4c1504cc7809a01441434cc589f61b722c8c5330b22155a661c6ad15c9330623184610dcd32fe2f0864e997b14cc2c885728cab01e414445df95fa19542ef4cbb8b0a100c2c64cb98a8618e42c64cb7865a09741aa402f82be00bc0b14cb5865a0ed2659c00f003208ca658c28101920a1206fc4370bce0db406f8178941f0cbc5074caf8a7a08ac11183b50b1132b64748a0311712bc640b8af099570f6c35784f70ae219fc36c4ca98d4a1b7249fc6f3127d162e35f85c107c6162a653c2d305aa07fa652c6191331328e3028ad284d709ac1a34745894e1a142aa42c18aa62eb424884a6851f168c190891706ee03cc08287530eaa1c043a28b47047a14dc0f9827105820a3a650c4f50a3d327e11c827e993b11bc28e4be38a6a2f8a64dc31514d905f60be8522993313d428e497386b625ca64bc35b0256058a64ac35b120d066e0b2819b02c1324e16282c30ae532463788974991f08343804c8d8b6e322e29e8c898d421582643c6390a862b824f5c6390a861612226c30d13d5024e0c58451012500e601c844d07a930963508c249543177c2e48aa0990b02dc05c86609907077453e410f89b6043c3734c818a121bbc3734c7f8c7e1ae40d586e698fb02e405a852098f70c845134c79848208f4381426b84d6050a09ac1a9026931de1a3857502220f642604c758a1212ec25e849b18e7069c09a4c71877612342514c6f89b61452530c6b502322982636c43d127531ae358896498d313e4279893a98cf169c10a827098b3167462c4c658c5a189449d4c63805e00ec1424c6188de166c4cd4c5f837a147a62ec48d0949316e1de83f298b318ac32f4c5781aa048262ac5910d5a18a45114ae58b222b92629c6990d2a2822628c46f0a41313e22483d6989b146c32f4c4b95ae19fc2b84c498caa2bf436386da988f0e7436f8989036e18b431286c915fa1472622c4bd03562912617cc2f0ac130f63638c3c9887123c2584c41934a0d0a5a6c5ef169930fe3148ad70dbe1b1c5894c3d8d9224ea61dc8a1067530e608884bc986f015416d827e986b150c34f4c338d921b6257ec47515f92cc610a8b30986312cc3408988985f00fc1ea45b388de16cc32f4c2d8bee196a324c1c70739043e1c386488217042c007810e9857078418a83a8985308141098b7796ee0dda587c2eb161d309e47e8a2e984b18343694c23844a08b421a4c218a7a16224bbc5c512ed307e0b18161183b076c0864c1b8cf6123c24985750dfe1d941ee4c1585a2305260cc21d0675305e35889c6982b07ec150430586320c12609c3bb081d30461ee8c0f8ece1dca606c2150ab124a62b98571048624a2605c5f50bde2442494c92907b903d6240841680af015c07a814698131a0c36d4beb8be62faa603c29f03fd3016196832f0765300e19383290dfd300627b851c96671abc2588b330db12ffe2558b45077a24ea5fec2d704c12fee1df85ad17f315545fbc68509452fd6099849b12e12fce0e285228bb7176c345493d8cc2196c23a846b12792fc6348856097df0c3c4954bed8926129a5f5c535123518f631e867097d3063c0cb851e97cf0b1c162827093f314d42aa49e993d2063c4fc4be58c761b9a5f1c7730a6e1c025f0c7ad101e24ea5a9cb5312752f7e3b98767127613fc1ee4bdd878e085c50045fd8bfa10943ca4bdb8922128a5ecc6310db52f5e16d865a828b06d408b814497ab189436d4bd380c20fda5e8c455179f116428e413d827a09ca5e6c3af0756128a5e5c9d50f711dee3bd8476972314dc5c84bc98a7a16e42b1491f81d6247a5e3c8c311361f5c49d49978d7e265a5e2c6230ae1080e101823d04e12f0e1a18aeb06892f061ee85748a8315042b44bbf8b860f525dec08b00812eee13b81ef04e92ee60de8140976f0b1c13a4bb5840209da5a8cb4716a22ece2fa875e976303bc0898140975f1e5c31b4bad8bea17bc2a987790e16124c07784a69437196c33082c7143611da5d5c6210bd52c265d18b0897532c143088884974f01740dc8146974b184c30e8ba09747183430b8ba1919a0074009801b003d2c2647388c50c2200740098b0896fb184c5be4b9f8d5226a25cec8570c1a214a5cdc8210c1a20725ccc5d30b052e5e10a833a972b0bac1798842972708545674b91840e155a5c7c4750cbd2e360df8522963b198458e84750e312e2e138802504e92e26023804502892e1e37686f511c525064a08886970b2e1447786f111c52e1637586e911c12e0e22a845b0cbd) (ReplayFast.packedGroup 6 0x28fe35f8a3e96871a642624b2389da139c00e4a5786ba26e654c87f8931f0a9c48b498785b219324bdc1a7071602ba47fcad51079217e07f87fe8f2b09146824349842a23921a0c3490cfa0d023bdc65b0dfe2d1c5f38bae8eab03fc5164615891e23fa2a3c6870cf20d0a212ca570db90b3e167864a85672f3407986fe8563293c38741a196860e7209fc0170022263c42f813f03420a5c00b82b30572226415d822103f20804008898f0c3607b430a8961059a20f446587df11460c7456a80c905620e3c47786a509da00742ea85eb0c421b6c341867f0d920cec2ab8559020a03cc2208910856321bc1af86ab122e03ac07f82b11005068600b8011131e0a5c159861b0c2a239a09fc0170022263c14b82b30c3604fc1bf838f072624344c380b1034220e4461889b110221ac42f82f30d560aec10089c712ca0e7469889168343005c09f8331052e243405882b30726261c1b6838f06fe00444c782a310be0aec15c820103f20b6c4b080c906be0684413897b0d5603ac07f87e90563056c11bc111138d06860bd81a10f7a21cc147885a8343068435386ab10da26cc5d541a1873a168c5c184ed003a26cc2f5862109d6060c11b88691a4216cc0ad816510c2132c0d0423784e208dc48b89c7113e34c209fc0170022263c14b82b31a56005c008898f052e0acc30d82a305b61d540fc82b1164616c409f88c3113623a43528bab0baa17ac31086db0cb6197c364843f084a1e54300413f8a8e2c8c2d880170022263c14b82db0eaa0ac40fc82011a5a194419881ed0ef6229c3f1836d059a068c694833d09da00742f586210c9a34bc1ce8277031e04fc514810501e626e462b4d2f8b6219441ce865f09d62b1437c88e3100a1b4c2d9851b0d2222e45cf89c311b51dee59185b105b61d54100854704ee0ac40fc839d135a1dec3108d2e9a630414079818f18f134be14b80170022263c2f58bab89da00723bdcb83168e1a9432d8cf50db62d0c2fa867f0d9215641d583bf0dfa1dea591c0170022263c14b82b30c360b6c3aa82b1044207e410081ed106220ac3d88839107e168c3528b4709da00742f586210cb61b6c2fa86830d922c8c19d4755802e00444c782970566217c15d45479a5a005c008898f052e0acc30d82a30662221c440836d0346261c414885f05720b6c2d186a510e621e40bd8215168e13b400e87550a8e2eaa3aac65b0db617d436487070eaa0dda696c0170022263c14b82b3113234ae42f82b894a7094c5284987802e294c1858986994f245c43649bb91ca28b4436461b844a186c15d461586620a5c1b681a30566005c008898f060226ec30a4895906e0bcc470461b8c12186a159c297002e00444c78331011e021c00e8963121a151c44a81a3133e0e5c65382d9056617aa4ddc297002e00444c783310442294c4dd808f003a151c44a8ca7034602ba42fc61d0c16007230ac2b90c2a217a30dc61b003934a61668899072d349e22786d29a4b017c520498f82e622a44c742c181fe3064160833a81df03bc583473f8dfe1cfc1274bf18b862fc268fc29f112934662d483bf0e892fbe04582bc956f1bcc27584e709da346468f8b2d0d4221ac5f78ab703ba348255bc6f309d613b468c84e7165a347c350886b156e2fbe10082150436209c4208317056e2fbc2f386710cda17242444ab79a3e348437986a110d61a4c27384ed165a34643dd88651452258c18d8c83104e348c2d58ab710c1348e4528485030a19c42f3836c9a432b143f64d1f8de6346a5dfc5690ac611245df4d1d84022b1268dc6d31a3313b42738d178c062cb268ac213040a1c02689c4f7096231f41ef80651a231c543b64aa5954a0732687c9a512412946198854504422942686c3210d6a09141a34d0386da06ac6814d0b83561452302c29b0c0a18e42f54bf18d322fc267ac5a30cbd33c61ae807502b5312622a8c4896a71ac45a94a1b8092286a60dc3af18352f7e1d68bde995f0eb46574b5d875e2d724cac0171329270e36189c281af03bc06b4c078a8e301a677c45f08c6161a623c4f7188d2d665b48b5896a72d545a945df88aa177a5ffcb6917fd286e5c18a1a96df11645b7493d970624f2423c3ab108d306e3428c1a97bf11645ef4cd5864227c258fc459163d1abe3578ce8821f10dc0874c6588b6319257ec45515f931a622c8c6891f31adc47c4c79809231e2589c4591625111e1158446998f0d5c6634caf88b233d25f0c35719e12d760238b5c93bf20545f0499586b626524afccdf12bd274e4e989de9387132c4e14c598b7632ba56cc2e318b1113630a844c81af0ca406b4ad38c122b4a505c30b15b116562ca8a0a991b171c66a4c818d763202504c6c31411284e29e8a1292ef1a844bb4c078662301a26cc6c909b12cfe29e8b3e95d3012c5744b0d973a2c3244ec89d1419283e3618a0e990f1b0c6774ba58b7a321a5d1c60d19192e763058ba4970f181c5d14941970e25025becb7d173928d62a18a3495ef213457b487580a621d21f4c05307d10f9e02983e695a708945694cc991a2004c6644d09899a03d25e2c49109261c2c5e24d0783f6098a5e2c76d0ef20f745e24d058b3a0bcc1384d0385a60e5a28bc4db0a2d34061b78858964314cc2ca8b2099ff0a6c1b64cfd8c161b4a67dc119177133e623783f299b304dc0b14cc991a2))) (q (q (ReplayFast.packedGroup 6 0x135c3638197153a295c03f8201122e26e406a888d0f9204e40918725020a1bfa03fc0ab02220a3c464862908c2117c25e8d450ca202b444687c9084e09fc140840b0b9601fc264806f11820f5457e899b0bda15a456d8b4280ff22b402a80ab111a1f2422980a50ff201fc08a8021184e1c2c23987790cb211041fc4a5794ae02b254ec0ab05b60e8c49a865a906720cc055888d0f9223044c484f70d021b1c36486df06f212cc3168865023e2bf428e47598eb20dda51fc46f0cbd20ce2758a67102d1f362378c0088631c2c3b6442f81fe285a056c0ad10650ab635286ab1a422342147c45f08c2118c51f40ad967a219419080ad12422322056c28f0862213430c86a1055a21ec21786f511822cf443280ab06fe234419086ab04ce02b4456846f0a3a13dc69f88bc815b02b45e485b9044a09846774431851e0ab443d842f0dea230459e8865015616c4231837f11a2117c175820f04e208e412288c9155a33bc45e85b909ee3274456428f855a21ec21786f511822cf443280ab0b62118c1bf88d10d56117c4628215145a1f34464828f109a0bac2fb8c67148610c42ab86610472008c298868508de163435f8d1311790a3e46282a3051d1f361228ae4851f2cf443280ab055a28b410a888d0f92040c147443186421aac3e6442f967a219419086ab085e1f343fc442f967a219421786a1153a1b4c48b86191a6910be2188427085e05ec59e8865015616c415684630ca222343e4845f118a085414782a305d633842fb861f18ce23242ab86d3047214c455c4a9d81e6041454e88c102722cf443280ab0b6222343e486a10da617b430c884d05d6083c5dfc2030cc209dc527846f08ea1c3c032442f953a10bc21384ee953b0ab443d842f0862109c2758a9d15e2132453388bc9733040c2524b3d855a34f252ec75306ed289e07b8a16855b289c4328a5d055928f6347858c855b02ac17985b1055a23041cc82670ca222343e4845f08a61184231838f177e234437c81a1188e18a445e88c9025e2cf436184bd098a1b4c26586990c322e62156c0ab05e60ab44604a27944e29744604a2781561aac19082f3111a1f242298a2711a234fc62388bc944f289c46283210d56117c2318a850686232411c853d0d721632513c0ab0d560bcc4468453145a319c521802316f6271c4d680d5036e31e2503c0eb1459262e3898064919b14dc0f9488b83f609823e6cd3f144e22f23c1c1bd147902ae4c58a07119a1174231866f0cd61bcc37888c110f60b6c05582ad8c921fe2055ca07119a1174231866f0cd61bcc374887b05b610bc05680ab0862109c5df830d10660dc45788397073a0cac0d682db08be11743e682ad03160da40b882bb04021e0c51488c50b5609dc250805509460eec69642ad855a06141b647cd8f9a02ac0528109020e036c445836c998319fc2b94bbf9a5e21ea4c5cd39131629762178431084e13ac5df498b918234e46a5898b10ca163c4668a07111a114c22e846314ba19c436982db061a1a343508833198223144688215145a305c6358277020a03cc1ce8be9016a31e252ecd39119a352c4c58399015a02ac37483969317117c230898b0402297464386c30f06231456287f9025e131425e848d099634ac2514b3d91823514088812f0ff2281607f8a048f0708b4112878294bb262c46688c11a52234419e88bd09ee147c0e388c1117a13dc4668a5d0a3e07240db8b3d1a9b1a0436e4b3d8a3a08044668a5d096628a453d8c57087a2ac459e498b919a29744608d2911a20cac19e8a071a9a22f427b898b0cd21b4c35088c50a3e147453d8a17091e2e7c54c81c9036e0efc1e18b3d18ad262e2178431084e262c5dfc37115e1262e50382b7052e0af427b88cd111a114c045878302e2262434086c70d9212cc0888d510ff2041c07486990d222efc25284a317d2231462b83c3131535460e3851e9a9b281c3e6845f085e02ac052843108c2109c643837115e2354415b8d4d0579354650388cd0cd20c3436988331a8a1a8409788c50ff2353e10a8ac49a9b022c4454d298d7a34a26a5cd2f1a71352603287130e112bd657a858c9a8f05c41a680e89a8707243904d39940e233422e846310f6350c41983171a712fbe1138bee9a8734f4432887b140e233422f845d08c61bcc3388d430472091446486d30d1e2ae26a2c45f08c21a3434884c49a870c4442682db0b1e350610782709a7f117c230846312420d0c1a288c90472044451f4d3d86f221ea69dc20f158934e637986709a6f0b0c1394d35841e2132699c20f14512ebe34686d2940f10bc5c38a0694bb1a8c3528d2911a1281e4668a0714ba17b42178431161a2ebc4624d31822213125d7c2110b1e2ebc2de8ad111592ebe1088bae98eb1aec63a4a0794ba23346988d330de623142f6845d08c619cc16d8311109a08445038d351191281e462884d042216ac5034d3595ce2312699c42f14ba34c45ce887b118a16ac2f6884d04220b9c57388c9140f281c6774d31885e2e1a54ec1e715392eae10a827294bb29742178b9c94bb20cc466884d14ba1bcc1b7887a94bb2134466845d08c634bc43d831714ba19cc46285bf175534be1b7884c97572eac4644d2d882234ae1df88ac9a531ba46604d21871e21925d7cae711912eae2f6821b15cd29762e2831714b92e0e1948115068d) (ReplayFast.packedGroup 6 0xcb412e869f0972162244ec12f0fca0d6c12c85bf18c629123bac6a50eea23a410a802f11de2c9c55c88050d52236c506812f0b5a1a9435488db141a22e42de8bf5174a26bc27484e500262272593c6a51572201435488db141a04bc3f286a31aee20fc1ad82590b7e318c5934d778d4a221c35288e9042a1f9455c8805141a11cc08188230b5a0dbc45c88591aeb0c4c40b4c0b86e2208a3bac6a5005e23bc35288870d52236c50686a30c1a1a842318a13044a3402231c53d0fca18345d186a1142600fc3d08c05190100be35288870d52236c55c88050ca200bc26584c911721be41b78463120a23a2231c6a5181500be35288871572201435488db141a04bc35184630eea20fc1ad8259005e29165078355065a1e823bac6a511d20bcc3ba446388c614643528a45110d118e3528ab9100a1aa446d8a0d025e1a8c231883f06b609640178b27926631d41aa44638d4a238c32886f9110e1aa446d8a0d05e616c4231825d13b222e423786610bda2c9a6b9cd6d11d12c9e35086d28eeb1a9455c88050d52236c506812f08e603ac0ae80551485118e6b986a5110e16c417986510d4a2ae440286a108c622e423789350cc1118e29e86a50d52236c3f28a0d0d461dd41f18bf50b720edc2318b269ae71a9444386510df2146450a4d71863619d26b7c44907a907560f181d5015d35b610a85ac9ad704245de49798d4208a44bc4d6980361eaa6b3c1db015d359633d8679094e0ce42ac4d638026006c00e87a29ac30a6c4d94d5f8c6e002c3ce49a3900e268c4124d5d90a2182c5f04ba9903a214c273813f0c162ea2483c305120d0c4e189892783b6249a6adc66b1ab3033c3364d578c3215a26aac22d0ac5354e0848b788e1b1c340e64d5184ba16224bec25112f9352e115808300813516084806902c934fe03b8d389a7b01dc0574d3983b60592665c2f30b65241633d890498c701bc1ad825906aa332c63188c502b5274e2dd89d2807701bc0178161118a00ec13f45ad8cf216b2668c23907b2334269ac10710211ace1b8836f1a4e1b4c41186b310b116b61df85ad0ab134be0ed8816984f131c6134d2d8dd61b9a43ac58d10ea1612695c6430a861632694c4eb1015348600a800d0f4d344e416808b044e2784677c4e709da2cb257cc11115f13376303856899971a6c12c858919ba31d2663ccb511ce16a445b4cb58b5e168c4594c9b84b231d46104c8189361a7a63ac32f19693116263852e984f0f8c63a4c118026006c00e87ae9817252c42c44638c0e118a5f0c01b002600743f94ba98036004c3d14b0f841e2c3a5cbc5b50b5622ca5c6c013045d2ade55b886e9687006c00e87a6967b006c00e80130f4d2ce61b8881e964718fc6404afb933e213a572c63f0b7a19aa55cc67b15312a762de8a4694ff00743c54a6d910a180c5d44a578b6a16c445b4a498c2211ec3354a458d4a28561b889b991c613ac41149a389ce182c5a5499f841e28524cac63f0b09263611f81f2930b29ac5438824826b04d425d407f80fe2c8a4bdc07f12f5258e03f8cc692bb01fc4ae461b80fe186a09fc07f027d258603f8c9a92bf01fc5f0493380fe3112182c07f0609248e03f8b38802701fc009401b80fe006a17fc07f05fd243603f899491a301fc57d489980fe226200ec07f0039232603f8a6c918b01fc4b048c180fe243245ec07f14fd0c0603f8300915b01fc4af488d80fe29122f2c07f0bc90c1e03f830690f701fc4d1486580fe24ca426c07f124520ce03f8984902f01fc4cf47f980fe258a057c07f015d1f2603983cd19951ace273860b199119f64d584be80db01b41e6847d082d159621c8b7888e719f45cb4463879e322a230c5430c09117e029896a88bb235430c884e88a7126c6a342ad822202b6195835481570efc4f9407f855a01fc43d836f109a11cc45e80ad08be11841b888170156231435086190aca08a41c786bb10ca0c841a28111098a1a642468a490ad102ae23980ab111a1f2422985a308ba118c25486890d0a1244249833b183215541068c0a88c711cc22e80ab0b4622f403f887b111a114c1df83c3078e22b435983350a9e08342a988330d16118c46487f910ca0e3c46886c70d92304462a47f98156223422f845308c20d1408884bd0996131c3fc88c1136e309a231c0ad08c6162c11c825912ca2192419c8ad117a02b4055888d0f92114c2308463091a2f14464858b132e08e412c811106822192359c3c7078602ac2d1888d0f92114c19d8b4711422d143b9445d917a02b422f845d01fe0ce419b87f90d660eec1df88ad099601ec20746b38156168c45e80ad08be118c4a28559119214c435f858d047209641a1886488e7123c2518a170776040c40b80ff0ff20414075807f10f602b4055845f08ba0dbc19b884d08e621941c788d10aca23141df88ad00f6104420785c1099a23244e088c08acb02ac328894b09d61be2239c3bb00fe21ec056888d0f92114c1a2811f08e62314114861909d615ac2b288c10b8e23244568ced0d6511ce1a2811f02220eec05680ab111a1f2422f845308ba0efc456807b082226342e088c111921acc213c1c908170bdc1ce428f8172197a140ca49008101fe03f837f11a1029623a8b8c80ff20cc45e80ab06f221944e38965022208e41478d45119216643148ad70496092436f867f0d02)) (q (ReplayFast.packedGroup 6 0x197c4f085f5046611dc010898b0efd118e1b8881b06de214409f8733065620dc36088b1099e16d4256812f13ee205c0438463073a0b6c44a8613057a24241008ac30315118e1b8881b06de214409f8733102e02c43e988bf0272118c0c88b570dbe2694340862111a204fc3998817010e0cec075818b06d2139c2768be10a862bfa231c463039a1b7c36e87390d021c744688be68e67005400687f288c7073439c87330e3a1c6c28086c9168a1b6c19c8be684df118c26583eb0ada0cf409c826f16330dc44118d8310311c8e22b8b1884df118c26583eb0d820cf409c836f04de1f9441f88db10b230d440b838b027e1a3c350887b01620c4c4748ad511de0854179827104ee08e465d86210c96197c4f08233142e00845bd8065036e146c3878b9f0e46315a137c4cb07d615b419e813904de360c41a426f82720cf42b683eb09963614360826f16f624dc6c5c13f11b20c4c6c4c817002a00343d7426f8c0a361c13784570d5e22ea6c3c3ad0d5e224a302c0470096296c3e7426f839206dc1cd83eb0ada303c302826f0672085425588d50776354a137c3eb145209bc138810500ca1c4438782b304761c5a302c5ab0b62235446c853d09da0fee30284e7182109be13782770472163c2d588d50a7a0fec6a94c0f89ee26243578a7b0a3a1b1c36483df087a303a6c2c36f109e360e27b848f173e12c41ef876d0e56147c24781b71573315c252446388c61b041958ab89b031c24170839c9af3354c5dbc44919350fbe27b8ced0a3a147c233839b036e262435786df187a0fbc5db4ab986e2133c40988070b6a35a440e853d0d421a7c24c8ab906de202255ccd53089213ba231c4cf157220fc45c85b51ad223a436086a108c61be44778bf58da611bc6bc4ab997ea1b04267812f0d2627dc348838d157205540838109196e337c1da84330a2a131255cc6a11b0204fc1188ab89b031a44349812f0d8235f466f815b102e01a4060818b135605c41da84c49afb1a8434886931a8e35f43d1878b0f3635fe2d58d689afb1a84347800d102e020c54182010462139c27686d10026181414d8cc7057217ac16d8621034222dc6b288e697eb133c0978bf502aa041c0848d7c996f1b0465b4d7d8d820cac0568cdf04ba2de26b6c61305712fd65fa84cf0d820cac2298d6d0a8a097409f8ab90d3e08c425c8aad134e24162db86f9120935b6140832b0d822de43c5879b06de29a43c68d6f1aa61e8c6b4c2151acb0efc55a89fe9aa72e8c6a8c6f912950a06195800d09ce13b40098543050200fc69682310c0a0a6c37c860b120a17aa696cba30c0e1be436944538656114a688c1b70a3d2fd6267812f06562fd264dcba30c1a0f5401f8a1297eb1b0466f89c906aa056c12f825d071a02bc03480c117ea2de2640c35b04b21b042df85890d360d540d3814f120d0b3e2c485870a860b3a4e4c14d139130d619586c1027e205c61a81071aa530d604381db027e062c27384ed02e2127c5bc8c350025314e08381090f5d2fd60b8818a85031b0434f8817091a01a404182809573097454ecc0700fd2a561c680ae950701a40418a0d808213b41e949f782ae27260ed88ac8267126c09980e91356321a33ec32f093604cc33e80e8934f15146a84969806200fc208490592d21b4a017c02f0d4e1aac436838f13ed144626485108d4705c4074406d87ea269c031402f8d5628340178ab90fda01b441387bb0d46216c376838706ba07541c4895d07511a8e50686ab0d4600bc541806d104e2ae43f689c910c22414435853d0b7625e4522c36f1081274e1b8880a9393132c1f1807b0b8228dc51a841508862cb428789c88caf1a4c34d825913a6326a2d6c4ed169516962fb821b0b4911ce1f983f907c23444031406d8cae00bc03686ed070e099c35586790d460e14522886b0b5608542398103101616b42ab88610bda0f8c67789b3111634aa522c6a112961b4c303884119de0dd44054953802600746b44657805e01b41c28a8280db01b401786ab0cad01b6640806d148a132c5fa86ab141a21ac6b6886091a30ce4252406d805e1aac0368657871e216a288c5091a5a190c2848953093213a400988d080db01b401786eb0d561a8c1b885110a121b9c321838f19de202a288c6a909d62062036c06d0a2222042d5865710ee0efc6b246578a2221fc0368881042a16ac52286a910fa1aac42d812f005e19e41f18a9b18a613c454e888508e603ac2ab851f0a3a06b432b8a948a2301b401786ab0cf2283443585ab042a11cc081880b0aae0dbc2f68511108135ee0848d72956713b4009406d99022fd443f802f148a1aac42d806d10ee1aac42d812f0d4a2acc4428b6718492ace33d846f094a284428e80eb035a13c40ae84bd00aa2aca6bcc5ed0c322e543304bf5805e1aac506837106de202c42086190a233584677406d825e0f8c4e18bf50b72276454d8a350932014412f825d0a220edc057806d002535de08480691ae7076c0ae4c81805e0e3c5414b278dd6252a522cab90d561fb4506c38f005f28343528ab9100a1f940178a4507030e040ea4a458d4a221c01787e51572201450683711a5e208a44ec6a10c3215a4112822d0f421dd61978c80805f00bc1bc8a0c805f1a9435488db1572201450686a3005e23bc44e883f0eea132c45c8d7308c714f42db86a108c6) (ReplayFast.packedGroup 6 0x2d4552415986560564118c36f10a1056636189f709960e2c09f826306aa05540ac845307a21fca0fec1fd181607f4118883f049e23b462384ce98c713b46644c4786de21643f2881717770fac46787e3027202c418986f911de252c1798b7b11d206dc10a8a4318ce251401382431a9108c60fe883f049e23b42d084cb117235a419588e90d421b0c1b7885909ce13b4664853f0d3e31c444e41fd865608c40fe813917752fd627b86af0a3e07045f8c81f07b6204a25bc047009612da5ddc4cf07d60cf4561860519d22c6457fc4f7173e0cf454ec457091e13dc36f8633153a147a561c37110312ae61b78af6953b06dc0e4887a846307f426783eb067a04e4118813f0c0a1dfc35784f7091e115c36f8b9f0a3e06dc0e4887b0c66361243dc71d094a1ca462b423183fa133c1278231107620d41b78825138220f41898817002a00343cd4231871a07f4267824f04620e2c2a4887b0b8613dc4c486810a3e06b40ad8a8781d6129243dc77f10f613dc0ad8a1d835a147a43dc10702120dbc3c64549809a34f2118c24f071a07f4267815502ae0564118838b0cd215246c385c30d5e13dc02584570dbe18845408a1d06d20a6c0c584e709da10e443d4a1d871a0db40b98a1c95030bcc6234a1d8d421a3c1c58b9d0bd62874057831309da004c00f4a1d801a10e41198a1c8acb361c357804b08ae311a2a4c38d071619a41a785c30aca1522334c01502e22a0405745c391ae16842e1454989ee15222b2c3690536062c27384ed011615922a4c3e906da05cc24f869f0cd2182c30c85488cd31b4c0c286f914f6147415c83bb08ca19a420845c391ae362c1798629034108c60ab8155049e0e340fe84cf04621a446a3838b0b8508c60ab8155049e08c4267477f86de213a118c38d071608c46a385c386de213c42a878d09ee1abc24785a11382003436f856f10ae02bc04188a505b623441384231891a1a641b7884b109e211442a87b509ee16845cf86dd0dbe12c44e0867f0c6615bc42b82310696214c5438559078609cc1388be9016e30f21a5c60d0b86158a118c231045e0f3c3068bf083fb0cac1a5824f09960f9c361835505aa098c0fe877e92330dc4403477f803224620fec6c306960d5412782d504c607f439cc13f07a70dbc41241fd8d860d2c1aa824f05aa098c68384cb12621b0c4e4835503fa08e426583e7027e0e341b689ab098a1a4406d815b00aa09cc3bf8a8686970cac26583d306e2201c1a583d309960dc44038155049e0f9c099815902ae1e6c1e8c00d07ce1b0c1c6838b015e020c0c589ab098a1a4439c83d087a7055412784cb07ce04cc1e98a9d12331b0c1c6898b052e24641b64a9d87a6132c1a5c13f069607e43508231153907e61a58a9d046207e40fb877f802213b403f83d50cad0f4e0aa824f09960f9c099815912621dfc1e98a82923326ac48c817887a70e341c583d295070dc43d243d393160034057808515060104399844907a51cce30c894b0e660af2541c98b045a0dc4528c8131ad220724c5c36f06e220223bfc155049e132c1f3815902ae1b0c3bf838d0d221314482c4e70a291dfe1f3813312621b0c1c6838b0ed60f445bc878b1ad21e8c1b7878d0c3235bc2b484e709da14fc21c43d187ce00340578a830106062c02089ab02e60da41e884c500261a6430385630da617ac33285d08ed71ce4117823316f235bc27384ed087214fc14d86568e73003401b803f031626ac0b9836909da131400986990cae08c430582b90da61cce18086f88caf181c36985610bd6199437c42cf85b221d2137c4f7173d093e127835b04de221c43f82cf101a195c396c87d09ee096436082ad93121a0415684b28caf0d6c12c86c1025e132c1aa88770cae040c4ff8880859f09bc43f8887049e0b3c43e84f706b6096436080ad0e5704445cf42cf86b60964360812f0996283c1aa8cb710ee204432b800d021201bc631888102b616fc462888504fe08041138b03108509be167824f0faa0d6c12c86c106de09bc42884cf015a294440b85c1024e336c3f944b986b60964360837106de202419580ad14a2337c4bd812714161e92167c24f06b60964360836f059e1f9442c80ad14a2205c0938a0b0f410b3e127826f06b60964360856d067a04e426783eb00f617046c28973050e089c18682fd06160b3c0298c75034e02ba137c35b04b21b0409780ac849f09bc414824f050320341ba8843020612ac51483bb042a354c440424f82f609bc43f88871052093c14084cb126e21f2231c4fb0a3d0a06137882910ee16d46b48881099e1b04195853d0d421a7c24d84b908c6014412e83b702120a02231c6a10a7a2ab44828588849f21fc443856d067a04e412783eb099621f427b848f19d22e7c1ef818f0eda1cac55c424f90fe15b419e84cf10ee12b42da8463012a02ec02f8d251776093c13a446390fe21dc2da88871ad2220429e84cf0d820cac23184fb0dbe1884350869f0972160c2db86f917ea2212231c5b50f7a21e46b4888103961cd439c872d0e3a14f42da86a106ee1a7c10782dd097209c45f382390b6616242db888484df09bc231424f849e0f843b5874288c7238c41b86c102720dc41b7881b10a204fc1c5873308c6205c1f584cb01620c4c0438c3511c2225434786a10b6223745218c67047232ec310864b0cb6)))) (q (q (q (ReplayFast.packedGroup 6 0x31bc25f479382720cf422e8081029203ac067879310f7314c09f877e8f271b0c1a7ca310dba13c462e84be810302041a78111025e09bc43e434f8102033c1a78793101a040c53384a510fa12343408acd097d1e4e3df856d019e183c099887713ee21f2307c38d071602bc2a48d7288bb33a427b8b9f096e2a72040c081027233a427b84b715fd032e392823f0dfd02062b680cb106a16841a68ac3071a02040fbc1db06de213c09f8d8881032b0c41a80cf02ba07dc4e088af01021dfc6b482a311aa11742b580331add02060268ac30b9e17443bf860f0182022c04041f780aa0804018827705ce213c1c58669027e1eba0f5c76d07b9032e43d838d03ee04bc36180cf111a0f641b88793049e208455e815d03d60dbc06580c3150e202255ec56d025e1b0c067888d13820f9a0fbc56d025e1b0c067888d07ce19f44e0815d035a07ac06580c303ee1e4e1b885a1100d07de1ec8793076a07dc1b8836f049e20246b688208f270084100837106de093c4c58793045a2072504c69d18ea282254ac5330b2615d22b3c6a10acd2a1e30982bc90f7033c2b6813310f60e344e0c38b0a9121ee361812f02ba074c0ed888d00a62cd23c9c53315ce15c42ba894516ea18bc02483ab078617fc3c9879111421bf43648abc86a30dbc42b424f8c52312a0a6c67f15ad04ce09783e71412138425e40cf8266221c12780cf029a236c1f488ed091e0dc42678823150e0d42204c8ef19c223a2110c22104fe0bf418580ae86a3221c03d8409024e0d44203c7a1121a34021a8c12b00f61f941ad844711d2101c1a888ef19c2216466d8227015e09541424351825601ec1ad830506a20a1a203c5c9080e23bc6708859044e2ef2204c7e506b6056c1c5866e829b132c1f3812f06b60dc44118a950d8604bc0a6429f8792128a0a7c25504fd05361ad8c0b06560e2c1c68cdf015d04ce099887f049e033c14f812f024e05340a784cf08a6102443f4447879e352c2238305191910263ea835b06de21444868817010e0c2c3f980d10812336a14fc29f10f6270422982d582120b524e0c90d046121ee3ea835b099e01ec0ad838b08a619be6058c70853f0d6c36184cb12da0f9c14f832b08a621ec16ac1070fe50a7e19582d508a504ce067835b049e04cc3df829f09e213dc43e86c3025e132c4b683e7098a321c34e848d076e21ec5cc429f82660a7c088812f173e21f214fc1330cde2034623829e924f3534258466f8266093c44180cf188e21f4267823580f61efc1ad86df13821884442838b0b9231f41c68305015e249c11a84850c1a19ba63ec06f0212302c0ad8c7183a602ba623c24f09960f9c36180cf08ce311c5cccb991019311e1ad86c30656337c1c5838d015e25b4605887b1a692ca60d68b28981701d40ed815a9777074c6b3487b82120b52099c0cf026621ec02781270256093c2658111150605344524a8384de235a452ca8309ee01ec1ad838b015e229446c85990c5213dc1ad8ad70342094416d8ccf047209fc48682270f5d2a0e1ad8a83166b0e2c0574a83973e229446c86290dbd229603d85c9060a22944c18289006e1eba43dc1330996093c19e813915062b0c43d8b38965324dc561487b891e13dc49b81b7039207043d6881509661b7c319887a9507033c1ad813300f62a0c0ad8109020e03ac2658b2909ee1ebc486877e965328c436e4a838266132c0d681db03a627261c580af002a003400b89370f5d04ce127813301d6133c09786c30daf0f9c2528467891a1a0456684c482670cac09942518cfe1b5c2b94133819e0d6c267812f0d860d541288239049e0f9c09989c9150601bc0ad81ad115a02c40618b3908ce0dc440944678b3e147c29184f109ea13ec23384c5091a128c1dd83ed077e01042ba8577045614e43198bc69393133c09783e706b6272454ac10702120cac3618cdf06aa09441db8433098a0e3428a49c9952a133a16ac12f0d860d6c66f8355139204cc12882d502b601bc03a83b719ce02ba54ac32b025e1b0c1ad8cdf06aa272416a815b00ea2a524fbc3db19d125a62738be08c1f183c18082bc92132ca40564905853617aa3b5c0bd154d170e63e827684c70eb41d7889309ee12c20a5cc3d0d15033e067814b101a098c14fca6710f9098e406824f0d8604bc26583e70206129424684c502b3136c685414b819e20a412788830b4204e40a5887d10fe221c27b817b067a2e7c50b851f0a3a2fa462b80bd0e4e1cdc0e5414b9052132c43b8d69110205640a5884283fb074c0c5414b899604bc361832b071a04fc1c589f704c6139c1aa851502aa052a0acc4cb025e1b0c414820f06560e344fb8a2901d624140a5c4ed06560e3435083e70d8613146438699091a12642518b050776181c2b48657053e1daa067c24f02b2013c0978127029605340fe845307d20dbc4288817027e021c3f9818b09ce13b400984cf0c162784189822d12121734067896883fb07f46058159025e07f4088826f158507f60ac812f009e093c0fe883f06de216447688171776133a0fec159025e04440fe826f106907f60ac812f022207f412784cf04de170a0fec36f04de213a0acc24f03fa0564229c37110350566471883711be16843ea838d02b20fa41b788510716205c267854906261be44708895129618a446e85cd0cbe085459a894487a3) (ReplayFast.packedGroup 6 0xb64057807503b6241c0b2864b0bce060c1b6415384b21b041ad815309ee0ab20a9cc350efd00ee12c86c106b604bc0ac8a0f12da00ec1da407f80fe1a84346869300220d6c067815312fe0d4c0fc807b13ed0d4e097815906aa0f6411c88a482a701fc350868d0d26004406780cd02a613dc346835b0d26337c5cf8111071a0e2c0578c7d138201d40838c1e82a723541ad8cdf088e0e2c457838d077e02bc0a9807503b604fc6298164819b0d6c55e810708bd01fe03f86c3019a00441ad81f900f62b0c27b80cf1265033603f80cd0022170c03d835312f927064e089c9809a05822e1c0110b8613dc5cf8111139225f22e1c6c300220d6c06788af13920efc2cd897d02a6013c09f8c530b85033603f8011019a272603a804d102d0336361869500220d6c067859b019a13dc5cf811112fb00441ad80cf02c6076c0d686c3071a27223d7c38d02c61cae1c58d66819b235427384ed1822181c36986f90b8a29544be87ae80ff033c008835b019a01ec395807f13ef2b0c27b8933973e0444594816280ff00441ad872b025e033c056823900fe05641ec88a5952a2ce2395c011019a01ec1ad8927019e166c22f844709ee0d6c03d838b071a02bc0ed872b02c5111e1ad807b0b36229446b40cd819e0f9c0ac844700220d6c03f80cf07ce056449380cc82a7235c510884e819b0d6c1c5838d015e01d40ed859b02ca058c07581090222054c06684f71861033645788d7109e167c1df821b140101fe008835b124e033c03f893313ee0fa44bf807b06b6171c4be841508260f3c4b58c05024e058c06688ac93ef0d6c0678abd0aba25fe1b8881c8abb0d6c49385c706b601ec0978163065622b446280cd191a0a2420b810d0aba037434f4933819e0f9c0ac844797ea2b0a0fccac306e207e203fc01106b6249c067807f00f6166c22388e508be22961c5838d015e076c0b181111149117e1ad812f157a05644b681090769111e1ad807b0b36171c4be896b08be04241f4819b088d249e02780510159166e093810702c1117e55e81590212041c22f407f819e0f9c0ac807f11aa23944fb88b28acb0f6c493407f80220d6c03f8d51089b08a42e2897f089a2afc03783d480ff033c00883e702b224cc37c807f0da6139c5388b8680ff287403f88eb199a159203fc6f91a4e1b4c2738607170e01fc009801b0b361e2a50ec8d9115e235c6678629147d24ce2e2835b06560e2c66f838d015e0c1403a81db13060a240b1822b024e2de2446c94b10f7349c36984e70c0e2ae2140c53f0bd507e65f88ce883ef150c4824159825e24ca0a9c32b027e337c5bc40118022033c0fb401182b220a40088883050205643df80111106033c0a9887d09ee205c0fc80eb146226220fcc1db173e04440ae80770f2621da0a9c38d10521b0409781f9111a03ac084810702a60ed21a7cd791aa105661a7815901d621ec50b8ac290f721ec39cc0eb142d0d3e09786c302b203ac067834e869b0dbc42a415982b20d3441a84f7019e26a4088838d0716287439c882e943b13dc3c9c48f156229ea1a6c159019e07e448c415986e205620fcc32b03f21e4a0acc01102720d340ac836f101212b419e881f12120fac58c4159869a00445288011095a287427b80cf0e561b04195838d02b2337c4e0415989ee2a0c0268158950704fc2568c35102e076c0ae80771af9294619e813919d2115c256826309ee12dc6c285b507dd28761c680cf150604441b78855027e0e2c690881703b635dc33487a6869b0044067834d103e20641b78809121204bc4e1c9c309c22a6a484c8130b6a294436bc94b0d4235e437c434d86560044067834d071a1e4c46b86c119be2704093877f0b870cac3c98817150e34e20fec16f03f90d360fc877f069a0e2c09f838d0b861ebc00a8d2f0cd1170e007800d102e2a1c6bd41f9871a1b0c097867d010222341c5805307c602bc0ed815d018201a40c583b5135604fc25f869103f10046067801103ef21fc0fb837110360dbc16a813f10a107de3ea837110360dbc428813f03ee205c1c5838d03b619a40b280690fe507de3ea881707160e340ed86690fe601a41a68d7a802307dc4148a1d002221f436b803594ce2032008ca1d03ee00d42b680cf0d8604bc49983e7025e1b0c3df856d015a242400c801104b60e340578549183a058a174c2e90b852af6361812f12661e4c0b08abd07cd28760fb80cf006a0cac3c9887d09ee0cac3c9887d173e044450e815e959b251441c41f7819e15b401a8acd03ee0cf409c845d10f62b0a566c32b0d8604bc4998cdf121202b41f380190022096c1c680af0a92307a55ec07118e907de067803503ed27060b0815f0716031c05741f786561e4c0fb8835071a13dc6748b9f07b6044441789c102c107de1958793067a04e42d0845d158607dc0af8165009e049c02a8afb150f205c09f80690f5d1e4e361812f02c2057c06388ac8e7315240acc51f026706b40ae4081871a1b0c099888d00a6183a01ac081029200d441480eb019e1b5c4068a67094a21f424686c302b212fa36bc0eb0212041c4088153827e34cc4214035810200d41b888070212041c39c879a806b02040a881530292033c19e813906e211743c9881906e21b0c2d080eb0ada0e341c5898b0dae22341ec8053049e02bc4108301090a034401a810d01ba)) (q (ReplayFast.packedGroup 6 0x1ec441886a109da139c5a586070da61be464d883b049200061258000880f147c3b5851c81030ccc09480808243004409c812110f221cc42d8a850cca0fac265887d19d20f7c3b287670f32101a332c4cf095a195e43b85b51ad222043508a851106259411e89c70cae0d3c42146578f7a21cc107891701e604142e6c6ff0e4a195a090c1210cca1732337c1c9057d199626583fa886310c41ef43fb87d615b40088139065a219c45d87cf112625943bf83fb08c623521fdc53d0d4218644a58b3f07f61be232bcbe90245173609085cd172e1a842e145cd802204842b284cf02721734350832112ca2f2c32b8889115622cc231c215145a0974079810505e20e6c2318c788caf259411e8241138e1a842568d6911860002307c19d072d173600881210aca04e42e687c5111222ac4e389650b8622cc10a8a2d04ba03cc08282f117d231e22e6c0110242159426786bf0b9a05ec1b789650472183c32b86f90da6349c2f68bfb1751195e27689eb09ce35a46b1460f8ba613b42738d6910a611846b145cd8242170e2e184470df1170e1a7887a8acb21841b785b51ad2210436b886a8243004409c856507d6132c090815382a60cb2090c12111ad1176433845d10d91596498801100fe133c2568139019f033c3ed88c7116a271c4b2855d848208f4000cced17d21c6438482350e4e0004091407f90da2184498807f1ad221bc435836f0c1a1a84420894b09da33bc29f829b0cae17ac1ea86651aa912de1e18a7a88e313b4273847083eb16242c181f517f911c65f08a7b077634b222fc0bd1549113612285a11a1e34342a38a90888f13b464d40cb848a24846878d0d12060c9c19481970c66048c392872901961bfa203c4f71312269436f86c70d920d0c3af824116e218d21facb1f07e50d4e1a18345023a31e2196c4ad1b0e33a422b8c0e859f022c50642bf9952269436f86c71796116c580425f878e156212ec5ab073a09c413b81b703920904384871300ca008c5ee4235979a1bfc6018493068a0354252422190a60efc42441ff89ee209c0fccca90d060d0c67481838ade1b7a0a9c4f7096e262435789a50d02248454e84b2824304e409084cb10ce20d4099c5a1019d0486430882f1262033e12289211a1a240c2a3857506522694023845b0c660eb427d81230e4a1ca460180cb8e3a0bc45c5408189361a8a03fc629199500ee3888064802301fc00887e5019e032c36082590076236c040807b11720f9461088e9019b0efc53d40cb8022221c4718371104601fc1ad87e5119e1f8c067833d027223b406688db091e020402a807b1172167c1ed84b114b60fdc27c811108e212940758c5702be1ca433782bf0e39020600880cf00fe221c1b8882306b6166c0408109080d02061ad816503b6060a03fc011110e238c41f80cf06e2208c04080cb00fe048403b80110305048602a88db110e22e41f285b5133e16d44438d6911d2123c1b8882310b2048425280eb0306028c05081db00d219a43d0407f91b601fc1b7837110461f9442c81330b56085409f81f902a61e84083860e83f30fac247856d0fca233c4538111173e12d427983df0eca2d446ba88ee82a704240ae838b1af631c2099c48f11d216e453d84a5077603ac209841707b2119452d8523022204ca03fc8db06e2208c45c83e50b6a35a41b788e90a7a1b043f28859142e29ec07583bb00fe04843d0812702ba06b40e981db142202bc477825f0b6e1622090c53d0d820cb412e8225134e07fc2c685b705220a6432540cb8d82238c09781f913861b04443883f117216d46b488e90a7a0dbc42c80cb024200cc44e40cb91d204bc36088590196048609f87a08197042403f815d077606b40a984a281030044471883f0fca033c19e813911da020436188db0242032c45c8077102d020619e8011110e20fc47188ed019e04e404088db019622e4090807703071f9440b412182720cf441f88ed11b6032c45c848f07d2221c1b7885906e2208c3f28183024223a410a89450776104c6ba85cc824321640ac87a1024e041c0ae81ad0a46128c2328c128197123c3f188cf0b42229c1ed84950962296c27c8a7b077a0f0406580f30949032e4d88121019615d2040c371104607e41b8882306de216409781830f42042404041f9820e19f20c1c371027e208a0acc3cf00ff08b46b540358ae619fc5a440118022033c01a81830faa00ec0fc887f097209643ea835b02b201fc09582d5044208c20fcc2590d821f541ad806f00ea08d4093812b0fe607e405742358d8232dc1aa832f0fe501fe3ea835b033601fa0c1c0350306206c1b8887e8307033c00880cd006a234c46f887f06b6060c3ea836f10a204fc40b82d51a7d060e0678011006a123c1ad88b10b3e0f6c25a811102b201541fa83bf11ba1a8443f888d06de1be4226885082b31f541ad87ae82a7268428f40cd8d86033203fc72b02c900d6008835b019e01fc3df803500761cb201ac0111106054c43e803509ee29cc27b8565046a21da0a9c88306b6033c361812f157a056406683e700f6058c0d681530d222bb425f415386b61b0c09780cf015a08e40ac83d90aba2a54440407f82a6060c03f42ad84b21b042dd8c5912e507e62a282ce830712e40084153819e004403f835b0d82249c01d815306b61b04493803b04b21a3c3498875034e) (ReplayFast.packedGroup 6 0x31ac60b876b0642099c19d810501e62f445e68be90696048c27a87250e520acc123871d03920e740678522888f171437c4001824201fc000836f088e0a4e267887d19d213dc4b286df052615bc4c9429389ee259436f82930ade220a223c4cb10ee0d3e0c1888104360ffa0c1c07f0d420dd4406808109ce13b4582853f0c0e1b4c37c85c512ee295411188108003048463580010305066e424884306e2202442587b5108a31ac0cd8c168307133c42783eb09ee33a40c1832c8003210c1b888090242139c6358c1700fe04e425684cb10920d3c429822107fe083410e85a9095a08e442587b51086099c00088550d7e111c42b846f19da11ca223c4ed0b7e27ac57b43ff8b5235921a7c84910860dc4404884b0f6a21146358c170d42066e1a584fb09ce13b432b8ced15ee048c30387290da61c7437c824b088e2152090c01110b601fc1b880dd1016210409f825f1a2503761b7885a80ff037403f8139117e225c3e9801110d220dc43f80cb11be04841af834f11ba085448b80eb020a305c0cd811111a625c4351434f80fe04e445f88970fa60044434883710fe032c46f86a1069e234c1b8847110350d3e350807f027222fc44b87d3002221a441b887f0196237c2b286a28197168422680ca81bb01fc43f8837002221a43ea836f10a22a1446f83ff01d603741a78a2d11b90d3e3488619069e11745e4849f044a08b421943ff80fe0044434883710fe2a1446f835f112e22fc09083ff11ba085448b8105182e066c08888d309c21a8a1ffc07f002221a441b887f150a237c1b7885106be1a5c3488699024218641a785b91792322c0fa803f044a0ffc1da80e302c10d3e348834e884b10944e3460f8c1e0db233ec4f719521a0c34086c70d920d0c47d84b10dbe1484163856f08db2bf431a87710f3e11b439040358c5200d2337c6df0dba18b45b88c3c8ccb123c24981228caf03cc583460f834605e22e1cad70d0624822aec12d09790f4e42a813f02661e9a149c96519d2334436f425f820e0ccc0b8836d05360a4c307818b011e139c00d417f866605c467f801a8267139c276808b045a2784009407f824201fc414813307a505ae12285a10aee24b41ec8c388167040c44e84a50e5e1c2424981bf02d6148c059817e826705ec008885b0f7a21cc43c855d09e213dc43e825f110604cc3d7425f848a1684686854704bd157636e89a50a3e147434086c70d920d0c0df81b10946090463643d380fe20a409083d288c7091457143fb8642085451680f3020a1284251868b07862f8a1e9c01110b604e41e9801110b604e427b887d09e22a1444181330cad0f4e3de8879134a0d0c1a2824117d2101a17dc2c3058a054e6048342819f02fc04e8c490e960bea03fc371019e201c03f812102722a1460b881f02221cb41f584e102a620621a5c76b0dbe116c36e89a50dbe1a0436386c906860b1c28e851f094610f43bf877884bf044425e83d90ae9085e4ab803f082507fe10b825e82670f8c54d81110e55033e00880cf026620d427b81ff0f260cb20cdc321182e044408f815f06a606b4178839c826701fc0678011027204cc1a58b9707a6066a1f7c2c706850f4e3b58d87150a25946b4824111aa230c27b88fb150219bc49b413382720fac1fd81530266235a1a5c6a10ed62a142e18d871262235c46383ef1169033e03f801106be048409c80cf182e0204088834b0cfa20bc1e9813f0f360424231434b92ca08e43d884ad0d4219944ec84ed09ce20ec5f48b4b049214fc30386d30df20d2c100891701e604141598725024511763508564819f01fc06784ad00220d7c0908139026611742ae86bf07c61cac0888a9b12e213c434c89a50dbe2aa41a1472b8d7e0d041a282390d06269436d84f10c422bd2270ca9b09c225c22aec34d1376305c040813f01d604443d3846380e2058222ec07f019e04e45cb819b0ed612b409c8d69182e2594461855c83371dac44488ab1166118c4b240cf827212b409986a10022033c2b2834d027e02043d3815980e20562067c4ad0266033c35085c31169033e35084ad0b6a170c067407f8022202c0cd84ad02720044413845d07f601fa0cdc011101600440cd88668acb0f8c35f85b90a7a2c940fa834a8337004441387bb02420d7c1b78841027e01fc040882d00e20424045819b1a7e059405781ad05262dec1ce886f05b635b2040c107010101fe413856500fd0486395887f0242114a395c1210e562234414489d820628a425284931a292236008880d10b621cc43c87af099621f427b848f14f6147c4d284a5005606fc0d883528f5f004442d8877101a280c54283751102220c36b88428e57048439589188eff06dc6a1472b82421caa3b5c04700920d02395c1390e5612b426783eb02a51cae3958ac309961cb64c58a8506e2242459c472b8022274a090c12110fe00444348837112e22fc1908a85138e237c39584cb11a6047c3968a3311ba0854516810506a60bc44d682768e5b1a84238472b899e1a8e09c887f002221a43e98897117e12b445885b50196237c1b788510dae237410a83bf156a28b2090c01102421a8c1f584cb106a07fc19646a38022209c4e38965105204e4267882f095a199433ec83907a604fc33e8109020e1e6a33ec13f0b5202043cd808b09da139c6b28b4b04022782332c82f1052))) (q (q (ReplayFast.packedGroup 6 0xfc423c806708a71c543c0412189ce0d2c53684530d1e1a842f5888105360482270c7bd10e621e410a8b111a2a22043848ba30c66220a229c02d077608043de887310f217540c18881089b0834489434b89da0d2a02ec01110fe00043f7844701fe2d143de887310f2129450b848d0d0221f436e86db15ae13c427d862d0c4a220c2368523038a2ffc02e8877028604444cb44478022000456287ee880f0f1c45043d380aa0a0a1b2cbb717450d3e09f87d517c205fc178822708690bc609f87d517c205fc4f0808b08690b56305829b056d017601280ff094a12ac34084910db618b4632805d077a24ba12ec3c3095508d65a28910822714fc2b1405d804a03fc02e820516b102ae0338113056101fe3448323064a02ac37f871100cd0046008807e83f3051c61b839c80ff00043fe80ff0fa6225c0778ac51532285c2558681092200b403f886918d6305c08b8ca903de2d8a03fc20106de21441b8881b0faa1f4c44b80010ffa0e3440b80870e66237410687010f0e1b745af8500802300041b8801100fe1f9c502811101fe071c51d8815088e2b1454c85230a3e285c2558025091a1a0405c83f109e22b0c409892f132e335c59c40cf83de28ba03fc01106de000417082d5088e0b3c12e833d18d6305c14980cf038e195c0fc807f0469033e2238bd1019d08d61908bd10ffe0cb411a425d8022111c1b780010cae01fc12e82f1038e28ec50280ff158a2a642918025142e12ac5ae8b81024a0fc410687250ea20f22178c0010fd204fc27684e702fe254c3d5860b053629d212ec7eb10a6071c51d8a05158a2a6401281a1841a2d7203fc4ed09ce01fc09f81330c32252c0bf86f90f361eac2e2822901fe29e203fc6a106de1fac412887b15ee2b1437c853f040225da008c37100020b8416a80110fce20540e38a3b00ba071c22380ef00fd004600081a1002101fe5628d151b0100462238bd106de0b8416a801118d6305c542829304821c2403f825d05e228b406a810518f10bc617087ff10be03bc68a891684bb04fc35081330c3213b4273817f07a61eac36b8d1d179101fe17087eb01de3454562401186de004412e807f1a9e1fb20d0c33d03410b861d783ab13e61fc20d0c001059e0b545e88bcd03410b560238a050f510b3e36484f50db90686000836f0022111c12e807f042a16ac0d083c317ee15620d0c5ab042a111c000826706ca0dbc16782d50d8613b4273829303421754363898918210b5649388170162068436385d70db5068637e893b0f220b845f381a10bfd0b3e2d58215159e156c2ab802b01e62f8a03fc07f0ffd097609f813309da139c0bf87ab00ff2b145028a99042608145ae40118fd62b141098205140a2a642238b5c800301fc000888700220dc412e882284bf01ec1e6804084bb221c1b78859027e097c3d082270116278411bc4e718c501fe0088001107e221c471887106e2208c1b78859033623b403f823711b604fc12f825d0f4216d46b4813311d108de1b8882306de216409f80810f4204cc47485ab1ad222e411b84e080ff0004471801100fe236c26783eb04bb221c1b8882310e20dbc42c88cf114e1f8c09c813f04be1e84010813311d2085447d832106a60bc412e419b950a21c203fc001110e0044438836f10b2132c45c85b51ad223a436b8a8511d90006000819b10fe114c000887f002201fc118807b04be04fc16a87f3044e022c4f08041079a25a20cdc011000221fc03f837106de206c428825f027e0b543f9806f044e04cc16741838a7e3372090c21b108500060cd81210002060a1a5c4e716090afe2c98a2283071ef443c813912ca271c0c184f714ce047c36f82c7080d060e4e3811112ca1ef4439807f027221f40c18843057e0d2c0818657122e12ac01685cc8697210c19087bd10e620342b2834b11010afe11c832103de092434b8883057e21da0c1c87d138e04444b283210f7a21cc09c834f030621dc440821b065a245c07985cd0492138444140cf873a033c29141f989ee07e4620444789f63442067c2c3019d0afe2e089ae846b1734091824715bd066e090807f002204e4635819b1b0e0dbc0fc8235109d07e6239876b09ee19f40fc88fb19d21b7c0e483db058e19bc15f419b8242305c08880010022066c349868d0d2212fc4d58d02833712b4090807f027208d40cd429383920e7405f8522833712b40908c17022231ac3b583710642000403f813903360a4c1b78853108a138442a824906970cb432b85cc865b041460c4293895a31ac11c8c170ed627641b788451012215443d82490d9e139c276865715ee17343b7810513f5066e2398c6b182e066c1b788530442211442485a90d460ffc10e844c83370dbc0cd41f989ee07e419640018002048403f834b05261ef4439832100fe04e425684cb10ee1a5c100844711020efc106821d0d4617344e346a381e62fb2223c6a10c321594406810309560eec36984470ad51a5e19d8103101a15941ff88808acb08a427384ed160a14fc34b894a869701fc2b28121000204e46c3823509ee0d2a34bc9770df115962568121000201fc09c8234893f0ce45b4447388b6116436f4471844e0a0a226c76b17d2048c39287290e4e1bfc3b4824704920f8438489ad148108d66358c17054611340f7876b0672195c5f484ab024600b411a8724889b) (ReplayFast.packedGroup 6 0x1a142ef488b917e21ee0e38b7490cb0efc49747f188b21eba3e7c59907bd1e7645d879c8f5f115c62188ba8d531aa4621479d91261f3c49d419581fa06523c9c8231036208440f8b2310311cce37886d31a4e13ac445464f86e2193c352863303ee0dbc3d787f10f260c3468e87328c9f099c32786a50c6603fc275889114511e0610a8a288ee31b6c36e82c716dd193e352863303ee219422fc6f106e50f466178562875b04fc42040cb8f02117c3c084eb0f020dc40fb83d10972032c1b787f10f5e202418684e90e66253c113888d07ae193a065c6a50f0216ac23983711a521dac3ce80cb0db61a0c33f86c70d920d0c0ff823d042a28b42ac80f31225032e352878103ee16ac1b88d290f3a11cc3b580cb075a1a0c33f86c70d920d0c1208771078630323cec4eb101d0eb635285ab08e61e041b88d290ed6032c0fb8321042a31ac516832d17ce08f407984a100161a2c3ce85350c69032e35280cb075a2c5a1e8c78107a2117e1b884eb10390f4625c878110f60f441b8894f06de223424084eb100e117c404494f8b520efc25584a306721282498c3390e891cce27482d509d61cca1e8c36f06e235fc44684cd09d62024195838b09d21394578838d05361524307836d002a049c06d83d0911b13ac409488b8c061cca43dc78103ee21961b887f189d620823eac015001a1eaa25cc4b90f031a94319470d86860d141258249145d194e42a813f02fe1e9a2e1c841027e05fc416459b8a7215c2008c02f00211406025804507ed117e2e48c9087a321940ae43c58a7a16dc5098561111600fe01f83b28563018c10682b08763184468b42f7809601242ba41f7800e03fc0fb42ad87560ec44a7889a83ef001c59b80070d4a102c31985190a01073626383e68297004c00e8b78800f1a94003403b8a92103a003c63309d60dc41e2880706de202400385990b46207c073881c800f00ec3198371078a201c1b78c6b118a0c84404851902960b6c17b82e5000e207427484e504520b5457840078472201c40787ad102a001c0cb811f0dba1b7c40c867f0c4218a4329881f0aaa162c1df8812829700ec3198371078a201c1b78809101e205428c839d095e1c3440f80e7103a2d040e685190e1a207c25787ad07a2117c2f6865f0c4213a427281f715e1001e04e87210e3a1d0c3c78729055a1994126800703e2048c25b814a89730dc43f841cd812a18b40e686db0cb61cd43648bb287a312bc22f8660878b0bcc13383710c66146401d85c30b62054c3b58473073a12bc22f83d1078a197c33082770c4217b42758793103e224427484e50a7a241457844af831e2d5c3418344878b117c1e887810cc100ee1b8803b1a5218ca0cac3c50955054e316824102a5064e0ca8193134a0d121aac3c30bea1d12156c629095e2b5a073c5bb10f500ee319888d06e200ec36a836f055a0d5417b82e501ce13ac25c881e81cf194436a893101ce1e4a1aac6d50c6622341b8803b06de0ab41aa839c855b0d6c32885990b4616bc07388531092202442a84cd00f6166c1564355835a146438684eb06a91c36239862915ae197c32d867d0dbe1b1c364843f017a0644386435586560d6c4048acb103e294c1c5838d015e1b0412c8a0b06aa049c3d2403b86e2194431987d5007522361b8888c926318a42998ad7049e1b7c36386c914620ce42ab8b210bea24c21fdc02f07f519ee247867a82d71ad40b542b3820a0aca288c6bf0a2124de2d48ad086e71a841b94677865619da231c6b508c524662e0891892671a84652467b8cf62f1203fc04500fd10960178424913b2f3444e43538d6e0d4a236c45b08d91cae1ad872a88cf19ec233493180962f7a22fc45508bd0dce4a58372806b1ab401a424f8d5a093a496c3b117c519de66f897a8b2f003463e42518cee0942231c59708c5249e22789a29233132c51b47c98b821f22098c32f02611b5e0f286d68e47012c391490983c633c2462c02f138d060e3508182914b1ae4695488b8d82269a3d4c54b16f90b46168888a80770dc431986d50f522294073803b0f5d039e275838b0656207427484e50d421864578829b0a7e0db430785eb01ce1934360869e8077085401d83ab07621562452c63306e20dbc3c9c4eb101100ee179839d08e618cc28c821518ce290c4d688a506760cb4079879316ae19fc364855916a20efc01d48a58d061a1c1928b5703fe1e4a446c7f10c6521ee29e89788fe313ac3f347d58b621ebe27588068f53011402487b105e609d62d882748a0328c436e8b5f0f5112be36f824f0d061b241a284af0a01102e0e1840a8f531b6c36e862d16dd1e4e1e881cd04761c0439b4781855609da1e8c04507a11dfe36189da8acb1594126445380ca114c23b47778c2e2bda1b9c4eb06e51d4600d801314fd1d2e30e8b2c8e67139457843738da6349c30384e515e20dcc57b472f8bf22442396c54f095105b61d583b10aa904c6098816d01d11cae46281628daf133453246978786128a33ec3ad076215c2337c2110b21193e03d85c91a1118ce36a8399002117fe01684aa8b9b16fc32745658eee1d0a270c5f711b9111e161890a8243319432c405d8c3a2c12008c011088e017400087ef10fe03fc5a28885094a12ac0778681077600b436d86dd0c4213ec2708479037a048440644798956148c0a380b91702)) (q (ReplayFast.packedGroup 6 0x27260ee835d138f01ec2658164934f0d444758b4514020f0c4d349c3820a23b4472835111d61f6c41d838f05e60d246bf8a4318ce21b45a3823d04820acc388879700ca18dc5c749a38e12268c49d49c1820600bc1a888eb06aa2d14518889f0fb627040d881bf13752706017835111d6227c3ed85230a3e11d427d89bb98ca1b6a4d7c2291aad26b60c98198935701ec1ae8288934f231c44f87db168e28043b983c71875268e0dd8b46934306ec52e499f83761dca4ccc09505de2c72495c4cb14c5226644c83a891eb0b8c2d94673869220ea1a8c35111061bcc339883b125622d46bf88f4932b26541d4492b86a2220c49586730fba26643fc831b03c20ea41b1c37906c526661a8888312561f740ee84ed09ce2cf430186d30d261fe418d8d22925724ac1a888830fba26561be83069257207c47a8673107608541a888830fba24ac1bc81e310da20041908a1e925723d4339883b042a24ac5628800925723d4339883b042a0d44441835910da040c48b46738fba0d44441892b062e265445a837f0ce61fe24cac7dd06a2220c49588f5062e2584400897b81fe27fa4b0c35d03c524ae1a886f3110519ce24280a30b9219cc65f897691eb23941a88623110522f604387f886a31464017837106de207c42a86130c6623b44be84e709da1a3c1a88b3c91270eec0c1488b90aa1f7404388c08e2b1c543cf475d89d213946558b3c835f045c0d781408e3722f447a47178142032466c43f18d5603e40a3814109562d14518851f144a0fc405c8117004e10f41e4875d0e361c5c37e8bd90a051b160d8851e869b25841d440e381c613b42738b3c81c71a842d8883b00f6163c3ee86070a7e1dbc2b18223007e0564083835d03ba26640b2815b0996049c07080e30d8a1a7a0acc5b110761944479858f1106056429f888a82b3220c03f880106e2207c32888f314e20d3427384ed02b22d0a445c9790699219637986d28f2716f431c866c8a1f01ec2e08284846b168c07f8ac5043a08344bd83c30cae08d2282c53d13e905560178499097614142878000829305540a484c08efb041c08480eb145a1e6a3aac49b025213020f1c3a903c61fe2391c5af00d915de11c896680bb017442142438c56090c2bb4703891a130202ec60b00b9193e100821b129a0a22008c011110d192624286728c471bcc612459b8c46166a304c29b11320ae225ac6b919e511de07c8cfa888f1ae44ca4431885610dc30f440b891e0dcc27e877312221d9c08e83df09690dce2478b9f0962047421842ed896612c408f8722851b16fc523426d809e27220fcc8811086084441441cd832e23120e1c1e503aa0002089c6090225033e114818281570444462407f80fe02ac0e38649147609b456240ab8c9e033c50a407f8c9e033c1b889b9038e193c067837106de216441f88230fca070c40b89b9140a0c2c05880ff114e233c3f1839d147601fc49585ed0c32184c47488ef0b461d1468c82e5159e0a341e380aa80ff20fc07f88a7040208a419d88e90d1201fc01389f28387033c32783710386071c4dc41c3873204e41b0864f019e21c407f81f88377087464741b3827e139c099817f0f4102ae10680aa819f0e3c32782ed039a06ec0d981c3038e0e6c597880f0f5a205440586eb06e6207406780ff18f6259c190824b08ee1e4a0e6c2ed039a1c0c1b8839d05ca102c223880a8e070734176898b0e061ba44a58371101e2054405881b103a1aac19080ff065a1df423c470386e220820e6c2ed0dd60dcc0e6839d08160b941b880cf901e2054405881d118a0c8407f8967122e0cb406741cd8dd60bb44c5870306e2073440547038da613945ce41cd9042073446242ed85da071c275886901fe0dbc44944778582168c23b4351853618ec2f542ed8c9e0e741a88b7b08160bb4172870301fe1d52146cb4517121c5c38c828d0e1e2d4451c802500cd1d560a084eb10d22fa44318b89142e0a32381c4eb088f2e2409c888b01fe231451d8967122e0b8408b811503de0094381435197120e741a882a30eaa21bc45188cb088d1d561a882a30eaa1a8409f839d09d6184c27684e702fe03fc51d84ab135a2194562802710d209b423c486581fe12ac51d8bcd05b6222c4d088c512ce245c4cf81170586009443288389343099c5f787f30f4603fc190832d08f11d565c4839d09d626844d1888b1146111e4628a3b12ce267c08b89ad088d0d461a889a30d4213ac52289a706de214c3aa8824934f222c07f826717120e740a08147022e26b41b7890b0586259a4d1c6e909ce1b4c1b7897e934321bc3748d1a839b044408c88191646073223bc6610d5634643a28b8108ed267e19080ff005e1df410989168efb2d845e141f992ce245c11c820103f1073628481cc88ef286c1e384770686300c3be4993891a1a7a4bfcb9d161a180c42b497d8dd225624bdc0ff05821d120e6c6910d1a07324bbc48513d925ce24684c4839b13140e684be92cb2e1c584860311cd244e03c841091eb1bbc2408509188923c622486171915224e42889170402223627684e705e11d1e437858f11ea16c4478853d12f2209a2efcd270da617840a5452189da052e21c801b02950a3604e87470e3a1e243848713028e2d142908503051a314400180668a431c743c48b45028e2da4281852118a224bc01384a70d02) (ReplayFast.packedGroup 6 0x2de0b3833d06bd029e0068015002e1e9409d810d016e1f4426587c7014e0d743d98d7f0fb2052411781c70de6252a0e3c167038e2a1407141c792661a84054805300a22ab432583a119f9052609d810d09961f1c00b8015001a059c3f980a706ba1ecc6bf87d914d2014c02886230fc205243db820f05d609c42d982450c422ab43ee41498d4235bc30c856b0ad214f42e840a78276043426587c702ce077400b800d002a1fcc028804d009e056c07589170402029c13f828505d20b6c18b858f0f6e1f841558a58814f059c09d80eb122e080408684cb002e005400680a700a6013c3d9877d041e1f6427384ed0f1a186449984a50a2a0f5456d8972816f043425684cf07d604ec0068015002e1e940ee839902721fcc0b3804d009e0b7415181490402245c075810501e6056c1ae87b3046624cc3f286af06ee252c3a986f30ece02dc3e787e082930b7415181670642043425684cf07d6003400a80170f4a0e6409d8139038e1f6419682e90f660524516821501e6297405bc1670f82010c3898701047a09c413980b700c90ba6028804d128d071e27381c685bb1ce43db8167021a12b4267800d002a005c3d2813b03ba0e6409c87f3009a1f043e58043009e056c1ae87b3045e0524107891709ce041407981c70fb22fac25b8349173e147c174811f154e31e416e82708693059c3e087cb008613dc27987070d960fea0e3c6a109da10e40c1853f0c0e2d3a09dc16706420d243e881670d56005c3ea810d001a00543f9813b09a603fc51d8917004a147c27881670f821f2c0278523153202e424689970e1a038a09dc0170faa106c09d800d002a1fcc0e387bf038a059c355810d00a2013448b820109a6259c21787b308be0a141cf828288bf059c3e087cb0b82171c07187d9089f0cb4386444d85561982217c1670f821f2c1098aea8837059c35583448693043425684d084db2b9c0168554821b005c08687d5014e014c027826d0fa212f41a48053009e13042468a9886a303ec60c426d802e043421787d4830f045c59d41498b5616c43ec86230fc10436026804f021a0574075816302ce1aac0298a17094a28c43e8848d097a052427886bb0dba1f92086c167002e005400687f3067a014c026804f035a043413683510a3e148c08184f108ca1e9425e81dd0fa220441af8a7b0776103c3e383bf14221f643f085c51546043a086c015001a061c086435180a6013c50b8aaf0a3d0d2635d8c6e866b1a343798958846b18ec21c41678f76005c00a800d06f220440b3807f0fa9059e1c787e5002e0054006837910221a940b38000831b0dc4408416780fe07dc065845f0fc1043e1b787b680d701ac23840e381c6237c0c688830dea059c41d84eb021e207c1a4810306f2329a0b3c167031a220c1ae80e311be079c3ee82350751078e1ae81e3046b0c543fc418d9672038c27588de82cf038c46f880100fe220c37a80ff118e227c3ed84e909ca2cf42ea810f11ca056651484ab168a195c10e844c821f1a84071875d11bd038e1a888eb005e231c44f87dd0fb6056407184ed08a2113c40f837502062154514837f040223b45a282bd06120bfc1bc883b031a21b40a980b281c705641a8810f10021f74071817b06ea21540b38b3d09ba0de40818a290402299c2558a3111ae0eec11a835d0612078c36782b70f8609fc03a87f8846b08041bc886d10760d2449986190ad62b6c47685d1099610920b3c51919a5038e40f84e7167a043c400881f02b2038c0c281891a3e0de443681dd0fba1fe446280c1010604443d3815b066603a41d085e506d9038e0ac881f046a215408788010cae0774071860702ce0dfc47640e382b2207c11a8855021e200401786570baa07741bf88ed02ce1a8429f80e3059e1f6c44f88c706a223ac08783990836207c3af87650e6a0cd42378a11193a1f340c883e10396136605a83f6866b227c46387730ec21d7c3b2854b07be1abc46b8335145212ac10c83c8866b043c400837910da0c8404080eb020a0cd220dc41b09b1038e1a888eb01c629c219ac35111d600bc32b810f1002231c44f87db12221d7c3b28711066a29ec46b83e106f221b41a1823d10761c8c4e488b4866b0eec2b083350ad1136647b8b7108d617e40c8866113320b7c55343358a96231c44f87db12221dcc0f687610f4e0f2411583eb0ba1059e1a888eb118e1f6c47288f3043617dc2ab89a70ab603ac08283c3031624b40b384d8846b1f7430588bd0c1105661a888eb021e200428c802f110600041b783710daa215440f84e709da222c3298b3d071e2784099815910da080411389c3122d043e1a888eb118e227c3ed80ff158a12ac10083350776043c40f84e709da2cf42ea8183046a2392087c10f13ea00bc07f8a310dda23b43ed835111d6289423a8b45037a23dc44f814117d226ea339c22d0ad1043e4e989f5158a080408784ed08a2207c1ba8855057a252c1848672821f2b1419a89f506a223ac463889f0fb61b4c34686a111ca23cc10d823510aa17544ed8b3d103e043c4e049d393a627d603f888293a7113c4e98b3d09ce207c1ba89f510a9274e2f6835101fe182c303885511ca23cc4e949f586a2252c47988e506fe27064e088ec93b713b42738b3d0baa0d4447588c7113e1f6c4a588e5158a0cd411a48bd8fba22f24e9c21b159d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x350208cc52102320a1645a8868823320dc45e87fd005e03fc290887f16da25041908917050a01540a18117023228c456b86db0dba0d0c3168b6b03de1592142c837117a00bc190852111520a12227c6a10d9e161a142c7fd01fe245c1008321106e21fc5b689410fa6225c45f82850506113c1a482e911ba22c41608d18889f163c3fe80ff122e080419088370fa6225c45f8629118e214422785ed05820af446e85c7111a22c402684d308a2298425284ab09de234c24683bb09b62b6c25d444f8c52163c19080ff106e00bc44b88bf0cb6196405f8847089e2372423c7d3117e171c4588657168a12ac1f68846918f0aac153865a850b080416d8309074a2144142821b0556163c46e865b0c520d2245ec52110fe22f443488d7119221fc2cb88c691af00bc43483211151232618a87d4918f21fc1ae827f0402245c07581031036077c460c0ab02b522f629088b586f221fa0a6c14d0ae522a611c8342914b21441ba881a913309fc2cbc0750fa914862cb802f0c66238c1b8836f103613b42908851027e0ccc3f984e7002635743ae4521805e18cc1b7885106e2206c36688e307d21b3c273875d0a411e561ad82590a1d165e0178633170a226446e8ce10f2a2142095c597025602ba3cac02f0c66238c3ca889f871e21a23cac371103613b409f87950fe6139c0bf47958116139c00989e10402089c3ca8836913300bc3198b850462226441b8229113d226644c88690f2a080444fc371111a206a44cc02f0c660e3c471488f950a20f200cc019052e04fc307434d86620ccc00f400d801a0d320f1c00d03c50e0600683809117003444c4883801a265243ac00d12c11c6e006871a838700340e14609801a1822436c00d177500fe006803e8e57003439543c5801a0f123d3c00d0f4d075600681d48e4700343914641801a190242ac00d12b92136006895e907700346114305801a0c12419c00d1245207e006888e902f003445442ff801a0bfa1d9c00d07650ee600683b8886700342194801801a25aa21ac00d08690ede00683b68853003421447f9801a24923f2c00d11911f8600688c0860300341804307801a0c1a0cfc00d033d1f76006884c8fb7003441947d9801a205a3eac00d0ff102be00680ae85970b2c13047d189ce2e823e7c37f11091f3600685090dae20ca1d6c3ad10151f2e0238b5a8f93216c55b880a8f8f03dc5dc473387321f1c3d586a50daa000406581f70d42007c1b887328f8f0e6403f88108f870bac32d47c18b9212144894793873e09e412c8148826b04d426040e38f26038a146c28d01c5141628280e2896b12d4071450f8a1e038a223c44701c51efe47880e28f7724e407147b7992a038a3d9c9cb01c50f161e280e281cf039c071436586ca038a3d3cc8101c507d60fa80e288bb1174071477d984e038a3aecd6101c5144628880e28e47241c07146c195ca038a35fc8a501c51ae659180e28ca72464071464d90ea038a322c7c901c5190e54d80e28adb15b44c3464192c6038a230c46101c518fe52980e28b17162c07146399976038a2e8cc2101c5173e65c80e28b972b8407145c19916038a2dfcba501c516f64f580e28b77284c07145b99746038a2dbcc7f01c5163659980e28b132cfc07145879792038a2c2c9b301c5160e51a80e28b032c6c071457f938a038a2bec9d701c515ee4f180e28a8b2764071454392e2038a12bc25701c514f62c080e284a7094c07143e387c6038a25ec64101c511c632180e288bf18e407144398c8a038a217c54501c5096612c80e2883715f407143fb8afe038a1f4c6b901c50f9e35f80e2873f16fc07143498b76038a174c5c101c50b762b685ce84f31b0407142658b72038a11ac5bd01c508ce2b687c2838f15b4132418d8b1a038a0b3c58701c5055e2c280e282931624071413b8b06038a086c56d11e502de31f80e2815315b432640a78af6038a04fc54301c5024629e80e280a715b41f440518ada172a026c56d07cd010e2db80e2802f15b42e8401581fe086c48b400d82ce010c04f8017001a005402687a502060dd448b878d040213a404889e109ca10e2026c4eb008702dc05383bb002e0054006804d027604340b386ab0152014c02883210206299c32b8b45122e1f441ba8201005a132c3c682e90f8e1ecc50183bd00861f642ea8623126618643258aba8087059c3e087cb00862444087c23d068502de00b8015001a063402640a7809a013e08184aa809b003400a80170f4a029c0268015002e0034408813b02ce1aac075836f0f1a245c10080b6809b029c00b800d002a20443d2810f021a04ec0278157035a059c00b800d002a1fcc4088051009a1f2c02182a30292099c4628967073a0b0c16d827f040208a43ec81c705262fa448541c78b46005c00a800d0fe623dc09d810d0f82010c5a383ff0f8e148c28f84cb08ea31a43e841498276013c0d681670d56005c0068015102200043d9816700a601445428b7b0fba1f8435c863f147a25f2027c017001a0054408810f0276013c0b386ab016f000427384ed0872182c4f0829b030a33fc34d86930bd61b94369404f82760134027815b02ce1aac00b800d002a20440008201016e09e413d836f09ce1e3411487d907fe1f1c0a486130dd219d433684450469052609d810d09961f4404f8053009a29ec1dd8a8f0821) (ReplayFast.packedGroup 6 0x1b740aa84550daa032c0fb854b0d42117446589650789115635b887900fe1fdc21080970136026420c841f08ae1e7426583e707c605544678455178e09942c4858308e5115635b887901ea20c403f87f70842025c04d80990832107c22b879d119e132c1f383e302aa116c22a836f109616dc5ce88cb002213f222cc4150826110c009445788b2115c35446f78a121b9a35bc6b717a21ae235bc6b7119608d45e884e90902139432084728d6f03d44188421083e106404d8099012e116c22a85b10cbe0b6c175884b1296230c10a8bd1158a13ac3fb89df03ce040c1d4891706b2218a1f8c1bd07e10dce35b83728deb1ad438642ed8d6e0bb20a9c6b102a5064e35881928487167412146dd89961b72006c3570019070e05181c28a33171455140118de60042267c519099d134e28c84d289a3146426844ef8a3213ba297c5190df1122628c84888917146424545158a321452289c5190a2502e629780b883cb079405c41e983d202e20ebc1d7017107660ec80b889cb139405c41e783ce02e2264c4c90171131e26380b8899b133405c452d8a5a02e2295c52b0171121e24380b88907120c05c4481890202e2293c5270171142e28580b88a5314a405c450d8a1a02e2283c5070171142628480b888ff11fc05c44e989d202e2377c6ef017113ae27580b88a4b149405c46f18dee02e2375c6f101711b5e37580b88d731bd405c464188be2732008c6e90de200422dbc2f319e9162635086170b1111ce00e801b00261d6a07ac47301e9157e379831710e911ce239855e8af30f9c1f181488abf116422b855f0af21aa445d45798a2222ac43c807f0fee233c37585090dae1f822afc5111156233c0008459005e0e1c2af87af0c821df22afc7dd119e1bac1ae84cd00f61f340b2873911751446000845508ae157c2d783f3077e230c04883bb17a202e428888310d4226bc2bc455f97a202e4288883107d60004465839f08e6233c05b86ef121e1ae41f2816704ae16dc05745118b6a00bc22a84570abe1fdc1f983bb0fe20efc4618511179e02e2288c00108b6115435085b9119614440fb88790cb21bd449a45118002233c2888111025e2314431455f8b6a2f4a000c00101eb2f4405c4001800214cc46180f5119e157c593884a8af3212c2afc375102903d601780010cfe2d52000c02f0002230c2c987f2800300bc00088cb0b321fca000c7fd1062171422d8457005e1fcc2bc859f047222ac38d86d50e6e03d42af80008e6f1fdc311807f10f11c6e01788cf0e6e03d43fb807f0fe21c6c43c473781721cdc3fb887b10f20dfc46747378b8a157c43c881b061a1cda40dc07b12921cde1b7884a8abf0c5c39b40f58b8a133403d80f5103621e418b89550abe26aa40dc371102b13ac40a47fd805e16843f9c45708b615c23aec60b0eb90046008807f005e000425c88048bfb267c2fe47d386160bf4057450f84a6143a3bdc5c713cd1d562248445082d1cde1ae8a4a8e5f024434f46dd87c61d522ddc60d0b7518ce05b86e68a430b941ce4469813e117c2f5434f84362542118c39f04610bc6111818284631bcc18b860308be19b20e8c62d037329344b34119828e050c0dc8a2e817302e408c883703a221fc03f87fd142e234c1b8836f1036214409f84e709da020411882f083a3046441b80b90206206c0e884e709da0d3a118c2270fe50746118887e82b302dc1cf81588233046405c8469020a040c079881b0a421a8465581d08a43099c017887f0c66237451982150a4217b436e861304611b7613387d3112e238444a8ae717221dea290c02f10fe18cc47184e709da2f841b788510eba2a1444f44fd846a02dc0ac4469823211a401780b910fe18cc4718917113d05666ad87e0817302e407f8a2902b220dc08c846882b302e408c84fd108e03fc18b87d3112e22fc48b8201184a237410d88510c260adc0ac84ab14620a2c29a83bf0aa62a8445844fd8172046447084fd06fe21a447180ff122e08043e98897117e12ac1dd852111ba252c0c181d11149148607f8a31005e2f540ac44fd873222d205cc1190ffa02e40f1883683bf0e0427e40b9823202e40ef88e089fb0d64270c3a906361f920efc267184a28cc46e84e109fa1f4c44b88bf0a42206c0ef85ed0c0618445c8855b0aae2b3c5f0802b078614d407984d51221148627084ff820628a20efc4ed09ce2f843fe839903be220c1ac87d510d20c6c54280e289fb359445844e1842a188c46e40b9823202e4234c215041e23744a58850817302e41bf88e2850b1a8465541d189da25a205cc399017104662908941023221fc5b68285111a02e646b810301e6041443f802f0fa6225c1bc8869064202e41bb8753021e1c0205cc5b1005e1f4c44b88bf05d6159413b82030472091437f871103a2234c05c8c7900ca23140cb86dd0d8e1b2448885f908d2198205cc2eb00be02e445886610a8a13820e8c8970fa61c0439b824505d616c445f81d100be02e41b9865f0cc213f4312872e83a3225c45f8c7903a213fc08f89ac91af245c423488d8402085410788dd10a21a841bc8619111a21a440d8103064200bc25583bb117b15a41a1824501210a162908941023221fc5b6802f112e22fc07f82850642054c48b8201041e0814109826b10a228bc4468ba710350a162908284908f0de4434456585d6)) (q (ReplayFast.packedGroup 6 0x1d8e46d837910fa04e42a580ca8eb30de41b8887c865f0cbc1ad877f09360954093414f85fa053a366c6a70b320536314814c8d2f01ec26681628c1301d464f45db93fe22da0ebc1e503ae02ba0bfc5db02fe0e6436a88ad06e213ac41045db8ade05fe477836f02fe0e3c437456f80fe032c24b854b06de2df43694483890602ba26fc4e909ca2e8226ec1e50967120c05c417f86e220842598857027e04cc27684e702fe007a259c85706e2208409f807f1006032c47784b1003e139c0458ab30eba2784113888e8963041c3f083910726076c334425f844e042404584e704be004a129c42f04a615e224bc6a1019511b624387d488c7010c63d87e688171d6438d40438086201c09c829708162084008846303ce0d7418b83a888c720344c588210022252c065440b8086201c09c8297000e2034087c6b903c5010e1908139101e1aac02188c5023e043c41080070db62034518810506a60fee05887d4821f259c11e8a85091e1eb440782970d5613a42728a1709462bc408283bb0baa16e440e83bf0786102a021c32112420c843d6880f0d56010c40e848f065a0fec08786970d56033420543fb8d8e176a021c62102720a5c2a583fb173620840088043108e120433543fb8d42001c40683ed8d7213a42728cab15e10f2624b811d09650b4e35482d314f50d9e144848f09462ac4176434784561dea144c2890a3d0b4e1f6851c852f13dc25686ab0ed6098c47c89890dbe269408f86810d921b1c1a184b1058e15bc236851c851302f428e420780222562085c6b910f503ee10980fb122d04060808bdc814f1c043f88207064e2aaa04bc31310460e6445387e308c6040c08580a712822d9c37986cd0d9e0a2441f830905aa0af415b8451199213741bc8a2914ce1294255802d11b61a141dd823311d232b42d183bf0786083433d82e90ca6025a119c5050466206c3ea42898206229c3f182670b6212ac1dd8a290cae12940168215040a23a438585690ad61d8c048801707d60f2460d846b088209a433040a782160c4c41184630206252c47480a701871e0441f40a791160c241bc87d505a6030c06386d1056a09fc14485e506ce08cc05383fb0d3d042e30488e90626208c2318103109a1a4c34886d111560d1c15e82b708a20a5c27784df06f21f544388085145a1e8441f835d021602ac0744347861220fc10a83469157118c18984e909ca332414d860f19fe0b540ba82fe909b0e64426894109d2139467e8cc8909b182447483131046040c45387e30742349c4ac89ff09de23bc45c84dd0b460de453384ab10e2236c1dd83c7078628a451684a50a9e083441f867b06ba0ba404bc097100918261d0894a88c708041a3c3131046040c48b837910e10c4e09f8237085a10dc0bf87a10116182c304419b86422eac54b834681c7004432880e303360c4c44386d30d4223a41ff8215043620fc4a68c83153e27fa189c19b01c61b4c11b86a111d235fc189883e8337038c2f6860d0c2623a442c821b126d038e231883f01c6221c11b8c2511d20dbc0cd885888c7038c4438313046d038e61288e908c6216410d80e3107e213418b8c831155038e071831b0fa9118e45c846310eb12143ea40e3917208dc30180e30ca220c454288b088c708dc301831101c63094474865110ea19c441f86211062118c458c80503be21c2189c603086e10b41b78859061a04fc0bf8bef0f41066e03f88051afe22e418987d903361182456c0110a5d22ae4388cd51009229632f82a90cb1227e2728cc8812f0f9c1f1889f098e025c29384ba913f13bc0de84db1a62050244bc92b025e070c456420b84ae2602098c4a30956124424981010942082c3f94127824e041c6058131015d225608481070f41110e20a84430825223611c81568deb02c437a487f87b2063243dc7e503d2003243cc3e5027521d618689ec85a70af415b80c3033a0b4a434c3e707c629ba0ecc1d903d202ba431c48108290b4e16980ae8133172404c485180f20a0a425c4e509d21082423c6a106c920de097835903ce058c03b87e489c7138c28a483180fe2d9c69d88591296353c47447898ed21e22319c3e90c65206e060827e87af0eec1eb84a30d42264a40aca5f0da51d2e305874a8bfb27ec6444001800217f208cc00102310fc600083f08ffb00044d1440b8002102a3fbc00116991fce00089108deb000437a47f1800224b21a9c00106a51f760008aa681670004059467b800219ea160c00105811d2600087488f9b000461f47af800231e23cec00117fd1df600089288ef300045d6477380022c720e7c001039d1d7e0008bc28eb700045ac4737800224ea390c00116a11bf600086fc8e0f0004383471d80021d7a38dc0010ef11c6600087208e1b000438e470980021c6204ec00101391be600087728d6f0004384462b800226c22dbc001145d160e000892e8a2316bc41744fd88de0fcc1fc805f15d111ce237862918c20aa432f445b8aca0bac11c857a88af11bc2bd445580223092210cb05003600740098732883f00745c644198906103a1e2c7eb00fe210a16fc62b05be197a07ac0010f0e1e143b3875f07ba166a04bc3e3098e1032000c001012d026e35d850917c902662408674812f025c28888aa812f108420f84190136026404b86b710f203d403f84570fee1e741f383e30996) (ReplayFast.packedGroup 6 0x1ae42ff86d2819706f4508409b8ca225342e4866c81031bbc04d406d89ba1f82014c59912790006036800108ce0dc427388088003163403685ed000207dc03f88530b4626dc04089371a32165452c83bf08de00a417982e513f20fe432c86370e2a018a040c0810876163403685ed0002214c2d189b7000e210435588450f6a032c21185350236196c1ce85dd0c4e0ca43fe411b90a600042d1806d0bda032c4fc83c7168e21242c689b7000e21041cc83c50d5621143da82f305ca2094190820d07361bfc1a2811d0236151c38c81eb0b350e6e00082f3104a0b94065884900da0204225858d0bda214c2d189b707320f1400388410d561ed43b2870911f6213c1ee859b0ca5032e0368081087616342f6800110a6168c4db800710821aac42287b501960b94190839b0792070438443c986421c7428f8491168a135c159868b03e2259a065c0810876163403685ed0002214c2d189b703ee001c42086ab108a1ed432d8321073a0fbc38480cb12cd0e760db839c81970b1c190871d168a0704159871901950bb65988b91145a18dc159879681030004429865100da10c42c68007108217b40fb8859108a1ed457b85d501020bb442785770d7d0bb60668a7b04db123c2d189b70d560f0c1e3826d0a420b9432d8661058e146c1a1832706e509b663482ec810317542c6806d0bda00042d189b7000e210435588450f6a16541468ae70a660804136855507760f0c040884f11f631a435b83c903750206424800710821aac42287b5095a02042ba83dd0d831d94041cc030685020600081f710b2001c4208399078a08e41228c07104a01ec1b8880901021e34084804101061f8235fc8530b461afc1ec83e31092088467c45ff89ca119a036c06d0b1b0dc427588088a8f001c42086a3023a0eec329884e896b18845eb436781621f82036c00710821aac1b88809064201b400081f710b2139c2768657084e2bdc0e08367013e11c44b382390a8e12d408287628a8f001c420884504721ebc25a882486cf001c42086ab06420704000842700fe1ed42cc828d0e121c34394836689c7195c37f82b30bfe245a1b3c65712ce231412481230566285a146c8fd0496151a0e0cbe9068901b600081f710b2001c42087b5109201b442986a10da61b5c0e0880909da139c57b85d5142206dc676846f0b5e07dc1cd865f12ce0b1c38487190f3a0acc065c79f049218da036c0010b5e0efc5fc8001108a1ed41df86a309460ffc24881bb0fed000603f8007108221143da88570f52214c065885906420d9c42482210b520dc419686a3101235fc1ff8825041a1bfc388806d07b20a343f084e709da02c42518af700c612442ea884d00010a362aa85950a620a321b3c0071082215c03f87a901962164374837110120d9c3f084e709da121457b86c1139e1724542882486cf0dc440484e712fd08be08b819309f606620d2c07f01950356332851b06ce129406a812282bf2e445bb403183ba0694003884107522314088815f12ce08e401888c10faa1ae427384ed112e01a42678af70102301c3c64031800e21040ee81a51182138c0bd8031073221143da810501e61f5403a83770eae08bc0f6800a89c7001c42081a503ba138c35c80110742215c46289170222225c100815b109201542d7846f07f20eec110818309da15062738af689c7001c4208093190609a64298a2d104906960b5835d000e210419080eb0d560d0c48b8239040222620b5c00710820c8408481070f1a03ac3558825106e214c350809309da1ae400886ed150a215c42c85b1052e245c427834310c61174134884907aa11bc579854081271a842c6403583ba001c420826710921b5414b884f0996024c0ae80eb145a214c22e8a930c46168442b8629006a13c40b54093909201c403b800710820a5c42781dd04ce069404980eb111506960038841052e213c26586d5150a190c0d284e291171b540038841104a222c4244897800e2104088887b104a07741bf8859052e213c265815f01d6222e5168853150a117243dc1dd000e21041ae807b02c6132c427829710b21bb461587da90c7001c54488408def1aec37b4023804600a4139481b8cb6206c32c432986522b7241bc007145a21021c2c4c1093214520f2c48f099a028c03b81e5123e05921c1c4cd106e0e141c187e50a2e1372003c379000d2136220843f07f1206e05f87488f53215c3d486a10eff0044369445584722b8c12c4007878a001c3bf845510a5001e09c884310ae0e3c00388588eff152c1c788430272032c42c477b85d2094a3bbc3c308151dae32b85d5108a1ed407f8ac5168a12ac10083bb0306214c12e81bb0df11d8e51484ab0402224c4c2472f8d421cba3acc1a90a29163636984e708cf181c3bb41c183822842223c48f09ee163220cc229103633da197c09f0bd502b62e480ac8657111c05b823507ca06320f2c0af0a92079420c816307b2338a0e1c201128902b603d84cd10c501363ac832f0d8604bc1bc835b005e0cac1c7838b015a0e344438259015e01d40e1889702b60134075846709490cbe1b8835b025e0e341c580af00ea0e3c1bc802f0386056c0b184c9065e208c399c8ad03ee15ba197c35b0d8604bc4b6832f02121ccc44a4759871e1d62095c35b02551d661bc875910321d8c46a887d06de213c4a588ad09d5))) (q (q (ReplayFast.packedGroup 6 0x5fc4a680010f3e200c442835d0fbe0fac03d822904fe239c11c820d18351ed60bf88850f3e200c2cb88210b1e167c45b810314520dd4100894d13551e7e3cf817f0f9e23ba3cfc8a30f3e1a8447381a5110a0de443783210f530cb437ac6f50fa91e7e0bf85971042228c3ef888506f221bc117859710421ae436984e506ea25fa117c297045d165e3c8859710060de4437832101fe0cec100879f0002086c47384ed09ce12ac4498ba08f3f08041848a1905aa1f423ceca2908f328ec01284788f2f03fc518477194621dc22cbc59706ba1e460bf88848b2f165c0bf888506f221bc19080eb067608044b38239113205fc46488848b2f05fc442837910de07742cb88c08f1b252c00044158dda1052163c2c712cd0ad615a80008dfb216c026882889eb13d43648ca88c031bf43c886008f0f1b1c5ea4779942e2d1425286650e521c9c38687870a060a223b5cd27113d03660b180d902c90a3e17a828e8ed313ac533881c8ec724cc00047138e261ada17cc5ed0c320be432d474d8b42240a1cec4e30e110be61758000817f14cc31486b118aa23f41e483dd017e1db43b3874d0fee196432d847505f106662378d2505ea066433041318b520efc098839d13f102d629187dd016a2c2a3accafd0cbe148c3abc2f50fb91d561758c2c8e6304145ee46ef8e2201943848d3714851afe2378c990e6d13662fc84d88ce719cc36b86b9100a12e625c87ee8ce71afc35087150fda1bbc3f7832109d619cc3f3810306ea0cec000820115920c2416a46ef86e21bba38ac3790fde12e41c788048ddf13ac3f346bf89d619cc3f38cfd06ea000235ac5c507a11a5e27587e70ce6020453387fa8ce7139427489528cdb1bbc28486328b3b08d42e5453986de221a162c661058a196215fc6a7057d08a62e382291355090e31486df0b3a18a4237847508d613dc27d877d0a722c4c657824283330f84574876500be213438e419389f62fa40c984af0331195627486410c8b13946b1461f96ca0a5c35c45ff8da61a342de449d893a179607580e8844b0894000459b803a004c00d83b48b1b01fc3ff454591b623a42a288b88aab10bc1dc45518d6a31da2a3c0ff00fe30a448b45418452000229dc983038d146e22487550836103a279c4e909d62bc226ccafd0cb1122e3538cc0817b02f426c44678d1e182c4824125824a1f2c394853b047e1da45e0444f8ce60002226c83300010c4618880008897236450888ae882b0d7420a838703a909a6134885a886314cc1df83c30cf510561d4838910a90f2627a8c32839306dc0e48708878b128c24984910fe50e762fd85f30b520efc5e68130873732140314269910e0a5c43e41eb9ab212220dfc2c70b6d06c61bc886082d70bbc4da4135918e245a090c2970ff502fe31483dd0ece04844cd865b017e11ac3e641218be217e46578c330df1046e122856481270bac4ad4035931e1132018c21b0ab5001e160811c8003001c000884302361fac01a83a1074600c201ac035000e2124049894f10a5047607f8d18823704d4003c035109220240008843000e210435588450f6a040c08e87eb0236048437686f310b2215c50884ab036206fc5a28a31077a26ea090c03510922024081811d0fd6046c0f588530d4221143da86d302d617b42338b7d10b213542d7846f142212ac0d881bf077a048208dc0011086001c42086b90236078c134411d820600d41cd86a102390e6e01a884902060004421839b03d6032c42b8b7d10c90e6e01a8849023627fc4294035806a213c003884107360a5c1ce411b8d42046a1cec4eb14ce20221cdc16b10b10e16279837282d700041bf8842806b00d426587eb098e12b40008843000e210442287b502d62024117837f10b108be0de80ff06420fc45628221145a0d4410684ab168a03bc23c85230ef21c042a8847503a21ada0b5c03509961fac09ac4ed0ed6150203cc7f30e36035c3988168806b05ac3f584ad006a20241c280f9095601e42a98a2880f312b401a880902d61fac1c280790a66164c2ab82010aaa0f1c1e1839b104a03e410684a5000e210407c83eb000221143da8c1b0cf608e41258857129a04642e483d280f30e6c41284ad045e00d4404816b0fd60e142a580011086001c1f383e305d20e7409a800f0faa01e44ab439d8d3a126424d85e50c1d0e6e2568035101205ac3f5838501f220da1c2c007108221143da88530d420fc408d4253813e1b4c693861e82d708bc000884303c600d41178007108220940b586a10da6119c542886882d720944048853020620da01ac0350fd6001c420822f0002024c429817b108a1ed407f83210d560d1419d8115134100d6000884303ba094c01a835d10f61a5a01ac001108607741f5882502d6057403b84eb006a1f6c42c42538222001c4628840845f0004421822f0dda2162117c001108608bc3798856845f0e141cd86d5045e19441ce825307921e341e2822b089d0f261f183e7093605dc2a1875909750f16117825307c60004421878d0c8a01cc20a821709160e8432a439d800e2104127c599049d0e6e00388410b1e0e14174824f8c521aac56b8683049e0d1457c86de870b001c4208825150a1b54003884107c60f9c117800110860df44628111070a190a117c0010d72210a110c1b5045d07ae2a5811d844212aa08dc0011086) (ReplayFast.packedGroup 6 0x1d7441080fd1032168c40787ad037e0d9c1468af105620fa43f08967061608e41418149040214c434789350aad0ac602883e90c7e0f643548a5b09e20444373853d0fc20c2c141806b04021e9440b881f093a0cea146c6ab064221142d1843b088a112432b841107b21aa424a87fd07de081e1728c4d0a4106fe266806d09e2141c6218af107b2110a0cac0510a960694411875d104203f4066881881fb01442a581a510460fa403f88070fce0e6440787ad01fa204c1df86a310920efc2d1807f06ce11bc1ff82b107f103f6174807b09960f8c0aa844315e10236403808d101903061dd8652811b0c84028880f0f5a0dfc3ea8967118a208c058831504720444046833b040203f41ae87e7032a2084311839f103a0a0c10d80c10b2e0af20cac8c5022e259c0f786ab0f0e1dc4167879716a61b6c0ca81be81fb014440787ad0afa32c413f881d073e0ba403a88211026001c3f3408d81d603fc48487e680a303f440686a7101e1eb41b78051040e20842cc81f710460234058838f10160a344b38249074617b426f881d0b2a129c57343a386421b4c36b81c107390c3612481f285470c2c113808505aa118415e408d81fa20341b78051040e20840fb87e1104501be1e6808d00de089c39c804080a303f4406807f092e208c3f082a301fa203403f87e706de0c2c03a80a301620e8c40586a1103a14cc2c9830d104223f4190849710461a9c3d680511026129c48b896704920acc38488450382206436b81d70992142425944a78b260c84196880f0f5a0ce410684a708621292253c5330b261d1425385f50cf501461f58b2100a2080423cc57705050c3607e880d00fe125c41186a1103a0a8c1b780110b2e0c343f0897710262c841df833909550e8e07e880d00fe1362151c0fd101a01fc151880b074611e426cc497067d11e61b7820687470a8c40580fd101a20840fb833f871e208a151ca85100d07961868098829b325c0f280ae81fb03f419f880681fb03f4353880f0f5a0de440586231042166423c86ed0d720e8c1d087d5104605343c382cf016218a411c824b0dbe0a8c3e684fb09b111e61bc880b064203f431188210b321e340f187e70b9a0f4e46389f081fb203c40e80fd10421bcc1e981e306f21f9c405884d0f510f4e07e88210de6201c4488a2901fe1f9c54281df10150cfe1bc84da81fb03f437688230c520cfc3a6837910150cfe40e80fd0dda208c2c986b9198608e43288399101e1eb4403837910160a5c05f83eb077e2c842ca846f00a208042fb83f906120f4a07ec81d0d4e11e440381e306f21f9c40585cd197a092407e821b067d03f62998593101e1eb42ac80fd08622a6219fc80706f2202c0f187e70d4e173465e85930a6623f44628399101e1eb408b833f0582206a2e6c62906fe208a23cc47909b72a144054479903a11e43f3866f07030d641c0844c88f3099c4488ac488c3176c578404b80962c5c3eb4197832e140a0e1c6510022038c411837106ea221c3c683110b2e23a41bd8831107e136c23c809909ca22e466483bf08c2070c16a44798022038c4118371110e0dd4188859706f61944418883f09b611e427744db885a111456385cd0ce911e6071882306e2221c328801106ea165c3698831107e0de44388691062204e426d87d518f623144bb88db022211e2426c39906421f22424c4e509e507a63ea81e91105211608f83449087092411f88268a7714ec14348418f720de43de483d82fe20f201ec03d189d124e2728b04824b2fa409240f1892603c4252483b90b601fc3f64667878e10c2331cb470ab615642fa858d8a6e0f1207ec3c701fa2802233c6670cc60ada114c58d1101000611480008833119c00042a388320002129c2a304a5053e0a78000906f33dc0004313862600023a5c74b000112c62588000812f025c000425f84be0002103c20700011d763ae80008033006400047d38fa6000220fc2a3083d01ae03580008c7f18fc000483399fa0002230c46100010cd619a800083f30a8c0fc40cf819e0002412c97d0001044e08980008a33146400041b3836600023a3c7470001202667f80008ff72fbc00040e781ce000216ac2d5000104ce09980008cd319a400047f992f2000209fc13f00011fae56980008c37186c0004177854605da3e8cca300011f3e1518c148f6b20ec000479f85462e5217fc2ff0001187e486800086030c04000461d93c2000230cc9910001184e4ba8000810f021c0004085810a000214ac29500010abe157800085230a4400042fd85fa000214dc29b00010a6614c80008c17182c000408b81160002184c30900010a8615182a085770aec00042b985720002047c08f0001023604680008113022400045db8c3a000215bc2b700010af615e80008b2f184c00044df8c320002113c227000108b6116800086170c2c000430d861a0002187c30f000111e626987f882ff176c40185971042099c0bf888506f221bc26f81bd01ee11e448b44df8b2e05fc44285db10060de4437882101f2245c1ba82010002253416a84de8bb705fc442837910de1e7c2cb882103c6187c08188d906ea12ac00083bb01ce194c2ed88e68f3f165c410837502fe2534000879f100622143da837910de0d742cb88210206245c25584a5040200b43e788b71406239c5be86a119ee08cc15b47cf8402)) (q (ReplayFast.packedGroup 6 0x8448b810b8206025a061c06501c623a4061860b008220fc10a815900420cf41af891701d6040c02186d305361a3c34985eb06da35940d182d9030222e42a488c081c701943c640c3846e010c0818041018501961ba8043036623a40858375008613b4020883f01c623bc175836f041e056409c8021114e1f8c4a08917020a03cc13884e7047a09141208cc904ee1c0437f85d50f321c4431b828f0b6601920d9c3750086010441f802109ce083c07188ef0bee0bac0ac87e309da33242ea827104820bb43e14159808220fc2d888ef01c605640214195879e194a020c041142a0104443894103c504fe09f8042824f132c028c3e700a1018e1ba80428083010447480630776013c02181b30042018c1dd804f00860dbc443835d03ba13b42558a7b01d6236c4e480ab15820f52031c04111d2049c021816f0a720104474802103ba08dc30382f1112a018a0b7c0cf046d049e02088e90d42008419e810306e2245c443837504020d7418484df057a08cc15b40638a7e0d7435081830ac209f4460404180420cf409381bf0086074444388ad06de06543478693008217b411b829b101217ac0b783970ada10e2020c02104ce049c41e85a306420cb40df804303a2221c1b787e3114e04fc44a813900c622e403d81e900822d1c1dd8ae704da194c46d40418776008445387e30402154c4db80d10476034c3d0808b008108ee190802f0376070435b41e986420cb42d18663041a24c42f785f50789018e2d183bf07fe28ac351820d0dfe1c44676806283a306fc0218267024e20f42d181e911720efc2d28a2b00aa07420f4c1bf008600841908267024e20f419685a30a96229c3f183eb00f6074410d84090bee00c419d8b470aae0eec1e180f30a6e194c07488da83a307741ae802112ce230411c8619112906fe010832104ce049c41e832d0b46152c45387e30206299c2558cad122e129446d83bb041a10c432941278022038c021837103c6221a04bc3130085008643883790042025c402410b850a08da010c021107e21c41bc888702160dc4021836f0d220d6c09f838d07161f4c09387a10da21fea085c87106f2221c08588ad0d6506661b88042832b0dbc369860b046d042e0108195021620120cac871004220fc026848f032a12920a6c4cd00f605320cac1031371042e41f88710216025e03f888680430654010807f1009008604b8199004223a402181b389da06ca0dcc25b05221cf2010c19510e2025c0cc81b905e604e402188a70fc6169c10a813f0fb20e2c1c688950162076c33484eb0f4200841ff8b7b145209c40db80f30dde290c37f806504761c4a0dcc04301c623ba0ccc36f032b21c41bc888682b316842d588e90b720eec027409786e20dd404b888682a3040c5a2411f89d6010a07ecc65137d034616381b8819b07443a48660813b1724324406f8532186a036c6f103d101ae38c878e80030c24000405185d201ec3bd86dd1001010e021880b00a20de440640518086202c19f81f70ade0044410404380a201b4021806f0a96033441181a5013a01ac2d586ab101e1eb41908a2d065a03fc0798967118a08f412087010e0a1d4c3cc872906ee048c5f581cd0c6a1b8c33f86c9123617ec3f940cd813a2064028806d00862084035806f101e19b43f080b1064228b41968967118a03cc5f487ae813b01440368043104201bc035880f08c6208c37486330fc213c40588b9f023e0c84196835280db0fa41f3882308c62062021c06b00de28b407f87e70b5608545a380f306420cb4028880f0f5a034440c80431046027407e84b7019a204c1b980e9099a13c403640fd847a259a074c3850fe50276035806f145a03fc3f38043104603cc190832d0d56203c04e86ed101a0bcc21381c10f5e319a068c06b00de28b407f87e7042a16ac133833d00a20ffc06888130d321a7424c849b07c6132c30782d1031a18842f3875515e20064222842900e2146a068ca2d01fe1f9c10a83210d5601441ff88130996150c0888344813b1ae436b880d03ee208a037c81d00de01ac133833d00a2208c231881908ba1a8404e83651041027640e806f00d6099c19e80511046118c40c845d10261a8440787ad03ee20341f6815303ee16d435584f50326284404682f5033218942d9408d95d22bbc3ee406f903a1a84028809100d61aac3d686d507d201bc26f878d0ec6209436b880d1042109c19081c1011a0274409858904ca13bc2e0881707ad027617985b11996296416385d7013a2dfa046c06f0f1a1b5c3558763101a0c840e086570d422094410842700d6203c01080898f5e259a037c36f06fe2032035c051100e0234035881d06de039a035c08d100e01442a5836f034a208c03580110b2e0562035c577100e023403f87e706de0c8419680510a960694411875d104203f440c8195102601ac578806f0bb606fc03d82e907d218fc3f086e5118a0c2c151808908fa1934088828705721e94068869906d20544074406f80a218fc199806f0f4901ae04688210a9606944118051037e01fc3f388070d560dbc190832d032a204c03d82e90eba03f440c896704720a341ec8a5b022201441f4863f0fc21b94185864d050601ac34c869b04021e9440f85e506750a363728166837f023403f87e7100e1aac1b78321065a0654409807b00a20ba42a581a51046) (ReplayFast.packedGroup 6 0xfac65a837910d61aac1ae82670fae226c1cc851d0a4606440d6837f0faa008403a84f50f0e0334460860101d62dca012c025110201dc1b7837100421d74424402586fe1ae4133806300821a3c346837b09d6010c081891704021f540ec86b90062028418782d50c96259c11c8157031a174c1f1840108060092031c4eb00c5063e0f5866a82eb1bcc2cb80df8faa036e2428d7081970b442f540ad80622212036c4e70085013e1e7844e807b01dc0d2811d10ed00c627286eb184a00f40368651006202b430186eb009e1b4c34984eb03ca0a6c404860f02ea32cc18082b6815b00f4010806d109500c6010803100ed013e036803d004201dc0d28877077e13ac0278042806300c410d80da80ef0694440406d80da1bac03b80ad184a0262056c06d00ee163c37580ad0d421e343df88470b76032c20f40ad80ee01b427480ad0b5616a45a580cb105d02b62c786eb0caa20e42408b968133164c2d0883880ef01b43288077046202643088b09003a004c00d8555076a165c2d4878b0f2602b41d880150ce5026603b8231062e01b42c786eb013219d4423847f1ac616a43a84077862e01b42c786eb0ca2167c2c98965013219d4459847f031e1d42036c07700d9032e37580ca80ef13ac3758603050a1b4c34981a701be06641d481af0ce606fc03b41d18c0611a416885ce8387299c43341bf8a561334338867505ba117a06fc4eb01be010a0d9c4c90d221a3428589d081bf0dd418840db958a19ca03bc1990faa0df424386710cea117c2f380df05ba0db403b80db02b906be09c8362834f0c5c375860303320ea4275804308da19c433a85e704f60dd4233419983b214b431e418f8c0610b429f86a10d69032e24082350c81026618b809880db01b40c786eb01961e3427484f31ac6040c10a8ac50ce60d645168b2c831f13a45a586eb062e063c0cc86730dd60c5c04c87510c4613cc6b180f913fd06660f38a7c831f19442cb8b09031e19cc0cc819f002a0ec20cfc6110026007400d83b50772194458485970bda1e4c5a5821102dd06663288b090b2e17b448a418f8c220074009801b07660ed43288b090b2e17b410d8937137a1d442408235099a10320b7c6fb13e1032e1ba84f2807b0dfc01e40c9877a1fca01ec0c9007a13941b884f2819300f4040c4e9092500f6375803d0c76063a01ec6030c761bac01e85eb0d1e1b4a01ec5250dd618ec30185270ce2143416680af0192067c1828307010200f435e835f019618ec275816f008500f62f4850d0dd618ec30185270ce20c140408199007a1b4a0ccc32b071e0b4201ec6a109d6010c29286eb0c76180c29386710a1a0b3405780c9033e0c1418389cf0102014c16e840f007a0e3c1af816502df1a5c513816e831f180c40a416f8dd61bdc0c0887d0fb6121c18d86710c0605ba0c0c4eb033105be27284e9182104de265813682870b9c3cf8884827b1f4c11382b482571f84010411990b607dc4374115831e0d12085c29710690366329886680630dd42a58021034a1ef410d802f023e00c43438685065a0cec07982cf09460f0c3f840318a9600840d280d9023e00c443b88850f7a21cc10d802f022a20a4085833d0642245c134832d01e601444a28ae7078617cc15282cf0fe609244664051899601ec2e485bf07ce0f8c028815508b10456021854b034a1ef4439821b005e16ac2ab81ff17d617b42fd86d314520d2c34680f3059e1fcc1548271047208fc11a85bc8217152c0d2885b0086221441486fd0b920d6c03d84ad0216014c13c825904161c8c48e812b18ea069a085c07b0b92152c08585930f4e085c3ca410b8ab20eec1c5838d0f8202ba018c3bf0b52152c0d287bd10e6086c0188a010ab217cc2fd81050b190366008854b004206944428375008607742a58021034a22141d0821b107a152c0d288850d720ffc45b87d500ee036446c84cb06f20594503886e81b30a5c1bc886e8197036438b405d89ca017436940c3805e07342578c50808320cc2748644806b0c241d440258a2e02e2010c0210642229c3f18041100a070c477803500fe03fc4f88887145a080410d821d107e0c2400388b9004a1a3c346837b05aa192c37a896705d22232033c1af01a204646428582804b00d40108321008220144f8821b00fe00944a088330ed500d647480250082201403f89410f1a0dd44dc4025808220140e188ef004a16bc2d188e90b3202442c78021064203fc19d82010ace0eec4a185770a89009602088050042070c47783210fc6030c19d8187004a082401a82ab043211d4032c0d10eb500960108041100a070c47780c300ca229c3f1810b008611dc1f88321067606f40a380250f8e045410686ff01961c44291847500cd042e0108041100a070c47780c300ca20fc45387e301da23a44fd816e81db061c190833b06a2001c160820d01a2038c2db85830285038e0e28c851475030e0208a9e80cb0104402802100ca0c8401780ed022a09ac19d4097840a08f448b813d0681019602088050042229c3f180ff158a285c516820f07e2151a020c021064200bc020883f00ca042c47486a109be025c081804f06760eec10088bc812f038c06188ad00ca025a085c0c301c622b40108041107e01940858a2c82b31e6435b86371519038e0618a151281030e03280e311d2030c020883f042a)))) (q (q (q (ReplayFast.packedGroup 6 0x72062c00d046a1bcc22f8071803a11ec0cf4013801a1bcc11a80c500e2031c0ce801303a3003423d82350de6067e308867506220dd4123419d8c0617fa063c875046a00c43798641002618441e682710cea19ac165853d03be13442064071801a1bcc11a803107ce16fc1f1801308f6184412383cd0cd6104413884bd00aa01c4063857904c21e0c38a40c78d1e1a6c2ef40c5801a1bcc6128235076e10d42aa83b5076610a43d180c507ce16742bc84bd018e09843e08127015e31cc67340c7846a1bcc0ef879312a62d2c2d5819f01b61f92062c00d046a00c43798c11052e2cb40ef879309a21034209848500f9022618b80c8801b022400680a78b2e028e1ba806c801b003404480a3085601b41ba8103062200c4379884713fe20e41388489018a09b2051c00d0112211c26a806d014e00c401784ab14520eac1df83bd078208143eb889d0cae28c43ea86f90dfe331436d80b10c621c22006c847116607440068781105d00363798847011222cc1188317073e00c4328842b001a067406380a305b2122449f40c78732075405787f5018e193c5624231806222243e2835706ba21843fa822f00d9003600683a910c20d7414b87f509a622bc24c83e70f2e10920e8c0a7011103261ae81dd0751029e081806c81131bcc42380310ca20e6411f842d0baa08c422f86030142063c145858f011222cc3e28889105e00bc10a8ac514521fd4398810301e6128416784a303be0f0c3e480a70df102263798847006208fc301842d08be063c2c782310baa2f344a787d71072195c0448a2909562d1401682050191022637986030da61a34216803102f608c441c8657179a19441cc810510be077c3e481d103260f64692808884e30e7c4f7423f847e1d4412383750c22091c081831108a209b211fc8470ca208fc4b28d63048e040c2288375062209b654582bc847f00c4379823f1afe2d2c1cf831707fe080410d85970c2609a615e80c5091108fe5018246826310ec228824707fe04c410083110579014e265805283471b8419d4179886e20240d18178835313040d4823e84a7091c129425f82e220220b2c0710212059212dca8510b5023e04782bc84a701b4582424b87b20f8c30a887c83170424083881080cf03dc033417b82f613ba0bcc17b02f1010e0c5804283a7074c0214087810e010a0c4c1890085022e04580428213042402141e183c2010a0edc1db008507760ee8042820f041c021408f811e010a123c4ed008505ce0b98042830b0614021417182e2010a121c6d50a5d08fe36a851481531b54054423b8daa192a010c6e7004108de2868020846711c401042298c8e0082108c3910041082e1c98020840f0e2401041fd870e00820fbc395004107ce1bf802083e318ec01040b7816e00820f7c38f004107b6374802083d71bb401041e987d200820f2c6bb0041073e35e8020811b02340e741938d62064a0ecc2f70ef90726356824283831a9436c41bf8b621f0a0dcc68f04a506de2d78a2a8127169c049413d82fe223a037c43700dd027618c809c826f08940dc401986620062099c4cd09b9048e18c897681ab0f9c36e40a18c0611a2042c17f11fd01fe303828080d312b41f2404786e2010c00184ea80131b5c010400386de000a002c04700920d043dc4003810a0024002800306e20e6424f8069005e147c0db8321179601fc19c84a512ce231433281ef09c61c92042c009000a000c017837107320dbc0348321122e2f2c5e680f3020a0c84017807f0a3e0a2428e81c112ce231404284e30e4a0724091824b05a60dca042c24704921adc39380d480d72d1419d8a01080e1be2004c38f0009000e002838f000a00bc1b88399000600243c8836f00d20c845e58bcd039a00141b88043010a13b4273842709c61c2403585b10b321d740df8d62810b07342d1806b084e0e72035c2c7040d01a6021883b075a04cc258882d0722042404584e70fc221b40fe874b010a01a4413835f1afe056c6a2813710c10026002800309e20dc4035800912cd01ae008804306de165c40a863b19dd0026024800509e2004431981cd0496002446880050daa0ebc248848f0a06138c3c2400986420cec15982930e1100161cc87330041000e1918009000a07b4278802f06e2010c1cc86d506de07643c880a103de07c419d813d039a092411e824700d61a2c0f485d5083a17742ec81bf0006168c6638229107212c412f87a28007000c00281e5136e196435b846f0ec20a7a035c491091e140c213806a83d3001426b86cb084e1c320f2c3230012001401781e9168e12841e184270d16135c39b413d8e8e04cc2ac8b4709420f0c34584d70e0e1b2a050c39906e2010c278836f03b21e4419181ed12ce1d1c41d81330962083429b882d0fc207cc2ab808b09ce13b4050828b0bda004c2c2813d1a0a209a0ecc0110b2e18cc40a863b19de09244b341bf89ce039c2d6413390d6139c27681330b85021605087d3010a089c15e41af85360cba0d6c43d087e156a022c045009209ca0d3c50900410436663810d0a1d06661bc886b122e066420a802083330de443582e90402163c03d835d0c52231c18480cd8aee09fa020c7ff08de0fac65a87d71136010441c851d0a4606441bc886b0d560dfc01082970f0e054c54286bf15d20ef41fa40778d6e22743ee404188de) (ReplayFast.packedGroup 6 0x840fb851280830104053c00f042a13fa04fc233035d0106003800f013e07e40f785ab17d61cc41ff885b04b60c8451680f30942128c1e180a70bda0102053c5ab17d621dc43987bd12362e4403285310155027e003800f03de08541ff825b013e029a055c0e9110a21f40cf859c813f16ac398821510b628b407984a109460f0c190802f0bda153434585d90083094c42d887710e61ef4020809f046617ac43e828b01d208f446640a78b561cc43de885b145a03cc439815e811f0834333408597d21de202ec00f0b460212003c1f3000d013612487f2800f011c003401d83ae01341ad814c800f018c004800f011e00c40bf88730f7a00743f7811f03de017441d868d0d220c84533800710fa21dc0d384c7015612fa00ec009011e047c081802f001e00c40bf85a314ce21f40d3801d0c420b6404082330a6627fc43b8133015e037c1ec8570811f023c0c088288133182c5a5408f8302047c007808f0ce603dc3c0408f801208540408a6710fa069c264801d046608a45428b2103ae216c43b80b903ee120a03ac0471051010604f83e3018d006610580ae801f003c0238880801f00641ba800f03d61f5c35c889b008207ec00c4041801e1ae403a883900321bcc47383090ffe040c514820107f601044598199135501d600786f311ce07ac00c86b911361f5c1bc886b02a613d4053401983c201b400786b900ea006407f89170de6239c12384ab0cae358c2ea81c48113178c2f085ca80eb1ffc00786f303d61ae400c807506ba022414b88d511ce03ac0848107122e1e8c10082a70556043432d81170c52049a044c7ff001e1bcc0f586b900320a5c03a835d03ba23540c989c711ce0e643eb88b3198e11bc50888a5058e0fec3ee407591ce226c3eb883914d62b542b2823d122e13d408280f300ca00a638585f10bf21c6a00cc00f0d7207ac00c80ff122e08045a282210732226c3eb83770ea61d3c38f816901ae345441c830905aa063c012c5db011d0066036800f0d7207ac14b87ff03ba235437988e7073200641bb87530ece009441c835d07f61f5402088c500ea22cc08884cb02c50096012800f0d7207ac14b87ff03ba235437988e715aa2a141f080291166132c06a87a30212022c0b28043074a091c0b340299a4a0102012c6cf001f078404c87ff03e6009444d87d7045e07cc012829711aa02643ff8221001e022407f8b45122e05ec15380b30bda226c3eb86510052045c0dc83e307ce0ba40a4813b04ae178411d417b8112182c2ed818e822f239c4598cc714b102660f1800e804b018c044860b0bb61912007c02514d62b14012837514d620e404c80890bda226c3eb837910d6047c00780f3020a0194059c06d12c901961758bbe804b078401788390132022405980ff16fa17b43eb832101f6245c102826b022e009458880648167022430585db1ac62df42f687ff070221ac27280d1070221ac044860b0bb6358c26a889b0fae01b4053c0b3039a1b12012ca850049026656a8099002502260c481e30112047c1ba81890da602243b488d50366047c34981d105fe05e465982d481130624369869303a210dc2168089145208040bd81e314d607f2044c18903c6062408181dd01d60224369868d0d1e07441cc837910722b5447381390baa226c3eb886b014e1884542823302a613d40c98758814f21ac41c802f0bd60b44542818d02ae0f642e9863907c6101405388d48113062400981d50206077c4358089150a20e20eac1890da6074421b842d145208040ef817b10d60614044800e831307442ea889b0fae1ffc42f81d511ce06245628a6b041208640778b4509561fcc3ea83bd024622ca0c4c1d511ce00c442f86d303a210dc216817b1516061618886910d261f4415b82bd052a06240c28087011602bc53b843483ab1ffc42f86d30d2607442ea8437085a0754562820101de12ac0bd81c503fb20240c2861c838b00b45a2889b0fae082415382ab06f21fcc435846b16e223dc32e81cd038a0b1c3ad41d58ffe074403187d5061e347416a41d183a2358c0f984e9048e226c3eb81d50ffe07ee11781e186f221aa0eac247020610ec44d87d703c620e4228837514520e041008205042621ac0a880f103260aec15e87f301660a2c16d863104820b220e8c1f306f221ac272806d11361f5c11787ff03c61f5441c80b112ce22740c982410d6d067e54280b6833b08f43f94195889a07843f2401b862a006a0c7c06d1ac5059e0b981711ac61e8c14d808b05710576023816702ba21f411a8031002219042328c0082cf16fc023815d88be10b444088770062180c008818f073e35fc41440238b42091401186c107ba24042ba40df899208dc2ae40db87ba0afa065c061036d031e0f4823301960632062c62711e9029e671815c81431a4424d8347076d01f60ca812680e311dc1f8401d834e0794010401b840e07f40574013801a07ca007ca6b122d003600682350de6037c053800d046a1bcc00e8013001e01c4050801b08f6184452480db04e212f4224841100fa077c13086d30d1e1a340a440a18c062ebc3d94071801a08d437980710a7a29242cd860301bd01c600e8013001a08d4379819d03a2006a00ec00d0de608d4062801d033a01c200ec23503f614f40508a4900390316217800d046a1bcc0628167027607ec34680a11a4e)) (q (ReplayFast.packedGroup 6 0xac0288007001e25ec25c402b801e280c1df80e914f61bf2010c0270016001c0d2894d107a0084015804d01b601463e4835700220652024c00b000e1b1c205402b8016253441e800710ee12e42cb801101fe036c04d802b14510086003804906ba0de4430800d00f617240104049800e003c005887710b61bf42cb801100f617241ad84f701361edc14386210b2608e424581c0804f20f4013894f001d009e190800f000e0cb419e8005001606944a686a5004e0b840248051009a03fc1178221122e09745a2820d06ee01e43cb87530a6a0ca40dd4051867a001c00284b902ba08bc12940498642003c003832d067a001414b86a50a66012402680ff13e209745a2820d0f2e0142026c00b0fea17240ba4049867a001c002800b10ee12e42cb8011045e2b1404d802b84a608042f382b6804f001c14b81a5004e004c06f4027800e0a5c00581a5129a157c00785930a66001c35281a5001621dc43e8597002201ec2e484cb0136188415f857307b208e410b8282802b1fa428086a5052e0884574801500b20fda00ac7090d6e1bfc3a0824d1705002e005800f0b4a0132005c015009a194402e800f0bee086c00582eb02de024c0d68a43069e32140138452801700540058047005606c443b402b801e01342fb865100ba086c0b78673008e0124015806b0d720e0a035c00f04360134328805d000e17dc035816f097101ae41482e904b2001c35286fd0f2a133403d835b042e0a1c1ec8ce30e550126007821b009a194402e85f701ba209c087816f0ce500ae007821b0b220132005c00f009a194402e821b0bee001c35285570a6e245c1a7802b01a205b419089d519c203cc0058743049a0d0a00ac015001e0134003866f05d6194402e85f7037e18b46338a43172205b41a78049004e2e4c05780f30e7d005600a80af036202bc00a800f009a17dc10d865100ba05b42ab8b470d0e02dc03589f10e2901ae3dc806b0fd902de007804d0ca2017410d85f7000e0d3c1dd816d15ce13d4390876507be1abc1bc80d9104d02be007804d0bee194402e8007016e0cf410d8321122e0cb407984f5015d00560038047009a194402e800f0bee21cc3de8877002a20a417580b70e6213d43c08b41172203cc3f94015801e01342fb821b15ce011c174801510b609e412c804d000e194402e800f0bee27942ab8531088e15e443e4015801e01342fb800704362b9c0238297002a21f432983bb069d02262e580890af20b5c11d40db81f206f43ce404d86ea013205bc5fb0219014619486ff0fe61d9431780da809b013408f800f0b56086c5f58051016e1f7c451880300d703fc12e806a81931a9419080fb0ebd0146023805103ba02dc06480e986f21f22064c8a30fbe003c2d580070d4a2fac10d8297122e236407583ff0e6203cc25080c9116d02de02880b7001a001a064c2cf0946132c1e1819d0335014605b8007008e014444240b7801e086c003894507561a9459885fb0b5614cc17b8beb03fe1e0416786570fe60a9419b898c809b013441e8007001a001c023805182ba094a00ac007001e005425c404d907a00c4007804d008e02dc3e4821b00a101ae07f806a80a32b1438a404d907a00c4026883d000e00340238829073e014442d825904f20d6c48e867680a3003c10d8007052e21f402883ff10ed013641e8047009a03243e480b7006103260ee83590de6138205bc00f0436001c3528593128a0eac099853305ee2b9c2f985fb0642245c07982a5059e0c343f9404d808e001c018882910e61ef4007821b15ce17ec2f9896f16420eec43b85c900f60104232804d18021bf2026c00f000e1a942c981330a660c8448b80f309421a2c28e82cf009a0942057c6fb0aae19e45e587f0813b0f1c4508a5c80ab2a143f64053800a03b2003c1f3000d006e0f5801b0191010620b8053082100864ce853a800f001c0a38055001e1fbc10d8ac4800f003c02a81470436010443987bd000e0084442805d0bee2c0c43b807b19c20d3c5a3855703d20ba41dd83c3078e14c429b865310fa027442d835b04b20a1c25a8156813b245c07980e88043003c02a8147008207b410d83ff10ee048c0f480b7013a00840d58211015d048e0f6821b15ce17b4091812a828f0dbc02a40df81be21da066c1710d3e0db410885e9054102ae21a808f8666097a02ac0470276001c0078041011e02ac3f7817f129a0cf41b08149037a03dc0a3891700aa080406640ab82fe2d9c133815f10b61bf42568a67039e094c03680aa82bf05fc4a68149020612ac51483bf040221dc03d85c908f105265b380b304a607c420c408f801e001c0208149011d053653387c709562b140778be9078e08343e5414984ce1ef4439813b01db03fc2d180ec811f001c0078041011e04ee0f7885a82670f1c10e8944822f2fa427c89a8822b076c0e980ae813f28e40828108811f168c43987bd013e030408184a50956023c48b40c1827e0304408808b044e187412940c18666097c129409f84ce1ef443987ef06420cb40848877013e299c08184ab018221f2086c3c317f104262d183bf07fe1a8c5ed81b7041a06ec52787f70e1e0e6a04fc2530c16027a06fc05110f901d619080d1022a1f72020c04100e902662ed809881af249c3694041801e353c0238040817304f443740b38da601b44bf40ab83e2) (ReplayFast.packedGroup 6 0x2dc03d88c082b7056c3f680ff0345056e0ad8cd50241056e1f3849b066604420a7c46f0122029457483f302fa0eec0a78916825b04b40ad416580e205720b1c3bb0095055e0ab815c82bf024406b808882bb0f9c04880d707c607d406d41578266038a085c10b104d055600381518486048a0a7c201009905360f58122819b0ccc066412182421fb201ec03d02fd032652b883d14ae1442050c83d10de22dc401806119d60322003c847000d01f6050800680e301f4003400b801601c2027c04f000d01fe03f80068293188c003406f80de001a09bc137000d051e1168006819f033c00341338a82001a000c001000d04c63da800682570be4003412789be001a073c0e7000d048e3c68006823b002c3004115844a001a089c837000d04463978006821f0a14003410d8016087a084c5fd000d04062c4800681db0d2400340e98f76001a071c505000d0246048800681bf170400340dd8afe001a06dc587000d03662e8800681af099400340d59912001a069c113000d02fe28c8006816f0f4400340af8306001a053c7f9000d027e3f58006813b1dbc003409b984a001a04ccb87000d024e2c0800681172b6c003407994aa001a035c607000d019e111800680bb08ac00340598c2e001a029c563000d01362b48006809715ac00340458a7e001a01ec5c5000d00ee3068006804b1a8400340218796001a00ec5c7000d003e5f98ae8801b090417182748017152c003c01d004a0084053800b000e0694006802510e61a94007801d004216ac10a87810942094c16784a30baa1dda006cbcd06f200740128021014e001c00e8025004206943e4803b0fbe012c006403b804a001c0d287c9003a0094010800f145a001c00e86a5001e009401085ab034a002c39880f300570ddc3a980490e01009600e800f0076009419e80ff00562cac25587c7158a0f1c5f481a08057003c00386a5003a168c01d800b0272011401282e100a6069441480ff04ba1ef427a86510056038c0b7803d0e8a083410e854f009a0e2c632881b08aa196c649809a80a70de4012404d801e001c352801d04ba13d401d81b500b10096022803b000e003c00e8651034a0094439805302310096022803b001e0074026802500a61ee2026c03b02720b82012c0450076003c00e80ff01da05340058045001e00ec00e80ed104e0c2400385a3034a00ac0b782010049011605380448077001c352800f003a00ec0528bcd034a0544081825d14623314026833d108226ea026c00f0076007400386a5020628c4662825d02a202945e68005137500ee01d833d000e003c00e81a500160114420804d10e620a425c86fd013e09bc43b811100f60d6c30f838b031604540ad404d86f200ea022c00f0b46085439880450099012611e8327068500ee003800f003a168c32881a500160174002803b10e620a425c8119052e0c84196887d021221dc05f807b05d2132c1f1812707ce085c0aa844301161874210403b80ba0014005806700d6080401d88270612009616a802500da2cb201dc00f043a001c3528b4504ba2da40d2803b00921a8c2a7832880d7003c00385a3168a09745b481a500162d1c2054067800a0ce4082804c80bb003c2d182150e6200140264051864a03cc19d404d803a001c00785a3055a13d45a381a500161ddc331402b801e002c1608689013a27ca00ec11f003a003c33980f90f020134007801d0ce603e425583c70b460d545a28b69166e001c07786a500762b1200ec00f005616ac0038101003a002c0818215145a299c58a833b06f21ee40e1831f06460c9442e88610e1600c43b6886f09ca13a41ee8b2d18aa03540bc402b803a003c015859300260172015c00b003a0de401583210206001c352800f122e080410e800500a200d441580310d72139441e809909d20d543698b4b00761a4c0698178806b0d7418487d50c12259a015c1e7104e0d7401a401d80ce001c0d287bd10e61a94007802b020602b42d1801d0642245c60c835500a2195c01d4051800e1a9400786c909221cb4345403b801e08340288006803b001c00781a510521a94005885b0dfa0d6c51c887700f6007417e8255029e0a1c10082e900d60cea015c067000e06943de8873001e16ac0818215162a02b443b84cd122e216c1c5833b0d0e0c8c19281ff0aae156438585ed07761db4533887d07ba04bc62a85430c860f8c01585290a1600ea033c007034a1ef4439800f097203e405686510b46353c4148079023a00f45678745043a08341e1806710b60e2c049825901371ef44398657142e2d143f9887d0baa08ec2c54093801e001c0d288730f7a12e405685a300f203e4567820d0e8a199c54c407985821a2454c406b8d062b5a02ccbb100a31e1c3f940358d7200d2026c0311079009e537802680571a443694027835212ea010c83d000e0694005800f004220ac3d888290b2e1bcc00683110056009c41782dd07fe04c433a820104d100ae41e86f30016165c3f480db158a035c123806d040206145a54027801e001c414800d0266002c32b86f3066a0e044138297064220d4265802702061294518848d0849009e0038827052e20d4352800f105200342c9853300161bcc19a85970f6220ac06b824700da0b3c3488b4b0aa217540c2884304021fcc1e18acc804320f4003800f034a002c01380211406))) (q (q (ReplayFast.packedGroup 6 0x1fa2021c0ff000e34ec01b8826800f03fc012812700da091c56284ab04020eec026808b000d00460018599000a1ab431483c90cfa009400780430fda0044123819312a61754035809d0776128c34288a511fa2bf2021c003001e16643148039918e2b1201bc0030b3204d2007c01d004a029c007869500da001a00ac149107a200c43788a3002900c6001862902162a144df8866803f015c0a080ef024900460bb801100ce01742194011800605dc00e801106fa10cc42a807305060dec0e3401182e610dc00e83310faa0c5442887cf06d9003e099801d0bb6003a003c69b008a052a001c01106ea047c01880070006009c01981ee8023009409380110206024400f84fe8023049c0188007004a047c3698011048607ba018c379000d00261dd80ae800f001c01880630012048a018c00700c600c40128091024e047c01781190206245c10080db009a212c01c861c805f1ae40914021811e04c2009c2ab122d001e02180130122000c42d8025000e040c1ba8127122e007e255800d84020eec026400780061ef4439885b005e001c41480270f2216c400f887708de003410781430aca229448b805104061984120810500410036013879110ee11bc41487bd10e6216c048812704a6284428e80c7039a01a4006401f9052009c3c885b10f7a21cc42d83eb01ae00dc43e8c7b003e083c0a18565122e01441018241020a1c041b98065039a17c40ac401f824e130c06f4007804a000c42d802f03d2024407380ed0092001c43b87910b5e11bc04982a9114a007c31088788093000c01781e9012203b442d80490fde01c443e8a7b0776035403582528093092c2bb80d88087004c0f9403781ae009404885cb02ba188409540218be2357a006c5b5001a010c01b842307c21e24281400f8042012a006c46f00c22bbc0a2800d001d010e01b83e10eda1d9c39d8159012a072a01bc9dd1a4a016c04681cb0482020c39a401f8642196431088a901d1004e009800310b60a5c43e801f06ea009c019c2430053043c12940278022026a00fc025024e055c0aa401586421a9407f80fb16221d7a009c01f00b201ac0938015005204e409385ed0d4a004c0488027000a0dd4015803701ae0224131810b0b62083c0288032806f049c1ba82970bda1a940098399019205ac0688075194223dc01b846f018619645748c6507560fca01bc127105e2224095820f0aca18940288917047a04143f9402b80da0262013c297024e01ac02c85ed000a0dd4013806d1821009e1ba801302fe04e41cc80270b5e11bc061816b01a21f74291402780e2009a00ac01f024e01ac02c80150053028c5964015803e049c0358059052e00540518c10802b007c09385ed0026057c01480c9000a0b84190802b02d6034400a820f00a227c4019c917020a019200ac32105c21fa441789f108de082400a402b900620f410789f08053004c00f815f052e049c03580590bda05fc00282e106ea009c2d7846f018613d4068816b0cb22ba462d8c64804f01b43a8401f8d4a004c03c8027003e1ee442e882710de13d4014886709ee2dc408b828901f900a6009886f0f7221742d884f5004a02441f3816510c211bc014820109fe07740368247193a28a459680b709e213ec075802b0aca0bac11c82770cc2197c2bd805f08823192015c3e70262126c0948036805311bc1f385b1004a024402683bb08b600ca00fc13900f21a940098399004a024414b801f0216181413188d90b62054c27a8193005222bc22584fd029e02341dd805f05ea2ed402640298b621814012810101b6080427f806d1822175457e80b4803f04e403c86a500260e6401283e702ca0324002801f00562f3432b8193059e010c0a9820f0aca0bac48b823d0ee60414014404383260dd4123806d000a02444178b4b08de28444528621058e01fc3ee82d110fe02f2015c01f0d4a0e640128091006608045e68657122e03ac081810503ba01b412380b70056051c08a83e7105e1e6c5a58c9d093604a4278803782221314072841b00860abc03f401f87ce1a9400980250122228c41e88b70cae007c1ba820f03ba0b3c0368247122e2e8407581050baa02840268037077a01243f94037848e01b45d08091094612343408111069a00dc04b8042814302441dd80390946010c24686810222025e1b585eb0c421b6a00fc01307ce00cc08a8147003e126c1a68110806700943698091009a00e422483d519ca044c01983a5074e04b417f402780f2004c01280270fda21bc07f84f5012e285c4334097904e03fc58885b110ba12b40ae886108de2c3c57780cb13d22ba41de82c5018a0472013c0790d4a004c14b80270216048430288d901f616c40a9809701fe0884588875a804f01e43528013004a02441f3815d09a6032400282e1064203741ba806d048e195c01383bb009a080420f89f1122e17543fa88030fd20b3c08283bd033a1592013c4a30956028424680ff004e1fd41ec8cf881bb004c012815d07ce03741008115028e27c43fa87ab1006327424d84f10222038425f40dd85c2004c0648025012201341dd80390956028408982bb01fe0b6c16884570fe901e6012809101da01e407180dd01be0ecc10083bb02b6041c2248a7b016e01c4433410781da009406e80df012201e41d980e304020eec0ad835d01ce0dd40ee81070892) (ReplayFast.packedGroup 5 0x9400880ff024e094c56284ab008a0032008c0010f7a21cc09d80030b3203fc5a28013122e061c153893c801700043f7800b06ea00040088d3b1051004601e8001110a03fc01d8253008a0422005c00100221fbc3de8873002a20a405680030d4e03e42d081bd13fa002c513801e802b000400888850fde02fc1dd80f909550046007802516ce02ca007c00f06ea011c0008027002220a40008003150a216c09182430716212c054829b00fd00460008027001e12e407b81230486212c25583bb019d003e0078027008e000c0008791004a1664314882902561b4c121811e801f0004001802702fe18a400780390971003e013800102a2047a003c03b0efd001600b80b6800300540f980030d5a004431485990cfa0014003800f06f20002007c0030c5211bc63085010cbe0b7c2fc82ef0f99000600186ad0c520f242cc867d00021f144308375006e03cc082824700da064c3a885d5001e11ac57e862b11f9003e00185990c522292003c1390732003c1bc8006801f000c2cc862908de3274280865f0a4613ec05d800f00ee1d22007c00305861b32003c00300022184542882f026600d2002c011000200141bc80030c52166423987f510c203fc01b400586f2000c00886ad0c52166433e8399000a006c2378a110cbe02ec00787ed037a001a007c00f0005006e00087f510c208bc003401180220de4001839906ea008c3e486f3027900461bc802e801f2a1400186ad01860bec3a44001802a0de40078001005600440018599029a07ac012801b021e349c0368b2d02362d2a015c001029a07ac1ba8023804a00ac36940018006000401186290b321a9c01880050cfa0104001862900910106001810b104e132c127403180060d7403d801d060614ec16d8001004618a42cc86a707d619f41e4865b0cbe17c42fc84650e3a01043b283bb000a12ac53d86a3020a0f7431585708003000c011813907320004018810314622b5a018c0030d4e18a42cc867d000a049c012824700da00c40e48ad90a46147432f81910ead00c65a58045009e04fc0554023805e0dd400186a707d60e643e48149052e20f445187df041e008c48b402f8006048c37980b8801f003c00ac11f06ea00ba008c3750299003e0f98379001e012c0088a270241003e1bc800300960054008862909ee2d2409080310b321a0c1e9800e809712b41bc80108073000c2cc803880930724175865e80871b0c01287748023005400186290d5a0fac2cc867d000a0044081804309560dd45148a31094a03c4052802d198a1a140ec810d0ae609244134043820600741ba84ab024e04cc0b14011800618a4008804300aa)) (q (ReplayFast.packedGroup 4 0x40c26480250ca22a1442d812f0d8602040228043026202bc06983bb002e0ff438184a8800b00040048829000e19440028375001e003409d40058002000c4148599000a004400a80130ac90056000825314f60eec01080ae800b000c00088290b3200142b280150027091409d40058002000c0128651024e094c1238045000a002c0008253008a1944093887d004a20a4265804f001a216c0218a09086a04dc04f806f010e0c72006ca8500050026006806300110036004800d000d00460008012801b00040058003004a1a9c1ba80150022094c3678045001a21f450b8a7b01d60eec057809d01aa09f413d8877099e05841ed8ce2801b0004001800d008a1ef42cc801b10ee11bc50882df114a14740c886210fba17ac058829d0031006e0f28045003a02740298067007e01f4066401580020dd4009c6510065004600080288013004408f81330002040c040800909550046000800b0006003400382670f7a21cc2cc8651001e00440818a670956129451486570dfa00b4342810d11fa0924042834080230004060400f80020542003c001004a001c3c8400d8272002e023800d06ea002c00789410245003608f800b8002000c00585990d4e1fbc439800f001a06f407c8a2711ee28445a2814101ea065c62f400d80021fbc005800f0002) (ReplayFast.packedGroup 1 0x4700020014001887d14ce047a001c0050012001c08f8375001600040018829023e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  intro h26 h28 h30 h42 h44 h58 h60 h64 h90 h93 h95 h110 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,Z1850,(R Z2778 u62 62)⟩,⟨⟨Z190,Z4073,Z190,Z190⟩,Z1018,Z2054,(R u57 Z2924 57)⟩,⟨(R u42 Z458 42),Z1212,Z2404,Z3321⟩,⟨(R u110 Z682 110),(R u95 Z1584 95),Z2639,Z3696⟩⟩,⟨⟨⟨Z35,Z3976,Z35,Z35⟩,Z891,(R u37 Z1880 37),Z2806⟩,⟨⟨(R u71 Z320 71),Z4094,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u42 Z2126 42),(R u126 (R u121 Z2977 121) 126)⟩,⟨Z514,(R u57 (R u26 Z1239 26) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3390⟩,⟨(R u71 Z742 71),(R u95 Z1639 95),(R u60 Z2656 60),Z3854⟩⟩,⟨⟨⟨Z87,Z4000,Z87,Z87⟩,Z922,(R u37 Z1911 37),Z2839⟩,⟨⟨(R u71 Z361 71),Z4119,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1132 7),Z2220,(R u121 Z3040 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1362 u28 28) u31 31) u155 155),(R u121 Z2523 121),Z3501⟩,⟨Z774,(R u42 Z1727 42),Z2683,Z3913⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,Z964,(R u101 (R u71 Z1999 71) 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z427 65),Z4149,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1187,(R u101 Z2313 101),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z596,(R (R Z1443 u90 90) u124 124),Z2588,Z3635⟩,⟨Z798,Z1791,(R u101 Z2729 101),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3961,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u26 Z869 26),Z1861,Z2786⟩,⟨⟨Z289,Z4079,Z289,Z289⟩,Z1022,Z2059,(R u57 Z2928 57)⟩,⟨Z477,Z1219,Z2414,Z3325⟩,⟨(R u110 Z696 110),(R u95 Z1589 95),Z2644,Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,(R u101 Z1890 101),Z2811⟩,⟨⟨(R u71 Z328 71),Z4102,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1091 30),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z523,(R u57 Z1251 57),Z2469,Z3427⟩,⟨(R u71 Z749 71),(R Z1658 u94 94),(R u60 Z2661 60),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,(R u110 (R u101 Z1936 101) 110),Z2855⟩,⟨⟨(R u71 Z366 71),Z4123,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1151 u31 31) u151 151),Z2256,(R u57 Z3117 57)⟩,⟨Z575,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2537,Z3545⟩,⟨Z778,Z1735,Z2692,Z3918⟩⟩,⟨⟨⟨Z178,Z4043,Z178,Z178⟩,Z971,Z2023,Z2903⟩,⟨⟨Z436,Z4157,Z436,Z436⟩,Z1194,(R u126 (R u110 Z2369 110) 126),(R u126 Z3292 126)⟩,⟨(R (R Z623 u5 5) u29 29),(R u95 (R u93 Z1487 93) 95),Z2592,Z3647⟩,⟨Z804,Z1817,(R u101 Z2745 101),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,Z1867,(R u126 Z2793 126)⟩,⟨⟨(R Z295 u69 69),Z4084,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,(R u57 (R u42 Z2070 42) 57),(R u121 Z2933 121)⟩,⟨Z493,Z1223,Z2427,Z3352⟩,⟨(R u7 Z714 7),(R u95 (R u93 Z1594 93) 95),Z2648,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z912 u90 90),(R u101 Z1896 101),Z2821⟩,⟨⟨Z334,Z4107,Z334,Z334⟩,Z1115,(R (R Z2191 u44 44) u171 171),(R u57 Z3012 57)⟩,⟨Z531,(R u121 (R u93 Z1279 93) 121),Z2488,Z3449⟩,⟨Z762,(R u37 (R u1 Z1678 1) 37),(R u60 Z2665 60),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,(R u110 (R u101 Z1940 101) 110),Z2859⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R u71 Z1167 71),(R (R Z2272 u106 106) u124 124),(R u126 (R u110 Z3201 110) 126)⟩,⟨Z584,(R u95 Z1384 95),Z2557,Z3599⟩,⟨Z784,Z1757,(R Z2698 u124 124),Z3924⟩⟩,⟨⟨⟨Z182,Z4049,Z182,Z182⟩,(R (R Z992 u28 28) u148 148),Z2029,Z2909⟩,⟨(R u42 Z447 42),Z1199,Z2382,(R u126 Z3304 126)⟩,⟨(R u93 Z631 93),(R u30 (R u26 Z1512 26) 30),(R Z2615 u179 179),Z3663⟩,⟨(R u1 Z827 1),Z1831,Z2757,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z881 26),(R u37 Z1873 37),(R u126 Z2797 126)⟩,⟨⟨(R u7 Z315 7),Z4090,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1056,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨Z503,Z1227,Z2435,Z3384⟩,⟨(R (R Z728 u31 31) u143 143),Z1606,(R u60 Z2652 60),Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u101 (R Z1904 u69 69) 101),Z2833⟩,⟨⟨(R u7 Z341 7),Z4113,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1126 u94 94),Z2198,(R u121 Z3036 121)⟩,⟨Z546,(R u30 (R u26 Z1305 26) 30),(R u57 Z2499 57),Z3472⟩,⟨Z769,(R u101 (R u65 Z1704 65) 101),Z2676,Z3905⟩⟩,⟨⟨⟨Z156,Z4016,Z156,Z156⟩,Z952,(R u37 (R u7 Z1973 7) 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),Z4143,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u95 (R u71 Z1175 71) 95),(R (R Z2299 u46 46) u173 173),(R (R Z3232 u64 64) u191 191)⟩,⟨Z592,Z1426,(R (R Z2565 u58 58) u178 178),Z3604⟩,⟨Z794,Z1765,(R u37 Z2708 37),Z3928⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,Z1007,Z2034,(R u57 Z2920 57)⟩,⟨(R u42 Z453 42),Z1203,Z2389,(R Z3315 u124 124)⟩,⟨(R Z647 u69 69),(R u95 (R u93 Z1580 93) 95),(R Z2620 u179 179),Z3670⟩,⟨(R u65 Z847 65),(R (R Z1844 u44 44) u164 164),Z2769,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3956,(R u1 Z6 1),(R u1 Z6 1)⟩,Z865,Z1852,(R u126 Z2781 126)⟩,⟨⟨Z284,Z4074,Z284,Z284⟩,Z1019,Z2055,(R u57 Z2925 57)⟩,⟨(R u42 (R u26 Z459 26) 42),Z1213,Z2408,Z3322⟩,⟨(R u110 Z685 110),(R u95 Z1585 95),Z2641,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3979,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,(R u37 Z1885 37),Z2807⟩,⟨⟨(R u71 Z321 71),Z4095,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z2999⟩,⟨Z515,(R u57 (R u26 Z1244 26) 57),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3422⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1641 95),(R u60 Z2658 60),Z3866⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,Z924,(R u101 Z1932 101),Z2843⟩,⟨⟨(R u71 Z362 71),Z4120,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),Z2221,(R u121 Z3041 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1363 u28 28) u31 31) u155 155),(R u121 Z2525 121),Z3505⟩,⟨Z775,(R u42 Z1729 42),Z2685,Z3914⟩⟩,⟨⟨⟨Z162,Z4039,Z162,Z162⟩,Z966,(R u101 (R u71 Z2000 71) 101),Z2886⟩,⟨⟨(R u65 Z428 65),Z4152,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1189,(R u101 Z2317 101),(R (R Z3237 u31 31) u191 191)⟩,⟨Z597,(R (R Z1444 u90 90) u124 124),Z2589,Z3641⟩,⟨Z801,Z1799,(R u101 Z2732 101),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z871,Z1864,(R u126 Z2788 126)⟩,⟨⟨Z290,Z4080,Z290,Z290⟩,Z1023,Z2061,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z489 u90 90) u106 106),Z1220,Z2415,Z3327⟩,⟨(R Z699 u94 94),(R u95 (R u93 Z1590 93) 95),Z2645,Z3755⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3985,(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,(R u101 Z1891 101),Z2813⟩,⟨⟨(R u71 Z331 71),Z4103,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u30 Z1094 30),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z525,(R u121 (R u93 Z1274 93) 121),(R u110 Z2472 110),Z3430⟩,⟨(R u95 (R u71 Z751 71) 95),(R u37 (R u1 Z1666 1) 37),(R u60 Z2662 60),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,(R u101 Z1937 101),Z2856⟩,⟨⟨(R u71 Z368 71),Z4124,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),Z2258,(R (R Z3129 u29 29) u62 62)⟩,⟨Z576,(R u95 Z1372 95),Z2541,Z3550⟩,⟨Z779,Z1750,(R Z2694 u124 124),Z3919⟩⟩,⟨⟨⟨Z179,Z4044,Z179,Z179⟩,Z973,Z2025,Z2906⟩,⟨⟨Z440,Z4158,Z440,Z440⟩,Z1195,(R u126 (R u110 Z2371 110) 126),(R u126 Z3293 126)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1490 93),Z2593,Z3649⟩,⟨Z808,Z1818,(R Z2748 u125 125),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z878 26),Z1868,(R u126 Z2794 126)⟩,⟨⟨(R Z296 u69 69),Z4087,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1051 93),(R u57 (R u42 Z2074 42) 57),(R u121 Z2934 121)⟩,⟨Z494,Z1224,Z2430,Z3353⟩,⟨(R u7 Z716 7),(R u95 (R u93 Z1595 93) 95),(R u60 Z2649 60),Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z914 u90 90),(R u101 Z1898 101),Z2824⟩,⟨⟨(R u7 Z338 7),Z4108,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1121,(R (R Z2193 u44 44) u171 171),(R u57 Z3013 57)⟩,⟨Z535,(R u121 (R u93 Z1280 93) 121),(R u57 Z2490 57),Z3469⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),Z2666,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,Z1958,Z2863⟩,⟨⟨Z387,Z4140,Z387,Z387⟩,(R u95 (R u71 Z1169 71) 95),(R (R Z2275 u106 106) u124 124),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨Z586,(R u95 Z1386 95),Z2560,Z3601⟩,⟨Z785,(R Z1759 u106 106),(R Z2699 u124 124),Z3925⟩⟩,⟨⟨⟨Z183,Z4065,Z183,Z183⟩,(R (R Z994 u28 28) u148 148),Z2030,Z2910⟩,⟨(R u42 (R u26 Z450 26) 42),Z1200,Z2383,(R u126 Z3305 126)⟩,⟨(R u93 Z635 93),(R u30 Z1514 30),(R Z2616 u179 179),Z3665⟩,⟨(R Z833 u145 145),(R (R Z1839 u44 44) u164 164),Z2760,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z882 26),(R u37 Z1875 37),Z2798⟩,⟨⟨(R u7 Z316 7),Z4091,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1058 93),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨Z505,Z1228,Z2444,Z3385⟩,⟨(R u71 Z736 71),(R u30 Z1620 30),Z2653,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,Z918,Z1905,Z2834⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1127 u94 94),Z2217,(R u121 Z3037 121)⟩,⟨Z547,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2503 57),Z3475⟩,⟨Z770,Z1712,Z2677,Z3906⟩⟩,⟨⟨⟨Z157,Z4035,Z157,Z157⟩,Z954,(R u37 (R u7 Z1974 7) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),Z4146,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,(R u110 (R u101 Z2304 101) 110),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z593,Z1428,(R (R Z2567 u58 58) u178 178),Z3613⟩,⟨Z795,Z1773,(R u37 Z2712 37),Z3929⟩⟩,⟨⟨⟨Z187,Z4069,Z187,Z187⟩,Z1011,Z2049,(R u57 Z2921 57)⟩,⟨(R u26 Z454 26),Z1205,Z2392,Z3317⟩,⟨Z652,(R u95 (R u93 Z1581 93) 95),Z2624,Z3689⟩,⟨(R u65 Z849 65),Z1846,Z2772,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3959,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u26 Z866 26),Z1854,Z2783⟩,⟨⟨Z285,Z4075,Z285,Z285⟩,Z1020,Z2056,(R u57 Z2926 57)⟩,⟨(R u42 (R u26 Z460 26) 42),Z1215,Z2409,Z3323⟩,⟨(R u110 Z687 110),(R u95 Z1586 95),Z2642,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3980,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u37 (R Z1888 u5 5) 37),Z2808⟩,⟨⟨(R u71 Z322 71),Z4096,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 Z1085 30),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z519,(R u57 (R u26 Z1245 26) 57),(R u110 Z2462 110),Z3424⟩,⟨(R u71 Z746 71),Z1650,Z2659,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,(R u110 (R u101 Z1933 101) 110),Z2845⟩,⟨⟨(R u71 Z364 71),Z4121,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),Z2222,(R Z3050 u124 124)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u31 31) u155 155),(R u121 Z2529 121),Z3522⟩,⟨Z776,(R u42 Z1730 42),Z2686,Z3915⟩⟩,⟨⟨⟨Z163,Z4040,Z163,Z163⟩,Z969,Z2011,Z2890⟩,⟨⟨(R u65 Z430 65),Z4153,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1191,(R u126 (R u110 Z2358 110) 126),(R u95 Z3246 95)⟩,⟨Z598,(R (R Z1446 u90 90) u124 124),Z2590,Z3644⟩,⟨Z802,Z1813,(R u101 Z2736 101),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z873 26),Z1865,(R u126 Z2790 126)⟩,⟨⟨Z292,Z4082,Z292,Z292⟩,(R (R Z1044 u5 5) u29 29),Z2064,(R u121 Z2930 121)⟩,⟨(R (R Z491 u90 90) u106 106),Z1221,Z2418,Z3328⟩,⟨Z705,(R u95 (R u93 Z1591 93) 95),Z2646,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,(R u101 Z1892 101),Z2815⟩,⟨⟨(R u71 Z332 71),Z4104,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1105,Z2170,(R u57 Z3010 57)⟩,⟨Z526,(R u121 Z1276 121),(R u110 Z2476 110),Z3441⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),Z2663,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,(R u101 Z1938 101),Z2857⟩,⟨⟨(R u71 Z369 71),Z4125,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2267,(R u126 (R u110 Z3196 110) 126)⟩,⟨Z579,(R u95 Z1373 95),Z2547,Z3551⟩,⟨Z780,Z1751,(R Z2695 u124 124),Z3920⟩⟩,⟨⟨⟨Z180,Z4045,Z180,Z180⟩,Z982,Z2026,Z2907⟩,⟨⟨(R u26 Z443 26),Z4161,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1197,(R u126 (R u110 Z2375 110) 126),(R u126 Z3294 126)⟩,⟨Z626,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2594,Z3651⟩,⟨Z811,Z1819,Z2753,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z879 26),Z1869,Z2795⟩,⟨⟨(R u7 Z305 7),Z4088,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨Z496,Z1225,Z2432,Z3359⟩,⟨(R u7 Z720 7),(R u95 Z1598 95),Z2650,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z915 u90 90),(R u101 Z1899 101),Z2829⟩,⟨⟨(R u7 Z339 7),Z4109,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1123 u94 94),(R (R Z2194 u44 44) u171 171),(R u57 Z3014 57)⟩,⟨Z540,(R u30 (R u26 Z1293 26) 30),(R u57 Z2493 57),Z3470⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),Z3901⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,Z948,(R u37 (R u7 Z1962 7) 37),Z2869⟩,⟨⟨(R u1 Z389 1),Z4141,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u95 (R u71 Z1172 71) 95),Z2276,Z3211⟩,⟨Z588,Z1391,(R (R Z2562 u58 58) u178 178),Z3602⟩,⟨Z790,(R Z1760 u106 106),Z2700,Z3926⟩⟩,⟨⟨⟨Z184,Z4066,Z184,Z184⟩,(R (R Z995 u28 28) u148 148),Z2031,Z2911⟩,⟨Z451,Z1201,Z2385,(R u126 Z3306 126)⟩,⟨(R u93 Z637 93),(R u30 (R u26 Z1517 26) 30),(R Z2618 u179 179),Z3666⟩,⟨(R u65 Z840 65),(R (R Z1842 u44 44) u164 164),Z2765,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z884 26),(R u37 Z1876 37),(R u126 Z2799 126)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4092,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u93 Z1064 93),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨Z509,Z1233,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3386⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2654,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R u65 Z70 65),(R u65 Z70 65)⟩,Z919,(R u37 Z1906 37),Z2836⟩,⟨⟨(R u7 Z343 7),Z4117,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1128 u94 94),Z2218,(R u121 Z3038 121)⟩,⟨Z548,Z1341,(R u121 Z2516 121),Z3488⟩,⟨Z771,(R u42 Z1723 42),Z2679,Z3909⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,Z958,(R u101 (R u71 Z1988 71) 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z422 65),Z4147,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1183,(R u110 (R u101 Z2307 101) 110),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z594,Z1437,Z2577,Z3632⟩,⟨Z796,Z1787,(R u37 Z2714 37),Z3930⟩⟩,⟨⟨⟨Z188,Z4071,Z188,Z188⟩,Z1012,Z2050,(R u57 Z2922 57)⟩,⟨(R u42 Z455 42),Z1209,Z2394,Z3318⟩,⟨(R u30 Z664 30),(R u95 (R u93 Z1582 93) 95),Z2626,Z3690⟩,⟨(R u65 Z853 65),Z1847,Z2776,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,Z868,Z1858,(R u126 Z2784 126)⟩,⟨⟨Z287,Z4078,Z287,Z287⟩,Z1021,Z2057,(R u57 Z2927 57)⟩,⟨Z467,Z1217,Z2411,Z3324⟩,⟨(R u110 Z691 110),(R u95 Z1588 95),Z2643,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,(R u101 Z1889 101),Z2810⟩,⟨⟨(R u71 Z327 71),Z4101,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 Z1087 30),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z522,(R u57 Z1250 57),(R u110 Z2463 110),Z3425⟩,⟨(R u95 (R u71 Z748 71) 95),Z1652,Z2660,Z3870⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z928,(R u101 Z1934 101),Z2847⟩,⟨⟨(R u71 Z365 71),Z4122,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),Z2254,(R u57 Z3116 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1365 u28 28) u155 155),(R u121 Z2532 121),Z3524⟩,⟨Z777,(R u42 Z1732 42),Z2689,Z3916⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,Z970,Z2022,Z2892⟩,⟨⟨(R u65 Z431 65),Z4154,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1193,(R u126 (R u110 Z2365 110) 126),(R Z3258 u125 125)⟩,⟨Z599,(R u95 (R u93 Z1484 93) 95),Z2591,Z3645⟩,⟨Z803,Z1814,(R u101 Z2742 101),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z875 26),Z1866,Z2792⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,(R (R Z1047 u5 5) u29 29),(R u57 (R u42 Z2067 42) 57),(R u121 Z2932 121)⟩,⟨(R (R Z492 u90 90) u106 106),Z1222,Z2420,Z3351⟩,⟨(R u7 Z710 7),(R u95 (R u93 Z1592 93) 95),Z2647,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z911 u90 90),(R u101 Z1895 101),Z2817⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4106,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,Z2188,(R u57 Z3011 57)⟩,⟨Z529,(R u121 Z1277 121),Z2486,Z3445⟩,⟨Z759,(R u37 (R u1 Z1677 1) 37),(R u60 Z2664 60),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z943,(R u110 (R u101 Z1939 101) 110),Z2858⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),(R (R Z2270 u106 106) u124 124),(R u126 (R u110 Z3198 110) 126)⟩,⟨Z581,(R u95 Z1374 95),Z2551,Z3598⟩,⟨Z782,Z1754,(R Z2697 u124 124),Z3923⟩⟩,⟨⟨⟨Z181,Z4046,Z181,Z181⟩,(R (R Z991 u28 28) u148 148),Z2028,Z2908⟩,⟨⟨(R u42 Z444 42),Z4164,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1198,(R u110 (R Z2377 u106 106) 110),Z3298⟩,⟨(R u93 Z628 93),(R u30 (R u26 Z1511 26) 30),Z2613,Z3661⟩,⟨(R u1 Z814 1),Z1825,Z2754,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,Z1870,(R u126 Z2796 126)⟩,⟨⟨(R u7 Z306 7),Z4089,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1054 93),(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨Z499,Z1226,Z2434,Z3382⟩,⟨(R u7 Z723 7),(R u95 Z1604 95),Z2651,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z916 u90 90),(R u101 Z1901 101),Z2832⟩,⟨⟨(R u7 Z340 7),Z4110,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1124 u94 94),(R (R Z2195 u44 44) u171 171),(R u57 Z3015 57)⟩,⟨Z545,(R u30 (R u26 Z1294 26) 30),(R u57 Z2497 57),Z3471⟩,⟨Z768,(R u101 (R u65 Z1703 65) 101),Z2674,Z3902⟩⟩,⟨⟨⟨Z155,Z4013,Z155,Z155⟩,Z950,(R u37 (R u7 Z1971 7) 37),Z2875⟩,⟨⟨(R Z410 u137 137),Z4142,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1174 71),(R u37 Z2290 37),Z3225⟩,⟨Z591,Z1425,(R (R Z2563 u58 58) u178 178),Z3603⟩,⟨Z791,(R Z1763 u106 106),(R u37 Z2703 37),Z3927⟩⟩,⟨⟨⟨Z185,Z4067,Z185,Z185⟩,(R (R Z996 u28 28) u148 148),Z2033,(R u57 Z2919 57)⟩,⟨(R u26 Z452 26),Z1202,Z2388,Z3310⟩,⟨(R u93 Z644 93),(R (R u30 (R Z1524 u29 29) 30) u62 62),(R Z2619 u179 179),Z3668⟩,⟨(R u65 Z843 65),(R (R Z1843 u44 44) u164 164),Z2766,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z887,(R u37 Z1879 37),Z2802⟩,⟨⟨(R u71 Z319 71),Z4093,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1067 93),(R Z2112 u106 106),(R (R u121 Z2945 121) u125 125)⟩,⟨Z512,Z1235,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3388⟩,⟨(R u71 Z740 71),(R u95 Z1637 95),(R u60 Z2655 60),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,(R u37 Z1908 37),Z2837⟩,⟨⟨(R u7 Z344 7),Z4118,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1129,Z2219,(R u121 Z3039 121)⟩,⟨Z551,Z1355,(R u121 Z2519 121),Z3500⟩,⟨Z773,(R u42 Z1726 42),Z2680,Z3910⟩⟩,⟨⟨⟨Z160,Z4037,Z160,Z160⟩,Z961,(R u101 (R u71 Z1997 71) 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4148,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1186,(R u110 (R u101 Z2311 101) 110),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z595,(R (R Z1442 u90 90) u124 124),Z2586,Z3633⟩,⟨Z797,Z1788,(R Z2722 u181 181),Z3931⟩⟩,⟨⟨⟨Z189,Z4072,Z189,Z189⟩,Z1017,Z2051,(R u57 Z2923 57)⟩,⟨(R u42 (R u26 Z456 26) 42),Z1210,Z2401,Z3319⟩,⟨(R (R Z674 u46 46) u142 142),(R u95 (R u93 Z1583 93) 95),Z2629,Z3691⟩,⟨Z859,Z1848,(R Z2777 u62 62),Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
