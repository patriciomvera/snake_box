import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2479482 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13423370312) (lf 286739) (lf 286739)) (lf 7449468967) (lf 52232641372183) (lf 2023635)) (node (node (lf 3288473609) (lf 139653010145376) (lf 3288473609) (lf 3288473609)) (lf 106115557187757) (lf 53332690001951) (lf 141304224686305)) (node (lf 1286173) (lf 55531042086981) (lf 9076870068535266394310) (lf 3350935)) (node (lf 352291) (lf 1679437) (lf 132507057823917) (lf 125354526933016))) (node (node (node (lf 107761535877253) (lf 16107724912) (lf 107761535877253) (lf 107761535877253)) (lf 62125695672337) (lf 123709622509769) (lf 8389615675)) (node (lf 10403111059) (lf 35738356244511) (lf 6510329888) (lf 3285391)) (node (lf 4228112407) (lf 7822338331541218279556) (lf 132506789404901) (lf 3342675)) (node (lf 1324114368627269666) (lf 647239) (lf 69826572574827) (lf 125354795368476))) (node (node (node (lf 13490135177) (lf 14228774996) (lf 13490135177) (lf 13490135177)) (lf 12953460881) (lf 1827035) (lf 2072701)) (node (lf 5838659603) (lf 106115691405471) (lf 6778806307) (lf 3326223)) (node (lf 53328528793629) (lf 360328107062231048) (lf 4501501009324950700074) (lf 3277179)) (node (lf 102815948431523) (lf 132506252353741) (lf 140203773452463) (lf 126455380754476))) (node (node (node (lf 385055) (lf 123159530176596) (lf 385055) (lf 385055)) (lf 67074370527258) (lf 15101173917) (lf 141304358887647)) (node (lf 10805780617) (lf 12953575585) (lf 486445941139456068) (lf 3195173)) (node (lf 106113677910173) (lf 745551) (lf 68727060930637) (lf 15436144742)) (node (lf 130303739125901) (lf 14430150867) (lf 141303419363561) (lf 138550948364346)))) (node (node (node (node (lf 1204357) (lf 1695939) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 51682885550102) (lf 2056371)) (node (node (lf 5436219409) (lf 139653278580836) (lf 5436219409) (lf 5436219409)) (lf 139100906021037) (lf 123710025195735) (lf 1157564759124345056)) (node (lf 10537361549) (lf 11953940565911115702338) (lf 9076870068535266164902) (lf 3342661)) (node (lf 11476983971) (lf 7315497029) (lf 139104127590605) (lf 139648178307096))) (node (node (node (lf 1630343) (lf 17047249022) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 123709622493337) (lf 8255266875)) (node (lf 945853788618670227) (lf 8523358271) (lf 15101321425) (lf 3178761)) (node (lf 10805829787) (lf 56630687899719) (lf 16175145191) (lf 3318163)) (node (lf 1035923583015338118) (lf 1695943) (lf 69826572574767) (lf 139648446742556))) (node (node (node (lf 86321394720901) (lf 15034081376) (lf 86321394720901) (lf 86321394720901)) (lf 12550824099) (lf 14967070875) (lf 8389607532)) (node (lf 118207768879251) (lf 140200551866543) (lf 15772459235) (lf 3326229)) (node (lf 35736342732825) (lf 110514274869385) (lf 15906726059) (lf 11543830572)) (node (lf 129205167055019) (lf 132505178546321) (lf 1974385) (lf 105565599039546))) (node (node (node (lf 1187975) (lf 138552693194836) (lf 1187975) (lf 1187975)) (lf 105016045559979) (lf 16980287645) (lf 9445881521099734106334)) (node (lf 1269787) (lf 565315) (lf 129757943210210) (lf 3326245)) (node (lf 88521223381137) (lf 876635) (lf 68726792429613) (lf 85772107743256)) (node (lf 1062946280693907596) (lf 14430134419) (lf 9445818464107210014928) (lf 109964048269376)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 8191327264458147414166) (lf 1126035161941164210)) (node (node (lf 14027202705) (lf 138554572243056) (lf 14027202705) (lf 14027202705)) (lf 139101174472861) (lf 140202699612375) (lf 1157563658807279808)) (node (lf 846764701413228684) (lf 125908377215173) (lf 7047274597) (lf 3342663)) (node (lf 368675) (lf 1679557) (lf 9298240007368016167116) (lf 10469531676))) (node (node (node (lf 145140366835721) (lf 117661166649416) (lf 145140366835721) (lf 145140366835721)) (lf 16174686383) (lf 1008925627905638552) (lf 16980599019)) (node (lf 237593) (lf 4228341791) (lf 141302345490593) (lf 3326217)) (node (lf 10671579287) (lf 127008023060679) (lf 15638241481) (lf 3244399)) (node (lf 1908873) (lf 53331750395977) (lf 110621361574202983892762670) (lf 13087637548))) (node (node (node (lf 95118293049477) (lf 15436734566) (lf 95118293049477) (lf 95118293049477)) (lf 507942) (lf 15101288605) (lf 1153060609606910140)) (node (lf 963857191877664902) (lf 1581121) (lf 15772442787) (lf 3326231)) (node (lf 53330676293661) (lf 7969930299079227113608) (lf 62129722712165) (lf 1597575)) (node (lf 1053944579064422562) (lf 8855446076609906966672) (lf 508967238281003056) (lf 12482895930))) (node (node (node (lf 1302663) (lf 126458199326806) (lf 1302663) (lf 1302663)) (lf 105015911211163) (lf 1135030266031145116) (lf 9445881518900173848766)) (node (lf 10404369013426501148690) (lf 1614019) (lf 1892455) (lf 3326247)) (node (lf 123705863938193) (lf 1794253) (lf 132507057873125) (lf 10201096216)) (node (lf 1433647) (lf 5704933445) (lf 9445818464106941382832) (lf 117660629778496)))) (node (node (node (node (lf 873787397950718084) (lf 15302418532) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695688749) (lf 9076798001593970114710) (lf 2056315)) (node (lf 221203) (lf 1135012671898615964) (lf 1843297) (lf 3219847)) (node (lf 4228128799) (lf 117111747289221) (lf 7047274569) (lf 3260747)) (node (lf 1368103) (lf 1679501) (lf 9298226494919463764140) (lf 13892812828))) (node (node (node (lf 110511187370117) (lf 131954818023496) (lf 110511187370117) (lf 110511187370117)) (lf 16174686381) (lf 6376087635) (lf 17114816731)) (node (lf 1237015) (lf 8523341871) (lf 9445746397715736690848) (lf 3211535)) (node (lf 14966579351) (lf 1646665) (lf 8255283307) (lf 3252619)) (node (lf 58827831877675) (lf 53331750363153) (lf 132507192058031) (lf 116559775957036))) (node (node (node (lf 918820095555379332) (lf 16913129596) (lf 918820095555379332) (lf 918820095555379332)) (lf 1573016) (lf 15101239501) (lf 69827176546398)) (node (lf 1677910025) (lf 35738289045536) (lf 7315693667) (lf 3178785)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 68726792478765) (lf 14228185172)) (node (lf 3288702989) (lf 5704933395) (lf 132507192107241) (lf 123157785346106))) (node (node (node (lf 1695919) (lf 125359358771296) (lf 1695919) (lf 1695919)) (lf 9224227824150620029082) (lf 1826911) (lf 141304359002305)) (node (lf 102815008776339) (lf 1613893) (lf 495453140528414790) (lf 3244337)) (node (lf 123708011454609) (lf 1794243) (lf 130307900350637) (lf 13892780056)) (node (lf 7449485359) (lf 14564368581) (lf 811091) (lf 131954281152576))))) (node (node (node (node (node (lf 548899) (lf 647235) (lf 548899) (lf 548899)) (lf 7449600047) (lf 51682885648454) (lf 2023603)) (node (node (lf 5435957257) (lf 126459138850916) (lf 5435957257) (lf 5435957257)) (lf 106115557187741) (lf 69825498701855) (lf 141304224686273)) (node (lf 17594132414476) (lf 11953868503918762827842) (lf 9076870068535266394278) (lf 3178821)) (node (lf 811043) (lf 5436448837) (lf 139104396091597) (lf 126454038577176))) (node (node (node (lf 1122439) (lf 16912449603) (lf 1122439) (lf 1122439)) (lf 62126769446929) (lf 123709622509721) (lf 8523833451)) (node (lf 12013723795) (lf 69823350956091) (lf 53332622835744) (lf 3293443)) (node (lf 6375596055) (lf 8412634141899923931268) (lf 128108608659657) (lf 3211615)) (node (lf 11745419427) (lf 778319) (lf 62129856929839) (lf 126454307012636))) (node (node (node (lf 7379382255801213173892) (lf 14362001487) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16174817457) (lf 1794259) (lf 8389607532)) (node (lf 5838725143) (lf 140200686117051) (lf 7181492323) (lf 3178773)) (node (lf 35736342749209) (lf 468414498119122952) (lf 16040960235) (lf 3309947)) (node (lf 129204227498147) (lf 132505178579089) (lf 8855513644349823500462) (lf 131952938975276))) (node (node (node (lf 647199) (lf 125358553464916) (lf 647199) (lf 647199)) (lf 67074169061402) (lf 16980385949) (lf 141304358887615)) (node (lf 14563942553) (lf 12953559201) (lf 130307497681093) (lf 3227941)) (node (lf 123705863954589) (lf 876623) (lf 68727060930605) (lf 16107233392)) (node (lf 130304812884109) (lf 14698586323) (lf 132507057856721) (lf 139650460008506)))) (node (node (node (node (lf 1335429) (lf 14227767363) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 122610110881991) (lf 1859795)) (node (node (lf 14026940557) (lf 131956831289446) (lf 14026940557) (lf 14026940557)) (lf 139100906021021) (lf 140202833862875) (lf 1157564759124345024)) (node (lf 12684861595) (lf 117111747322053) (lf 9076870067985174806694) (lf 3211591)) (node (lf 12013854883) (lf 14027432133) (lf 139104127590573) (lf 94568469331996))) (node (node (node (lf 1122313) (lf 13422420040) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 119311307448473) (lf 8255135803)) (node (lf 204819) (lf 69823350956079) (lf 17248821471) (lf 3211529)) (node (lf 10805829783) (lf 12027664488512367419458) (lf 15638257865) (lf 3244397)) (node (lf 1368201) (lf 1827023) (lf 69826438291503) (lf 102266124582956))) (node (node (node (lf 95117487743109) (lf 15301640271) (lf 95117487743109) (lf 95117487743109)) (lf 12550824083) (lf 14698569883) (lf 1024108)) (node (lf 118208171548823) (lf 140200551866527) (lf 15369789603) (lf 3211543)) (node (lf 53328528777241) (lf 119310502125705) (lf 16040943787) (lf 12483354682)) (node (lf 129205167022243) (lf 132506252353681) (lf 62129856946257) (lf 12482797626))) (node (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (lf 103916399648939) (lf 16980222109) (lf 9445881521099734106302)) (node (lf 32437539397651) (lf 581699) (lf 127558718603460) (lf 3211559)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 68726792233005) (lf 94568200896536)) (node (lf 8707709976289488486540) (lf 14698569875) (lf 9445818464107210014896) (lf 12885549120)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 139654083887216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139100905906333) (lf 140202699579551) (lf 3162371)) (node (lf 1302559) (lf 117111478853765) (lf 57731273498697) (lf 3162443)) (node (lf 827427) (lf 15906480325) (lf 9298240007368016167084) (lf 13087506460))) (node (node (node (lf 84122371432581) (lf 123158724870216) (lf 84122371432581) (lf 84122371432581)) (lf 132504104607919) (lf 1008925627905540248) (lf 16980599003)) (node (lf 696345) (lf 8523341883) (lf 15101272273) (lf 3178765)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 16175145161) (lf 3285391)) (node (lf 127555161342088) (lf 62128917192781) (lf 132507192090855) (lf 109962706092076))) (node (node (node (lf 112710479093893) (lf 16107044943) (lf 112710479093893) (lf 112710479093893)) (lf 507926) (lf 16980336853) (lf 2089087)) (node (lf 963857191810515078) (lf 35738356162593) (lf 1876069) (lf 3195163)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 68727060930667) (lf 13422878792)) (node (lf 1417261) (lf 1728595) (lf 508967238280806448) (lf 13893058618))) (node (node (node (lf 1433735) (lf 131955757547606) (lf 1433735) (lf 1433735)) (lf 102816351084699) (lf 1135030266031079580) (lf 9408965512754617893054)) (node (lf 102815008792731) (lf 1630403) (lf 61029942616135) (lf 3244331)) (node (lf 123708011454621) (lf 1925325) (lf 139104396091627) (lf 13087473688)) (node (lf 3288719403) (lf 5704925252) (lf 9445818463007429755056) (lf 123158187999296)))) (node (node (node (node (lf 9463472261) (lf 15435874371) (lf 9463472261) (lf 9463472261)) (lf 62126769446959) (lf 123709622509781) (lf 8523849851)) (node (lf 679955) (lf 1564735) (lf 53332689952801) (lf 3227907)) (node (lf 6375612447) (lf 125907840311429) (lf 7584161893) (lf 3293515)) (node (lf 3154436131) (lf 15906480269) (lf 9298240007367613317292) (lf 116558702215196))) (node (node (node (lf 13490004101) (lf 138551887888456) (lf 13490004101) (lf 13490004101)) (lf 106114751766673) (lf 8255168603) (lf 17114816699)) (node (lf 1677910035) (lf 8523341855) (lf 1859683) (lf 3244303)) (node (lf 14966841503) (lf 44535120453701) (lf 7449960547) (lf 3187075)) (node (lf 10994736874783114616866) (lf 62127843385361) (lf 140203907735727) (lf 117659287601196))) (node (node (node (lf 253969) (lf 17046683727) (lf 253969) (lf 253969)) (lf 1531963) (lf 16980386005) (lf 69827176546366)) (node (lf 2214797321) (lf 4362469408) (lf 6778806341) (lf 3211553)) (node (lf 87045020344130017658339344) (lf 647245) (lf 68727060930661) (lf 14362402902)) (node (lf 7315267629) (lf 6107619411) (lf 141303419363565) (lf 125356808634426))) (node (node (node (lf 927837191354318982) (lf 126458870415456) (lf 927837191354318982) (lf 927837191354318982)) (lf 9224227824150619963546) (lf 53332690034775) (lf 141304358904033)) (node (lf 120409073901723) (lf 46734412161093) (lf 495453140528414758) (lf 3326257)) (node (lf 8265006124671624773776) (lf 1925315) (lf 139104127639725) (lf 116558433779736)) (node (lf 3154468903) (lf 118761551708356) (lf 8188084306) (lf 138551351017536))))) (node (node (node (node (node (lf 141841429446674) (lf 1695811) (lf 141841429446674) (lf 141841429446674)) (lf 12819243183) (lf 51682885648406) (lf 2056419)) (node (node (lf 3288604689) (lf 131956697071716) (lf 3288604689) (lf 3288604689)) (lf 139101174472891) (lf 105785658228184424664121374) (lf 141304224555201)) (node (lf 88521223397517) (lf 11953940561512800755778) (lf 8781695141208057757862) (lf 3195205)) (node (lf 2886000675) (lf 7315529805) (lf 139104396091565) (lf 131951596797976))) (node (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (lf 11215908654132681342992) (lf 119311441666201) (lf 8523833435)) (node (lf 14161207443) (lf 4362592303) (lf 53332622835744) (lf 3326211)) (node (lf 6375858207) (lf 8412670172895966150788) (lf 15638257893) (lf 3244383)) (node (lf 15503515811) (lf 909391) (lf 69826572574823) (lf 131951865233436))) (node (node (node (lf 1155085) (lf 14362992726) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 2056411) (lf 8389607532)) (node (lf 10256777031044749778962) (lf 140200686117039) (lf 6913024035) (lf 3195157)) (node (lf 53328528793625) (lf 468418346611163144) (lf 15906726115) (lf 10201653272)) (node (lf 129205167038635) (lf 132506252353737) (lf 9372026984762365821102) (lf 138550008840236))) (node (node (node (lf 647215) (lf 126458065109076) (lf 647215) (lf 647215)) (lf 549473243359428634) (lf 16980287693) (lf 140204578824415)) (node (lf 14563877001) (lf 9445602264933595480224) (lf 130307766132933) (lf 3260709)) (node (lf 123705863954585) (lf 745539) (lf 62129722466349) (lf 16912539772)) (node (lf 846773498580123788) (lf 14295916691) (lf 141303419314353) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 122609976533143) (lf 1859763)) (node (node (lf 14026940553) (lf 138553901154406) (lf 14026940553) (lf 14026940553)) (lf 106115557073053) (lf 140202833862871) (lf 1157564759124213952)) (node (lf 10805813389) (lf 125907840344261) (lf 1908841) (lf 3227975)) (node (lf 12013887651) (lf 1712333) (lf 130307497500845) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 13893173320) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849709) (lf 123709622395033) (lf 114248139091603012690067514)) (node (lf 237587) (lf 69823350956063) (lf 141302345490649) (lf 3227913)) (node (lf 12819112095) (lf 12027736546106405347394) (lf 132506789388489) (lf 3309933)) (node (lf 1908903) (lf 1958095) (lf 110620845065368920025317422) (lf 105564659515436))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 102266595197074) (lf 15101288661) (lf 17249050861)) (node (lf 118208171532435) (lf 864796144299262110) (lf 15772475619) (lf 3227927)) (node (lf 35736342732817) (lf 128107132035269) (lf 9224444023324234498218) (lf 12886007872)) (node (lf 837765199746654370) (lf 8855446076609906966728) (lf 62129722499121) (lf 13087752250))) (node (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 103916399648923) (lf 1135030266031145164) (lf 9445881521099733975230)) (node (lf 50031738724379) (lf 680003) (lf 129757741859012) (lf 3227943)) (node (lf 123705863938201) (lf 1695949) (lf 110016382146554406048989228) (lf 102264782405656)) (node (lf 1062952877763674252) (lf 8043744303020015894674) (lf 8892402629997261095088) (lf 13893107776)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 864795044787617948) (lf 8265145767599913156766) (lf 3187075)) (node (lf 2214846491) (lf 125907571875973) (lf 7584161895) (lf 3195211)) (node (lf 827437) (lf 13758931085) (lf 8855504637150434525356) (lf 109961632350236))) (node (node (node (lf 9731907717) (lf 125357748158536) (lf 9731907717) (lf 9731907717)) (lf 12953460909) (lf 1008925627771322520) (lf 16980598971)) (node (lf 696349) (lf 69823216705583) (lf 17248821465) (lf 3195149)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 1925227) (lf 3309935)) (node (lf 1400875) (lf 53331750395921) (lf 140203907735787) (lf 11543371820))) (node (node (node (lf 112711552835717) (lf 16107823216) (lf 112711552835717) (lf 112711552835717)) (lf 311318) (lf 14698586269) (lf 69827243663423)) (node (lf 1253401) (lf 4362584112) (lf 59930430972003) (lf 3244315)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 62129722712109) (lf 1105999)) (node (lf 59926672416811) (lf 5839167571) (lf 508967238012370992) (lf 116560715481146))) (node (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 7010609527555859234970) (lf 1135026967093543068) (lf 141304359002353)) (node (lf 102814874558611) (lf 1728707) (lf 61029808365639) (lf 3309867)) (node (lf 123705863905425) (lf 1794255) (lf 132507057873069) (lf 109961363914776)) (node (lf 3288719399) (lf 14564368595) (lf 1007715) (lf 125357211287616)))) (node (node (node (node (lf 13221568645) (lf 15436636262) (lf 13221568645) (lf 13221568645)) (lf 35737416605713) (lf 119311441764553) (lf 8389615723)) (node (lf 1812127763) (lf 4362592315) (lf 6510329936) (lf 3252619)) (node (lf 2080595991) (lf 125908377182341) (lf 7047258185) (lf 3342667)) (node (lf 6912532515) (lf 1695823) (lf 1957999) (lf 117658213859356))) (node (node (node (lf 10268844169) (lf 139651399532616) (lf 10268844169) (lf 10268844169)) (lf 132504104607917) (lf 6376087579) (lf 16846250171)) (node (lf 2080579607) (lf 96114251527134608856825886) (lf 6913040483) (lf 3260687)) (node (lf 1318945) (lf 57729796874309) (lf 8255299691) (lf 3195259)) (node (lf 102816082665643) (lf 62128917192721) (lf 140203773485287) (lf 123156845821996))) (node (node (node (lf 385041) (lf 17047347326) (lf 385041) (lf 385041)) (lf 34088820228122) (lf 15101239453) (lf 69827176415294)) (node (lf 17593863946248) (lf 12953575613) (lf 7315726437) (lf 3326241)) (node (lf 87046200935750735069642768) (lf 745549) (lf 62129722662989) (lf 15033491552)) (node (lf 103915728511147) (lf 5839151123) (lf 132507192107217) (lf 126456320278586))) (node (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 9224218816401005428890) (lf 69825498701915) (lf 141304358904001)) (node (lf 120409073868947) (lf 55530505183301) (lf 468430992672604198) (lf 3244351)) (node (lf 1335331) (lf 1925339) (lf 139104396091621) (lf 117657945423896)) (node (lf 7449468971) (lf 1761367) (lf 2056439) (lf 139650862661696))))) (node (node (node (node (node (lf 1106053) (lf 1597519) (lf 1106053) (lf 1106053)) (lf 11745452199) (lf 47834259308566) (lf 2056403)) (node (node (lf 5436088337) (lf 138553766936676) (lf 5436088337) (lf 5436088337)) (lf 103916399599773) (lf 105785658223678075989245982) (lf 141303419248833)) (node (lf 10805813403) (lf 11953940565910847266882) (lf 9076843046387410583718) (lf 3227973)) (node (lf 6644097059) (lf 5436448781) (lf 132507057627309) (lf 138548666662936))) (node (node (node (lf 1368199) (lf 17046683715) (lf 1368199) (lf 1368199)) (lf 11216124826914795126800) (lf 123709622493385) (lf 8523833403)) (node (lf 14161240211) (lf 4362592287) (lf 6510215200) (lf 3350935)) (node (lf 3468267126628559306774) (lf 1630279) (lf 132506789404873) (lf 3277151)) (node (lf 15503581351) (lf 1712335) (lf 62129856897071) (lf 138548935098396))) (node (node (node (lf 1207006484530069517) (lf 15033172047) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 132504104607889) (lf 1794203) (lf 1024122)) (node (lf 87421443301523) (lf 140200686117023) (lf 15504023779) (lf 3227925)) (node (lf 53330676293663) (lf 468418346611146760) (lf 16846266603) (lf 10470088732)) (node (lf 102816082649251) (lf 123709085524113) (lf 9372022478413690945710) (lf 139649520484396))) (node (node (node (lf 1216014783430770704) (lf 131955623329876) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 105016045559987) (lf 14295867549) (lf 140203773386943)) (node (lf 972865490711134344) (lf 1597507) (lf 1062977070778040516) (lf 3309861)) (node (lf 123708011454623) (lf 876611) (lf 68726792429645) (lf 17046757502)) (node (lf 1062952877965025450) (lf 14698602707) (lf 132506789224625) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 11879587985) (lf 139653412798566) (lf 11879587985) (lf 11879587985)) (lf 139101174472877) (lf 140202833862815) (lf 1157564758318907584)) (node (lf 12684894365) (lf 112713432342661) (lf 62129454243941) (lf 3260743)) (node (lf 1017911383730471075) (lf 15906513101) (lf 139104127393965) (lf 105563585773596))) (node (node (node (lf 145137145610249) (lf 116561655005256) (lf 145137145610249) (lf 145137145610249)) (lf 12953460911) (lf 1008925627905638600) (lf 17114833147)) (node (lf 696339) (lf 4228341807) (lf 123710025113761) (lf 3293449)) (node (lf 14966595743) (lf 12027736550504854511682) (lf 16175145189) (lf 3211631)) (node (lf 1908913) (lf 1712209) (lf 110621361578709332567638062) (lf 11543273516))) (node (node (node (lf 112711552868493) (lf 15435874383) (lf 112711552868493) (lf 112711552868493)) (lf 4228177943) (lf 16980386011) (lf 16980484285)) (node (lf 711652314142883974) (lf 1144019871287591070) (lf 15504007331) (lf 3277079)) (node (lf 53328528777233) (lf 8560262142083443769540) (lf 1941613) (lf 1105987)) (node (lf 1053937981860438178) (lf 8265082710607389065360) (lf 508967238281003088) (lf 109963645616186))) (node (node (node (lf 1695889) (lf 125358687682646) (lf 1695889) (lf 1695889)) (lf 105015911276699) (lf 1008926177527169180) (lf 9445881521099197104318)) (node (lf 10404368998033204142098) (lf 811075) (lf 129757943210180) (lf 3309863)) (node (lf 106113677893777) (lf 1679555) (lf 110016824868412175078228012) (lf 105563317338136)) (node (lf 1062952877965025420) (lf 1744981) (lf 9445818464107209818288) (lf 116561118134336)))) (node (node (node (node (lf 1597603) (lf 15301640259) (lf 1597603) (lf 1597603)) (lf 35737416622125) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 188435) (lf 1135011022429847708) (lf 9371954918371161129118) (lf 3195139)) (node (lf 2214846487) (lf 125908377247941) (lf 62129454243913) (lf 3244363)) (node (lf 160535408902178) (lf 1941709) (lf 9298240007368015970476) (lf 10469629980))) (node (node (node (lf 10268778629) (lf 126457259802696) (lf 10268778629) (lf 10268778629)) (lf 11879686289) (lf 1794139) (lf 17114816747)) (node (lf 1243039678521868306) (lf 69823216705567) (lf 17248821457) (lf 3162383)) (node (lf 12819095703) (lf 8486466157489704943750) (lf 7449976939) (lf 3342703)) (node (lf 32438613270563) (lf 62128917192777) (lf 140203907735783) (lf 13892943916))) (node (node (node (lf 112711552966797) (lf 16912449615) (lf 112711552966797) (lf 112711552966797)) (lf 1581209) (lf 16980336797) (lf 69826438225983)) (node (lf 2214797335) (lf 4362584096) (lf 59930162520133) (lf 3277083)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 68726792478821) (lf 1695879)) (node (lf 7315234859) (lf 6107603027) (lf 508966138500743216) (lf 117660227125306))) (node (node (node (lf 1695903) (lf 139652339056726) (lf 1695903) (lf 1695903)) (lf 9224227824150620029098) (lf 1135030265628426396) (lf 141304359002337)) (node (lf 120409073885339) (lf 1859779) (lf 61029808136231) (lf 3178801)) (node (lf 123708011454617) (lf 1925327) (lf 139104127639781) (lf 10201194520)) (node (lf 4228259887) (lf 14295916741) (lf 1007699) (lf 126456722931776)))) (node (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (lf 62126769446957) (lf 119311441764505) (lf 8389615707)) (node (lf 5570224147) (lf 35738356244527) (lf 53332622835744) (lf 3260675)) (node (lf 4228112411) (lf 8412670172896167502018) (lf 7584161865) (lf 3277139)) (node (lf 6912598055) (lf 663631) (lf 62129856929895) (lf 123155772080156))) (node (node (node (lf 13490069641) (lf 14227767375) (lf 13490069641) (lf 13490069641)) (lf 132503030833297) (lf 549490837693284378) (lf 16846119099)) (node (lf 5838675991) (lf 106115691405487) (lf 7181475939) (lf 3293455)) (node (lf 35736342749213) (lf 468418346611163204) (lf 7449960491) (lf 3219847)) (node (lf 129204361732267) (lf 132505178579145) (lf 140203773485231) (lf 125355869110316))) (node (node (node (lf 647185) (lf 117661971955796) (lf 647185) (lf 647185)) (lf 67074370527274) (lf 16980385997) (lf 69826371108926)) (node (lf 10268893321) (lf 106115691421873) (lf 7315693637) (lf 3178789)) (node (lf 88521357631641) (lf 876621) (lf 62129722662957) (lf 15301927012)) (node (lf 97318390292621) (lf 102157552558725185994768402) (lf 132507192107185) (lf 131953878499386))) (node (node (node (lf 2214731785) (lf 138553498501216) (lf 2214731785) (lf 2214731785)) (lf 9224227823600260169882) (lf 69825498701911) (lf 141304358772929)) (node (lf 981871590655615122) (lf 55531042054213) (lf 495453140528185382) (lf 3277119)) (node (lf 319523) (lf 1053962173398220994) (lf 132507057823949) (lf 123155503644696)) (node (lf 4228243495) (lf 47834326425623) (lf 2023651) (lf 13422362691))))))
set_option maxRecDepth 524288 in
private def p2479482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c3a389650e8928de29385b70be128d609e82e4946700fc0494a318b6a15d42f7494d851a0b0c0e288a704f608ac11d894c945f02e412a4a2d87aa0fca510ca210a6614c43fc89d30fe928865108a2993ea1ff2510c8bf0f9222e450187ad0e9a1fb43f3863b144202d4059878f0ede1184228828700820dfc51481c5127a01440f64a2b80a2042449e827c94531fb43f380b50f1e1144143896506fe02e40e28253053609da510c8bf0f9222e450187ad0c82288c3fa8a21144f02cc3b74a258bee190a511c64b09be27fa510c3ef08e20a1c27782f907220fcc23683d3088e110431d874d0fce13bc17c831507e624f41ea827d0fe2070421286150032287e0648412943b14bc2774a1b8be217cc1cb854306fd286628a851f106d285e2218441081d28561c8838d069d284e303866894230bc4179834e845f09041174671807a024a337c6710bfa19ba507c52f141b15c4504c4c909d1280e5018a090a5e27fc17c88b909dd282e1d683a70be128260598a0704ae06543c04a07832a1fd2501ca03140b28043fc4a038166095c3c28a018ac6192a4ffc6470bee0fca4fec3d5080d27ee1b7837908d927e61db85d693ef069c2e0850288ef095c3bf447188ee0dc423849f58c36191a4f9c0b9082527c626389da91571d2c03d47cd8c761f3445549ef817211e420949ed898e13242e349eb8a96073a4f4c1c103c9279e0e0818e93cb0f6c23d840293c7186c32e49e18e761a4c00247078e721c1a4efc1f504a127760fa85d08d5b1ce435649db8c2616dc28049d98c26133c308471d8e3a0daa4ebc3b906890d2e209834b0831275616b829d0fc5274e2ad864a93a301041aa49cf8986131446049cd817a02ec34c49af85fe26ba4e5c3b7068d272623c8418938f02fc12949c5865213f24e1c23b045601ea458c2251162019a466c62f10ba18c441488a3119a21aa35cc6b900cd270625e84f8937f095c3fe49bd819202a24ddc29d04a126e60a882da936f148427449b5876e129a4d9c5f907e51c5e38b836a9363052416b49af897a13824d6c29d05ad127e23c849e9357087c16d49a985fe1382451c62f1052217431880b511461ea24d3c29d05a91c6612185f28d430dac3508718934b015c0f748c9899223224d1c31509d5268614481c503d9267e263852509d123ae0b288ea933b131c30b83310a46141a4cdc563116d26662fa8644928319441c88940932f111c07f49958d7a1ccc37f49938ab61912361c005016e1a4c39d86c29323131c188852309d5263e18e84ea931b032c209498b8b6a15cc2f449898b661334280448989120f9c2074987827a0b5a4c2c2a905a908c6118807a930715c44c0c4c909cd00e601c831306a925fe302866a926318bc498497d8a6617ca206c01f01ce10341a84247848e08cc03d4713879612e234ac6950e260daa457c253115e09424bdc22312f30ef42eb4977866e14ac19949758c3619124b9c08100fe0b6229bc5370a7613824b8c1350892125a4b7c3d5080925b61a18083067d25ae313825e92d316ec11885f092cf0acc1294965885a25224b1c1bd1299258618884e692bf16942e748ff8cf223fa4aec3310831256e0de807a92b31c541b54957853a09824aac52b0fed254e16482cb00f525463fa857d0ff1253e24686150cd92536079807a9297070413e494982da039a4a3c6350c762252353c6a70e39249615f8924928b11fc32e4943845201ea4a0c6310c660dfa480c79f0f4e1ea43c58677120124fe16282c700f524f61258249003124ee26384e69273162c2744937898e13aa49ac2390b0a17ca499c08105b524c62db866a8e1f1ccc387492f8662185c20a492d8bfe13a2480c62f120124ae2fe827892530c44275492780320bc41798354924b0b0403d4923840a04b403d422f845e01ea490c5850ca1247e0bb80e6923b182c1fd491b8d961b4e39f86d29233246411a82390ff124663d682430f85245e2c58650922b14c40d9491384ae1eb2406c80d003124463ac884100f5243e1f280a8921b1f343a580189217090c2f84909826a03fa483c2b30cb92416033836b0d721cfc38a490386fa11ca480c6510af6233247fc62f0ca123f61f08414808b01140f748fb82a2128247cc6350c2123de26385250a0523d609880a1019d23ce23f84a091e3160411f81ef011617ca46bc46111ad23be1f0840e91db22e427448eb82ea01ea474c02b01b9239e03380310d6e1cec35448e5809a07ba471c7110d83019c35386c091c30b2c026807a91bf031c05448dd831206a246dc4fb11b306640d948d788a20dfa46ac15705ad234e14e88d087d70fac30848d182a20b5a34ec0050d371a7434d48cf842a06ca466c45308ca0dfa465c39109dd2326227845f06fd231e2be84e8918b01ac03682cc9187065441a48c1800a0dac34d87390e2d22fe3108646917b153c32248bb879609142f848b98a9e192a352c0050d4e1a92046c08d036522de3108644916b08e42f548b380ce089c458c6b70e761bda457c19f033a030434cc0670d721a5e34c8697000922b6143827103d522ae31b863906fd22a60b8816300f5229e146817305c90dee1bd8018914b02fc20348a388ae11ac1bf48a1833e169c27d489f81860a9c129489d8766129a44dc47b0941226644c88830a2a221244cc51b0a22222a44bc21f05a9) (q (ReplayFast.packedGroup 6 0x1c02179c02905e50b9e3a782e68ea3009c46e433787520cda199c3a906650cd61d483348e431d5c390432f87420cba196c3a106590cae1d0832a865f0bac197432d85d60cb2195c2eb06550dfe3a8837e802f005c1bf400d801a0dfa00ac01506fd006641080188f63205400c4793904a00623b9c77300311d0e3f380188e83204400c473f903a006239ec79300311cee40c80188e7320a400c47338f620062394c80100311c8640480188e03201c00c437986f20062179c2f300310b9e173801885eb0bd400c436f86de0062178c2f100310bde17b80188df71c0437d46f18e021bc2374c7010dd11b4638086d08d931c0436446b18e021ac21b5c72906d5019e3948066800b1ca400246af8e521aba34fc7330d3d1b9639986e48ddb1ce437646e38e721b8a366c7390d991b1e39c86c68e1b1ce438646bf8e7e1afa38fc73f12b11c1639f87048d8b1cfc36246b58e7e1ad235bc73b0d6d18b63a1862c8e371d0431646bf8e7a18b21efc72107bd1aee38f83de86d71c6c1b540678d7e019a35bc6b700cd1a8e35d8066800b1a8c002469f8d3e0012505c3791495253652d894c881b282c50d401b80361032480c7931201238611e88e08e2b0e9438a49cf85de273a4a0c2f11281232617b88c894b708f452d49f78c2627da532c525127500e62158038934315ec4d0498b8cea262a4bbc2f312ed0f7e17683de8b5f0e942d7430585d20c122d6c3a50b5916c61d285b0890f0e8c243448587461212184c2e906110c0e1748302860f0ba418349ed875a27b2190c2f10641010e0118042879f0e9c1e743d1874e0f421e6c3a70799034e01280d2819f009406740d1804a034246ec20711b9170e1d685c28353009c0d444978756125a1f6c2f507d90c7e178831e86470bc419145c5875a171224ac3ab09290cde179833686670bcc19945c7875a171a19ac2f3066927ae10589ea92e30eac4b848f5804a23d2531c6170662140252fc3d5017e10124e8c33113a1297636786bd8d7a019a52dc67d1479294605f8254926f149449b4a4d8bfe13b2523c1a70425290e08d849c947711e4339492385fe0cfa047c08f1245250e11b8942945718142814693800a065c349873b0dbd08fe11f822d00f5288e0e08276944318f413b469b81de001434d86d48e2b0dac2d687150e7e1cba508c445088219b2455c7d31155280e31e81c504ed27ee2da866a935322fc3e4427b940609ec4b1c7ad0166256e12b876a914f18f42a18549114e19aa4a6c28311c228ea0c5c18b0c21229e30182768dbb14bc2f9427b9352229c13d895b1486293c36e88d781661dd236eca11046a297c36e80b30ee51b7614688d70dba18f44b1867f129926a612b895a8dbb235c0e2863d0dba07aa4b1c54f0c8617dc30d83f310520bfc46b85791111256e13d88a70fce1fb43a687e9016a1e3c46b88bf0f920a1c0e2863d0dba07b42a785750af2190c3fc87f50bea147c4d446dd850e28aa13dca0304f61b7452a493d88f21272470c63b05860a0c119867d048e03cc13a82790c0609244f5866a8dbb280c48946a786d61a9c36e427b84f622fc4708a4c88eb24f4033427b88ea08d413d48df8c2a19ca13dc47511c2297c32083ef08e20a344fd88df04f605bc525846d072e2692470c25708e9237e32083ef148e29744924475914e1fa451387f3117e1f2432083ef08e2291c23a87f90a3e0edc4da8a23093a04f43fa88df042a23842ea415b80ce056c49ec6b70e761b62470c59d050e1d34114823700f6296c165829b0ffa094423f85a503321fc43fb861711ed237e32083ef117e1f243a688df0c8211c4143874d148e27ec2a783970c8611b430d844714961ff408882c911c1237e2388287148e27ec4d281ef03ce11b4026810900a206f40e08443127a006446f807a88eb280c2e4891907de22fc3e48a2108ea17dc1f982f905fe1fd4456c58109dd11d63208471050e1d3452386430a9e11d4086816902be256c0f5447588e20a1c3a68a4713f622b44b18a4b007a11b41c68474915b0a1c3a6829b14a20b2c164807b009a22b40884a518ffa1a3432d859d0bd528862978a230fe9229e5018a2114a2095c52a8a43046a297c1f786411422229c5274a1181661de2453c45102e6298c1468a65124a229c25b8a6705e20bcc50881b106a1299e46b81c504ea04240f24a63878e298a532c28d02e6114425984b505ca2494531c03f08e929862de866a94b316742ea441787560e9c25c44118822180420b46e18e7e1b82528ca031442296452a823514c2298c5288023004e2454511875e94c719041f78471051a05bc11d804d007e04440498447071a11b2530c64107de291c52e8a4f124a297e059874494bb19041f78471051a05bc11d804d0222111c236839703dd296e079827503be044252cc2571441265615e899500cd1af639986bc94af093c2034a5581661daa529c5b712fe276a528c64107de22fc526827b88e20a345238963020e058403d81bd04eb09ec3048274949f22fc526c0b30ed9258e4fd84711496258c1cb846c92c7291c4fd8471149611b41cc811112c607aa525c44714920444028893c949311142238278948f0db41ba846c948b01340884a1b9422286a23ac0930732013423a4a43816a29060598768864b0bc41924a3f816a1e2a51ec28114770b0c1724a39804a) (ReplayFast.packedGroup 6 0x22434e82d70df207dc1134bc188b61f625dfc4d913312ef63408934976b064c5da4bbb89822ee6056869c976f064c34e4227832a089a5dac0ad0d2d2eb60b78bac976716cc2668a62976316cc2668502975f08e44d24bad82c201ea5d5c4c70b0213a25d4c0810106175a4f8c52113e12e9e246867b0cd12e26323864b0c3a15ac5c44ba58b6e184c334813b0cd52e8e06083290d3a060c27e4ba1810601fc2524b9f8a6617c25cec03f06a5289651283f2973706445bd46f7854a0a9c37b4a758c3a156432246f78d6e1bdc323864b0c3a187c53a89050ad6089a5ccc55b12e92e5e1118a758ac229d25cac0bd023203725c9c32908112e463918484971f02fc06e8119138d2e3612a84fd01720c9c20a4a8f86622a3a5c5c507033209425c4cb8316fd2e1e26384cb03512e1630083fa9707187c3234b818ac2192a3e6cb290f992dfe16a82db16720a940ac890496fb120423d890496f71ae40558696933326642704b778aa62dda5bcc21b14ea24145bbc61d0c892dd618884ee96e716a42d0890496e30edc28b895e96df0bec19f4b6d8a2e169c2ea4b6b8a2e0ca41a2450f8a1e16944e04b698a7a17ea5b3c2f909c125fe30985b70cf625fc2854b6587220c925b1c49b0ba92d8654f85f509f12d7e1db84a496bb088c16d4b538c462d4a5adc3d508052d660cc8b5785520942558c55115612d562d28a9f0cbe188c54d4b538c4a24125a8c5f909f12d3e2668610969b189432c4b4b86260fea546c3bd1519157e2af85d0968b11fc24e4b3f968a15cc59f4b498bee2c725a3c6070ca12d163288631167f1f4c2298b3e928315f432889410c0a139a5a1c4c70a0d2d0605c847914952cfe2328a82918f14bc4634b3d88560fea59dc43d008e040a59cc2a7166f051c16b42078d9e03120c4c2070311288e1248a22966b092c07a8278831306240e74231848a08c2599c2a904a52cc609b80ce965f0cac596c70d0e2d2cae44d87168147028c0694b2987222082593c3db07ba2302592c1cb031d2c8e188891d09d52c8624688ee963f16fc3354b1d88fe19624d9c9b309c12c6e1de8155094d14ee29d85fa96330ac415786a291cb08ec4724b17822e048c25041158542045416b4b1587b217ea08ac11504c12c4e2d885d4962312fc2704b0f817a2b9a586c5f909f92c2e2da86370cd12c263c889048e5b0acc32d456d8ada0dac3964b0787ae0fca582c82712092c0e44288790cf62222580c1830bf52bfe2d0865a95fb15843214afb873e0e8c24e4af985da0ba41f94af7873e0e942e74af5898e148c2744af39096205c4824af187ce18424aec61712b92bbe0a986a295db132c2764aeb80a20082574c14305ad2b9e158825295cb157438f4ae390b2005c00680150ee52b8623c865c902b210440a4a858c6618c43bc800d15092b7e17c84ec95bb18c43198a94952f2b5c54b4adb952a160c3fc4ad98b0a163c56a4ad78afa162456ac855002e003400a8018952f22144268583002e003454b4ac58b0a2b12569c7c30afa1efa568c7a50afa1e82567c15705b52b3615d82b90d712a163bc86310c662a12565c14f094d2b2656388930d022202563c6770cea21f2562c58b11092b0e17a82f70c212b061cf83a309492afe1d9849c957b1a5c3754abb95761ff433a87f8957719e43418892887f0f5c23e843e9573046408d865c956f0e941d18658956b0bb417785fa856f189c24182b69567189c15a85a90cb52ac62ae8716955f1c441974aad8b4a1962555c5a10aa2174215bc2b70cb92aa6186852309cd20560068814952b1fb454a4a81801a2a02553c62712892a963138a9e95470ee41d88a9a95430c9c19f4a9f8b4a196a54ec6a30e1a0cb2541c00d15052a6e23e848312092a663db87c30b062a1e0068a86952f005439d4a95802e00540068742952718a412f4a8f882210543308a8e9523019c39a85ac951f182c2804a8d87662412545c479064e1042544c53f0deb001437a81ba950f005400b873292370274077891b01892a1600b80150eb12a0e00b801512192a0600b80150e79205600b881494ff10f434d48e38742238c1974a7d89d613a41c983208263184c2de8500814304c405080d294f70a1c02681e494f321e40c98a779026211c34c4a758436154c4824a73879619ec2f94a718332095405c8a6f8356039a536c28711c929ae2de84cd0a9929a617387010d31299e12980b901cd296e18e859103dd28860e08a21002d280e1258a030029292e20884130c2e0cd250dc4c90c21282e125824906f107860f0802092ef18fc40e827892b318ec13b4829806a024a115c281045608ec414494d897e17ea495c60312551a8623e847f0e3a1a8435d86a5121f13042fd49018496243a46ec24b07ca031c07c80a89053249403d80f304e92096124827c9043181c1fd45058a0a17fc284481d81fa0de240cc841038207140068815802a1d1a408c1bd03821c8403d480d803e016236fc9e10d3a1b7c38b8567032d20263f681c5001a1fb40e081c5002a1d0a403c2871415200633e894c8037109400d47b18f32240200cc76300311e4e3ae87b08ee71d943c947598e8a1dca3a1c74d0e851d1e3ac880c8e831d6c3a0473f8ec21cfa39ec7470e791cee3af873a8e731d9c39c47338e921cca394c7530e511f9e1d4897686ff1d5c1bf47018eaa))) (q (q (ReplayFast.packedGroup 6 0x27be4f7865c98972be4624c0af0d2d311e4f086a897870a1c0e081ed14430044005894b050e015c5e18a20984706946114c4581e6250e008894313d1310e2bc8c4297870704008800b12960a1c1248057009a005c492895309a220940998bc3059d310e2c6801698830e5c3284c3f85660942481c3731205252e14380f70c7e282c4a54c3d8c4a11f432c85cb093925661618958857f0afc13a4c3b8be20e3c2f541d784c6075c3224c3984860b9261bc5b50cdd30d602881ee9867197410186589863019c39a49fb8c6e27ea412c63d104930be0de81e4985b18fc07b8278985715cc3284a1f87d2287a614c5670c95309e2bf857115c53096358871088eb11d40ae4c238492133c4f34b2996522f12610c28704f1307e2dd85ea983b161c2ba8ae2983707142ba85b30a99306631e854904fd296e4b0831108562472350cab50d410c6618c8a5a982f00b44eb4b2f85d62cba4bbc00f12ed2c962688b2497e318ec31b863915052f8e01380290a09166e1d483ad0a09164e2c983730b351a861d186a096f3088c5bc44db9582136a52dc01f14b52ebe1748bf095470e8c5514b73874a2dca546c39f15192df61d18b7c95370e8c54d4b2f87462cba5d5c5211755135e17484d6951f184c5474b2785da2c9a582c85b16092c263cb8b08944309245104a538b0e2eba4d7c61314a525de31f89768a27144c4d74bcf8a622f8a5d9c67d179d2e9e30a8ba6936f131c4db4b2584922c9221fc625087d2aa62638aa891cb0a3447249bd87d226f254ccad715312b662938bb295af15ec56c4ad38aee2b5a562cac515a529ae31b8a6a826313340984a878f6e2a1a541c7d315052f1631e8bc4901b0e5440647e780521f9a19bc029066d0cd60148334982b17fc00f84ec949b192c4ff854f05f2293214fc2d505b60a7c0ac86a297a321740068bd09827071413e4c1186220fea607c151136930362bd865093ab05444ea4c0b847217b228bc3b70a2e0cfa604c3b7067d301e2268459002d2f4642e8017002a1ce24bbc0fd0496004c004837d12ee2f4413e4c05810e02142e94b5196a2101a5b3c54f16cd2cbe23f847d165d300e295850298030c444c0c53113012ffe18e84ed0992114c232800c968714945a14bfd8c6215dc3284bfb8ac6221a199c02906652fe626781a50a052fde1dc8159094d2fd61dc84a4938b144c25e89c497e70ee41a34bf185fa23025f7c47f128a17dc2014bed8c3619625f5c19d09f915062cf81b90a812fa6024811097cf263c264846708aa00325f2c3fb07220c8a5f1c03b062a0d4a5f0c1910d392f7e2b189748b570aac2d5865a97bb153c4ba4bdb8b3a14125ecc7ef043e1ee25ebc7f7043e1f025eac33106a92f4e1598aa497a308240e74bcf858a16ec335418182b20b4c12f818103e61a625e6c01d06492f2e05a8bc981621dea540c79915012f1e154865c8a13185c29583310a112f1631a863f15c52f0e104820d031d2f062c588fe95e318e430a8af094270ea41d583ad0c2a284c20c4bbf86fe005400b82f505e61d0424686150832103c21180ce9657005c00a800d06fe09345614a678c3a155c322498788fa128235dc7170d76188c2fd4933876e1272260c4c10f9202c412b876c8fa3064c05686de89ab184c26a47cd84ae1f223a5c47d0939135e4f08703060513562e082c50cd5130626a84d70f96064c26087dd0a5602c43b6842b008202b434e874b0fb205443e987d116720b5c16d829b05520a9410a87e30d4606cc309807d0446069c53888ab0fbe04bc2db87cd0ce51d2e0c984d701621db4020842b0e96261c53344c18326135c26087cb0fa2144449987d916561d2c058876c96572cac16a474b884e01043e9874b0f961f4415382a9054a1f8c056869d0d46053416d821504461f7c1e285330cf606cc4b488eb14e124ce0c98932977b14cc46c493382a20b6c3e587d1177a054416d82d703ee2ce44994bbd82a22ee604484a689b707dc25384a10112049435144d78f9e064c26d84d70f961f445dc4bbb8dda1a8a5dccbb905b60b5409f814d054a1a8a26bc0b50faa064c28e87cb015a02c434b876d177602240408347068a0be419487d709ae107c1fd4bbb8982147449881930f961f4435c82a716552d6630a840e96570b5c09f814d126224ce5dc86a2926307e40fa84fa89b7064c3e587d109b602b405880050d3e1a7434b86ef0d9e24c416b813f029a277c35c49318fba07dc0d089310c260aa43f1493183ee0a6c3e7851d0e961f4415482a704aa1f8c35180c50446022404083fd0fbe0d1c199852909be294c32586750fc1136e26d87e1032a064c3e587d1015a192c2ab8b830dbd136e4dc87d9016a116c3ea44d787c2135605a87d489831f2c26084d709aa1f3c28e80ad0162136c34b86ab068e00bc0a6893289ab12f43ee852b09aa1f8425e87dd16b21f7c59587d902a20b5c14d82a90fc619d4309893096572d643ef83c516552d6626b84bd097e1f2c28d8bbb0e6202c426c876d0b9e175c02081f9042a16c45ac81b2965713543f08bbd032a1eaa26bc3af09aa1f8425e87dd097e1f2c3e88bbb016a02c45e187d50eda135c3e7842b0a5601041ab83310fae116c3ec815107662caa26bc4d50fc202d43ea8bc3076e2f0226ac5f50c8a135426b8bbe978713043e580b50faa2f040a882db015a) (ReplayFast.packedGroup 6 0xbc25e7c015002e003439f4bbf862e16342774bad8b6e2e9a5a2c5b70a4e17a2595c0170e512b6e2a784ec95971fe42b98ada958b16ec03d4a03866a103a4ecc86108c61e6a4e1c88108c61ea24c2c2f9068d254e10a83af0be5250e2db85029283119454a493f8c160fdc276482584961e4a022c045104908be022822e924b011462148eb808a301a470c0451285237e0228bfe919301145df48a9808a2caa42ec04517cd21660228bac90a301144a04231808a08c2006c045001900560228014909b01145014849808a270a115c0450455005e0228016811f01140474845808a254a420c045127d20b602288e090030114400423f808a08fa123c045048d201602288c88fdb011447547d3808a249203dc04500f51ede02288a88f33086c16a477980760c3c5ea47578c7609244ec4721808a292400a800d06fe2b0a2cdc46900f207143c543ad83261b7a1d5c31505e10ea61be845301d10e9e56287c50b0222421b6c63d111a1f1444884cd183503a643487a708ce1154571407988d2114c2328a8080ef0a8c16b406f85522352022c07900ee1fb4037885907560eb41b683a705360ea42cd87d308d2116c3cc884902a20b6c10a821f0f6e0114326866f18e10116037885905121fb4424815100f217241d583ad0ca21a3c339892b01d20114081441782ae26aa1d4c06f10b218bc31a885d05461f4a1cec3290a2d0db603b87ed00f201bc42c884106da0e7444b87b7052602d43cc439d80de216414e87d3016a0a2c3cc436d80ee1fb4037836d0b361f4c5e2839d108a0e9c14d8c7107560eb446f43a780f201dc20b87ec873b21041ea872107e602d43cc80b30ef201dc3f6807905aa087c3db82f900ee1fb40378859100a0e7412980c3074e21342c5846309de2994424853110a220b45fb88ae874f094c06180b905f201e440283a9073a0e9c17f882d00820d4c4b2852b10922144457815904460b62390c8410b361f4c14d806f06da2f1405a8799166a02bc03b87ed00f22164402839d07560eb43ab885d0cde19cc33b8613054a0a9c42488510a2a204435c87210d2d20460ac8b5c8e430ea41d3817d02fe13140c9872109fa21341948bcf10591d5e03b82a90fd9166e03b87ed00f20a7420bc2d50446086c6054377877a2b2a03bc2570ef201bc42c837708d201da1bbc25718a61de21bac3b7168901de058879880df22fc2cd87ed04ae27d442e87d306ea166c3f68283130a180c4ac836d17e20b0c59a84170b361fb414180790c8217243ab807700de0ddc1b6884d0b2206543db823518f5105e03c875700ee01bc20b8811189d105e4fa885d0c2a180420b8c5910820ea41d38bcf063a10cc1fd4c5f81561a92509c62113250dd620b864106ea0db4239441798b221044fa885d0b361fb433f8a130ef210a420b4a1393ea21741d583ad0cde0a6c4e38253108a02e45094c598b361fb40598c60989f28043db4a4d8652100a2cdca4d10ba0aa4526885d0c3601e454f885112ea09442ad8199109a14942cd4a4d80f2293410d8223100a0e7437b8c0b900a0e7416b825304a2025c08b869982fe1a62526c07905a219042e4837506ee0eac1b683ad05aa0b6c14d82a5054e313c33786130d22214428a8c0b029a021c54085d708ba156c4208a4d1099302e03c8b77100a0e743608b8317021c725c4c17f04a926161bb837506da2a0c1d583ad17e20b0c33948558ac619122f2c5f7155901e61d683a718b2215403c85e9130a1a1c33d87ed10ba0eb41d38c590bca21524c2c98510b20eb41d38c5910aa01e42f68c0b1712090c3f64b898f6e212410a8805073a2e22605c85500f231641d383ad1815313e1d5836d075a317a4c2c07910aa0eb41d38c590bd219d442e86830fda17962f68215130901e66358c4f10b201e41d38c59075a215434085ef042a31dc16a407998d6313c42c8c6d109201e41ba837706da0a2414987d311a62a0203ccc6b189e216442a88490bca31641ba837706da01e4328867508d221745408c75855223422f2c6350c5e1f4c63c885c80f331ac62788591092210403c8635114631e43e9407998da215462c83a7075a31d41b6837506ee21246358855189e216442080b5150231b41688c5900f201dc2f2867510ba0b3c63c8a83166a288c61a872098f707bc028881098f320141ce8181856e0a8c313826105aa0b5c04c818098db215463687b698e30aa442e4c6d832a31b2627cc6b18e2313c4244c7787560eb414d82a910ba19ec3374c75847217ba627cc4f13ea2172627cc5910aa0e9c1d583ad0cf617bc3378215189d31c66388c6a98e705643604c7190aa143429785290a662134428882d1672299c25e8805073a192c3238bf70ace187c482893116fd31be17f89fe98db14bc4264c6b98b221541d383ad0fda090c2f7867d0d0621744fa885898d30ffc27e4c67883e23ba20bc177082d319604b825498c708744824c6184ae1de262fc29b053a2fc43394c5d8e3e085c10e86b898b30dd41bb8c591532316e0ca8a9698b322e442c4c578176095262ac6211179314e059884098a3087c4c24c4f85360b52622c3b70b9d2886431894b81661e02412c825050e0704510839703d9209614380110016252c0e08a21002e31144124bc384f61fba4a1c287038228845e18249128603cc13e83971789313631e863b0b89)) (q (ReplayFast.packedGroup 6 0x245a372c6e5085e1ed415489d719760ce44b98715165a227c0ac88ae92e701043208cc719de2384096874100a200844d0830f08ae301a387c8c70d1d1b9621283fd05521ed406a80b50dca275c38787ff030225ca387cb571666074c06a8af9015e05fc15489d70e1e001428e86e7032d275e1d283a30cbd25ce32087950f9e23840968729119f00dc658470f85522c5c06286cb0d9e1b3434b870f0336067419786a312e6275a372cb571666074c269817f167202bc06281970dca1b3a3dac0d50f6a1fbc40587b905522ccc468809703221b0a3dac0d50f6a233c3f58d0712ab10bc3f8847f016a32f44b780c31a4611fc128865f17b613dc4aa4d23857232ba5edc47f04a2197c5ed84f70fed341e21287e9140e33fe68382b905761f943f58cff016a09543c780af0322001434e86ef0d46115c23581a107722a5428c84a7099231c403f89849a0f094c67fc3fd0fca0354057819119f31a7c3678b170189233e67c842f00820aa446785331a3e225c4294cf987fa035467c82a905ae051c0578b33018a06440ca86cb102e1a5a67cc0d501ca33fc67c82a9119e149444b888a99ff0ff467c82a905ae051c0ac80af16662d5c44b80c5033e214c52e4cf98a5e233e1548b5705aa066446747b581aa1eb41548b5719f210943d987ad05522d5c67c83fd016a1e2c59987b50f7e33f40c9845719fd1ed63d987ad016a1e2c3da87af03021eac145863516ae2ccc683848308ae11ac0578bf7150e03142bb86cf0ca21af4347819f196e1f0267cc42f0f760ce423f8cbd19f22cb267fc51d07fa06643da87ad19fe1f0430b8d230f860edc5fb8c249a4711ac2948bb1150d33fe0cf8cfe9a4308a46174d1f855a0b5410b821d0d72064462549ef93de094a47cc4d111f12d065a0865c9a3b208c30d8ab48b370a2431a860f07c60f942cd813384ee04cc13e4bc7899e23e612488f88e2b11fc1548bc70bee188c3128251113e100c32f84a5040213dc1daca8d0b5a1c5439b83b50d812a3e54785ea9a370a2c68cc0b50f1d345e18a84ee99eb169467a4b538cbe19742d48abf16a534561ea83d90189344e623802e826704cc07f4d11819610421f5c24b07d5343e620865108ae34362b9881497b7094465e8bdb0cbd04b631a828b049603d459a827d038a06f4096811100ae115c00a4d0b849603d460980149a13115c235805113420032683c2a90cbe0e9468349f38c0627ca683c2a90cba197c2fb86230c4a0944100849d09420fcc1c18c730e3927ce30789f304a53416100825098d7114c6354cd78fd61b0439b847f0fca114c232849d12662a541d8853516a616b458e4c73828e31ca191c01f064532be2508cd709390b3e12580c9195d04b609682ce99ff2fdc58b8cff0d71340e04384749a03162c6444ce9810a33a2596c3fd197632f41d08b2c996301446584a91978e197c31183a51521325602881110042111c64a4cff95f21a5c04b825299fb1efc17f87b28cab17ec32a84fa99f703d459a8607015133e627b865e995f0fa46574cf782fe1b0a67ac4fb0bea2ab22f2c5e5080932e665c8cd499e70104188853106a933c6194882e928314cc4a04cef9086203c0c087d699db00341904cd9899a33624a0c3c906ad112e229894087db112c1f64cd181e63342675c3110a5a0d3a52dc52d14b533a604484a499cf01e43cd4ce593ea1fea671c3dd012e101a670c23700f5337e194834299bb27d443a4c8d82be323266dc45717fd322631a8c8899b307142a64cd7810e056a66ac9f510d1334e17582ed101e11fc2014cd182be0442667c4810811328e22b8ca2999b01fc23a4ccb88d62f42664c3290f29331e3ce8cc5816a217a661c21d05b5291600780f5148a01ea660c2d702a22eb25fac14f17e932fe09f814d0d450ab61568b36997b11fc5ad4a9d87422a7265dc2eb17de203a596c47f128a2fbc516849d0c4618941968383165932e605a8bad93ea1e9a1fac45308ca0fd45d6861106fe003400b801505ed32de2be89b6996b18d43284cb386360082658c02108d60c7a5d6c631169d28ae1498650931b108c24685b70a5219ec5d68a2b117619bc303820d131a01ea657c0f5015132b63568cab868625b40174c9b993619b2654c465191d309619f8347065e30940174ca78f8a0a343d34ca5851e245a647c00d002e323a651c46b00193286019816901cd327e1d7833e993b0c741fd4a618c6e298264dc49300f5326631c84910ce5325e31d8b34992b0e442364c93863a13b245ac5291169324631c84910cd12a3e04883ce875714942128331008226745478355034a03241d54c8f802a1d623ccc2a50f3132360b4807a9917003400a80170e7529ae0e28a6a99130a2432848c9801a2322643c0050e6932163de857b17fd320e2e087e6990317a463fc0910bd531f62c584ec8d4f1a9c0ae4a1b94362f9a63dc29b0b3a11e43374bdb83320c9c5ed4c7981aa0962515c5b70a5228aa3f3c50b0fce140a475c44d11d528ae5158ba698ef16f4266850a988b167428f8c44951702e45454c718aee13b2636c637143531ae2328bfe98c30fbc03c80e898b318e4629cbe709d5313e14582789887119460dc45317a123ae22c841b11d6003400a82f311dd302e21084b8980f003400a80170e812ffe00a800d002e1e4a5f3c31d062e0dfc5eac015002e) (ReplayFast.packedGroup 6 0x11d20a1c14315dd33de0c281a099df0ba417784e099cb18fc59a4cd788a21184665cd0b0c7a0052663c117085d330e02280188abf087c2af4cc1810e057265dc081068932e617582ef09f132c61ea8a4c995f0f1c03d4bb5842e2ed2650c65305a20fbc4b94c75803e0c82638c5810be5318e1cc81ee98bb082c2e34c2f8c7e03dc505827897eb137c1c4856c97df07fc27d4be58b1e2a525edc59d0bd925ce4b98a27813e289c3f74bb594ea318a5d0cba101b92eb631a828b1a1d1d7631a80450eba2ffc68589a100a20dea5c5c57b038a079a5b0c9f50f0d2c3634b86ab006125ce04f897316031dfc553c0b310c125ce04f897300de1dea4b9c0b312e52a46312847d0cb9297640580b30ee122be59c8c5d16fd027e548809f0ffa22bc44a8a5d1102216c4138b39117e191c325842f0fc6187430f82a5154e1f1c1438b0c94bb2c04444888110b6209c59c86470c96299c217861f0ace2972580cb0111012cb659c8a7518c62dfa580c85b104e2ce445f86470c961f8c30c861d0c3e2a9c3e3842f05360a945808b0d8f520544056812d05b52c060228b350e722bae01b831d15d510be1298097085d2a9e0ed856b16fd2a4604f8881115e21ac3fe889510b6209c057864713fe2ce4325861d0c3e0e242178a5d8e3e2dfc15282d317721ae2457c09f0ffa220445787a914ba1ea442d8827053a0a941538151015a0b6c250812d09b610e421d8b010d3929764688880915f027c45788e188d221aa457c09f0ffa2204320885b104e228c05a87a9167202bc217829b054a0a743f1828b166a25c43e388e1115e1ce2525c041061e00824b8c1910d2e1ae40ac8cc2885f0b5416b8251010a10ba457c0511342038e22b8cca813f027c07189f510fd1ed616a82d70f32021409f81d8870f16945b040e3813e1fcc07184690f3e0aa41298b5705aa0b5c04b817f03ea04fc0428a76835b132463840e3813e1fcc43082a9108e03541298b5705aa0b5c0fa8085022e02d423a409f870e33941c3809f0fe211fc07187e50fd622bc3da82bb057206b43f4897107a611a41fd878f06221fd424e84a1010e07624b8c041080a02e4467c71501cd1ed61c3809f0fe211fc12889450cbe06642fb859d08060c9c27b87f70a0a14ac3da48af81c610ac1c387b5835a1fa238ac13d09410f7e28e8536835b0e1c04f87f108fe1f943f580e307de03540d682bb05720f7c234878f17ea335a1efc51906521024201824f161906b623f825104a6197c0bf80c101860804361869717ea1ae204fc38701c6107c23483e107de0fec2298465152a06b45a583110fea027c15987c90d661b5a04fc3fd0fca064c0ca87ad0d661f243138715013e1fdc30b8331099a2e2a04fc4bd0bf6094c32e809f08721a941ef47158a5614cc3fb8aa50ff11ace2bd8289038a26840f3823700b106b61c380e3083e11a41f0845308ca2a543c783fd0e9a1f9406a80ad0d660acc3e4871517ca15dc26487b509d21d0c0d68b248f6b0f8420f824b019225c44de471587c2107c2328453152a0fec64e801f0fea268436bc1950f591ace128825302fe33e21c3c0e30d6631d41f780d51a3a2d5c1c38b328d67038c34cc46905522d5c59989d7055a234416b82d5012e1e440ac842f83ea1a621c3c09719ed07665da86b8825b129c04486bd0d6e1b5c35980f102060e1c0ec804681c704b466a80e3025a339465c8a5d050e233a071c12d19ca038c21782a91976292c66e442f94ba0aa466089f5119e2ccc3b28715017200dc0288ca1115e3252071c0b519ca2eb452e842f119e1c5401b80e3152110be21783390f6a3372548cbad14ba233c64a8714919f27d44674a5d855227d442b8d1f0f89233e411885703021f8238ac2cf008a1c3e4fa87728dcb00bc1a3412d8dca1c3c3f78a5d08fe0aa441f880b0c82094c38a81810172030c0ac81510faa1e6c5ab8bef0cbe0a2c27b82011522225c3dc812d119d297642f82a9107e202c32080d503021f5459988d101721e6c14582cf119e1ee404b8a5c919f23843a38007006e014465080e7115f04f40af82d900f60854617470f965a1f9406a870f016a1e3c057829305161eb43e481910566259c5538cf88e1f2cb43f580d5115e0aec15c870f08fe02d4657470f965a22bc15987c905362f6c3d680b50c6a288c3c78b350e1e1d0c01b878f00a200844d088cf061e115c54a4bdb816a1fc43c78a0719fe115c23587e9152a14c45a9c4c90aee13a24e0c511138122be3f580d504a2094c457847f016a030c32f8201195d22be129825101aa05fc3f288ae92e725cc52582e91459292e1548b5304a125c64b88a4a94bb0b5459c821d042e29740624b2d855203545ab8b2d197625cc5a9c2a913ae11fc38a87b5113e32f432f8159065208045a98a90965b0ff406a89738552275c5ab8b3315f202bc58b80c519f21b3c0cd86bd12ab05645dc82d8915f02bc67c47b5855211fc5968cbd0cbe13dc12846e58c821ed437287ef101620fc15481810faa23443cd88e1025a34243a346e58f6a035437287eb12aa1f943f581d30c8203541fe84250fd222bc3fa851d05fe02d40c9878f052602bc002869719f21bbc129896704aa0ae456687c903420ee44b688e1025a144c1a384f70e86153c04080510baa24640f748af9a321c3e149845708d62a5431884c90e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x27fc381830483e7184c0f94d55815e35523e8c64b0ad2191c30e8b830fa136e653a8d4f1af912261f3840f0912124404f4d178a62345a1cac01f072a0c926dbc3e9019210521f6c5fb07ba0f6c5938baf07d936d62a784e8818b0954128812101890ad615a82b312ce30fc4b5865b012e05fc5444d9b8a5e24e2694c799170234a41538d9a9a532ddc5c18b81120a2de46944bd586260c2c5ea4b1f8c6e2c7a6d9c90904e930662a1866b0c0630625f2cbe50f5936c637781a095cb0acc572472d8c4e1cb26d7c6210bf52e4e23c8b929b5b00b40aa80dc97cb15ec5f2440b88160cca6d5c52d10a131ee05f89c716a231ec2044da983a6246461a4c478c7a311a6d3c63b04ee170c3354da5879217c26d1c63d0c21346615487770ee234626d0c47f0811261e0a880ad11a20ab416d89870259333608c8ccc9b3f17442eb85a71a0532d61428cb49b3b076c2ea4ca988a632a25a0c59f1681366e5c182d505ae04fc5bc4d99838a08ac0f54d97850e21640de82be9807184c6014973919a18bc4b94d9584d208240e642b5856a097c0fe865a9b2714a44a1c6131285364629787f88b2b0dc41be85949a4f101420180c3153931c62978c708e4f055c250812515821af439384a7090e192c32383850c3a241405f8d2695c30f2c57084b89b1f15a445b4c83834e320a258c673096219aa5a7ca6714ea1efa0f9c637169d0756310864504be045416a81f303aa22ca6c6c12304a5362e194851909f930c61d28c310b5d2ba61538ae8914b0bac17688a5101d358e1688c789a4f0bac176840693630a9410b82d491d7123430a8b0b11d523260598869119202cc3dc880b107e26c4430867b1402219a4bfc57f0be5232605988690f72202c41f89b110c2232442f8d7b138e29d41528143135625fa464c0b30f722324433899b1ac61f52464c0b311921f5414e8d269ac718ec4a78ba78536225a4bfc0b310be02fc433883f0ca60b6c16b80dd043a085c14d82a70d82358c39b833904aa16bc199819912fe2194194851916a126c60ab82db043a1bdc46a48c987fa18ec059894f174e0a6c16588c913621e6a56bcc8908a62b5a6c4cb5f1075279e307860b13cd361e23c8ce886330a1c0288021063207140f24a098af228226c2c1b10125360e29983111159360623c840899b32f9c66c49c993922d7a62cc60518b1145e17582e90ffe145c40d4d7f88ce11545ff4d7d97061c5a6bdc0ab17c135e60bf869297f7204437b4b2188362c822afc21f0abe2fec2e84d778b6a15326bac90f060933e6230845106fd1ede03d87b7046e33e254ccad7153215cc3e14d738cea2482501c435140535c60fa82d495a72b4c54b85731109302e33d83c5091a302a6b7c1230909232622884610b6a232249dc3910b1224ea6b6c51509f535ae1d083a316b535a614e87d89acf0ef42534d658baa12942ce8a3a9ac702044734d61817225ba6afc66b1422310432885431ab535762358d5a8b87152c10585c29ab70dfc00a86a69ab31e9c230887e9aaf04d422484949aab2e0c4604d51908635426a9c67b0cda19ac2478ac4946708c45194909889224226a8c80f1209353e2b5864a836f2adc30d8856834706dc4b5418f8346063a6a6c5731501304e31e8c1298eb0e5463a4d4b8a5e13a2085c24908a2005c31e81cb04ee042c13f4d49855234624ebc9d71a8f0aa4405883f1a31275e05a82a91a7e12644eb82d505ae021469a89df08e9351600081a09a870bfc5164d41801e001c3ac4d3f8ca60b4404f8ca10ef534f61288253033e06744e64d3b8f820114665873e9a731e4414387ae9a63092c17945598ad6156438e4cf9809a33e453d4cd98afe139a623c63f17cd2d0626184f895cb189c5a08966820714c459140f181e2040a561c02f0326311a555c46708aa332a36dc5190a2220d21f6c56709c10176059805c814f029c1f646a7801a005c561415d966a1cfa02ec05d1a4a0aa46508499016a118c3cb878d0c4e34c202ecca11a4a118c69282a9016a225c3c5805d0a2a146c3d18d2d0f4101766508d25055202d444b878b00ba085422f844f17162a0202ecca11a4a0aa405a88970f161e443cb849905b234d435387a31a5a1e84555805d09321a9c3d18d350c6a34e4681854f0baa167422f844f19b22a0202ec05d0b52057432d85d10db618945724d399a6a34de68185d69a6b045c129411d823a094a696c5251a591a9e4eb85a5153e17542e88cb90cbe188c3128385010e046c3534d3385160a243c54d3195661974577c2d705aa021457741d78c42075a2a0c5550a81274629589d0825b07dc09643b5874a0ed268dc2851a35340e1cf8d028d670dcc3594a45850e29124c6c615131915063148540975b11a45d64cfb849633ea4e8c42513a11de6295877899af0a1c66b4b8b85122e2a697c42b1695250601f894099970a1c6654c4f8c6a313a5e0c28f178131ae22d8c6a9933185464c4c918c2a3242530c61314c131de3098c76874f134c1d343a987de0ea260ec5851839309e2be8c2686470e541914d2d898e24e2695c2231a53053416d4d2785ae035c1294d2593ea347a691c2f91459347e1548857104634665998cc7998e0b5a687c0b913f9342e2748a7d0b1a15e40064d078b0a322267fc589150d2cae00a800d165500ce019809299f309c40884aef8236) (ReplayFast.packedGroup 6 0x18ec445803d056a03541a6888d05a211c408084ab0f822f5c3db8a19008221ec216850d0ec2042c07a82cf0496259419b827f018e0d5c0e48cae8217222c01e82b501aa0d3444682d108e2040425587c117ae1edc50c804110f610b428689650216032c19b84b706ad042e1b9888b007a0b4423884ab0f822f5c43d871302161cfa3dbc563112e1e8e16d85d10bae04641018d028e270d34446888b02020ad406a803d0ec21c4c03d81f10f46143444c8a190992268a3d1c563112e0b6c2eb82a71a051c4e4458101056a035401e884f00fa225c4d882db054e11d2255c03d10f60ad423880d50ec20a1c0228cd70e7e0144668845d08a211844eb8dbb001a223c0e287130956179c13b86030ce6150c2df8ce103d51c4e238803d10f60ad4143804519ae1cfc028846108ba03544eb888f08a200340e285e7114e07b22f3c471007a21ec15a8287008a335c39f805108ba03544eb888f19a21d8416487b688e30b441a6871305321e8c23885e7069a223401e887b0fee220c29785811b9222b449f892d09d211343068a1a8fef0d34446884f10361f42238c47111151c4e3d187130bcd1e0e31d866b0cda1e0c4f5827704ea092c48447838026092448482788e271c4c3e0803d10f611642268bcf032a220c3c18a0f11151e0e1a68a0111191c4e3d187130bce00f422c887a8e271e8c3898783007a21ec1a6888d109e206c33d8d2911151e0e447834d13ea2232389c7a30bce11c444587130f06201415a803d10f610a41688761053604ec11f87f702ea11345e78a31111e370457047838e261e8c2f3803d10f611c4445834d111a1d841e58783100b00f443d844d179e21340e28db28e271e8c2f382b5007a21ec238888b069a22341688713089a191c5e78c371b811c4e01e887b056a10a438987f7869a22343b08783908a3792389c1750e25179e05a886488e30d346cc888c869b0d34432803d10f602d423187a2845b08b460f434d807a116c43d42b59bce21943c1803d1b9621ea0f0c57d100a13a203fc627056900f669d8783093200f4446807f1106078443280b50f46065422b846b0f822f3c149857b04ae027c6eb81c5185e07b20f0c07f110600f4446846908ca1e8c6ef8bf50fee05442f3888b1a761e0c24c809f109e206c3da8811137207dc6df81d910e21204250407f8bce222c01e888d00fe114c2328bcf0aee300441b84690f4634ec3c189b502a220b203fc03d111a219405a87a308ae11ac5e78577099201fc41b853109d101fe01e888d10ca179c44580b50f46115c2358bcf1a762d4c1db89b500fe0be40d6407f868e28b403f8c24807b371c2f3888b007a28043e0403d8c8234ec3c185e7111612645fa87f7013e37ac1cb803d0f46240c23881510b22373c4da8836807b0e5c0e985e709321d841438045185e348466881a9191a01ec0888237007a19c453d8dcd03660f341a681e09bd72fd469d87830932027c3fb81d30ec237ac1438c2f1a42334467081ee9bd7179c4458d99909e206c69487a282bb0a1c022815c97eb34ec5fa4b538bce2d4c4454d3b9a76223406a8d9904b130361478c0c9b3302cc43285e7111602c43d188bf0c961f742a785631b321f026f4cbb70d4533ce2158cf29bcf02cc3c14db997c236e26f1cbb70e2d37760d082509b9f10ac0814d99808a0a343b08aab08ce115439f8bcf00a2366264dc453153123b630a88411935179e2f3888d11da1fdc5fa8d3b816202cc6e787a28bcf34ec2f387a29b8f22fc3ee482d84ae1fda2f3c8ed0fee1d844fa8647117e192c4478ddd0fba153c33e8283105a179a6dec42b164534ee47687f701622fd612b878291db36f44478bf510ca23b46f188ed0cea2fd44328b390b92213c40d88d1054a0a743ee8ad70f8202b44b848ed9672213c4468bbb11da1e8c4dc815111a22b3e0568b83025923b65dd87dd17ea219459c884f103623b43c188d5159e0a9410a80ab12e21f04617828708aa371a476cbbb0fba2fd44328b391a7626c44768195110523b6427881b0a5e21744b880950e7e132c4764d3b8f82379c617c7c1050e1d84028804d00ae34ec4228c2e9bcf0a1c3b0845519a208fc6e3c1ef0b0e15d45e74bf596721724427881b016a1e8c057842f1baa0a6c15287dd12e21f040228287192e1cfc6e3888d0c8e2e0c30e89ff17ea192a6e3c0511342371a358c6b10e6d37964fa888e9bc711a43d14a358c3e190a483c627120d179e17288590b7617ac2f7866f08f20ebc2f38a35094937861e2842719d5377e3198631179d3776310861b0fba0b0c4474ddb8c2a19aa6ecc0b313ad375e3ee87f7109e206c6eac29d1ba72ce42174dbf8fee088c10d884f103602d4432841f07c2234459c81d9053a220c3ee8c9d02060cd46df4bbb909e0456310829d134e0b5c128825f022a07d40428bbb19ed374608a842e9b9f11a44324dcd81ee34ea6e5c45d01621e8a6e4c6190c0a22fc3ee8c4715b619126ddc63f0c7a2f3a5a9c46910ca172444c850d1b762d4c05a87a31b76371e2358457179d36ee28f851b109e206c4468b770c8e2e046dd4dc583221a5c16a82db0f32046435c4dc38ae215fc0064925924a2bb26e0c88f013e186c22d888c9b7f107c30a83e11b6e12241fd873f0492286a5c4cb7b01ae2e226dec81b109e352263dc519065231ea6ddc61f0d2a)) (q (ReplayFast.packedGroup 6 0x1d3c3aa801100b20424488817b1a82271c5748153054a2e22084c02302020af404184990e9e1d540598a390ea632c41948519023610bc1528ccd1a060d1202cc02302020af416880830e9e1d540088007001e0b5c16d82a5054e01643a380b314721d4c194851913fa093c5d184ff0e621a8c11185ae80b305ec12c4023857a0b44096808300e601c403480230e9e1d540088007004a003c39e8d49016a02c439c89110e8a18ec21480e7027a0b5c14d81090dfa0dfc02c84b10c0609fc0e2845b05310166034800706fe0dcc02c82bd001e004439e80b10e8a008c012808300e601c405a89110852039c09e82db042a1d543a78d490e72152c2a185b503d212da1bfc083000e003c008873d00d201cc03880b51222113422c837e8dfb113431d892b0962116413a854b06fd1bc611a82e482f710a40bd44338776175215ec74d0022001c00784330e9a001c007801101060af4039807100d2008c01280b5016224443a28429123d04b6378812d0e991bc60088007001e24343a78755053a045e2178253022e0b5a096c011001e001c09684338e8e02cc12b8744825b020c003800f0022243409682bd88ba1cf20bdc023004a2522096c083004600440038025001e02c43a2842901ce04f40bb89ad0e850426038800f132d020e008800f000e04b43a380b50106095c0088007001e1e4c08487650e9e1d543a1817b054a0a9c15e86471706192c30e838916fe24141698bb8857b0044003800f057905ee0088007001e05ec3c942bd825a27fc3a3417b8022003c00387430e9e1d546e9410982f60044003800f02121cf20e8c10704e904260088007001e1e4c3a1812d0e8e1d3c3aa81090e9202bc59c842f054a25c2084c083013e0044003800f0f260a4c317807300e201a422b846b06fe15ec0e888ab134207140848c1304ea18342a686630ca10746008800f000e1d0c3a787551ba904b6096817b84ae020a096c011000e003c3c9817b0106107c3ad8743113e10ac3a983ef01aa1d3c3aa812d0eca10bc15281d105b626e40ac86b90d461b1437680b70002025c6718255065206820e8c02700461d3c3aa82150dee06cc11183b9010214343b183450a521f02096c0830022003c003874302f6107c3ad8793113e1d540088007001e11a439e815111a226e444d829d015a04b2041c0111a82001c00786fd010600446a08007001e11a4389408383a20044041875b07c2001c00787930eca00a40088007004a003c25089f508f21ce430a841883a300446a080d70022001c00787931a82094c12a81ff028a0554055817f14d1020e0088007001e1e4c6a0817b07fa10cc0e88431017e1bc4202808301ba055424080bf138e0af412a4083802235044e38011000e003c3c98d41017e05ec1fe843308621bc4202848104aa0ce43aa81ff11ce055404146f18022001c007879303a20ce405f89c704aa1bc424086ff02aa0374041c083094d1cfe28d85d48dff07fc3aa86b70d520af401880dc857b1d540ff86bd0dfe0044003800f02ae052c15e873d08d21f72378c9c7017e09540ff83dd0022001c007879306721024378819d0e4e29a43a78b0d17291c9e0aa8ba08de307fc19c832d0e221bc4255c17f0341074605f847f1b4210142fb8255163a13dc2ce87610a562f8a0bdc01102f635040388029004a07443ad8411095600a40088007004a003c47e86fd81661d1a0e8c01102f63504003800f0f2601cc0388069017e1edc48881d102ae23cc06e84a1094e11ec0418253054a1c9c3b284690e7d0746034807300e21edc488801102f6350405f8007001e1e4c4e3825503fe1d7c3fb803d033a02c439e84690eca22fc0e883dd0dfa0494402c14509411bf63a782bd0d3a1bf20e8c0bf04aa06744e381ff080a12040e847f78022001c007879302f635043af873900d201cc03887b7122200a40138c770fee0dfc05884670e791fde0088007001e02c422a873c8ebf271c05f825503fe1d3c23f8da1057623cc24e840502aa17dc1ed8b1d0b3a13dc3b083b5153a2f8c2d0833b07be1d8c290875e8fbb22fc3b247c1865200f23dbc01102f602cc6a0473f8022001c007871381621cf22f3c55b0b9d0cf633e866c82f7008c01280e70022003c003817b0e8e1e4c01480230e9e1d54012813d015e128425380b508f20ebc39e841102d61d6c3a1809f07aa28b423d82f907060d443a982ff136a0cf419d875f0ec614bc4f888ad007a1d244e784f916d222ba25bc76313561d220bdc023004a039c0388069096e095c0bd44b780460094073813d0022001c00787930e9e1d540b5874305b60b5c234876517721bda255c6150882125a238c5fd069b1a0c49042b59bb21d1a0e8c74f02bb0af437e80ab0d39031e00b81d0806b00d40d9403d856a20b41a6888d007a2eec3ee403d856a035401e887b08e2031c447845d13ad031e063803d10f611c43b0863b02ba220c29784b7095601ac165892d1aa512de01e887b0ae215fc2288bce895719ec1188a73158a17aa0aec34d111a031c31d8471032a1f0414385e70472057445c8c34818f222c25587c1174e0b441a6803d10f60ad406a888d08e2040444584ab0f822f5c3db8899143212dc22e89d7111e18ec063894e896f0ad41a6888d109e206c19b8cf310ca042e0578db8818f11c4063803d10f611442308bce818f) (ReplayFast.packedGroup 6 0x1044096414d883a1402053c0a710fe05343bf84690ebb02c43cf414d829a1d724aec63100d2131c2a649598aee30024a7c4110d06090c2b984c70bd524be15c85a913ba094223bcc3f12ce068405d8abc829b029c43f814d125e11da4a1c19510f124be41282d1013e194c4a78879125e250a102c5b50a6610ac02085eb040a08c42ff860111ba153469781cb1135253e2e48ac9110215f4297846518d6262c2da8c01151d24be11c892f171631aa497c4690f3e08e42c285c905a224bc563862f08a631ac2328a310b6a17ac29983cf00da01ac4a78495059a19ba4a7c8c51bb524be168809f104b02c43bf414d814e21fc412814d125e1ef24a4c2a1027e0b5a497c87d08d21e7c6958c6b125e1f643cc80ad0d662e2c46f8229046e29e4089807a925f096c447414d90fa087c16d84771026211c0a6821f015a3712412c87d1026211c234879f015a1e6441287bd043e064416d869d197d20962bd8c6a88ef11a43cf40a790c211dc43f80a712e602d43cf8825145624ba49dc07108220812497c7bd10c202d43cf87f3032a21e449d892f0a0d24ee235845717fe1324463482590c202d43cf887f104a21e449d8943832a1ef249dc87f0af6163c66d48258aee2092497c92f10f9081633586690bd6320409d8845040a0b32067c0cf025704dc09582e4926f1f4c13c4477954e11da412c46b19b51bd605a80af0dea29fc13240a79602029c3aec2570fe51b661248824814f218443f80b319421dfc44088a315921d74258893710f201643b387bd0db2147c41983ab112e0a6c49d8611014e35a405a8c4f0f3d24ee3a7850707260c542bb8d69116a2ffa36cc21f0166204c44b82db015e046405a81910a0e27842a786d91982175a49bc8610eba21fc6508881016a06543cf846b126e223c3de804504961e4c22b800d190a1d7a49bc87f194206543de80b50f3e220425888a3111e193422b875f1ab91d7643f8861126e21e40ca87bd0eba223e4098847111d1d7643f80b50eba1e7a49bc86119422b24497c92f0f7a087c16d8897023221840598515108e02d46cf85650aaa1e7c057881308d6115c5ff8191035a230417c8b06925f21844098847016a1e7c3ae888f9ad2045a3aec28908d6115c3ae418f8492071c0c7488d911a24bc44741338026070402281328b27074c2c9492f911a22641be888f124f2b4c0ca8a9892430f84217861091db09241258018913311942298ad4911f224c5ee8890911b1fe43ef888f111a2262003c00711d9247e0038d969223001c5ea490d800e3232481c00715c91a9e00386a691ef001c51943ab800e0eaa403c007100d1d46003875090b3001c42c4231800e08c240ec007103922d60038a0a9093001c42442f1800e0bc217bc00705ed0de600383789137001c493437b800e0dea17ac00705e908ae003822a86df001c1b7408f800e023a422c0071089210600388409003001c400423f800e08fa123c007048d1fb600387ec8fa7001c3e9407b800e01ea446c679111908be003822e91331fe4161863b114e22644ac82750c06226c33648998ff20b0c31d88990cde19b4455c5c3096122663fc82c31132229c44dc449072e2b5244cc2c3114e24ac1cb8a1115a9223e3fc87df050a223645c88909117095c3c24883800e0a1c1cb805101e621240f7487b89062ae42504871883a103a432c00706f6318215ac00705a215a43ac8653013e0dec43882b4875b299c05581950c8e192c30f83ac8ad3001c432877305ee1c0417382f10156191c325861d0c3e153c276873b0ad20eb2387c0070e1e02cc3a3837b00de31aa438c49918d5219632080b30e8e001c1bd80b118c1213e29983c9173920de2dd82c50cdd13c62788c5c8b8713c42e1403d990600f20f9c1f3007920b62788da69037300c01e47f79b2600f23f3c9430079145e27885168fbb13c450147c1927600f23dbc98900791de65fc803c8ecf34b401e4765978e00f23b1ccb700790fd61fa803c87570eac01e476191ee00f23afca6b00791d6e45a803c8eaf298401e4755968a00f23a9cc7700791d464c6803c8e9f24dc01e474d93a200f23a4c7e700791d163bc803c8e271d5c01e46ff92ba00f237ecc2300791426284803c8dbb2d0c01e44d589aa00f230bcbab0079184e531803c8b8f26bc01e45c195b200f22decbb1007916e64db803c8b6f2e9401e45b393e200f2295caa9007914a657a803c826304c401e4527948e00f2292c9f70079148e532803c8a4328dc01e450b93b600f2283c99f007914164c8803c8a07267401e4501925e00f20d3c1a7007906960d2803c86630cc401e44ff8b7200f2267c5c1007913362de803c898f16cc01e44b7899e00f2258c613007910be30b803c882314a401e437f8a4a00f219bc52b00790cd6291803c857b149c01e427f89e21d420d4c4f1035105ee285803c825b141401e411b8a0600f2084c5070079020e280803c80e713c444c40718b6e00f2034c4cd00790166263803c805313c419b402789e2171a012c4f10669008e290803c80230b0c31d8dda801f090c36e40078106008c67c82bd0e9e1d540038d490ecd001e29a80830052009c0088007004a003c63b803d00d201643ad8b21091a1d1c20880b308461d1202cc029004e31dc01e86530a6a0162034c6530c2a1d6c02cc023057a020c039807100d2))) (q (q (ReplayFast.packedGroup 6 0x1e4e3c9845b107e118c05a87968e03005c00a800d0e011d4628d85ce8a1710bc198810883c3078428f8afb002615bc57b854f0a1620fc283884b0ab6116c42b450b87420e7c19f82f905fe148c42541e195f6004c19c856f10a610440f0885b00e219ec45d87510666142c0968605034e16dc03d47518cf61d44475879f0eed0786429856f15f6004c0db841107420e7c0f0884b0a3a0cfc17f845b107d1dfe28e89228ebf02fc204472b8bf21d722b7c7930efe12f4425856f10a61d7c3bf87d110b613142fc880300be0e8c1d0839f004a20ac28c8a4d10861854590883f016602bc68983448adf1dfc25e84c50bea0e941cf85150fb21fac2ea85cf043e0d8c1ad81970dc61cac323856e8fb3095c3bb80b3016220fc22e87968fa31dfc2fa8ab68eff1dfc42585110eb91dfe3bf88530a2a1d723bfc75d0a3220ac3c9875f8efe1d7c3bb479f816620fa3c9cafb00251dfe297842d020601041e2835700521dfc42d879304ae1faa3c9cdd9107d1dfe1e2867b12d21fb4605475f816620fc1888de1084e00a41f083fa8ebb0e841d284f88e1f1e441be83730f5e34e40228ccb0aea30d417345cd82ae2b0416d88d50c96191c25384db075a187c1c285cd1af615b22d5cbd910cd0d2e2bd875e855b03dc61041818762129a04fcc410af6306a03bc23914a630d42ba8bd080df027c037876f144e0d2c3fd80b108d21e3a037c18100ee01bc155c0b10f5101de009818102ae0d2c3bf8895104601dc15688d505b607dc3ae407786961dfc0c088950026055c03b87e10f8a02cc4348aab008a1c3c22a8793001a23cc25384a110ea0f84155883b083a2d2a155c53500ee1f8441189b515460db415585ab0a320b542fa89308f2702cc23388688eff060405988e100df004c03781808ebb055c16d821d15822e6a0c0c34b013e1e1c3c48d3f0302178e23487688303027c00987710eee1e240c089868697027c514834b1a321e221a5c013145223541a582a9104d0d2e0098a2902ae2b0416d88d503ee178c1a5821d17350d2e2f1834b002628a40ab8ac105b623540fb8bb91165178e0098b3914510d2e0098a2902ae2b0416d8bfb11a90c666f1856c845727d43d44229896219b2109c28104560792053c237045201ea003cbb3000d004e053879f00261fcc12b8824814f004c44087d9014e0d2c02287f3051a08d413d886115561e4c02881e5038a35fa105c25104be06640da821281cb160429781e7041617aa009c34b014e19043ae877f111e004c07285e3050e250c01b805106323344690823700f5178e053801310fa211c4098d290f3d039643080e50a9e204c053801310fa02bc4238b7717062e0438b8bb710f21b34383875d0c8e17d4460817f018a28b417c83051b16148a072c64b014d004e1a58239111e1d743bf82d1013e178c29788ad0b02004c3e8886101ca0c5405a879f008a037c3c940e581ca0d2a3e8c34b1b9e03963ee861681bf0a1c5368845192d004e1a585e30a5e22b4168875d0efe027c44788471026004c6c1831510c2045c05a829b0f3e01141438c970f25004e06f834b0bc6160429788ad0472223c41980e50026185c13f81a903ce07a40368287101903961a585e301be14bc45682f90b020b443ae877f013e08e444788471026045c15282a701ca09fc03885b30bda0c9c64f40e58696079c0f48287003e1e7c4068793015a01f40be8a7681bf0d2c2f1852f0b0224b445682f905a21d743bf809f0472223c3f381b3005600dc02080e501be00943e884151b6e279c17a47d19066146466f886c8bc7211c40985e30536045a2f1c75d0efe21e405382d1013e0d2c11c888f108e204c4c687d10f3e01141438c970f2600dc0288c350366334469085e300f62434414498d8eba1dfc43c80a7111e0b4404f86530b92204c0cc81ab131a1ef40d380a70c820b443bf809f0696211c409819304aa1f4404b879f0d860a1c48683ef192e32543c9498d8a2212f40c9825104aa13ec53382a5012e321c2d749438696011455587928ebb1d7443c80a7108e204c1d6475d8eba02cc430834b11021f64022828715561e4c0288d7f03db07142bc81ec910322fc05347bd896e06943fb46d98b3a05ea1afc53113450d2e3de834b131a250c36c835f13222184297877f016228346bf879e86bf2644430852f09a61724053881301aa2204436802919e620cc28c83290322338c5f0869713c21cc4355870319560be418484eb06be12ec4fa84f9132f080c2d748818a5e029c1f0841f0206009450689f5110218541fd8a1717cd264605388471026042a36cc98d12861ef405386d91102186c322854f0b711b6602c852f014e211c40985b30216218445f898f0a0a1f6450684eb0db20ccc5788be69287250c3de498d814e1ef4500887c9317132c17b434b814e1ef4423881304a6280443e834b198e1fca3eec51910650d2e053825304a2262c0ca8879033a066405c88471026090c29781b304ae1dfc4e380bb1a7a21b4352807d069622044ba854f0ab213bc21b801d00860c345068bfe869719f430a8841131a1854003807b0c0e18dc62c849306961f724c6c5bb19222c7c2dd8c3b17fd262e4c58a01014d262e0cc80a710fa262c4fa88809317250c3f3c02300b21f9a4c4c4b100e219aa4b9c3311b6d2596038866890ff086c15282d88a03) (ReplayFast.packedGroup 6 0x22544fbc0af1706191c4ff864b0c3a0e24085831893e302d44e1487d854a0b521c5c35707160d520a1cbb702862d742b742a38546189c43e49e7846217ba4eec519065213e24edc7d51016276614e811693a32804434417182e201ea294c5770a51273e23088148ab3139c1c585e88843156432541b7884206da4e6c7d304ed083e27485eb041e27b24d7c48b11750b7e45d85b70929018e12382df00c5078622789ae836f0f1424681b70fb2078400949b78a66090c20649af88be20524d6c07d10b123ee23c88fb0919268e6ed8494933f03ac076885a85430a8459b497d847225f24cec8bf0fa926560dd86f30dda33da4c8c48d081d26361b8837d0b2122ae31d866d04ee22ac3374987847e17ba4b9c16702f201ea4b8c5831a19259633a8bac92c314cc2f54943878a0d5a036c3cb0025009e013806d079d248e2c385751029075614e89a705ae02140ea48338a6620ca482c615091a19b247bc03f036523ce11885f081372edc26c809b0bf523ae30d8a9e91cf18f431f881491c3112424b48cb941a314a460c459089a2f4245dc4b112c922ce30a8c6c8f3f1e7c2298014908f10bc1f0884691631c1c2f344818652101c20483dd09021a742b748af8b3a020a02fc05f1af90c6602f8318822f017c08b43ad80be0eb2085c05f0215223e02f8d289103017c567411580be045243ec05f1ba121e602f8de890e3017c6aa486d80be2ac21f6c05f07d9218602f8ccc83ab017c0ea455980be156242dc05f1181216602f8d3c8f6b017c3da414380be050a42bc05f15dd076602f81d890a7017c4b8484b80be2ed2421c05f116520fe02f88ae9057017c596482980be31ca0adc05f02b51e4e02f8cbe88eb017c23a477f80be22c214fc05f053d1aee02f86ba8eef017c5d7475d80be2de23aac05f16a91d4602f8b7a8e8b017c5bf46f780be1bda395c05f164d1c7e02f89948e3b017c58c471780be2b32380c05f120915b602f856c86d7017c1b5469580be1a5236fc05f0e3d1b0602f871c8d7b017c36046b980be1af235bc05f0d71019e02f80668d47017c35b45e780be1c5a2b7c05f0d45148602f86de898f017c5cb43ab80be273a1d2c05f13990e8e02f88e68743233431986310c6a181426983a1002a005c0068a8305e213ac2768a9717a60dfa1d0c6050b120e44276439f979629043cd42b5952a005400b800d05690d8e298872886c301343e9435b916e1db210cc5a7043217520f0c16700f5017e2b7805e836f0f1c0bc801280bf017c42584c700be212c1d1883f07420e7c0db877f105506de0db8afb078906de3c9835b105606dc0f0879310ae14843aa82310a9e16dc30c864486b7017c42583a3105220fa032c421081d018e247866e80bf210c19a836306c20d6c032806300be0e946a8842f0662140c0d28afb0842216442d8131091a103c1f383e905ea1d1438043a5874635ac41f41e18f262bec0f0867f036d07861b1805f00ca0d6c1b0806315f6179c42983a515e6078441583a3107e1e4c34580b30eee35ac6a8856f0755179e3c9867b036d131e1d2885287472bec1d1885910b619ec43643a58f26215c1d2839f0ab61d421d1c3a310e2212c3c985e70a1a218428e851110a620ac1e2872b098e17c4118848f036d1cae39583a28bcf210c2f38853074621c442583c510b2216c247875d046214822f3c79310ae21c42f3884a90e321b41d18843062214b44c1872b8882116438043a3874620ac436845910b2216c2268701161612c430a872a87470e8c4368459062214b44c1844d0e010e8e1d1884b0a221d7625e875c87471e4c43683a308b2210c15e83c500261134380840d098e023c33781b69087078441543a387460e8420d842910861d7c3bb486d90a621861b1836106b60194031805f03c215bc415886115ee146c2828af290c30784415856f0f26215c1b1836106b60194031805f0a9e156c579833500b225820dbc1b710b5179e1d2839f0bcd21663c981b6908f0cc443848378c2a12345854833878a17ca395c8430a320e8c3958a4c90530e841cf877e904b12dc0d2850a90270d5c1aa838b0019200e246866890030b4413d47f3823234d23f6c37119b1166e0e9859a8fd701ac47b47dd884a25ca3ecc67d106d1a4629788ac8d13116c4ec406f8d0601ba24cc4990d111a3624c868c886b126421a4431893210c2239c49908e511be24c846e88db1264236468f89321a3a25cc4990d210f3e24c83ce87a312641e843cd89320f3224bc499092d125624c8494802712e4009417582ea004a0bcc1790025058e0b1801282cb0594009416782ce004a228c4510025113e2278012889b1134009417782ee004a20dc41b0025108e211801288431084009442d885a004a259c4b300250f2e1e58012895f12bc00943c7878e004a1e2c3c5002512a62548012891f123c009448b8916004a246c48d00250f061e0801288b31164009446188c2004a22fc45f002519ee33d801288bb1174009416d82da004a0b8c1710025118e2318012895b12b400946878d0e004a25ac4b5002510a6214801288b7116c00946818d02004a33bc677002519fe33f801282e705cc00946858d0a004a213c4270025004640081730cfa216441b863b1766180c141816f126e16ec0088d568fa30e5c465406f8cea1a04037479f8aee25823cbc5890a55)) (q (ReplayFast.packedGroup 6 0x21ce020842d128517366c589c5098a1a4a290c441092908a6114889111f6219c22d84058452224447d8867080a148405689b9103e064434e8b390f25101623487a484532a5c32386210fbe10141148838880b187453d88fb10ce207c6e785cd0f0908a630d88930bee186444087a505a2190453d84b911f6219c40f888b02ae1e1455387c303222a7436182d5012e0a6c4768873080a338c23c8329045123b620f83e10c2a32741fd845511da286a553caeb0e2a330a54ec1db0c95222e30d88930c3e29ec47d8867103e0b6c16b8181053607dc445882b0f85220653d81510c8e0b6c468862111020494250499188360f8430a8990952f22140ca8520951f0e241c2833e94f723ec433845908ba113456a85350f4a207c290864b032202b42b58b8310b505960ba816500f5298e1f282f491f7207c47d88910216148247dca5f11f629145648521015e207c393c1910d3a2ce43c982d505b605643934a5f81660fbc4eb88a291f7207c47d80b50f4a297c0578a6305161f7c53cc2a103221a743c9829e94c702d43d2865108ae249a52fc7c30526115c54c8650948b0fbc6ec429583a60a5247dc463016a1e9244cc175078e004a3c9c21d042e15ba290c81f0f26148443380b50f4a1f0c40f889913ee224244cc0451a1211ac22b8ccb0031148640f85210f2727643ef45218a421f0c40f811714e60a6c44588928a431484269881f0f4a02b4349879302fe2d5c44947938f4a14843e1879311220e9c46f86b311311e4e40f852109a61a4c05887850c96373c41c854f0a0e00940c1817f1b1621cc30a88fb18cd14863e1881f110a27643ef8793112229cc08b889305361484433888b0f4a2546531864a911701141438c9700320144233845515aa07140f2827501e6029a290c19314ce2e0c05785208f27207c4ec87df0f86222c3c987a49117207c4ec87df11161f0c05a811710ce0aa456489b9042a2e2c44c488b8f86222c3d280b515ae219a445c7c30f270114234886701661e144eb88930e2a006422b805108d6268456a4727854a15ba38ac63b050e2cd442282c9059605a4522465583ea210a2f2c19904a916b653881b286831a743c9430787961f4a181c6871871040e2d68769017e09540bf825305761e4415c83b516661d44059879b03321e3c18180dd005600b43ca842702061e840ca878b046a116c0d987a70a660d02181c3b50b5a1da405f825304aa0aec15c80b316661e440bf8c5f0e1202ac34b86eb03420c0c3a8879b05361e3c4b3878d027a036c04383071992109c08187a1032a1e2c140845b0de21e9c343834197321e92183c4090682195c3ca8b51084e14342888b230f410c0e1818409080e195c2fc8b5113ba1444183430386520c0c1c489750d121e9a2d6c79104ae29cc3c744ab81f609d223fc3dd018210121baca7706e90ed603384ab076a0aa44fa840384ae1fea1bac15b0941019e4fa84ab076a0ae415d847f0f0e02fc52f80b10e4e0954202840900ce17dc39a8b1d080613dc07483750a6a16b2279c70d0bcd100e23f80bf0e4e102415c82bb153a100c27984f70ca90cee5ad8a2d067612722dccb5b14ee2a72255c3b505520acc2f2888b0ca612ac3e485b90ff2104453c87f9032a29ac3d645b98f920a243d681950b7112ae23f83b505360aa415984ab1116095c3b7876d0e2a1e12445c5e5076a0ae415d847f14ee222a2dcc7f90fea25442dc4715850a1a0c121871505c929de53b84a0928b0164274488b88fe0ff46698375153a349c4f28b490b422a3424e44ab88fe02fc1da82550bca0ae415d872700ce1bbc25547cd86fe1fd22f2c47f0bca02fc202840904aa17dc27b8b1c8daf1a0c42846558caa0952201c47f0bf22514201465598d219522f2c6d70bca0f5432983b505660aa423f896f197a093c4a286550a1a14443e68d1b14f2222c341825710a21e0253cca650ff221443fa49458bea13d458e45e5876a11fc2f246d7876a0acc154847f0dae17962f28515049e33d236bc6d70f9b1f343b646d78dae25143f787f9141e112a36bc6530dae251612b877b0f0a1a0c65a857319511b5e3fa8a650fde2b5c36b43b588fe0ff46698253128a197c06185f70c4a188c1288403040213dc1da849c94ef021c24e4a738552045a536cbf708b529ae0378d06946f28dc0378d00934b0f04190491f849624dc07c807a91070c0442d4807838a0a042bc84c903da079c276823b10190d863e982e4842701141b0837306fa0714665873900a2084a1b0c2811106247c4d2839717a2201c1b08110934b0a0447287d3046a2692441c0f717a2011407a88830e71269602289a503de079c02881c50e7233945e8409f919a027c3284a6980de29a4466865105261f1c53480e3032a22242648d4a94d315cc0714a6580de1a3a523c641112a209c0ca87c7148e298e2b385570ab62e0c0568318948f22540c98a63107a274c523889294c7147432285f50c3a187c27080ad0eed291e44a81d3148d298605a886a948f2e0c3e38827016a21ac0568d831112064c53385218a42192a51cc531125128de6808a338d1e116a518c45d10d528ae22e87a894532e0c2104537865212f417f8cb113fa271427c851312da0cfc09182010a6e172c6184a278a660f141ac4a198a3a0bfc4d94a0b904e27da501c0af17c127c62e4882713e2) (ReplayFast.packedGroup 6 0x443c580b10ed6006c489420593ea07ce3e281cb80361eb4234878b0162256a0c3c14f02821dfa023c55b0a36266200dc01b0f8a072c0238b4f15b21ee40c387bf0f5e191c325861f0ace1d1422e41cb95ca006c3e28ad90f72061c16981cb0112129c22e41cb80361f1402387bf13a62b9415282a71085061e3c5801b0f8a011c3df87af12a1049e22e878a808f006c3e28af7024e011c269801b0f8a1ebc0c387b308ba116432389f50f162a1c30e861f0f8e223c32587c30ada19ec41b87bb066608142d941878622049c0238459150e260400d88b90f89049e00d87c50f5e2ce43258647024e14e430f87c3098e15843a241278b92049c3d9801b0f8a2b643dc804709a62bcc3d587af0c9627d4323854f0a721f1c30c861f0ada0e040c08a8708e6055c2da84c90a9a1dac0e58187063a0fdc399824b059e07cc3dd82058a322ae20c3c52f1305049e00d87c515b21ee402384d30f5e0c4409387c30a5a260c54383811706191c325861d0ad9049e00d87c515b21ee418880470f5e223c3c58467150e132456d864a808f006c3e28ad90f7222e40938047086e134c00d87c50f5e061c3d984550c8e192c3c5861d02a206042b64187808e1f0c2968b74824f006c3e28ad9089a1ee208ec8991089011e00d87c50f5e223c3c5845515ed006e2dc801b14f6011c05a84570f15041629e853a8037011c09385b90a9e047402e80b30f7e146c4bd801b0a2627e417f83b704362c441a385cf0b621ac4017401b824e16e42a7811d0f7e146c4bd80470f5e041425f801b0ba2081429e85a3162a21e200dc7bf008e1ebc0c98c49023a086c08287b30b72006c1c981270a9e1efc28d897b008e295438586b7113e1eec1958b410e9904162dc801b0702049c2a7811d0f7e146c4bd80470f5e041410d86d3030e2ce435b41878dbe12841eb843b015e312c2fd81870d69041609385b90a9e04743df851b12f6011c02e87af0ba2081416c86b70d7a04143888737103616c216cc2a51a0908160a382a705b104161008b3918961af4372401b823a1efc2e485b90b2a011c093854f00ba1f1c3d78a870a6a150c2a2801b020a1eec3a98199040a1ecc19b8612840b146c4bd89f918ca086c35a41059a8628b41ea851b12f60c0408282a5043634142e8410596fa349a00dc535024e16e42a7811d0a3625ec02387af0a2623b425e84e105f20c0400d87bb113e2df42b7847f176d006e3d9811d11da049c2dc854f12f60ff400d84fd06561c4435e82a704a1006e023811d00ba1f1c30a85b90a8615240938af30f5608142e48a550c6a06645928041016a1e2c16787330042012442283d104ea19cc082801a8ea71efc28d8753064e0cc43d98cfd1811049e09380468b73011c2dc8126903712f412a84fd0656030435a46a380fa088c0ac83bd108a35922dcc047016a1e2c3518339023a01743e38af30f5618d422b846b10222a1c51f8069099a206c59c80b304a20a9435c86cf0b71206e0cc881a8b7312c40578251018a0a6c2dc8479154528fe0238b39016a1e2c08e8811015e2bcc3d58d330d4618d43d788ed0d6e28fc14d8b35189205f40ce87330d6a345c3df4a3f84a2067462548ed833e0a9412846b584aa094409088788d47011c08e805d0f8e2bcc3d586350f66081435a87bf0ca219dc607878b08d6115c54389b5028e2fdc1db86a28dcb1cdc0ce85b08d47147c05987990d4606b435482f90dc91b4e16981168d6b011c08e851f05fe26cc08e80470f5e0bfc05783f307ae2edc436411d808e2bcc3d5811d040b02d4699412788c628fa08ec7c3008e0fbc05989d70f8e19d457987ab0c6a194402380b50f16115c54c40478f720814023806f0f8503c605e811d0906049a023c7b90f5e045c1028ab115e60aa415382a50f8e19dc0a882db015a088c35b889d0d6a1b4c02388ed01e12ac6234878a840b1ebc234878b040a2ac455e845b040a11a43c58151136a1ecc229846518022a1a55ec20508d21e2c3d7845314f62ac63df87b58f6a34ac3cc82a703b1081610287c7055211a43c588d108b508163e184690f161ebc558845b08a62af410287b31372045c0fb82a717ee210a102caf30f5611a43c5863505a202c4102876a9563193c5584afb863a1cca57bcad90f712bd61e2801292ab255458b856f012e05fc34e4af3853a2b92551c4cd0ce5238616187aa89ef04d447043df840214741ef8aa3068e0cfc01684f711c522be28f8c0882630be419f8329026113961db85cf03f20d145d4802f0d521a8c0618cce82630dfc09844e38a9e139427188af0b9d2bbe258808295d7138458884bd0b612b963d781168b8f19ec03884110cde171c246833295c322c41824ad9816602bc3d7864713ee27fc3258b830bea18745c082f90a9e156c42d85e70f7e05fc38386cd09de0c140628d8b06fd2b5630e861f0bcd0fc61f885fa958b174456285ce959f10442f84acd8d0e20ca0e5c1cb17ce2a1c2bf84ec959323ac2d28aad024a2b1e2e885cf03ee2b16044877e958319e41428d5e957b11945434ab986522a3a55bc06f17592a9e31d8aa6956318bc3e1867519361942412c33710492aa62658a38954f19ec4c44a9780d2368a53dc57719fd1fae20e802487930f243f549438a622dd247dc0690a9921ce299887291db2cec250488b864e343a440c6df1721))))) (q (q (q (q (ReplayFast.packedGroup 6 0x422ccc1d30b31014602880108383070400842938526004211ac2350021073e0e981ce839b074c0e641e983d200420f5c1eb0021015e02b801080ab0154008404f809e00422c6c58d0021163e2c7801083cf079c00841ef83de004214bc1d3052d15d62ba80108b0f161c00845858b0a00422c5c58b00210a261448010846f08dc00842398472004211dc23b00210a361468010850f0a1c008429983a60a6237ac6151005189631287850dea02c43d247bf8ad62f8456a47b9853626b43e946f58c4a1e1437a80b310cd1bd637a881f0c4a1e142d4846911221efc168828304b6223455587b88f7f0044210cb830322317c21047b9808a36a400c46f588d21f7c45f88908c4b095c2d4c2290ff1081615982048a27215c092888088fb244c008443f874232920dec1bd00210e06100820304a107960f28010807310bc3ee833100820cdc412803911350d761eb847d0c4a0d7432c85a9087e21ec3dc83f3126629dc2b78705013235d434e434d8c462bfa187c62f0cf2376c3ce846910bd0aee1f0841b0c2a1234209428f8ed202fc3ce4261924a00420dcc30f16c9068e25e85a50a1e228434d832b05761c4438686fb10da173c2e883bd044903b64d186530a2603ac3b886270566065400880ed07de28fc1f086830f0a146c0d18775076e2a7c4838ab30cb62a4423c85a104a6094405c8419064e0cfc17e86df0d421bac6a241a39346194c28983e10566189c20e89ee81db065400889a301da1e1415986270cb6168415b8ab3120e1dec32985130ee2094c05c81a307a6243c37a41a3920e11e41598627153e27bc37f843481db0a3c1a680eb94aa004431a876d14ae1da4317878905662a141c086190ee209843df81a301da03ac0dc885a94af11ac5424a558c5e1e240e986350eda1dc403f423d8b1e0a3c11e8c628db330fc32d81990db128fe6068ca8934b34643b74541951a36742a042a18aca150214fc53311ed088640882a1053e086c2b741f3844207ca4d1c4630ed2116c4cac0b50ef515fe01185598afe15624c4c67b091a22ea309c2bd0c2526065fe8ca88b031604008497b916a1842478c8f100210976157825103f609724bcc21f082e26e43b441f98bae07e42e7492d9706191c32589ff0c3a0e245704837878a20da255c52f12590b0616084aa92d70c2419f4281847a0a04172496388a223824b0c63118551a9e608860f07ca0f8c1cb86a692b708ec04982e303dd24ee00b800d002a0bca48dc4b705ed245e3be80b310bd244e1d0891692070ca43f848e191c2117c6ac48e195c6118c5404541951a173a261c4c30a81231e28f89f891630b5410e86bd145122b619485f50bee295c6c548999362158c10f851f111e0b6c41fc9f91a6d20de0b2801290372e0c41f47cd97061f1e4d88d4f105517e62fc8a4c8f8b30f451a47c38c3616a432d81f70ba91efe159896a8f7718ec42286728f7330cc53b86b68f6722b400847af8c760b0c33544818652305c52880bf033a067c24047ad847a00423d5c28100211e2e64480108ed70b2413b411d823a19b21efc65104cb0a3c008417182e21e9c31089930f41072e14781ca82e31e840b887a904ae1da433c862f032a00441328185981a01e20b8c18502061e741598aa50e5a167412b876904a20664284817104cb02cc3cd417187c205c20c2c2b30206189c1ef8bd312ce094448382b715661cb40ca847d0b42246c132818513290f7e081879d0566189c3c88a9f01e2259c12889070e5a02ec0cc859d0b4214243ca83df05fe0bf4350475590c6221c23487a08ea70ba445883088e6700b41a2808701b90f6e1ed85fb08762932389c1251b191c2e1f78dd90a6d1b9620d88ee8da71dec20d877c8d97197c16d8b39043a1ada21cc43909391ad621d849c8d3711f45a6465f828e056435b45e38bc61dea1ecc3f307b20f5c42d45b984062fba2dbc9a30cdd168e2db84b100e2104449d822f0bd505c620d890282c7058c0b8453b878a2692098c64f0b4616e4234853b03a60a243e4844b09921fa422d87e509da13a417c83f90a1a04c46c883b700fe0cfc24e87fd064e11e45ac465d8d960312098c50d0fd21fc419983b50ffa04c46c845b98c9e24fa2d1c64f1802112a2cacba9005d14ee29d878e8a8b31fc1e7453b889613243f4845b002213a428684d30fca06443e688c70ff202b41db89b50d3a08640a0814f0add04c61db81308a7308844bc45138f12019e033877c8577169419587110e1a144c4af85d101120ecc35e82bb0ea9144e2aa8565165e2d342f343f7876a217a1b4c2570ef50b3e0ca8862840b189c4b382610346197415b809d14fd047e1b481b90c52098c12f811f0d3507ce1dd85d683970654008401b8a2a16941c382531516197a008c0110f72006c4b140f1828a0aec0784135889204d424a41278b9224644b0401183e6049c00887c30c96153c2ad89430f7d004610287c7003600443d64127840a1f1c0e587c5024e0b3c3e1864700361eb433e86190c4223844c442cf840a1f1c09384b103961f1445f86470c961eac30c854f0ab61efc02c893f0c2213b4389824b15f5049e00d87ad04ae0fbc16781cb0f8a1ecc325855b0ac21ebc5bb86470c3e179c38383090ed602c409385190156011c4e580d91af20952167c01b0f5a08143e387c303961f14008c8bf0f56) (ReplayFast.packedGroup 6 0x23941f781951bb21ea401a804b80de16142d14035841e00f40ca88e507de37643d4834b096218d43c887a50a3603bc3ce889f023a19dc35180350332030201ac20f01661da401e819511ca0fbc6ec87a906961e94077825d0f2a00d454080fb0b1e047425886fd0512015414d88450cc6094c11b804b009e1d2405c81eb0e7a182c13880a880ab083c0598769007a065447283ef1bb21ea41a5825d0f2a00d454080fb051218d413c820f016600f43b4819511ca0fbc6ec87a9069600d4540825d0f2a010419b86fd00aa1cf407c80a70365015602a8a4a81f700f447286fd04961cf41cc8a4a806b00f410787a50a3618d41f78dd90f522394258811d0cee1a8c0598769032a09743ca8041066e0d2c077879d113e1bf414487910182066410d832716b611e41558673099e00d413a8279116a06cc51681df05f2008201ac0fb103a029c01a807a85570aac01e421b896204240968663043503061288255054a030443c421b86e20d2c25886fd051218d43068720823b083c0598769007a065412e87950082239419b83ef1bb21ea41a587a501de1e7428d84b10c6a1e4408e86a304362a04508829b108a094411b88d88557211411b81b28437227c28d838d072202bc1a9832716b621e416c821b16c621fa08ec8e5096200f431a842d023a11e42458b5b15020c9c1c5425d807a23941f78dd90f520d2c3d280ef1a861e72077c8e507de37643d484b1016600f43b482d10c6a19043c880ef0f2a02bc57282ff0a3602cc35183b715860d1a077c33700821094198848907162a0201ec03d11ca03bc3d082ab052a1d9a077c03d03961e3447287910f1e02bc0c98bb7000a1b543778061853a09440d0806104ba07ec077862b04bd0b36314894c807b00f4107c78f07de095c1cf403d8f1a23941f7879114be37643d4820f0f4a00f43288677053a0b3201ec64d11ca297c1f78dd90f52083c3d284b10c821e44620803d0cd219b4266829b1502113c166c25104a61e644aa403d91ca0fbc6ec87a909620b44220846f11c21234247875700d200f4166420f8cea22ec3288c4108823532025c2370096288c10781ee91cb2924155878f07de37643d48a410f4e239433a8a2b16721e4414e82a50f1a02bc42988c894930aac3c78791022d2396155878f0f221e944ec878d05561e3c5158b390a2a1e64408856f0d9a29043d380b307de1e44057811710a62edc34e829b05121e84262819d1492031427e88e5199129ee11c883294570aac3c78a2b0f42065452087a707de37643d486770f2229ec3c58ae793b21e3253dca410f4e163c2bd844f150128ae155878f14821e9c1f78dd90f5219dc0578a4914be113c4708a0f035a1e9417c8897145a0a6c5154a4989a61e443498a53033a26ec3c64a418c9602cc3c889f7015e191c2ad85610aa617d430f892d15aa216c366817f1b160312440c123110128ae482879c91cb193436b48d584ae1da236bc5310fa2345c23788b5149113c629786d68557095c520420f8b1e2a020a4c8d51112083c0a4814b0f52055c3fe82ab112a209c059886b084229ec27848d58556225441383ac8bdb2edc50d4149841e05242f687fc829302cc0a48a2b10d517b6155889505a209ec573886a841f0aac44a80b10f5202ac10787fd104e2bec109c213117e1f8a278c52f04861a4414685810c2e0c5c50788e503ce0f3c27885ec841f2bdc1558895015602cc435882705a20b6c46a83ad0d1a0854444852f09b629ec3488a8b0b020c5c107808d079d136e5f084da855729a41554afb8c961efe3df864695ef2b9c059886a95e713fc0d3876092ff0f044bf4ae7816228aa572c44f11c1286e3238c2915a927b64f685ec9203311c125890101fa286a514c82914512b861e1846c95b71e1c56cc0b310d115a60df807a844f144425e82d505ae24c4042822689a3005c2b443ed8f2a1e7425e8511115a0fb20e1c4d10386153256bcb1715cd2af62bd844a8ad3005400685690eb12ae62bd8ce6887f18c45584011887e004211ec23d002128fe51f801085030a04008495b92b600420c2c1850021084e1098010930f261c00849239246004238ac7150021201e403801092fb25f4008409f813e004251bca37002129ae53580109193341c00841d383a623220f6c1ed00210d2e1a5801080ef01dc008413382660042156c2ad002116ae0e985aa814f029c00840df81be0042072c0e500211bf637e801095633034008422d845a0042238c47100211d6e3ad80108de31bc40084aab98fa00423c1c1d30f052a960e98d94951b366c0084a8b98e20042543cd2100212a166b9801094ff2b5c0084a0994120042348c691002129ee6c1801094af304c0084a55986a0042529cd01002128f668580108ecf1d9c0084a2397160042359c6b30021166e2cd801093d7342400849e9999600424d0cbbf002124e649c80108c2f185c0084045808a00424bbcc1d002124d65118010924b074c4bb491397820042487ca53002106260e9818891cb2394008481990320042404c80900212136426801090932124008488d93d2004243dca3d0021215e0e989ea847f08fc0084803934200423efc9350021013602680108097012c00841bf837e00420efc1df002107760ee8010838b071400841c3838600422cbc1d30b2d078e0f180108af715ec00845798af2)) (q (ReplayFast.packedGroup 6 0x694107c7a90c362b220d2c0ef0302020407e863b058624143ce820f034a1e52107c0350f360c44213820f07f5060632587910f7e03f405588d4823b03bc04080fd006a1e6c3c889f50f52047417c83110f2a009428c89910f3a332419f88bf0c96191c1c2878d19c62b545f087aa823b03f408e87ab02a50476325854f0ac628743d240ef8456020407e803d023a054c060c67f01de18ec26a80c0823b047431d8152823b020407e867f09aa020407e803d0c820474060878d116e153c283411d81fa19fc02c80350f360a5c161837f0a0e2a9c3ab84eb062e165a040c0350f36134c07e811d04ba1e540a98807047616042c68a8107c618fc0c08081007a1d3c02c831d12f5060612e8795023a08ec2c087a50a3e153c1db85cf0b3a231c01a80fd02a6201c2c68a81146a134c16882c319321e74199818106fe01645774181876e173c0fc859f073a2dac5d487530efe290c0c0423b823a03f40a987ab046a09743ca8641006a1e6c269823b0a0e07bc0f381bd04c2170c040863b058603e439e839908e6110460a867281031e941db8519006a1e443d4861b12be1f1455685a50f862bf42a985d51536179c04087070612272a130c23503de1a44297880d11e213a4045867d13d908ee3d58aed0382092462389cd0476079a12ec0350f3622e44a1420f806a1e6c30583e307ca098439e8c930b1a15e4540411d8456192c08e879d0c2a191c2b187a501fa19f42a786190c421e34161866d08f2097424e411d8c960ff408e83330f2a158c10787a484bb0ebc007420f81fa040c3d4867d0b66069663d88d4823b00d43cd87910842373c3b440fd81fa1e840ca811c82a722fc3c6411d81fa1e840d284bd0a221e3c3c8811d14ce054c5c18c290d821bec325855b044e16e44148745094e022437b4153823a192c08e8b8301fa1e843c78a67034a1e442a7855b0ace1e9436089f50c8e1bec3d48619044e19ec0c9829b120a29ec1f6411d8f4e1e3c3c8811d041e1e9208ec0350f361e9c3c787910b9227643c6859b04ba0aac344830b0ed21e9c08e8339034a1e3c47682d905ee054c6b3430b806a1e6c3c7879113b21e342cd85c904ba0aac344811d167a34bc18584530d662a0217bc78f0f3a227c3b4828f02ae0e8c06e42d98f4e04740d280fd0f4214443c7879113b21e3431a88ed006a1e6c30a841d0d4631841fd8b3911f20c4c2b7873d012a2eda08ec1a50f1e00d43cd8795004a0edc16c879d0c2a04743b4893d18cd0b663ca81a501fa1e84288878f11da00d43cd84bd113e33241ed839d16820bf45368b08855700d4519879a83bf204438040fd83be1e3c01a879b09a606943c880fd0f4a16042978691095613a418e860b09960bdc4ec80950f1a1a4c480819d145d03f60ef878f09a6069401a879111da27643c680fd0512045c3d382a716ee191c325861f0ac2131c56a870105b61b1c37181530547065c05bc001016d03f63c7879113b21e342e481df046e29cc08b87a9053622e40ef863b126a08dc32080350f36069407c873d19260c7449f85ff0c1a0fec41684b9096903e6125827704f206f407e80f900f621340538299809e07ba11bc0350f361e9c2c588df0d663182101c881080d077e0ef87a5006a1e6c10182370532283c63042998f1e06943c88a751706191c32585f50ad6076c36f82d505b616e432f423784061e3c01a879b034a1e4428c87951b9e1da4055815705ae136c16d4203806a077c3d2879b08b211345078a8083bf00d43cd8a010f4e116c3c7821f034a14540ef82030ba9077e3c78979006a1e6c1db81de84071e3c4088979040615542b28897043e0b6c08c81a50a2a169c2e5865f16121c1426980350f36373c3ca896b04371ad421c84f50bf5080e0d2878f043e145401a8a010f4e1e6c22d897913f2077e6e78794834b1e3c01a879b0f2206940ef8191032a1e84283837f00b214142a7898f0f2a1cf404a869d0436087c44b851f05b6175c2e88119010e080c2b7421b83be06940ca87a100b200d43cd837f131e1cf428387a515a2232c3d38299117e24943c6404b8c5e012a0efc21b03be1e9a10dc7670f421e3c3c882370f4a276410d878c84bb00d455c878a846f1e44107ca6b15cd077e3c7879103be045c3d082a50326083c50d421b8326274c3d38289006a1e6c3c881170f320a9c15487b1102215bc107c6ed176e068463241df834a00d43cd805906fe141c3b38a09131e26842a787a71502298c4ba8645116e1ea430c878d096225ea0d2c78f034a1e343c889d8834b1e3c0ef820f0f5212c43d281a5006a1e6c37e821b07c21d9450087a6843712c401a879b032a1e8428283330db9083e3d2879105461e3462886fc83bf1e3c3de87a90f2229ca08ec157136903ee1f0814c81830b0c31d867f12e619b4060887a81df0b0c33f878281530cdc02088250fba226a01ac0350f4e08ac32980a9041d03062478848815300d43d380a90f2202bc5c18b771702179c5db836b0e6a1b8c08588e50f32065c2d8817f04a20a9c3ae870105b6021c2ea851f125902a601a87a70f2227da02ac3c1130d00f6258842f0f52040c3ce4035807a23941f78791041e00d43d087671bb202bc3d481910962141c34e86970a9e2b442c48577112e087c5408799054e0b6c2b7865f180a01f4245859d0f7500d6107803d0c6a) (ReplayFast.packedGroup 6 0x20f42e48077112a009c10781b71111083e523800708ba31bc43541cb8b9206de50581a590d6283c460419b816a05c622b800681831094054c42f015101de01389c308b62982013c027112a01dc44480c10c4a29a400380b510d6283c62140c1818221ac0b88027112a095c3fe821f031b26e40bcc469000d05c6060886b00ee2224013889508d2001c12b87fd146e2752060c027112a01dc44480b5000e05c412b80c082e302bc4138171137d05ce0578171967205363cc885281c7064456f83d880ef009c44a807710d6228c0a6800704ae2994071415d976e054e59c856e829b01dc530409f816a001a03bc027112a065412b87fd14ca11a404f800705122752013c827004e04a44358077137d04a6325855b13ed01de0948027148e001c41388bf0c8e040c3f181170c321894143804505362cd439c845500ed04a641387cc804f19044138889170604a431289f70a5e21ac6de82570ffa1a343e38a0f0a5e185c11c858113422a2c01385ea825326fc081cb8310221e6459c8b7717022c1207ec64b0ac2154c5c186df125a1e6432f89b481c7065414986510af6038a072c45d000d0306149847d14ca118a03cc463000d00f60b98006806b1e1c4e38874800f03f446a80070f4a03f403c81710f1a00d43cd879101820a6c16181290f52040c3dc879d007a0f8420d89ef0c36116c3d340c1836e03040724129800e1e940db80fd00f205c43c687a10a360b4401a879b0f220a6c16187d30f5201f408180f1069a2a443dc825104a61e7405c80bb07c205343ca83b701361574380819b10b5039600387a501fa01e40b8878d0f5609d40e287a1006a1e6c4e98c608183001c3d280fd00f205c43c687a1006a1e6c060860f049609b412482730e7a039422d8195046a079c0f2898d003e03fc1fd8129096a0b92072c0790f42065400387a501fa01e40b8878d04e609b411a81e703ca0e6c2238a81144611ca060c0070f4a03f403c81710f1a1e8401a879b018217f40ca87ab04ee071463080070f4a01e44e987a08183035447a80790f4203940ca80070f4a03f403c81710f1a00d43cd87ab01821ea4081879d07c2106c20984491212116442640c1800e03f433f882d0181039600387a501fa01e40b8878d0f4203943d4863b1582274c3d3411d870217440fa81f704a1039606a88f5000e1e9407e807902e21e343d0851b05a200d43cd8653020603c427b879d07c210642098327083a143c3ca83b7032a305c04d855b0f4e18d41fa409b925e1dfc2eb405f82f201b2003c0790f4203f400387a7039603f43d38683006a1e6c02f86510ae6318202fc7a7006a1e6c3188c60800f08ac03c87a10f22026c12d80790f42017c03885110b3a001c3ce84bd09f606644e08cc90b7603f432982d10f22067c0ce824304ae1da44e3829f00f6044c0ae405f80f21e843c8805f01371e3407280818c42191404d8a1a80bf017c1b8808101fa19f403c87a1058618ec33785b7025e0654140405f8102001c07e867d00f21e8402f878d17e20b0c3d7866f0c0604d413c81950f55017e07288b701ca188404080070f3a03f433e80790f421e442b38557023a2a0431b82df097a17ec1ee8bb700bd047603c87a101ca155c2b386210f2210dc04d85e681cb00d43cd87a718c218bc07e867d00f21e840ca8ab0800f039407e82430c2a19f40d289fb023a06343328491000e2a040a9878d036e1eac2c38298836f01e40ca87a082a701e43d0819502a5069614d8252831b03f433e8b0b00f21e8419e862f0c7618e43d3878d1502363c0a940e58c2a00d43cd83e101fa19f405c80e5031a19bc20984190fd601c20c6c0fd0cfa185405c80e513f6090c01a879b0922124c54081a5031a01c42088c3a834b14cc20e8911077e25a41ac803f00f5063603c87a1097a144407e867d0c2a02e40728493006a1e6c3c8802511fa107c3b4811d0b3a16ec27d807b00fa093c42c415381fa08f445f87a6823b18541fe80fd006a0c3c3d781530f4d039607e82430c2a19f401a879b0536210403e82510332039424886670302063401288fd083e04743b4418d81fa090c2088c3b0b7a2a020c0c5331b4904761288199006a1e6c3c8841d0816216428040e58c2a0f842098419083a00943fb86051175020607e80350f36020414d82530172095c15d828e810303f401a879b04ae020423c848b091a1e74147840901ca33242e340e58cfa109c1e289b6810303f433e80790f4200d43cd87d90cde25cc2ce8071138202043ce8cc9084e2bd2040c991036e009203cc0350f3602043d380e500f103be17c8aa109c5039604087a7006a1e6c07289590f29039601a879b01021e9c0728577141e1e9407780fd08b604742a581ad0a0e0be42d2839d0f521e7447f830f07c222cc0c68aa4823b02043d383a10aee1324072854d0b3a04743ca80ef141e1e9208ec0810f4e00d44ac879a81df00d43cd845b0a3e0edc6ce85ce81cb00d43cd80810f4e03f463084c912261ea400886830f4a1a14132858b05a208d411b8aab0a0e25640f7878d0b4a14543ca880d056e2acc1db807d0efe1752040c0fd010204740c080ef0f4a1a1c3d6858101ca0982077c15301fa060411a811d010203bc2a781e7037a25cc115867f10f503be07785150302020407e82d1034a19fc10741a581de14540c080fd05a2))) (q (q (ReplayFast.packedGroup 6 0x1cc143824b0492012417386090c06183400c877301a603f612b874281a704a407e89f680330b9c1788a851556095c00c873b0e86146c35180af0f320572039c24b04920124173837b06f218240858773051601cc00c806f18b61942039c2490092092c173825702e61d0a024c25701c605ac03980d3021e115c145846b001a012406a816d17fa281a0b6c28b04921824301860d020201bc53287f902da2a8c3398515140e215c2df827506be03cc3f4807b046e0edc4da807d0e2608640ad40e388c6034e0398049021e038c22e82570ff6034c4fa8026829b2f0c3fd41138202258a071c16b00e6095c3f287fb02161fba039c04902d6043c304860301aa038c22e811308a21184006814d13ae009c0b68aa30cda19cc33d859d00e50536071845108c200340b58049021e1824301810101aa0534013816d154619b4339867b0b3a08a410f851505b6225c2ea81190f32340a0a6ca0f039101ce039855f0451044e23180e3841a11a406a8113021e083422b828b08d6003429a804902d61824301860d02da074455186730cea16742a18405043e145465c85d10baa15941db821f112e0b6c08c814d01c6345c417420d85a201240b5810f0c12180c1068213004e05b43368673097217842ed860d032a13a443188870477205c08542139bb23352106c2d10092043c0698027076a0aa4106841f13e5083666e802681a71154304860302da19b433984b90b6a119c00640498c1e034c22e8d2f021e08ec0b68049041a0b440b584790882119c00685350426230c0ca849d110e205c1d8881a8427183c304860d193a0c7420f84ed026a15c425c8c1881a705ac02480d3059e084c0ca88868427042c0ca881681a705ac024820d0476043c0b6824b0c06099c11489d11402208c0b98a0108f2040406a848d091e122c069887512de26ac061879908ea01f401b821300f6039c00684ad163d099e11d810f0c1a099c304860d04d60444220827304d909ae304860d04d61104136cdc304da0c5418d8d7719d909b630684ec84cf007c29784ea847701241068479004e0aa44f18823022d072662882288093083430480d50516115c235800d009215cc23486510cea044e4eb80268093083406a8049004e11a44eb4049821e189422b828b08d60034304860d02da074433081c90092044432682730a990126231820d02d6115c235800d003e01240d6807b022611a40a6c19510c6205c057814c83930a2c087816d08ae11ac00681d10cc2182430681c90c9a1532106c2570419014e088844100a611b2106c47902d6183c3f2820d0ff6042c3f781950fea327457d841f08fe1fc2106c463021e115c145846b001a11e4304820d0fd208dc24b84f714ca04ec13a85490ca108de145865302da07444998aba83a318240e8420d82d618341af8a0683a3229c328416d908a099c1378be882d70a1c028810f022209cc6688169814e0792087c90d047605a40b6816b021e06543fa881702bf1f34443410f82d605a409e823703a2057c01b890d0c062bcc118852f036609fc106810e84c321a412ec80b0f9908de3f287fb046e1724297885d13ee1fba11bca050ff5084e0298cb282d305a465141d1935618920b4c90d03a2084c0b486030c1a069c0d7c411023505a60b48213121a0724304860d03a2153430181a70ec209720b4c90d0392182430681d10a9a15ec2bb821302d205ac30180d5034e046c23481af046e009a0d7c845035e149a109c90d039205a41098027108a043a12ec59304770a1c0288a86842724340e486090c1a07442a6816b01aa084c11d854f13ae25d43fd423b8aee15ec11bc9d7140d084e1be815f02da194c24b890d0392182430681d10a9a183c3018d2f004a319c234854f076a25d443a41d1921a0724108810f821e074209fc13f054e0b6c5c18d4f1095083e1f0841d182106e61a7835703722f3209fc9b105ae04fc45841cb935e009a054c425008214cc2e0842f066202a42448812836f213c03d41a588be113c56e8be50ca104de38987f316bd028e0b680068143028413e8275026e028a0bbc03705e505260588006810f0a340034027804e1e24059886b010e009c3c4810381620392043c0270f12052444988270162001c04388950842040c10987fc810f009c3c480b310d601de0588178804f021c03b8177036e222431280270396001c05a81a48397009c312845d13e221aa0dbc077112a009c0db820f107906de0138077112a291c003816d008210b40db86250a66065411c85ac836f01dc04381778b92095c345408780ee22540db8625010e274c444408780ee22540db8625004e134c0438177006e072c43589bf104e223c07241cb904e200408580b5015e1ff4003869313b2045c0be817f0fc60a6c39c8255050e02e467d40878c4a134c03b8895004e209c2168429084620f443588770a3e200408580af0ffa1a4c44f8b7717062e043cc817f06d61d7438085cd0e6a0b6c0438b1282ef06dc312817709a601dc44a802701aa209c0e580e704ae02e43fe825304aa223c153817f000e226434980af1461072e41e84d300ee22546e781cb10d508ae18a874c8397209c496417780ee2254013882702da05dc003888f0ff906de0138077112a06dc0b68007148e072c44441b7804e06dc0208533085a0f140098441081a08c409c80e6836f) (ReplayFast.packedGroup 6 0x22600e86470c3a2be45c1864b13fe0e24360808916720a943a2882917721af2044c6471706192c4ff861d05d20e2416b82d50dbe011e12881f50cbd0076405801d13b21f5200ec01d012e011c04480df0c4a145447681d303be0a2c2358417112e2ce4408877b053615bc00c8c2d0d5a205401784c90aee06b427482f90a62272c41741df808a27ac22b846b13d21d1a0e9c01d012e23b4405886902af2e045bb8b831672077a06fc089008e351c01381570b0208e4022828701be29543a3415781122adc434825d003902264058097003a001c02389b911a22ce410a82a5073e02b408a80890a2a14643128843105e1604348807d0082203448a813f84fe07a208acbe10f25022600e8007015a234414d89b91016025c0a88d47004e18ec02384d30d2613140ce84fb0b3a02244348a6b0b160a2431286d7136a20ba044c29b003a05440238d47004e202c44786f70c961894044854f094612ac51d401d822a21a44ed8097008e351c013880b027e0074312888f022e001c14d8287008a325c3a3805103da099a00ec52f0cf6160411c869114f608b44bf8321001600740d481b2827f0454434880b022e055c09f80e383220a9407141579a8e009c08a8869012e202c50086250cf6074c3bd89db0c76045c0c8829b0d86241442f802919c621cc67841159a8e009c4ed804710160b4433b805f14a618942d5879905b6064434480e3815a0d02052c287000d025e0ab80a5012e2052052c04701c60cd450480e3008e14a4071804700b20d7c19a8d47004e12c426687790e8e149443481d304c204543bd8165085a1f54020824b152e02940734157808e038c19a8d47004e1e5c295830d0b1a0e3c0e9877b00820d64130842c812f351c01384b1008e038c02c835f012e276c45a84430c21050e2a7894481c720bc1688d47004e011c04b8143043a189428f805909620dfc0718333010616740ab85ab1b6a17420abc26b008d038e6a38027008e0dfc02c814302ae1dec04b821d0c4a202c0f0886913a222fc44787d5147a29f400380e315e1078633b845f089e078440a421d8b6626241994157808e351c01381570c4a1d8c0e9861682af20bc0238d47004e12c428f8157105e011c1dd821d04d71d9c28388b910d10876405879915d206443a84143905e351c01384b1008e050c31283b70a3e055e3a780ef0a0d050e0238d47004e202c3f386170332050c10e876310d21bdc12841439a8e009c40589b9134e001c3ea896510d226c451482da812f351c013863b008e0e844ce8868808f218c0ca8046809706f43b5404790c6011c3bd880b0096144425e80970286189411c89d90faa055c02282870e8e00dc0288a5516ce00820abc80b13b21f54003895114d621a20a1c863008e1dec0258097097a144440589d90f6a1f540038287008a1d1c01b805119a200845b38280812f025c0ab8624812f351c013880b13b21f5431d8715000e254443481170b0a0a2414d80f88097011c3bd8863012e02540ab804b0c49025e023877b10c6351c01381430c4a08e420887bd00961d1c01b81b3012e17920a1c0470ef6218c0a1880b13b21f543da86fd000e1d1c1438051006e3344010828107260c7a025cd47004e202c02585ed10d1055e6a38027101627643da826b0fa9050e0a186251a8e009c40589d90f6a1f5400386fd0e2a0a1c3a38051150e3344525890d02d2044407b881882870ce46a3802710160b4402580a910d2217c5c18a67143630a40c9885b0e1a0cb4671404790c6351c013804710d2050c33a88c913b5050e43481430293118c0a441438c4a055c16b8157054e21fc40580ab0285011e02388628533071447d42978cf6009a14ac44d084e0c441e2852d19d6260c22c893a851f188455a4047875a0ba4023881f01aa29740ca8ab50162188400387cb04720a1c387890f08aa1342146c48d004d0a060538a54807310ac01c426f84ae1e02136c5450bd109ae38a800684d32b4c613889084cf11444e74237876a21d2089c113000d08a602f883a84271154003420d8c02182c31386d883c318dc26686f483bb06f44b986f083a313145f541c989fe17aa0b6c28506c105ae05f885e821f10442f9405f821e017c013845b013e1fbc4eb80b10d1105763fa8dd910c5043e231800704ae02c44d140fd85220522069c641089e238405a81e080c7005c006801509a20bcc439405f80be1904227845f11c2116c05a881480bf16d4069805f0966018a02fc5b50d02034c33780fd00be210207ec5b50d0218bc2b9845b01a619bc32886690bfe1534134809f13b61fba069c5b501a5018e31786810ae617bc334866f0ca217fc031854d04d20774231829481a715cc340848f0952279a04fc463013d01ce3c380498ee2042a00cc2490496012400c845d0e8e01cc01380d31bb21d0a069c24b0492012400c80d308ba20043a3407380320124125824900e6034e231877280e70924024824b003211743a3865305ce0bc4306810101aa01cc4008743015e1e645c18b8116ee1b0428988710da2064c0bf873b018a1d3c2758cb106c501ce124824b0092006422e874705ce27da00cc24b04920124178860f0c1a040400c8747167a219439480fd05ce0bc45fb8b830c8e192c30e854f09da1cec61481170dee1d1200cc24b049201241738019004e095c53987428033)) (q (ReplayFast.packedGroup 6 0x1a0c32780d104660722068c05f01160344229838908ca03341328285020207340f4823c820303442298465129e005a068c08b01a2017c15e80cd052210bc1988101084a2f2a080ca17142a0402068c0cd02560a42066c08b019a0cc41b782cf00be03440b8412d86fa01d40e782c0819b0dbc0668171085e0b3c095c05f01a30ed466240cf896e062a066c0cf06de1a0c2208443059e022c6d582bd00be069c066841901a201ec4a082570861034634186330ca216141be818902e236ac02f82c104ae06ac2188357075e129c0a5878101da1db2066c243019a0344095807a81a301ac12b80d0819b090c1b88a17084a0332067c36f0d0618cc22084430ca20dc4167808b1b560af402f812d09fe177c2ee81b904ae10c437f80cd819e00240668325036d0dbe1d1836f01161a0c4b0839f00290e8e045868312c20e7c00b436f81161a0c1b78961001a0e7e1df8583021d0dbe045868305ea0dec48d82f305e20dbc1cf842f0c2613fc4278243018201ec0678419027604bc172439f847a017a167c08b00be1a0c2298465059e19442b9823d071303ec1c48846859f1a0c045846508a6017c3188015001a005c1da82430e8203ec01c80ce847b0ed4603408b8d06022c16788c904ca10fc11e8453167e005c00a800d05ce01fa167c1950ec6022c1f786410eaa1d8c137c0b104dd022e3b1808b073e16140cd82ce873f022c319876302e20e7c05a82ce873f1a0c1ef438d865e32aa045c94f0115043e208871881171a0c3b1808b102a218c4b88195021d022e3b1808b073e322a045c05f0d060e7c05a82910822090c0ca85850fbe07bc04583ce821f1eb41c6810e873f02d41a0439b857a36921aac0710a010d3e23c80b90dfd0cd61ce87f0807f0d541a7803f07a1070605281c1026603dc13e43238646200a09cc0fb108e04e4229833487332af43284393832a0a4a1c8c415071304e419a437386820dca1c2c0f514ad0e0e01f83c7009a024a104c26704fa09e4104827f059601ec05388f686e705c454a436384622e7a1b0c575130d0d66208808286a70aac18541118b3a01c425e89dc8203040423740ff820203fa003c111000d0a4e1498006869b1184003434b88a2001a0b0c161000d01360268006821b0434003405180a2001a0b7c16f000d0a2e145800685070a0c00342918522001a02bc057000d0d1e2338006868311ac00340f781ee001a083c107000d03ce079800681eb03d4003433d8ca61a3a19dc65309310cd63298496863f194c2e240278ce6009a18dc669004d0c3e3368026861719ac01342f78cde009a177c48f004d0bb633f802685bf133401342c98592009a165c2cb004d0b1e1638026858b0b1401342d98922009a161c493004d0aee2678026855b0b0c01342ab8b76009a151c5b5004d01c60388026853f19f401342998cea009a143c679004d0a06258802684e318e4013426b8c6e009a134c615004d099e31d8026823f0d9c08f426195f20f6212ec2b913bd091628f89ca847f01642bf422d885a20da113c63f07d5088631e8298830309140c04133849204ca10ec2431599081e11c8a8a83fb134c13441fb84ca11c20fac581095507a62b9895c83c307ec67b41df84ca329a00ecdd90039074e00e87ee83071fec02f862481a7116c328857b01a50276310829d0306094c04e8956830726ec4cd8d7882e717542e883b70ac620ea0a1c1430c95058e0fe8a8882a7358c11086c70dc60a8a06fc79902a5025e0b18006811328ec01340618916009a029c677004d012e0e281e4808b02b442d403386e61fb2000c01d000200cc2508147015e127453b80b3008a0944152865f0ade1c143668bb7018a0cec5168383060901160bf8c490cbe0a946b8403395f2007200cc01d0112208c00c80af0e4d006600c85c90112208c00e80b500661f840578060806700740598787016a00cc0034019803a022416886251a4a025c41180b30f0e02d400380190fc2088405781d28033009c25c8019128e0a1c02287150306012c3b9890d00a200dc0298cd1004203dc140839308d9025e41181728003007405a8007011202cc168847901be00043c388230fc2025c3128d250972009c4a381730307006414380450e2a22ac025877305962434028811104e205a204bc0df0fc200740598787016a001c04b80339bb201141438019004e251c38a804b00661dca04bc823003a02bc3898853022a21f2000c01d0306022400080970c4a2be400e8713102231243cc86b6812f00740c1800101be02d4003871303be0944152809683bf297c0c1847900de22ec05a80070e26067c04bc1e103be0bbc04b80af10a5025e52f809683c3060c32982ed07ae0f542438c490e45077e38985fb0876060c3298a5f016a001c057809710a61b2c1b386be830729140134001803a297c05a800703220a4c0008a850c49000600e817f04a20a6c12a87130306064c0c8800114be037c05a8007016620443cc86b9040e194c1ea847b0bf61c6c29a853d1ada1d9c3ed8a2100320ab42358c8a81bf007405780df04422be40e9c1d30d39037e00e8dd9004e02bc05a862501be208c53c806180c21a4c0e9c17f137501864118193176e001436a86f90dde0a74113806081bf02bc05a800714be025c57c8a78812f0a4c5424033921a0144668811100f608fc07b8ae10065) (ReplayFast.packedGroup 6 0x1ec083c1bd020e09d210ac18d110e09ec431415d81ca0854168815d042e0f040528267126a02941a5834d02d3322c42681c501e71cec13a805101e605a21e0c7db031a221c40b809d03a9085e14d8817022d085610a80e510c508560c6827b110d063610a84050fea0f04000881702f2063410b8402822b045c15380ad0229100e0568b3910a506361e084050fea063400043c180f210143fa821500be221410f881701c70b6c0718116863f358c3d18116842b10143fa831f0782085446987da842b10143fa83c10002119418f815105b608542298a2319150f0620180b5063f10143fa831f02f2000218fc2930c8210143fa823d119a014c1e041c184920702084c331085e0cdc0848083034e150c18f4405880a218c12b80770f01101612b894a8807116c43143f5855a0c2a1f6c2ad061d0fae17284af0bdd0f9613382f704ee0c3c2e1828087bf099c17b830b04d204d21eec93701e601ea1ecc0710be230ec1e5835887af05bc03d43c98a860c6c18582c70a410f0e14d830e877f099c16583be85f7099c16482fa87831944620857b02e2322a1dcc5c916720ee416a82d7010a0ec21dcc8170b9227dc1dc815917720b6a1dfc0a501e609e21ddcd87004d0ee659c82a50d6e1b843628d630dee065c4dc80b68763094432a82d4875b27d411e4359850201c40d5812b06b10aa621182ef1a21012e0258d630f0d012e28884bd0b720ce40128195047a208c06a804b0a6e271419482a7049e067420383dd176e1b0c2b789b9077232ea025c23d10ea09a414e82a70032107c6338db708f20b0c1d180a702a20294154877300a2012c63043a385b62d7c674884285530a6c14e82a904ce24d21cfc2ef045d0e5e146830e853b0a743f0439583aa221a1b8c059050225142cb82df04d60dbe041820306650d66038829f06150d0e41d8343181e1fea1a1c0b105810bee0de827685cf28e42648c60858b20ec443853100b20b9c2858875058a373c020886905f610b412b87fb00ba02d414080a306850c961938d0f01cd0b16162883a85cf221c41d82c5064a069c6e782e702ca29c2192c2c51b9e0b9c21642cf864a0b3a1abc3e906be0bd2192c51f1076146c4438dcf10d21454115887500820c9421682570ff6017414080b5014629c41a1c0e711161b72115c22b01810c9628f883b0a36221c16782fb9b9e0b9e0008402859f145428f883b0a36221c162c7870a0a2b6207acc4d049603d413c41df815a064434e83770add00b6443823d005a1fec0ca82351076208c06c886908061e1c05881df00fe1f8407283b510ea1074594820103ca0714074420183be013402887d3126a1dcc12580f5126d00b611e87fb005a036605982c0805b00b416783fd1046221c43482c50f0e02ac0c986a50e220cbc34b80b101ca305c07887170ea209441298a910402036432d83430c461dda167c02d058a1e1c443882310ea02ac4e380bf03260ae412a80051b610b1611e8402805b08f43fd802d0583095c3c3402d910e064c434882301562edc34f8697005a21d44e38329017e1ccc38b402d816200b438b80e502aa0ee4253402d87fa12f442c802d02062a445f982fd0d7508f668f801d08b61a6400e423388ca1e2c229857b0569038602f80e1039a17240fe8887032a25da0e6cbdd011d03861a5844d011e153c02f80b512ea21a2047c297011e0aac0e480e1088208b41a5844d179504ee059878681c3023c2ef85430bb207241e28297072e0734206408f852e0e5c04782030c0e09c41358014811f072414b854f00be023c2208445089a072c01482330276074c51682f905820f14216801301c20d42119c02910e6245a09dc18b0391023e119823d0a8e0a5c09d81c9078a0a5c2f8854f005221cc02f83c5052e0d8c17782f7011e004c21382c18c962b6a11ec533039108ce0e4839700c5073621684d0802b005449d828d04d2103c20c842316620bda0e4c1cd00be172445c81c883d3095c5e541c9839207f20e6c39703d208f443181cd0a860b0464541cd872e08f40a581e910c620d402f854f0466205c14b854f040621bc51682fb039a32c4194847919c60bdc14d8251033a1a7456a8642847b0a5c1cb823d0a1a1b6c038812b027508f602f854f03d208cc11e87ff105e0b140858574858b07a411e8397105e2cac160c0b5069508f602f854f03d208cc2a78cef047a0bfc17e81950326248c21b834b0c921874022423d8a9e2662119c83b110e28644344203851a09a418d41e9889a0a5c1cb854f03d215d44bb8c8b1276003400b80151656073c17387410a3a192430c85f50bee187430f84e1040601c409d41e980be153c0f4864b110d07a602f83970b3214d42a38543117207a2101c32905fa080c52641e9852e017c2e48823107604ec01284bd039e21d44e2832913ba05fc10085af0e62338c34e41cf851a09a437241cd852e04ea0e4c44d069602d443441b985020c2a0dbc0b3134906ae16382c500f5062e29983c50d0e242a09dc41105020c6c18584a9027623ca080c2970256072c1408100829709c41358c8a82570a04302827104d6040649d808281a31a0c04580710502233418d84410d06022c0388281119a0c2c1638247058a01ec068894f001a24ec00a891b06b103462c183c30bdd002e005824c819b213c17183950791022e066808b057a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f220bac9d30ff5056e08e87f302b504a63fd87e5025105a632884531595059e149865102e22a620a4c2df0441044615d81b881ff05244d140d385da06341cf818a80270734009404f91421c02009c04f00262334176826501a503361ca80e280c33104454404f81c6004c02782570f0e018405881ca813f09a41cb408f846a027a030c04f0026095c3c380e3032a02c40cf404f81c6059c31281b5032a004c12b824305da027c027897305c60aac17b83eb00c215d42c380b1191d013e00982ed0486027c07180ff0982188412b8153009e0ff4134828d061e0bdc303859d13820c9c20780b1016a1b4a027c01304860bb404f8257009e0bdc0478110809f004c0a980e30486095c17686f1013e130423c804f055605d4058877d0eea082c19489c5049e1022027c2ef0026054c014825704860bb4071807b0796013c0b48111084e0332088c0e301621df4088877482d3261c2f881e31b09013e1e5806105de054c014824305da25040708169130e17cc0d8895b009e301c0888b2a81ff0bb4121818b032a03fa0b3c1b50026038c0e5822d0396280407fc26705da1eac0ee86f104ee059c30181a501fd072e17681cb032a08d20e5c195013d06d60e681cb00260b1c11782ad04de038414d80e305ba130431081e7036a097a137c1cb00260ab40718625045b284c26041cb81c606540cfc01303560b1c1178087009a067c07081ee833f004c16381ab010e08bc026834d03de07942a48590831b0bb4133828302ba0c3c30183e4831700f414182e482eb0aac0c540ff85da099c3d581dd04ee09d412580fe813f00f404382e480ab09c41358ae280a7099c1f6401585da0ab437840138026116c0298d63002a1e1c3b880e30196072a00ac0e3032a004c02980e3013e208c0e587b50c4a0a5c1df8055039e0054012807080ab20ec41187b50c4a21d41998111032602b4352873702ea1f8414e89bb03320d5425e819f13ba16bc02a8a9282eb0a5c0ba82c9059601ec1e5826e82eb0a5c17b82ef095209ba04fc0e302ea014c00980e30396274c312822d013e073c10a8459004a063449d409f8c4a08e419983b907820a041a98071082201b41c780830256183404f43c18a22227c06582eb05d21ffc55a88ad12da0ec21dcc80f0195072e0728012813f072c140807108221edc61d8d5a8027074c04f81cd00250c66153883e855316740134203852e080a0e6c19501c503ce3ff810a80db01c4567401381c60c64071805300260a3413481d301e6208c03682970c4a1ed441180b3015e045c3cc8bb705360a9c14e856f04ce088c01382db0b3a340c39f406d88460a340e68625077e005403682ab00e201ec01282a8839b208c14682690f6a208c089811704d60f0a079c01301e605d614b83b881e7108c14681d313a6189411c81cd00da03cc63781d50f9d01b60ba806c839b0734419401383a6004c14b862513a6208c43a851b0f6a02bc3cc889f176e15bc111831f09be28b2009c0130633074c05980630ee204a2009c1d3063221d4009862507820efe11c808f811e20ca009c01310461ed2009c3bf0c4a004c1e0c83b0a3a0f02009c0a3085a004a1e0c1110e161d6c0c68976877f208c05989d9022e1f840578bb705360a9415382670ade01f411182fb05b6180c681830b0b3a1cfa18cc3c10c4a0c6428881cd06a50c661e0831885f702941df82fb00f50c6631280af14ce2e0c325854f0ace29ec1a983d90a6e1ffc18c43d9901e0c621e3c0a501460efc17d80a700f601341e386708783156c28d8cef015e264c5c08bb715a90ee64e9862480a7038c0ca8052872b146c3124203878a01c403a836281e70a341348267040603cc1874053872a1fec22d81d3072a1fec05a8052834b0184187405380a60a4c0d2439581c61f9406583948737271c52880bf0536066417b8b930a010e560728bc286b31b7c0bf865c86a701c43ad42bd93a6038a065cc29015a2edc5c18a670bcd01165c1804480ab14fc2d74015842a108c14682690406181c138841312ee0054065805484df023c4c3421584d60a8c101416985460bbc254836080eb01d40b4406393461e1a009c297078a004c1778061069a038403182a3130d084613381c0831b09c40e540f384220b2c03d40e3842a1fd40718817031a221c3e687f501c6063444380f30772221211dc26705920d4a079c0f3031a221c40b888e842f0a7c15e839b029730ec1ac40e381e6038c058878081c7052c07187f5042b09bc07940e3831a221c079881701c6223c58140e3902e03cc10a811501c508560c68887042a085c116c1cd14f5085e40b818d110e08542e481d50fb6099c0798835042e08b4134828110de1b6c19480ad03a21a4a116c30f061611e4146859d00e221bc2fc89dc842b063444380f3102e223c442416985de08b20a5c257102e29cc3fa40f3831a221c0798817029610843c0415f817e271c194899716a1054e121841102a5057601e82ad05060c0a0a9c2ed07b1052e07982570fea052c40b818d02bd052e0728863031a221c11d80f38296205c53980f30fb6052c0b480f30fb6052c0ae800107de054a0b4c18d072903ce0a5815d0002099c0e08213068e085c64581c5014a2134079414b831a221c4fa818d110e0f043fa8087042a0d1c0a582ad126a084c0b443c1917e1f6a0dec16f02c2) (ReplayFast.packedGroup 6 0xab4043829f01521bc4301816f05f501a60188801000900c601880b1031a06140258786806b17340624031831a0614009804b0f0e00d4002829f019a22440188069076e06ec12a82531b5a06640ff829b136a051406d8c610d7a0d140bd8aae80d320ec19b818104aa06640348c60806306340c280e300961e1c0098035000a0a7c066889110460b4425e88a10062064c05580bd176e36b407d875101731c4c5af405b8172035c4e44031897a22840c980ab176e1a5c35580bd01f606c406e805b006103ee0aa8145025e041205ec0bd01ae06c201ac005039a06340c2804b0026038c08382810266224401a813d02c205bc170807b02220aec0d3860505ee1d2423c85091b1100d63c380870de20a6c01a8253017203ec41d81bb876e06e606b84a682670d4c1d48976820f021c3c38823036a1bc409e816102de01ec0f881070fc22c3c09988910363064c6b387508267021c11a8787104606d4378816f02c201ec09e82ab05ee04cc41d8025073621d416c81b080d30a0403482df023505ee140826b00d20b7c0bd8027064e36020c2c1cd000a0a1c4668185009602c451f418d831a012c5e5418d800a063412b8ada836b0a6c4d681aa8363021c4bb81ef03ce013402b81ab15c61bc40df816100f5069603887ad042d06360258005039a2334143818d010e10fc620819f82e220520c6c287119a021c21f8c4102e2062e0598c8e830302e405f80fb10e905de0b083d6829f01c40a7883a82eb099c1fa41638eea20ec3ff8420829701c414f816102de091c0a5414f8486085a099c243053e14cc0c085f103560ebc24f82f6825f1c7442c41058e3e094a061c243053e0ab4133828301520b94301892b02de09dc1ef83dd038e215a054c29f04ce0ab4141823b05ca0c3c09783d6814f02c43ba404b84ae001201cc9b1105500160e68004804302a43f440058026038c01080050096189414c803902a2000453f84c105ae0b6c4a481f7031900e631282990071012e002801300960084071864111a6054443f8d2b16721ed435b836506ce1afc55a40a185260844035c06b06f60246125838480d70144401404b804205e400280010025011e14083e705b20cc420c4005802600840028abb0c4a161448c88cd008e02d40e98a7f08a6119422582a3024e17bc1e7806b118a0c2c17b82690929011e55d8039919a059a002c0050096074c03b8020800b012c010801301c61dbc0b18039000a12f40e9851b0fca228402387c9015a064c5db86f9020a138404884d70766175c1bb8224812312f41ed89dd0b3e1dda023c51b097a22841fe80290b921f94466864104b60a2423280470fd210ac02080910aa215742258377038a2df405088ce812312f427082f906a2114c1e8809114462a52023c4bd07b60e744ee8d8b05fa167c0ce836b0e5618b42fd400583a61f9402387c90a3602b40c98bb7000a1cc43778105023a029c0d0825504a2030c38e8ac5029e2bac44e84d6820b15442ae84d910da1cac31585fa814f0edc08e85d70b9e068427285b104aa0ffc08240398ede058c010804b03a6038c28d87e50fe209a41f0841f007212f44508b8d033a029c3e480ad07f62edc22582f90de614d427081bb0aba21b44cf8176814f012c0e9841f07c200840538d2f07f60c8c22540a7919a0a24229844b02661d0c46e80a7144500e63b787f1083e0f843f280390fd202b40c986a513c20fec38886a905f20e32023c0470895058e010804b02f2074a025c0b30026038c0258020824302bc0c98bb702e9012e05a804b097a1f9409481210f9202bc0c9816307aa0b342fd862b110628b20b1c51b015e064c3528711176e1c9425e88a1065627040b18ad706ea121c21e81778c56098a090c21102421d0c028880306e50486149824b070a0dca025c0b50fca012c3e4851b025202bc0c98bb70d4a001438886ef065a04840d081e1023a0abc12f862b10d9048634f86cf04aa094406281211a2a2794166817590b621b418089b28253146c17f80af160e09140c98bb713c221b4354859480970dcc023c57b0291008663c81290026038c02381770042189411c878702ea062c28884bd0c4a1e1c4118117032602b4152804b0d3a1a7c41d87310d9e010429981b30332095406284fd09f60ffc08285ae831701c414081511046062c41d803910ea0b6c44f88d311a21f8414d82a504ce0eec0ec418b82a2208c4dc811703ee0a6c14e82a704ce02241d1417584720fbc3c3882302ea045c0c9804b0d8620ec6328041177905d61f78787104610440c981750d85008641187b507de1e1c41189d9022e1e6459c881103261f842b786c304221bb404a8c650ee60684028803700960084189883a82ef04a400c8012808f04a400980e3057a011c26e864a82eb0a040388779012a31940cc835502ee06ca023c0190c9605d43b885670aae011a0bac62502ea062c0cac15105b623440fb8b39031b2ee4421418b8c96153c45f85670aae08e402387ff0f9634e421580410a6607bc0d9810d14e1011e5c186df022e1d1437b8047177105d63258bf70ace155c26f8b8316720ec415287010ade0bac656404785a6011a094c0e30ff604a43f280ca825305d409481d3031a062a054c0a90fe1063648c862504ce02941a38213152a20242ba82a303d61534026860d05f5062e3fd87e50102)) (q (ReplayFast.packedGroup 6 0x50e0a18004801f003c00240ef81de001215eca0f00090ad62788004856725fc002420f841e0012157c95900090a662c58004851311f400240118022001213cc523000907d60fa8004847f08fc002427793420012139c6a7000909be4c0800484cb2aa4002426397fa0012098c1310009097e1d0800484a71564002424f94720012122c8cb000908f6009869284771e7c00241ed83da0012119c35f000908b66e780048453260c00242258fa20012110c7970009085e1bf8004841b1d84002405980b20012105c5070009081e3e0800484031b7400241fb8a0a00120f5c5030009078e3a7800483c3370c00241dd951a00120eccc470009073610380048397282400241c78d2200120e2ca0d000906fe52d8004835b06b400241bd993a00120ddc939000906e65f38004836f0e9c00241b1980200120d1c929000906864288004833f004c2b641978f6600120c9c98f0009063648a8004830b15e400241838aee00120c0c4eb000905ee296800482db0c5400241618026065a0a5c013060904f600983088267163400241298b120012093c3170009048618e800481db139c00240eb89d20012071c4ed0009035e277800481a7132c00240cd8992001205ec581000902ee2978004813715f40024081861a0012036c311000901ae298800480d300145ee8506805f001402c802e804700141408059004600cc03887b7020100be275831706e100b615680d28043185c002401389a600160028013005a1dc412b87e4800b0eb400240138042004c03680bc8043008403487fb005e01ac3e4402f81ae0734017800480d700140e6807e8043095c009c01300da00845e4402f94d60cf4119402993ea00c2010c013000a00a406b800501c600b403581cd01d628fc0378785019a0ed40098021097a16940d188a1076e1cfc0c389b48043035c00280e3005a01ac0e680eb147e01bc3c280cd076a1df400981390eea0edc09b874b0042154443681210d5a0ddc017402181ae0edc00283b5039a173c010809a80d700145b0802d8162004a010c5a10041004e036801303a605e40098069000a08f43fd401380da004c40581790026208c002861b156a004a010cba90241004e00280e3024e035c00980210a3604a4035811d05a203c4076802d03260554040406b824e038c036800501ae15742a8806b0faa189c483896701761a82035c013039a021c0368635038201ac054412982f2004a016c00501c6049c06b80130042146c16880f101da038c0c9800501ae146c0e680f1023a020456280ab077a1a5c25286eb0cae3772010c64101ae05e4010401381c601a400280130a2200b2009c127025201a400280130fc21cb461f838102fe11da009c1cd046a001406b80e301e20ed443a808705a203ec630801306da071441d851b076e26d40f581550a9e026a094c06d00d221a2093c06d024e095c2f14127800a095c5b0412181ae0edc0718345048a0cbc17e84f28027035c009800481830d1c1098c8e8117015c473406d81ae0fbc0458021016602d4093800501c6035c28d83ef003a073409087e5134a0ed43f881290fd2068c0208337084a0cc4060842f091201b41c58051056a200c3e441218242095c3b84121815e001407180d70a360d745db812110da12fc31183f11621049e045800507de007416087fa80c305c4030408b800a186c1f780d701c6264c045410581c2087206bc005024e035c66a810500f103ee02b80fa824f001409380d7003a09ea093c00501ae00740998105024d04ce4008257020d049e03c87fa820b035c0f4810482231a1c1e280e112f9041e0598062820b035c081c0b503a503b60e6800501c612f42d288a11589036e114883881af036c07180d70a3603b207dcbc5040103b6002845b0059036e15e80d780d21894002823d0306095c02f80cb82061e1a05ec25703a5022e03480218c4a00140e6802110d2074c132858503f61a0c0458257017a009421a8b4707ee285c1c8840e817b074c34181cd0b0a001400e812714d6167439687d480430734002801d1232189401080b501ae153c05e80cb010e07bc05981cd009a0014071878703f61a0c08680ed02da1db206bca1901c5032e12b80bd81c6001405a81cd0ff61f941c981e706e6071403f87c88043008405e80b3039a0014071878703f603b4535876c817b06dc0024021800a0ed400e80bd04ae008205ec005039a007448c825701c6144425e8005003a07343fd87e90b0a01bc0208533024e167446d40a98682067a040c6b70ade1a5c37681a118ad01b6159890712ce08341a7406993ea0012018c0b10f0d00a605889a48027084c1c4400784d209c416c830e800b00140588006800b038c0098031000e00140e6802905a2156c28d8cef142604740c980690e262012034cb1b074a0412014c625053e0204036813d02c205bc170807b05560bdc23c84a5075e05bc0b0807b05561eb414f85ef0b0e0d8417082f701522a0c034836305b200a43e7839b0fad01b63d6829f010e0b9414d82ad03561f2c03e825310b201b41d781b881030a3c04040698822052a003c031000e001407182570ee2032a025c2ab0bd5001e0188005039a01a404380e300961dec3b8823501021db413382ad042202f41a380d704961d64028800704e6079206bc27904ee03dc0e28c8e817b0ab404381bc8153) (ReplayFast.packedGroup 6 0xc174816119561abc373408396ee147c08b86df054e1cbc3ae87010b6210ca039c023029901a606a802303a61fa43ff8799015e2e045c18b770a26179c438870d0d9a05fc1968b5b01890126011814315b5002e12b80170032004c011800b00e600b4024400b802e00b417680cb012e08d404386f1001606ac0998185009a07941a580c68033037412b80190026008c00b80730046186c034804980922672034c087117a002a00cc257002e004c00c802300d201ce083886880d30a0c01e80691a3a042a034c02317be25d4433854f0d0e0c0c183810e80330a0c1688023001604cc0c2834b01060812009c0170672022414080cb012e036400c8069085a010411582030c4a004c01181d3135201cc5388325040101ce407809d0fad01a60118adb0046074c059876f0ee21db404e81d480330ce410b8059003201cc101806880e701042168211078e092c119889a8033008c0e9801900cb02cc03940198046074c108806515b6099c19c821714ba03d43be8b83003218945c08b770d2a28b4381814a81eb02cc0e94065850201641468331058a019206cc0170112032c04b833904ae036401680ef01ea0126059804881eb008c4ce40ef85da08d404783830355022604480dd8046034600e814c8113005c04480e10a9e0ce431289750025022600b8339011208743128bdf002502261688023041602f409981850c4a004c1a5808384f6205200cc28100b201c400c808303320c9c1288b5b05360222030c22508d90066140805900e206ba00bc0170032018401180010502034416487e901de1892068c0230002074c059876f0456078c69187f080c3005c011800103a601643fd82170057060407582f90a9e289200bc01900560344140802300b2085c312806101d6060c00b80b50201005e10b8207002e05c400640618046016411981e9002f0a1c12f8217040e032c06882810522098c0308171055a05d407a801705e2078a040c713056234d45af40478102035a015c047005503660a780130c49032e14082bb019501a63128a010025011e40080d88057008c434802b0046202c0238afb015a026414181d70fa9011e01187ab133900ae011880b00320a04023885f00562bec6328ce303320c9c100402b842e0a040118059005620bc199800b0042020c2a78c450c4900ae11a802310be0b44140805904ae06943bd8625138e05ac12a819903fe0634100874900560c9c1a4859d171e03743af827902aa126c2a7877f0ba5011e011880b008e10841b4404780d2189414080230416153c0998185102a09c416c8047105e147c1db88b70b9e1f542ce82ad004d011e0f58047033228ba034c2170502008c038829f048605d42f58c550fa90066011806900320004094413984c60dca094c02303a602d4105818306e501a612b80190416060c0948139076a01a40cd8c0680d30064068820b00d20ed414c854f004604e43128a5d11ae147c1db813706ba047429c85cf11c62dbc5b9413981a2008c1fb8867085e082c034810181de20ba00cc1010046006416e411b85f2035a084c9f515b501fe03f87d48017008c11a800b04f1040612b80230416153c4ba8ada819300a4043406980b20422019c06719a6108411b402f832e002e63a81ee801300240054023820201a401981d900460a0401780c902ca0b34065c1a70419032602c8217032600bc116802308520a041668153030208343bc833305e2032453740238822008a019c1d900d2032c01988230ff604e4067c9d90fc100ce09c81fb006616a42b1822680670a04017805900e210440198083023604ac199841f07c22484067824d143e0b6412241398476099c1408217059a04e211dc267050201c4208813980b2020c017822d03261de409c8332840b04cc0c28ae283b3076441182050fc2276406587fa840b01a410241d983b201a406580210b52081402c82170596089e45b87c90f96055a102c28100b2085c0c981e30dfa081411382f084430a3c3e541399a622482065c257005d01a668e806880470a54011402f828600bc4118221005e050c411845b005e1dc40a1882305d20bac1da880f02721ffc6b187e501a222bc40f402f819600bc110c45b00ee0a0411082c90eea1e14077c3b70a3e03ba110c059042e064c110826504761d6211fc287002100be06581430f0e358c3fd823f005e076211fc1430f0e358c3fd80cb050207ec41d823f059e0edc077c21700b203ba11fc28100b2224414f8071082208fc095826d0636020c0fe82d90665032e065810183c6085c02c80eb0306114c0dc40bb81761892011c059006601c414b8023020208541994153842e0a0402c8023059a020a017c2ed03f6085c0a9802e83b3016410b844d0409055e3cc81568287085c0a1406983b201a453987fa85bb01a43fd42cd842e016410581810a86049c2cb42058302072c0dc41d984ae032e0348787019602c444881fb01ca20ec1678059076a0edc43a842f042e03be10580ef0301032e0348787059a02c402c8411048a0604065812107c601641da820510ea1f8421781d912f50b4e1418924859b01a43c380b103c6085c0e58213037100165c38004859736d400242c98ec60012163c98b00090b161ab800485830b9c002422b84560012009c01305890276009809c806700cc0024295852a00120fec1fd0009))) (q (q (ReplayFast.packedGroup 6 0x21a43a883e100b636b2023c00b0056145428b83b704320b4412d84a7001605140aa871f10b1010e00585150a2e0d0c0538b810c8e2ddc5c18377136a17d40a0804e804308d4043802100861e1c02981ef008e01340d54053830a2004060877a808f011c3b682670075011e45f87868087002c1db8087046a14542e4802b05a2010c0d5807d02de01340f7854f0266175c0fc8933079a1dfc0498145024623a2021c00b076e021c11a802b0a2a145c2e48043090221d413480470a9e08142e7827105b20aa2023c00b04d207bc0f3804d00ae170c0238055004d011e16c82c30ad22b8a021c00b076e021c11a802b0a2a145c2e488bf0902010c3eb8269008e153c09981850b9e24cc541859d08f209c40134047801609a40f781e7009a015c2e18047004e09ac1388a82808f0b6416185691505010e00583b70a2a0b44133803b0a9e231c08e85cf0b3a24cc23c8713004e1dfc301807d05f500ee0438935046a07bc07c8051058e0bc40714021805620ec45f87cf055a021c11a802b05a2099c13d882f004204cc0c2803184262caa010c93503de03e40288728800b095c00280170c4a097c143809b0ca2018405d82430bd60a8c07e8ca91329001612b8005004200c405880ad0ee22bea010c0050c4a0194002801700ce030c110842115f61db404c81d6800b00141f78bcb00410016015801700422f24312829f0f5a02f405d81cd04ee17ac07583cf0556001404640218c4a021c05d80430041005e12b8017007600ac023800b0b4a145403488d6808f002c00b803b0b4a145416880710056235a01dc017008e02d401d404784ae002c00b802b05a2014c2d2851500da011c038c3b70baa01c409b825d0efd01c604284a680a7005c1f78a5d00a6042c09d405387de0324010c02b0c4a090c01040478056200441d401b81a603aa00bc257002e006c5e5800b008e14542d2802b17a6014c0538069876e36745b84053801614542d2802b05a2119411a845300a60edc4da85d504ba061a029cb2b14461f3a023c6250176114c02982bd0371006e00b8291008e002c2d2801700560b4428a8cb902f220bc21a877b07ee0edc5b881370036175415c80a9136a24cc29a8155153615943bf4017802e3352010c6250176008200bc25700d2005c01589f50685005e00585c9067600ac0368087046a01c441d8b7117a6153c00b87e080e3002c11a80870b4a145416888eb17da0a6c24186f102ee07c4562854f021a07ba036c00b0a2a16945ef81731076076c5b8406980522d8468e86250176010c2108067857a03a2021c00b048600ac04380bd038e07bc09081e7009a09fc02181b28057095c015406184be0a443288171124d00ee1488046805700ac07f8067005600ec01f80611329019e0158061055e32a2030c02b007602c401fc28704be0a440bc8c4104c605c40c580a8807700ec01f806701660fda01dc3fd0075016600585a50d36145415b8ab309861502023c2b50c4900ee01f80591796002c015806b008e01845e9876d00760d0464780cd030603aa030c0470672002c28a85a50d3632e407880ab0322317c388832b070e13e45a082b905420eaa023c06b005606ec02385ff02e200ca02cc625007e00ac341817b03422f2c148403f80da00ac0358053007e01dc033403f855e01ac036841d08a6119449d803e80a7026c23280ed08a6014a024c06d02f6065a015c257009200ac5e5806b00da192c2a780d6809300c4015c257005601243c380e515b101260158059020a012202cc801001600f408886250a2a0b44077861b0b4a23ac32c8cb9024a01642a78ac680b3011c11a803d01de01ac04381e701ae01b403f834b103100ae12b802a809705ec036842b037e08a44108b8504e500be123804b00f500ae015802f149e04ea015c02b005e00ec03583ef00c100ee00580f705a60df4035828300b204b41bc822f007606cc0d48189057d016607b863f06fa01ac14180d3031e09241ee824111ee062413e402b850600ac07d800b00d608d4023888d150e2f140d481b311ee00ec48f8772805700bc11a8047001601ac141802b0bfe1814306803301ee01a2017c02f10d22674005880b10d21dec210808700d608d402388e708da111c02c860d00d309f449b827f11ed0166005806b046603ac45a854f12ea0822023c06b0266011a029c5ff0067181430680cd1ab500be01785ff049d00be017805900a6083c0198c610362151c1e440538016016401789f5117e083c034876d0506099c02983f501860ab409a85c304e901a6452842080b30b0401789f5053e01265008624805f01ac0d18277039617fc302860d0426356a011cd6f13f9005e07d81ee8017005c005802f00f2008c081402f84ae005c07f800a80231a140084021817a00ba005c0230016040c005825700462f2a00cc60707d2070417a4013826606141a588148017005c10b80130032002c02480d5004201c441187fb1076016431282cf043e26ac08b831f054a0a9c430854f1a06261406b405980b201a2038c0830c32016442a862480b30164038829704a604aa041c02303a601a43128073043e158c079851f135626c418c889680e71f94085406985020164038829706dd008601088230ff627643f0834b022608140a4402180e6008431280d500d2147c5c08b8300061e64041400385d6) (ReplayFast.packedGroup 6 0x278424286a9086e01340fe811a8067003c14b807504620384419401f8006002c00880bb003a189400f802d01b6208c3b98519016a064450180af0e4a2784354803110ea0ca4026800705f210dc0f080d680630a5c10a8112805b000c005801d005a0bac17483670ffe146465c89b1009a1ac42d7402d8216004200fc00f085a010400f889a804300143fd8011000a01cc00b401f801e00dc216816d144d006e00888310f9e0f546d740178022189400a825f00de02d40b34015800a000c31280bd017608e40e38015002e14ec0e680d1052d005e007800b006e007c09f81b2802b0044002800300021f944fb87fa8023000c00281d28007006c007800b005e08b40128015002e145400883ef11da000c411883b14e6045c0e782a710ea0ca40e88ce30d2e1b0c69586b68007003c005802f002a005c28a822d00220394500888f00061ffa00ac0150037004422d4015800a00543fd80310fca005c5bb8b811706179c36686e3001600bc0108161015a067401a4017800a16a405d800f0022113421482bd048a06e448e401581ca004600a8011002e05444d58011002e0054007800b045a145c017800b015a054428a82db04460b5c0fb8b39047a1ae40ce81d10d9e095406284010941005e00880150062006c0058005015a14541db82190fca064434e89b506ee005a00dc00f00160014116802500361fec12f8031076e1724098839908960cf424e81ad08f20be41fc802d0669004600280150b520044019809b00de054405d82db12a6129a019c0150066004400d8823022a26e2008c0050b52006c0084033800a00e42d481f5038e07740938453006500e6005800f000a16a40248025003606dc41d80bb03ea071c07581270066011443a841f091100560bc800b001e005401d8039043e145400d83ef104608b416d883b028e05641db89f90baa08642b28555105215bc027821b0d8100e601d801507de00bc40880df0d8e1b8c01c403b800a16a400d80bb038a318200ac005002a006e00d8a01003600ec005803d0a2e055a01ec22d001d00ee0078641006208b402183ef000a00bc3f28b7717022e0c36086c90dd200e605b816080630014007822d0fd1006e01d801b00622a744dc40318076006c4fa800f14ea2e0c312804b017600f40188d4f007e00e2027c7070d5a04f4026c02f195500fe00583290a322ce44d887cd05d232e44b68c308073203c01c40318ffe1f3200dc03b032a00ec4fa8625007e006c018804580160ca428c80bd017608e40e382f901d60cfc25d83af17b62772018c6250092071c09382bd0061006e31280bd101e02ec0e389d9022e006c09080eb0fae0a6c3a08605014a03e201fc00b001e012401280bd04d20f8420f81bd1b6e084c1fd82f103720a8c13581c2807700144fa86250fca02ec01d802100160014007822d0fd21f9401e87f10652338c57d403d8016003c116802504d20f8420f81bd1b6e084c16382448077003c002800b045a1fa428c80bb0fca02f40e382770396006c09080eb152a1d0c3068437117e191c32587c90c3a20740cf89bd12062a3a017c0d5001d00b613488ee8057002c28a821f0ac626ac16a81191b3d00a60bf80c48047002c5c185e70dc607440b04021815a2bea008c0110ff500560bc87fa8027001403c8293067a0a22008c00504be1724098806f02d1003e0028258800f008c5ad400584ae001400380630162002c002800700c600ac008802500f20084411883b0fc2146400780b3015621a40c881cf0d3a21d40978329017e1cca007c0050022001c03180791046003c176808e801f06d400540078016001c28a802b000a0044012800f17022ddc5e581cf014e02c43b8877d06520744022400f8016001c28a802b000a004400785631336191400981f3004200543b64021800a00b200ac00b044221644568028802700ac01687ce801f002c002803d005600441768025010e00543788801046a0a6c0d5804d03de153c1ad88b70faa271c0e787d6800f1894121800500220bb405d82b30026008400380b501621dec15e844d191d001e312800705da00ac00740078c4a002c01582ed0176090c159819102ba088428c82d1000e0ca46718be10e6200bc08f815f04f61b0a017c00b0a321db453a815e800f001c3be80b301ca217a003c00b004a073c04f8215000e181467681808053002c012876d0fae02cc0e7899c804300140158775014e0082007c1ab079607240074021805602cc072882e802718940028011017a0bb405d81cd03ea0f2c0d5802f05de0c3c30280ea8023095c01080050022004c5ef80b100c5004e03c80e517be2b6a008c013000a00440144013800a008400880e515b6002c11a808705a2186c13d880b153e0a6c03f80130076022c0f7402184ae1894010800500be00a2010c0050c4a039402f8108800b095c0024017828215ba002c0170042001401f8bcb001608fc28a802b014e0edc10c8517050e01dc13782850eda02040ef404784d21842010c2570041010e0058517076e14541a18b8116ee2e0c3238377094e17d40a0870112622db2010c005002e002c01585150a2e0b44021802102c60edc10c80470f0e158c5c08b77170614e40ad80b90e01011e005802b0a2a145c0128421090221d4134804f008e1f82027c00b084214542408875076e086458780b30322)) (q (ReplayFast.packedGroup 4 0x2c017800f00220014003851507fa000405180af00ba08845c08b8316ee21c41d5802302fe0ca46b6801b0b4e10b402085131ac2039a004c011005e001c057800910ea203c5c08b8316ee179c36680290d3900260088003001e0014000800700ba108c1468269143e0054108834d06960024006c0a500a207b40064015800a005400bc823019d0056008802f000e02bc1108b8117062ddc1ac823c80130064179840e800b001400a8020800b002401080070022001405a8373002e28b417c81ac802f00140088535002e1f9450181910e4a06b417c8b0704c22afc3898486802f004400280b50fca172419e8017051601643e44017800a04e200ac079002702d40084009802202d40088003000a001c2e480210026097c1b98341019a06b40e580a105f201ac1f98a2d06420f4c3f88009008d004e00880b50025001e0018007003e1892003c0030042000400b80150006002c008801d012a189405d8033004a00b4018882301b621d428c83290322278434b86a90e46013400382f9086e07f406b4031801e108c1348db6804300143fd827b0021005e0018625002e007e02f80010022001405a82bd06e5005e00180170042000400180110016007431280bb003e05f4019802d1046036c28c80b5006221d450180af07aa0ca444f8a4d0e4a) (ReplayFast.packedGroup 3 0x4c002800100f2004c0038017000a00040048897043e0b6c00680031046046401285650022002c0c8802900421a9400e870902960062006c1190536087c00f80250ac621d414e828d04d2002c133802700422962004c013000a001c00f80010012003c0528211069a0d2c00c801b001a005408980910ee50056003801717022e0c5bb85e700461c1c00a814a800700bc015400180060002005c8ed001500a60178860804b00bc6cf800a802302bc0084021805e340a00fc05d002100765b5800a80372be40084019945a004200bc51500150056194800a801f001400480170006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479482 : (runProg 6 (evenMask 217) (s2479482,get4 s2479482 0) p2479482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h27 h30 h44 h58 h59 h60 h64 h84 h92 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479482 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1148 7),Z2188,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z340 7),Z4152,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1528,Z2389,Z3304⟩,⟨Z652,Z1729,Z2641,Z3613⟩,⟨(R u18 (R u1 Z817 1) 18),Z1905,Z2792,Z3954⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4096,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1198,Z2254,(R u57 Z3112 57)⟩,⟨(R u65 Z424 65),Z1556,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3324⟩,⟨(R u7 Z722 7),Z1760,Z2674,Z3706⟩,⟨(R (R Z940 u3 3) u20 20),(R u37 (R u7 Z1971 7) 37),Z2808,Z3974⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4115,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1225 84),(R u110 (R u101 Z2304 101) 110),Z3158⟩,⟨(R u27 Z509 27),Z1582,(R u57 Z2497 57),Z3390⟩,⟨Z762,(R (R Z1840 u44 44) u164 164),(R Z2722 u181 181),Z3870⟩,⟨Z1054,Z2051,Z2850,Z4012⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4133,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1470 u25 25) u30 30) u157 157),(R u110 Z2370 110),Z3245⟩,⟨(R u92 Z589 92),(R u92 Z1638 92),(R (R Z2562 u58 58) u178 178),Z3489⟩,⟨Z787,(R u37 Z1879 37),Z2767,Z3930⟩,⟨Z1112,(R u121 Z2093 121),Z2890,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1169 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z344 7),Z4157,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1535,Z2409,(R Z3311 u124 124)⟩,⟨(R u110 Z687 110),(R Z1737 u2 2),Z2645,Z3641⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z2796,Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1209 84),Z2262,(R u57 Z3123 57)⟩,⟨(R Z436 u74 74),(R u27 Z1560 27),(R u110 Z2463 110),Z3351⟩,⟨(R u71 Z733 71),Z1773,(R u84 Z2680 84),Z3756⟩,⟨(R Z969 u91 91),(R u101 (R u71 Z1997 71) 101),Z2815,Z3979⟩⟩,⟨⟨⟨Z284,Z4119,Z284,Z284⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨Z523,Z1594,(R u121 Z2519 121),Z3420⟩,⟨Z770,Z1848,(R u101 Z2736 101),Z3902⟩,⟨Z1064,Z2056,Z2859,Z4050⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4138,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1475,(R u110 Z2374 110),Z3258⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),(R (R Z2589 u82 82) u122 122),Z3496⟩,⟨Z795,(R u37 Z1885 37),Z2771,Z3939⟩,⟨(R Z1125 u82 82),(R u121 Z2106 121),Z2906,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1175 71),Z2218,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z370 71),Z4163,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1542,Z2420,(R Z3316 u124 124)⟩,⟨(R Z699 u74 74),Z1752,(R u60 Z2649 60),Z3651⟩,⟨(R u26 (R u18 Z869 18) 26),(R u110 (R u101 Z1936 101) 110),Z2800,Z3966⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),Z4106,(R (R (R Z164 u2 2) u3 3) u20 20),(R (R (R Z164 u2 2) u3 3) u20 20)⟩,(R u84 Z1215 84),(R Z2272 u124 124),(R u121 Z3136 121)⟩,⟨(R u26 (R u10 Z452 10) 26),(R u27 Z1565 27),Z2471,Z3359⟩,⟨(R u71 Z742 71),Z1799,(R u84 Z2689 84),Z3821⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2022,Z2832,Z4004⟩⟩,⟨⟨⟨Z290,Z4123,Z290,Z290⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R u110 Z2359 110),(R Z3206 u122 122)⟩,⟨(R Z544 u91 91),Z1606,(R u121 Z2532 121),Z3430⟩,⟨Z774,Z1866,Z2754,Z3914⟩,⟨(R Z1075 u69 69),Z2061,(R (R Z2881 u64 64) u184 184),Z4054⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4142,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1487,(R u110 Z2378 110),Z3262⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1692 65) 101),Z2594,Z3506⟩,⟨Z799,(R u101 Z1891 101),Z2780,Z3946⟩,⟨Z1129,(R u10 Z2126 10),Z2910,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4092,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1186,Z2222,Z3105⟩,⟨(R u10 (R u1 Z392 1) 10),(R Z1552 u90 90),Z2435,Z3320⟩,⟨(R u7 Z713 7),Z1756,(R u60 Z2655 60),Z3666⟩,⟨Z917,(R u110 (R u101 Z1940 101) 110),Z2804,Z3970⟩⟩,⟨⟨⟨Z182,Z4110,Z182,Z182⟩,(R u84 Z1221 84),(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨Z493,(R u27 Z1571 27),Z2486,Z3384⟩,⟨(R u71 Z749 71),Z1818,(R u37 Z2708 37),Z3854⟩,⟨Z1032,Z2029,Z2839,Z4008⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4129,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u92 (R (R Z1443 u90 90) u91 91) 92) u124 124),(R u110 Z2366 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z548 10),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u18 Z2548 18),Z3469⟩,⟨Z778,Z1870,Z2762,Z3922⟩,⟨(R u18 Z1088 18),(R u57 Z2074 57),Z2886,Z4058⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4147,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1496,Z2382,Z3294⟩,⟨Z637,Z1712,(R (R Z2615 u59 59) u179 179),Z3547⟩,⟨Z804,(R u101 Z1898 101),Z2786,Z3950⟩,⟨(R u7 Z1139 7),(R u110 Z2154 110),(R u57 Z2926 57),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4081,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1149 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z341 7),Z4153,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1529,Z2392,Z3305⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z1734 u2 2),Z2642,Z3632⟩,⟨(R u18 (R u1 Z821 1) 18),(R u37 Z1906 37),Z2793,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1202,Z2256,(R u57 Z3116 57)⟩,⟨(R u65 Z427 65),Z1557,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3325⟩,⟨(R u7 Z723 7),Z1761,Z2676,Z3752⟩,⟨(R u84 Z944 84),(R u37 (R u7 Z1973 7) 37),Z2810,Z3975⟩⟩,⟨⟨⟨Z189,Z4116,Z189,Z189⟩,(R u84 Z1226 84),(R u110 (R u101 Z2307 101) 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z512 27),Z1583,(R u57 Z2499 57),Z3412⟩,⟨Z764,(R (R Z1842 u44 44) u164 164),(R u101 Z2729 101),Z3871⟩,⟨Z1056,Z2053,Z2855,Z4013⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4134,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1472 u25 25) u30 30) u157 157),(R u110 Z2371 110),Z3246⟩,⟨(R u92 Z591 92),(R u92 Z1644 92),Z2573,Z3491⟩,⟨Z788,(R u37 Z1880 37),Z2768,Z3932⟩,⟨Z1122,(R u121 Z2096 121),Z2897,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4085,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1171 71),Z2201,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z364 71),Z4158,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1536,Z2411,(R Z3312 u124 124)⟩,⟨(R u110 Z688 110),Z1749,Z2646,Z3644⟩,⟨(R u65 Z851 65),(R u101 Z1932 101),Z2797,Z3961⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1210,Z2264,(R u57 Z3124 57)⟩,⟨(R u26 (R u10 Z443 10) 26),Z1562,(R u110 Z2464 110),Z3352⟩,⟨(R u71 Z736 71),(R Z1787 u3 3),(R u84 Z2683 84),Z3813⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u101 (R u71 Z1999 71) 101),Z2824,Z4001⟩⟩,⟨⟨⟨Z285,Z4120,Z285,Z285⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z526,Z1595,(R u121 Z2523 121),Z3424⟩,⟨Z771,Z1853,(R u101 Z2742 101),Z3908⟩,⟨Z1067,Z2057,Z2862,Z4051⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4139,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1478,(R u110 Z2375 110),Z3259⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),(R (R Z2591 u82 82) u122 122),Z3500⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),Z2773,Z3941⟩,⟨Z1126,(R u121 Z2109 121),Z2907,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4089,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1177,Z2219,(R u121 Z3036 121)⟩,⟨⟨Z386,Z4164,Z386,Z386⟩,Z1546,Z2427,Z3317⟩,⟨Z705,Z1753,Z2650,Z3661⟩,⟨(R u26 (R u18 Z873 18) 26),(R u101 Z1937 101),Z2801,Z3967⟩⟩,⟨⟨⟨Z178,Z4107,Z178,Z178⟩,Z1217,(R Z2274 u124 124),(R u121 Z3137 121)⟩,⟨(R u26 (R u10 Z456 10) 26),(R u27 Z1566 27),(R u110 Z2472 110),Z3372⟩,⟨(R u71 Z745 71),Z1813,(R u84 Z2692 84),Z3823⟩,⟨(R u84 (R Z1019 u82 82) 84),Z2025,Z2833,Z4005⟩⟩,⟨⟨⟨Z291,Z4124,Z291,Z291⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R u110 Z2361 110),Z3211⟩,⟨(R Z545 u91 91),Z1614,Z2541,Z3443⟩,⟨Z775,Z1867,Z2755,Z3916⟩,⟨Z1076,Z2064,(R (R Z2883 u64 64) u184 184),Z4055⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4143,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1490,(R u110 Z2379 110),Z3263⟩,⟨Z628,(R u101 (R u65 Z1698 65) 101),Z2600,Z3521⟩,⟨Z800,(R u101 Z1892 101),Z2781,Z3947⟩,⟨(R u7 Z1132 7),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2911,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4093,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1191,Z2250,(R u57 Z3106 57)⟩,⟨(R u10 (R u1 Z396 1) 10),Z1553,Z2444,Z3321⟩,⟨(R u7 Z714 7),Z1757,(R u60 Z2658 60),Z3668⟩,⟨(R u27 Z928 27),(R u101 Z1941 101),Z2805,Z3971⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4112,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1222,(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨(R u27 Z496 27),(R u27 Z1572 27),Z2488,Z3385⟩,⟨(R u71 Z751 71),Z1819,(R u37 Z2712 37),Z3866⟩,⟨(R Z1046 u5 5),Z2030,Z2841,Z4009⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4130,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1447,(R u110 Z2367 110),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z557 10),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u18 Z2551 18),Z3470⟩,⟨Z779,(R u37 Z1873 37),Z2764,Z3924⟩,⟨(R u18 Z1089 18),(R u57 Z2076 57),Z2887,Z4059⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4148,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1497,Z2383,Z3298⟩,⟨Z641,Z1723,(R (R Z2616 u59 59) u179 179),Z3551⟩,⟨Z808,(R u101 Z1899 101),Z2788,Z3951⟩,⟨(R u7 Z1141 7),(R (R Z2167 u74 74) u122 122),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4082,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1163 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z342 7),Z4154,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1530,Z2406,Z3306⟩,⟨Z680,(R Z1735 u2 2),Z2643,Z3633⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),Z2794,Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4100,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1203 u20 20),Z2258,(R u57 Z3117 57)⟩,⟨(R u65 Z428 65),(R u27 Z1558 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u7 Z725 7),Z1763,(R u84 Z2677 84),Z3753⟩,⟨(R u84 Z947 84),(R u37 (R u7 Z1974 7) 37),Z2811,Z3976⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,(R u84 Z1227 84),(R u110 (R u101 Z2310 101) 110),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z515 u3 3),Z1588,(R u57 Z2503 57),Z3413⟩,⟨Z765,(R (R Z1843 u44 44) u164 164),(R u101 Z2732 101),Z3896⟩,⟨Z1058,Z2054,Z2856,Z4015⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4135,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1473 u25 25) u157 157),(R u110 Z2372 110),Z3251⟩,⟨(R u92 Z592 92),Z1656,Z2579,Z3493⟩,⟨Z791,(R u37 Z1882 37),Z2769,Z3936⟩,⟨(R Z1123 u82 82),(R u121 Z2100 121),Z2903,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1172 71),Z2214,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z367 71),Z4160,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1540,Z2414,(R Z3313 u124 124)⟩,⟨(R u110 Z693 110),Z1750,Z2647,Z3645⟩,⟨(R u65 Z854 65),(R u110 (R u101 Z1933 101) 110),Z2798,Z3964⟩⟩,⟨⟨⟨Z159,Z4104,Z159,Z159⟩,Z1212,Z2267,Z3129⟩,⟨(R u26 (R u10 Z446 10) 26),Z1563,Z2467,Z3353⟩,⟨(R u71 Z739 71),(R Z1788 u3 3),Z2685,Z3816⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u101 (R u71 Z2000 71) 101),Z2829,Z4002⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,(R (R Z1282 u90 90) u91 91),(R u110 Z2356 110),(R u110 Z3198 110)⟩,⟨Z532,(R Z1600 u91 91),(R u121 Z2525 121),Z3425⟩,⟨Z772,Z1856,Z2748,Z3910⟩,⟨(R Z1070 u69 69),Z2058,Z2875,Z4052⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1479,(R u110 Z2376 110),Z3260⟩,⟨Z609,(R u37 (R u1 Z1677 1) 37),(R (R Z2592 u82 82) u122 122),Z3501⟩,⟨Z797,(R u101 Z1889 101),Z2776,Z3944⟩,⟨(R Z1127 u82 82),Z2112,Z2908,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2220,(R u121 Z3037 121)⟩,⟨⟨Z387,Z4167,Z387,Z387⟩,(R Z1547 u90 90),Z2430,Z3318⟩,⟨(R u7 Z707 7),Z1754,(R u60 Z2652 60),Z3663⟩,⟨(R u26 (R u18 Z882 18) 26),(R u101 Z1938 101),Z2802,Z3968⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4108,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1219 84),(R Z2275 u124 124),(R u121 Z3138 121)⟩,⟨(R u26 (R u10 Z459 10) 26),Z1568,(R u110 Z2473 110),Z3373⟩,⟨(R u71 Z746 71),Z1814,Z2700,Z3824⟩,⟨Z1023,Z2026,Z2834,Z4006⟩⟩,⟨⟨⟨Z292,Z4125,Z292,Z292⟩,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R u110 Z2362 110),Z3226⟩,⟨Z546,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2542,Z3445⟩,⟨Z776,Z1868,Z2757,Z3919⟩,⟨Z1080,(R u57 Z2067 57),(R (R Z2884 u64 64) u184 184),Z4056⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4145,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1494,(R u110 Z2380 110),Z3292⟩,⟨Z631,(R u101 (R u65 Z1703 65) 101),Z2606,Z3524⟩,⟨Z802,(R u101 Z1895 101),Z2783,Z3948⟩,⟨(R u7 Z1135 7),(R u110 Z2144 110),(R u57 Z2923 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1196,Z2251,(R u57 Z3110 57)⟩,⟨(R u1 Z398 1),(R u27 Z1554 27),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3322⟩,⟨(R u7 Z716 7),Z1758,(R u60 Z2661 60),Z3670⟩,⟨(R u27 Z932 27),Z1958,Z2806,Z3972⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4113,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1223,(R u37 Z2291 37),(R u121 Z3149 121)⟩,⟨(R u27 Z499 27),Z1577,(R u57 Z2490 57),Z3386⟩,⟨Z758,Z1830,(R u37 Z2714 37),Z3867⟩,⟨Z1051,Z2031,Z2843,Z4010⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4131,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1468 u25 25) u30 30) u157 157),(R u110 Z2368 110),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u92 Z1633 92),(R u18 Z2554 18),Z3475⟩,⟨Z780,(R u37 Z1875 37),Z2765,Z3926⟩,⟨Z1104,(R u57 Z2080 57),Z2888,Z4060⟩⟩,⟨⟨⟨Z334,Z4149,Z334,Z334⟩,Z1498,Z2385,Z3299⟩,⟨Z644,Z1724,(R (R Z2618 u59 59) u179 179),Z3609⟩,⟨Z811,(R u101 Z1901 101),Z2790,Z3952⟩,⟨(R u7 Z1145 7),Z2170,(R u121 Z2935 121),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4083,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1167 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z343 7),Z4156,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1534,Z2408,Z3310⟩,⟨(R u110 Z682 110),(R Z1736 u2 2),Z2644,Z3635⟩,⟨(R u1 Z827 1),(R u37 Z1909 37),Z2795,Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4101,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1205 u20 20),Z2260,(R u57 Z3118 57)⟩,⟨(R u65 Z431 65),(R u27 Z1559 27),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3328⟩,⟨(R Z728 u143 143),Z1765,Z2679,Z3754⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1988 71) 101),Z2813,Z3978⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4118,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1228,(R u110 (R u101 Z2311 101) 110),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z520,Z1589,(R u121 Z2516 121),Z3415⟩,⟨Z768,(R (R Z1844 u44 44) u164 164),(R u101 Z2734 101),Z3898⟩,⟨Z1060,Z2055,Z2858,Z4016⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4136,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1474,(R u110 Z2373 110),Z3257⟩,⟨(R Z594 u74 74),Z1659,(R Z2588 u122 122),Z3495⟩,⟨Z794,(R u37 Z1883 37),Z2770,Z3938⟩,⟨(R Z1124 u82 82),(R u121 Z2102 121),Z2904,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4087,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1174 71),Z2217,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z368 71),Z4161,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1541,Z2418,(R Z3315 u124 124)⟩,⟨(R u110 Z694 110),Z1751,Z2648,Z3647⟩,⟨(R Z859 u82 82),(R u101 Z1934 101),Z2799,Z3965⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z4105,(R (R (R Z162 u2 2) u3 3) u20 20),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,(R u84 Z1213 84),(R Z2270 u124 124),(R u121 Z3132 121)⟩,⟨(R u26 (R u10 Z450 10) 26),(R u27 Z1564 27),Z2470,Z3357⟩,⟨(R u71 Z740 71),(R Z1791 u3 3),(R u84 Z2686 84),Z3820⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2011,Z2830,Z4003⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,(R u27 Z1358 27),(R u110 Z2358 110),(R u110 Z3204 110)⟩,⟨(R Z540 u91 91),(R Z1604 u91 91),(R u121 Z2529 121),Z3427⟩,⟨Z773,Z1865,Z2753,Z3913⟩,⟨(R Z1072 u69 69),Z2059,(R (R Z2880 u64 64) u184 184),Z4053⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4141,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1485,(R u110 Z2377 110),Z3261⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1678 1) 37),(R (R Z2593 u82 82) u122 122),Z3505⟩,⟨Z798,(R u101 Z1890 101),Z2778,Z3945⟩,⟨(R Z1128 u82 82),Z2117,Z2909,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4091,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1184,Z2221,(R u121 Z3039 121)⟩,⟨(R u10 (R u1 Z389 1) 10),(R Z1551 u90 90),Z2432,Z3319⟩,⟨(R u7 Z710 7),Z1755,Z2653,Z3665⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),(R u110 (R u101 Z1939 101) 110),Z2803,Z3969⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4109,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1220 84),Z2276,(R u121 Z3142 121)⟩,⟨(R u10 (R Z462 u2 2) 10),Z1569,(R u110 Z2475 110),Z3382⟩,⟨(R u71 Z748 71),Z1817,(R u37 Z2703 37),Z3825⟩,⟨Z1028,Z2028,Z2837,Z4007⟩⟩,⟨⟨⟨Z293,Z4128,Z293,Z293⟩,(R u92 (R u84 Z1437 84) 92),(R u110 Z2365 110),Z3231⟩,⟨(R u10 Z547 10),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2547,Z3446⟩,⟨Z777,Z1869,Z2758,Z3920⟩,⟨(R u18 Z1083 18),(R u57 Z2070 57),(R (R Z2885 u64 64) u184 184),Z4057⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4146,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1495,(R u110 Z2381 110),Z3293⟩,⟨Z635,(R u101 (R u65 Z1704 65) 101),Z2613,Z3545⟩,⟨Z803,(R u101 Z1896 101),Z2784,Z3949⟩,⟨(R u7 Z1137 7),(R u110 Z2148 110),(R u57 Z2924 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1197,Z2253,(R u57 Z3111 57)⟩,⟨(R u1 Z402 1),Z1555,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3323⟩,⟨(R u7 Z719 7),Z1759,(R u60 Z2664 60),Z3703⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1962 7) 37),Z2807,Z3973⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4114,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1224,(R (R Z2299 u46 46) u173 173),(R u121 Z3150 121)⟩,⟨(R u27 Z503 27),Z1581,(R u57 Z2493 57),Z3388⟩,⟨Z761,(R (R Z1839 u44 44) u164 164),(R u37 Z2716 37),Z3868⟩,⟨Z1053,Z2049,Z2847,Z4011⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4132,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1469 u25 25) u30 30) u157 157),(R u110 Z2369 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z580 92),Z1634,(R u18 Z2560 18),Z3488⟩,⟨Z785,(R u37 Z1876 37),Z2766,Z3928⟩,⟨Z1105,Z2086,Z2889,Z4061⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4151,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1499,Z2388,Z3300⟩,⟨(R Z647 u69 69),Z1726,(R (R Z2619 u59 59) u179 179),Z3610⟩,⟨(R u18 (R u1 Z814 1) 18),(R u101 (R Z1904 u69 69) 101),Z2791,Z3953⟩,⟨(R u7 Z1146 7),Z2185,(R u121 Z2936 121),Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479482 ok2479482)
