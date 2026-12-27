import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2296182 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116559507521576) (lf 286725) (lf 286725)) (lf 129205167055019) (lf 15906480325) (lf 17114833147)) (node (node (lf 1140957193) (lf 13422420040) (lf 1140957193) (lf 1140957193)) (lf 106114751783081) (lf 16846119067) (lf 3416479)) (node (lf 51129237069837) (lf 9224227823600260169882) (lf 7181492323) (lf 3473729)) (node (lf 3020202019) (lf 565315) (lf 8389501005) (lf 3416479))) (node (node (node (lf 11074084997) (lf 139649520484396) (lf 11074084997) (lf 11074084997)) (lf 130304007577765) (lf 5436448841) (lf 208915598770268)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824099) (lf 139103322218715) (lf 3326223)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 128108608643271) (lf 3293515)) (node (lf 95119098552453) (lf 117111747289221) (lf 140203773452463) (lf 12885426183))) (node (node (node (lf 40134926082057) (lf 109963645616186) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 1745107) (lf 14093884496544902529118)) (node (lf 46732801155093) (lf 846776247694688404) (lf 9298167940976811344028) (lf 3162407)) (node (lf 53328528777241) (lf 69823216705583) (lf 7047028777) (lf 3408225)) (node (lf 127005338427555) (lf 128107132035269) (lf 974931) (lf 13422362648))) (node (node (node (lf 112711552868493) (lf 138551351017536) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 6510256201) (lf 141304359002305)) (node (lf 2214797321) (lf 12416622761) (lf 6510338129) (lf 3522861)) (node (lf 2617548835) (lf 1581121) (lf 15772442795) (lf 3285391)) (node (lf 8560118009301034123428) (lf 1925327) (lf 205617131085926) (lf 10469629980)))) (node (node (node (node (lf 1597603) (lf 139649252048936) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 15906480269) (lf 17114816747)) (node (node (lf 2214731785) (lf 126457259802696) (lf 2214731785) (lf 2214731785)) (lf 106114751733905) (lf 53332555816989) (lf 3547567)) (node (lf 10478164982626875818004) (lf 139101174472891) (lf 15772442787) (lf 3178821)) (node (lf 3020234789) (lf 1614019) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 5436416017) (lf 141304224653533)) (node (node (lf 10109185075051814354963) (lf 139652204838996) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1387137825643986964) (lf 139103053766813) (lf 3375385)) (node (lf 4228128799) (lf 139100905906333) (lf 1071984270166999206) (lf 3244369)) (node (lf 774711505958748292) (lf 954875284410613892) (lf 1144045712428351662) (lf 15033171975))) (node (node (node (lf 110510650499205) (lf 123157785346106) (lf 110510650499205) (lf 110510650499205)) (lf 12819243183) (lf 6241820741) (lf 14093884494345342271550)) (node (lf 46732801122309) (lf 1564857) (lf 69825498701915) (lf 3375401)) (node (lf 53330676293657) (lf 11732696719070832476190) (lf 15638012073) (lf 3375461)) (node (lf 26940786663461) (lf 1044949476249747592) (lf 1007667) (lf 15033171992))) (node (node (node (lf 918828891648401540) (lf 1695811) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 6376104027) (lf 17249050817)) (node (lf 50029859676187) (lf 11585104751532957909018) (lf 141302345490653) (lf 3424565)) (node (lf 11476967587) (lf 175926223028256) (lf 893035) (lf 3457393)) (node (lf 32438747504683) (lf 1053962173398220994) (lf 2097336) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 13087637548) (lf 1409359877) (lf 1409359877)) (lf 11068532859376786292772) (lf 647239) (lf 16846119099)) (node (node (lf 10805715085) (lf 14228774996) (lf 10805715085) (lf 10805715085)) (lf 3557187619) (lf 53332555767837) (lf 3195149)) (node (lf 121506840682651) (lf 103916399599773) (lf 1603338648525766692) (lf 3211591)) (node (lf 29140078338053) (lf 1613893) (lf 7449960551) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719403) (lf 114912724066449) (lf 1153060609606910172)) (node (node (lf 46730922074131) (lf 138553901154406) (lf 46730922074131) (lf 46730922074131)) (lf 99517816152213) (lf 139103322218701) (lf 3244315)) (node (lf 6375858207) (lf 9298010295745849426076) (lf 1908841) (lf 3490133)) (node (lf 56627600613411) (lf 1035941177416278210) (lf 7315529777) (lf 10469212184))) (node (node (node (lf 24740957921293) (lf 12885450816) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 120960574963908) (lf 141304358756543)) (node (lf 117110136348821) (lf 12953526453) (lf 15101321435) (lf 3522857)) (node (lf 123705863938193) (lf 12953575599) (lf 7315742763) (lf 3539301)) (node (lf 10920940892388331929636) (lf 745551) (lf 13651140118577370775602) (lf 92369446043676))) (node (node (node (lf 647199) (lf 15033172035) (lf 647199) (lf 647199)) (lf 3288702993) (lf 6376087579) (lf 3187075)) (node (lf 50031738740763) (lf 138001528610971) (lf 1153045214564941984) (lf 3359035)) (node (lf 15235080355) (lf 141300197744817) (lf 7315742765) (lf 3228023)) (node (lf 10994736874783114616866) (lf 5436448781) (lf 8523849851) (lf 98967321215016)))) (node (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (lf 130304007577771) (lf 1695943) (lf 208915598884972)) (node (node (lf 14026940553) (lf 15436734566) (lf 14026940553) (lf 14026940553)) (lf 12550840499) (lf 68725718556701) (lf 3211535)) (node (lf 103914654638229) (lf 106115557138589) (lf 108203214782563847118798886) (lf 3162443)) (node (lf 95119098552483) (lf 97926090784102505085681668) (lf 8523735087) (lf 10469212167))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 1008921229322190992) (lf 1153060608667254972)) (node (lf 29139004497941) (lf 103915996881045) (lf 121510330736797) (lf 3490077)) (node (lf 35736342749209) (lf 35738356244511) (lf 7047274569) (lf 3277149)) (node (lf 11342766243) (lf 99135754491495030974873608) (lf 1657385142991847472) (lf 12482723864))) (node (node (node (lf 9887797121270329483268) (lf 13893107776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 14967005383) (lf 1153061708313116862)) (node (lf 116560313417877) (lf 1581241) (lf 1144037465621479630) (lf 3309867)) (node (lf 123158188531868) (lf 17114325179) (lf 15906726115) (lf 3457383)) (node (lf 10920940892388331913224) (lf 1679555) (lf 1859795) (lf 105563585773596))) (node (node (node (lf 1695889) (lf 16912449603) (lf 1695889) (lf 1695889)) (lf 4362477585) (lf 16846135515) (lf 3285391)) (node (lf 14631010459) (lf 9224227824150620029098) (lf 1859683) (lf 3350935)) (node (lf 1351717) (lf 9445602264933595545776) (lf 892973) (lf 3187075)) (node (lf 102815948431523) (lf 14027432133) (lf 8523833451) (lf 13087604776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 13758931085) (lf 16980599019)) (node (node (lf 2214731789) (lf 13893173320) (lf 2214731789) (lf 2214731789)) (lf 106114751766697) (lf 1810525) (lf 3449251)) (node (lf 18143888187405) (lf 106115557187765) (lf 6913024035) (lf 3506497)) (node (lf 3557072931) (lf 581699) (lf 8389500973) (lf 3441021))) (node (node (node (lf 13221568645) (lf 102266661453876) (lf 13221568645) (lf 13221568645)) (lf 130304812884133) (lf 6510223437) (lf 141304224768237)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 123709890977949) (lf 3358995)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 131407277777095) (lf 3342667)) (node (lf 99517145063557) (lf 954875284611965122) (lf 1144045712696983758) (lf 13422362631))) (node (node (node (lf 79791760533807327459983364) (lf 12482895930) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 14698586323) (lf 14093884496544902529086)) (node (lf 29139004465157) (lf 846777897163456660) (lf 9298167940976811278492) (lf 3211559)) (node (lf 35736342732817) (lf 69823216705567) (lf 7047028777) (lf 3490145)) (node (lf 15503515811) (lf 1044949476249747652) (lf 974899) (lf 647192))) (node (node (node (lf 95118293049477) (lf 139650862661696) (lf 95118293049477) (lf 95118293049477)) (lf 3288719401) (lf 6510256153) (lf 17249067233)) (node (lf 1261025489527668744) (lf 12953526441) (lf 53332689952801) (lf 3178801)) (node (lf 2885984291) (lf 35738356162593) (lf 16846250155) (lf 3375473)) (node (lf 8560081976655523119240) (lf 1794243) (lf 17248886969) (lf 13892812828)))) (node (node (node (node (lf 13020446852) (lf 98967589650476) (lf 13020446852) (lf 13020446852)) (lf 1417261) (lf 8707854109071898083468) (lf 17114816731)) (node (node (lf 5435957257) (lf 138551887888456) (lf 5435957257) (lf 5435957257)) (lf 864788446912512144) (lf 68725718605909) (lf 3178761)) (node (lf 10478164980977407000588) (lf 103916399665325) (lf 1053968771877191842) (lf 3227973)) (node (lf 29139809902597) (lf 1630403) (lf 138554371817676) (lf 3359103))) (node (node (node (lf 11074183301) (lf 109963242962996) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 6510223377) (lf 141304224653501)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 123709890928845) (lf 3408153)) (node (lf 6375612447) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 3342673)) (node (lf 810740302977712260) (lf 1630279) (lf 7449976913) (lf 15435874311))) (node (node (node (lf 92368641532036) (lf 126456320278586) (lf 92368641532036) (lf 92368641532036)) (lf 16040468655) (lf 12544200348022960848916) (lf 141304358985951)) (node (lf 83418980732527781374738436) (lf 1515687) (lf 53332690034719) (lf 3408169)) (node (lf 53330676293649) (lf 12953575611) (lf 128108541313192) (lf 3391845)) (node (lf 22542605918217) (lf 1044949476249731208) (lf 811091) (lf 15435874328))) (node (node (node (lf 253969) (lf 1695939) (lf 253969) (lf 253969)) (lf 3288703017) (lf 6241869907) (lf 17248821441)) (node (lf 32437539397651) (lf 11585104749883086422042) (lf 141302345474257) (lf 3473717)) (node (lf 12013838499) (lf 1441187619047604256) (lf 8389501035) (lf 3482023)) (node (lf 58827831877675) (lf 1679437) (lf 1900728) (lf 138548935098396)))) (node (node (node (node (lf 2483101701) (lf 109962706092076) (lf 2483101701) (lf 2483101701)) (lf 11068532859376786292748) (lf 778319) (lf 9372081034554964132026)) (node (node (lf 11879456909) (lf 15033172047) (lf 11879456909) (lf 11879456909)) (lf 3557187603) (lf 68725987057741) (lf 3244301)) (node (lf 121506572230805) (lf 139100906021037) (lf 1603340847951675428) (lf 3227975)) (node (lf 3557138469) (lf 5704851525) (lf 8523735147) (lf 3473791))) (node (node (node (lf 73735) (lf 123157382692916) (lf 73735) (lf 73735)) (lf 3288719399) (lf 123709085556881) (lf 1153060609606910140)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447589) (lf 123709890863261) (lf 3326235)) (node (lf 1318945) (lf 9298023808193998979228) (lf 860263) (lf 3359067)) (node (lf 56628003282983) (lf 1646665) (lf 1657385143260479568) (lf 11274616856))) (node (node (node (lf 24740957888517) (lf 13087801408) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 120960574963860) (lf 1153061709118554334)) (node (lf 117110136283269) (lf 12416622761) (lf 140202833862875) (lf 3162411)) (node (lf 123708011454621) (lf 17114341567) (lf 7449960491) (lf 3359079)) (node (lf 89464347790445215167578120) (lf 876623) (lf 2056419) (lf 94568469331996))) (node (node (node (lf 647215) (lf 15033983072) (lf 647215) (lf 647215)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3195139)) (node (lf 10404224882845128286226) (lf 102816351084699) (lf 9445746397716005126304) (lf 3522875)) (node (lf 12013887651) (lf 141300197744801) (lf 68726792478765) (lf 3252619)) (node (lf 10994736881380318601250) (lf 7315497029) (lf 8389615723) (lf 102265856147496)))) (node (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (lf 103915460059301) (lf 1827023) (lf 208915598884956)) (node (node (lf 11879587985) (lf 16912449615) (lf 11879587985) (lf 11879587985)) (lf 12148170915) (lf 68725718491165) (lf 3244303)) (node (lf 121508719763613) (lf 139101174472885) (lf 108202919607636519910162470) (lf 3195211)) (node (lf 99517145063587) (lf 117111747322053) (lf 69826438291503) (lf 11274616839))) (node (node (node (lf 22541666164741) (lf 105565599039546) (lf 22541666164741) (lf 22541666164741)) (lf 4228243499) (lf 6107603027) (lf 2089087)) (node (lf 46731190542357) (lf 846777897163571364) (lf 139103053717661) (lf 3522845)) (node (lf 53330676293663) (lf 69823350956091) (lf 7047274537) (lf 3277151)) (node (lf 127004935774371) (lf 114912455614661) (lf 1657384043480219696) (lf 12885426200))) (node (node (node (lf 95117487743109) (lf 116561118134336) (lf 95117487743109) (lf 95117487743109)) (lf 26941189365801) (lf 1728711) (lf 1148555359906676926)) (node (lf 116560313360516) (lf 1515689) (lf 1843297) (lf 3391789)) (node (lf 1008911880453062800) (lf 140200551866543) (lf 15906726059) (lf 3539303)) (node (lf 128105521225897) (lf 1794253) (lf 1728691) (lf 10469531676))) (node (node (node (lf 1695919) (lf 16913031292) (lf 1695919) (lf 1695919)) (lf 91880723694654925561987088) (lf 14832853147) (lf 3293443)) (node (lf 14631256219) (lf 9224227824150620029082) (lf 843875) (lf 3375425)) (node (lf 29139809902627) (lf 9445602264933595545760) (lf 8389501005) (lf 3219847)) (node (lf 129204227498147) (lf 14832771277) (lf 8523833435) (lf 109962437656616))))) (node (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 15906611405) (lf 16980599003)) (node (node (lf 3288473613) (lf 116561655005256) (lf 3288473613) (lf 3288473613)) (lf 97318390276241) (lf 53332555817045) (lf 3482023)) (node (lf 10477894764999764770828) (lf 106115557187757) (lf 15772475619) (lf 3522881)) (node (lf 29140078370853) (lf 680003) (lf 7315497005) (lf 3473789))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (lf 6936768500368374268044) (lf 5436448785) (lf 141304224768221)) (node (node (lf 3422724115) (lf 126458065109076) (lf 3422724115) (lf 3422724115)) (lf 169328347856932) (lf 139103053766869) (lf 3490067)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 128108608413863) (lf 3178833)) (node (lf 99517413499013) (lf 918844288368394372) (lf 1076488969238724782) (lf 1695751))) (node (node (node (lf 79791760605864921497911300) (lf 13893058618) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 1794259) (lf 14093884496544902398014)) (node (lf 46731190509573) (lf 1515699) (lf 9298167940976408625308) (lf 3227943)) (node (lf 53330676293661) (lf 11732417495893935505438) (lf 15638257865) (lf 3514795)) (node (lf 1035923583082487970) (lf 936859236700815496) (lf 1007715) (lf 1695768))) (node (node (node (lf 112711552966797) (lf 13422362691) (lf 112711552966797) (lf 112711552966797)) (lf 4362477615) (lf 5704851481) (lf 17249067201)) (node (lf 1269787) (lf 1531963) (lf 6510223393) (lf 3375413)) (node (lf 2886000675) (lf 1441187619047604256) (lf 9224444023324234498218) (lf 3408241)) (node (lf 8560118009301034107016) (lf 1925315) (lf 2097384) (lf 116558702215196)))) (node (node (node (node (lf 1089541) (lf 102266124582956) (lf 1089541) (lf 1089541)) (lf 26941055131685) (lf 1695823) (lf 17114816699)) (node (node (lf 5436088337) (lf 139651399532616) (lf 5436088337) (lf 5436088337)) (lf 1466419) (lf 68725718605853) (lf 3227913)) (node (lf 10478164982626875768844) (lf 103916399665309) (lf 1603340847951921220) (lf 3293509)) (node (lf 3557105701) (lf 1728707) (lf 130307833036972) (lf 3383707))) (node (node (node (lf 13221666949) (lf 12080242740) (lf 13221666949) (lf 13221666949)) (lf 8707709974640019669132) (lf 101553310987325458780586000) (lf 141304224522429)) (node (node (lf 15944596496403) (lf 138553498501216) (lf 15944596496403) (lf 15944596496403)) (lf 169328347742228) (lf 139103322218709) (lf 3424537)) (node (lf 4228112411) (lf 9298023808194401697964) (lf 1071984270166769830) (lf 3391829)) (node (lf 810742502202318980) (lf 12027628456416746422278) (lf 7449976881) (lf 16912449543))) (node (node (node (lf 109960827576452) (lf 138550948364346) (lf 109960827576452) (lf 109960827576452)) (lf 11745452199) (lf 121510330785941) (lf 141304358985919)) (node (lf 99516339626117) (lf 1466535) (lf 69825498701855) (lf 3424553)) (node (lf 87046200935750735069642768) (lf 106115691405487) (lf 1925227) (lf 3424613)) (node (lf 26940786663433) (lf 647245) (lf 811059) (lf 16912449560))) (node (node (node (lf 385041) (lf 14227767363) (lf 385041) (lf 385041)) (lf 35737416605713) (lf 6241869851) (lf 1157564759124213952)) (node (lf 50031738724379) (lf 105016045559979) (lf 1153045214564942032) (lf 3506485)) (node (lf 15235063971) (lf 1441187619047604256) (lf 7315742765) (lf 3539313)) (node (lf 58827831894059) (lf 5436448837) (lf 17181769912) (lf 139648446742556)))) (node (node (node (node (lf 4630585349) (lf 11543371820) (lf 4630585349) (lf 4630585349)) (lf 11068532859376786243596) (lf 909391) (lf 2072701)) (node (node (lf 10805715081) (lf 15034081376) (lf 10805715081) (lf 10805715081)) (lf 3959840787) (lf 68725987057693) (lf 3326221)) (node (lf 121506572230797) (lf 139100906021021) (lf 1892455) (lf 3342663)) (node (lf 3557072901) (lf 5704884293) (lf 8523735143) (lf 3539327))) (node (node (node (lf 319495) (lf 126455917625396) (lf 319495) (lf 319495)) (lf 4228259887) (lf 123709085524113) (lf 1153060609606779068)) (node (node (lf 46731190509587) (lf 139654889193596) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447573) (lf 139103322218653) (lf 3391773)) (node (lf 18144022470681) (lf 1564735) (lf 7047274569) (lf 3473755)) (node (lf 10846892702916925472774) (lf 5436416069) (lf 1657385143260479536) (lf 11543085080))) (node (node (node (lf 42334217805837) (lf 109964048269376) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 117112082825364) (lf 1153061709118554302)) (node (lf 98966516703364) (lf 1515701) (lf 17114603743) (lf 3195179)) (node (lf 105563922071696) (lf 140200686117039) (lf 109412288176133265261609002) (lf 3408231)) (node (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 2056403) (lf 98966515908636))) (node (node (node (lf 9961593105864873607174) (lf 15435874371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362477609) (lf 14967087323) (lf 3227907)) (node (lf 10404368998033204142098) (lf 138001260044443) (lf 1153045214564843680) (lf 3277119)) (node (lf 15235113123) (lf 106115557171361) (lf 1024109) (lf 3342711)) (node (lf 96218878664867) (lf 5167947789) (lf 8389615707) (lf 105564391079976)))) (node (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (lf 130303739125925) (lf 1958095) (lf 1711436586065690716)) (node (node (lf 14027071633) (lf 16913129596) (lf 14027071633) (lf 14027071633)) (lf 1532083) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 99517413499043) (lf 112713432342661) (lf 140203773485287) (lf 12080021511))) (node (node (node (lf 22541666230281) (lf 12482797626) (lf 22541666230281) (lf 22541666230281)) (lf 7449468971) (lf 5704933395) (lf 69826975227967)) (node (lf 29138736029701) (lf 846777897163571348) (lf 139103053652125) (lf 3178785)) (node (lf 18143888220177) (lf 69823350956079) (lf 860233) (lf 3318163)) (node (lf 11745435815) (lf 128106595147973) (lf 1007735) (lf 548888))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 1827015) (lf 17249067261)) (node (lf 18143619751945) (lf 106115288703145) (lf 6510338141) (lf 3440941)) (node (lf 123158188531856) (lf 17114325167) (lf 16040943843) (lf 3359083)) (node (lf 128105521160329) (lf 1925325) (lf 137454121795762) (lf 13087506460))) (node (node (node (lf 13825851536) (lf 17046683715) (lf 13825851536) (lf 13825851536)) (lf 97318524526761) (lf 14967070875) (lf 3326211)) (node (lf 1286173) (lf 9224227824150619963546) (lf 876643) (lf 3408193)) (node (lf 2751766563) (lf 9445602264933595480224) (lf 8389500973) (lf 3375485)) (node (lf 129205167038635) (lf 15906513101) (lf 8523833403) (lf 11274936360))))) (node (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 14832738445) (lf 16980598971)) (node (node (lf 5435957261) (lf 123158724870216) (lf 5435957261) (lf 5435957261)) (lf 106114751766673) (lf 68725987057755) (lf 3514795)) (node (lf 85837127537679366701088780) (lf 106115557187741) (lf 15504007331) (lf 3547567)) (node (lf 24741763391493) (lf 811075) (lf 139104127639725) (lf 3506557))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488486564) (lf 6510223433) (lf 141304224768189)) (node (node (lf 5570207763) (lf 138552693194836) (lf 5570207763) (lf 5570207763)) (lf 169328347856916) (lf 121510733455517) (lf 3178773)) (node (lf 2214846491) (lf 139100905971869) (lf 1071984270166999238) (lf 3211601)) (node (lf 810742502202319010) (lf 954873085387358340) (lf 1144045712696787118) (lf 14227767303))) (node (node (node (lf 92918464454789) (lf 116560715481146) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 1744981) (lf 14093884496544365527102)) (node (lf 46732801187861) (lf 12819308711) (lf 1826911) (lf 3309863)) (node (lf 35736342700049) (lf 11732696719620923834398) (lf 15638257833) (lf 3539297)) (node (lf 1384489) (lf 1044945627757707400) (lf 1007699) (lf 14227767320))) (node (node (node (lf 918820095555379332) (lf 13423370312) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416605737) (lf 6510157849) (lf 17249050849)) (node (lf 32437673631771) (lf 11585104751532957909034) (lf 12986944728738600452128) (lf 3391797)) (node (lf 11208532131) (lf 175926223028272) (lf 1941613) (lf 3441009)) (node (lf 1400875) (lf 1925339) (lf 17181769912) (lf 123155772080156)))) (node (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (lf 11068262641749675245580) (lf 663631) (lf 16846250171)) (node (node (lf 5436219409) (lf 14227767375) (lf 5436219409) (lf 5436219409)) (lf 3959857203) (lf 68725987057749) (lf 3178765)) (node (lf 88521223397517) (lf 139100906021045) (lf 1603340847951921188) (lf 3162439)) (node (lf 2751766533) (lf 1859779) (lf 1957999) (lf 3408255))) (node (node (node (lf 13221798021) (lf 13893009460) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 123709085556937) (lf 139104127525053)) (node (node (lf 29138736029715) (lf 139653010145376) (lf 29138736029715) (lf 29138736029715)) (lf 103915996995749) (lf 123709890928797) (lf 3522841)) (node (lf 6375596059) (lf 9298023808194401632412) (lf 1071983720075411622) (lf 3424597)) (node (lf 1368103) (lf 15503794375) (lf 7449944113) (lf 17046683655))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 121510330671253) (lf 141304358887615)) (node (lf 117108525670533) (lf 104465954128038) (lf 12913153249393756454942) (lf 3457321)) (node (lf 106113677893777) (lf 140200686117051) (lf 7449976939) (lf 3457381)) (node (lf 10920688686960707141640) (lf 745549) (lf 679987) (lf 17046683672))) (node (node (node (lf 647185) (lf 14228676692) (lf 647185) (lf 647185)) (lf 4362477613) (lf 6376087635) (lf 3162371)) (node (lf 50029859659795) (lf 105015911211163) (lf 1013431976714698912) (lf 3522869)) (node (lf 11476983971) (lf 175926222913568) (lf 8389501035) (lf 3359091)) (node (lf 10994520702001000833058) (lf 7315529805) (lf 2056315) (lf 94569274638376)))) (node (node (node (node (lf 2483134469) (lf 13892943916) (lf 2483134469) (lf 2483134469)) (lf 97318390292645) (lf 1712335) (lf 1711436586065690716)) (node (node (lf 11879456905) (lf 15435874383) (lf 11879456905) (lf 11879456905)) (lf 1482931) (lf 68725718556749) (lf 3162383)) (node (lf 88521223348365) (lf 106115557138605) (lf 108203214782563847118798918) (lf 3539273)) (node (lf 88253503491431971867082756) (lf 5704818693) (lf 7449927727) (lf 196615))) (node (node (node (lf 581639) (lf 138550545711156) (lf 581639) (lf 581639)) (lf 7449485359) (lf 1008921229322191048) (lf 1139548160517701820)) (node (lf 46732801122323) (lf 101716973625493) (lf 139103053717709) (lf 3440925)) (node (lf 35736342749213) (lf 35738356244527) (lf 7047274537) (lf 3490139)) (node (lf 10847144907794593103878) (lf 44535120437257) (lf 1657385143260282928) (lf 12080021528))) (node (node (node (lf 9887797112474236461060) (lf 12885549120) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8781505959783715651750) (lf 120960574849172) (lf 1153061709118423230)) (node (lf 116558702747780) (lf 12953526441) (lf 17114587355) (lf 3244331)) (node (lf 123156108116112) (lf 12819325103) (lf 16040960235) (lf 3424615)) (node (lf 10920940892388331929608) (lf 1695949) (lf 2056371) (lf 102265050841116))) (node (node (node (lf 1433745) (lf 15436636262) (lf 1433745) (lf 1433745)) (lf 3288670225) (lf 14832853203) (lf 3252619)) (node (lf 120409073885339) (lf 7010609527555859234970) (lf 1153045214430625952) (lf 3309887)) (node (lf 8338730055520019054755) (lf 7121298999747529801888) (lf 893005) (lf 3449251)) (node (lf 102816082665643) (lf 7315628109) (lf 8389615675) (lf 11274838056)))) (node (node (node (node (lf 10000343173) (lf 138550008840236) (lf 10000343173) (lf 10000343173)) (lf 130303739125901) (lf 1712209) (lf 1711436586065690716)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 1466531) (lf 123709890978005) (lf 3293455)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 108203214782563847118569510) (lf 3260747)) (node (lf 99517413531813) (lf 117111478853765) (lf 140203773485231) (lf 12482723847))) (node (node (node (lf 40134926016521) (lf 13087752250) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 6107586579) (lf 69826438225983)) (node (lf 46730922074117) (lf 828761849185206420) (lf 9298167940976811344076) (lf 3309861)) (node (lf 35736342732825) (lf 69823350956063) (lf 860201) (lf 3342687)) (node (lf 15503532199) (lf 128107132035271) (lf 974947) (lf 1597464))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 3288719405) (lf 14899888326) (lf 141304359002337)) (node (lf 2214797333) (lf 12953526453) (lf 53332690051153) (lf 3457325)) (node (lf 1335331) (lf 1144019871287689390) (lf 16040943787) (lf 3457387)) (node (lf 6789194545579406164104) (lf 1794255) (lf 8523800679) (lf 109961632350236))) (node (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 14698569883) (lf 3350935)) (node (lf 18143888236557) (lf 9224218816401005428890) (lf 811043) (lf 3440961)) (node (lf 29140078338083) (lf 9445602263833815416992) (lf 7315497005) (lf 3391869)) (node (lf 102816082649251) (lf 14832738501) (lf 8255135803) (lf 13892911144))))))
set_option maxRecDepth 524288 in
private def p2296182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a143674a2580c2111c2eb8a130579288e0d782ce944301d439287790d2d1b9e30086e7111a018450fc2e1143b15242f54a1b85a628660df82ce940b0c940cf8a04942f19a42f34a1585a20aea509c02b01ad284633482df0bcd283e46f81d8941b1ddc3664a0b8cce22ba504c1d906da237e46f86cc8e3b1c741ea4a07827e0da2502c2d305751b9e30086e7140922ee43f88ba940b24ac0304a038a2627fe4ab86ca93eb13ec28649f180c2188e334837585be17a2030c601107221fc450898900c2159c311858913e2208437581930d0a1d3c4f7888d0bca14c42a283750a1d27be1c9853d0a2527860d781d0919700e40ec40618c02018433388af08c61f3a45cc1af13f11b9e3338461115d0dd627d88b280c3180441c89ef0c02180c303884f10fe228441c828f054e1bac342874f00c21fb445c8639065220840c985e50a6227d444685451166055627d85790a1d018630086030c0e213c43f88a1131220e414782a70dce1a0437e837510c603f44ff88af119627841958863051e0a9c37386810dfa27fc45789f70bca14c407e86eb0d0a1d3c21785450a9222cc40484fb031a14441c8840b00c205524ffc14508c222342f28549101227f613a836e86eb180443f88a113121f3c1ba84b114010dd630086030c0e213c43f88a1131220e433489fd0fda031c14782a70f9e1bac342874f13e618e42f4837513fe280623188ae93ff20844c585e5111a0e4c2bc89de93fb22e4190863893f705243e749f9866a0b3a4fbc88d13eb11943e749f3863e19a431c49f18c0e1804427828f10fe22844c4858911ea20824f7c0c10f9d27b62c486388e7306e41674187830e076238fc7390cf30f5433c871e93d7019411749c98baa27224f4c6e90dd61a0c34287830e9e279e30f85c50a1d279618981fd0459278e14788f693c318e431986031195277e298850d0a2613ec0c9818d103a151c3f7477f8e961dfc4eec50f0b8a186249cc5c90b8624e24edc2f905ee184407c49d98292247430c49d7895a115a4eac0c1055906b614e834b05f5069e0d380050359274e23d80f893a30c0c14c82ba939f02340e881d9047e01d434b86710d7a1c940a6804108591a9e03a834909a31a743b086f48197000c065866f0ef21a9a222c4d1088a117a4e6c13306d1272e221845093930e6c22849c78136092c03e47198ce21c641ea49c589f6143a4e1c279085616ea4e0c5f10c3126fe14782ab11e218624dec7770f0526ee2ab85a704aa094417c464988fa1362323c6490b7a191a4dcc5fd05cd26de2e185c90c8926d62e285c90a2226ce46982a48e5f1ddc39749b18b92186a4d7c07d0d7307dc35c49ad8876122c22549ab8b2a16ca4d4c6611241269e4ac85ba8e371c6c1ea49a586160bea35cc35705f11a1e34386b89347197431a49a186b601f24cfc65f133b135432b499b875e20d24ccc1f905fd265e25d89958882114a4c9c34d00f9261617d898505fd264618a8634931f1764229498d866a0daa4c5c42f09ed2626301860507d124ce48a877c86ab0d5403e475392661d4a4c3c65d0bc92616127807c9307251c1b74981833a0b024bfc19d12ed1ad63c086b492fb0dbc4bdc947055905560aa84f692f310041ff863092ef0c9415d49758c0218c24b9c5f112e3160c30c496f8bee186a4afc21512be18624b6c76b0f0925ae1a9865492d30e241c583c692cf0aa44b2c8d30a21258e124807c92c31a1437546bb8d121aea4afc7850dbf1dac36f495d850201f24adc5bb0a2625663b289578f021d2a4aac19b057525062c182151282144a4a9c3c9078e0fe41d449518c6618e430188cc929f1254086494d8932187a4a5c3af0a5525263c086da8dbb1ba43bb86dc91d723ac3a5494791821bf236ac77b0da9251647586b490df21bc0054943912201f24a0c6dd0e9b1ddc3a6493f907e002a49ec8250cd220da49dc8a30cc622a249cc90506cd24de3c5836a926b0a5c15d49338f1a1d8a498c5970b2224be03a83d50d321dec38d492d87ce130a495c2d50bd124a6382836e924f0e4422a4925895e114a491c4bb0c6924863008632923f12b4229491d91ce0dba3a1c7450e85246e4728764923324543b149058c861e2e482878a8eaf1ddc3ab49178e9224563c6878a9227181c2ee49118b2a16d2487c13f06dd24362638640921711042ee4909897618da483c4430bb924163c686fa92070a9c377c6890ddd2406220845e8edf1b9c3c086aa8ba3174430d876f0f1a1df247fc4990c3523f63b785d08d1701d402286970ef21a2a47dc0d1058123e602e822e8d431c5433fc0750cfe1a8247bc185054923d60c982a491e7053c03e48f1918a1e0a398c6870e6123be14782a691d3052447448ed91ce0da2475c7810df923a61b4861b11cf1bf4472c7810efd238e3a488e18f1a1d4a46fc7770dfd2376086810900a603ac07388db800601d4339877b0d31236603f88d7821a042402c80eb0d2619de00186758cee19d246ac50f11a71bac468c76b0e9d233e14782a48e0b1a2438248cd894a12dc1f4472d8f021cb2465c4a109620fa2464c00307aa19d43b9871c918f12b431848c58d061ba2461c5f70c3123063c086e68dc71a5c3bc86e285df0c44177822a917f182430583e8917b054403e48bb8336068c00543e587ca002a45cc4a9097a0fa245bc26f06cd) (ReplayFast.packedGroup 6 0x9ac2dd4ab18b7628343b3415583120552557c5450fd12ab613785ba955706240ec4aa9892a05140844aa78ffa1fdc46d4aa5862201741124aa38baa114a550c87111261ea446d4a5584ca15ac49749e5862223e24e7c59d0a0a15924e3c02f0b1608ba4dfc1f90d6200224ddc2a107c5087e10f821d006126be07b8611138d21fe14882930ced21ee14e835910ef183417c4873808e0282435c4ff11f9219e3108619091a126c2f9871c90a711ec30883e310530a8417f48118baa11523fcc18d0fa11f7644881f903fa001c43747bf83ee07e437c807c8f1b00a4033477b8cee160438e477990b207f400381f90ed11dd609489ba8ee70c444d743e98bee26fa128c41904a10eb620883830759002600483e8800f001c1f4400b90e6002a3b8c87b00151dae3df800a8ed3214c005475f9052002a3aec87700151d663ee800a8e8b21fc005473d8ff2002a39bc81100151c6e433800a8df321ac00543e387c6002a1c5c38b00150e361c6800a87b30f6400543898712002a1c7c38f001519f637c867c8d671be435946958df21a521eac73d07a901d639e807480071cf4001470d8e7a1c322f0c7730bc11b163b986c48e271dcc389470f8ef61c6a339c77b0ce51a463bd86908d2f1de434b46d38ef21b4a360c7790d811c1e3bc870e8da31c1c36846e18e0e1b8234fc7450d3d1a6e3a2869a8d4b1dac35247358ed61da2399c76b0eb115563c685548d471e3435140a98f1a02a22f0c7710bc11c863ba85e08aab1d742aa46a58ebe1552239c73508e51a8e39984728d3f1cdc23943d58e420f52054c6a301511a6e35280a880eb1a7c03a46978d2e01d233dc69b00e9000e33d80028cfb19f400149bb881e273a4d7c29d135d25a620e89ba92a725a44a9468b80661a2a313c4ab0c4d271e1a58a5492ff161c4f246b9853a1ae20dbc035036d06d601a81b4899f104c267439987020e62022c0330089010e0198042875b00dc1d6442d881e10b232dc3590cb516a620e89c688730a6c4bf4417882e10e221bc417086d169620e85a489b3106c26c43a387120e8a1d2c38907490e9e1c483a68b4710742d145a7883a169a285c41d0b510ec61c7850a84a30e2c1d8420784a2081a54fc11313a5192620d8648953b165427d8518953713542784a9986960dda54bc3af0a4d0bf617e80748cb7183432d44d185260a440c58676868b190c2da82630c8216d4098827709a20d1254ac0c111dd19ce33980029527011c0ef4a9191a2144a547c96f01ca1e2417486f38e0e1bca378c78d0de1258e04d8962951b17342874a8b8b9a0aa2544c3fd01412a1e30882fa91fb1e3447e4a8583f20be2358c60f05f107ee0fd81768ceb000c33a86b095071904540c4c708bd29fe23c84750cad101e2028407045529f630d8a7b91e20ab253bc29d062229da53cc29d14ef183c0fe82f894eb06343d94a7384fa0a1403e4a7187261432537c58f0b651af603a86970ef21af2536c59d0ca929ae20d841709e91d862f8861a8d3b1c6438444d189a201d217ec7610d390bde17e85d705ed29a620284be94cf11e423d82fa87530e241d4437d860a0d3c1be4a6585521b3c0e84a6380c606841164a61883a1064296455f8be2157a23bc47714bf11d422f490d8b1e24321a8c35100f929763c1861a94b70a244ae4a5986ba01f252bc5bf0a1d295614e830705f526f6144807c898b109c2dd44c1898a0f6c26048bf8abe0a9a41fc60d13391ba6306883f117d157e37489bd0c35081e2af820694a706640fc822494a307e40bb4a4f851e0aaa526c5f10c8919be3bc866f00051c2e3b9870a8d1b1dcc3464a4b8a0e1772524c2e10585291e24a861a948b0b7416147238e460f52521c44108a91dbe153876f01c5290614c830b058128fe33685e88f03063429f81d88eff1e043bf4a3d895e115a51dc4550bb60b0251cc34b059d28de2e485cd0c3e28d63a7850e944f00e451349f5872627d24b0c9d50d9f25843674a318cd617a2513c1af03ad27e630c8989923616ea371c28704fe01f213dc27b0dc601d24b6c6170e9f25b43a747778aea1862356c7770d5925463008061115221fc450898913f20e6c44686af0cce22bc466c4670f9d1abe30088a10c0621fc03088a9119a1754229860110fe228403088a9146225443578a27115e180c46689890baa114431383a11467046406a4a318c02180c43f88a11312018445488cd0baa28a2357c6011142180c43f8061115223344c485d5146228a44a846898d121aba518c601144e22bc03088a90baa247c517c2b50bd128b64048a2b85b617a234cc69900e928a62008450944f18043e78061115221fc450898913f20e6c512c467111927e6300887f114201844548603119a27c62ea84508e9713ec28b46e791a60aaa36dc0d1057919c60a488ae8c4f175427b83f908a101862eb80610ce2189c16a82ba8c4f0184313892a8d9b15142f2468380ca08b2340c13306dd19c633882d500c119c60308a25064e03f40bc86010dce20244f8886310fe22844c483eb0c0e213c3d785d7057a0334005815f033a059c41082670d0219c430089f106ce218a340c5d713f119c62bc853f0dfa1bfc34086830db61d2c3668211042a143c28981d903a207a4040801909f6015c34786710d8206da512c061144a0acc31385e8944b018416a8a248d0b)) (q (ReplayFast.packedGroup 6 0x14c42a2880508c6200c27b841f086a2d9c404806114b218c432a856714dd2d9e19d8b149667199c32e8803166620225b1c669160d09fe13f884d114e2d9c16a85e90f9a2d8c45a866316c12d8e5b1826b04ea207c430831716de2c125b1c2d50f9a2d8c4308b0311622dce57b8b6c96e3207c5b7c1a516d706743b84b6396c61f325b3c84d0f9a229c41b80c116ce2c1c430827511de2cd446081490dfa0d9c19d8b6a96db11944454b6b916a2a6c4564b678f9a229c41b80c1109a2d9c45a86650cc621844568b6984ea052459a4b678f9a229c41b80c1109a2d9c4308ad184ea23bc19d8ad096cf19ac4568b658f9a118c4534b638cd62d8623188ac96bf001406d4b5d8d8a06da5adc5950bbe19025acc0db02492d3e2b484fd0a1d2ba62c985690b692b8e1a1864495a7143c0e884f9035e14a255ec9190b6909fe13f88470f8e2ba4418828f169e2af442d8ae310622b4c40c81850a6209ac2bc82a50dd61a144688aeb0a1e221427d854511492af64238abd0f8d2d5e4a382a49577001c55d4b558676281a55ec831051e1e9c13a8abd1032061429f857911ee1bac46086850dbe234439a86fd042a144c2dd836f06ce0fd40a4813f0ee92d4e19a858f0ca92af64488abd06521f945a8c0b9027e2cd25a7c6690cce216c451827502920dbc37e88c1169b06344674b0f864e18d2574c8470f8e2ba44954af38d3a0e62574c2d50cd2199c32e885b114622a40a4833b04ea0db437d8915162a2294338caf709e7119c442427f84fe2ba20f5c2150422015c0f587190d1d09fe5798671161e09fc279826b16972c1c40744f395e60304587867104fe063415686eb0e6a234434286e50bca14c457584f3101a21042bc850f1693151427d884a89e72c1c2794b478c7218d42b389110d5d2d1638586929687203c571c2d90bcd262e42c8ae284ff2c3c06085e50a6209fc18f885910760a3c0c68adb0dd62344231885d1686159c31886030c0a119442a898b15c52d0e298850f13de13ec42a854510bd13ce48a818d051e215c42887a10a62030453287810076010401e88550a8a217c27d81b30362143c2b385770ad218c42f786af0b2a177c58a85b90c8223f41a1841f098e2bb421e84f3154109fe31c8ae10c6a2b142c385d30bde1804357828f031a0b64154837f06f61b9412c827f050e0cd448a8a650b4e0d4457a81af08322d062978898967b119442a4b3991de0cec58f4ad1928e0d9a560c007158119c658780c104ea2cf42988b3f029204fc338879f0fae063459c880d13aa15e437588c10d0a1b7c46887350dfa08544ef85bb06ce0fd43ba46718a6209d406088ef0dd6230439a86fd06ce0cd419d80610c62159c2da858f0caa2b443384b3f831a25f259ecb0f0bc92cee36781d896730ca45624b37830a2baa59ac98311dd2cce19d88ef02922c7e4a38368961f2c3c32e8667018209d43388b1e96631c4c43f83ad0552145c39986ea965f06144be4b2d867a0cfc33d467191de230437e836706de0cec3384b2b89f614dc2874b0b91a21442574cb0b15d224ac583882495d32ba4594c92b10452c9e0a4836e95d32ba45794ae5905e2b92591c1890a1d2ba613a892b16461c0439a8b2700c218c42318ae910652c9e13a8b03164b20d4366846510552c8e1b7836702920cd419d8833107201844ce4b21829204fc3f34b0b95e62c2c3338b1f88c62122585caf316162c3a58ec9590b692c6e26c845e961f118c55c4b0b95e62c2c5874b19800a035a58bc46311552c3e32e8667161e09d432e866706ce1bec2318915115e22ac58ac5fd15e92c2e3338b0b08c605e441982d5052e06244bb881a9627118c4194b118ba62c36165852a961719743338b111616151455f4b0b961a2c2a588c2750cba199c020854303b21a143808367161f0cec5004b0d84ea2bdc1d782d5106620e40a4833b0a7e0db437e86ff12ae283457f4b0b90562c2616a85ea960b0b5449a4aff83a207640d780390a560f1c27c83910a212bce3dc8af315fe2c143dd8b0785b217a24adc26b0af2109c4ad4b0595fe09d453a853f119e1bac46087350dfa0d9c19a833b0f9e018431886550ace163c2da4b038bfa0cec580c3670f162bd257fc6690cba1eec3e7833b04ea0d9c37e88c114ea233a579c7b715e62bf649587b695e71ee4334865d0f761f3c2fe833b0cd2197457e87bb04ea1f3c14b82d50b2a14ec57a87930e6a16d42bc8af295fb199c3e482d50f962bdc57dc4610f812be62c9870e95ef15142f54af58bbe16543214af38f6a25dc0ce81a50ed52b0e0038ac295e311942f2854510812bbe2a2852895db1324266892e95d701042a181d884d309a4028821495d32b442f24ad391220c7c55ecad315792b3e0038ace95cf19a432e886295cb0024003875e95c70024003876895c318d430286390b12161c42c8ad300121da2562c84515892b7e5658add8dfa230447b4adb81820a9a56cc57913dd2b5e14d819d05752b165698ac495ab108c4974ad38c6a18e430186050b12001a568c5310ace13dc20f85ba959f002439b4acd8bb2117a565c26706cd2b26004876a958f0ebc1e24ac58c6a18e430186050b122b0e004893e958300243ac4abf88c6221a55ec6350c72180c302858915770024437473b8e76133a55cc6690cce217255bc1e911b52ad60c489c49567) (ReplayFast.packedGroup 6 0x15143f9884b031213ec28787b90ea202ec16a86ef055a208a195c2db0f72199c2568af113c218d416a832a93c321142ea86050c0611442008ac286571fcc411818d095a14c45788567108a317c19585890b0e0ca456187d7088602e422882ad07222a44375432b90460634256853115e2159c41d8667101a0cac1338c6f18e213dc2c6855b0ab231cc4eb84510156033c2ed82ad127e1bac0bb868513c131ce29883910782144c42087510da22baa638caf10ace20ec099811913ae0e4428989290ea131be256866708020ff44eb811909ed317e11181a695e3199c4228c5f15e2211c25686310baa18143018aa308a217a456182b5074228cc3134af1907631946338af118db0b544114af18cce317c634884b15e21ee2634cc6918d70b6c3f94c698a6231a2630cc61108131a627d87b9031a030415686eb118a234437f850f0af22034194890f0fad319e33385e898cb199c2f24c6391fa1b92630c4650f71317e42286330c72181430184b11585317633285e898b71bfc35680e2987f18cc31c8603187d2a0e2208a8298b300b41c74c3f908a129461f4c578c02177262ac58f18a7197432a4c5182f23002627c6ff06c9313625686670c69312e14b82d5057a18b42f44c498cba17a2623c27515d5311661c836e941f283c1b74c4385a60afa620c6030bb930fe25b8ac28c3b187448d85b6987b04ec1b44c3b86d616ec61cc7350e0130de137857d06d630d6473861898670da44a38a94978f2f1c4074b3f85c21a82542c6630bd11aa61508a848397072c403854916d91a860cf829906160aea0e5cb61017614c435085e30cd6198c43088b5027e09d4232888b0a8a22c40e58b3f106d072e09f827509f616542ef8465111602ec35480e3121e00e427d86fb0dfa1c0447089570e6a145c2dc83ab083e072c1c883c48e670db439987008d53177c2ca82750d521ab447086ff0a320db40d78335052e0b3a618cb05106d1a8635088b10a8a2db2350c5310d420e541cb84fb0176226c3d685e905aa0b6441b8861031a04fc13a89d50dda1bac46286870d0a234437f878103a2143c1b2803d036615e42248c2f8212043409680590d221a62350c4fb0d4206342888c2d91a62752350c92b106d16ae28c851703661a820e5c4fb0a2214340e585ab0a311a8635083ac985711442298c29805a0e92408c81107fe2a8a5f6c0b9054d15c62b88bec984f0a7c1c44c2589aa2402611c91d0c41308618c87d68b3f167c32a4bfb8be214c42a2884b0aea13ec30b877d0f061e14470874d0e6a2fec2874c1f9382307648d85b497b715d40c689d50dd6230446287350dfa1e0c5ed4c1b908215144254c19852e0b5419182bd160a06745f54c179816160c60ac8d10f0a1862609c619123616ca608c575031a303e30c88f105492fce2ba8bf2981b0c8c5824c0b8b062c8a359c29705aa1c7c40d8b05057a06745e640f585ce0ba42a880f50d661c8a54dc663153530262be826b13f128c616c8a30980f28c44554c059462206a601c7e9019a1d72600c2d5052e0afa5e3c323178d243e13a890e97ff039c09a8108926316ec2da842b084624c25fec48f17ed094e1d785270a562c6c12983e70b4d2f1e16a8297160a0af40158bc697f716542ef85b5039214625fcc82b0a8a20d2474c48f11d12fde2fb814904ea2fd648e861a97e717dc13a89d897e303b42424bef875e221a47cc26713b10a1e14388f897db13f459141278672049c1b44beb819a21ba5f4c5f711fd049e09382e897cf1e643ed892e97cb099c5934be384c20cf41b34be18e3a1c4c1d64bdf8daa1a625eec507038614a25edc2750b6a2f4c30c862106de0d9c2f985f5092e04e4121892e97b306dc0e94bd7824a2f56031876a83eb07d41134295852a0b9a5e9c27317a3051c1b7471f8fce0c8c40d449d8e3e12725e7c319062e1f4a5e6c7e7019a002a5e5c4970af6185a5e4c40f082a16ca5d1c4ff17452f1e0ce8768978b09bc3f745af922a1c1432185af06cd16462c88516830f00ec0c34bc382720da25e0c1470cf52efe01d818f03b12ef60ec816103ad2eee2a981f094df2d3c53785770e1d0a5614a8676944328842164bb98b6a163c2b24bb7913a00240038770976b05241b44bb386762ec613a8366975f1c2c33d4abb91222aea5d6c3290f612b2630286030f8a001c5644bab8c0618144c54ae195c2203a5d4c0610c692e9e1358275101d2e9643f871c974705f42874ba1852e28525cfc2910526062c33b8b2c95931f14301860515912be62dd8af908561a625cec14506d12e6e3828366973307640eb86c502c206da5cbc0cd0ed52e560d2800a97270cec5654b918c0a03ea5c7c0630e892e3614b82d105792e2e20784150b712e261c6838f0bb9198644f866110ad2e1e36181b6970b0cd457a4b8382720ce41b4473b84c20cdc1b342fd85fa1cea242c43b090a13243514b81825204ac3224b7f882a104c3204385870a0e1c47e4ae38bfa13345714af98b7616d42118af896fb17f41a085990c8529be5a78513072a1c3a13fc27f14de201a5b7c7ff16dd2dee06681a505852de60608b3894df1fcc40087b316f229bc49587f096f3199c5bbc46310052dd62bb871c94df200453787b296df001c004873c94df29bc599c4650ff529be0608b630fea2ccc47786eb0e6a1b9448a87ff0bca))) (q (q (ReplayFast.packedGroup 6 0x684031822f044a156c1044a9d8a8e14b2541c0ab180127f61ed83dd0a0e184c2ee498d8aea14f44fc4961854e1344156493f92c2311a48bcaf5107b15d441e48478b2a177c2ba8641107b24cc4e040df81be1ee23a5c5330bbe16543a5479f8a662a723abc5751319037e195884d0aea2e0406f85ea89bb0dbc2dd81470859037e195884d01be18843c1874d0f121c1429884dd1092119c42085490a8a1fcc42584fb0eae20ec374c14913f91376298832b109a037c31087850e6a1e2436887050efa24543cf88430cd6198c41d884f108e1fcc5fd8275108216d41b38bd317c601042ca8b991659037e26e80df107513765c086650cd6212426e891681bf2e04195884d06c21ba406f86631046213c14b8b09138214c43be8789122a1c1436888470fe609d41b7836701c20cd451181d681bf0d845c0832b109a1e7c41e88430dd2198c42785f113821df406f89150fe617ac423c32b109a17c42a485471082094442584650bbe165454188468dd3120c5c0832b108a2124336846308ce211c420844108a611442f5802d077a0e6c613893f19061ba42ee81710ca20b3a5c0c32b109a0b6c16c82d50fe620ec41187b91702213c331884904ea0524231836f108e1bf422088c10aea276461185c909060a9c055845297030b6441d87b905aa208c16d8c810fe5037e3be8789122a1c143778bd317c6322c0c5817b01be0a9c2e1887f0cf62cb45c0836881bf02bc06f86771911322e15682a5017a037c43f8c89965a0da2640c79f107a210c0c68c810f121c1437782ad054a02f406f887f06d22f4c5964c8186562134635c5f10eed245e42487b908ce2104195884d109e17c42f5853119021524425866d0fe6177c27d85750b2a1d5c48b8640983730040bc850f16931d3c310498d89f609d4298898d0e9a143c0c6882305aa17a4331884f0b2a307a4c6c6ff0f061d9c2da85bb0b1e165420f884f0cc6188430c84830bde13dc32a813313192bfe24786208eaf0cac4268c0b0a1e20340bc818d1046139618b8ba089c713ec60b432b86562d242728c6b0a7e2d8c41d832b1092322c13a87b90292138c37f836e89c72d8c41d832b1092306c32e884f09c61ee40a4833d067e210464582750f3e20f44218a0d0e9a1d5c57f884b0b2a0dbc37d8701122a1cd42dc85df0b2a10ac21185ab0b8a1404576864089c72d8c41d8c1b1082322c13a865d109e0cac424879f10861ee462f86fb0dfa1bfc380891512ae283439a8aff109616542ef8af50c8e16e42e284cd09c52bfe5b1883b183609d427285e3075e322457f4c8b98d61392644c4e505aa208c16d818d0fe5321634b868f00ad1cce2fc873298ff0cf4132836c96eb15a45ba4c7d82f22c1263bc44108a131be2ca8af50c8e17e457647338bf624ba271c2750856138c39985aa8f2314142ee44e586562d8c41d8c1b0cba17ac3c8884f109232042724b47894a114a272c531109616542ef84e519062d1c26388410c8e15243ca87930fe61c1439a827518f9139642585310756094464285490eb61fcc38284fb04ea0db42728c768f23213c4248c811096165442788491902212c2ef833d067e14c43cf883d108631bc3b18c7f0756094464285490eae1fcc3c884fb04ea31dc57484e115aa321e2fd864098ff177c298879f107a210c64184c7168e21042a487f309f609d42dc8ae908562b542d585fb0eae1e443204c6f909e212419a8c811096177c19e833f0a621e7c41e884311c224546428c83098e19042fc85fb15aa31fc13a87f30f7215246374c85909614c41d5874a9907240442384630f7132062a28b47108131fe2e285bd109231dc28c83ab035e0b3c2ed829f1636117c49f87b908ea118c233884710820e7c2284ad588562b5263ec36d09ca16e263dc23b0d4d2cae0c68b2a9837306c3dc4c798a8e179a60dc32b1092306c6374c7795e216e260dcc1b0fe631d62a485e498e7109c2a185b898e3251c1534c6d8af216d261fc605094a18d2562cac51019306e60d85310bc9306e3dc8b6310760cac4248149183609d461f836f0dfa23046364c6f88ce2102636c579101a0c9419488230fae0634634c0b9055930fe19588491836159c61f8463108d306e2f287b9183620345b1883b04ea0cac424814908ce21042a2884b09f631142da858f0b2a213c3578655066a317c37e89570a1e05e40c6882318c30c945824c1b98c2306c4204c6196c620ec13a832b1092151442584fb16461d443a687050ece16d42c78595109e1abc32a83350f72317e0a4836c98370cac5a4c849168f119c3dc4af18ea6145a4aec28906a225741bc4289829e0a241bf4ab585b2319a195c6670bd20b64333832b0bc92a464a38ada8657199c19585e893c31b3c575432b95e2159c41d832b108e278454883250652208c3eb80c7168e1fcc0c682ad11a62ad25a3c54718d2212a55ac53113de143c5a4884095230cac4238af10ace203455a87510dde2a446364ab5901a14c462f8393108215242a287f3156a212a4f0c9e10656211c2988af10ace20ec3338845158a18d440686050c062b0c1fe84f704de04cc1b786fd0e02255c39a8c5f168e0e4c60d4c5f901a14c462f49e18656211c5788567108a12c425a84a10fae2b0c2c3880d13c2318262fc51313be062441182e10fe52a463dc80c103260ab24f0c5310a92) (ReplayFast.packedGroup 6 0x36763d786630f51366e431866310b936663e486630f9d365e41c8caf106501a608f8123012201a24d8c8c111ca26c41534d9585320af2496c3dd1259364e061887e93330c4407b8611137626626c8c27704c62bb243bc34f10ed363e1a682f69b1b165458e4ba9896a2ea26c5c0ab1329362610188289b0f160c0c4895e9b0b018c11748298c1e20a26c1c1f70449360630880f705f51ac62ad86b09aff0a74220890116361924308890708ea0c040ba8d669afb1bbc6524d7b8be232044e0861b0b02121c4974ca39182239415682a5194634ea6bcc2cf02ee093c1af4d7797120f941f186128d7b062c0bd8676829b1af40a64d75852e0af26b9c9551a2a1dc26b8c9ff13dd2946150850703322942555c541155535be23388ac83c702540f14d6d911635ae23287cc9ad303dc0914ce58bbe339264ec53f1939256e0c4895a938f0e844e34d4f8706353a48fc441123d0d165bf8344990709e46414931971624c24adc54312b5271e01489c697f710545fd4ad5881e2b52576c41315d9353e2098d4e9acf176462c49bd85ae26f24aec2d712b9271629d89c48cdf0e043374b81800a2e025f3c7e117cd2fc60e3827e954f1e6c55349bf854226fa5f6c2db0bd52a4e1478bec8bff17fc5f849f5850a2a4a29ac53513e9359616d8cda890b17ec2424287863a0a1a5f5c0d117d5273e30489ce959f205c5674ac3908a2b0a66bc60f19ad1e36201878c971f0c445c781249ac70d9c1b78337029619ea6aac8a1000e35522c8c43b087a19f42c84d6182de07122c8c7150e460eb42c84d5f8a7609d40e84d5d8d9e0a926adc1fd05fd35662c386329aaf127c25580089aab228400487449aa70b6c50e49b585c2255468a8744843715d44da402180b600bc010821b042e087417d80a10816044407c4d5186963542549c1a11525354614e82ce9a9f13245f04d4d8af2097c2da4d4b8cd217a26a4c5791a8625644d54209841208a26a3c29d037a0d5c1674c5988a231642294d45859e176c22f4d43832615e467b4d418bd611042a3825106f7240458d83db08ea30aa140c37906f60a04479493392662c5269fc507037614a269ec1a3001534ee640832a91c7238c28b4d398c1a0d6432a4d1d861a347269bc149084e30ea373c57903261b9c67b4d358b7a1862699c0d30ed52bc657885b29a6334c42ed82be9a63066c0d1838c9a3b347430c4d2f88822d2622a84530722120c5a4850c9a5b115422983ff074934ae0de835d059d34a62ba8c1519f1349e2ae85dc83cb0a1402381a103c91ce614f8738937b0a741a582cf037a26f46824d258bbe16542ba8533165216d419a8763059e23840d78cea9a4715d424785b51237246c30b490d875e2a5c486845e8b37177c19e859b0c85105e1fe84169a4305143d84b298be215d45944d1f9492066c0d1876a9a3b17dc06f49558536255268ac0cd1a29346e2ba8c1e9a33306440c4d1782f233da68ac1a31491344e20083a89a23343c1378ae710c1343e40f865d1041343642d826f1031342e18c8b8c9a13217c137881c9a0f15d46558cf89a0b0c1c47983769a070a7c3b44d01875e0f1a67fc85b0cd2229a67ecab9115933ee32e85e699f315d467bc4fb0a66143a679c5750be233ca67ac5df0f3d17b62a485ec99e7185c677c5df19dd33c620e841b0ca533be2ca8ced8efa2384675c4fb0a661462674c26f0f69236e0a5836305ce058c11888da83db1c740f6867a99cf134c305865699cb1e1439a877d122a14cc2ca89ab09c21902292c52504a12c7e58f82ac99c72fbc3e48ce188ca228a66fc0f905fd337606380b90f8d2b062f88a46934b0a644d247e38fc62b0266dc5470bd5336622084ad1855335e3038611176d28ee1cf8a3a91f70c8c47d4cd5831a0a4c05782a899a7172c2864cd1835e077a667c5950a31333651a8972909b12344264ccb8326160c15285c90c312a2e2288453072202ac54585108cdf19bc38483989993144428783f30731331e256896588a61144055839112ca0ab2662c6c50cf5330e26a845e846708dc11985189983060c0ca887f0ce632fe05982a6997b0a9465dc5cd0a2132e60c18676996f06342894cb5875e14b22d4c35306f616a41bc45738be615cc30c4cb38cc628aa658c5470a920942657c6630bc92ca62998b28995b160c4064cab8e9e270252ac2790af62952654c2df18b9329e1c88039078d2af60688924817f2af432140b1816202fc3394c97891624ba647c0ab01c52ca657a85951579262647286ca909b17d430d432b8c3618641fb84870e39037e06f832b1651210613589888eaf0cfc650432b81be17942988c8f05b61fcc64b883b0f720cac426875704ea21040208c9c994b0ab41528ca3817a21fa650c6990cf619cc64fc87f015e0a9a64ec575031a1e0436588c11937255c64cca8d05491d5e06f8c991092179464782db0fe6325c41d832b109a1b343ab884a9933325c41d8c8f05b61fcc13a87b90656213406f814906de1bf44ab846710821b342f2884b0a6227162ba818d1389325e06f8b06931326243104c9585b631e2649c2c913392f6e29f8bda992315d42874c8f81be17a24dac18d0a2626d460a4c8d831a0ab2645c53f031a0742644c33d067e24ba640c56b1901320e1328a55125e32062f9861897f716642c9892e9733109c29c89aa9703)) (q (ReplayFast.packedGroup 6 0x7e411b8221120b0c440bc82250dc606344124221846e0c440028999137e0cd404b81f9120a027c110885e920b00144cc8311069626fa20bc783138108de0028999062236e46e789bf012e08dc04f861503f2105c0bc887b1b89105e19a81f9044a096443d8dc2846f025c00289990ace0c440fc89bf066a09d404f823710f62c1452883a98516370459488388517063441a4237862200144cc80970ace26fc19a817914a1088643d8dca837708940bb8247051502fe37588c511a21e0c4ee409f8a0e070c327831103f202fc1508507038605dc110881102f221ec0dd8097013e08da1a6c5f1120a2ec211bc575069902fe04b88111b7208dc0dd831103f221ec1508507038605dc0bc819d0456159c05f834d900220243fd8cab13dd08de28381c30c9d054e4088db903f200144cc83110dc608940ce8153069626fc06d840702490706120823703a5054e1888005133207e437181bb1b7220441158d1303820a8443b809702a623cc0a784d9082e012c1a682570d5226fc2c785d50bde0fac1d48ce308bd0ea61d48a57900214a623187b2875308940bc822b0ace0ea43cb87cf0f8e1ef429f848f1a46185c3be8783122a1d345a78dcd1b2216fc32043a988c6119c5638884817f159c18882f10c9e02fc1d389f710b50e9e29f81f914a20cd435485ef0c3230443c185cd0e9a373205fc825106220ac4f787510da2311c3db409f90220c44002899903f236e40ce819902da05e404b822b04b21b8c43d85750a7e02fc41888390be20ea4124828b013e193c4188575000a20ac1d389ef00121d34307876717710ea60fc887b04b214540cc819d02f229e41d48bdd0a8a2fe46b88dba817f07e443d817902da08ac29f857504b2066430a80bf07522f742a2852914a20cd435485ef0c323044501c7830b9a1d34287452990b621541c98a02817f21ec29f85750c1e29e42b283350b1e37542da85f10eca02fc4ab8a56874f20c42ba83a71056102c4f7824b890625b204bc31103f236e4125822502ce025c178c2d91aa1025e0028999012e36dc0fc83111b72092c112819d106e294c403856710c209d417888b110f6169c45a42f185e200144cc80971b6e07e41888db9049608940b681671022229c150887b12d214a42a28d6c8b4f14fc6c68b2a85e300140fc83111b72092c112819d1022335c2038b59062236e440880051332025c6db81f9049608940ce860d19ae101c2d382f107fa183c52981671a26229c3e6846511162bec45e815104ae012c1e283af0b452bee456891188c61f322d3c00501b6048a125c005062226646dc80971b6e159c1108dd904b20c44618853f03f20a840c6824b03a2376c0d7874d02ee1d9c28388b110f6244445a424b831a1b2c4ab8b2b0a1e22c427c8dd6812f204418881f91b7208b41158179033a066412c86e3012e229c3d6889b10f220dc40388610a7e169c458824b10f622d42ca8afb066a1aa42ea85ef0f9a03042328b310d922a0647089150e962d6c1d58a809663177c27d81d9177e00f45988b2c95f707e41888db904560964371886115f61bec1b34afb862236e40fc822d045600144cc8199100e0a8443d88b50bbe165443c87ad02da238448a8ceb15ea191c0d985ef0bf2131c17c87730aca258c03f809f00120fac57688ad096613ba125c24b129721ec28545a7862236e40fc822d02da059c2d3864f8a8a252a2d3c097102235b445343a98496169a04bc1f91b720c4411586e3045a06640b68811000a2664150860705f209241458097013e193c42d86330c6e197425e83a9001215942858ac713ef2cf43dd464f862207e46dc822b0c0e08b415082f912c62044002819d16b20c440fc8db904561b8c303822d03320a8417c82490516027c04b833504b205b40b38811000a266425a84bd075200242b2858f0c66193c2858ac715f627dc4544afb95f61fec40084611005377e4158ddd88ce20ca57dcddd1bbe2bec3e34ddf8a7e317c37d8701122a1cd432384e10b7137764518ce30f9214ac2328545110d376e0e8850f035e13e40bb4b5d96ba2cb26eccdcf100d375e0e181769bab218c528c53f17621dfc37e41bb837629426e9c2591ba3165468d4dcf94e6294a6e6c22b044a159c0bc850e9b97371c4318dc11071372630389229b8f17c457a878f12ae33e26e2c8071012341c4024dc390122ca44024dc197621bf44ab89c49b7f09d43f84dbd84ea200a6ddc7b710562bac3f84811888220426dcc0051332019402e80090c1e1dca6dbc5890b0e002247dc19d11f520460028999054220446d580090a12183c2ee4db595ea20d26d9c53f0a6620126d7c45102261152408c81103f200144cc83111a5a36bc22884b9022620a40044daf83f20c441508005074a10041ff84030d0608ac0b6896302420bc42ee481183f200144cc83110d5226fc30388110972019405580d108a20e442008683045605e40cc82590dc6280c6d788070f9a222c41b853f188e1b2c4608957151536be6d787f10ff614f46d68db191a60ab26d7c53f1b5e086c3db4daf9b5e1b2c623821b105536be4ab8dad8aea144a501c7bb10aa21843fa85410aea280c5754dab873612e422841c182ce05bc0e08aa500f936a61cf80cf08a9369e01783889b4b02e409f897c98f30b8463c4da38cba18046d0c633080a18d26cfc6631041) (ReplayFast.packedGroup 6 0x5e420c841d035234a40b3816d168111a60b382f0874708741604011802224ac417401180222c1c42c421f865602bc35e401190d21e94206841b083a004445086590cb633c419a88450bde1804147889d17621bec37e86f11182239417482e7119e0a9c30c861b1902058c0c580a30af611b446440118022087c13a85950602205c2ef834d113a0f5c581836701be1bf466b89570afd0c0649c8add06cd087e00885950a7609d41ef83e107ae0cec06f821f113a335c3e283010b6a159c3198313062a205c3f181851b490c0619a833b01be004410f889d06021f140f383d719ae0cfc19e82750f4a10343b687650dc21b444ab83a308d200ec2bf8817030a083c2858da5190915fe18986330ace2caa285c57f11a511a601e87c4874709d43c0421f8022086e2ca853b04ea346a045c5f10ec61d9448a88e50c8211a430d401184ea21a43d2840d0a7e087c2f8821b0aea327460889f90022005443f808b1659087e44c818d04ea0f7c1f083d7113a004419a833b067a0cfc06f8cd7043e1f8c6d287c4843f0a7429f827510d21e94206807907c20f5c18a89230a160bec17c86330c6a224444a80e5153e159c2c687bf043e1b2450684850ece2be210fc27507ae1e046458039035e087c5308545074500460c6827510d21e941b386fd0dfe230450682a5055a1e046458291052624e400886730b322e1a4d0c54511051ac620c841b0d622682268c4d113a92ca60c282ac963b12d418a863895f70c3c15e4acd81a2114a54bc1a11b09294635e832a93df034468549a7883610744d349bd92ae14d2180c29d0c0e0f7c17c8301062a03e237ccb05034a067437c49b386760da2144c3df07c2106c1eb841d0bee17c41448ac2934f0d4c32c49a19202224249ac2d31269258e4d9850e920b068c37c48d384ce0614108440991ce2702144c65b11410a0620c841b1201095e0c68b2b0493234c46741e185b607820f1c18d13662caa0edc4bd0952002208ac2dd12a901a61508d650512181c18a8069022a0f5c1f0885905c619a431986350b1a07e414182ff02220dfa08ac1db03c6045443141e3937a076c412885110ae1e8404f880f10be181c18a850b10ba165416d82490e7201fc19a85331a86168c6a4874904be245412b41db85c619a41404069851235940ed863b0c0e0c5428582a103c618dc25d84bd120a01a428482030aca102417c4905912a2244358c4630f89078e30383150a16078c1eb83e10d62106420d82a1037216340fc8acd02ed1ac60cc858c8a17199c25a86348813095428541e3813e26f42b381e305b6287435841e383c601a415086070a12242a0f1c09f062a181c4de82a11b4212f433386370ace102420089050bba05c40b6817505f211441b086b1000a152406d812502ba258c0f14905937a0b6c50e84410d630d8435885330b2a24141378d0d102614d43a687671036109c4d549058a6616d43b28957120a168c40c85351025241641888298a6a20aa358c81d106a342445288ab1112064c4f7853d084e269a0eec26f0b4501a604f83150c0e26f41508005001203dc25482ff00d205d448380da83b70a243038a97013e241208ac607152e0c54150865d1b4618cc31a84b50952002410186b11052268408881150bca17a42a481db03ba294254bc41d0836228432e8652920b0a2418a86071aca2414459865d1b4618cc2c6820310f5294621b80a0920b06e44de82a105b60b3c19a8359107220841378d4317361d422d1c5790b450a26482828910c124166b288b1137a20dc44e809f103e0a841b082db03720b3c1ac8904937b0c3406e490590c209bc2bc88b50b2a168e6a1853316390a2644e89bc85030c1c14489930501095e2118c6e8493351c03e4237891e308a110c3670377239c4b941538a8a2a5a06ec2e112a9027e04f8311058e025c18881f910f636e40a983dd0b46092412b8259046e0cd435485ef1b9e36cc40882e514a206ec4828483044226fc094861b0f121e1437786d10e6a0ab40ec81d1171603740198089047e1a9c68387ca837707e418880051b7221ec6e7815304ae20441ee85a3049208dc19a86a90ba60a840bc822d0376101404d8b5894a320246e98804920b096430a8dc5000a036c1108133024908864828220937f20d441c85751333363467b490586de0e9e37e88e50eed088642f88630442209212bc31103f236e40a98237066a0f7443d85a30492373c04b861510220894203817902ce06746e2825716be049409988bd074e0ea642d87bb08c621721d3c1f9044a06740bc822b0ace09d461183a9091e0e9c41843a983f208940ce81790456159c1d38832846f0c446dc81f91b9e21ec0a983dd012e168c1248237058f06745824237846e15d41634237862205e41128259046e0ea448242c78c2a371452882c6929732ac595424986960922163cdcb10bd09260fc83111b721b8c112819d02ce054c2038811000a095c4798b58846f09646e142218aea169a0a9c311000a26640fc8db9001226fc284860f02a608ac2b28249013e252a0a9c3111b7207e400289991b9e26fc19a8097054208dc11087f50dc621dc0a98225101220140bc8dc6844336e40fc83110442067411286e3054207e4002899900121424110819d02ee0c444df8db9044a096411b8097054221ec0e182c710c6349442f42219b72)))) (q (q (q (ReplayFast.packedGroup 6 0x29ae4028d531111297e51185eb17da19c43fd4a238a8e15143fd455f8abe0a924b3c4410b7e170c4ca845101560e444b346718d7e0ebc58644a38ce2128c2df85bd031a14fc46a85750156143c125c24b1329128e251867114be0a8c31d85df1342288c1d98a6b146233f45834a6b90c22174220866714cb12b408c845094bf19c431d84a30bbe26842338a2394c2288c36684db0cce297a4d0c9a110bd288e53085450bd60b645114a6190aa2d8c4454a2390aa094e2208252917f02e445f41d5835e1bac34281d493a3119c44446718bbe274433888a505b2118c60349a196c622c2338c9d1134219c451888a28ce327444d082d90ce1268606089d108c6288c4d08a5f11ab16fc2e1818d0a7e15d446a82a894bf10bc4564a2393a21194518888693ff0b642f549d18946177c42f885b139a21742178b3c939b118c42d49a788ca2afa4d0c6690d9924de29f850e920b1bac46888cb8b7e15e429f8b228dc700443714627918a120c52e455d8c2a111633685e4885f15142f582cb859600441d784450a8a14b4295855d0a0e0e3c003839d085e0f0a251c7ff0bbe16fc2e184a30c4e22c413a818d0f4a0aa449b86eb11161a1446883af0a8a14fc3c08ca70a211e9605580c10f49189e25185df0c4e232c44a88ab0cce179429885bf0b86063415486eb118a234437f850f0ace18c43038bb301bd232e05580c11089189e44a81c70b86189c63b8905114636f40608ce3031a14fc23282a9110e1bac2a283c70d0a232a482c62718ee199c2f286cd0a62241249bc5c305521b3c62349058cce16fc2e1818d120a2214060889d05521f7c37588c511a21bfc2878bb30ace2c7406f4905831a010413a88a0910727fc6234627872216fc2e186270182063444148b988ca221a313c391112a0a8c2df88b90cce179436685310232221413a8041031a1e044ff85108233247c66c802d080225e431380d5023218e245cc8a308822654055802d00160a7c28385dd0c0e2b44424489991722ec2251c5df113224144588275113a1fac25784b30946229c5db85050182170c0c6853f08ca2994445864f835e193a482c4b50bbe199c2f28905113a2abc3ef4905808209d42f285311142071c44e87f89143170c6ae81d8913322544568899113a1f9c25d8ce0913b170c05c8c71121d22660e388951b7a177c455863b110e2fbc2a2818d0a7e226452f8b1a9133170c2ec84410a56228c0d780c114c922560a4889184ea0634417488385521bac468853f0a2121a60168c2690b32654067838b1afd21164ca88a4905f170c5ab836e8fff16f42e18c1084a71afc12947c5914e1fac25c84a7176d1efe25d84a5096e1f8a3d2c995114d1b262df8cc88d7f141c2ec83af12022c6c23a8d66851314d44ac85b280230a2416d8011113a1f142f48667112a17ac144854908ce220a20ec6c51659106e13c8bd0881b17e42fd8be10e95052e0a5815b84f20dba008c7bf083620bc0ad88590022107445040118a6613ec2ba815b00221e9420685f11382177c2ca8d071ba21df4609819311c22454047823316b62bd4098827a8837106c144819b1209106e2ba828902b6216417189d1108a17dc20d85310a8e152444c88830d7e22842ca8c13084e28c444a46bf82b6216420ec665134d106e0ad88590512106617185ea832f000c35f8196851300443ff428184de15f460f415b851215d430c87830e9a00443ff815b05a61b2444c853309f61434140889107262874441415b8f7e056c42285f70aea18643c487050832106c20e8869112a198c32c8a6b066a2732434c82f02b621142fb85750c321df4378828f0f121c1409387850e6a1bbc6948183032a14cc43487a5081a270c3e28b270df30994650441982b62114450833b0831056e0ad86f9066a0a7445086c91132177c2ca80110ffe15d44e0877d11c20b6c40bca2319d51efe36488988df3056c20c46c980221ffc0df854714c1106645085750be200443ff8419083a27043be891515ea22640df8a9c8d6315ec310465b8af6126c31045279b260ab21f0ccc5036d01e635e887f016e0a9a008c079105e004443487a50832103420d890111221f1435888950cce19ac44e8bdb10b10f7e303863687af322c5d181b680f7120c3b0407980220f7c1f083d70d92216413a807b00f22264293889d064e199c32e830f0fc622544508845028a15fe19d89371629149e03c88990a7601ec364885904ea00443d2840d07be0f841eb84fb0aea37444508663112a056c42285f7182e34a430c89f9102e05e40c787890f0a10ac21183230e0a1aec39a87e30b6a12540a2859706d62a0c617415b8836107432d407980f61b2442c83df07c20f5c03c881706460c9418587e3113a21142ba85f70c321e24382890f0f8901e603d86c90022071c20c80790836149c44e83270cce18b4187815b120209fa293c1890af214fc364885904ea106420e82890c32305c60487890f0613e4368874d0a5e149c28981af0a8a074c1db888280f7071c37c807b113a0b5414b8b05051215fc15e407b8022197437c86c9038e0f841eb858d00f60b5414b8b05057a00ac0d4816902ce0b3c1af860705fe2a7c31b46c98d920c5c37c46c9852e004433288a10cd222742f8866b112a0b7c20c841d102e09ac29f8d25182e302444c84f9084e2684293457f8056) (ReplayFast.packedGroup 6 0xf401d86c901822b6c37588c511a21bfc23180e106ca0cd439088b1039622b40c688cb0a22078c3f584d5133a339c40f83910ace1754304845f176e0efc03284b308151c8646286ff04ea0d9419a86eb11a21a1437686870b8618044ce87211156224c24181e31a86322c2b38577103608fc3198329185e1f9a390c8c50dfe1bac39a82750e4225d2364c03b007a00cc2e188a7111e2294300818d03c60a942b385790dda1bac318863310321a1c34288d109060ca41898c8b0d921f9406f81b30e1602e45ff867a8e43159c62a46c18a621a744e381db0b7a170c28a85451822046436086950e411b0613a86c1008222860c688a08d8316fc2e188851116030456d818d0c021bb437588a10d0e234401e803b0a22143c46583950ace204c02c86310c66120c19487df01c2043234ec2db0d8229ac36089a90d3a0b643d2c5c3155e217a34ec9c70bca26a42a583b30d821104298844703b616fc2e182d91342215c428886103c6063430087a50ace15dc2b48579198e259c31986ed0dd6203c637848309760c4c34388d10fb2037c28880b902820434084801901da1a743644baf896e262a535c2d90fe926a64e385e508822ebc22089c70bca15140ed89a9100e1fec30087f3095a29aa4d4c18d138e17942a285310d82076c2e182a50dd623444d4846718e1324625687f2935316fc44588551196143c4098567063e26a2638c5bf05b231bc430850f0c02159c4634c6f85b22172313c5bd0b860634152862712cd1b0636089c70b7e170c2f28c318a62240e2208902975f14c42df85c3120715d469a8b490f1202ac4814b5994d61fea5a9c6eb118a1cd437f85b916a60d9a448c2750b860524593882f0dfa230415380af16b11e964e381db0b860a9c15280b9175d1b0616d86c1138e076c2e18891054e0a9405c8baf115a1fac25787a4975f1c1c5f787f891231b0422389c703b61bac462868511a21cd437f85e50a6230c43d6889b100e224413a8bd3176206345df8c8b0272311c364823f175d30c63008c31027e31bc2b38c5504ea09bc3f78bef0fa1315630083670b6a0cd462a4c6f8c62231c25d8b20986318041b783691b7a09d41378335118e1fbc67385870b122dba614c18d188d1b060a489c703b6170c36082a7054a02e416d87f90e0e2fbc448880697df180419489228e0f064c0c687ee8d83052422389c703b61b9437686eb118a23843a188d10e6a1bfc1b7836904ea099419a85e505b614c42df88070c02314c32b858f098e2fbc2d9850d0a1e108c213801d0306288c1cc88050e121c1c36083ad036a146a5f7c5670b6218c45f0c48309cd271e16d81db0cc6199432e89c717c2087c45682cb8ffe200a10fc21f05952f8608c89cd1b350b2e2318800843f16f42e181490596118c13a888f0f4e21b44ec8b27105e15ac37e88c111ca087c15342cb914e09d416549c783b6199432e85bd0b86271c3fa8bb9982221825afc46710a9271e0ed86630cba16f42e18b5f0ffa1fdc3cd8803100e05242ba89d91a6a096413c826f04ca1df43c487ef0de21c143778369054e0a9419a80ab017a02e43fc81831942049c06f829d0c1a027c53b831105f61cf407b89c7000e12e422b4b9b88ce1fea5afc1db0cc6197444a87ff11592d6623385bd11021e8c43286bd04ea2764593856b0dfa2394195490588ce222a0edc11905b6202408c81db1042170c48288f683b70b6c0ed4b57865212ec31b898308a216241d241db85b2076a557c57503c5076e5578119101225440ed4a478b7a291a0edc7ff1169004600881da813f004404f4b41802236da598c0111aad025e0088096902300444084b1d802234124aec01112b923ce00888f2800f00440034a73802229ca004c01100110d46008835094b3004452c435580220d524c2c01113091dce0088772932700444c9407d802201f245ec01111792abe08c8aaf116a2c363ff880895bb118c4544aaf8232218c4048ad1155e0ca456e87ec95f3223423288a895bb046444e880895a304643338895115d2abe2df85c30c66159c0c6853f12c52a762c38d5488630474092847b01f5101e0c68c90879701941128407005604921cec049073a10c41e543a1819e0e8422b4a678022299c54e4a9f802229e454ec00717112a0e00f845694b70c546e4498388a200b422948bf8022296a3f9c45108a625e461444a38aea304a23ac26f0597260c56d41198232128c2ef82cb100a229416d847518ce22c42ba85c3138223c456d44758bbe0b2c455811908c62292165c4a30232359440082cb085e2cca165c4a3023235945bb8800823304642ef84a3088218ec16583b30fe6201412882db120217a423a84e916351fce08c8483094616f42e18d650fe612b42578807117e1f423f9cd650c76177c25182cb094629aa08cc5df0946265405585c30fe6046440282db0bd2199c54188b082331fcc31d85df0946265416583b301560a8c08c85c3153e151c54e4119888211443338118953f170c2f28bed0cce2a764038a838aea0a9c47889c08fe718ec2ef84a305960ecc3f9880505b635023f9c5df094626542208451005a18ec16583b3074a100429e896703261fcc2a38a6b88ce200a3f9c4a3132a02ac31d85eb0bca2fb416c866d0fea200c3f7814916721fcc52fc31307bd0b2e5358a2314be17ac5f682cb0ff5)) (q (ReplayFast.packedGroup 6 0x35861268d609adb099c1b74d5d8652228227ec6f111fa0ba417584fd066e2f7c0f84d5784e62cb26a0c137028619ea69dc6bd0a4f149c15248db91b60d9a69ac9571979348e5d98d21928e233a597c267165d2e4e0c28b92814b17c4247861b0f121bbc3be8915054a0ab40528291019219cc33b8699165a13345264b93919e251c5c94d13857e068c6964d0585aa28fa680c4a709722b923c8c6030f21178628385e099e303444cb4ceb81a62e22673c81f063a1faa02fc05f024932ae00380090ed50f8601a83e098e7123c4b74a6d8c1229b2629ca350c3110be1ff84be823310bc08c8b0689eb13d4203c3bf04a1046621781190cca101c5ab4a47916a177c4584407885e199416c86690bd614c42a38a4702321f3c20387b2948f04643e64407880e15d4655491d828a24745234bad862618ca5a9c81b0b0e2b422e1c60118a507b62de85c305d20b9c07580ed01ce19dc0f646c18112075a2f0c1c30a5510be21785e105b61b042f44a5d8b0e2d04003876a8d83197431d81190b7e170c3e68d9917da14c42a487c103b615d423087890f8e1bbc22082a701562d22313c7c70bc7118450e87c08bc310bc2f085e30c4e135433181190b8618046328c49133a1ecc3dd86c1066a09441df84f504ea29d409982a5105f251c1b246278bc613543318c651892338c29186c08bc310bc08c85e10f7620bc08c85bd0b861ecc3e487cb0f9a29d429b82a50c4e231452e87c6905f04642e1865d0c021ecc3e487cb14ea078c2b38633023209d42bc882f175a1ed252ec48f14b9178608c87bb085e178429885450bc619745a945e1885e18ec28a85e1130e04642de85c30f861ef43e487cd14ea0a944788d3a96a7180408c85c30f661f2453a87c1054a09d42138b5291b704ec46d4c1d983a1862586c27518e520be0a2882e885f10bc08c8d6516ad2c2e19d80de8fff051459c45e382321ecc3ff87cc885f2c342f181190b7e170c3d98b570f9a10bc3e08a750a820a943138b0a961b178c08c85bf0b862d5c2178c650f8214c453a8b0d054a2c2e3e386eb07262c2a2f1c11916ae178c3e786cd0f821eec3e487b30b8609d453a82a50dd6231439a86ff19cd178e08c8b570bc604642e187b30f921f3c3dd8a7504ea0a9437588c515ee1cd437f87c119cf31cc31e8bb096af1f3c2ef87ca92cf11045ab45e38cda04643e785df0f961eec3e487970f7a1f0c3d985e30b7e09d44b387c719ce1a144688a750a7e1e04288803907220e4c68087c099cf170c38086eb1762052c15382a5165a02dc35e496782321ecc13a87cf0bbe1f2c3e485e30ce21f042a18a7512ce20bc25d8d20968b2d141cc4ce38c02197c3294b9b893e2e6a670c59d0a0a14ba5d4c65f1751336667088869993079c1124cc7896e2b42653c0f715a1328e22387bf0f892a7e07b8a9e99270c5417d4c71888236aa62ac4b7186312946aa4b9b89562cc4003838b12012c36256896695a3001c004800a94a332045284aaf80120e22535c0091467001c3ae44078b7e101a143c2870ee5282e22b89c7873e0e221d0c4b90741247e32f891e935302fc152491f8c02135422084ad123e260c31a8a3309e1268636381b692d71e04070836492071834481492380121c6a481c29d0bb9076e2de87768233076c08c85e88b5316a44b548d5911a152440448a18d5e248a44ec8a3096a1f9244ac8af096a1fb2448c6350b0e12a455d47a586d2328c37e46c98b0e2dba165c24b1b35087e50e8b5e82330b2c08c85bd0b861b2410f87a51275087e10f81db0d92118c50e84f28d930b2c2df85c318621b223d2cadb118a1e0c3bb42cb82320b2c20581190d3b118c2a642cb8232076c10f82cb0cba287444584670a990b2e50e854d09b63502125c66b0cca22ba10fc24b043e1a7433182ca8d3b092c08c8b0c843f1a74332824b043e2d7c4488b9a8d3b087c08c8a248497087c08c854d04961974482424b8232202445a8ad115cd087e0ed8119043e3674125854d0d3a19943318d9b10061c86449887117b51a762a68d9d10fa227c40488af0cd62f6c431454d8d3a282c45a424b823224ec2f585310a8a153412586630c4e200a2a6c54d0d3b197433188ac843f118c0ed869d0d9214c42a2824b0cca087c3d287f4843f18542df85c31206087a125c1190b7a202445488b30aea23544e280ab04951b260ed85ea8d3b046420585eb0a62153432e866510c22254403454d8232202445a8ae7031a22743f684bb12cd102e454865d114d076e16d81da846309bc59341db938e1794298869d03b616fc2de85c305b208c442d885710a21e843fa80c115b61b9437686eb0de2238434388d108ca063442a850f0a2215142b3839510be1e944658b4f10c2203c30089750c66120c19483130fb2037c2318bff10ba1354360899d0ca60eac19a8a590b1e0ba4173807f0a3603b411c892e8463271c2f2869d03b617042de85c3081620040608adb0dca1bb446286f10e621bfc3c1846514461fec231880309aa1b041df84ed09ea120c099844b072a08c430d8806846313543cd87f70ffa16f42e18601133a194c19a835906ba296406f85a500fe12d417382e90a9a1f441b2823101ce03b4497440b8ffe102a360c4d508be1754649440b938e1794360853104ea22844e385e50a960ecc13a85310d3a076c2df85c30066) (ReplayFast.packedGroup 6 0x83e0c68d228407083c00687c70406228a107c00d0f8e228c5da87010e6a1bfc50686fd12ae230437d8915100209d40c682ad017a311c442888f10da14fc6458ae9035e083c57a8643114a163c2a28cb4841f17142fd85110a1e15dc57942018e160e62082c00d11461f1c40c8d0d020a0cd419d833f067a037c14e860705f60be407b830103ce228c11886fd129203f40a4888f0f4e061459788d30a16083c05e8567190a0f7c03f84bd1286080455d4105801a2064686810501be2c0c23ac8a51aca2e4c400410585ca00343e388a3020a0c06400820388ce354c44241918b922bd445241059032228c11886fd11822524686888f10da1e9c0c283010b26166456f8d85194a0a4426486d6801b003408287c903220c4c1948849067615b20c8c81b04de064406f83150fce073e0c98da483232a5419d88c50dfe22da082c00d0f92080c19a833b01be04140ff87e708ca221c6a988031b7a05fe0c68da4820b0cd419d80df0c0e0a7417d80e5067a0cfc060881b04de073c3f38b211b4a11d41b7817f03220a4c37e8aa10d6a014408241cf903609bc19a833b01be181c14e82f903ce0cf406087a910e2224c07e8465110e354c4018185165e0ab40a380e10dd62cb433e86850d8a00040c381cf0a7606da101c00d04061f222b6cb2106d21bec37e891511822b6c4ea85c915ea22ac6b2856c8407119444387ff0dd6231434286ff04051ffe4ea8d530adb063440144859aa6200a101cd530405089e2c381fd044d080e4018dbd12d507fe3038e0f013e0a7454f8c92801b118c00640978a8e06fc0f0405f899a2fea006c0970676037c0068313062a1ed43d88cdd028a2cbc6b4400d8676037c14e8607066a1e5c3de87c305f603940068a7900be1ec466e81450922042435b86b5118a1bf469d8d6881b7354c3e0405f8c0e383c07b8caa801b0cec06f8607053a0cd417d80e50f6a00343d88cdd028a124408486b50dfa09bc1b7400d8f6a0cd419d80df053a09bc00687b305b60b3c0df85a30f950036303829d066a0bec07b80fd01ca0be40f387970f7a1f0c1518485001a032406d876b165e080c0ff8133002232ac02f807c890b0614137867d02961bec37e848512922304108850b054a15b45d2467d830a09bc19e833f165a21fc47b86eb0dbe083c2858c84812f254c04b832906261ec437987b8812f025c33e87b88de733743ff467d8cfa29d437988ef0dca245453146f38f2e1ef43e180c9016e1bcc3ca8a628de70a3c3794a638bfa385a4d0c4bd095232aa33ec5fd119e348c37287b3122a385a04bc7970f7a1f0c04b87b119ba05142488b9d0df61bf448a86b511821cb408682ad054e005c2e485cf05220a4c4db8643089619f4264859307ea1c8a04bc9531342298c5eb8097015604cc1b486fb0dfa245446082a70b92385a4d0c7970f7a1ecc53a8bb104ea1bec37e86ff122a230450682ad054a322c06480b70b920a4449c824100062bd44d049538f6a254c70a87b89c2f2bd47094e1597261ecc1378b031c2735943e54d698f660b6c2f1495385ca1ed423087c112a606146b44953916e1bf446086fb122a1e5c3de87c3054a17244db8af509921f2c4a98e119aca1eca707c4bd17ab162431b40978c0e185404b86370b12161c65580f717aa04826b4cd530f652f5e3038615012e18dc5eb85890b0e0574655805d1ad1383635e887f0549298e30a8097097a12a4655876b0b0e07f45314dbb8e0a1bbc1b78cbf1b75382e09b85269c1323d44788972968f110c5a340678b0e0c4c0fe897f044e0a140334cc191b6110450e890109b20f6c2528c2a8a4f1a6433d8cc10a4d381e42d83150652037c6868b0291b732c42f546f38e0a1bbc37988da955b14f42bc84271559381650e87de91b717f44d988db119d380e0d182c28827105420986468b4716542d14e0184fa360a6ffc87f02fe0a925cacbcd172a0b0a6fec5750a7e185c3a78cb69bf7255c28948118a1237da1d0c8110622176c2ea8443071a0be41d081fd000d37e6200858c9bef0a844894df5828a12546f8478b973a1e2c58a473397f61ccc321497b864e0ca440540798be2123c30d87890e0a2f8c377867b00f202924a9c275159625ec56f83010dfa0324148887f0b32164c4a486d78dae1c740f9850a87af14fc2bc8d4307ad00be4a9802f078d37ce2fe80de872f063c1cb4cc7894a331a6f8c8ed0ec100a601483a49bdf099c1104ded85322bea6f5c29912250e5e1cb851088f7027c38d442f80c6049408e803108f610ba6f4c3931025379e6968de5805e11526f1c8ef109e027c594882083bb16540ee4de18932372c3c4876098c70a3c63149638b9217144b14ddb861606946ecc19d1aed37564308c17101d374e189880a9ba309d46924dcf84ea2c0a5d7c4a5175d372e38286ef1a7525ee0c2897b159537264588dc91b953736185881e9b971e245604dc98dde1c143d58875112e34ea3dfc4470f221efc2294d3b9aae32fe69d8293197d355e5f18d4106d2355c1b74dc789f614dc6054dc3861e0aea6e0c3f30cdd1efe3df87e49b7709cc33d4db999ae26126dbcd21136536ae0cc8a7303bd366e6a188209a7b066c69e4d998336068c3b44d938336068c4374c6398c6233a5d6c607175936363c589b29b0b099c1b386fb0dfa245446089b711ed35fe14e82f9059e))) (q (q (ReplayFast.packedGroup 6 0xcec424401180b618ec1b08447001a20cc05288ad18fa0042052c56d00b60b1c401863b06c2111c00688330f92044c05242c780b60d8431d87c9088e00344198491058e1b5c40d81c7154222b419387e702b202ec3ff4aa18c760d84223800d00b620cc3e48491058e1b5c40d8267014a25de1b386fd11ca15f468e4971828e1a6236bc3250646029445642c780b618ec1b08447001a20cc63e863b06c2111c02d8491002222b42f8891100b618ec1b08447002222b43e48491014a03f400688330dae016c40d863b06c2111c00682c71065244656586fd11ca25c236bcbcd0a1512461b0863b00b61f24223800d10660cec424856d061e0c2c18688ad10361f9c59085f1092115b631d8361088e003402d88330676212414c833508b51246133849917e9116e16a8b050a160b3c01581670015016e31d8361088e003422d82d500b6118c24843a9858625541d444918bc61eca02dc46300b50ea61d487ea80b71ef455087cd0f2e244406f85fd15761b5c0bc8297160a30044bb83270ada02ac3da87b10df61bf40a28491122a17fc35a810d00a2015402d49119542244436b4abb8dae2a8455d4ac58532370a55dc33b01be0b54488c29902f20aec187891095430d8431d8447001a116c16a86150c760d8451f4a9f861a35ca524c3230576292415e4a6386460aec15e802b1bb129260158b6a8daf18ec1b08447001a116c23186d705c2178a350c29906161a8415d82bd005628160ce873c93671a844aa87368daf0034008845b0f9a1ecc24786d7066a0cec06f829705aa0b3c3b087890e0a1bcc3d8814506de099c3da830b0ac91bce186850b160a059c5cb46d780221f34247800d08b637d43d886f305aa37d436b87b08de71f3419187610f6a239437e8aca8daf0a5c15d850b172e06746f787b488b7118c3db43a9819a1dc2008c3a90dae1bcc00880fd02b2254c09f845b13231c846b2881b115609bc581836501be1bf41878957160a15e468b4953866a0cec06f82970c0e0c3c4a2445b817603f422d87ff81fa159418788490bfa04fc401826706ca1bf435a86fb122a1ea4438861504fe190c24187ff17fe0434076805100aa2fea2b2c50b14262c1222dc2d5052e206c19289771426142a008c6f30dae1f9c19380110227037468a800a80231bcc36b89530fce0c9c14b82d50a162c145e6816902ce05b4167880304ce1854089835f00ee09540ae827f0bd2004431286290ac9044e193860705fe37ac29f85790226116c4cc8637115625a429749538fce0c9c40d82d512a525ae14b82d312aa2f3415e495388722e524a2c2f90a162c1401581691711250e04d815c922f1f443f7809f019a1cf247bc0dd1492068c0cf8736801f003c64247ff86de251408447338c6a181c5624721852e2812379c46307511b5e1d4800d162515b6192836704ce1ed21d4c00d0f6e15b41d446b985aa2bda33ec3270a1515b619a833b01be0a5c16a82cf061e2bec15d816700561daa1d4c00d0f921edc23087c1143e1ecc1d4867d160a0b5457b8327061e1f2c3d8878b01bd0ea650f87b30f921e5c3de86b9072a142c1938325061e0ea43d887b501be1bec37e85790bfa24542ff89490ad91ae650f87b30a7e142c19283a90f6a1bf42bc8dfa8cfb14fc13a82b700562bdc3e589990af21ed40ce876a8adb09a402d454f8dfa0d9a285c29705aa0af21d4c32519d20d9a006c00d075112f611f851888eb16244c5432b80be1f62101c85f15ee215202fc6071321016e321805f0c89003602d800d0f8e228c45384750676037c14e83350be2223c43687a70cda12f4195880105b60b3c64a81af0aea080c452432b84ea062c59389d90dfa15ac46088e50656327c35e44bd867a0cfc2f8888f10da1e9c25e8279165a329446287831af512f659389d90dfa15ac46088e5194a0caa23acbb506031bf44728c6a83ff360456840a58fce2c84050c4991be101e62f886e5118a245437f87830c860da45f18bd313821d8409c869907ee153c245870e80b7003403c80df0bfa0cec02d8b79152a118c0a381390dca231444988710f5222b448a878312de2df45e5848b0e6501e600680a1066a0cfc19e80a500f219b4456829d03fe0b6c64a82cf115615d40d782038b2a33b44e041ff8f5221c444988031b7a0646082817b031606444e087890e0a1bbc5e98ca0832303042bd856b02fe1bf45e98ca1125e231424587830ec105fe46089b1054e122c5d241058be203044ea897d118a051c3c187611796320464b40a5801a028419a833f067a118c03cc66d0f861ef43cb87c90f9a123c14e87610f121c1408287b3029601e4052410585b6325416787cb035e33ca03cc18b00f10286006805b08c6016c33688ad0142200c2f88c95122e22aa050c7a90e41016e3e487cd0be2123c3b0877d0f1224543828af5176238443e5400d801a228c3e3805b0142037c08286f30fc9041645187c7029226cc37d891516ce0ca423a881881430c4c18a88191a1a073c3f2405b801a228c08287e500b61bcc06f405b8fca056445187c70c0e064419a829d05f607fc35486b902fe200416d8a1d10de250c07c8a73008e016c05083db086d05fe13a817e83ff206468681ce83231f9405c8b9d0dfa2304156818d10021f945ce86fd11821bec48a8d6503220a9a082c10504060cd419d81ff01bd) (ReplayFast.packedGroup 6 0xe1c3d84247872632dc56c8567175a1ed201fc2750e0a1b446e58247007e1e020c8c80b05ca181c5d687331b42161c0c84387896a017a0c8c4a115c905fe00880790cce2bf2044c1a5148101e6044880702fe0e1c03c81ee811704e45e04079870e05fc044880700f2226c43c87ad0a2a063429f833f067a030413a89d50116064437286eb0ea22cb434c86850d8a29bc6458bbf0bf610ec0db887f10d50e1e0bf8089070e01e21e7c53f0e021cd437f8a0d0dfa255c13a8189154215e42c78ad2870f20dc17ec2d516e505fe04487cc81171c140bf408980f2022404582fd0fe20e1c3fe87f70f3617c42ba89c10efa1e2448a87050dde190c1b48adb13aa166409c8147052206546504387867e0cf42ba89c10f121c143778adb13aa0a44149819508362a9a180c05b0fde245c52042fd85aa023657b8b32811717c413a808b0a7e02320f7cbb10dfa23040c689d483af1e2436880e103ad04161c083870a19022e082808a838b0b54582850b15ee05e4015814d0fbe11ec409414d9ae2311a082c089020a01e2058c53f0f121e0c3c286d10e5e1d3439a8bbf03ae2e8c2dd803d11321a6424b8395016219cc21e844a820b1454079c57504ea17c430c87890e0a0dbc5e987830e9a1b4419e853f174603840eb803516b902263e180890f6503262f8877d0f1224543828643149a0d9c1b48599025609e40a640898112022e13a830106cd02263cb833f067a09d403c801109b604143de8de10116125c2bd8c23029a022464e408b8a7e1ef428a82fd019202dc045848b03de23044728c811c1a1c72045c01109b607146f0833f067609d42f8861b0efa1e2447287050da207bc045836f087618fc04486a3177a19d407942fd8f7a17c428a82fd091607bc4608af303160ab20f7c01109b6071419e82750dfa1b2c0f7808b06de164c044870f177a2e1a17ec61b0f121bbc53a82ac83df1bf436586c106dd07166f085f1048e1bf4472861b1902122c6444105820a0b543db410586760cd42f880790f6e037c14e82cf035e1bcc57b82750f621f0447f85430f121b440e88179160a06240524079838a01e440387ad10f2226c45882d5106e1f342ca8275020a0d9c49c8a90820b03042ca853b04ea064459681ef0dd61cd42da85b907de04120f7c4d115b506460a38bd3007a316a082c01109b609d429d859501820cf419f818d055a230440b4079838a004426d85f100f21e6c3fb87fd100a165416a87f10f6603040828af50f2a1e3c38286ef11ca26c41b38369152a2f2c2458265027207ba082c5f1067a0cfc0828279165a19fc39f819114aa27043be8915099e2d6a0f7ca5504f21a6436a826f19061c3c3be87890a02155437781ef05222b6a0c8c0c10916064453e4105867e0cf406085950be204141e784970af626c430e878f084a0bf45ad4105867e0cf408280c11232051c1b786fd0dfe2bcc356801301c5246619f833d020a16542f88b2d0cfe1cac0c88c890ad6320460f87850a721cd41a6c42d0b6d0646060848b0c361e243c186ef0e5e2b6c4d6801d10fd05fe3778bd315b62e7c4ea40798be2071416a821b0f56225c43a88350f9603040c88079069a2ec44ea85930dfa062c4728bcb02fd064613a833d067e064244cc03d0082288240bc6cb0eca2bac0ec85b9007a2882046cb7f12322e2a045c275183e15ec2b58de10022136c1b78247011a02242dc876d0eca022c368871d03b2062c35e80b715e507160e28899100e201440b87578fe220142ca88070be21ff43fb879b0c7636cc2ba8dc5183e27040ca818304f209943be8789122a1bbc3ab8af4902f16542f882970aea18643be88e1122a2bd419a88169133071444c87ab112e21d445885f109fe29245ed8834960311944444af391ca32040bf4a498fd209d4524830d0646037c40e833b1bdd292614b8b050a16300c0ce8167103a0b3c19a8220814304fc0504899838a09d458180df15e6292441b80c104ea2c0c06f829d113129262238a4915f714ec2b64a49853a207c0898a490ac92bce14e8dd089ff243c47388fe838b1ecc0e287cc848f09d45f18bb106de0cfc0a641c58f9613fc13a853b0b2a2c0c06f829d04ea1e5c3de87c30f6e37841a687b1183e0cd42b3857d059e1ed404f831114ee07146bf81f7048e184411580651955107620e81b49133063415686e5118a238437f88990f3d281613a8b0089ff0a5c3d981978f9a37443e540c58a7a281205ac53d0aea0e4c47f84990f062814397874d0a1a172c27f844b018a02d40cb86771a8230da574ccd308952b7e4b9858315771e0c3a68534937b2a842bc89bd0ec92a861378c6c940b0e4c2ba8c151b590e0e1c183870a2d26461d685168fff122c30d46d78b2a14cc68d468b8aea14d22b6c1890af22662248c7d103461d62163c4fb0a6e2c8a0ddc1890ae22e8c0e9821103e600cc5ef4113861e3732052c7b906161ed202dc05b033e066c0d1873680b71fbc0d28a048023016c008863b06c2111c0068833014a22b43e4832716420b1c40181131321029602d863b06c2111c00688330f920044052881b037618ec1b08447001a016c41980110f920b1c08980a5116e206a089c0a51036224c19d833d067e2124187830d115a1f9c59085f1093202ec30d87890e0a1a2435d836f021a09b402980e308ca1a2a052c30b0dae)) (q (ReplayFast.packedGroup 6 0x13bc49784831662183c3dc879f01da05e451b82e8885f14dc27d85110e9e186a0cbc53709c500de28a8615052e065a01ac037006a1472017c02f02320002017c08d10d62c4c04680010bbe00bc217886a8193199c064442f88ca2fe463242fd827e243c5e2836e83b715840ba83b0829b06240a641c582662fc2079c00700122e22046c86b005e000416a85df011a319c57b863d157d02366338b16805f000408c85df011a20d401780499aca1fc2017c001011a046441b8275005e037c19d83670dfa23940ed402f811a000408c886b0b7a20dc27f87d501e60a044058311013e07142ef8835088e18f45fc882b075e2c443af877300920f2401783c7086a0274016842e81e700044358119011a20b441b85df01e507160008119011a177c41a863d15ee20aa046c86b05aa071417e8d6501190bf60e282d50002177c4358805143a2c020e2c0010c760b5414b85bd10d621fc0e280df06760bf457b863d0fbe222c5318281102518f6232886a838b21fc43582d515ee18f40e2830d0a160334232888b0e360a0404f8812838b21ac00085bd10fe18f417e87eb05021f4c185857503890bf627f82fc8c7b21fc16a886b15ee0a5c19a82cf038618f4186850b019a119438d463d90d600042de887f05aa2bdc44c863d04ea1fac3ef85431a35226627f8b6c90ff21ac16a80010bbe16f431d8a4709fe2922435c00102321edc16a863b10fe319c3e4846110d521fe44c800102321edc16a87cd0c7621ac14b8b570b7e16f406f833b10fe0a0453187b49133000408c87b705aa1f3431d886b16ae16fc2de889910ff1ec46b2887f0f6522661868b0502f2031243fc54311fe1e0c3a6857514e121ae5ab8af70f81019e4bf802500cd0e561ca857715d1205e18a83130fa500861ed80208e7f103c39f45c184d62bea007c033001d16462e08590855f0abc6ed44dd964e13723cfc29f1af11cfe01988988de714cc4cc46c18232318a144c5390511019e1ee8066801f02040074675813e2e3a30ec5331a91116e14b845a8b5f0ca470742278626089a2b6c4ad198d045618d81148aab0a6c47d4029880600a2268c5c9054d133e1878dd2816f02dc245c293054d10ee00c80588287050c1b7442584fa01f20adc29102b510760a3827906d90fbe0cf832312690ea63be85af0f110a0613782208323165468d8275014105fe33380798f961b343e040118cce28aa000c0790022199c51580008193374c0c840b585c21eda03cc079019202d40008d5316d904ae09c8970816b032405a85750be200044e0877d0f12245438286ef16fe0a043218a4d06d21664095817e85030cf419f817f9aca1eac43a883513aa2b6c0ca818302b721fc650808b02b502d605a80008193000416d80c90f99058638286ef06ce0da413c82651c15032600080b50002336c3e540b5838e028629985950aea17c44e08d070dae304c3be827904ca103c47089150f3e190c01a8161083901e603c8001016a0004064817f01be0cec2fe800105c202843bb877d0f122454382864306ce163c14084651aa622243ef85471a7e0c8c68a871a85030d8466d8d088193037c2fe82e10b2a2d9c29987950f1e1e4c38288e50e6a2d545508777103e1fac0cf8323075102d605a8a1f019105fe6b288b0819311946b28888816b2cfc17085950a6602d450e817e816b0b8454f830d050234544d94079800201e406f83ef067617f400082e10546071c00884db0f9a1e5c3de87c3041e1f2c3be80c915ee24543e08b7d01690fbe5b3878f11ca17f4107c7770f9901e61708b3f00f22bdc3e687b5041e1f2a03ccb3f00f105fe0bf888b1026083e13786d682ff05fc3f58adf0fa505fe2ca817f103e17c447f8575157505fe29c89bc80f31f343e087b515be384a000c001002201e40bf84250fe2083c46286ff0cce1854223804301be2de45aa813309161f42021c38700860e8e3e887ef0e0e09bc6d2420f8cce2a544ea80df00861c1a0bfc0010f65010e3038313175a0fbc2c3863509422dba000c0430002083c06f4001802201e402180010cce05fc36680110cce0e1c151827507460a2c6d287e8874700443338387074609d40c685a71b4a159c5d687d2874709d457d404380f200440bf83b3088e010c06f80110cce0ecc123855a8087199c3038387087618d43198da1094213440c88299099e161c0038cdf01ae0e8a000c0790022199c0bf86cd0766000406f86670d9a1872000cdb30cce0e1c2aa856d00021f4c3f48bad04ea159c2d34001831a031c15688c50dfe1bac39a88d10d0a09d43c08c8b12fa2e2c5f180330286350434686c5008600041cb84fb036d15b613386750ada1fa233ac185018e0ab437588c50d0a234439a86ff07af099c0c281d1006a2e2c5f18d570d8a0f5a30ecdcf0f9517ee6e7881c8ab7373c20d45558cce181c1c3843b0c6a18cc6d084a109a2064452e84cf8b1a156c26744d18ace082c133858d0ab6133c0c4853f1332106a267c29919bd10ee18783131b7e202c29f856d08372fe42f2417f8836004403c843b02fe06344ea88c50dfe199c13a8bb31b4a037c1c387de891712d413f447b9b9e1fa221ec007124510ee20d882b084b00441238078883711940bf43ef896227b2123c667125505fe008807902fe14fc33387970f7a1f0c3e08a751a46037c12387511b96) (ReplayFast.packedGroup 6 0xcd419f833d107a1fac6b2829d05b602e445882cf035e33d43ad87050dde056c1534935806e24d406f833b0bfa233c37289151333359457a88b0926b0a7416d8d651162077440f83570fd602e411482ad066a1b9416788e1117b06bc67a464780921ab444580370abe35bc2a0818d006e110413a8c471b4a1b2c3f588c112ae12bc5454357895e191c04f831106ae22f403e805d0ee224660678124907b0cd419d864701bd1e4e19f833d19411ab62af8049006e18ec01f86ad06f609446b28b588d5b012401f87930d5a24d23c9c55f00921e4c01f85f1023200dc31d883d0c8a131c48082511aca1e6c3fb870712321f4420989228f2700fc3c9803684db25cc13687891afa19ea3c9c9350d5a060c0ca879293130e4463b4979900622ac16d8a18926b1fec6b280a11111248e0c18195027e02e41b486fd1182239415389c119022134149877a8f270cf419f85f1023215d4050853d13821df43c48783122a1bbc3a68b7f020a1e4c65087ab1aca1e6a3c9c27908522632356c5750a7a270450189a88c8f0e8449a4229827e02e458f419b8eba027c40e40498abe00dc0248837088218ec1b0829705aa341458485e9157a14c43f5813f0d5a201c6898d651962034c45889010ee2165426384e901ba066c39c81b918ee0cd401483a50c8e10043ca87930e0a1cd41b58aa104b2207c089892304511ab6584853111160104356497184ce283a4b4c0d30ee11ab609f890f04ea1bfc50786ad02f2323c600493985b628fa49ac09f1269216604f8441126a216453c8d00926b12bc47bc45113060e22292c29909c70c3436d42af864623da024c4e30abe00dc31d836101420abc682804910690abe22085f10c760d8449a8d650fe2149419a82af157a30dc3cfc13f0fa10abe16a82970fde0abc069873d00b6141c0e18b0506161e7a292c2d50bd22c2414b8441059e070c292873d120213a44c1493588822014128883505b62fb448082970bd214c42638d1309d215d40698c7713821d741c8877d0f061ce448a874d066a14342df8a4c924705d43cf49179a62344a271c4e31056157c01b863b06c211046828abd08121f7a271c0370436157c31d8409122e1f5441a84e30312202c6ee8919888212bc63b898307120e94613809f13f9138e2718036922f157c22080370c760d846828abd0aea09d427189c102f206243c48b050fa61c141858b0b06cd10262ba8409121d0dee220837a8d83260c06a456f8be210bc3b083910f1211543448c8e8abf1b0408c8001114e00fc24ec80101423594452446b8b9e26a42af856f08d6127247dc88511f3119c451489985860aec14d8bea90ff160c47c486b8b063332360c6c110d6177c43f8883805e20c243fc2e119b600bc452486b8002221429e8001114e35940c888a48d8300dc360802f1062229c40085f1031215d440c8c190fca1b2661a890e8d831b042df802f110a229c4008575110624da360c001110a229c40084e38aea21ac6234435867a2d72210c5fd0d810f5e2c78aee82ff11043f940b3895a199c5a389d7154625e436488c6807f063443f4037806e1edc08c80010f8e00fc3d980b30f9a18ec061c2db18ce3302059c421007f1edc44c87cd038e046400087c714ea02cc69187b9053a00fc25b84a5195611043c8403f838e29d40598d230f72181c14e853f04ea00fc3e4811900021f1c3e187bd0f2e18ec06187c10a8a05fc3d883150c6e25a45ee8773141505fe0a28dcb06de25f43a886fd0156230422b82a5072232ea061cd230f72181c29f82750f92109c06187b1062a18dc2b385bb02071db43b286ef1935030e3e484270a7e09d43e187bd0f2e05146e5836f0eda0afc2dd81030f6902ce0e38a75007e1f2408c80010f8e1f0c3de87970f9613ec29b817f09761ec46e587510eb61db4595851107e6051413a859519ea25f458681b10166030c337417f838e29d413a81dd1a461bcc3da87b90207159c52f403f8cce1794298811900021f1c33384ad086a136c0e387c30f7a1e5c53a81030f9605fc366803f1a461d443b687b90c0e296c18987f30f621ed42ec84e307ae1b3c69d4103838e29d421a87c30f7a1e5c27d89650baa18c42b38b2b04ae1d443dc87050dde1b8452d8313055a1ec43da8cbf04ce09a410a8b2d02060d9244cc8990f6d19c62a286709133071c53a887f8be214fc60885750b9a28d44e0486b931227023b9c0cf0ed500de16a80368c7b14fc0c48579159623ac289452f968218da271c7010e6a1bfc506853f04ea062415f8aa103a21f042c781af15dd10d631a86390baa28a456442bf8af2062437e86ff0e02255c50687350a2607641db85ba855f0af415782be806f00dc017863b0f8e1ecc21087cd048e3302210c7b31c2602862ef80a0806f00bc01b87c70f9a254c12387c908421f2c13a8cf10bd62bdc3d885310f82051421384351a66312c4ca443588721ed42bc8c3a8843091c3e4829704ea110467887b1028a15fc3dc8ac51bda0fde4898607041f05b46754037806e00bc3e3820f0f9503d61fb80f4841f185431d83611a0a09d42f88615052e18ec57b87c10a86346c2ba898d041e163c2c98599083e1084214877d0f121bc4382843508bb0afc2208de6886b1f0c3de8797052e0d8406880d30f621dac0e18507059e14bc220833508ba17741b58133026e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c0088037100620cc0c68dbd1a46369406f83150fcd044e0c687e90f3213ec29b855f00f725943c4807a81872b0405c8a7a81672c4c41840438092010c2a4863b00220d8422240438c7600441b0866d009200dc36680430502201c4588275031a17046e78da5103e037c18887ea808718ec00883610cda012436683b30086037c495855b0fe1010e6d9863b008603f41868333106e1fc46df8189137d010e31d83610cda24ac6d98833106e36fc41a87d5123a0642008c2fd00220cb402482fd0cce1b3401b81130086037c061832903e21e7c05941f184ea06346d2847a818707c4061881c80870c4c18a8043070f1c1c13a8da5102e07743f4432d80920bf433386cd02260464000803706c2229470381dd0fca2064238831301bd0bf60248d53009200dc08983b30502226c43c87ad100e063429f82751a46369406f87eb0622207c2bc85c1116215141e78bb117a62f8c19f86990cfe1cac14a87510eda32dc2dd83ed09b90a560c686ef0da233541528187052219ca140c03702320a8c1b085f10502037c196833b051e082c01f87fd0f3615d407a877717060d9c20e877d0752099434c86f1122a26a436a89b90c86060c5dd4281807e1ff43cd87f7052a1f4418887ef126a0a0214ac5f10eee1e243778705027e248c1b78c7f067e09e4293426d8be20464000886d111e1e9c3bb8789093a1c142af8bb08227012408986670d9a09b441a85950a66004402483b3006e1fc42ad80df06260c5426787d5154230e417e426d848e044a0f8cdcf178a2c0a089c26d022606ee41b80491aa617c43bb87830e9a1e2436886e10e0a15d43ce882d006e1fc46df890f0a7e2f4c5f186d706ce1f545d1833b067e20f421a81bb101505f61cc851102fa07c414a4113870e044c06f80370092148440f83230fd62d5437d891516ce1ae445845218092287c2fe833b0a421e2c13a88b7874e0d9a3c5c7d106461fba290c5fd006e0e9c5aa43878226037c19d804906c2082c19780d1147a0e4450f826f06ce1bf44ab88e512e6201c2bc853f0312144a089c049061a044c15f87eb04de1b5c35c87e882270c2c01b8049027e0db408984091aa61fba1b6c0491aa60124137836f0e021cd437e88e512ae25cc40385790a7e062446f85bb1542144c01c841f0b2a0e4456388b084db220c123888304da037c19d803706da00bc45387e506460a0440c436d8bfa00bc5aa83a7114d09b6136830f11050cce15f87d50622202a15fc30d06161f4a136c883061609b4441830d005e1f92136c049006e0d8407e8333143e00bc45384091001056e2fe80e7099a26dc17440c984de15fa061c33b0326348445b4049809218ec06480c3019201240ad826c841f0c9c68a80dd10dd0716017800c82b700dc024824703890326064803700922d6433382470fe2046400089ad1001003641881190019032601b80c90092056c10780df057e0db44158887031a254a1b6c2750082119c4b38832857f14fc31d81c519e20afc44387df0f16222422082d5052e0dec58485e90a4217743128c7711ee0e4421c863d10250afe678846704ea0104590836d141205e415f8c611035083e10781c5070e24e423389611065083e3038299038a11046f588f9041e379a47cc30f160907164cc802f11f1056e02480370cce056c06f8247038a26b62208a64838b136c0e284651331056e63386670c760b544d6815a933300bc442400d8c7600344184967831a150459d8b4c838b18544188471031a22740e28db692a705246db40b3967236dc05580b30e0d24e641587df031a08a2064c049006e0cec06f86070c7603244a9826d088225c419ec2db1981073e13781ce84db18ec1b088830232004400640c992a603243fd882b023206340008885070e09d449c40c992a60cf419a815b070e03241368998870f110430384bb12ce0e1a4ccc607088225c44b08998935b181c22089710bca0a741bd89130a4209424ccc60708821fbc14e83130d52244c17d89d31acd258629e827512c125c63338c9092c3010459087bf831a283a136c4410c0e082c13684bb070f0c5447b863718ee37dc2848df884db11040c9853d04de36943e887990fb61f8402085c1188e0a7446f87e90d961efc04588c101562582064c26d0192377a0adc63b06c2220c08c800d0002199c1c388010fca06340ad49399b4a1f7a136c26d02921fc42a0804111bd09b63f888330a82010433388df070e04fc3ea425d81a2245a110c973032608843c4825d04da1c145e144178aea105a491c923045124d619e833f12e6064c3c4826d0e0a1bbc1b78ca50115237e0c489708d7b2414456438581a6002a07ac471051e04642f886fb070a03d2356c6110bb9138e14e82d509c511c609f80b9167103d6147833b023217c437d86fd0de2245446088e505d2293447789c112de04bc23880af01e9191e08c800c8abf1c143778bd3165a134665286bd015e25820b0c02f1001056e0178275121e221446f8aea80931ab43238807009218ec1b0893880931ab432388070092157c01b8935032a060c0ad80df0bfa0cec3d68879113635944cc88b10f2a1c143778b03083a2e0c37c415b8d5a01242af8647100e24d40c9881f006e056c3d6887911360d5c3f5813f017205841b487950dfa266446084d082b724d40c9881f032a1eb443c889b006e) (ReplayFast.packedGroup 6 0x1c64393868f03e225243b2817c83e3084c108801700ad077611d82430afa1e243c286e10e6a084c10885b7002e0fc402b86910e4e05f6232806a80db183440487ed061a26d2035c06d04860d32022c17d09320114035857d184505f6022806b06de1bf4472857d046e18642f7800d02f906ee438819110f905f614c8335128a0c343f681910fcd01ae1378045866a05f403586fd008a08d41b7406b8176003423181dc808b0b940be849901760cd4006846302ea077437e836f008a1e2435d8109021a04b404286a6808b003419a817d0176118c0ee86fd06de1aac23288ff0bde171c2f982750932032405d82e5066a06ec4d2811301ca042435b872f08960e0433c871d0dea1a341a4806b01c6005402241dd89321ad4472810911fe03942f789a51042071640d8d9f133906ee3f78a1f102505f60be830104ea0dbc37e895711ca066e15f8b0502f214fc2ba89dc8323198c4ce417d857e2cfc06e87371a2a1f4a0bac7af0f52367441f41618cc620fa089c4970d6103262fa87fe81670a6c4c040a18c1e356a04cc12300ca01746dc40499bfe19da01bc6c1168d0046303830f0c6d00360248d53014201240068099002200dc31d80f50166200c402814902c2110402480c90226037c6c68b1482c324ac58282970a1604ac069873c81eb19c457b40b3806e0264024800d0142110400880c901ea02cc08980df0bfa09d462f86fb0dfa24544608b4d1b69044e220829d1226044c25d8c7107be23dc2ac809f0b19044e14e860702260ec4002817501aa2d1c66f4113853a0f9c2b08cde81eb004400680a10882032404c803719e224ac16a8b05052e142c06980f507ee037c2fe8112825711040b685dd0c06181431289c90011044e220827518be1bec48a8af50eba10e40b6881d0bba18f4312898881eb00dc5908dbd1156002c0b68df70afe037a064c3350676037c303829d1226076c17c40b3806e36f4455883303ba169c0c6881b0ace348c6d280df0fce12ec52f40a181320d840e2804902c2004416a8b050a162bdc01580d7005e229460c85c1103102660068011009200dc26d86670d9a02640b0892b005e220c452818d04ea07746e78da5113a1cca04cc4ad189a1754301860500f7260c228803f87362aba006c00d0c76012403d803f106e046400088a706c228fc01b8671116222b40a48441100e026407e8da90a6e13ec0c689651b6e1f1406f860f053a04aa04cc00d0c76012403d803f106e046400088a706c228fc01b8671116222b40a48441100e1eb443c889b0fd602e4597853709f606346468dcb12ca369411486ed0ea2120c1308273067e1a1c59585110d3204341f98691087501ee006803f106e046400088a70132201a01fc63b06c234140068011006e00bc4538441157a1fac582813f06da2dc2006c0490c760d8401f80a1001a28fc33880370142012401f800d0882004403d8c711b5202cc3fe879b0fee200c3f880c9176a088407a87ef01be027c39e40c98fee1e6c3fe8037066a0cec49a80df0fde0a7453c8d8116dd02ce0248c710882111c0088037016603245da86fb0dfa1bc448a88c112ae23943b08483132a31dc47b80ab07221d842438493082617c402483b3006e21fc6408c8d0f3a209c41a880b0e3a0f5429b84fb0b36027c38586d90a22037c0c7817c819303f422385f110e2224c41988ab023206344a581970a6e13ec2c0881b12ca11ac24184a7084217442178ad101be0a341c8860f03fa36bc17f40b3888201246d48c710be2004401b863b066a0cec06f829d0166360408980c8825717742848b8882270a746c0844110fe066c29b84fb022606344b28483085e0e2c1c880091b5e3622089c8591015032619a87a910e2224c4198ad1126a29e440d407b806e028401f8b2100f61ff43cd87f710061fc43e889231582125405c80c313621e240c181950dfa1bbc35d8793164e0214086407b806e00fc59080a1001a11042f8807b0faa1f9c3ed87e10f321fe408987a480f700342208011006e18ec03d8df5066a0cec06f80b3075601ec56084950efa1e244708705164e03246e488348193177c29b84fb0a3a07240e6856e80f71ea44388893106622ac6e5818d0a6e13ec03d40b3853a11044808b1b0c922a1a006c03706c2003400081190165028601f863b06c23412025c09f0eb900fe02480a1007e010e2a286cd075e012c2f089c6807f00dc0508043037600fc3ab40a1806e010c13688828087012435c80a108822af401b80c900860b542f88a0508122922064c29705aa004419a833b059e037c6b089da814300bc024880104361ae4452409984ea1eb443c889b00920ecc01b818d0a7e348c6d280df0fd60d5c40f857903ba22c42a283cf17a62f8c1b3836f067e04ac34b82950e4a1d443b684dd0a260fb42dd404b878e0f0c04c804b09d62a0a021c0a1100900460248d530092010c0648361002200bc0068191006e18ec0f880df067617f45da86fb0dfa24544608b6704a6046432284c712020ebc5a6880484a70ecc41a8bf904a507c62208037009218ec1898315053a244c35f8db3050207c41d14281899e20d41188c390b2a2a820c8c1910193010c18780df06760d840088037064e0564590832500921854584892b0a8a18b413f8c770722032431e85fa81931fbc064880483e30c4c18a83868323)) (q (ReplayFast.packedGroup 6 0x198c26a8caf0272084c1df84ed090624ac07080bb027e0094058814d83760da2089c07d14b2168432a40e1822619740ae820902ba0534006811300c200940f880df152a231437f8bb501c2206c19485af0c6618d42548b5281c3009454a88c50dfe2ed43758685032609bc1b289a701c217946a9853103b2200a0f8c31503af0d6414e81f082bb044c0ae81d7096212843f1814d001a044c0308025133e1354633835919c60b6c3eb859d0fa22a5410d8275118a04cc62741d7801a01844cf84d51536296404e84ec82bb00340898061096a267c0ff8a9a829b044c32e815d162605743ea8113001a2ea44bd826f096a00940a6836502662a6a0a6c00d175225ec25a89750ace1bf44ab81d70fe205340aa841a83af075c6a98829106905760a3811382ba044c5b0883701820094659880704ea1194657888b0a8a086c0998221905e3232089c15d04422c4c23180c110e2224c3d482530dfa2304472846513aa044c4438af303161212129c463004a2ec4401823785b608a650e89a6844305740588229046e198c36681d7004a1194110422982ba02c411482378dfa230454a80df0c1a0d640c84229804a0da4099821a84432ec43fd421b8cc6179426a84f5042504e612882128163198c59280b10dfa255c47281390fe214fc2ba84fb0c42112428641399aa61a2c41540b1904e1e74416802506d20d9c09c8dbf0162354c3c1882b0e9a1a2a109c6630bd2330c2ea82c9032107fe0a88a5882bb05740be8b6082ab14ec0aa414d8af205320aec15d03fe05f4104c4630fcd07fe012817d00d6037c2fb88e912221aca035c2970c1a0d6418682f9160a142c0b4806a82bb05743e882e108ca38120aec02502ba0c3406f85f711d205f438f826f12ed05760be846302b90716476861882bb25ac40140c986d20d9c09c80b1822603246414025801a02c4012869c8163118c00680b1004a22d4030892b107217a416d880902ba18d431881c5104206144ea893f0dd6223446886cd1a8622ca0e2c567001a02c44048025116a111c189884f15f2095c36688b282bb02c40068025116a24ac41c85e905b6202413a85e50a62030444f87af0906225409f8465111a1b344598c8d0dda1bac34387310d0a23440868781177e322c6a18395010208fc61740b182ba071406f8339066a02c423180df152a1bac34286e511c2170c2c7865d001a018408c899f0f52224c2328c49130e221c16d85310d9a200c6de88ab09f61e0401e85aa838b118c00683350162018432e815d133e0a740f88313038a064c4ea86eb11a211940eec8870d9a350c45540b18162182c0128609176e175419a800d08c622b42a685e503ba072c25987ea81630cd40128463016107c632a863514fe3684319855701e505862d780f282bb009419a800d08c60574030899f028e20ca0aec83702fa22b20acc53f031207420a3c65d125502c60c888ac808b05742184025808a0034012883910fa227c3d78465111a354c5ed8808808b01140a3860d0162118c060889310e21ea442488ef066e0ce40ac4147808a02c4231889310e21ea40a38337067205820a3c0450162118c3d488711126030419a800d01be0a74232888703e208240a3881b04262c841888a7703fd084e13a836f12fa1bf40c588e502262bca104c0df053a200c4bc82db1a8e152439c807d0aea14cc00581e5038a064c05f89d483e30114058846308ca221c06f87a910e2224c19a820917b6200a0a3c57d0182003459781f10272051c63d420985b6351c2a4873900fa0e7400541f1830a234c36e89d481630094589804581620cd402285d50bde183406f8a95118a1e0c30d848303bb198c26a85e5198619642768523080d075e3318c94837726c437e4161952a0566462878301921bfc3c1815881af1e0c64140b1804a0cd402285ef0cc613542f28cb30cb214c46df858f0aea3072022c3350321009619a8045004a175c2f780b105aa0b3c0d780d68163011406f8339066e00942f785d7066a05840be82d5059e06bc0588b7682fb0b545424161804a0cd42eb82d31436175450e82511256192c22f41599902044c4978c8317a100960228335004a0a5c16a82cf035e037c2fb80d7801a18542f5853101ae13fc13a87ed14c620842be86190f12075c49440d7801a119446a4025808a037c19c8337066a0644012829705aa0b3c0d785f7016302c41058bfd09fe1c7c22d40b18bee2ff413a889310e21ea440d857d01621862012c19102c2082c16a8297088e0d8402d8b0518020c8c06b8159004a2ddc0bac005143a34ac03e828510e610dc1fe83dd041105860c88615088e0d840b0832f0ac905865bb82d5052e1ce45c4806b03463002022c335008a0584231889282c300340b0889e80db11f407c406b819a2e22022c045029204fc0998335001a01ac0368299057e2512036c60d0c1e184445788210fda355404f84b30cea03343a2406b808a0d8c0a48147027204fc006806d066a05f4172817500d61a9a0bec2990c1a1fb416a82cf061a2c1415e802b02ce1d12035c23b04860cd40dd857d02fa03242b981130e1e1c8c393869503e225243b285b50a8601aa0bec7850e6a1e2437082130b6a16dc2a183f1085a07c434a872a80db01141b18149028e04e409f800d066a01b42be82e502ea06ec353823b03ba03242b981130e1e) (ReplayFast.packedGroup 6 0x4fc05c81190f361ff448f8987100614c41538b350dca2314132827911c21bfc2338bb51706288c19a867b100a170c38984fb0b1e2642023c65d0c02368c31986350b0e12945b740298c020c4c0eb40238396004a00bc3290b5e224431940138046201c00b80df0bee1e6c3fb87fd008e022c10584410aea1ddc3c487830e0a1bbc34486bb0e9a2e0c01487d1027e281c1b7833704f21a6429386910fe205f458488030a62119c24a805b1446300440280ab09f634a408680e30a1a004c1fa8058805317dc3bb87890e0a2e0c377879b0fee1ff401487f1051e23bc15280ab017a02bc0c189250cee200c6b1814b0df100a607e829705aa1e2c36d401786b2183401188070f361fdc3fe8047011611040c88803029200a43f88575008a1f4405c8495029a188461180170f11011614e809f062229dc47b84b914cd00a616a86a08047058c06b804705b6287454286bd05b617a42f58cb11202194439c844101be2874542808b06c2008c014804503de02e423387de808b120c24a89830eb100a659087e710e2224c3d480c880470b6c2f485eb1962240432887390882287454288f7090607bc0558de708aa34b40148023008a046c0ba82cd13ea10940ef40d7808e022c16d83590e720a7450c8a850882240c6b383b114ee24b2064c0c90172035a0b1c04705b6287454284410bd217ac65889010c96194439c82131bbd021610582ae808f022c0128801114e058c055819b1062337405e80af004a200416d808b033620c43f2804701be17dc012880105b621b43d3888f011632cc451814901920cd419b83390e7221bc0d0808500fa068443687a7111e01fc1428699012e19cc45281831a510216012827d037a06ec0f0404580c632cc0428044808f0a741ac8d47013e0c446c0807d008e21ba0cdc19f1801011e03181a1050a27940238aa508021f720b1c025114e022c0128801033621b43d3888f1966228c0a481631966228c16d80df06b2351c39c807d10de07940ddc54909e5058e064833902c5066e0128831004a0b840be8a1d11f504b622086c0810b01dc1428b80802f08d405c86ef0d760ab4153894f15520a4400b8085025a328206bc8ef067207bc59a88c50936123406b416391de07bc59a88c50926121c06b40c9851e17dc1b486fb0dfa1bc446088e505ce0ba447788cf12de18640b18551014611b405e877a8117022c104865d0cc6066c3e887ef100e0324401419b811608240f68d6505b6287412886630cba1104480864b0ca21ce4109819b0376206c107c467102506ee0dd820e84270a5c6758d12841f073c41941bb84de08c43808735019215e40dd419b83361f9a104c08b0bd20b6c16a87d10fde073c3f841ed811600943f288191002082432e81ed039e20c2104c08b004a1f9440c863b114e082449d80c9892a0322104c025114e022c4008d65114a1f9440c81ed106202e40c981ff855a1bac4688cf883df25bc47888ee83db0b842f440c98afa0324118419b8fd61f6c3cc87e10fa601242be826f04621f5438082e10e6a28743ef84270b76057629885ea8117009404586010cba07c40ae80df039620043f787f109760a3c3188567034e1c1c15286eb118a1b7c46886ff04de350c1188211100a200c0f386cd033625c406785d90bb6375c1c641cb8cba28aa0aac1930492350a045c08b103e15d4045881f004a1fbc40c82db0bd61fbc2a3881d09f632c416d8a1d102614f422085e912022d2432880cf0e721cda045c155100e1ff43fb879b03961fc4383808b0092200a045c1cb0fe2160c3cd87f70ffa198c2f2853104de022a0e5c583004a200427182d501be2a142fb880304de27620aac57905b628740f781cb03da08c4380873504de35940aa81ba83db20ac1188c391559072e16d81ed039507be0e582db150a2874456887111261ea4443826f0a7a07bc4198193011702fc04541ef85b607b650e829704b906ee44581bb1161072e01288a7004a0d846868cb3114605544ec88310bee01ac06f41bb884e14e42dd408b8326160c6658ca50f121c14370836f06ce084411d808a809315f4137823113b21bf42e485f51182239415380bd0091066e2f289d70722277a0aecb0f0976083c40040498ae6186431085c9092601220aac583046209bc37e89d91182172447a40498e3a0a9c0578048823f065465c40b18246024408f40618b8a24da023c047034200c2012c061001a2804030800d004a055441c80b103de2022058c061001a136c43e889f0f5e0b6c5f685e90a9a02c40ae415580c2003426d887d113e1ebc01282d512562c242a680b102ba20245d886fd11ca11944468af7116615d40aa87770c4217dc24c819b109d05760e38d650aea235429a88b281c3107c2d940c991ce1882058c0250ea21d3438287830191018623180b100c2038405d813f004a20cc0ae88031b7a08820aec061046d02c623182d500c2038409f80b11b7a2c2462481cb093204e62ba8c228163018416a822880c3038405d813f004a198c2328caf00c21b34511827506ca1bf44608c8d125620aa030c663125600342f482db027232bc29880e1017604fc012821309aa0eac1df84ed090602c40e58061133e338c1ac8a590b1e037c03f8c330f3a20b441388351b7e1fc41b284fb0df61bf437888e10e5a255c28b851b072a0e5c0d881ec8163))) (q (q (ReplayFast.packedGroup 6 0x56e19f88a5061e0c0c18c831b062e212c3f488b1103a056c6a984611111056e2fb88750f5620145848ca90a6222cc5f4826b0afa302460e85990efa164c37889150bfe2b541a1815a867f0b5419f831b10be003462488b2867f0d0419f43499166003442f43418f960b5450e89d0867f22c4402833f10be0c0c18c831710961fa440e84950bee217c16a889710ea1eac13582b90afa1df43c18785122a1d3439a85eb0a6232a42dd85b5116610ac21185990b26302c4658ae315da24bc2e580ed0d450cfe40288b1001a22cc08d87e904ea12540a28138867706940ce875c866f018c48c43338aea0972197c6650cad0cb618881a702410cae308860f14d50c3e42f80250f950c06006802311650bf645982ed80461f2a123c09f06220d6414e8a771b0228ca0b1c8e512ae06240b141b78aea14f4286412b8af214fc13587bb030a082c3d0885105da2c8c3a886ef0dc21b4466a8159030e04ac2e482910ce61b0c6ea8579048e084457382390b4606da095c5790a7e0bb459187510da205640d781850f7609ac57588550dde1d343b382fd05520984055812b01820adc42d88630b8216d44c783d710bd0bb62bc853f030a173417682fd93522182176c4fb10be13e413587bb030a0bb4375868515d60564327885485db17343dd8185055202ac09580c1132a216a166c95711ca279a057c0af09150afe08c828f0bfa23f215cc4950411048e0918dc681cf17f417489b901ce03ac55b41238b0625b204cc0f70246026403189ba856f18044d142b18c12349c32a42af8cc613544ce8c770c122e6a0a1cc81109a196c4978c83028500fe1cf803e852b18242cf42858492203a140c009000e0e241c6845084fb161410a83f50a2509ce0118a2c84db06dc1cc870d0d8d098e020896684c30a94156828f017220ec18a87d884bb26a44b185cd18a5096e2cb81b30a3d03d62da85bb0b2a109c1654043808603d2129c18503a1093e333865d046109262c38474848f0a94156828f017204ac195883a847b0b6c3fa4237823213ec29b88e3165508d623387ba8463191c4314229861a1f62111c9730e9e371a110c4271811086e13b8263125d08262be8620840b1c2c39441cb813e1ed2097c34305d204bc32241bd851e23d20d5c1fd0dc608aa0d3c31111e607dc6c7417d828a0dba0b5c09f039504f64078ba7166d04d600688a9004a1f3a095c0c10172216c25d87d882030bb41278204817f03ac337405580aa0144008802b02f2069c08080550fea14fc028801100aa069c111802b035605b40b58863025620940558179017e0ab2095c9510cba315c22686308203209405580d5055a0ca4462841710c101565f680550332203c0088825015605e415686eb11a2151c6a1885e81ff0d04173823d0c850156015876880a3015416d805081f7120c4c440bf90c215d405f40558056014402a880f01f6004401580d481f701440088825005602ac0bc876901f620ec14782ab0dd623446a18cdb10bd03ee07d88610af2057405f82ac81f71854034405583321da2029c4bb089e06f43ec40518fea0044412802b034e06ac0b4816d02d6035404f80510bde014c3018605168212ec4c5863900ca199c11580fb12860482029c83b051e2ee2028c83b051e1774483844d0a5e21842fb8c10802300ac055817905720ac40688d99056e1da43ec815f033a05a40b68011090611340288053096e1294620898a80a7203c41d87f5174e15e429f87bb0f42215c42888610bee084c104861f026a04f43c487830f0a1b84368874d0e6a084410a8cf70b7607a402a80750e7e1b1c5ec40518ed2214c66f81ed0c0e18345988a3e802336640158769033a05e415c82b102d2203c06880511076014c43080110c0e337c1ed83e70b19014e0298c6b10f6218a054c6070c6901460bc80ab1b320adc06887d900561da40af819d0562203c02887f5048e217422085e908a204ac1c8895b10a9014e2bc87f50a7e1e0c3a689890a25014640782e50fea2e9c2bc853f0f761e8442b885110c217dc109885d150a218c60f886b00a605f44fc895f0b2616642e582090f0e107c1f88051026604d407f84ef125e131c34f405390c2126c24685f7101e0b942bc87a110ae214460f886b0b2605f44af85cd0b961c743be8053020202a433b421382821254104c5830bee187c3c486bb0dc209a446e81e904b608420f6c60f19bd0566135815883bf12b44f888c683af238448a8cf50e962bd45ad81af07560cd42638d448397033c3b441bd8f761134241875b0e8e21740a0846710aa072c27384c7037a24020e5c8550f2a1d6c42e885710a2107c270842303961b3442f840d16b5072e31d866d094a072c2a2885f0e960eac58d41cb878606f61d583af0e96217a0dcc1b91b5506ee6d382c0833f0034334880e8323181c5c8417d90c2203c41d81758b06230a0b1c58313b9046e08d80d11329046e220811a829b0a5c5c4411b82360c8c18684b9094e12bc4f780d101fa0a5c0a686090bba14241c78de5180105362418ca315a2262c0038009159e0b54600814d03521e1450e8735155a1c6a0a6c61b0c4217dc656411b81a2142a06bc16702d60b3a064c359069622d4006886080b7069c0158027063a0472023c18d03b1008e011808b002600944008047064a1fc418980df051e18ec32e8d5d0fa2) (ReplayFast.packedGroup 6 0x84c1bc865502d2085c10343e18382228c012885d05be0efc4d3420190060704451802510ba0b7c50e8cd88383070410088af001a217416f83e10b82206c14b8317057a2b5c1c243e1800215d4006885d05be17c43d4889310060f8418b86d7138234a440d827104be1df40c088e1122a33d457a8b5b036a04c466243e181ba0fea100c1c11952217420e88030a6e13ec223800110e2224c584811b06da1f9c59083b303a709d42ba890f18461bf437f849b12ae2394506850d10ce2efc10041c185aa10d440180010aea070440d8297086e2b5c185871f062e037c42e85f70d91070614b8435100617ac135818906ae221c02080010aea14c42f48893086e057c0b184250d961d943c7885d0596074c18785b50be225cc43581af085207043be85cd0b7e0bc41f086f1025e037a21bc5eb06ae0e1422e443585c2104a218c387120e0bba217c00d115d1096623842182c61b2a202c00d083a22ba000c40510ba00342a68000883b071c0114405915a19a4000c001125620ca1fdc00b1a7a059a0b8c171059d0e8620b88bd059d0a7e1c3829e86d30664005428b95261f2209bc339026e0da2129c3a110b9077613582528003046445681dd11460a2c55c80010a990a2e0ee88a305160e8601287c883bb07740068cfd07410f2e17185e887430034145cb0710b9077645688af0a9a1abc3e4828b01be07741d083fb10ba0f2c01143fb863e0d8c2b682b687972fbc3f380b91642221c020828f0edd0e8614580df115e2fbc3f387c90172082c14786af0f52224c1d889870a62152440181e3031a0a9c2b385770dda1bac46289750c661a1c34286ff09060c7c42e8b211b7a357c086836503b22efc0d98081185d077645788ad0a9a0a2c06f87c910362c1c42e808b03ba05541d841dd830a099c4438aeb03ba1b2c3f388c10976362c156428b915e296c1d083cb069e0c2414543cb915e0e8440d8a5b0fce1f2442e81dd01150e861898bad056e161c2b641dd8172061459486eb0d0a234462381dc85eb1bbc6dd8cbf1a8101161d0804485e72a041df42ef83f2027c66f42258dc60892088c2991429008618883fb080a018c08886e3079608bc17781f705ea0bcc010807c87131dac0edc02510de10743b8838d071200343a2842103b612ec06a8454884300343a2841d08421dc220ec00d0e8a0094437841d0ebe18541ec838907c60b5408d8a85098631da20ec00d0e8a0094437838d071e0f641c483e307ca115414080ab090607bc20e44218c02053220ec9031585076e1ec83e307ca076c3b48025050221ba0edc65d160d010e28a81da805b010c0164113822600b220dca1b0059105e50c802c8827336c0164097812e00b2206c5151afd10263c8802c880f29b401643fd99c200b21fbca230059054e0a9802c87e714546b043e795de00b21eec5151b650f5e63c802c87ab243401643cf9aca00b21dfcaf700590ec6366802c875f273c01643a9949600b20e1c1c300590e8e1d7802c873b1684016438b8b3a00b21c3c507005906fe0df802c86db14542a543678a8e00b21abc54500590d2628a85a4867f14b401643018a5600b217ec5050059094628a825080972134640865b1182012a145c60d0caa195c145820700da0bda145c2a100da0bea024c957009102360c28c68809732fc38e402d809620143e5830110be0b8c01685e88097071c025828b116100b601688ab0cd6198c1a4404b8f9600b4455808d0096217c012800d114a247c459404b805a2ad4455402d805a1f2a024c8f5032615e4546402d809200b423388890cd222c46a9828a805b217c024802d0906023441a889710ea1eac0068301009622cc37e865d11822394458862109a215ec2b5861b0bea1c72123c34b053a0be2024c5e905fa22c402487e9067e0b8c1454049805a0bf44588463114a17a425c82d9011a20d444b88750f56217c024800d0602012c40e88b30dfa0d5c123884a85fb2c1c17e4363863e356217ec02d011a20d442f8025114a12ec3f4800d060209d417e8da4867f00b4241808d106a02e419f43578bee230447280af14a2233a145c575051500b63e5802d08c62112145c08d106a20146d9828b04b90bf6046828b05f90d36194890882c30ca40b0858712110d060d08e00865709d40be4307917e0dda0adc57d108100b6016815a825b0b8c50e402d8156023441a802d10960a3c18382a7025a231442f87830cd222c42fb8776860f00b44258b07025a217a14fc29f0bb90bb63328b06825b02ac00688b3011a20d43e58b6905d9012e3748300805b023441a804b103a0d0445887cb112e21d43d5804910be00b4183812c805b0cac016875c86570b641a5808d000a1ce406a8d7f065617ac638854a86831f2c025881d0156023441a834110be052459783008683181c18486690c69012e046804b025900b60168c76867f023441a885f060226c437e890e8097033c025433b91e6069c0fb810f04550bae14782ea861f15f45594213853221da0b3c0d30585035e45f837e811b035c452892b011a22ac06b815b914a118c3e540d785aa0a5c0ad82bb057a00ac0558179112e21d43d586db0fd20cec3ae87cb103a057c06e80d702ce05b440284410bd2177432688b3001a217c60386691aa222c4109884a82b70b540ad88ab14622a141a4408d8cc619ac459808d10bd)) (q (ReplayFast.packedGroup 6 0xd9c0178808805b0084001800d00021f3c016800d076222340a482730a7e010413a87be805b000c00688b5004204d400087cf005a1fb42208951053e073c68781db017205244c18483096e1294314862d1aaa102414682a70dda231434386ff021a0cac593804f101209640d0822e805b000c00688b5004204d43e78001097600b44ca4037869a16bc54e402d801a22d40a480ab12a2033c3a2829f0bb6110c0b088211a22064c4be40218006003409a802d111a008400087cf0cda00dc13a8050806f22344a886150292111c3d7836f0dfa1c0446089570e6a350c0578d0f006e159c1a687ed01723234028cd53101100de29984fb0b76143467b8423003a060c337402d800604d41d9825106f5009e6d086350b0e30c2010c003001a000409a87cf144a00341d985e511aa063413a8da50fda002c6ae8a5b1042055406f400b805e22d2001c00310c200bc001866d14561fd2001c0030c0e037c00581bd02561bac3fa88d11a860f3a005c0010462000c30380df0016181440783290041000e00088630462000c06f828f0bfa002c25d8441132e23dc05582a70dca2a0414f400b8fb21eec05c828f054e1b9422087bb10c617f45408467079e00b442a40038c2a08c4013800309760c5400588f7101e01a409587f48007000c01382310546014414284a5006d000e001880f00a308c4095833d0fe9000e1188313069a000a013c44104610086118880f09760a141a685d517560194229805113d61a0c122819100fa026c090400b897618540b583df01320922001c23114be12dc2528baf0ef2000c113822b004e07b41508768800708c4000886314be129425b8779175e1eec3ec80b90006002c377805308ce215422084551022271a005c2a9051a07b2001c7790c0e05e40c6897f0fea024c3c6806708aa176c66f40018402008442e800110660c5c5c680011066002c010885d04020c5c00183848097255c030403181a60222001c19d174100060018803000200be2ba853f031a0972010c0010006200c0108849005e00c441985f7034d00c6005811b085d00be00080211092000c401889310e21ea43f38207005e1bf439d813705ea1e240a140218006200c000889310e21ea4091800d106622bc01887e7005e1bf4010403186b218340058045040100be472804a8043243c3e4400b9146094c0d58849005e22bc3068201060a0d3c354800b004206ac424802f115e0d3c10083050c1a00c417b806d065d00c6091802f115e199400080210fce20cc02d81ab109208044518499005e22bc001880306fa1f2406c8157012a0244018817913aa15d429f89e88063000402d8201035621240fe83050c2a00c411784010b15016e3718200804306ac424802f115e18341008021050e06ac4248201005e22bc3068305069e1aa40058063004204740fb81fd00b6000430a8219038226bc534411d860a089202dc30511e61b8c6c140218356212401788af0c1a0804182834f0d52002c010821d10f50086100802b0dc60694031830500060cec092805b00420472017c1ab1092228c100802f10ba0c140f381f5042e1f9c1a586e306760dda10bc1231066228c00080031006126406382170ec107d60918833114600042f880031006159c0fa87e7018e253410bc7890dde32320fac1ab10920a740d58849114600bc42e820103ce0d2c0918833060a00042f8800310061b8c58e81f70f920be445c85d503ea0d5c4e282f30e9107d62f581e7914600bc63741c18402018c1828125065a007c07b807d15122b420d5c207000217dc0018803034f0a3c608411d840204740d58ca6833328dc0e041178726112c2e581b68007088c42e80030c760b8c05ec2cb0bd1027e17185ec800722bc00187e7017a21240918833013e1e24377828a817b088c42e8201060a0b5c141834b06f20a7420b82f1059606bc677809f98d60002001c20104462174141831d0006212404f82e31531027e100809f063a23cc0d3810f0682002a001c2010446217418e895d0006085c41940038002000c378877d03ce230a001c22310ba045c00183730555000e00087c910e21ea40cc88c30efa1e2447089150dde02bc47788cf017a060c00186c7030605e408c82010446217414181c705962df40da8cf5012d079e2ba800083330804111885d063a0a0c1a982010446217418e82830ace2a5c479800b033207d208bc0010402088c42e831d050602ac47788c50f06230c2b38a9703ce0f8408b8369045d0f86100822310ba0c74141835385ae0dda0f3c567051e00042fb8201063a0cd417381e706a608aa155c001066a080418e82ab06a701741a842ab851e17dc092811d09062a3a111c4050f9102c60588984842f0fbc1004213852e310a102c3ed0732081421642018402081e091883282ef070c0bb420190361f2410085e5032600042be825d0a7e14cc40181bf080a217416582f11c120a3c4244201832600042be853104b907064f482aa82471f240e088a3004a217410083e10002081c2f88123160a0704451802510ba0b7c10083e10002081c2f881230426206c0d28ad70015084e10083e10002088c103412382460002103c3e104020704451802510ba0004457824b040e084c091c319062e1f9c40d84990245084e0e088a3004a2174457835308b5081e16f85ef0bee037c1818111069e) (ReplayFast.packedGroup 6 0x12944e542778be21ddc3c287350efa245447085750b2a177c27d86d717322b8c13b8216833f207c0cf8d0e86ef18ac0b787ef0f6a05cc1e5880e82e7003420e882082df18bc315856702e60dec0b786eb0d0a0ddc1b0837d07222d0c1ab8de918ee20621bec3610dd623444ef8b4286ef06341bb437b82e6063431588170fa620341908b4d0dd61a141bbc80f0f6a0ec4623881282e7159c59587510dde05bc40b8257101905be0c682ad01721ed2080c62f0c06101c1c583af0ca604040b983a902de11641fe408798d61df43c487830dc21d34043437399de31aa1b4c93302e90d4e514858c86a31df44e0434f8bee30721a0c57919ee2564550433f9b3620e219ec28f0dcd0cee1f283e307b2069c14043378fca229c2ba832f892a1882000c00114b2195a0e5c7b90f62072c3b9432d8f8e1ee429287b084530cb41818228865b308441d42f385e61df217ac8cd0a990a1e2c1828685a3230469a42af85ae06fc6a840278d5e009c31942ab90c62b9c357836318aa18d2145c13313f61f3c09a813f0fda02bc1918555066e1d12143c19304b909ee09a886284e702e43e7401d803a22ec109401d836e22d4390882105a61f3c00e80251152034c0ed8a1d0e7222342f483350a7a09bc2bc8d370a9906de45d801d0f9e0094454821301a6076c06887ed027e18541698361079e287439c84fb04a222342f48441066a117c0d5812118ee0e440db87510e9a1c143c1836b0eee09bc2fb8821167e213a00ec863003a0b2c1ba401d8f9e119c50f888c8037007400d82ac82ff02640bf425b813218c2129c73511a2144c10285ba84330b24040409b813601f2073c33f144e0f22043c9150de217c42bc818904d614fc6048c171b0e232c2b88ba304fa144c60f85cd0b96021c5be8019025e2fec10c80e703d6123431f86a2849f058c37e41eb81d603b411b41e9867230f2078c325124102060918656808f008c3e34015831a258c5a6828f0dca1bac37886850dbe23440238211042a32dc13e801503d2003c040833903d603c417440b18c2203dc058406d817201b2124c3990e1607d20e9c0670bc9000e00181d2848b000c5ba421b8006086a073c00301cd08de00188c88463000c293400f8006003a117c00309f9089e0018d40844b000c2c84223800609ea10ec0031ac508660018c84842f000c2d541eb800607aa103c0030e1d0806001867e80eb000c03a41fd80061a5a0fac0030e39079e001867a81ab000c46e409d8cd2093a004c98b000f00240038388811303f406a4071896e31da036c26b030a278459440538dc60dfa027c02100a60334027876880b711fc24085dc80a7008406680250ed6013e0ce8c0c80431ed4012880e80070084001805b0bd1000e0278003004217aa001c089111e000c44d807100b6123c298835700da15d42de891b1791008602980208113027444081fd0111027604e8053105a287c3fe81e70a6e01b20f3c053105a051e16a83be813b014c41680890006226c50f87fd013a215c006889f04ea247408d87e0813b014c4168ca905be227c2ef83be811301c402dc06900c2016a039c441185501b6001889b082a1044207806c8003000404e816080e3014c01085e880df019c495404f81121f0a010c2d51059000e0108003105a07d40a3889e80431f0c0f3888100a620b4027831b10ae0f4c037807300e20f341e8832717ce04fc0fa889f083a1ff42a18020809f07d444f860103ce014c41682970402013c4478441075233ac6f382c0840307d444f860100a620b442b866105a216a20fec4670f8507d6029882d001a188c42b41ed86a20de20f3c1e710ae00341ab8987113d079e029882d06ae28420efc0990c6903d629c80f481ff17f407f412f8bfa04ba0e7c53b04b500b630a802c8383026444e41ab89b619b20d3c4db0985068626d84be8323136c26c416b89b61302000c4f100010586276800082af13dc0004155894200020a8c49f0001050e2198000826f134c000412389aa0002090c4e900010476255800081b312c400040af895e000204dc151000102662568000812b197c00040698cd60002033c66700010186331800080a71f0c03387fd00a6000c0348857004a223c1d888810082003444f80950822103c04c87170a820ee4233839100c2000204cc05300061f0c03488570762220403387fd0da230a2034c2d90129014e03480531136019c01787fc812b1f0c00185e900d200042f583570111024e52d80de805b33ec50b85e70cce00b2033c2db0006104a010c275188a2e2a001c7c300ce000401088570006008c29d82750dd230e45c5408988ce2202010c02101121ff420a84110aea08da044c11908321054208840f0a6201b62ba84fb15e1019e03380698cc619ac02dc05b113d019e58387c310ae0094006888f113e17945428c2504a20ef4030c2c9055d0086151889b004222043e1846708ca000444786670bd2247c44f800d05b2215a02dc00d10ad008644d87c300b6199c2f28667082a104408c85310a921ff427d8237031a00842b385790eb61d5440a86ef12ae2eb4288884307220a3c0ef82a90182223a02dc89b082a104408c805318ea17943fe853109f608dc0c680210ace15e43ad88150dde2eb4467884280a719a432e8002809f00943e140218822105428b400380060034010802d0aba)))) (q (q (q (ReplayFast.packedGroup 6 0x19c58342238872008210fc39106f5085e2ba8c2304ea0b6c3d9420f82fa1ec20fac2bb00aa0af20e7c0990c6d071629d8595084e10ac21184cd042e14045768d4f039d05be06f82291b2905ae2be8c0e8027004c0104157870e0e3a08dc1890a8209ac213837681d70b8c2f1401382d6055c0b780df0026046c0e281f50292120c3f5890f08ce222c38087350dfe283437e86b510f21eb413a853f177e0b5460083bf0156034c5ff8109067603b4075815f126219dc12241f589062fda0e2c11b002605ac3e682750aea06b43d8408580461eca009c16b010a004c3d9408582ae05ac0b780df083a02140d0c7b1028a1f342fb82e1143a15d40e2833508820dfa0b5c15702261eec0d5816f01be05ac0bfc7f505c2087a042c0d1010905be14c830b148200c43068ceb03f2214c177416b8882044c430848303561eec42887a102ae082c0b587d90282119c42a816f08f215d429f85f70c2e1e0c3a68ba30f121aec14b82d5180217741df80ab19d613e40b88d29021a143452c818f07ea23620b7c7bb10c21f642338855028215d429f85f70906185c3c1874d17461e2435d87a1088e069c1f582d518020efc05584fb1a520424286818f017d05ae3dd85550ed2088c5af4157833a069408981438ed6076c3b44113862e0b7c56b837500d2044c0a181a507b20f8c4f781a68287111c16188990285044e18b8ad702d62dec089414381a60cea089c3d907c60682073c09918ee048c04a89010776058205ac5030362333a022c0451072003441280e7071501c62478616808b1edc17680b5008a119c02283b3104a107401285e506da1fc42a18dbf106201c42ba81f5080e044c2f7860b15ca1ddc4fc811d0f12107c382868102ad044e02283b3104a107401285e506da36fc03881f5080e15d43f88543106205bc32a8ae50b1e0e74089811d028616d40ab876d01361c1448787d482df04dc0a8800080e301c441b83b302de209400686af0f6e00940bf883082df01c45834167860a008205ac0b501cf011423387b6816b01a40308825001a20e2038c8370cba24f400682f4808b059c412800d107201145fc89871056365c05a8dbf0fe21edc41b853f0aea1ba437f8701141a1cd42da85bb0b1e107c4cd80e6808b059c412800d107201c432e883700c220ac05a87f10a76209c27d816f0c1a0d643db8025029220c400187d5008a00841278be482df059c412800d107201c432e88371056018405a87f110462fcc3db40719056059c412800d107202d43f887b7004a20c40388837041e175430686090c16208c01f8ae517e605ba107c167105620940068839016a36fc038883703ea15d43db802510621fc429d86550b1e16d43b687650e0a255c4878dc70faa0084022834f104507d6412800d10720cd41ac88230bee22da038c5e9059201c40b38825001a1edc01288310bd220e422082c5056101c60b38825001a25443db8025106220ac41c81f50692095432b84d7007e01c457241f582ce209400685e910720b242e141b58ace15e45d68020835b12540d640b58a92107405a85ea835b0514611416793fe2fe458382d91a9620dc298866500d220e42f884fb0aea075c3a4877d0a1a185c1c88483091e31dc418412f80d217a2048c20f0369023e2ca808e80b7024402d80ff80d20dd202dc0910c461fac17180ff00b62f3c0978c5d0fd904be2fb87770efa23840978335052e0e82097c3690825016e0e3895500b503fe17187e508c2381206bc31f0041024604887eb05c6352a048c7d505ca1854048833101ae1fb43328a2a81af082c2ba828f02321e641b081c718d61df43c286f1122a1cd407f812f02ce035a048c09102cf14cc1e740918aea230c3c287350f121bbc3be89150de217dc14781190f320d840e38287119e00840bc80910fda04bc5be80d7811e16541e7409185060b8c33280d706f20cd41aa82e70122332202dc49102ce1d62021c607048e0abc021829d0c0e06b40fa805b01f10e1612d86030c0a00221bfc2d3052e1ce46998d12865b13246434307865a1eda16bc243097907d616b81f506960c1a1bbc57906a72ac457542a58326144a126c0af02ad088e1cf80d308a9083e36281e683bf077c31c85d50c060d4a047c5b5011e16ca0fac247053a23cc1268a3883931ddc540877c833f255c00d408f811e088a0b9c65b109a32fc64081f482df0474228401b854a32f464c82910526006c6e040218392203c3da81730fde0ddc5d38021103205bc0a4819f0356207c2ba837f1846046c24a87d28393067c40f82d9070a20640e489ef1016083c50e802f0fdd083e0cf881f070a20640e489ef101605bc1bb8665104217c440984270aea14f4017898d04ba304c3f7825902f2165404b41c986ee199441082d9033e207c0b787b50fa61254107819f103e17ac50e83bf0a621fbc2ca8d1b1a0e0724679438582de118c3da437796961ed40b987ef033e0e142f4419f8f6a18540cf8393101e00840068173103220843f783a910162e9c3838da50fa6228425d837712e90ea630a819f12550e4e30a819f160d0e2e0348b0682df05bc16c8c0482df05bc407800d104201843da85e902e61fbc1c2c2d506ff0dfc40f416f901e00343da80211032208403085e902e61fbc35781df04b605bc16a880a86ff00bc405437d894a181422187f286f7) (ReplayFast.packedGroup 6 0x2fa086c011000600940a488a7100234643f28495022d03c600880030c4e10744e640bf8aea24c2059c29905620aea052c8550cd2222a03dc07b05be083c6ba407b8026004403d80a503362002052c00d002224ac20580030f8e2fcc06f82b10a15012e13a86e913b2012c37e407b8026009400182d500f2142c60087cd014a05e4639878308c21d3403d87c08043051410b40138022000c4e687ba8023000c0098011041e1eec5af80130022083c12a88610562037c2fb87770f061d340108179056601ee67c83be804330040098011041e01ec42a80d30ed2057c15a825510c2000c12787d9092a1eec0a082b101be17ac298854900421fd203dc0130022083c3dd84670005008605585f70f42111c1d983bf0aea1ddc69484fb0f121e0c0c786bb0e9a0434084850d07ea02fa008c021002600442854031860a2eba008cca900222c12010c2d50062008412a82230286034c0d282c28063188c010c031033a069c03d802111ed01ee018819d034a004c3b4403180620ac4582403181be00c414b807b180100c60098003053600c443087bb02fe06ac3d087bb10c6119c29f885504ee0ec2018c20f1429004e001800d002600c445a81710562037c3e7800d003a2fcc404407b81a635da018c013001a095430a802705ea223401881130e8900c606981a51475004e14b8177000603c400980b30272055c01880df00f610740d040b381a202cc229407b800603c40bb80130272055c08e84410bba182403d41a7834a06741c6407b80f60db458440318c1a00c42ee4177888205da059c24f01a202ca018c5d5056200c4177838c82ef05c4517800301e204e40ab8171049e26540d383ff08a905c628580d30712044e0ce8b04816702cc08982c082af182c48340f184aa180432e80f1056e368c252830501e504e616a85e90ba60474001865d0026263c6758c7705aa05c4584865112020ef4128411d86c204740d2819d0285047616a82971802034c0ab838903860b3c485864d0bd1045e13a813880070b540014113834a0e32001c00300c217a2001c003125502be301833a800701a408b80df000602bc42d82b105320b540fa40af85aa01a4223811701be0ac414c8d950576013c509400382ee045c06f81f1001a202413a8067116a21f41458299115202bc3f687cf0226243c22086fd0e0217744ab873509f215d429f80030a1a0ed42dd411780ce045c00688b5036e20242fb81bb115202bc3e7811d0fd906ee08b8177888e04d208bc177015601a4033886310c20b545e387d903762fa424c877d0f061cbc3a685f1022e075c10141bb852e17c4034806703ee044c06984411712072414f417780ce0b540cd8c0102f206940ce8177001a22d409a85f71a520e341df8d2c82ef01a43fa80690a7e019c430886318d61e0c3a68dad0722218c68385f1077e215406281f7071a1152057c24f02ee02bc06883230bb606ec22b41f7826a216a0bbc0af1599044e2f781130fda06dc16587cf101204761d3890e822717bc2ea85d70ba601a4006885b022610d43fa85750a7e07dc2418151023a185c4c587830ac61d3410584550022034c0bb876884170e442278c510a2507de00685d50bae114c47b845113060044116820b038607da116c3db028e0e92105c5d508a223dc14086130802100c15881f90459044e2f785d503910086089802083bf082c0ef433f84160cfa155c2ab004103c6078802085170a2c010436397aa0082013c027004100c6018802086ab10c401042ef85de008201bc03700410d361a68020869f082c686434994e60082029c05300410d0656b802086770d8c010413d841604f20dcc1b9004107de0fb8020816702cc010419b83360082014c0290041005e00b80208117082c04540a181420082198ca5f00410ca62d78020864b357401043238aaa008218fc6a900410c76272802083cb0794010431784162e9a189c6e300410c465298020861729e4010430993e6008202ec05d00410c162c3802080c7018c01041f983f20082173c32900410a0e14180208353082c0d4422d845a0082115c22b00410196032802085cb162401042c586260082158c30b004106760ce8020834b0694010427f863a008212bc3110041093e1918020841f0c5c01040b1895202c20fdc34b081907de28481fa83e32cfc010417383ee0082099c92b10610406472817280f32d8c3dd822915fa0864114800d0d5e1f3c107824f0f66095c08082b100f104063d982750452003435787cf0f7a1ec40f887b90202159c09989a10b0e008429f80148267185415b827f065204cc0108d6d128e278a080c6af0f9e18cc31883290202268212bc229001a1abc3e7820f049e1ecc10c83b10f82150c12b82b1884e150c13a814506561c0438187350e862c34262858f0ace194c31884c717c1095e13a800d0d5e1f3c3de87b103e22fbc3dc80210af20052114c65d0cd208a2107c5e905b21eec00687cf05aa1edc12787b30a7629d410780210af20d0412b858f1a72037a107c5e905b21eec00686af0f9e093c3d9827504320b543db80290f72095c5a68567118a18cc37f8329041d09561928020849f0b6c1278c490f9d093e16d800d1a961eea123c26b18d909162bc8ab280870c24021421d843a09940f342298f9e00343dd421984521eec033800d0d5e1f3c10c8c488453)) (q (ReplayFast.packedGroup 6 0x231437f8365066a020208ec359001502ee15180bb0559042e0d18a448213099c0b1854e8203049401440fb85be0efa076c29d0d5903661ae8294809f013c43040d58246002a000c151026e182c00040bb817602e441840d185a21b2a062c18d066502fe068802880230b5406a880101b2004462e800a80231ecc062880701f603fc0bc866901da037c2fe80bf000615e40088a1708ce0fda07dc0bf1609031605f8b0501da037c2fe80d5100205e468380c501f503b605f8d95022200ac39e80bf08d2044206ac0bf0f66035414c82d51b2a149415d85e901a605e439e816d02d203b400687f50cd201a44038d0708ce03ee1df87fa81db002c0ab860d19bd035600180df01da09bc3fa82df0bd2000c076826f0fea02fc138825f0f66199433480690016201c63587890d762e343cd87f70156034406980290e7a050424a815f01a903b607680fb010a1fd207dcca901db000c2bc800b001a1fd416f80ed100e03ec0348c6b0dae1e141df87350ff614f426240fb801600341ba87f481db002c00686230fe902fe05f80e78fea0034042800a817f000c05f880105be0c6c18c8303100e00a406f85f701ce1fec654800b01fe110417982b881cf03fc23387b2817f14a405f80ff0fe903663fa80bf804a1eca059c067076102c657080d902aa2eac142863280eb1654144405191b6240201bc305000d007613f8028801700dc00e8051001620240d58a2a80a3014444688cd00390146005812d101100de00580510016202416d888d0c2a02ca00ec01d00162024013c2db00ce17a200ec00b10120b6c45a802710c604d450e83cf04a215d400e88b5004e218c09a800b10120b6c2f585310aea0f3c27d80ab1a5d007627d85eb0a62007441c80370b920a9c37588c511a21e0c28680fb0c4100de27d85eb0a6217a430c87830e9a14344808391024231da013c00b10120b6c097401b851e17dc0b5400b803a20e4013801b0f9e00dc13a8025115200a443e87af0a7e002c2bc811309760054033805f109d00de01288a9003a20e4014800b064a00dc46286ff0dd2019a01bc2e7003a20e45a680bf109e0a740588607006d009e00d8029004e22d400e802f1071009e431832115ce2284013401b803622d40738275003a20e40c68da50f9d006e00e883910fa1ebc00d849501da218c1658b068037006c29d8543111a01d4431808385b20efa03ac01d020220e200dc01d107221f43d7813901da15ac2bd857d003a20e400d887d0f5e218c0b380df051e17dc4b7877d0f12047437886ef0d76293c0c5817b03d60bac1748109021608ec0948083068e01d437b41398036007441c887d0f5e18843c487850e0a1bbc39a811d0272218c0f78b2902ce037a09cc27517620dbc65f85b50486089a08ec01d04e620e200dc01d1072006c005410d8932031c0cc410190fa1ebc076c0ed0dfa243c3e740ed91820402073cb6310c501be0a28b2e8037185400e8839031a006c45480c7004e02742a68275028a25f2013cb0704f5006e30a801b0dd6231434288d10e6a1bfc03782ab004e0cac2a6406f803a20e40c6853f04d615e40ee833f054a091412387810a1e06bc2c783b709f20f9c446401b803a20e40378447003a20e40c6853f0c2a1ebc155802705ea153400d88eb065501be1398b28803b1f3c073801d01fe218a00ec01d101214fc001818901ce09ac3d7802500de22d40b186fd0d961d945e98bb106de243c6238187061e1dd410283f11281039e001801d1012039c431813501da00a406880f10cfa22d2076c0e710c60074404800310fa1ebc056c26b02fa1c0439a86ff141a1bf44ab89490d6a00940c4853f0af22ab45df827d0a260564123821104d20e6412081650aa61c2433782490da607f4056848917fe07ca073c0ed05be17a400182df0cd222d415c87830e9a039a076c02901da034456e40ed9a1600a2073c003003a202407f8467111a371c1df405b969a037a024c09504b5010e06981db1a6500a601485e900861fac334865d0fda00343ec40438092011400180430fa2062402d8cf90ea21c142e087ed01ce199403087d90dd21ec2073c0290bd1016e3d8802901da010c3e88049008a000c0c4853f04d610845754049808600bc3e840298f620b643ec80250fca016c16a811d00c21794298804500861fe4086802901ce1f7a014c0430fa209d41318c470fae1b2c01488c1009104763d887d9008a010c3e887990227063429f8149004a09d43748a0f0dfa0104460819e821b010c3e8802f0fd503c62ba81890095016e3f6800d05b21f62021c04305c603c2021c0f1025e016c3eb810d00861faa086c10d0fbe016c3eb8575079e0d2c14e82ed0fda0e843a98b98821b0ecc70240f18fb200343f6841d0f6103b61df87de817f02ac06780d11072378c3a240b385ea17a203dc4610025013e3e68025114d004e3e080251109004667b86f30e92096448a8b8506f1000e16a85e905aa00440018013009e01ec23181f680f70044107834100f60c740d2886e80f7013c2318002809f004400980030f8e08a43e687cf091e17c42ba84610c2e1f0467283be802701ec05580110006199432e80f1002604343e387cd009e2c643d880bf01be02cc30681a5029902fe0a287b304ea1ef43cb8c730f121e1438286bb0e6a0dac5548461067203b43e083bf07ba) (ReplayFast.packedGroup 6 0x1eec495806708ce21540a380310006287c09f403195ce24ac412800b0046014403f88550f761fd44a88ae7006201bc233825b06fa0a12018c0510fea04ac018407f80a21fd457383b112560064412405195ce28aa018c95115ce002c0118ae1006218ca025c0190fea28ac00c87f515ce002c01182db1aa6014409183db0073129403940198016008c0c684fb0a661e8404080390d6a23044ab805b126e350c28881b50c0e0b142b385770722019c025807f06f6262c24187bb017233540a082a908ce0a3414880a10cde039400c8106810314cc27d808116561d343b387510dde1d2448a88e10016008c09a818d023221443d080b300fe02a4570828500ce2b9c5a38595135602ac04d82a90b921902054c53309f6020459587510dde02cc0058023026a06f42e0883b15ce02a2059c139026606f441d407f831a13ec299800b00fe008a040c00b004604d40c685670af204e403fc6370baa259201cc6cb031a14cc005802310a21e8401c858f0b2a2b9c4a88121023a04443dd883b00b601f405c828f067a1bb403f81e30d0e159c2bb85ad04b618c40e88bbf0282120c0d888d680731d943658755031a046427d85330016008c42887a10a2e14641d581b1036602cc2b385690aee1eec05c80810b721e045df8aeb083e00e401e8855078a0e441cd851117561d4446886ef19aa02541548677046e073c2e485cf03ce03a4265848908e502063aa87bb09f604642998519016615dc2b485670eca02043c7874110a21e842d881cd016a03040da833100ce120c0a08d9109cd030608c84fb10a21e8441d805b051e17f458a86e511fa2d6c1a1846f043502d605c86ab0016008c573895104b6050407140b38016008c3dd80b90eca02043c7818d023214cc3d08b2b0ea21bbc02d88cf058a0aa42e4834515ce0474399830b175d027601787f4811b002c011845308a221a41cd8bab0bb901be0c2808d0d9e0252005c7bb027a1fd407e8825031a14fc22388510f4203042328855028615d42bb8861013a06d40a6883b051e0aa43728463016617a427d83970016238415f806f0169002e06a89510592002a0a6c0c10ea21bbc04a8463165202c20a1c143072203f409e88250fea119442a80c1031a14fc0a68b2b126e0d5c1d184f90b9a0f1c18082a9007207520a6c0fd027a1fd4412818d1859050e07e813d0fea14fc412818d018236c465b413d8f76354c59e40bd85b602f207ec0fd0f760b541df8b3c81fb04f407e89f70006287c3fa892b15ce21842be8aff0f061d34163413d800604f409fc5c10fe904f616a8a1d13ed03f64fb80fd143e1fd207ec0fd0b82000a07ec2cb125503e607e80f88053093c014413985ce00a202ec05d0051018e0318028819f033c01440cd819a00a209bc14f005104d625d802882670c54014412f864e00a2032c065005104a625c802881ef03dc014410f821e00a2092c63b06bd048e31d81908017195c00541218caa002a030c0610015044e1ad800a82230d7400540ef8ca2002a06cc65d00150346332800a8177183400540b58b96089204dc5df03890256000826081270a841aa408d800204f2045c53f0489020629f824680df177c05a406b85420bba024c303022100fe14b841a806f035c6734015802a33fa011c01510b5001e03c8001800200340058037012a001c0118025002a00fc375808d169a024c014403f801a002c01180370002009400a89870a6218040248567000e099c0c286850dbe23445df81d1188e234c13e82c7196e2e8c11c826c806f0524006800b0002001c0118267030a25f40558025002a265c006800b004600040038029017201ba000c001001a002c0178022800300340058023004a1eb443c82750226063429f854d000200dc05582ad0dda1bac34288d11916311c0ec8bbf169e222c01e83b109f633dc0d981b10a2215dc1cc866f04921c24149843f03fa03bc34d4037804a290c00a4001801a1eb400580230226153401280150a7e06341c88001006e222c0688c46806f0e44006800b0046009400a85e5031a0ec401f83c109f6036428887510dde0ab405c802901360932003c025002a180403c8007094a00340058023006e0d34198802900d6037a01bc00d0016001c252803701be0b1415b403780f2159c006800b0046111c5a6818d0dd6231437f8bd30d0a09d4374853f188e2efc1294007800e00dc06f802900f20034005802300d709d45a84007858a012c003800d00bf0204005404b896e0d8a01bc34d065200da023c2570051005e1868028802b00340058047002e003400a81330816002c030865d1062012c2bc82c7032e1d342fb878301be01ac19b40158116005c0258d430ea21bbc0c983610a6615e41a7800d10da24ec02f88850242354c3e3880101760052090c04b0a66005c14388a680bf005c0258d430ea21b440c9800d00161f1c62380228097005c2bc8361069e0034005886d0096197409981210166221429e87c7004601b400ac029002a070402f80de82430034005804b0cba04cc045c017001a002c3d387c70226022a025c00d0016229c025802f008d02162bc8aad0a7a1dfc3b2404b801a002c023800d001604cc03080170af2062402587c6802f005c3e3408186b20c2a00bc00d00161e9c20e8003008a021413a818d005e044c453854d0c02005c014813f0176))) (q (q (ReplayFast.packedGroup 6 0x14cc2ef8dc71a521b5c5ad80351a86304c1c18d4d0a1a09c4106804507da1a940088aed00b90056034801680270054495400f80020034002838b0002003400280130002003400282d9001e006c022400f8002177c29984fb0b2a0ecc6a1800f0c390096000857906a1008e0c98d290105008607d804480372874008401980360abc06f401792560112009c3bf07620b8c3348806801f168c21584230e92097c47089150e9600d41c1832d075a002e3888715040e08042fc84cd16b5002616e830300723652003c10f05ed000600080d1160d00060028001000e002400c8145001e004c00b857904de0b84005802300420cbc24a87890e0a0dac19a803f0e7213ec29980431835008648287cc802f000450f800e8027003c06c8a2a8017111c03d40018012003c00c80450002064c03c800a800f004c0078005000e04bc00b80250082008a00bc12f1a3e03740334007800a001c009c0050012003c00c802105c2004c05f8a1d0052005c06f80310f9a013448b403184de15e446185f70f121e143828735155a1f040a4821306d605e419a8d29007d004e170802308c22874009402985aa347c02682bc80430014004800f00320114000819300171f3404280da801300140048003000f001c0224009800a01ac3e6800f001214f406d40098032003c0028003008a15d40048495028a06b4310826504f21e243c187870e0a1bbc3a68743173a04143cb80210462287409887c1084e139a004c003008a001400c8575001e002422387bd0f2e018406f81cb008e02ec02f829d005203cc09489948013000c02285750046123c57f87890f061e1437786bb0e5e1d3439a8105138600240a280c7021a0e544a7819500b21a4c05b8797023d00260118003008a002406f857515fe1e1439a89c30f061d3408287890dde1c1412e80b70f2e07a408f821c8013011c00580bb00461184009854900be0a7401482db009600240f283d8801f003c3fa803b0079003e01e800500320524007853f04ea013c0c48579006205f446f86fd0066255c05683810a2500c60028025004600040188044809f0014035803d80f2003a014c11d00c5003e00780290fea00ee00080110fe100a6007801900da21843d68879005202b4036800f10c200040018836805301b40078861003200a40c482670292009429f857900a21ba450786fd007a00ec4a48957042a144c13e8b4500ad00a6430804f000220dc05f804d00522dc4160406d801e001400c80f100d700040018044801f003c3d9406381ee0bea030c25d032a060c08c828f0bee230c3be87890de21c14377812702960a9c06580a7014608ba007c7cd0f76003c00c80630546111c00181890b060b5404287c1077e065c16385f70e9a0c1c3c182b8801f1ecc3dd802300320184022800f009d0186017804e801f09d400181890af214fc24781630212082408b81ad02b61b2c3c4813b084605640ec86e1047e003c10a405589f60f74287401980aa00640308a2a8097011c025807c8033039c002801900c224aa00cc063003208643e64067819a0e22031c02f0089002e05d800a80bb01a404f405584962c1a029c01d05b2014a005c2a10015014e0298137062607b2028c42706a5012e05d81130095013614b8018809705cc17c4039860625544b44037806e01740318993007101061698040806304d4018404192aa010c701838880730c7c3b84031817e2652016c7890f061bbc3a68c9880330004022400580322184002802d104a00bc1e787f4803f16546094005800a354c3fa801910c200b40178824800b0064430802d104a001404e400b808e07e403580f705fd00160e38855003221842ba84fb0a6600b441281190016008c3d082db0bd200142ed8d03053a260c41d84830bee230c5a48d290efa1e243c280ab019e064c47086bb0e6a1eec5ff80f508ce08cc04782ca800b002c011801910c215d427d85331a5e094442a802d104a006443080ab03fe064c00f82db0016008c2f4802d000a1da200fc00b0046015416d85e90032218400f87bb08ce0b2c692837304b23342002c2db000a1ce41a481b901120134480807700ba03bc0928047062100b600c886100061eec2be802d0fea0b5421a8d5310aa119c05e85f11382075c3be402d80060064430800b004600b46e385c10e9a1e0c16a892b004e0b2a016c02d0a622c22016c003062e006443087bb028e215402084211555009e0ba82b9017e05ba00cc019005a0144025882480330144412802d0032009c3fa402d8072074c0288825007200b411e8051104a002c011853f031a08d442a83b1006218b4220800b00460144412808d09f22592018c03100ce20ec2fe8051104a08d409580390016008c42a853f023201b437286eb122a234403f806f175e0bf422083d480df01bc31b407f8ace0a1410f8cb680df174c2ea808c80db014402d882480cf0144412812b0016008c30382c50126019c1988285088631640764067853a0b140058023026a12945d780f9014100e602888250016008c1b383570fea21543dd806700fe0a14172803880cf01b408d806f026a019c0ef407f8016008c3dd8051104a0d9c3fa818d06ae21542988119006201fc04c806704b60e1405885d50bde025422886e50dd60e441fc89150d0a23440b08aeb196e131c2d6864080ff0d5c11a885480a3) (ReplayFast.packedGroup 5 0x404189801903f208aa003c01d026e0c4c4c9807d02e6001c115402180f200843e68017000217c416c857500461ecc50e87c11732075c3b140238002002400180450be20634694402180f200843e682d90046104c3d940238aea00240018045031a008c05583e90395008e0048003008a00042f8801e8043006c3e3401f8882265422a8483072237f200dc01708c601e43e6801708c6006c0048003008a063400b848f000217c429f84610aea37f43e08071059a0e443c187650e9a271449b835709f2054c1d1858f01c20f0a00dc4470022005a006c065003500160068004802f000400680168037335c01b4019819e1dc200bc38b0009005623b80138246117a008ca5700220004006800500120a0c00180450aea004c29e8015055e025c06f8179005a230a00ac4270a7a15d400085f1003d004e009812d1109004e23180ea8023005c5b2400f8cd2014a005c4fb0002165467b86f30e921d3447089150ece1d2c1c1803504660cb44d583ad084610ac005400980020034002800f002a00240178010801f004400085f1001214fc11080130002003400282df001200442e081c7001e1e8c432808701be012417883031b2a00ac0e181a880270044004853f050e0112008c001001a00141c580110026006423387cc8033000400686230009004e000800d000a004416f800f014a17a2008c009008a14fc0c485790022109c081808a80230004007800d14c10026000800d000a006400880090be2004c03483d709f614cc2ef802511c2245401a8cf515ea2d6c16b81311a521b5c0c082710121004e000800900320044006800505be006c013877d11c2245400085f10025006e0048019002200040068005003614f42138461125600841b3803f037e0dc46c981e0804300042f88579003d006e00080090be20064008800d000a0b7c0078579110a01c43be88e1122a004e14b83a1066a2bd4209400980320004006800501fe00640088001001a001416f841300020034002800f00320b7c0088013003615e45cc87630bd211043348a81001237ca00dc88b0636045438d80d30215004e000801900220034002800f0026006c445831b022a2c140d1871a8037000400c8011001a0014213801b07ae19a46b5401b8af201d400040198002006c2f88045032634a400780190a7a0a1a00cc045001a001400c87fa803700040068005071601140078001001a001416c8017100e222c213861d0825005e000800d16c60012007c001001a001400785f1002e008c010400f801e006c000800d0106001200dc5c10001005e00085f10eee1e1439a87830e9a1df448a88e1001a00142bc859509f6)) (q (ReplayFast.packedGroup 4 0xc022800d031a001c0008d070f99001e005800d0012000c022800f0002001416c81c7000e037c02d85fd03ae1b92003c001000a0b64003800902ce032417881fb07e6184407c82f6801f0634003801701860002005c0090002001400b8083001e19a406b800b00f230fc05784670879003e000800505b20574041800900060114006818d000e005c00787cd0aea17c424a81990156007a007c0090002000c022800d031a001c00b80c3120900360008005000e005c16c800d0026003c2f88ac10aea3392009c0011a960012007c0170002201c50e82510882005400983db00e5003600080050046020c3d987fb08ce005a005c001000a002417284b70611001e00080050012003c0108017001200040068003008a046401288070a7e063400c800700aa1d343b38b990015001e00c84fb0012006c00688a7000601140108025100e063429f800105b2159c00380df0bfa0a3c22081d70dca1d2415485110156249a003c01d0192001c1858ca2804b005c16c8a1d1209006600680190041008e16c84128033005c0418904801b003400c80090006031402240198a7e003600b80010be20b642ba80190c2e339400b800d0041006600c80010b2a14cc2f888470002005c2f884df0945006600b802105b2003623383f70bd5001e00e800d000e) (ReplayFast.packedGroup 1 0x2001400d800705b2000c6a588a68007002400d80070006011400b8011001e1f1a003c001000a0b64009800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296182 : (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) p2296182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h56 h58 h60 h64 h75 h91 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1064,(R u101 Z1937 101),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z335 7),Z4103,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1213,(R u101 Z2322 101),Z3331⟩,⟨Z661,Z1499,(R u57 Z2499 57),Z3617⟩,⟨(R u50 Z871 50),(R u37 (R u1 Z1666 1) 37),(R u50 Z2770 50),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1115,(R u56 Z2023 56),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R u121 Z1279 121),Z2358,Z3390⟩,⟨Z702,Z1542,Z2623,Z3668⟩,⟨Z902,Z1756,Z2850,Z3909⟩⟩,⟨⟨⟨Z161,Z4053,Z161,Z161⟩,(R u7 Z1148 7),(R u121 (R u107 Z2093 107) 121),(R Z3232 u64 64)⟩,⟨Z456,(R Z1339 u122 122),Z2378,Z3498⟩,⟨Z771,Z1568,(R u50 Z2663 50),Z3759⟩,⟨Z956,Z1856,(R u57 Z2921 57),(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z289,Z4077,Z289,Z289⟩,Z1187,(R u44 Z2234 44),Z3294⟩,⟨(R u44 Z564 44),(R u124 Z1435 124),(R u44 Z2440 44),Z3534⟩,⟨(R u1 Z814 1),Z1606,(R u101 Z2745 101),Z3823⟩,⟨Z1018,(R u101 Z1896 101),(R (R (R Z3024 u27 27) u43 43) u60 60),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3998,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z339 7),Z4109,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1225,Z2333,Z3339⟩,⟨(R Z675 u30 30),Z1530,(R u121 Z2532 121),Z3632⟩,⟨(R u50 Z877 50),(R u101 (R u65 Z1692 65) 101),Z2799,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1125,(R u56 Z2030 56),Z3198⟩,⟨⟨(R Z410 u11 11),Z4139,(R Z410 u11 11),(R Z410 u11 11)⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3432⟩,⟨(R u7 Z713 7),Z1546,(R Z2642 u123 123),Z3691⟩,⟨(R Z913 u114 114),(R Z1763 u114 114),(R Z2857 u120 120),Z3925⟩⟩,⟨⟨⟨Z180,Z4058,Z180,Z180⟩,(R u71 Z1163 71),(R u44 Z2128 44),(R Z3236 u64 64)⟩,⟨Z460,(R u91 (R u75 Z1373 75) 91),Z2385,Z3508⟩,⟨Z777,(R Z1579 u27 27),(R u124 Z2693 124),Z3775⟩,⟨Z971,(R Z1869 u108 108),(R u57 Z2925 57),(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,(R u37 Z2278 37),(R u124 Z3303 124)⟩,⟨Z603,(R Z1470 u30 30),Z2464,Z3566⟩,⟨(R u65 Z843 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 (R u50 Z2754 50) 56),Z3829⟩,⟨Z1025,(R u101 (R Z1904 u69 69) 101),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1098 u30 30),(R u37 (R u7 Z1971 7) 37),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z362 71),Z4115,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1244 57),Z2342,Z3373⟩,⟨Z682,Z1534,(R (R u50 Z2565 50) u58 58),Z3644⟩,⟨Z881,Z1712,(R u56 Z2807 56),Z3883⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,(R u7 Z1132 7),Z2050,(R Z3205 u122 122)⟩,⟨⟨Z444,Z4160,Z444,Z444⟩,Z1322,Z2369,Z3445⟩,⟨(R u7 Z725 7),Z1551,Z2647,Z3713⟩,⟨Z921,(R Z1814 u67 67),(R u56 Z2875 56),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z261,Z4065,Z261,Z261⟩,(R u71 Z1171 71),(R (R Z2164 u108 108) u122 122),Z3247⟩,⟨Z485,(R u91 Z1421 91),(R u107 Z2409 107),Z3515⟩,⟨Z799,(R u91 Z1584 91),(R u37 Z2710 37),Z3783⟩,⟨(R Z992 u28 28),(R u37 Z1879 37),(R (R u57 Z2929 57) u58 58),Z3960⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4089,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u56 Z1198 56),(R u37 Z2291 37),Z3318⟩,⟨Z615,Z1489,(R Z2484 u108 108),Z3589⟩,⟨(R u65 Z853 65),Z1641,(R u50 Z2760 50),Z3853⟩,⟨(R Z1046 u5 5),(R u37 Z1909 37),(R u57 Z3106 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4008,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1106,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4123,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1268 121),Z2348,Z3384⟩,⟨Z690,Z1538,Z2616,Z3661⟩,⟨Z891,Z1734,(R u56 Z2815 56),Z3897⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,(R u7 Z1141 7),(R Z2061 u120 120),(R Z3210 u122 122)⟩,⟨Z452,Z1331,Z2373,Z3456⟩,⟨Z764,Z1556,(R u56 Z2653 56),Z3746⟩,⟨(R u91 Z945 91),Z1841,(R (R u56 Z2884 56) u64 64),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4069,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,(R u107 Z2207 107),(R Z3262 u123 123)⟩,⟨(R (R Z489 u73 73) u76 76),(R u124 (R u91 Z1427 91) 124),(R Z2432 u79 79),Z3524⟩,⟨(R (R Z807 u76 76) u79 79),(R u91 Z1592 91),(R u101 Z2732 101),Z3789⟩,⟨(R Z996 u28 28),(R u101 Z1890 101),(R u121 Z2942 121),Z3965⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4099,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1202 56),(R u101 Z2310 101),Z3324⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1495,Z2488,Z3613⟩,⟨Z864,Z1654,(R u56 (R u50 Z2766 50) 56),Z3866⟩,⟨Z1054,(R u101 Z1932 101),(R u57 Z3116 57),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1067,(R u101 Z1938 101),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z336 7),Z4104,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1219,Z2329,Z3333⟩,⟨Z663,Z1527,(R u57 Z2503 57),Z3618⟩,⟨(R u50 Z873 50),(R u37 (R u1 Z1672 1) 37),(R u50 Z2771 50),Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1120,(R u56 Z2025 56),Z3186⟩,⟨⟨(R u1 Z392 1),Z4133,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1288,Z2359,Z3401⟩,⟨Z703,Z1543,Z2626,Z3670⟩,⟨Z904,(R Z1759 u114 114),(R Z2853 u120 120),Z3915⟩⟩,⟨⟨⟨Z163,Z4054,Z163,Z163⟩,(R u7 Z1149 7),(R u121 Z2096 121),(R Z3233 u64 64)⟩,⟨Z457,(R Z1340 u122 122),Z2379,Z3500⟩,⟨Z772,Z1569,(R u56 Z2666 56),Z3762⟩,⟨(R u91 Z958 91),(R Z1865 u108 108),(R u57 Z2922 57),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z290,Z4078,Z290,Z290⟩,(R u56 Z1189 56),(R u44 Z2236 44),(R u124 Z3296 124)⟩,⟨(R (R Z567 u11 11) u28 28),(R u124 Z1438 124),Z2444,Z3545⟩,⟨(R u1 Z817 1),Z1614,(R u101 Z2746 101),Z3826⟩,⟨Z1019,(R u101 Z1898 101),(R u124 Z3096 124),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3999,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1076,Z1957,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z341 7),Z4112,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1233 u120 120),Z2335,Z3351⟩,⟨(R Z677 u30 30),Z1531,(R Z2537 u114 114),Z3635⟩,⟨Z878,(R u101 (R u65 Z1698 65) 101),(R (R Z2800 u114 114) u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1126,(R u56 Z2031 56),Z3199⟩,⟨⟨Z440,Z4148,Z440,Z440⟩,(R (R Z1313 u30 30) u58 58),Z2366,Z3433⟩,⟨(R u7 Z714 7),Z1547,(R Z2644 u123 123),Z3696⟩,⟨(R Z914 u114 114),Z1765,(R u56 Z2862 56),Z3929⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4060,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u71 Z1165 71),(R Z2142 u58 58),Z3240⟩,⟨Z462,(R u91 (R u75 Z1375 75) 91),Z2386,Z3509⟩,⟨Z778,(R u91 Z1580 91),(R (R Z2696 u114 114) u120 120),Z3776⟩,⟨Z973,(R Z1870 u108 108),(R u57 Z2926 57),(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4084,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u56 Z1195 56),(R u37 Z2281 37),(R u124 Z3309 124)⟩,⟨Z605,(R Z1472 u30 30),Z2475,Z3568⟩,⟨(R u65 Z845 65),(R (R Z1630 u30 30) u64 64),(R u56 Z2755 56),Z3830⟩,⟨Z1032,Z1905,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1100 u30 30),(R u37 (R u7 Z1973 7) 37),Z3155⟩,⟨⟨(R u71 Z363 71),Z4118,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1245 57),Z2343,Z3375⟩,⟨Z685,Z1535,(R (R u50 Z2567 50) u58 58),Z3645⟩,⟨(R u50 Z882 50),(R u50 Z1726 50),(R u56 Z2808 56),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4027,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1135 7),Z2052,(R Z3206 u122 122)⟩,⟨⟨Z446,Z4161,Z446,Z446⟩,Z1325,Z2370,Z3449⟩,⟨Z758,Z1552,(R u56 (R u50 Z2648 50) 56),Z3733⟩,⟨Z924,Z1818,(R (R u56 Z2880 56) u64 64),(R Z3940 u76 76)⟩⟩,⟨⟨⟨Z264,Z4066,Z264,Z264⟩,(R u71 Z1174 71),(R (R Z2166 u108 108) u122 122),(R Z3258 u123 123)⟩,⟨Z486,(R u91 Z1422 91),Z2411,Z3517⟩,⟨Z800,(R u91 Z1586 91),(R u37 Z2716 37),Z3784⟩,⟨Z993,(R u37 Z1880 37),(R u121 Z2939 121),Z3961⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4090,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1199,Z2299,Z3319⟩,⟨(R Z620 u5 5),Z1490,Z2485,Z3596⟩,⟨(R u65 Z854 65),Z1642,Z2762,Z3854⟩,⟨(R Z1049 u5 5),(R u37 Z1911 37),(R u57 Z3110 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1107,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4128,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1270 121),Z2349,Z3385⟩,⟨Z694,Z1539,Z2617,Z3663⟩,⟨Z892,Z1749,Z2824,Z3899⟩⟩,⟨⟨⟨Z155,Z4050,Z155,Z155⟩,(R u7 Z1143 7),(R u57 Z2070 57),Z3211⟩,⟨Z453,(R Z1336 u122 122),Z2374,Z3458⟩,⟨Z768,Z1557,(R u56 Z2654 56),Z3754⟩,⟨Z947,Z1845,(R (R u56 Z2885 56) u64 64),(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z285,Z4070,Z285,Z285⟩,Z1183,(R u107 (R u75 Z2211 75) 107),(R Z3263 u123 123)⟩,⟨(R (R Z490 u73 73) u76 76),(R u124 (R u91 Z1429 91) 124),Z2435,Z3528⟩,⟨(R Z808 u79 79),Z1594,(R u101 Z2736 101),Z3792⟩,⟨Z1014,(R u101 Z1891 101),(R u121 Z2944 121),Z3966⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4100,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1203,(R u101 Z2311 101),Z3325⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1496,(R u57 (R u50 Z2490 50) 57),Z3614⟩,⟨Z866,Z1655,(R u56 Z2767 56),Z3868⟩,⟨Z1056,(R u101 Z1933 101),(R u57 Z3117 57),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z337 7),Z4105,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1220,Z2330,Z3335⟩,⟨(R Z673 u30 30),Z1528,(R u121 Z2525 121),Z3619⟩,⟨Z875,(R u37 (R u1 Z1677 1) 37),(R u50 Z2772 50),Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4019,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1123,(R u56 Z2027 56),Z3187⟩,⟨⟨(R u1 Z395 1),Z4135,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2361,Z3408⟩,⟨Z704,Z1544,Z2630,Z3689⟩,⟨Z907,(R Z1761 u114 114),(R Z2855 u120 120),Z3918⟩⟩,⟨⟨⟨Z164,Z4055,Z164,Z164⟩,(R u71 Z1158 71),(R u121 (R u107 Z2102 107) 121),(R Z3234 u64 64)⟩,⟨Z458,(R u91 (R u75 Z1370 75) 91),Z2381,Z3501⟩,⟨Z774,(R Z1574 u27 27),(R u124 Z2681 124),Z3763⟩,⟨(R Z966 u67 67),(R Z1866 u108 108),(R u57 Z2923 57),(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z293,Z4079,Z293,Z293⟩,(R u56 Z1191 56),(R u44 Z2238 44),(R u124 Z3297 124)⟩,⟨Z599,Z1447,(R u44 Z2453 44),Z3563⟩,⟨(R u1 Z823 1),(R (R Z1627 u28 28) u30 30),Z2748,Z3827⟩,⟨Z1022,(R u101 Z1899 101),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z3971⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z1077,Z1958,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z343 7),Z4113,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1235,Z2339,Z3353⟩,⟨(R Z678 u30 30),Z1532,(R (R u50 Z2562 50) u58 58),Z3639⟩,⟨(R u50 Z879 50),(R u101 (R u65 Z1703 65) 101),(R (R Z2802 u114 114) u120 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1127,Z2033,Z3200⟩,⟨⟨Z441,Z4151,Z441,Z441⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2367,Z3434⟩,⟨(R u7 Z719 7),Z1548,(R Z2645 u123 123),Z3708⟩,⟨(R Z916 u114 114),(R Z1787 u43 43),(R u56 Z2863 56),Z3935⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4063,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u71 Z1167 71),Z2150,Z3241⟩,⟨Z483,(R u91 (R u75 Z1381 75) 91),Z2392,Z3510⟩,⟨Z780,Z1581,Z2700,Z3778⟩,⟨Z976,(R u37 Z1873 37),(R u57 Z2927 57),(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4085,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1196,(R u37 Z2285 37),(R Z3314 u120 120)⟩,⟨Z609,Z1475,(R Z2482 u108 108),Z3569⟩,⟨(R u65 Z847 65),(R (R Z1631 u28 28) u64 64),(R u56 Z2757 56),Z3832⟩,⟨Z1038,(R u37 Z1906 37),(R u124 (R (R Z3103 u108 108) u123 123) 124),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1102 u30 30),(R u37 (R u7 Z1974 7) 37),Z3158⟩,⟨⟨(R u71 Z365 71),Z4119,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1254 57),Z2345,Z3380⟩,⟨Z687,Z1536,Z2594,Z3651⟩,⟨(R u50 Z884 50),(R u50 Z1729 50),(R u56 Z2811 56),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4029,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),Z2055,(R Z3207 u122 122)⟩,⟨⟨Z447,Z4167,Z447,Z447⟩,Z1326,Z2371,Z3452⟩,⟨Z759,Z1553,(R u50 Z2650 50),Z3738⟩,⟨(R Z938 u27 27),(R u44 Z1829 44),(R (R u56 Z2881 56) u64 64),(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z267,Z4067,Z267,Z267⟩,(R u71 Z1175 71),(R (R Z2167 u108 108) u122 122),(R Z3259 u123 123)⟩,⟨(R (R Z487 u73 73) u76 76),(R u124 (R u91 Z1424 91) 124),(R u107 Z2414 107),Z3519⟩,⟨(R (R Z805 u76 76) u79 79),Z1588,Z2722,Z3786⟩,⟨(R Z994 u28 28),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z3962⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4093,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1200 56),(R u101 Z2304 101),Z3321⟩,⟨(R Z621 u5 5),Z1493,(R Z2486 u108 108),Z3610⟩,⟨(R u65 Z856 65),Z1644,(R u56 (R u50 Z2764 50) 56),Z3857⟩,⟨Z1050,(R u37 Z1912 37),(R u57 Z3111 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1109,(R u101 (R u71 Z2000 71) 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4129,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 (R u91 Z1274 91) 121),Z2351,Z3386⟩,⟨Z699,Z1540,Z2618,Z3665⟩,⟨Z895,Z1751,Z2843,Z3903⟩⟩,⟨⟨⟨Z158,Z4051,Z158,Z158⟩,(R u7 Z1145 7),(R u57 Z2074 57),Z3229⟩,⟨Z454,(R Z1337 u122 122),Z2375,Z3469⟩,⟨Z769,Z1562,(R u56 (R u50 Z2659 50) 56),Z3756⟩,⟨(R u91 Z948 91),Z1847,(R u57 Z2919 57),(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,Z1184,(R u107 (R u75 Z2214 75) 107),(R u124 Z3291 124)⟩,⟨Z557,Z1431,(R u44 Z2436 44),Z3530⟩,⟨(R (R Z809 u76 76) u79 79),(R u91 Z1597 91),(R u101 Z2738 101),Z3801⟩,⟨Z1016,(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3967⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4101,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1209,(R u101 Z2317 101),Z3327⟩,⟨Z652,Z1497,(R u57 (R u50 Z2493 50) 57),Z3615⟩,⟨(R u50 Z868 50),Z1656,(R u56 Z2768 56),Z3873⟩,⟨Z1058,(R u101 Z1934 101),(R u57 Z3118 57),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),(R u101 Z1940 101),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z338 7),Z4107,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1222,Z2332,Z3337⟩,⟨Z674,Z1529,(R u121 Z2529 121),Z3620⟩,⟨Z876,(R u37 (R u1 Z1678 1) 37),Z2788,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1124,(R u56 Z2028 56),Z3188⟩,⟨⟨(R u1 Z396 1),Z4138,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2362,Z3412⟩,⟨(R u7 Z707 7),Z1545,(R Z2641 u123 123),Z3690⟩,⟨(R Z912 u114 114),(R Z1762 u114 114),(R Z2856 u120 120),Z3921⟩⟩,⟨⟨⟨Z179,Z4056,Z179,Z179⟩,(R u71 Z1161 71),Z2117,(R Z3235 u64 64)⟩,⟨Z459,(R u91 Z1372 91),Z2382,Z3505⟩,⟨Z775,(R Z1578 u27 27),(R u124 Z2682 124),Z3764⟩,⟨Z970,(R Z1868 u108 108),(R u57 Z2924 57),(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4080,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1193,(R u44 Z2241 44),(R u124 Z3302 124)⟩,⟨Z602,(R Z1469 u30 30),(R Z2459 u64 64),Z3564⟩,⟨(R u65 Z840 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2753,Z3828⟩,⟨Z1023,(R u101 Z1901 101),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1097 u30 30),(R u37 (R u7 Z1962 7) 37),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z344 7),Z4114,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1242 57),Z2341,Z3372⟩,⟨Z680,Z1533,(R (R u50 Z2563 50) u58 58),Z3642⟩,⟨(R u50 Z880 50),(R u101 (R u65 Z1704 65) 101),Z2806,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2048,Z3204⟩,⟨⟨Z443,Z4152,Z443,Z443⟩,Z1319,Z2368,Z3439⟩,⟨(R u7 Z720 7),Z1550,(R Z2646 u123 123),Z3710⟩,⟨Z917,(R u107 Z1799 107),(R u56 Z2866 56),Z3937⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,(R u71 Z1169 71),Z2161,Z3246⟩,⟨Z484,(R (R u91 Z1389 91) u123 123),(R Z2404 u43 43),Z3512⟩,⟨Z798,Z1583,(R u37 Z2703 37),Z3780⟩,⟨(R Z991 u28 28),(R u37 Z1875 37),(R u57 Z2928 57),(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4086,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u56 Z1197 56),(R u37 Z2287 37),Z3317⟩,⟨Z612,Z1487,(R Z2483 u108 108),Z3570⟩,⟨(R u65 Z849 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u50 Z2758 50),Z3833⟩,⟨(R Z1044 u5 5),(R u37 Z1908 37),Z3105,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4007,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1103,(R u101 (R u71 Z1988 71) 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4122,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 (R u91 Z1265 91) 121),Z2346,Z3382⟩,⟨Z689,Z1537,Z2615,Z3660⟩,⟨Z885,(R u50 Z1732 50),(R u56 Z2813 56),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),(R Z2058 u120 120),(R Z3209 u122 122)⟩,⟨Z450,Z1328,Z2372,Z3454⟩,⟨Z761,Z1555,(R u50 Z2651 50),Z3739⟩,⟨(R Z943 u27 27),Z1831,(R (R u56 Z2883 56) u64 64),(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4068,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1177,(R (R Z2169 u108 108) u122 122),(R Z3260 u123 123)⟩,⟨(R (R Z488 u73 73) u76 76),(R u91 Z1425 91),(R u107 Z2420 107),Z3521⟩,⟨(R (R Z806 u76 76) u79 79),(R u91 Z1590 91),(R u101 Z2729 101),Z3787⟩,⟨(R Z995 u28 28),(R u101 Z1889 101),(R u121 Z2941 121),Z3964⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1201 56),(R u101 Z2307 101),Z3322⟩,⟨Z635,Z1494,(R Z2487 u108 108),Z3611⟩,⟨Z859,Z1653,(R u56 (R u50 Z2765 50) 56),Z3861⟩,⟨Z1051,(R u37 Z1913 37),(R u57 Z3112 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1112,Z2011,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u91 Z1276 91) 121),Z2356,Z3388⟩,⟨Z701,Z1541,Z2619,Z3666⟩,⟨Z901,Z1753,Z2847,Z3907⟩⟩,⟨⟨⟨Z160,Z4052,Z160,Z160⟩,(R u7 Z1146 7),(R u57 Z2083 57),Z3231⟩,⟨Z455,(R Z1338 u122 122),Z2376,Z3495⟩,⟨Z770,Z1563,(R u56 (R u50 Z2660 50) 56),Z3757⟩,⟨(R u91 Z952 91),Z1850,(R u57 Z2920 57),(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z288,Z4074,Z288,Z288⟩,(R u56 Z1186 56),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3293⟩,⟨(R u44 Z559 44),(R u124 Z1433 124),Z2437,Z3531⟩,⟨Z811,(R Z1603 u79 79),(R u101 Z2742 101),Z3806⟩,⟨Z1017,(R u101 Z1895 101),(R u57 Z3010 57),Z3968⟩⟩,⟨⟨⟨Z334,Z4102,Z334,Z334⟩,Z1210,(R u101 Z2320 101),Z3328⟩,⟨Z654,Z1498,(R u57 (R u50 Z2497 50) 57),Z3616⟩,⟨Z869,Z1658,(R u56 Z2769 56),Z3874⟩,⟨Z1060,(R u101 Z1936 101),(R u57 Z3124 57),Z3989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296182 ok2296182)
