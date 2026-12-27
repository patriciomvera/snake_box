import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (lf 2751766533) (lf 1441187619047604256) (lf 7449960547)) (node (node (lf 3288604689) (lf 105563585773596) (lf 3288604689) (lf 3288604689)) (lf 32438747504683) (lf 6107603027) (lf 1657385143260282928)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 14967087323) (lf 14093884496544902529086)) (node (lf 4228112407) (lf 11585104751532957909034) (lf 12986944728738600517664) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 125908377247941) (lf 68726792478765)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 11068262641749675245580) (lf 12544200349672429731860) (lf 2056371)) (node (lf 101715094462613) (lf 1466419) (lf 53332555767837) (lf 3162371)) (node (lf 35736342749209) (lf 9224227823600260169882) (lf 15369789603) (lf 3359031))) (node (node (node (lf 1188963496839159812) (lf 3219847) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 127005875298467) (lf 1925325) (lf 130307497500845)) (node (node (lf 1946329093) (lf 116560447045686) (lf 1946329093) (lf 1946329093)) (lf 8707709976289488486540) (lf 990910679573102740) (lf 2056315)) (node (lf 50031738740763) (lf 169328146415636) (lf 123709890863261) (lf 3178761)) (node (lf 123705863954585) (lf 35738356211759) (lf 1062977070778040516) (lf 3506497))) (node (node (node (lf 112710479093893) (lf 85772107743256) (lf 112710479093893) (lf 112710479093893)) (lf 10920940888539839889416) (lf 15906480325) (lf 69826438291503)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 11745452199) (lf 53332287332377) (lf 16846250171)) (node (lf 121506572230805) (lf 855785096552530070) (lf 12913153249393756520478) (lf 3408153)) (node (lf 6644080675) (lf 106115691372703) (lf 1044962122311188646) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (lf 6778363941) (lf 106115691389089) (lf 109412288176133265261609002)) (node (node (lf 10805715085) (lf 123155772080156) (lf 10805715085) (lf 10805715085)) (lf 10994736874783114616866) (lf 14430150867) (lf 974947)) (node (node (lf 963870386419851410) (lf 139652339056726) (lf 963870386419851410) (lf 963870386419851410)) (lf 91880723694654925561987088) (lf 14967070931) (lf 17114816751)) (node (lf 10805829783) (lf 138001528627387) (lf 15101321437) (lf 3375405))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 125358554316997) (lf 8389501005)) (node (node (lf 12013723795) (lf 105564659515436) (lf 12013723795) (lf 12013723795)) (lf 97318390292645) (lf 121510599237843) (lf 137454121795762)) (node (lf 119307817394327) (lf 417811) (lf 68725718556749) (lf 3252619)) (node (lf 35736342732817) (lf 139100906021037) (lf 1053968771944571042) (lf 3506487))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (lf 1035927981128999074) (lf 5436448837) (lf 1067481769849749676)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 103367511432038939215052822) (lf 8389615675)) (node (lf 102815008792731) (lf 34638307581975) (lf 139103053717661) (lf 3195149)) (node (lf 106113677893777) (lf 69823350956063) (lf 1062977070777794724) (lf 3227973))) (node (node (node (lf 385055) (lf 105563317338136) (lf 385055) (lf 385055)) (lf 101716705222823) (lf 15906480269) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 1753174) (lf 47830836387863) (lf 47830836387863)) (lf 16040452263) (lf 15101272279) (lf 1711436586065690716)) (node (lf 6936696433977169445004) (lf 106115288719529) (lf 140202699579551) (lf 3244315)) (node (lf 12013838499) (lf 140200551866543) (lf 7047274597) (lf 3408215)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 12953559225) (lf 16846282987)) (node (node (lf 14026940553) (lf 94569274638376) (lf 14026940553) (lf 14026940553)) (lf 129204227498147) (lf 14430134419) (lf 1007699)) (node (node (lf 48929945346069) (lf 139653010145376) (lf 48929945346069) (lf 48929945346069)) (lf 106114751766697) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (lf 12819095707) (lf 138001528610971) (lf 6913040483) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 21878194247) (lf 68726792429613)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (lf 130303739125925) (lf 117112149942421) (lf 7986798679)) (node (lf 119309428072601) (lf 3959840787) (lf 105181121517887267174711324) (lf 3326211)) (node (lf 53330676293657) (lf 1135012671898730668) (lf 13134568226422340206660) (lf 3440955))) (node (node (node (lf 92369178402948) (lf 3539325) (lf 92369178402948) (lf 92369178402948)) (lf 26940786663461) (lf 6241755205) (lf 7449960551)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 7449468971) (lf 999917878962176150) (lf 114248139091603012690067514)) (node (lf 981871590655615122) (lf 11437512780695877238806) (lf 1826911) (lf 3244303)) (node (lf 123705863905425) (lf 69823216672815) (lf 108203214782563847118798918) (lf 3162443))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 128104447385737) (lf 53331750395921) (lf 139654017630382)) (node (node (lf 10256777031044749778962) (lf 2064508) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416622125) (lf 14564368537) (lf 1711436586065690716)) (node (lf 8117414155484147122316) (lf 12416639145) (lf 1843297) (lf 3490077)) (node (lf 15235080355) (lf 9371810785588751548590) (lf 15638257893) (lf 3490139)))) (node (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 55531042086981) (lf 7315742821)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 129205167022243) (lf 51132995624981) (lf 679987)) (node (node (lf 10330573015638421454868) (lf 138553901154406) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 864788446912544936) (lf 68725718605909) (lf 2072801)) (node (lf 14966841503) (lf 9224227824150620029098) (lf 6913024035) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3539315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 745549) (lf 139104127639781)) (node (node (lf 5704425491) (lf 139649520484396) (lf 5704425491) (lf 5704425491)) (lf 130303739076749) (lf 990910679573217476) (lf 1908921)) (node (lf 7969822186296669536392) (lf 12550824099) (lf 139103053766813) (lf 3482023)) (node (lf 88521357631641) (lf 35738356244535) (lf 128108474425541) (lf 3375425))) (node (node (node (lf 86321394720901) (lf 3441023) (lf 86321394720901) (lf 86321394720901)) (lf 26940786647049) (lf 7315496973) (lf 7449927727)) (node (node (lf 954846693886673028) (lf 116561118134336) (lf 954846693886673028) (lf 954846693886673028)) (lf 91277957943850287122169894) (lf 1777753) (lf 16980598971)) (node (lf 10478164982626875768844) (lf 105015642841239) (lf 53332690001951) (lf 3211543)) (node (lf 8265006124671490523280) (lf 106115691405487) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 2214731789) (lf 139648178307096) (lf 2214731789) (lf 2214731789)) (lf 8560118005452542083208) (lf 15034097868) (lf 7449747505)) (node (node (lf 100615985504407) (lf 125358553464916) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605737) (lf 6241869851) (lf 2089087)) (node (lf 4228128799) (lf 12953526425) (lf 53332555800609) (lf 3227943)) (node (lf 55528088969251) (lf 1581121) (lf 128108541542568) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (lf 6778331173) (lf 1441187619047604256) (lf 8255299691)) (node (node (lf 5436088337) (lf 1277980) (lf 5436088337) (lf 5436088337)) (lf 58826892337187) (lf 5704933395) (lf 1657385142991847472)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 4362477609) (lf 14832853203) (lf 14093884496544902398014)) (node (lf 6375596055) (lf 11585104751532957909018) (lf 12986944728738600452128) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 56627600613411) (lf 117111747289221) (lf 8389501029)) (node (node (lf 10134659219) (lf 138549740404776) (lf 10134659219) (lf 10134659219)) (lf 11068532859376786292772) (lf 12544182333624451366932) (lf 1859795)) (node (lf 119307280507029) (lf 450611) (lf 68725987057741) (lf 3187075)) (node (lf 53330676293663) (lf 106115557187757) (lf 15772475619) (lf 3408183))) (node (node (node (lf 1188972292932182020) (lf 3277179) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 127005875364007) (lf 1925339) (lf 139104127393965)) (node (node (lf 5704491029) (lf 117659958689846) (lf 5704491029) (lf 5704491029)) (lf 8707709974640019669132) (lf 1761367) (lf 8523849851)) (node (lf 10404368998033204142098) (lf 169328146415636) (lf 139103322218653) (lf 3211529)) (node (lf 88521223381137) (lf 35738356211743) (lf 1062977070778040484) (lf 3522881))) (node (node (node (lf 112711552966797) (lf 92369177608216) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929608) (lf 13758931085) (lf 13503584176538450182190)) (node (node (lf 30238247673875) (lf 138551351017536) (lf 30238247673875) (lf 30238247673875)) (lf 12819226795) (lf 123709622509781) (lf 16846119099)) (node (lf 121508719763613) (lf 828762948696850582) (lf 123710025195735) (lf 3424537)) (node (lf 2886000675) (lf 105015911309487) (lf 1071984270166769830) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (lf 6778298373) (lf 12953575609) (lf 16040960235)) (node (node (lf 11879456909) (lf 125354795368476) (lf 11879456909) (lf 11879456909)) (lf 10994736881380318601250) (lf 14698586323) (lf 974931)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 16846151899) (lf 17114718431)) (node (lf 12819112095) (lf 103916399648923) (lf 15101321377) (lf 3440941))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 30239724199971) (lf 116561924366468) (lf 8389500973)) (node (node (lf 14161207443) (lf 1409068) (lf 14161207443) (lf 14161207443)) (lf 103915728511147) (lf 119311307530437) (lf 8523800679)) (node (lf 119307280507017) (lf 3959873587) (lf 68725718556701) (lf 3260675)) (node (lf 53330676293661) (lf 139100906021021) (lf 1876069) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (lf 1035927981531660455) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 119311441649815) (lf 8523833451)) (node (lf 102814874558611) (lf 65425170161703) (lf 139103053652125) (lf 3244301)) (node (lf 123705863938193) (lf 69823216705591) (lf 1892455) (lf 3342661))) (node (node (node (lf 148437157003280) (lf 1245208) (lf 148437157003280) (lf 148437157003280)) (lf 128104984289447) (lf 8707854109071898083468) (lf 139654017663206)) (node (node (lf 47832447000599) (lf 1835104) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 123709622509721) (lf 208915598884972)) (node (lf 8117288054694580748428) (lf 106115288719513) (lf 1008928926708973726) (lf 3277083)) (node (lf 15235063971) (lf 140200551866527) (lf 57731273498665) (lf 3424599)))) (node (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (lf 125905692565667) (lf 12953526449) (lf 16040943787)) (node (node (lf 11879587985) (lf 100066832859176) (lf 11879587985) (lf 11879587985)) (lf 129205167038635) (lf 14698569875) (lf 1007667)) (node (node (lf 18143619768329) (lf 126459138850916) (lf 18143619768329) (lf 18143619768329)) (lf 97318390276241) (lf 1810525) (lf 2089213)) (node (lf 14966579355) (lf 102816351084699) (lf 7181475939) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 21878325319) (lf 59930162339885)) (node (node (lf 1677893651) (lf 125355869110316) (lf 1677893651) (lf 1677893651)) (lf 103915460059277) (lf 121510599237829) (lf 7986798647)) (node (lf 6789122479188201341064) (lf 12550856883) (lf 123709890978005) (lf 3350935)) (node (lf 53330676293649) (lf 1135012671898730652) (lf 13134568226422340206628) (lf 3522875))) (node (node (node (lf 42334217674757) (lf 3359103) (lf 42334217674757) (lf 42334217674757)) (lf 22542605918217) (lf 7315497029) (lf 8523735147)) (node (node (lf 117108257235077) (lf 125356808634426) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 972895731106496662) (lf 17114833147)) (node (lf 981886983952621714) (lf 105015777091751) (lf 53332690034775) (lf 3260687)) (node (lf 8265006124671624773784) (lf 69823216672799) (lf 108203214782563847118798886) (lf 3195211))) (node (node (node (lf 11678236816) (lf 125354526933016) (lf 11678236816) (lf 11678236816)) (lf 6789194545579406164104) (lf 5436448785) (lf 7449976937)) (node (node (lf 10256777044239291965458) (lf 2080894) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 35737416622121) (lf 15101272217) (lf 208915598770268)) (node (lf 8117414157133615890572) (lf 12416639129) (lf 53332690051153) (lf 3522845)) (node (lf 8338730055520019054755) (lf 9371810785588751548574) (lf 128108608659625) (lf 3277149)))) (node (node (node (node (lf 1409392645) (lf 3506535) (lf 1409392645) (lf 1409392645)) (lf 125905692565637) (lf 55531042021381) (lf 8389501035)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 1053937981860438178) (lf 48933972254741) (lf 13651140118577370775602)) (node (node (lf 10330573015638421454856) (lf 139653412798566) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 864788446912544912) (lf 68725718605853) (lf 2072769)) (node (lf 8191210140627843104918) (lf 9224227824150620029082) (lf 13060772241828668530722) (lf 3473717))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 876621) (lf 130307900350637)) (node (node (lf 1946361877) (lf 102266795671606) (lf 1946361877) (lf 1946361877)) (lf 6936768500368374268044) (lf 990910679573217428) (lf 1777849)) (node (lf 7969822190145161576584) (lf 12550824083) (lf 123709890928845) (lf 3514795)) (node (lf 106113677910173) (lf 35738356244527) (lf 130307497681093) (lf 3408193))) (node (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (lf 57727112224777) (lf 14832771277) (lf 8523735087)) (node (node (lf 954848892909928580) (lf 117660629778496) (lf 954848892909928580) (lf 954848892909928580)) (lf 11879702695) (lf 53332287348821) (lf 17114816747)) (node (lf 88521223397525) (lf 100617327796375) (lf 69825498701855) (lf 3227927)) (node (lf 1335331) (lf 106115691405471) (lf 131407143297191) (lf 3178833))) (node (node (node (lf 2214731785) (lf 92369446043676) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123400) (lf 15034097808) (lf 7315529777)) (node (node (lf 118208171548823) (lf 126458065109076) (lf 118208171548823) (lf 118208171548823)) (lf 3288703017) (lf 8255168603) (lf 69827243663455)) (node (lf 6375612447) (lf 12416524441) (lf 53332555735073) (lf 3375401)) (node (lf 3020202019) (lf 35738356162593) (lf 1925227) (lf 3408225))))) (node (node (node (node (node (lf 286739) (lf 3228003) (lf 286739) (lf 286739)) (lf 55528088969221) (lf 175926222913568) (lf 7449960491)) (node (node (lf 5436219409) (lf 116558702215196) (lf 5436219409) (lf 5436219409)) (lf 58827831877675) (lf 6107619411) (lf 1657384043480219696)) (node (node (lf 819742003801809042) (lf 126458199326806) (lf 819742003801809042) (lf 819742003801809042)) (lf 3288670225) (lf 16846135515) (lf 14093884496544365527102)) (node (lf 6375858207) (lf 11585104749883086422042) (lf 12986944728738332016672) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 125907840311429) (lf 7315693645)) (node (node (lf 12013707411) (lf 139649252048936) (lf 12013707411) (lf 12013707411)) (lf 11068532859376786292748) (lf 12544200348022960848916) (lf 1859763)) (node (lf 88520954929289) (lf 483379) (lf 53332555702301) (lf 3195139)) (node (lf 35736342732825) (lf 106115557187741) (lf 15504007331) (lf 3424567))) (node (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (lf 819750800968704162) (lf 15705260236) (lf 1135037413930598604)) (node (node (lf 5704425477) (lf 123157516910646) (lf 5704425477) (lf 5704425477)) (lf 8707709976289488437388) (lf 103367511432038939215151174) (lf 8389615723)) (node (lf 10404369013426501148690) (lf 20669825044) (lf 139103053717709) (lf 3227913)) (node (lf 106113677893785) (lf 69823350956087) (lf 1044961022799544484) (lf 3547567))) (node (node (node (lf 918828891648401540) (lf 94568200896536) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331913224) (lf 15906611405) (lf 140203773485287)) (node (node (lf 47830433718291) (lf 139650862661696) (lf 47830433718291) (lf 47830433718291)) (lf 16040452267) (lf 14564384981) (lf 9372081034554964132026)) (node (lf 121506572181645) (lf 855785096552431766) (lf 123710025162911) (lf 3522841)) (node (lf 6644129827) (lf 105015911309471) (lf 1071983720075411622) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (lf 88255274378863047984037892) (lf 12953575601) (lf 15906726115)) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 14295916691) (lf 974899)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 14967070875) (lf 17114718399)) (node (lf 14966595743) (lf 105015911276699) (lf 8302034753247350751392) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 125358017388676) (lf 7315497005)) (node (node (lf 14161240211) (lf 116559775957036) (lf 14161240211) (lf 14161240211)) (lf 97318390292621) (lf 119311307530389) (lf 8523800663)) (node (lf 88520954912905) (lf 3691405347) (lf 68725718491165) (lf 3285391)) (node (lf 35736342700049) (lf 106115557073053) (lf 57731139018789) (lf 3359035))) (node (node (node (lf 83572548509828) (lf 3473789) (lf 83572548509828) (lf 83572548509828)) (lf 1035927981531652258) (lf 7315529805) (lf 1135037413527748780)) (node (node (lf 117108525670547) (lf 139650191573046) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 122609976533143) (lf 8523833435)) (node (lf 120407060603027) (lf 11437512784544503578662) (lf 9298167940976811344076) (lf 3162383)) (node (lf 123708011454621) (lf 69823216705583) (lf 61029808365607) (lf 3227975))) (node (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (lf 101716168335497) (lf 1712209) (lf 131407344877742)) (node (node (lf 47832446984211) (lf 1867876) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715651750) (lf 14564384921) (lf 208915598884956)) (node (lf 8117414157133615939732) (lf 12953526455) (lf 1144037465621479582) (lf 3326235)) (node (lf 11476983971) (lf 140200551833775) (lf 7047274537) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 7121298999747529801888) (lf 9224444023324234498218)) (node (node (lf 14027202705) (lf 105564391079976) (lf 14027202705) (lf 14027202705)) (lf 102816082649251) (lf 981902380739747986) (lf 811091)) (node (node (lf 18143619751945) (lf 138553766936676) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766673) (lf 53332555817045) (lf 2089185)) (node (lf 12819095703) (lf 138001260044443) (lf 6778806307) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 1753287) (lf 68726792233005)) (node (node (lf 46730922074131) (lf 126455380754476) (lf 46730922074131) (lf 46730922074131)) (lf 130304007577765) (lf 121510599237781) (lf 7986667575)) (node (lf 7969714099905612644488) (lf 12282388643) (lf 139103053766869) (lf 3416479)) (node (lf 87045020344130017658339344) (lf 1135012671898615964) (lf 13134550210374361710628) (lf 3277119))) (node (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727112241189) (lf 5167947789) (lf 7449960495)) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (lf 7449468967) (lf 999917878962077846) (lf 16980599019)) (node (lf 1286173) (lf 105015777091735) (lf 69825498701915) (lf 3326223)) (node (lf 8265006124671624773776) (lf 96114251522628260181950494) (lf 108203214755541699262988326) (lf 3244363))) (node (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 8560118009301034123428) (lf 6510223377) (lf 7449976913)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 3288719401) (lf 1008925627905638552) (lf 16980484317)) (node (lf 2214846491) (lf 106115288604825) (lf 53332690018385) (lf 3178785)) (node (lf 1351717) (lf 9371810785588751483038) (lf 15638257833) (lf 3318163)))) (node (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (lf 774711505958748292) (lf 1459212463857246212) (lf 7315742765)) (node (node (lf 3422724115) (lf 123156577386536) (lf 3422724115) (lf 3422724115)) (lf 1053944579064422562) (lf 51132995510293) (lf 2056419)) (node (node (lf 10330573015638421438472) (lf 139654889193596) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 864788446912512144) (lf 53332555767885) (lf 1843393)) (node (lf 1318945) (lf 9224227824150619963546) (lf 15504023779) (lf 3506485))) (node (node (node (lf 22541666164741) (lf 3449251) (lf 22541666164741) (lf 22541666164741)) (lf 100617059360931) (lf 181426532859980) (lf 139104127639725)) (node (node (lf 1677893637) (lf 105565330604086) (lf 1677893637) (lf 1677893637)) (lf 8707709976289488486564) (lf 972894631594852500) (lf 15638143161)) (node (lf 7969822190145161560200) (lf 20669939748) (lf 139103322218709) (lf 3547567)) (node (lf 123705863954589) (lf 35738356244511) (lf 130307766132933) (lf 3440961))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (lf 10920688686960707141640) (lf 15906513101) (lf 69826438324327)) (node (node (lf 954848893111279748) (lf 123158187999296) (lf 954848893111279748) (lf 954848893111279748)) (lf 12819243183) (lf 48934106603545) (lf 17114816731)) (node (lf 88521223397517) (lf 105015642742935) (lf 69825364451415) (lf 3277079)) (node (lf 2617548835) (lf 140200686117051) (lf 1071984270166999238) (lf 3342673))) (node (node (node (lf 3288473609) (lf 94568469331996) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034107016) (lf 1728595) (lf 1657385143260479568)) (node (node (lf 118209782161559) (lf 138552693194836) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 6376087579) (lf 69826975096895)) (node (lf 4228112411) (lf 864792845495894168) (lf 53332287299617) (lf 3408169)) (node (lf 6778298403) (lf 175926223028272) (lf 7449976939) (lf 3440993))))) (node (node (node (node (node (lf 141839281831940) (lf 3375461) (lf 141839281831940) (lf 141839281831940)) (lf 3020201989) (lf 12953575613) (lf 7181459499)) (node (node (lf 9731940489) (lf 117658213859356) (lf 9731940489) (lf 9731940489)) (lf 10994520702001000833058) (lf 5839151123) (lf 1007735)) (node (node (lf 963857191877664914) (lf 138552827412566) (lf 963857191877664914) (lf 963857191877664914)) (lf 4362477585) (lf 14832853147) (lf 14093884494345342271550)) (node (lf 10805829787) (lf 105016045559987) (lf 12986944727638820388896) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 125908377182341) (lf 7315693613)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786243596) (lf 12544200349672429617172) (lf 1728691)) (node (lf 101715631349911) (lf 417827) (lf 68725987057693) (lf 3227907)) (node (lf 53328528777241) (lf 103916399599773) (lf 15772442787) (lf 3473719))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (lf 1035923583082487970) (lf 1679437) (lf 1135037413930598572)) (node (node (lf 83418980732527781374738436) (lf 125356540198966) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719403) (lf 103367511432038939215151126) (lf 8389615707)) (node (lf 87421711769747) (lf 1499191) (lf 121510330736797) (lf 3178765)) (node (lf 123705863938201) (lf 69823350956079) (lf 1062975421309026468) (lf 3178821))) (node (node (node (lf 253969) (lf 100065759117336) (lf 253969) (lf 253969)) (lf 92919941079177) (lf 14832738445) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 1736788) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 119311441764505) (lf 2072701)) (node (lf 121508719730829) (lf 855784546461073558) (lf 140202699612375) (lf 3195163)) (node (lf 11208532131) (lf 140200551866551) (lf 1908841) (lf 3359063)))) (node (node (node (node (lf 10872832132) (lf 3506533) (lf 10872832132) (lf 10872832132)) (lf 95119098552483) (lf 12953575585) (lf 15906726059)) (node (node (lf 11879456905) (lf 139648446742556) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 14698602707) (lf 1007715)) (node (node (lf 13745439023113) (lf 138553498501216) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 14698569883) (lf 17114587327)) (node (lf 10671579287) (lf 105015911211163) (lf 1859683) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (lf 10846928735012546469922) (lf 1630279) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 117659287601196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915460059301) (lf 121510330785989) (lf 8523800631)) (node (lf 101715094446217) (lf 3691405331) (lf 105180088500219139439820828) (lf 3293443)) (node (lf 53328528744465) (lf 139100905906333) (lf 59930162274341) (lf 3391803))) (node (node (node (lf 92368641532036) (lf 3506557) (lf 92368641532036) (lf 92368641532036)) (lf 1384489) (lf 5436448781) (lf 1957999)) (node (node (lf 86321931657349) (lf 1523770) (lf 86321931657349) (lf 86321931657349)) (lf 4228243499) (lf 999917878962176198) (lf 8523833403)) (node (lf 120409073885339) (lf 11437512784544503578646) (lf 9298167940976811278492) (lf 3211535)) (node (lf 106113677861009) (lf 69823216705567) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 1433745) (lf 117657945423896) (lf 1433745) (lf 1433745)) (lf 128104447402121) (lf 6510223437) (lf 139654017663150)) (node (node (lf 47832447049751) (lf 1884262) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 15101272277) (lf 1711436586065690716)) (node (lf 8117414157133615939724) (lf 101717107875993) (lf 1144036915530088606) (lf 3391773)) (node (lf 12013854883) (lf 140200551833759) (lf 7047258153) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 1613893) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 1376296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167055019) (lf 1744981) (lf 811059)) (node (node (lf 10330320810210796666888) (lf 139653278580836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751733905) (lf 68725987057755) (lf 2089153)) (node (lf 14966579351) (lf 7010609527555859234970) (lf 7181492323) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 1884359) (lf 110016824868412175078228012)) (node (node (lf 1946329107) (lf 138550008840236) (lf 1946329107) (lf 1946329107)) (lf 130304812916909) (lf 121510330671253) (lf 1908953)) (node (lf 7969822190145161576596) (lf 12282388627) (lf 121510733455517) (lf 3449251)) (node (lf 87046200935750735069642768) (lf 1564735) (lf 13134568226422339960868) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 3408255) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727649128487) (lf 7315628109) (lf 8523735143)) (node (node (lf 954848893111279762) (lf 1572928) (lf 954848893111279762) (lf 954848893111279762)) (lf 7449600047) (lf 999917328870719638) (lf 16980599003)) (node (lf 10478164982626875818004) (lf 105015642841255) (lf 69825498701911) (lf 3178773)) (node (lf 8265006124671624741008) (lf 106115691405495) (lf 108203214782563847118569510) (lf 3260747))) (node (node (node (lf 1140957193) (lf 138548666662936) (lf 1140957193) (lf 1140957193)) (lf 8560081976655523119240) (lf 1513262256791060496) (lf 7449976881)) (node (node (lf 118207768879251) (lf 123159530176596) (lf 118207768879251) (lf 118207768879251)) (lf 4362477615) (lf 6376104027) (lf 1139548160517701820)) (node (lf 2214846487) (lf 12953526441) (lf 53332689952801) (lf 3178789)) (node (lf 2751766563) (lf 9371810785588483047582) (lf 15638241449) (lf 3342687)))) (node (node (node (node (lf 4630618117) (lf 3391851) (lf 4630618117) (lf 4630618117)) (lf 1368103) (lf 1459221259950268420) (lf 68726792478821)) (node (node (lf 5570207763) (lf 125355600674856) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 12544200349672429731908) (lf 2056403)) (node (lf 84122774184073) (lf 864788446778294416) (lf 68725987057749) (lf 139654889996480)) (node (lf 35736342749213) (lf 9224218816401005428890) (lf 15772459235) (lf 3522869))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427555) (lf 1794253) (lf 139104127590573)) (node (node (lf 5704458261) (lf 1490998) (lf 5704458261) (lf 5704458261)) (lf 8707655931444491223180) (lf 990909030104334484) (lf 15571026104)) (node (lf 1269787) (lf 20669939732) (lf 123709890928797) (lf 3383707)) (node (lf 106113677910169) (lf 69823350956091) (lf 130307766132901) (lf 3473729))) (node (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331929636) (lf 14832738501) (lf 69826438324271)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 53332287348761) (lf 17114816699)) (node (lf 121506840682651) (lf 855785096552530086) (lf 69825364418591) (lf 3375385)) (node (lf 2885984291) (lf 106115691372719) (lf 1071984270166999206) (lf 3391829))) (node (node (node (lf 5435957257) (lf 100066027552796) (lf 5435957257) (lf 5435957257)) (lf 1400875) (lf 5839167571) (lf 1657385143260479536)) (node (node (lf 100615985488019) (lf 139652204838996) (lf 100615985488019) (lf 100615985488019)) (lf 4362477613) (lf 104576584825608357357961242) (lf 14093884496544902529118)) (node (lf 6375596059) (lf 1531963) (lf 12986944728738600517712) (lf 3424553)) (node (lf 3020234789) (lf 175926223028256) (lf 7315742763) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfa565c6170ded2b261918350958f152425d426d86c209b41b349cd86c60d8417389cc958b2af450e86ec95871a4c34b86f115831e842d94abf8b2e16644964abd8a3e1282557c03b155d2aee34884a095730c8c19e40e381ce038c49e4ab784062ad6191834095670d044e4c69909411e064e48780956328742504aaf843e098a556c233134d2aae07586b5069d27662fb85c48f270c54186807286130c243c9806a901b1ba43d0c9d910191d9631186ea8ec720f43b1473d8e7a1d923a7c74f00d51cfe3d0873f0f720ffa554c7bd0f4a2982553c06305851ce639c8780954b190c5384aa384760d7a49fc93f04c91dfe41e877e9543118c2e34a9f876e0d8254ec71912212a6e1328403127f24fc3bf4a9982020d8a54bc7d508792a564e1877c952703f42694a91843e097a369c6d311e52a3e1b88360951b13840d8811894db029c5364a8b86f613b435f4a898b6a1a542514a8786061012542c3b907fd2a0e07e836095030edc1af4a7f842e170a53ec36f06c129ee2f085dd05d219ba53cc5f30b8529de05f84a2824b04941394a7584660d7a539c4210b8d1f5e3f9872d887a1cb43eb4a7180c60b12537c2e103da0a72536c18f02a529ae49f876294d31bc434785b294cf0ea414982c294cb0c944ad4a478b3a17cc523495f949e086413c85c30b8a1184016842a838307044af4a6381fa0d8a530c6b304520d3252ec2ff0c56297252fc5e70b6216dc2c88209040622d42fa889094bb1b241dc86eb108f25241fe48099012211c52dc5b30d1e1baa52cc5eb0452097a4d9c6930d1a26ca52bc6a90742122c0c781508fcf06c44d086ea8fa311bc23a843d00aa1f4441f87468fb702fc1a247b590aa1f9a391c06b0e9a1c8c3ed847687ab01ac1ea875310461ed252ac5f7043209e23abc09300e5031e00380c70e4220fc3ab4a538436084c0074a5188421112527c219084e1712526c563091e133a525c0f900e529261e283fc92cf259c3d64a478422170a429c85310aa1e52522c9411089290e30886a89483034c25e4a3f8e461f4421e4a3d8cae155c3824a3b864a0cf251cc5910b6528de4208724946b0c1c23a868494670e6c286871094631b0c3754a2f907a212a516c60b0cde0bac172839883b31abc1e286570bda24920e9c1d300da0762515c07d00f6100a514c1930a1a15b2383c47f098d1c1638386870e09289e3678380944b1a34349870294471a3c34985b5144324dc19e4a1f85d20b7c13d4a1d90961f8641e87e094371abc1e5834e94331a4c3764a178ee201cc50ac14907ca0e6a3b8c28d0ee1284e24085190949284632b867c8fa71f4c21e477187c60e6239dc73b0ee1283e1f483eb00e52836147839e94170344504c549091212ea503c6d90dbe24721edc3d907b528162ab87029407061c4f5c39b073e062c4f54a01861601ca4ffc3e706c127f615082a70bfe0a2a4fdc6a3097527e64c3884493ef0f5c1b049f5846e01ca4f8c4f113e127ce4b284a293e3034409c49ef92ca0d0a4f6c33b0672003a4f5c2e300e527a62da880d0e721e6c1a249e78b3a17024f2c63f0b851dbe424876e93c710143cbc9b706891cd63cb8735132d27861f7836093bf1b7c1d049dd8d8618c437549db8d921bb24ecc82f1099275e107830b046209da4eac233066a0d8a4e9c8110f3e0d021edc3db00e5274611b83df06c9273e16e89cd831601ca4e5c30f046e09ea4e4c7390f351dce39e87728f1b20bc3c649c7861e01ca4e2c8291387212440449c1891612ea4dfc52702b126f61bc86be937717d447749b98eb21d9e4208766936f24a43dd478590821e12405c83d101526d647b871511fd17362e687009367263c1fe49b192821dea4d7c19302a126b632c8651135701ac21e874f10821f4a4d4c4430a9d269e1af8363032a041a4d2c6a3095617124d1c53f097526864a48404933f16043e087ff90021ffa4cec4f10d7d266e2c08999908e21243fd49978f7610124cac48909a5264e4a388289323261c413498f8e0225c64b88852902f20f440b498d8e2623ca3d5c73d0f55262e2fb85c29313201c4c3c85510a5261640b883d10b1260e36c86a8930316742f985de92ff063c053810492fb0694202497b891213424bcc8590f4b20f43d24977898e25d642c87eb907a1faa4b9c48b0d5125c642a87b892df0cfc3cfc73d0f3d25b624484ce92d71e5c424876092d3185c37548338d361bb4419896790aa21124b2c7e30f39258e065848d0975258629586ec92bf0744039474190661a6a021c06b00861d3441f87408eab1f3c399c06b0e661d524aec05d00e5256e0ff833c92b3082419e495783da09324aac2030679254e27688e892a306c41ff494f8e6e212a3f1c73b0fc52536192833e92970ffc4a4c7bb128f2124423494589261aa2409c8551025250e3dc894190aa1e8249fc83d0f7924f6003806b0e4a21043a7493b864a0c8c46783e7117d1ca600387278e521c9a49cc5b3126f1e6c49ac82f101924ce191833e8f871cf43e149318a6a24be2a284448fbf21243ef492d800e10f4393883b0fa91cde39b879892571b24375492990921e5a3c9c74d107e1e4a1c7c3a7071e0b02493c6db0dba11120dec1cb037a01ca492c2290ba61a5c1a649238a72152c222422d845a19642e9492181de15641e184c70d320d3a48fc2ff07f9) (q (ReplayFast.packedGroup 6 0x2fb62948beb8c521ba25eec59517b92fa624786a896a30d345a8834e97cf06b43974bd78b42171a01ec03d040a09925e1cbd70bbd195632a867e97572eac13145af97722f0c31287d28947189430c85af0fb21cc424180b509452f961df8b5897c711b42c648a985f60c0c4544be187a60f443a74bdf907e2a5a5eec1f90b652f6e1008bd98e522e725ebc21f03ea097a5bfc68516fe11d43a74bd583560ffa5e9c3bf16a92f4628a8580979f11bc28e857e979b06841de83fe97970bcc1dd83fc979318fc37b4bc7817e253251bca3701e51146035874f0f8e1c9424184a10946114420f4bc582f205ec38143cf8d9e156c1e74b7f8d0a19fc2378b7e97872ee42db84190fa52f0632785de977f02fc5d44bbd8c4a2a5a5c4c3bf17112e9e181894d077e2e9a5ddc6570d561bfa5dcc6190b2616ca5dbc4810a2a12825dac6830aee1c125d9c6530c3219fa1e7c3cf0e052ec64c8867e975f1b5431c86f6975b26dc19e4285854e0a8c02a8285147e1d1a5d5c21f01be0d9a5d4c94d077e2e8a5d3c9b707f92c1e0ff8b06974b1cd44a64ba3936e0ffa5c7cb8f09a52e863dc89870e092e7e0ff89e2973b0f1c1e4872e973716442f585b297331b3c1df8a04972f182c3364b958146041a5c9c1b1034a22225c8c9c50cfd2e3e081856d099d2e363678a04971716742f885c297131b3c5be4b878a2a14743ec4b858d9e0efc5c1c3fd12e22df25c0c1b303ee080458f4b7f8ca61f4a502c6ad14092df635586570e012dee21a85e096f31cbc3e6843296ef15542ad89aa96eb00fc0d7811c96e700f41304b71890612825b7c64316db18f42224b6b8a3a161a5b4c6af044a196c1a68b6792f21c025b2cb5516c71eec494895a96c302ec19f4b5f817e0cfa5aec33f12521eec1ff81b111d52d6e49487bb16b30c0c1fe4b5788de26aa3c3c605000f001c3c382889373050c4dc80f096ab0be41fe4b538c8611125a8c2250442038a5a7c5f10b3a2d362e285c308c210aa535ca6b02392d2e357834c969319942ee4b478a4e06ac0ab4b45831e029c0844b43874e017415d4b418d3e12ea59fc1fd12792cf617b861b13552cee39987f6967319942d1861494030c4c5004b378666083c119836306be03e41f1807300960c4c1394b3587ae0e8c1b584150f2603e45964b3386220dd420a4b31884e00dc32282c4965f0a3c3b4844496170cec5858444942f0cec581854702961114370839a93bf0c8c3bb833f10ab24a43d148498dc61442421c59f0d51210619983e713bd20fe19383290e5120f641d84670582118c25f483b88ca118425f483982920f941cb483786660f9c41ac6df07310c560238096861b0e8c1868315105920be311889e905b0f6c411c07302920e5a410c339073d207e34f84bc903b1a9c25f477786460d3a317c3230699083657087290eee2a5c317820c90030a4c22247f5874e285a3dbc2eb165d1cc63db87308edb1edc3b640078fea001a395c8230e551de641d87788eb720ec3ad47cd90761f323e9c8410fa51c9642087248f8b2104410474990821d22035c83f00d51e0e3e287828f1f1f143c74791907a1e423a8c8490ea11d36424874c8f5f21243d744ff900213fa3f6c8010fd90b6641782d8903320bc41647f1905e2062304c8550c111b4642186d08d3720e434d4791906e1a6a3a8c8350d35182640e86088e9b207c30444ff8fe213fa16cc79105b101ae3a6806a8e5f1d4403540078e5e001a395c72b000d1cc63988006965f1c34305866e95f30dbc57c4a178666285a490c6b5124128ce3718a32965b0ccc1b0422d8d6608b2533c63d14cd1dc6199877094370cac50d49cb86d2272a402c3e71009255e170895695d70b945754b2b8cae16442e94b2995761bb2593c75d073b0e740354a37800e28dc3ac4aef8a562bba402c6df0e211f56194832704021ca2392c725000d166e0238272887b10f42cd87d510762012592c64f05d91ece3e287b28f5b21543d649cf8126273a093c35f024e0d9a591c6970b652c8608083608e43001c1068721107e1dda3a0c8550e812c7e05c893c963b0a3c1cc47698dc20e62393c29103e50fce0a180070e4e1da21f8c3f300e20fc258dc4d10d46177a58cc10306c127264e4833e88cf119423382c0962f1bb458ac94f06892c4e10a827295632ac43764b1181fa1352587c333074e2c2a586c33316171b8414983988abf157c2ae89aa8eeb1dd403541b580d606d43bac74d107e1dd2584c2170b912bbe0618aee8ea71b0c376439d90461d4a1cbc39d0d420e5a583c20311652c161918a6096071414283839a960301740b44aff81ee134257ec47f09412bee01685c495f30d841af80f913e92bde11b835e8f331b0c3cc4af58c9e1c021f0c5030a02133a1efc3e107be01ca579c20903fe227a578c32312b5271e18b89c687df0fb41f7807295df1e6419f4a2f81be13423ccc799145e1bb2576c0df0aa21342575c61305352ba6107828f05752b9e14781f295cb1b0c3814ae380ba070c0b94ae1907e1c8400347c990761f223a2c83b0e8927461b489d095bf134c26a848f0ad92b7648d86b311992b6e48486b511992b6619f896592ca128256bc7c307fd2b563648ad38a4e1bb23ecc7d908792b4627080bf15992b3e10185ef04c92a562c885eb14b22a542d9480990922022566c11d12d6) (ReplayFast.packedGroup 6 0x11c03946f19252251c19e86930de134ee199859d0be2178453d85dd04821b8430586130d522e2c2e083a1015a34e601b800e8eaf1a4437f4187830e1d5a69bc6e308892fa617182e703e52a8636e8be888d311a45504d35914e07fc44946c584060ca405983408c3f1b1430f86ea9a671a542d84c058b263012698c6570ba50c5e1ba8317061e0f7c03980f906c934be07e84e71329334e28d8cd2883b2b843e3841c9a5b0dbc07c813a9a5704f40c4813893d312ec25c80b1082e27a2694c2cb0b0e160404281850e5d349e0fe820b107e1c94692c0b7067d348e19e86970b6934860fe87289a3f080c2db4d1d839206ec039407d80fa01fc3424d1580fe01ec2c24113821e044c68a4d1b83ea2ae268cc4e50d7d345e177827a9a2b318c1ff4d138f4625044a387b91a232cf41ff4d0f8912139425d4b3d87862cf428b85231949343636286210dd52cf637686f30d8e2cf2685c537088934260d884049a0f17d421b4d058bd22ec2681c51f09c22592680c7a1146130264c38c0899ff0c8c35786c301d62aac4ef87a30f4a02ec4a3885914621bb4572870109ee115c2fe87d699fb01bc0264cfb886e33aa67ccae512e2254267bc307167b18a459e4cf58a2e148c3e94cf3844a088449e4cf18dd2253c55b4cbf867e32fc3764cef83ea1712217c94110260d442ea80df085e134a676cc870b1212ea675c48909ca30f44ca8c87032e12ec674c5010ad9339e28c89aa865b0cb41a84bb196fa195c5d84ce584a22144376425186461f0c3cf87ab04a20ff25b3c6af0bc2177410f864f16ce18ba671c0d1098133861018a9499bf261c5be4cdd89e2336e2fb86be99b317d435f4cd7838a034409b4cd58a2e334e36386ec99a3148c667c6290de5333637686eb08ae145c54b4251869a094419e4ccb8606097a664c6230b6d331e1db819d082933161fe8405188e0f040d989aa998717c435f4cc1860206cc2024aa9878a2aa432b8303136532fe0588cbd8a2612ea65dc345067a32e605e883e996f1d3c3978725107e02cc19f4b2396460cf251cc623040628e265ac62b0de5259605f896510a2212c3cf87e11391259605f8a190dda2d7c34889649967188c2d94a23840616dc5118c20996317bc101825e995f07d41a24cad89560cbc3544cab878e32a61e489aa994f17b432c86829947186c6514ca585ee2cf44d58ca38d8a1baa650c65b0ca626aa64fc47f158b147c5624c9d8c2e26824cdc99b0dd9326e10a805f058a0aec307829c993317d42f14c978e1a0bac1fa4c5f98be1fea64ac33f0faa0d12601ca310dda2fb430d85191805324e07e8a9309aa1a9c387836093331ba44cc857e965717a45954c918d861d922acc5570ab20f52647ca31078a252a646c51f0de5322e19a824106cd322637b869d0b85321e26984cf032e3216051810495eb261c57a4c8398c62542636c7bd0ffa20ac42c84030e0a28140d181b30cb6194c36689ab16fe2d5c22b857e8f531ea43d287ed10b231b256fc4d509a62b7c3538199163132061af8363076e037c4bb870498d32e2c3a3cc690b8101ae035874700a92ef631f8bbc98ff132c2f04991878e196c17b89910e0931e63658c7898fb11fc2624bbd842e2e2a30cc619177931ee24484b898f31b344d54c7781a204f263ac5a30d5131ce06984bd005a04e2638c6cd0dfd2d5e23a8b5698df03ac26f8aab0d32131a5cdc203173531b626386911409132621784c898d717840f38c1298d300dc2154c678806250c3bb47cb883e1cc43e54c658356030c2028c63936e0cfa630c6270cfd2556191895498bf1f7c2504c5d8362100a06ec691183d035e06b800901b9316e4db8b5e98b302fc4ef4a918e722a42554c303078a2aa45244c5789121aa262ac27504f2023c0264c53834e0462628c97916f9313e5d88c1e989b16742f0493f927e1012625c6a709751bbe3778c4993261a02623c3c3188b068c1ff4c43833a04f2568c1b115a1310617f862b080225243754c3f87fe26dc5e34c3d89ca25b2535c0bd13c6101400b8a6a986f0b8461b4c3b84160d024f9c017003227ca58ec339163930e619d814b073530de0f6829a986b0c8c1e2834e93ef0ccc4fb4bfb84022fea4f9c9f3068130ce0ab815902fa015c3a4874e9503087c5404c3188621f3454b47558ba617441138755086130be25c84bb185b00d421640a98152042240fc81f08be2d02615c36b07be30a61af83610486292a243c485090e24b2197c33501d30cdc00740e581d2039449e432d865a0cbc3924c278d4612f24d0c9a10de530965188c23932619fa610c935109a1baa60fc6ad0aae1bfa60ec6eb132619f260dc62304063066375894f0679305e5e38c15929e276a609c5e10bba0ba4122476d87020e0c2ff81430eda1f624c8c9910d053036270851f181a1ba24bec30312f926b6342867f08ea11bc4d64c1187960cac5c689791555303e2708abc981b212c3f084a69817212c3f0849e98072fcc6014c098aa22b92603c177030616020bac3bd02ea0ffa198c33109061d420bac1750705195617a8654980b2a5c2ca8728980730044d581a107920ffa600c2f3078e0ff25ffc7850e9d2ff62d282410bbd2a264e187df083608145444bfb8e9e2fe60fb872497ef0cac5304bf587961c025f9c30117e306b42024bef8ca61c023ebc7d70a5d))) (q (ReplayFast.packedGroup 6 0x58625c816109792576147800b141a0e9c19c8ddb1bbe084c2d08be91bc21084222863b10420b0c0c8895c9bc3168410984b90b8e151c31d84449bbf376c147800b141a0e9c6b58ddf0972151c0b088210889377e14783a70672002c216846108be118c55382c103d6273c0b783910d51376e147800b141a0e9c58e8b2f0db2151c25c841708c21084553820f11e2225c6ed8ddd8bde23b26edc2af11d908fe0f381ed047e2d0c4164dd9817606944f14dd789da10d26eac3fd136e25526e9c8e50e2a23726e8c8cd0e2a23126e7c3cb16953736494894714320cfa4d4c44113510306060883e941b0e9c0a786e313da2832250c0bf094102d605a8b709b970c1417a8b76906b0f7441a4dc98cae2e4260bc51f182d371e213881c93bb1cdc42589dc9b8b1c0c16b86fe9b871e0c1324dc18fbe2aca410c6e1104136fe19d800e9b7b0a3415d4769829e0e6a307c60f0ed12bfe2488afe9b771d740794db9922e0f144634db58e6e1ef46da4db78a461bca6dac3031a1136ce28b89aa997324a44a38345067a32e46bc42e39aee0d7c0f982e307e9277e10081f70e511dd6499879512820c8c4ef834d02ee08940dbc775036d36c65128a6095cf0ce42d2820f15cd25b668584ba820b12244b68c87032e35ac00481049b5f1eac4084c358d5e30d25e0c21f178136b60a781709093053c4244d4f8d461702598c4db1a9d2b462118b308c9b17d456846478a3e1b0c3768845130e307c26d87b508fe1ab42ab84c5109e1ffc50282d70e0e06042c0857f01061cbc3e6865708650c7e32384410c990c6618c806f063d31b62ab8c6c994b0c1c6524c818d5a320206ec6b101b92cc60188b3098df1ad463749258d6624924f9c0c513e536163518d84993f136c64f4a398bda28e264dc00b19352cde1b78b36905b0e944164b2f86722cba568c37115a10c3e1b4830e994f0bd4653459b8626166a6d5c37119b109e61b88278940701b45014b398db62ce25a4c5a3169136a63708d369b4f0ff420283bb03661cba6d2c1ed048d332e2f68cca9b471e0419e4da18162030c09b81c7111d310e202803b1885367e0ce813694ab012452a827d05b609326cecd2b0211366e046804e9b330a4c1cf4d978772277a67eccfd04ed314e07584df18a51cfe19f833d01822fe229dc73f0c5d14ce4a786f2856314cc29d8444855f188c51142a980b6002401b802b055e0aa4158839b012e11ac0af81509b2b0664284856c9b2708ec6264d9187ae0ccc1af459b842a166a618c5570aaa30c2626c5f31899362e3158914939710346b344d78d4e0d6c26b430f939608dc1878d8b005609d26c7c29d057d36362f085e30d4a02ac4d34c698b3a177453d84410c1631a2656c59d09ea10d42ee8a7b0c22182c2e084271959362e037804d13952c661ef8b1900e53626199823707c60d7a6c3c333119d361625c84bb006a028c0074d838d4e133a6c0c2090c4e317a616cd0f185a12e26bfc23b19310ade15b860b0c9535f62d282350bbd2ab60068aac95a32b4435f4d7b874e052c0b84d798c3e33326bbc363032a0d7a6bac6c30dfd35ce24a86a893a7189c10489d318bd35c602c81689adf1a1c3754d61949e109c6b0859f1a17151c6854d6d897a12ec20b85130b621e843794d6b897a12ec22f842c87db08dc1f6835e9ad3188c6108d469acf09d4015827a9acb178c2f0866915a52ab619a8aac9ac70c4c023821504f929d619a8a749ac3293c06a86a3097d357e0fd8728820f18ac51840a7814e041a6aec6ab0cae188c2f48d050cfe0edc413835f1026087c16349938c46147c33f89930dd1313e2f48657189d356e42b8c1e9ab31aac1e386610e0119ee0d585210cf5341636186231a0919d626d851f0aae1b0c42587fd10b21ba42bf8675183d355e2f48d558c4630926a7c47f0d62155c6a78657043e32026a9c8d905fe22b26a8c6231a02351a6a7c6570d5a0b1c06e881701be21641b08d4d876e28f26a5c41505da34726a4c7b50e0d351e3118c5e9a8b1abc5f0874f1a87156c3814c5f8b2217a42d9467b98be160233cc6c30aae19ec60f86790cee266233dc85710ba251c3ff86e90cf615fa40dc6230d86206a6a0c6ab1655206e37483fb8d56195c4228813058d03762ab8657058e206c40b87ed10b2037426342c78b2217a42e9418f83660fec1c081df058e24f2083c18f020d34fe52286ec8aeb1aac4268819108a261c2f48657142215d437f4d3d866a09041b14c97809e04ea61fc0d11a1d00a609b802902752e8e2ec843696531e7439b87e310962ca25bdcba306892a662f08b610bc509e611d85f504f22a641af86a516f52a662fa8a9904760bac5bd8ad384762d8254cc23b086a3262521c6c30a4e266a50fc6c315a502ae19b835f05d61c341b180ab16c2290c3374279847609e4438c337153109e62fa86bf15a208ec438827904f6287c11d8b610bc2132c1b18365066a0ccc206800f192e0854036831a96c31a942d1835f0e1a19ba568c23b0bea32642ef84cb0d4a0d8a440c2190422003a438c5f50d7e13a427684e5047600ec69e84cb06c60d94190833506660edc00788cf0056011c13a83df05de21c45b0886111022b44442487190e2237447b8b93187d2d8646b81ab08021eec4948b6110d534f611d85f51932178435285a506c60d7c007819505d6) (q (ReplayFast.packedGroup 6 0x202c664898900461a2434a8c8b069e0264063873119e610640c184ff0fb107360e683a700162834147830d15ce0ae402683dd067220d401e86e7001a08fc0b980b101b22cd4436868f0d86245c45288cd0bde2adc49b898890db0734026800b001a0a3c1d382b9061a283401e86e7047e05cc06c8b3515ce0b0430b83dd0162225c47588ed11ce22fc28f8cf087b3215c380423f88ce15320e6c3a700162834147830d15ce0ae41ee804d047e0ce441a803d039a071468e83d905da2c74597864f0d82111c47582bb03ea0b0430b886d11322acc431486d857607d416086171bda21cc43c886d0bde147c4c986e9108a212c4c3880b177226246e586890dfd37b64738ab3817e147c27086e910a2212c3cf87e1156525ae4b581189bd7185c1d38d5b11ae379e2f7828f10120edc58e86c10dd6306c4258697101626226e4c3a7051e0ae401e82c1061a07d42f7862311ae20241db8b1d0d821bac60d884b0d2e202c2d94daf851e0ae41d382c1001628342228b2f1672376a57acaf50f29356e1b68d909aab17bc6e48b9a807b002c506803d16de23c2689c46502dd322e34b868906992ec61e28bb0807b00f44784aed9282261c61a870d95da1c0a2a1c2df0cdd00f614782b9074e0b0418688d7074e1b6437b83a7051e0ae4160830d0db20b0c107833907320b741cf8191076e0bbc0f581e7009a002c50683dd03b600342a1854b088a17ec30a864f0e1a0fdc354849518ce23b4479889711d621ac2f78c5d0f721eec3de87bf130e24a43bf88190e0a1b1401e867f0aaa18944964c6786e6298a5dac7bd10562ed42014bb194b226c45824b959252251c55b86e9166f02c42898172901317bc5ac88090f750ae60058a0d074e018c15c8b2e95cf08d45734a9585de195c6aa4a7394022ba24c4c2c10576185c0fa85b292bb151c23546bd8d7a0d5447246bd8d862df45d888570606270c6a388de8b1b227c45188a51aa222822b7c8e1095b237c45e8daf147102564898ab71191014644f88a51a0a2282026c28f074e0ce402684ef12ba1a8c34f8399073e0ae40c88051041e2ba41898be900e501461d3800b141a0a3c19c804d09de257434f839905720f74351853f0d7a319c38a809500a10f7610984090585025619c828f07320e7c0c8856f07ba273c16e858d012a01ca1eec28f06720b0415d81e713ad01461db87150e3a014444b83b711de23c41aacb590f721eec4c389c31472245c0adc6c316f9014647188e511be225447086c316fa262451c404d8d7a319c19c828f001628341d3804d01a213c44ae86a30d3e0e641cf83b705720644028815b05820aec30b840903ea079c2568355141e0f7457185130a8e111468988d70b7f377c2df883d0606228a41ec6f310a21e7c19e83231586231a2dfc5bf07fa1bc43dd45bf9146232c48a8a9512310d5627889d70bf21afc1bc871e82b706444e782dd00e6023c09a813d06aa2d12028c2b9051e0e9c5748b370626283c6ed404d874e002c506804d165e2c7434e8a7306721af41478397014e1a7c0a4895d0b7e018c36f86c118ce235c028815b107929ce109864114e520f647588f3107a24ee1e288be907b0ff43dc87bb130e251c50289071922240a0adc36119160d9c1b881e70586185c20488f11bbe23bc0ad867f0cae23ca0adc829128e28c4479405198ce1af402683a7163a1b7c14783970d3e25740058a0d165e05242df88d700c61b04177883d15d20b0415d815b00a2102422e81f503ce025c03982ed0c9e28b449d88f0945b0c0c44e493b8606226c44f8863114a32e46ad45bf8f2620f40ad86bb08290136147804d061a235c1d382b9051e16fc16181f5009a0bbc1db86bd18ce28b41fe87bb125224ec19e4a2d876e23ac1fe87b9130e23a44788a2d11e516fe026828f061a0bbc1db8c67074e185c2df883711ae0ff43dd894711e628c44784a2d8d8628122dfc00b141a102402682b9139e16fc0c882dd00e60c4c147830d076e2e5235ec48909ca25722dfc28f001628341d3816f1042151c22244098c76379a026c2b9076e0ce4147800b141a0e9c026840900a20b0415d85bf03ce07ac2fc8d13088a151c2308a2d08ba01bc03680971a3a1af44eb83e7172b225c47688bf11ae0c0c6ea46bd86721a7c36f895d097e0fdc27286bd172a0d8a516c3db141e275c1c8816f0316075a4ebc6a9145a275a6f4c4350bc9344e370860b0d52275e2f2848908690ae6147800b141a0e9c19c806300ba11141ed8a0f0b4e208437081910fea0fdc5f482eb05721852204c28f001628341d38339041e2ba45a18063088a169c4108be91a250136147800b141a0e9c204820f15d22d0c031804d088a275c4108d13832201ca204cc67051e0e9c20484ad906e0f5c38f440980160144633828f074e12b41be84091bd1319e0058a0d074e1b642a48b6f0ded12b668c84350d7e002c02883b706720a3c1d38deb0e3e1b7c507807500ba2d0c16081f503ce084c0f586170bc21aa425484ad02e606746f6889d1136228c4498863112a0c8c35a80eb1556344c6334ded91de23b445f88d706062a526f5c3a7081e37a61ed805d012e0b0422e84789bcf19042224de58c46240a6f1c6e10d51378646389131552237a6edc2dd1bb5377e6ef85ef0bda244a6efc89f0bd222826d7c3231b5e29826edc30d07ed) (ReplayFast.packedGroup 6 0x1cc0c1817315c606740de828f057607d41608617039a23644348ab311b9073614782bb03ea0b0430b83031342073428f84fe839b0a3c15d81f50582185c6f3890a8307002c006812101b101461d382b9051e056c41c8a73106e0254220803d001628341ee866b025e1b9c1d380510b1a060c30b82c105de073446f88e11a0a23920f5c345018a20fa028c3a703ea0aec02889890959060e6ef86e70b1a1dd40c1412f87ae04ba0c1c6bd11c1056e04a8441007a01341d3800b141a0a3c15c83dd0672060c186883515d20b0415d84670c2e07d4335812f076e0f6c0e481730162056c52c88c682b707ac1aa891306460d040ad879486ab2adc3ca8941160a23ba097c28f074e0ae418682bb03ce0254160845d08ce0134005800d1a960bb44168d1d012e05cc09780d883d7229444f88991142224c36186ab0b22317c19188071022202c3a0879f10961ba424c8ab48307025401e83a70016283414782b907ba060c1aa8821139e07ac1078a730586052468941eb86aa0e9c15c800b141a0a3c1ee803d012a060c41089cf112622541d3882105de0edc147898f03d60b0c232817301620ff441ec9b7126520861478ae9057607ac4c74355830600f437383a70016283414782b907ba2c741cb86df029229cc44a8893114a0f1402882bb03ea1632028c2ef00a1060e1d3800b141a0a3c15c83dd0672060c256880904060d52338c4030afa1a121aacde1118e245c36f8399076e2d644a18b0483070e9c0058a0d051e0ae41ee803d03060b0430b83551bce231c489856f84520c8c6d18cca86ab093c6ef88df11c222f42b78c5f0b2208a435983b7100e2c7440986df0ba6195c4724183874e002c506828f05720f7401e82ef03062c7436f83550b7f237c47088e50c4635521aac03d074e0ae40058a0d051e0f740268183163a1b7c1278ddf039a36e4311883c839b093c6ef83550eea188c4894183876e273c2b78b590f7624a44a3833d068a2cdc50c4095807a0e9c0058a0d051e0ae41ee8445165e169c41086e1076e0524539809505860b0430a81f505de0c3416e864f030607346ef8671106e15bc5ac87bb0f7e24a440c833d0cfe0c8c31188c6839b025414783a7001628342228821029208fc6d74183851e0e9c0058a0d088a20840a482b914e6169c597803d07ba288a04ac3a705720a3c0058a0d088a20840a48a73165e0edc01e83dd067216fc04a889f112a0c3441a81cd0576229445081f5030502561d382b9051e002c50684451042052453985bf14b60f74256809494b70e9c0058a0d051e0ae41ee8ddf0bde073446f44ad874e07d415d830d0406237a04ac5bf0c2e0e9c0058a0d165e0edc01e828f05720f7404a82b511c21af441b84ac812b002c50684450c2e0e9c15c828f165e0edc2fd803d07ba0ce40ed830d106a07341eb809507b5296646488cd0307351c3618cdf100d025604a88c71226245c58286c318a102560e48075012a317c477409590221e7c403815b1192246c04a86c30305056e4c38941160a056c46645bf8016283422283a705720a3c410814914e62cbc2d383dd007a16fc511c2b5131f227c450898f03ea351c408879f1ad21a4c19e498f876e0a3c19c82bb03e62fa4177824b106e01422dfc03d001628342228617074e0ae41478821029229cc59783b70b4e0f7419c82b51bbe16fc0f98be9049620dc3ba898986aa202610189128eeb0fe435e89888b7f263c1d382b9051e002c50684451042052453983dd056a377c181803d07f2185c59783b70dce0134006815503ea262435e8837141e01d42df851302e602c406c810b101223e4463851f13c61acc3ba498f874e0ae4147800b141a1114410814914e60f7415a8ddf060600f41fc8617165e0edc373804d033a273c15d81f513121af441b84030b7e1eec3de89c30efe263c1f48c5f0a3e06f4485498f91f2296446049899012244a20dc5ef040a106c664486d857607cc16d831c856b08fc0e685a5007a0e9c0058a0d051e0ae41ee8339056a26240fa82030586237c46386170646288c4364989856a08fc1d3800b141a0a3c15c83dd1312263c4638323067a1cdc3de8b5914470edc6dc86df1639263e1d3828f0016283415c83dd009a00f411f82b5131e185c2f7883d907a288c4c98955068a127446049938f361cdc49a884b14b5263e15c828f074e37241614989839a235a15ac1cd15ce08fc02683a70016283414782b907ba00f444c889511260c8c57385a5051e0ce40ed882f056a229436f8399076e283c03a886d03ea0cf43ca873712821ef442583fd07fe1bac3798ca31ade0bdc36385290eee05dc4d5486d857607cc177821f07fa1ee43dd8941128e35bc1a642b586461b0c1e286af191e28c442288511282261c3e1879f186a0d343808bc507fa24cc19e809905aa0c1c010893c847f0e9c147823f0672169412081f3056a002c50682b907ba2b9c44b8dc911d91a56361898f16b108fe14782b9074e002c50683dd047e00f227fcde711f108fe57383a7051e0ce42d2824103e607d416088971bd623b20e6c71d0399060e11f83230bde02c40b98513057607d416086170dd22e5442587a310ae202c664898900461a246458b51069e21e404c8703030633ca11fc3230bde02c40b4813f02e6144c15d81f50582185c0aa810b0dd22e54425884f0f46)))) (q (q (ReplayFast.packedGroup 6 0x1ad44434b5d8c8228fa581c0d5158b108c2604a3f843610942e449cb81c223ca37ecb03088919361f388f289eb02fc28f84e11561132e25c8035097503863f286ab11de28fc07086ad0216132c274812f11360dc42fa823b1b19132e6018b5d0bea0dc427a8a3f0df2042c562864d047621c438f830f16c2178437e84cb066a0d944e5800e958b02fc51f84d90d5a1a2c3438901158a241a601cb5d147e042c1b8823b0bea303c4734b5d89ea28fc26c80e10d5a1a2c343889b113a228c2728899017e2b1227ac10b147e300c1b885f50476303c38d88e709ea305c46788d7017e1a341df8b5c982f08ec1b8864d0bea0ccc6c48ad30df913d651f8c0306e217d4085823b09ea303e27281831b19300e07088968e6b1cd45af49899312303a51fc6ab0d5e038451f4ae18bea346251fc8bf11de27a4628889693d317d444b47998d1a1b5e3cc833c81c31b5c07086870d1a306c47640e181c21cee46b871b11e11b5e39d86d70d561be408587e50e3a0db447788ad8be2330c68c8cac8fcb1abc45f46d78d5623bc47386d70be21f9439d86af0df231a421a871b117e23c41b68c171986233c26589f68daf1b5c3f2c73b0f8f1c7447546d7817e1a3436b8341040623b236bc571017e1cec345879d0fc6303c38d86d712291cee07088d68dfb31fc1b146d784061a2c34680bf068223c4475879d0fc6303a32ac5ef0b65114620b8a7684b3341448540e18d5a23a407088eb08a21a3412c88830caa239c29f8d0f0162033406a833f001e1cdc3de884b17ca28c4467862b009a22aa32ac4510d0e1a345af87370f7a212c601445188a223c228ac6ad11d112862f88c6888a3038438c88ea889f0c0c6588a8116b10b663468da304c9096634680bb18c625f2070c0e109c2239c12c82d90a26113c441854911e1113e0d8868d0176320c37e8daf067e0f1c0ff82010f3a1cdc39d87ff0f7a05642c18bf3089e30ca16cc6ab0d5e038426c825903621a2416c84bb016222fc47788f11752233c19986d90d5216744768ddd040627a216cc6ab0d5e1ab407084e104b206c424489050606344c10182d91205096e06680d5001d0966373857104a70fe437c871e81c306c435686ab02161a1c3468daf03ea080c12c80e1060611443f384050c2e1eec494833f0162094c5c5825a88a31aac47780e11b5e080c35788ed05b307fc0fa824f0be216745c585c508c223c431f8639115a34d422284270dae0cbc4b9425b920a343c47d4253816206f4687890281c30c0c0d880bf1b5e07dc10082030d16128428e85151a121eec3de87bf0fbe1d8c40c8a77023204745ba841f04b6094c3e387c9147e2b845ce80e108a2197c16c85ff0ca912860d8868b09421f943f087c30ffa347212ccdaf03621a2c2898d4b1aee02fc25087e50fc21f0c39e87fd023a160412c8d169a9736bc0d8868d0176352a6bbc1b10a2635dc343899b0dda1bf44a54d4b959a0cfc12c8d4a9b5f06c41818d129aef23c44738d558a92220a6a5c79d0e6e1ffc3de8d1d8b02345e37e84029a271a345d6cbad08093416343868d1835112e2c0844b0b0933c636c86f699df241c68788fc8c6f18dc33f4cdf877e0ffa664c73d0f860d8c1af80df076e046c201803b1a2d331e19983629917105c6774c598bea0dec4ce47a98aae1ea2628c3710d7d2fc61d482c497d31de45ce4b9583fa32da5c8c30717e12d8e0d9830708091f3e39887ce966707145994b4b816602f43984b3789da336a597c0eb18b109a613482ba965b0bfc3158c2495d313e467b4a9583ba24f2539c05f02e1296e3148a598a5a1bca511c1df000d288631586ea943b0dac0e28414818303041a246918d222eea506c9df152d263e3a28040931721645da4989943a1ba249bcccd0166277a46ec9b316c60ff2436c6c3104e20a44c389470dfe13dc37647d58faa1f6a434c1ff068920e603d81a3106b01043a2872e905b06cc399432b8656373a410c557140a331c2c0477584060982136c03b19b6136408d80df04d91af619183c5169519ae3e982f105fa1d3a2dfc2f903fe0a8a27fc37104e912b6524894914610dfe49b8a3a86ab14e422241cd8b42073215ac2ff05690c3632b830d056a22aa186c2ff11550ae61918d810412288215ac6271b0217a45c841cd8422262a0c1cd190869056e6bb8d8900e504be2748434824f147c4d04115856a014204ac1810231014601e83a7051e056c41b82b9012a20e4220866b025e060c1778051076e2c743608397001628341ee8a731bbe0d1c223804d06720dfc1aa830d024e144c23282c303ce0d7c1b981cd02f21bb4428879f0f060d14132825f022a06f403d82d307aa354443a430d851e0e9c0058a0d05720f740ad8837107229cc04a8183009a1104335812f00a20edc58e869d067200340fa82c310da11940498173061a03621aac8a5113e2a54450430d86e62cb409181878bf21afa093cddf0dce163417785bf076e0c3409381730162278c1a281790f361cdc39c884b04ca097c37586ed194601ec16986231356146447c4127830e0b6c093430d8016003406c81cd033a05ca0e6c5bf13c610143dd89470dd6188c0dec8f9017e21ca0c1c3a7051e0ae404a815b107201441db8b1d0d82110441b866b025e29cc01e86e7009a002c50683dd06720aec23381f503ce16341af836705da) (q (ReplayFast.packedGroup 6 0x13b407e86bf15be17646338365198e1a9c19788cf09a228a40cc83f50ada01bc280802903aa235c479868d019e04dc09c819d004e337c0b887bb075e06f649481bc889f28b463f8d1d0dce0384345868d111e113c47288a5122232cc48b890909b60c0c10185ef067a344c16c879b0e6e068c0d989f30e721ef46588b5905a620d2227c68d0d5a23d444d890111b6240c1018b61067a1ce439b87bd17ca361c227488f89e21afc2f38d530d5a23944528911122e0c0c1018d1305b206740d5803b18ee223a6a9c89b1202236c48183030406344c16c819d035600ec63b888698e712246978c730bb20cbc6334d4b95c61fd263fca2d01c231fc66185f1115a305c68ec0e110d531fe62686b118d313b4631c0fd086e2b7a358c6b10d561ab44824c4d90f21aac43a4c179bae31a2456ccc309e222b2607c48918c52d8634687bf0f362d645b1833f067a2e74581c0b913bd28b607089ff86e621aa4e5c6d90666246c586814f088a190c2a58cf0936b08ec6b3832e93131b6c421496f8dba29442e2493782da05c40c4808903ad246e1d5839a921b14d422244e389c6294463d46898d12305a485c5a10d51172621086410b9123de2a38b02919b0ccc4ff483b93260cf23c0c6df06661aa2322c61703ea171a2edc51f131113d6343876488a31e0413141bd895e0cf20a6c8ab0dbe1fd2070cd4b126e1a1c346814d01c206f463f845109ea26d45af873710961bac30b879d0fc63744359868b0c56188c2ed8cdb0bee136453b841713ce172410b88b48bb7245c38a890a89eb374435988cd09ea1c5435f85f51219053649b8d0311ce31fc0de80e108a2233449b86e7021605342ed86b70bea191421b86b3020a23da2edc451037a346451f414d81c206f463f8451119a24dc3468cdb0bee28b42728183067e0cf42ed80b1017607d447b8b61134a2e2c2ce8b49189a358441d85dd0b8a08d400784450e161c24259814c88a3272c38a8c7f037a24dc070868b0d0e1a3448d896f136a2d7c3ce87370fc6212c37586170c56188c458890b042e336c2fb85c909b211424b7c9371236340c473491b821606f463f8c0f126e1a24346891b0bce1adc2fb8aa111da1224311896e9237042c0de8c7f181e346455046b18d62246a570c59d042e1712466c8cd0d661ad448d8ae11211303e6d585f50476303a63fcc7f1396344638a88ea98ff272c38b893711ae31fc44b46b18d62242254ecd11153a2472688c7130e2a243a685c0a7073532ce47f871311f932b635988ee829b0534288424583ce0912583c2ff1a1125be6b78d6d10a202c44b74aa191de1ac44744a3f917e1ad447445db8d66176a47bc8c90d6a24122edc6b1118513d627284ef12021ad446241058912041426944af95e62c1c448425986e222fa0edc6a3095e171a0dec9cb0d0e1a34389871504b20dc40ed88f1037a23dc4628b5f0d661cdc486884b0dd6188c51f890a837b042c0ed89cb0e261c5c27a86bb0d7209641b888f10d0e1a3468188c1195a1cdc19f833d017a07d42ed81bd03fa188c3f38d6f060e0bdc4288cb70f86311a2edc6b511ea1acc47d81b10d0e16745c585c50c2e11843f38d6f05de354c428863b0f8611141ff86dd0ace123c55083b70772133c38888cf0bb627b40168276995b06c43de884b16c6344468441db93961c5c46b89cb0e2a076c4754a3f8c2e18ac5c582171161285e6438d0e83b7076c49b825906e2272c35d8713142e1cdc32286b5147e32b442887c305ee0c1c623868d067e02f419e8b9511d932b6343868d197e1bac2448de4947f1a1c34687e71a12188c3dd8903128e122465f46458d1a285c39b833d03ea0cfc05980bb017a06c4343887f118e188c4ac81fd0fce35bc453872505de0c1c17b884510a21d3c3d687c302ea0ffc46783b70dbe04541d38c39001e017c15d82c5052619146858b02942f1a1c3de884b1a121bac37686230c52145c4638c471949076e49b825906e21ae435d8a2d195a347418382ff05ee21443e181b107fe0edc346833f017602f405888bf1156220c35a8c47077235844748cb7119e343c0ed83a7142e003a516c1b10e6e1ef44258b631a120ffc59e88be926f272c44ec71311e11cd66df86a884b3272c38a86b90e2e1c4c085837d196613d449b8735121e096444e47358e6a28b227ac0e10d161a1c6e988e309ea236249bc937113a28b64518d03113124de343868d0e6a23dc4878a2d16be2bbc39b88890f7a212c5f98b59080a1bac3768ca317da0edc0bc86170c5614644d588b11796233c19986df022a2c3c1d38c390736003c0a78a3f08891cd6343868d03621cd418187e71a12344c30d87bb1252251c49b833e8e6b23f418187349967272c38b8cb311ad352e4e58d358e2e235a659c89713961c5465988ea9a3b1a3419e81f50d0e32fc3758d178d46185c2e14cb393961c4c0d88cb31a2e31fe6da86870d1a0cfc19e80bd016607dc3948c7e9a2f245418182031a2532ce4e586b90d761c4c6da88f1060632b6346833d03ea1a1c3f38d090c2e1eec2e189470d4632fa63fc3030fce342430d87bb128e3332543c7370f7a2a1a631c3af0a921bdc26584b90c8610b24b4c84b12d124e649c833c84d319942d1829304d2177a619c16902e6141c0a94c17840632ca601c0630576119c019817282c312240b04b6190fe) (ReplayFast.packedGroup 6 0x2f2212ec04104b9338e1e48c4498fb2c0c4a64c678aae31f20f5c8af0e5e07fc0f5895a8183030419e44a98a6a15142548c6697032e044a64ca9831e0ff2520c3e500e601140438a41001d027611f809c8a8717842f185a30a8508fe1b7823b1bae17d411f409d89da027446b88f3195223aa656cc9311cd32a627888e709b2324e4748a3f1105305e481888b147f155c545409d89e20dcc26c809d11ae23cc4758c17112e31d419983ab074e241c51f88b6813b23cc04e88ea99172f9463fc9b71475027646b8897013a31d646788e918e72e64610c85f0f862f921c8c14906661fd4039839104860d7a406c129101902761b984f109b2308404e8c7311e222ac634c6d9066631a2639c55706660a7c17c8a3f189a0edc54fc3fd0f721eec4c38929144a256a51fc55711fa28fc3dc87bb0f6a261c494870712b6037c54f8a24947f0be42ab83fd080a0edc0d98361147e037c6a4409d86e60ccc48386d9013a22bc634c1150fea2f6402e81c315c605a429c854b02961254633c6d50889027619986d9142a23d414f82f903fe31341db83e307fa237403987b90f7601d44c3892912b60d1404e8327144a0314392855b0cb61d3a626c6d9066630e448d835f0732053c61b84950da930862788c1791d2191c4734bd981921a2a5cfc33d0e6e212c0834ab197aa25c45cc4a8b88fe19ea520c14b02d128fe0ff82f90f2a1ee44ad834507fa027419380c517b1279617c8b9e9223030c3618aef0d322ac2456c425007121c60b980390a9610a241ac131101b070c4e646d58daa31d227ac5a509e9176608085d910e11f960a580ae8cf7030c33d471d8c860b12358c2d707a91a362d285e48d13033c02281c302691a1e1b7823b06c915962138a408a2b08ec18b440f84760c5c13d42e7884e086c2e342d9839e06fc0394171984216ca070c17101c21c7438b82e705b231343588c690fc90b6607081710e2e0b6441a851511e50b660b882d90d1a038438b82e70e361c7435f85e70bea23c4343840f0aca231435789108acb1a1c2b286af122e3414452440f8e2e1c7407e8adf1746319c1b2832f081e00a2343c0e110f221cc4f288628b1712f40168d6a8acb1a1c463858b1126188c406868885b31c5c38d88ad01c21a3417385650d0e1afc6d585e7147e1ab448b82d9114928fe484889b1206279634486231a0122b648e86ad120d1a36070871705ce1c74661868d106b13b4435468d998617c42b28835115a305a173c37906da0b9a175c21713c905c6175868d05d605c451f85f51516347207dc137027a03ec0258072967f2cfc4764b3787820bdc1fe4adb86f62cda447c1c300e505c617581710d1b32b445f417191ae225c0b882eb0e2628fc447871511d616742f883030d0e1a3445f88f118e607d40ff85c30b8a22ac30b863b0dd621443e1879f07fa2d8c6238405067e0f040d580b10e9e220c56d88e71a1e31de29b8a5098e71a1c346833d1a261cdc0d181b30f7a212c1fe86eb0dda328c1e086291b6530fe1d488aa985319a46f44b618a92338a550c07b04c52a6636f83a71a951a2e067800e89eb09042f042eb82e21a2c27a8d1d09da0bac611495f87de2be227acaa109ea08ec2fa83711b56375c6b244f581c20dc4556895f10e617d4389887704761a3427a88510f3e0cf44ac81f510ca09d418584351531257e11d85f506e216744c0895f0156003a345c1710e2a05c43458b60984713b41b98c9297f301bc0ea4b61954234741b984ed086e324a56ec84314a12b6e346833f067a008405c8bf88d171a2c2f8888f0e2605c2569c8e709b623a2516c0cf11ff011409e48e187de30a20c7c1a3031d1a2e0b887130d16223e44b88ed1a0a23c2345c7131a3a0dcc661899d09b21674345479998461baa345c68b0d0e1a3447588e711e2147c376885110961e7c3f0833d1916127a0b8c1710f311f9656e86ab0d5e23223ccc7e511e5162e289851f0a4e230461f887e8acb2b6c35786ad11850b9e43c86af10cd05c6173817088a301240148139139e00cc13942e785ce11442b284f31b5603f41b88c51086e2a4c26a86a70b16319c137813a8acb13cc6d586b088a30b9c0708c4d106a17d42748c5085cf0dc407082e71a3a13b4227c0fd15be0bae6838c5085cf0dc435885f5047620d46d58dd7047f17842f186a506be0bac569417182e2223c516844f09e61a1c11f88e5112a238c35588e11986237c6ee82d98c463084344423f82e2223c516844f09e615c4346823f114a2a741818d05122e330c35f86b10bce10dc07e8d2f1526135447f86a70b163684633813b067e087c01d8450847f05c44478a2d089e13cc343868d0d561ab43cc80fd047e246445086bf0bce10dc6978a9309aa23ec353856515de0b646338361111a07fc1738247116a04541fa423f912e223c4788d0502e2223c516844f09e6330c35687991bba03f4478886f0d0e1a3447c8aef05b2222c0fa84af038e04dc01480c9001e0cd42d28241047e0b8a437c0fd18e634623ccc6b1120e226c6618d051205113e070886310f2313443b86ad10de13a4661844e85b30c0c3468799067a344c16c85190a521cdc03d87bd10962d646008ca31951223e38c8170906b21e4356886e8bb3176456f444f9a0a21ca0b8c71f145a038463f8171189a1ac4276818682e331fc5168d1d089e))) (q (q (ReplayFast.packedGroup 6 0x1fbc3f583b711561e7c42c88ed041224e254fc2371b12233c54087ed8aae2e6442e87ed14812a064828daf013a0c2c589800e94831c1c4734a3f81f20dbc4828bd9046602746d74a1586de04e44ea8bd88d231a4426349f581a20dbc09c81371aee012419789cc93af034c0074939944a0d0a15ac657056922160688ac6901b0dbc631477181ea032409c408d811a23aa33dc6930d1e24e2046c8d7011a1c7a1c4c7f504f70114007408d811a225a0acc5a315c50236028837302b209ec1c48cc3011a233c1df867b1206080c645408d82b2014413d838900a2023413d8373198623a42ab8333060623b41018883035610142fc87bd076e1dfc1af821f196102361d5837306661b64068854916c2285425d89fb19e20234245846113ae0d7430784448d1b195c4098987058e2a0451e45f987fe1ee43dd89871252289419e438986e626742fc88e9071231cc467467b98422e322dec0d1147d0e262f3838911de27d444143898db20eac2a48b610b7a1bda13dc37310de20320acc71f112e01441b981590d7e09ec63a83890bb3239c5698c9287130dcc5698cc3075631a42578c4d11d20edc21a838910be1f0c5aa88aa87130c0c2ab83b706e61afc2f38705144a193c1c480b106821cdc636438986e60ccc36c83ab142a0f8c03981c3026e04f41ae868d148109ee1b9805101fa176456f8c17174600a41b28363198e0edc35388cf09a21b3c2a8870310be1f0c13d415986e61afc2f38d0502b223ec482838909b611fc1818557119e19ec19986d9111a0eac50a8d67076e0f8c63680730efe1fac0e1870701be331c557813a82b30dcc35f8bd30ee2179c0ac8a9f110a27d632b83030daa20c442f867f0d0628f460f8475089a27d254fc4db1925056636c888711ea06ac061852113ca056454f88ae97a707ac46747718db20dcc1d58d67076e1dc405880cf01921e5c67188aa8ee30dcc19986d9075628546b383e300e6070c35f85e70ee204f45e988ab00761ef417c81ff0efe0992682c43715bf0dcc07e8ade86031e7c3e18301110d338e08a800e8ee30ebc19986d9022a28543b88d6700e6070c520813c97a722ac5e988cf0db20eac6b383b716a9143e287849498ff1b54428479783fe1e5c5aa4c1781fa34f40074bf98c9e1c1236ac79f0f860c021fac4970daa0fd425d4bd182923592180c301170334141948d248603300468983ff06021012046c333027204dc6a5808d00e52cc607e8139026e02344e64a3f8a920ebc5a086f6901b03f440648dd88a61072406c43713291616042858487eb24c4442415983560edc1f283e307fe01cc3dc87bb00ea261c3b7892902b20cfc1a2801d0d26289441f8d590ab61cba1c4cb9910be1f0c3cf8cdf1802338c5c08a3a85d715545e8427b833a0edc1ff420f98fe337a028c05111e502761078a0104e50146475805106de027409189d511ae13c427684d917b232b204ec8d711ba0274477827b09e201444a988e70aae04a407c80f501be0dbc26c847f0e0e1fa43da87eb0fbe1fe442c8b99119e0ccc6c4807300ea0bac53a8a3d0c8e003c4788b9d002201641d587c902e6144c5988bcf083e127a175c4d901be155c38387eb10b2353213dc8d700a2027413d88dd06de0cdc1b08363046e00242788d771b0e01cc09983e5028e099c13780af0d4611f45a688ef119e13b419286cf11d22e6442b87510b2223b213dc05106de275427884ed013a136413d800f00920bac47d8905147e2232175c27b00a20dbc4ea813307120fd41b28361046e1a94190800f119e1b3c27884ed09b2305c175880d0b22254c5cc88570ea211fc47342eb8bee09f4049871f05d60c6a1fac18b17f20fd21c4c05106de04cc13d89d5013a0ccc1b089cd139e022400784f109da136460b803904fa17dc214880d087e110423084950b521aa41c482c50619305e27884ed09b2086410a830d101b305c47c427b80a20dbc4ea827b05bb0124007427b80a20dbc6bb8133101a06e416e86b704f536be18689029b4708dc1394da187fe0ff404082f1036d361e6bb8d869b1b01240678d770266361e0dc80729aef012c0e18132911f06e444749f58d961b3465546fb90ae16443a842dd93ea0d9213dc33306ae0fd416e827a8cbb1a3c37d85d280a3235c02888ea87b3165c32e875107b1354e42288510f5a1f0c6a949118a562442028c05111e632046b7c4ed11d2191c478405191e6225c02888dd91ba320254fc3a91acd272649487df1391237626c84ed1925014664084ed013a0142330c2f9153d014602888cf03d631cc48241eb98422e22028c8ef06e60ccc1d586d9142a359c1f1807300ea0edc028829f05f20ff446e87b90f7619844c3892912b61a4c5128a050ab607aa6b3c33307320d7c170c2e11b4901461d58050990313c44734ae385261852028c6d906e623a4455847f0aae0ccc26c80510ee21fd4123807506be0d8c64083b701be048c330870715c61fa43da87eb0a261f7c3fc88590afe160424f8a050892068c63c41b5810606d26b2c1b902d1354e367832519be2f2c0ba81b7077e02041fe4d4b87c60d9417083989603052c58080729a930be42024d1d87fa0ffc17c81ab10f92bf629080c315f92ffe3d6874107060e142c983bb17fe0a2241ac12910690c061808b9c9a27067c0d4872e9a0b277c0604d018752) (ReplayFast.packedGroup 6 0xd3a3b8c3c5091206ac1ff87b90f7625044948c351266037c05884d11a1e12f4280856d00da063409a802d009d0fd6505848910fa22343d3877109121e9c68784bd07ea24c419d800f006200dc53347a78b4a1daa3b7c90b001d1dae19c89828d1317c42ce8c6b14f618e45c540898cae0222330c7a310ae1ddc317870101be087c3278b1a8b6b1ea43bb40e991ae03a444b419188fe120c078414581722dc2074c0e9028a239c1e2815783561fba0a2c0e900a223042da85550ab605120a8c19102a1051629081ab01862ea41818c6513c61014193832904021eec395876f0ed605140ab465d8606195c5d084028b6b14840d580c30daa200c42f8583060611d463289e3064e0ca45ed8a2487ef0fdc2da869314c116165298b8a81d3220c47380e90b0a20f22dac6570bda2df41fb89851249161647883c50b0914e619d894488f70f14128885f15c911ae48c89130d86306a074c0e911cd0fde3d288590f4e1fc411485ed0cba2df2074c3f7107a0f14074834f919e1b3c003c25110be1c0436783c506462d945f28c8b16d2194c3dc81f7040225043d68a1b07060e04050800681d3155c47483c506462d9421980e913220c0c1e2832316ca156c2aa8ddd11da22ac101853901d20454007805f0aa230d41a780df005600b402284d114ce11ec24784450a96190c23545398f461e9c4a087a513861ce43dc8859176a16bc567865b14561d3a1a7c0cf00220c0c36c83ab0ab615542a883c5021630d4317834f01be08943448135107227ac418815f15962dfa24dc303078a2c1432b85ed0f4a262a1fbc83d07ee233c1e286cf18421c0a1fbc3f7107907661e286570e0a217c42d87ab0fe207621fbc3c5086601440858661093614e443884db115e240c08a8355040616d400743558db20eac064833b029630e41cf8293051a0fdc0b4816d00c60d52438c8e911da080c23f8323078a0c0c2f7887118da1dfc39b87a50fd632c45678ab71242089411089f31a2a2c7a29cc3ab0db225dc08a8bc9102e152c29c800f101b0cec0a58d990889175625088ee89370f1433080e913ae175445583c512960c0c08a80e9021623b40078ddd11de080c00880cf13ea24e40ce885f0806126c3dd45d581d2275c4bb8303022a03a41e288ed001e377410180cf0baa21c44778bcf13ea06742c082eb08061eec49489c3101927d602f86d9075605cc0b4854b0a7228a40a484450c7a0a4c2d182c10c2a376c32783990e0a25e41a74991932222aa4ebc9771323045440b800e9297252c58248178db20eac40b4977878a1984455494b8cae1e9442c87048bd72d5c34145b580220c0c2f789391022217c5dc87030e0a126c34786cd0cb61eec2da8403083217aa49cc5ef06061f0c41c84030afa264224dc9c312521c0c512868f09360d0241cc3030f861e0c2018839159d21c63fc88030ff6261c3e189c30e061c1420186cd0cb606cc2d781a30e9d20f602888be905b120c56c48179792248c10d805f14cd20361018ab70172031424e8c050b691fbe06187e5907a0ffa2f5c6fb0fb10d3e19086a7145e0d3a24dc49b0b6917561e282290bd62c142c887a30f4e1e944e187f110b22e6c2da85d50ba61f942fe841918611fb60678a7281d3032407447e58cae1c123e7c0c312651bee0d1882c8bb3252c3a9443389e210ca216c031085910ce475889700a210cc46b43638be20d8a219c8bf1bae13b447388e908fe0f1426c83230bb223b41018ddd060631b45d8877f0e6e1fac5678cb1156e319c4f98221017210ca2ecc3c5094223bc58287a5060617b463641b58b0206d42bf40e9867603dc07444338f9e10ca2c2c6c30a3e33921fbc18b07ed113e1d588ce86c7167460985e10016079c5a7430d81021612171c05f10e107560a58c390d3e02ba0adc941130e36c208fc3c5077e22ea074c4910fc903766b580370979027667a874e81270a346d2405180a223ca046cbcb17f5022640989870ba61a3c5dd405191ae01440468dab11d602341b7805119b60224024804b012626741378271013a03d407c811f00e635ac6c486a30d4e0b8c007409d93aa03a41b1409380a210dc56f815b0bb102260ad808d06de014466d809d01ba26742f388ed0e3e1fb407a80f911de0c343f786570b22034c10a813d03aa024c044859b0072087c20b82c7102a205c4e188590b622e2430b8bf1119d03762278ad2813b056c046836f00a2336c37d880d11da1fb406f80f501f223a449c88ef01ba0c34007821f013924e61b78cdb11da1fb407c88e901be034c09e81d511de0374186821f0b351fbe007823301391fb61b7813913aa1dc606589d68df70234028815b195a113e1b7844e88fb341c35f415b811a0144406847d0092012c0ad8ad30df5056e025804906de336c4ce80d113ea35ac137827101ea1a8c353800f02b60b8a37dc051011a20341b786fb01be03e40398d89119e1fb447446fb86de27545ec813701d2273223ec051011a20341b78cdb0ee21fbc56980d11a5604f4476871f03862214039847d046e362454088cf0d9e0c945cc86fb11dd1fbe028808d06de1dc44068cdb0fde03444fa8d2b027a037c38f81c3110a01cc23e82371b122a04467855712ee2e623f7c051011a0dbc4068a1501f2037c3b88cdb153e01cc0e1813d147e155c058836f17b229041198a75013a)) (q (ReplayFast.packedGroup 6 0x30e400384e1017e02d403a88ab022a0cc4007801100be0b8c0fa8a67124611140a7891b02de1a9c0eb818d10910b8e3ef8bb712521b6417183410a26147419086930d2e20fc37b8399152e185c13f83558ca61d3205ac1b1177e233c1db86d91872138405f87df176e0f1c1e488ab022a113c4e5800f0022205c6dc81fd0fbe0f1c1e484e1173a1d3c3c284a3050e1ca41aa851d0169113e3ef8bb712521b6417183410a26147419086930d2e1bdc65083990c2e09fc3a689aa88670bf40d884e1017e0ffc64187b90f761ef4349869906460c9c194898712521f7c3b18a050e0629dc3ed8a8d0ab6009451b43f18bea08ec27f43d98b3e170a1aacc79135632842c9874c8663152c32186f685fb001c43542e392523702079c0f304570ca411542b984de14c43f9872d0d961c0c380855b0cbe0e7214ac699064e0ca453b80190f9509be36685550e0508c6623866b198906f64ac86310a6502060108777013202020abc5f50b4a11c207dc2291995001e00388f281030ff41ff862f01020b2454a405180160142076c6c306462bbc1e283d901f61e543dc8845157224cc0768a310ea6008405c85190a52083455f81dd0d361eac35e40fb86460f144a089870e82173435e40ed878a0ffc6d08177178a25e461a40a1833e019a003c00711d501462fb837b14a900f64ee8958800f235c38f803d000e0144278837b18b201a445f83c5064602844418bd50f72261c47480c1947a23ba050c37b09e203444428b610a9202842468b45021201b40dc8d2b02da05ac02481bc81430dec27880d1110a27c409b86a30d4e1234024819d1b0e267400783ff046209c40f987b904fe0a543d68a27119d01a623e8489187a265466d81970ada10fc29a8c2c80cf1d3c3978d27018100f638f88e711ae001c1bd883d078a01a441e83c502ae00f441e80a10216019c2278c928143001c1bd883d007a028466c805106f6336c35f80ed07560ea4446888b057221f2076c32309860f141bd810b01f5028608584ed1bae0f1403388cf07560ea444382fd10f9019e1e2832300cd00f641e83c5000e0dec01e806989b233640ab888309b2136c569832306f6042c66d88ef11da0ae42c888ab0936233c36780a117122e143ca87b910ae0c1c17b8a3b0262311c1988b3e807b20f41e28157107a001c0288069107a0f14085832304de324c0768007107a014401e84350a7623a201ec6e7115600f41aa843284df20f419183c5000e0dec028810b09861afc17180fb87e2233c36780a10f2a1ee44a68cdf07fa02c40ce82ef027a04dc13780df01f61ddc3d187a50f5e21641c0870104fe2c92171c007107a220c1bd86bf1a0e0f1417180df0eee25043dc849b123e22aa24dc49b0dce00f4219c00f042a10ca171c6d909a613543538a291b2a246a034c3c502160c8c03480ed919e019e03385b5173203b442f87c30f3e1ecc4a680c505c5019e36783c5064602843ca87b90ff2253451d8cdf188e0ff406280b90366063c3d887af0f4a215c61a80670d7901a66eb89530a7601a4441453b878a0bf62da80ef01da0bf41e2855712821ed44c386bd18ce1c1410f864f0b9e326447744298f72247a034c3c50b6a037c37388ab007a0d545ec800f102e01a21e7c59f0c72170a050c6cf06460f144a087ad130e30d41c183cf0e06028427e89b885c71b3c66f8ca9147508ae05c882c80cf019c078822b164d04c60628c3a80d30854024805f007204c417140678e621cac392875d01e201a40338c071a8a1b2c5c341318262361c214830b15490bf63ca87b912662ae41fe80c503f60bf4178893c8a4b0dec66d44af8aae136c545449b86f6124407b86bf1a0e134a238c2350bc110ce1d7837b19b60124067805f1a5604f401c81c300e60c2c38e842887ef0c2c6de434f96b62e020ecc3c503b1001e00388ea83b30fdc0ec42d58c4617bc37487a11a3d056e6878437187a134c0cb8ce882b30cec3544007800e235a09fc941130e1c343bb40e9908a1bb2003c0070e3d013602683a70d4e1a7c245848d001e0e6447b8800800f0144003889301d210cc0ac889b0aae224c1e2813f10f606ac5ea853b0f721eec3e08941130e24a43ff8c35140a1c1407680ef0d961b3416a8ab9126607740108729127a2a5c29284710b0504fe4498323078a03445b0854902b6233c3678b9910be1f0c3d587b319be30d41c1819d01be04fc09a816d02d600b404381bd875e118c032415b910a122c34f854916c2224c19183ab09361bdc4488461088a247c5d781bd0f750566505877110f5001e1a780e90866014441e8159119e1b3c1e2800682b3192436c8323078a042c0ad888303562f5429d82510f721eec11282291006217c4a08929186a24cc04c80b1095e12ec28985350a8a17e45b681588bf3156c2ab80f10e7e1d620acc7030e0a160c36586cd0c9e05640778b5682b311140ac8904895f0ea436c86a7091612340a88293095e122c49744af96a61bda0a8c39902a20e7a0adc323078a2d9443e8d1d115e06ac3dc855702b617e445a84af086a1a22324c6d906460f144428b610a920eac24584170dee185c230849b16ca22bc2228303175e12bc45985ef0b6e204440587c3105619c463645bd88c2192224dc8850b7a122c5b743f5878a2bb21a7c051086603a445f8323078a2d9424d877107ea) (ReplayFast.packedGroup 6 0x2e74143879b103219fc341844d18f201fa143c7d516bd045e0d68bf3007e1ef43b1877f1756045a03fc4930ae20c0c2f68657017e0f1c1e4807f03ee080410181ff173a1d3c3e289df107e32dc24187950f361d0440c85970c6d01fe1a2892900fd01ee04084930ae20fe4361807b1142195c18e810b017e0df41a3800116fa217c42b87c30f3e251c6e683fd07fe2f1c00bcbed0a320bdc0d082868003195c36183bf078e0f240008307173a1ccc3fb801719ee0a1c5188529108a25944c384dd0ac22eea143ccf7060e1d3c3c282ff194a1f4c42288510b2e18243cf8287064e2d7a00bc0bf0a320cc458b400187920f1c05f86570d86000421c85290c5225946e686ef09ba215c2398433177500061e483c7057202fc21e81ad080a1eec3de8947071237343b18ca3000229ac00b85190e5a13746dd8116887b0f241e382b90cae1b0c5ce87330fba0cc4655861b1946213440c84770d010cc605f85190dda2144425879f0fc22d7c5098025107d0c7636184930ae2218c1b9889301db0f140768b7d10be215c3cf89471266126437642fd8d862fb41e28a49166e0ffc3768ca3060e068467342e3880a278c3dd820105c501ee3618081089e0dcc03d887505d702fc17583310d2a2d643ed86530f7608044a38bed05c50bae18183c707920bf20bbc28d063901fe3be882904ca1a0c01f872280f701ec36180ff07920f1c18185ed0cae0bac612407b860617b432b8c250c52186c36180ff00f61eec3df894710321bb4341851919562a5c041807f087a24fa06bc80d0dc21112040c0d70102228c48c81d91195020606b86c3093a224c45083c516fa217c3e1879f0f562ae43bb83ff126605dc040449d81ae113e3618303089e23241e2832304a22d6434a84ad10a21eec32986290dda24a428c8ab9067e2c0c54b444f860617b432b8695184a0f1c1e482eb03b2051c43f86570bda0c0c361849310ce13cc0e3807b0f721eec3df8987128e20645dd84a30dd901ee1818c250c52186c0a384930ae21014157808300f61a0c418882910da1e0c54b8265087b08044ef80b90711035e44b80d711dd0e264a38ca305c5035e06b88f10cae17b41818695184a0f1c1e482eb857208040fb82ea81af225c06b88f0855f0c0c6008b59080a0f240db40d7855e16ac24985710d86035c43a84f3028e1afc44685e7038e113c09b813d01fa03d401d890508fe127445a8389119e0c945f28d5319161ee43768bed194607dc3a0851908790e260e38115074e0e2400786e30dc2009c222854102e51276181810703fe370c428444f8162033c064800f066a113c45a8115174e233a227c2f90f2e07fc1db834506be2a443cd40d789260c0c2f68657170a233c06b844f09e60ccc32b85ed06061b0c24980ff184a0edc315835f115612740e38115074e2c3c09e82471ace01bc14682db0dc6013c6018444893b051c441444f86660c0c0a3869510c230941db86170c560d7c4328115074e2c3c1238d67051a0b6c37182c101b3018c22240d786062e1446782af0666195c2f683030d86125c07f8c25076e185c31583610146035c45581471106045434540d786660d84051886501ae03641d380350066113c2e342af868e1be415788a31142227c2c686c3105e126c0fe8a31060e0bdc4228813130e2cac5be846b97d208ba157c8f11bbe15144898809055e11ac3118ac3132612741a2454586062e1446783331aba23b20a3c6c30daa21444b040ff86062e0a057c0ff028e02ba2a1cd33094914ee025813c8a6b0bfc630453189e6330a27fc4f319b502ae11d85f51b5613a40978c990a8602ac4da89a6895f146437644a38d0615442898be28937195c6ab44938df2125c1fc80b488fb25044c3832b17821c02238c14b126e35ec05780630d3e124c406444f8d3a16746b3444b92ea2892219cb3b0ac10f3e009806a875317dc31f8b0886ab085c1aa4043802a010a169c2d30ba50d562fb863f19110d062fb83ce816b02d446b43318d861e5439b89870f7a212c38083ff18022fcc518875303421d3c22b85fd0a321f4a17ec2b903ee08041758a3110a21f0c3cf8bf3196d0bae05f86290c360b8c3dd8bf3196e26ac39b851910961d4a171c9291b9a0cfc28c8bde85731b0c05f87db13c61cdc0d6884b0ea62fb46518ce6816b02d438f42959a0623c20c6c0eb0b6903ce3e087ff0f72261c22582b90b0102d647388eb05fa06c45df88cf086602d41d483ab078e0f241e283b709c202fc0c687bb0ec22d8c5838a8d173a21f43ad80f2831b138405f892913922d7c3ed852106420c9c43f887d160e081c3de8cb70ec6063205ac43307920f141db82fd03622efc46784e1017e02d414a87bb0ec234245b18a8d06062e7406f875b01e621fc43d8333151d03ce257852101e50a5636c84e1017e24a43ef89c916be1f6c5db85130a3a0c8434986970d321bdc1cc8a770c2e09fc012883f06aa2a5a05ac433078e0f241e283b705fa06c45df88cf0db2138405f8c39016a1eec3b087fb1a122d8c5838a8d023a0bac18180df05c604540078011008502d617e81b109c202fc49487df139202d45af87db0a3a2c1c10487bd0ec60a5408e42e389c2229c199836106ce0e641b88c37112217ec01f89ab16ae2daa0c6c4e1151a2dd406f8a8f10f502d617e81b1177e233c21983b70db2))))) (q (q (q (ReplayFast.packedGroup 6 0x122405880d30242003c3cb84d1116e158c1098409171511ee07086f907f2001c2b884970926130c21a82510be2167415cca7b0bba31ac3058b8a84a31b0c18188c905720f1423d8a490c3618a4128855d0f762a5c396885112521fcc3768b810a5d124e070814701d222fa0a3c303120a051c461430181c21be41fc800706e614c4477408190d6038437c83f9000e1c64478889710d614640c38081155222fa040c6f907f2143c1b98081133907ae25c85b90d51070634f86e10dc6294425c40818b9610dc69785e70df20fe436180e1000e195c18180ff03d62cb461283b7078e233c30d862906660d841af80f5043e0b8445585450382144c29f86ed108a21444a38089060202042af41c1897612e406884210b7236a452b41478d860f1452487b90f7a261c3bf87010c9e12b430b8673028d061e4358187038111364db8ab88383038437c83f9000e1c64478418791da061c0e0851910d60bae62c88ee83830384175418790d6146437c83f90a1e158444f81871226038437c83f9000e15c424b83030382231c6dc847b04a203a452484ad0926214448187bb0bfa18a43a9855d125216320e0c0e10df20fe40038571092e0dcc22689030382124c5ac86530f721eec4c38929128e2b9451887530aba18a42c6ca9717021f5a0e0c3b7077e233c199836106be03e407a8241048607040074187913e0fe437c850f0b9637841b981868ac3137444b41c1838201cc06988fe8a971b0c289853f0dda31fc43f45458d461a7c0268a568a87185c518451981c2000447344dd84061372287c4f301c2001a27fc3230d861e544228ab9197e28c40fa8d1681d31b0c24484ff07ea144c07444ff8d8603842448d0f002f02c400b44dd8d8617bc60d86230d2e2b0451844a388e2151c06bc53701ad0b8e35582e28943115c3b6449d920e03f443b40ad815a143a11fc23f1b55126620c86250a850aa621f82a888f71abc23d449381c21a52028c21900a111de26d8afc889b0dcc226443d887a33fa09fc0e1027d0fd607083f4855301b4154426d86e209b2207c369081d0946070825087a30f445b440898d560222034c4e500d10f3e03b83ce88e70e9c580446b8756272a227c3bf1561075619d81d4889b13b4437443d8d6a2cba21cc0e11b2d02be19b80ae81af0e9c06b442d8db2246a1c4c5f315c10abe070877683530384317417b88c610b2076c0b906520cfa06cc10300e501fe18381a9080901ee17f8847020d0006249871911e201fc05f800102f622fa000c07f0216000403d84930df20e2203fc00101b201ec24986f9092e01fc43b8439123101fe24b86f9092601ec06c800101da0c8c1e285f70ae21b0c577843d00fe16741bd82af020e28c4432861714fd10f643a84f30a4903b607688c910ce10e61bd807e81db0dc427f807f10e90006249871901da124c2b8800111e103b603d824f092615c421c837b06e221dc43386c301d910e6249807b01b213fc435443386f60e4666c88ee871302ac47743319386297a06cc4930e3203620ecc60d0b51005e1e281d91265000600b83c50001005e361801716fa214c5e3431d893224ca17ecc090cc1036606c88ec82f724cc39b87bd10960bf200bc0bf0d86195c5be885f10ae1f0c4a38dcd07fa005c1ff40d981b223c2055c3710155036618e86230d8628c44228851130e1f0c3cf83310e022b941ff865b02f60362198c3c70792036218ec07b092615c418e837b06e221dc43386c30c460f141918a3115de0aba18ec31d11e102863e1879f07fa0ffc18382f701410c7603d82eb0c4601ec24985710df228c44778cd909b213cc055891110ce0f1415742eb849e0b8e32b86230d8628c46a8849b108a0c1c17b8813130e2cac38081dd078a11aa15cc919095a232203dc4930e3201ea0ecc13f0f29024e199835f1ace0e5c3708093186d04be0d08be680f723c403d889681b32d7c3ed83270652082c5c8893c80f701ec36182ea80ff330c09784a080f71b0c03d84930ae201fc43180d903b20abc5188617105e2e2c29881f506e6224c55c87950e6e261c3de87010cee2922157c6c3108a21444c387c30e022b941fe83ff0cb605ec18381b683b31b0c061852b15de25842ec8dcd0d320c9c1948851109606a40cf87bb0f3e1f841fe8345094a0bdc012893c81b313cc36183b7077e0f14467889306e60ccc1b0835f01f203d41218241001e01cc0e0801100ea01145ce813d019e21ec41f8aee80ff01ec03f81d906061b0c1fe87b90f761ef44c38929128e1dfc3808ae5020e25845f68a310dda328c327865b0c2e188c33985130a32051c44588b30fb22a5c15788cf01b2231c4998b031571036624984f306e60362157cc7d1915036624981c706660e9c15780750fea0e4437186e101b205ba157c6c30e66157c5e2890305c602c459841d986061b0c1fe87b90f761ef44c389470efe1c04518864f0c2e188c3398873028f17c42ce8bc3171501fe1e288bf00f6124c4ff83bf119e0ccc1e483c7076e0c0c2b8836106be090c43580f900e601d40a3807f036e14a431489a081031eec3be8aa1080901fe0a386c3055e1eec4a386ed19461464655407b80f60204451891903b2232c1b9887706062e14467833300fd0a1e6d48769088901fe32b830300fe0ff44d98c5a80ff02fc32b85ed06060edc1e383c9022e) (q (ReplayFast.packedGroup 6 0x2d60008043000e02d444b84350e3223a4475855703620c0c32e8c5d11de1ee42f8859d0bba261c5fc40b58002010c05a800682b3080c51d40f38362083a072c8ed1106080c1a740b58a321c6404080e1092e1b9c44b88ed11d223ac6ee83030406155c0d88c5d1bb22a6c01f80f28003010c003810b0df20edc1df83c5119e000407285f7016a056c38c8489014633ac21b859d0f4e293c08ccdbf130502d645f83f901c202d42fb86d902160dc4199815714ea362462883610e322e4c0e584d91106037c053829f017604641d08761053624a46578340816b1be405a40e5800e010c1df88cf0002042c37c83f901ca056c27280a306fa1c6408bccc319f5028e24484e50db20ccc4c1859d086e028c29e84dc81cb001c02183bf119e0f1445f83b7000203840ac810b02ae1c641998435076e1be469d8897172602041e383b7060612b44748883017637644be8a6b022e07dc3de80e50ec604620acc6f907f202d2000c3c50df20564000815b0e320964034415b8df20fe407080b58e3202d2000c1590db20f141db810b01c2000447688bf11ce0dc4199815704f20d8447780a7056a056a0e5c6d906e20ccc1b080a702b730fc1cd415982b6225c47680e10406000447384e502b2070624486d90a92303c1d582b90dee31ec3b585a70b79056e1e283b702160384000889711ce23b445f820302ae056644183031bb1055e23583330db215241d5842d0dee0e64053860f186e0d9a0a3c97f0a21047e28b80ff8c6a18843ec40e9810e05aa049c33301260d82021c8f10086094a051c489066610dc0ad8995187a2e3c05185010dc6132c3b7408191d6137c474407b8dc62942021c5190086001c08586f909de01ec2fb8c51010216745278159119e047c0bf8147091203a443f80ff05fa0ff40e682351afa0bbc108860b19fa19ba0a3c5f70b3a293c2778c510ae210d40a381570a7e0696007848d057105662fb859d149e13bc37c80ab086a27b40e040ab82ae29ec00786e102b10206021851909de01ec2fb8c51000e042c21b80810155051e43f843d110d02ae2b88007127602ac464843d120902ae3618b7d130e13fc45f408189de12246768c3c80f714642778043000e042c1fc80ab119e01ec1be8cc3010101ee0bf80810be20efc07084ef0d861be403d8147112221ec29f81a5086a122468782fd01622ff457a894c834b16742f884ef09ea29ec17e863b091a16120bfc1a501762ea20a3c3bf16b2322c3dd81f5128e150c5c540ff864a0efc07086c30f721eec3d689871252251c1c18ae5129a28c44ed817f09fa02cc2504081864a0efc07086c30102055407f88a116b2322c3dc87bb03ee08043d6898712520e0c572894d02fe13f405983f281ff0efc07f40ab8a3213bc02183f9000e042c055837d198603842b88497039603fc45088c904a203a40a341cb8a3213bc02183f9000e042c055837d198612b42b883c5045e2322055c4ef0df20ccc05585f10b3a330c0e084350bc20d4c69d41c189121aa437082b1038102ae00384ef015601ec040853f038203fc45a8115074e1fd417e805d0396123417140ff8d8603fc44b408188ae2284040888c88af1b0c07f8b7d10f6217c0d28ad6815712b419984ef0ae2001c22b80ab090e23ba26ec489149a210c27144ad91de124e2f68896890f195c59688aa88af0edc1a3822f1142223418180bb12fa045c3dd8b9d12522e02117c3c701c2125c361865708ae1ee43dd8813130e24a44a38bbb14621d4c651862909ee2a5c3eb877901760cfc34b83270ba62e041174457912e195c361830317e63094314861b08ae32ac428885f0ea613dc5dd4159891a056223ec6af08f911ee07080b488af1f0c3cf8bf3173a0f2665d89df01663252049c0a701250636070818c861b069405d87e48603087c6a04043808623c215cc2b909750b8e007812f81aa05ca055c3b7077e0c04467404391da02ac02184e501d222fc055804309ba13941714043808623b208dc48d1ad5010e0038043023623a445f88eb078a04ba08dc57111d222fc1e2843c8087115c361800701c211ec44b88e911d60dc40d884df0aae04bc4cd83b7077e0f241e38523119e0ccc551836111de037c2c88043128e32e46bc861f041607f441f84870ea1010e0d887bb0ec21fec684811b02320c34021447b88ae02ac27782e3912e36ac17188ee825f0384097445789ba23b2180c04d06010d3e0d280bb16f50c0608a82fd8a7e268c15cc4cb019a003a097c55719f102ae003810b0df20fe407080b5000215c447e88f90572226417188fb0bea02ac46083c5087a23d427482fd12662ae405980bd03fa1ca431184ad191e0bdc09742fd8d8603843ca892905f902ae07086f907f202ac05a42b981c2000426e88f8830f1b646804121884e034c26040818d86038436a885110be28c43768cd30e02115c2fe834f152d001e37c83f910d6143c0c38525030e14641fc86f910d6143c070800701020c04090889311420f142f8859d0e32228c36180e9086a2d9a090c3f901c21be4003871907f21be4287830301c21be41fc800702420ae448c88cb0be216741e28a490b121ee44a081a9055e087c06f85e112f610d215cc5130a9629244a487528243038437c83f9000e11ec48c88cb0be216741e28121098610d415c41218a62258c24b890719de) (ReplayFast.packedGroup 6 0x11e36f831506ce0fe40858115074e035c277825b02f2003c10a805f07ee051c023844505260aec1898a0f1045011e1d3821500be0fdc2118547008e20740b98a0300e505e61d3833b0945051e29b8dac81af23c418a8367022a035c38a88eb04b606c40a3821511ee05e4245804d088a283c14982b482f3017c1d384bd097625b40168513052605e416182ef193905e61d3805f00722b4414982ba828f35ac089c48d001d035e1fc810b042e17dc2e48d610e2a035a088c4bd18ee12ea082c1b1064610f44998acd0e6e0d3c08940d7874e045412d800f0676035c23840f3862a1be41b3829f0216139438a80f3119e094c08281b10222085c2fb85c9028e08d422282a501be078443f88cb041a02ec0bc4111836212242728269016202f4687851306a6232c1dc830101be044413c84d086a7276c42887c30f3e0ffc5e68405067a0ee41dd88c7060e2e52134c1b1067e1cdc3de83ff179a0ee420188ca828f122427282170bee172411a83bf088a14dc2b38147054908d631d83d8839b1b242fb80b1019a25340ef873712d20732082ca9d118a08d4364820d034210a4058810d1a1e0abc2898d3e81e71be408583150e2a0d9c08281d704d217dc079426991e222fc134830d8176220a134c9330e6e1ef44a8835311d903ce08286df0e2a122427282170b9203cc643826915ce10da079c6df0912139468784bd0a9e109c2b389ed12e603cc61e4269990e10dc1c4859d006a1cd20ebcb93153a23141868888820b13940eb848909ca045415c854701ae14dc1d386b903be04140078437042a111402f826883bf358400741d79a32336c68381048207017c1b884570e2a077c0eb8569020627841b2823b086e135a22bc3371641113e1dc820c88971b7c19983e7119a0e9c68541e187720c020efc06f0626326a0bcc94d077a0fcc5d287370a5a146c0bc4143864a038442288510f5a1f0c3cf8405067a0c1c3a78cb70ece07840ef8741070a12140a1443d92d624ca216c429017a0c9436480e10f621eb439b87b9108a28ec1fe86eb05ee33dc65b848503c21e42214c3250d9225341f987950e6e1eb43de884b07060ff457486ea880725341f98ba50e6e148c28b8178841b0c9436483ff0f721eec3d68929128e0e041c1894d1476276c37581df0bfe026c27c80bd04190c3605d830d12660f0c39b87bd109610146698cf714b232921a7c7bd069d0d9e38a871311560d9c47543f5868a1e6c49a8d4687e7276c1f6c94f12990f1e232864a869f212c1a743bf8d3a25ba1bfc20906fe36021d5c62b11e10d9e1b388f087532a5c3638ccc814720fc05143678c560bfc58387e70f761a4c3638929128e0cfc05e8366868306c41a043679a1a1bac37986930a462a5c051c33f0166028a1aac52312590d4e1e183c116c60d3c428879f12662ae405e8b94869f34245b18b3c868303ac180433185fe14d46c5867e862b0634473430187fe250c15742fd84163482171c4090b8d0ad61898b42856307d455a42a5891e159c268429b8dd21a3c32a4047808e085401c42798aa2267c1ff42598d923102129c323064a22ea128c3e706bd063600088f30e260634478423591a20ee4462422f88ea161a108c3b91195083e30982e50cd907c600681f10d52142424a41d983e200346b941d783ae30ca0c6c18d03830004479418d8e2a340c47541799096329204ac1790129061e315812682ff002c1f680d906260c5423c845d0882363a0adc50d135d055e2948156803b0a94151801d00a9055e31a86f2827f14a466741198d8e12ba08bc7470b85039608a88a68183028c05ac0c50157081c1a240a38e5220fc0fd833c802f03ac26f8557002d01a650f80bb1629010e4db8d48802f1ea4555844b18dd0006021800702161be400080a30a3202ac27284890e3201a41b88ceb086e341c00b859d177a293c06088cf0d9e02d446288b1027e10a2060c7a70231005e003804301461464055871909ca1be403483710912000406088cf0d9e005c05ac9510f720fd445f401781c2122446280b5002e2822060c8bf03820c3444140b5918a0c3444440ab8a32028c0008043000e02d40ad80ab119e03942fb84351b26314408b80c111560ea42598355075e220c22788ea822f2404482895112e22e22055c1170bee10d437c81570b3a293c055415791d2020445f80c1031a22c41d48217030e10841a0890c822f17dc21a8d9318a2045c45588e90183247c3dc8987018223aa08bc3a90966061a05ac51901460004021800702b602d446780e50d9e038421a88eb12a21ee44c38b8917321c04482864f1afd02d621a80b501ca1b641b88333047609e46d58aa3095232641d587b70ded02d605a80e5917e0204474818d11d502d647686d902160dc46c48333155a02d407288830a92055c1d586f707ca1adc30b81d900e60ae44b9848d001e035447b805902e61304222819d082e18f445582ff08060cc43dd40e5866623b407088e911d623bc5ea868d0f7102d6199837111da020447488eb11de06c451e885f10b633243f883008147039405a80010086001c08586f907f214642728719022e028c46788eb064a05fc64188830162282208bc4e506fa045a0e5ccc3086d03ce2ce843681cb225c00380b50002010c0ad80e5119e23b4475820301e5039628c84e5038203920adc7190085))) (q (ReplayFast.packedGroup 6 0x1e543cd87ad0e721e3449a80d705460a9c68f826d00320a041e78077077a0a140a083828a87149c36b44e780da139a0ebc71b03ad150600088d68a7f1b4c29ec0010e36235a29dc5571775135e2448c2c80431abc01040ef8d6a03ba14dc62305350dd638b84d6802f1ad400b412586ea0492113c5ed044d0b6e1ba82da84b71abc12d45318ae21c7a297c5710a9d14b62b8854c88f315c423c45298ae215b228dc5710ad507460e888ea89d713ac47545198b1223aa28ac54111d5071e0e388ea89e713cc4754511842e0602287c7130a131c6c23e44ff922a23540ac88a289fb0d9c23d860b08e111f60e088d6812b02546a143cb879611f2186c6230bde080c0b8413f928e0c3208cc929128e03b455c8119027e328c506412585b208dc09289d089f303d446644f7852618ec16142db839e14ea122c2db0489072e1b984ed0396308a27ac33304a113be14b807289d311ac6eb85d489cf03e4078436388d6375c1b141cd95b601442fb804913b210d40c081cd06cd112e09e8133032e10de2768108827304dc6cd813883df10dc4b9815083a70d4421683670966112c1b8845d0e1217140f781d289c7012c09d419f85b204ea02ac3bd033e0ffa020c04100aa1d243a1439586de12da040ca4b1b190136026808082a30034147811502a1069e2ab81a6863f0a7c18f432b88ca0caa1b5c32f01fa0dac014438f86a210b42e2415f874e116c232805f0292057c3c98c03058a0e3c146839507260aa4039442388462572072c8bb01ca21fa26ec55b178a160226bc6b708f5132e322833c817702ec49940a38d86028a107c5cb041d040e08188ee8303060447744c58b962e5a049c5cb012511f623e88ee847f08fc47744b7954623ba1f8c3f111dd01462e58050896731ac477436386c623ba258c51511dd12be47088ee895b260447744a9936a23ba251c68711dd0e261c488ee881f103c47744a193d223ba170c5cb05c112462e58dde890f2b9c4774485969e23ba23dca7b11dd11c64f388ee88d7330c477445d982623ba22bcc2b11dd11565c588ee889f2ce4477444b969223ba21fca4711dd090e12188ee847308e44774241848223ba21ec66911dd10e633288ee886f1694477423b847623ba216c5f111dd10a62e589568497172c12542478b96091a204c5cb0cd909362e5824c8807179447743d98bc623ba1e6c5df11dd0dc62f088ee86cf177447743538b4623ba1a8c59d11dd09262e58248869f172c21b434382be0e5a1a0c0bd18750c366698ca314b624a4186432b81a62b12189c6c914410c365c08a9686032b0c4c9834280431b3c01042f5896612dc09e42f188ea0c14342429b909e203c14d42e38fc62aea168cb2912650afe28f89da856f1cbc15b89aa813b0ef41dd809d13b50ae6181817e856f0bf45dc42b5874a0f5c50e410d8912139c25d40ab864a0e12051c10d014602f4055408d99820232159cca3027e046466242af8056025a13cc48b096209e2155c36f01ea0cdc6bb895e825f017c09742a586f6337214cc40917ad09e635182e2823f1bb408f86ea8303167453c41579a1a055c08c8a9681ef124407b84d282c3149c65a40f18052325a04cc351069a0604078402182c200841e58a1b0656289c380809903ba1e1a136c633054e11542db42698d5a1ed44c3869082e320ec33d869702e1089e32c82270bad098e182826284b71b3c5fa425386e603f4466420d864a1b2460d41d78e321c4c0eb41e18176314a0efc39b05560e820ebc47b11c9069e0d38a4283a725cc528407b8dc201ea0e6c425056e09f20d6c30505ea26aa0d0c7b90f7625044a38a19069905fe0d5840482f30a641cc4161879a0e04168870082ab0d0c40586970ca9050e2728c7a81df131c26280ef16f104366868ccc820b367409c4103847230a2080c3b917ed03ce1f383d7123a000447140e789ce058206cc7110e2a15aa06bc20304c902be1e082f107f9011e3898046814f12ac6a74047808e225a040c333022a0e9c58782b90a8e1bf2023c315008e020405388f1119e344406b830d06ce0a7c467837102162ab468880d7016602f40d88155015e08341dd83bd11d206c436481430eca23b206bc1b1174a25341f987370a46145c3de884b179a3292057c1cd06e2085c2fb85c91ac2336c0ef823518aa269419b80af088a0efc53782370d5214dc03984bf062601742dd82be814f020418a804711e20dc468c8d07187a1c3c53a84e5132a040424488cf06ce0fe408580a701ae0c341f940d78a26132c00740a786e234646838c3d0e1e29d427289950912336c38a82b90a260fcc05880dd097a35ac0bd802d0206058c0bf835b0b3609cc18580d881030c5402383710e2a0d9c1fc810b0dbe0ccc1f38d89119a2a8c53a80d70102112c05381d3172621041cd829305560acc33688050aa2065c039856b087e25cc23c85a9012e09b43b187fd11d61604441852711e1035e1b883e714ea0ccc55188cd0e2a13942448cdb0f0236142d48b0f1351011e1b3829f01e6011c46782530e2a22fc1dc80e70d92113c06b81a1035a06c405e80b3021a2404157842d0f4625041c08929128e1ee419e8ca3166e288a073c90f0682241a06bc3b9087203ac0738429120d011e02380f30df21c540eb80d710fe02ec08240d7861a035a082c1d7117e035e040810511e1) (q (ReplayFast.packedGroup 6 0xaec45542718d962fba12bc2991155064e1cd8399041e28cc0c987108033189c00c425585d2091a127c2fb18c1089e0628a8884272d8c03b82059b4e0bdc397405580aa09c20fccbc9115506c634282cd0cf906b62f6865708ea11bc2ab855b0eaa165c5bb8c31044d035e69c881d097e1a7c06b41418c3606b42f5411f8c563062088cd111a6a095c12a81110362113420241118222179c114821f1bba0d441e6824f068e34d41fc870b0e261be408f84d90d7e0df42f38229043e0d441e6864f04ae09541128ab90f361cdc40c87bd109633042028c470e6615f42bc814119661a043768ca30c521b1c6624141880a15f426c8351079a193c26d86810c2e11c4179803702822bfc478800f0082062e10988aa82830acc483411f91e2095c12a8ab90f361cdc39c87bd1982050462384290316239a088c5e70452087c6ee8351079a093c1a383711a6a0fe421c825704aa060c35d837d15721cdc3de817f086a220c24480d1022103fe28f80e38c5614cc55c409d982a28ea020cd0d01c5005617c87c3080a068c66083fd0f3e299457883d48027004c17c8d0919820ff40bf81ff059e0104426879b1a1a21a419e801506520c9c50c851706a901060ff878d0081004e17c8405034633041fe81ff0e9e1cbc3c28013107e0cf439b884b00020ff420281a30df6343404e83d501c7047c36380ff1989004e001801500260d143cd87370f1a212c4fe8d0d0139010615082a300261164020403f8bde03ac01f820501c607e412f82610606043c46d81f90b2a1c6c48386230caa20443cf8ab6885f1acc217442991ce147c4784217842e22aa0d3c623034d108e26d8820881f341c68c440d8a462faa1fdc6df141e1c42041cdc501061d3a111c599044634c21f7c4ab0d6e0d44213837506ce0cbc308884287d70d4427e43e98c160d9a11bc42d046d09d630b862b04ea22aa1e9c51f0dd10cb635783d317c233cc19643df86a210b41b3404d87ce01321d1c3a311550f2e1a4803f040a038a0dfc24106bd03c603681bf032e03c20d0cb37078208940d043578a4e0d5a1ddc3ef06bd0dbe1f4839886af06ac4d04341968a05a216bc55518e10b4e16b82d2866f1b3c1e541798dc20ce40bc43178ae619f2185c48d09120422117c50d0327064c28d40a1836608ba03fc79f0f86028403f8b370786019a16ec4390e210b662d083390d5100860108a3a810b19fc33e8085061109ce19a890a83a3188c0e84023867a348c59183270652008c46e42718776019a12ec3531bc508de1a8836708f612cc305845483a31b142f789c30caa16dc5ee841d0d2e0d020d3c6c30cf2313a0cfc22902b10666216847083171d14168822b018a277c679825c82af0fec648413b88861022096c4df034d03de3138c5f138a14d2025cc0b057d00ce47484ed06de23a407e89d50066012c07b800e809723a41b7813b14c60d3c11d403391d20dbc09d804b166204b40ab89cf006609f40c58d071621062e0ab804b11d2062c0cf81991526123c61185288333055c02589cf06de23a409d8b31025a00cc683827c8277055c47480fd06de0d5c228832e8097055c47480fd06de04ec014804b065e298c11b81990475067e0ab88e901fa0dbc275819f065e298c11b823b03a206660398199069e2c420e8c04b03a204ea0cfc8e909d6055c07e836f005211440e883571399055e47484ed01fa0dbc54184a30d4e0d3c549408186de0202092c30b1b45009601281f502ae04940cf88e70e2e0a94479871b11da35444784125804a09c4092812b18a1067e1b7827301fa13b44e8819e84e723a438d87170f8e23c432388f284cf1c5c4794125804a0dbc133804b07be0d92012c71711e61f1c38d88f10d860cdc139821f046608dc18b812505b200941f5855702ae0dbc5dd885b19b61fc416e43eb82ae0dbc5ec87170e361f1c66d88871212241c4818527103500961b780fd09c6009218bc2d906de0b6c525813684e70dbc18b827300960f7c0928af8866f0dbc19b83df081a012c1f5433786de0cdc07c812b138e0fae35b827c866f049453e42dd91da350447941778a02146a0a3c6a90e22122c28d412586de05dc0a3827304fa04941ad86b70275051e38b814684d700d41974147938e06fc0bb836f01f204cc0588d2d062e09ac18883210d4a055c19780350b8a0b74355814685bb245c4e988b8828f0c5c10f83110666055c32b82dd11a61b3c0a3885709da13cc60f8902828f251c199871b028d0b760ab8657058e20544e18d81115505de19b833505b9055e25883f109620dbc0ab804b04e212a422b41579376103a0a3c91511a60c4c45940c1928e03040ab4091874e109c02f8039028e13dc222864108462a9c538809102ed0f3e36f83a7019230e450783e907d6070c23940ef810611fc0774083810616021c1c21f069213241ec42f386a2170a171cd9f0b01020e041857e84db18c4136429b86d208ec6c84201840202f455a4275862217dc1bb8217057a09d42148454850b138428f80bf15661a4c4f78aba8503138428f80bf0406188c14d82e3156508161028b7284db08240b84263885a0d441e6415981c22b2201fc03f04c500961ef8af71631008e01280230689030607680c08283311c660872f05e60f041fe40ff81fe36da06bc3db073101de1de8c448033080c33d8159064a) (ReplayFast.packedGroup 6 0x65619988be830b1be40164163911e199c016414582c60d0a0a0c66707f504de07a8138810f01cc11e83ba805b00b424b88f30002075c04340f189b61c1a054c2cb0cfd021e043802d11e6000407080a911e21b0c31183d3108a212c4268813130e202c40c80f10b2217a432b8d8114722eec5be8a110cfe156c07ec2d308ea0c22078c8f30152021c4788623005a1b0c1e9884f0ffe212c40587e1108a261c28f80e1092e03c409b80fd0bce12844748ad308362f742ab814509ba1c94041413781c2000408584d912a613742ab84771b8a06d207ec9bd08f903c6276843311e602a404388f1005a000407888d709da26f2078c4ed0c461b0c1e988510f3e147c00085e70942235c101837907d6220c0e2830101e202c41b58b30815323cc044c0010f8e235a043c08711e600b4279850f1add021e479800111ae1f1c479800111ae0de40168497010e13a4476408786f200b4043851f11e61aac1a780a90d7e179c32b88ed15b6225c17d80fd117e08a43a98845109a204c4c3808910320b5c2ad81ad0cfa329c314814081530de424b8ad30d56147c474867508fe155c1ad87e10fd62af442e870701621ffc06f82e2810f14244784065968a0e7c1cb8195015100b6479800111ae1c6c4788c81005a11f2027c185010900b63e388e7005a1b9c2988065009e0de44798623034e26742f38237112e080c0438136846f1b9c298806511e61b0c02786230dd204be428879f01e3225c4aa88be810f02c4180402d810e1b9c29888ed00ca0de447986c308d60d3c61e855101e22eec294885707c2251c0168a1f1105021e373853111d20194027812f046d00b6068802d0981013e2898403005a149c441402d86f203440e28cd7027a12ec4e0802d009e01b40478087061605ac15a8a6c846f0de447986c3046e1ba2097c06506f223cc361862b025e1bb411bc8f3108a261c1ad823711d904be2898527110603440e28cd7065204bc62589c1168205b40d2815114d901961bc88f30d86009417586ab0cae069c03282b30c561d4c422898706b61bfc2a882db04b6240c46783a304e90b6e2078c3c85671b0c37482eb108a261c1ad88e915b623b2032c02506f2144c293840312c6220c06881c519ae343c16d810502122d14024819502d60acc2318064834f195c35586c30c4616442f481a70b62201c4058987109620ac37f83170dd1069e2f485910c46195c35586c3082e100c3748845109a213c2ba8813130e20643ff81a709ba174437f8b7d05ae19f44d684310aee1f3469444038a26149c26083ef81a2220a112c329110504761818225078206a44d88cb080fb06bc03e811c83f314fc0fc43c9988e1cba08fc3250d92047a1d4c3031a121eec49489470792328c66883a887d714ac061830085230a441ee435b8d8614ea12bc4bd184e122c246852f04ae0d14173800e86b3185c15e427b8872003a11bc46b085a060c13d823685f7134c26a848f01e214a213dc3ef07d5008e3dd89290045097655c80ed05fa1cba0e7c35108d60dd41f48454807b0c8c01e41bf8886125412e41378c4606fc425880b026d06fe1bc892b119e0ccc6ad89f708ae090407a81cf04f604f209bc3790d7e179c31180250b66163c34784eb038a04dc09e84e701ea03f421a8897037e0d641ad84030c9e1e6417782fb065228720dfc1c508ae023c0228087056a30cc0078407037d13ae1bc86bf0bce188c2d9869707f21f1c38b802502160c3443d854309d5074610181d084af062c12b40239386008a286c2f91a9202be05780418df60102167c2cf0b7d12a619280e10d92147c41943ff829e0f3c19381150952003a0c7c51f057e212c3f0814510a21e7c3e188450f5a1b2419283b915720b441fe83ff018a063a009c1ff05f20cf43cd87370e721ef4009826489fb0c9436484fd057e147c422885107e61eb43e1879f018a02e451d808d031e2a1444944fd857e21443e183fd011a0ee4449408d8a3e0afc1f9885101721f0c3cf808d147513de43b818d11f90c5618a886a81570c9407087ad0e82181c05544eb91ca21e401288a489c7169c148861484b7307c12d88c28993327c47441cd8bee07345a644b18dba25ca1dfc38f085a08d452883bf12e51186230846509710ace15988aa809b01344554125824a22aa1e7c3cf11550b9e17388aa8123024445541ef83de22aa0a8c1511155077e0ef88aa8957280445544878a2222aa1c4c389115509e613c88aa878f121c455412f825e22aa14fc29f078d057e0af88aa85770aec45543f787ee22aa11ac235115512a63f688aa88e711cc45544a3953222aa23dcc031155045608a88aa88e32d744554467963a22aa154c2a911550f761ee88aa86330a7c18c44599ac622aa228c29f186d113614f88a888732c2c45544298f2622aa1eac46711550ed659a88aa87630a7c57543af961a22aa1d6ca671155017602e88aa80b7016c45542ad855a22aa149c29311550a4614888aa874f0a7c325437d8c7622aa02fc05f11550a3e14788aa86ab0ebc4554311862222aa10ec29f0439019614f806486370a7c18d42c3858622aa160c2c11155018e03188aa868b190445542bd857a22aa162c2c51155085610a88aa8437086c4554329875a22aa193c3a711550bce14f83b4859b0a7c1d842bb8b4e1c9a159c3ad16650a3614688aa8533)))) (q (q (ReplayFast.packedGroup 6 0x254a057c4f508a2210203ac173110501b622984491331019629b888280430c8c010894c80c30c4420a403b89ee238a017c4970629009e49480c0802b07fc31582ff0a3e1bcc37888510f761e3c00a82cf07f9004e4f6807501fe033c19d8333005a065468887170216009c0178065005a00bc688801106421a9417f802903fe256c3ca879b12821ce4009803b04ca179c0308ddc802700b43858d1108961aec35c813501be065c08484cd06ce067c2f68013119500be024837b089500a617f889311462264315851f024e1bcc07181b3034621440fd87c30f3e2cdc076893c804f06540858075005a1c5c68880cf01fe037419d833906661a8419087110c9e0ec4013804500b200a418c809708da019417f80af005e228c44c862b0a3e3124379402f8642256c3cd88190d061a042f385ed0c2e113c017406591c622f40d38894805301b4067837b1aee10dc51640278d42033c07f802d01ba1c44327819500ea1c5c68883330642009c01480650d7e0dec05788e303722252057caf3067a1cdc42587bd0f36206417f818501ce224c05788a281cf0cc42f788c70a1a2452032c02d0e2e033c2f386b9027a00ec024889715e6039c4ad4029804e043435080cf01fe00b406e87110216065403a833b066600bc35c842d005210241a780711b060422017c02f084a0e9c032402f8d4a17142e0802f02310186352802b15f5009e086833900ea1a8406780ff005a037438883b102161c5c0ca833b06660c8435286b70d7613b46eb802700c2019408cc29f02e60e2c0b540658d4a1704212811680c3033c030803b00922bcc44b845d067a37743cd873904c2099411482f91179018609980df02122d14038816b06361024289837108ba087c13e81f5067a1e544a08159119606f4463402781fe033c19986a70d4201840138445026621240b38064821b1a8406780ff005a03743888195021601d438b8d1106720ccc19086a50882110c305814105ba14b4039831b049a05240cd816b01be009c01780310b8e046435b827702190466695837b021b2bcc2488897067a235c3ca80131282067c465410b832a01d401687171a22033c07f80dd0d4e1a8419084f111ee11e46258565097a0c7c2c5896d00620bd409a837b06322bcc04b833d0f36206408583fb05ba193c248833111ad042e35086a50e16065c277861481cf1e6c39c844d04c903765078387071a35c203ac0dd032a01d206ec0cf025e086c35384f101b901d6193805f019e2f4407f816907260ccc073812f043607d40b9850700ea042c296815f11ad042e688802c80eb00044798d1100e601d402f810d019e05cc0b485070a260044190810b0a5a111c23d82ef0232225c08e830d1195047608e89551baa1e6c1e187390e5e263c567411981c2231c48a889f0232068419e81a30e6e212c6518cd51355039e097802b043607d4193805f019e03fc0b981690a0e0e4c5e8810d06661a9403780e7088a145423d815f048a0b7c01683fb02ee13b409e86b9079a225c46b81630ade231a0b1c1ad117d039e19380cf00be2f4407f817302d20ce419d812f1a7200b4220806f0726141c35086a50cce05040b1861502ee1bd4073852c82c701bc28c8140825f033c02f832701fe05a41c982c302e6141c2328445075a23c40b180cf00be0c9c07f816907260b0c0b98bd1021a0ccc30b8513025e1bca0b1c05f064e03fc067816907260b0c0b9850708ca11141be88ec821b12ac10a829881ff223c08681b503020714199819502c6071c06786a7030e22f447188df01fe070446c40ff841203fa0c3c1950302058c0e3819d06420bfc0e18bad0412061c48a41c385fe033c3538321175a082447c81c189e225b20c0c333032a04340248163019e08640a283a700a206020a2c061115904360ca81c50666058c0e1888f038e033c08688bd11c622540168a0f034e0a340a281c103730c3446f41a783fe0c3407188df0a26147c6e388d88087010c4ad410d805a06e40e381c302c6223c0ce8321141e04340a2828d05ca0bfc1fd840502ee14043dd84ed088a24a447b81a6821b04340e38163111e0674067832103820bfc20287bb125208dc21381a7834e256c31588a2846f0bfc20287bb12520c84352881d0996069a0e0c32700be0a3410d83ff05860d14222410d8386223c0ce83210382283c0c2828d028a0ffc0e08163019e1114030810c835b17bc353832101f608a42c8842f0ef5043644781b90386283c1908333033a06141468145064e1a840d680d9021a225c08c8203150e0cf208cc8c7122a23e41818119132d06b616f843d053207d419e879b0e6e24d43de84050606228c6a3889e830b0bfc20287bb12522bcc19e4163832a061444782970d421a940b18615035a08e4256831f036b0c9c02f81d6835b065444782970d421a940b186150886070c0e381b9038a0674067802d141e0fec0a2851b021a235c30b8321034e0df444b88f1060606b20d3c2ff080a1eec494895b1146049c44c41958e2600b20c2c18511e61c4c4478297038606144798a0f028a033c0e381b90886058c1fd851b021a1a8435286150c2e07140ce8339066606540d3831f064e017c0eb8249036a0bb446f889505de33820ebc21507ed06d612482ed05de06b448a8ce1114506b64d0851f11f20c3444c41a780a20df4124831905d9) (q (ReplayFast.packedGroup 6 0x23cc0e583f90016233c00984f1054a007c007846b05c2003200fc0cb026d004e44188e7018623c436484c8801b00e41fc8003008e001c479809100d6002c1d981cb0b4208cc0f3800d0d3e1b0436d86dd124e11a41ee801309e2294423085c68027220c0d588e7018613244f288a2801b079c11983f9008e001c4798039012201ac001800b119e0dcc44181ab04e6004c1db835d001a13c409c80b104f2279412c88a2801b0dcc1ae81e70466168400680db169a1adc09c4013808e001c048837304660904249823d03ce0cd42d0803907f2000c479806b00160ecc0e5888306c203e40438013028e12c432784c508120074148808b0579007617f801f106220a43e1894705720584451401383e2076409d871080170dcc0e586df06660f9c27a88cd09f2002c00785a105b207b452b80ad0741002e1b98013004e01bc27a81cb086a002c00e824705e60f7c1d88836804f233407c84f909ea0f9c19986df095e01cc17082e90742056c402401d80160dcc46684f507ce0ccc36f81cb00de011402d8247085a0d44235899d08e21e040948479015a077c04b401386e613e41f383330dbe072c2fb823f12be29d40c9800f05e61162001c06b012200e4023800711e600d4009800306e6094c1f388cd09f200740138525054a257c53a8835024604ac0078219028a016401880af01ba05aa018c14f015a26242224027808e001c4798039012201ac01a8003003a0dcc27c801304a20f9c129802709e200c41a881bf0f0202b405740318dbe0b841d0814f045e076412a8710804f011c00388f30072024403580350006007417f8373119a03e40098251043e0f9c12986df01c211ac24982e10742053c06c864f003e209c418882910261e7c4a385d30d2e1a3c4ad8a211145007e1d5867e803b012c278804c800700d40488047000e23cc1fc800309e20344292801f079e045400e800e803f011c00388f3012201ac01a80130006007c27885250072009c3be80311196228c0ff80fa806322fc0218896804f024400184f10a4a24a44a380270c561bac349895b112d009e048800309e2149401c88cb15e2228a00fc4f10a4a1b7c1a8801f03a5000e01a803900d60244023800711e6239c018804b002a228c00180270f4500564738047000e005404c88ca8097004c36f8327079e0454071800f111e086c02f80cf17a205a40b98073029e01140a2852c8063024401a8047000e23cc01c804b079e04540188051001d012e03588e7117e0c8c05a403580d602444678325006a0014189884510a225043cf895b00960234473800315b62b4c0c788be8007000c449408d809600d44678325000a0c4c428879f12b60244278852514ba224a025c035119e0c94002831310a21e7c4ad8091017200d44678325000a0c4c428879f12b6225c002806b11ce147c0238007012223cc0e58ad3119e1b24019847f193e12a402580b10b1e105c155888113b100d601c88f1119e00d40558047000e23cc048806b11ce0afc42887c30a3e22fc0e58ad311d211fc254804b0b1e105c062889700ee0232062c21713b102ae467806b0122011c00388f301ce211442887c30f3e1eb4364832500d602ac06240e789e2149406888cf0d921bac4ed86170a26100c4b189c10242312c0d28b4113f629440c583bf0576138c333824b111e0dcc273813d02a603a404340c58172024201ac06b012216ac07a8005006a239c05cc4f10a4a225a01ac51f01de0fcc04e81dd018a02e4390403186f6085c56d838906a2040c2428031006a073407340f58772011c00388f306062d643dc87bb0f7e25044948819020206a410f811104c6193c33f86171a361152021c32305fe2bc45b280430e6e0f043de884b008103be19180e10212291415f40ab82ea2d8c1098bcb067e0cf43a789df03ee1e1404d809f070a02ac14440b580061e8c4a089290f7202d45b180a1966e0f2204cc00310aa2bc2048c86b008f00e4478806b000223cc1d4804680d70004029cd1111e500e6000898c8053220c000811517b203d4007805f002623cc503814d094620dc1f38045050e116c154845f0071007e62b8434803b086c048400391ce000c3dd8027000b000444e88f28007239c191891f07720f041e18003125202d45b1872e80070004479871305fe239c20283c106460f0c5b1872f016a1cdc42580410f361e343ce87e30f2a20a463287330e9e1d240858883119e000401780130006001410381ff04121ca4014891504561364292400586460f041e18b630e5e02d43cd878d0f3a1f8c17f8c65080a1ccc3a7874902161e144fe8005018a014c00f84a7094a15f424082310c3a00743028680800b1d3c3c289fd021a01ac21d828a80070f041e1872f0eb61f2419182ff18ca0edc47986df0ff61fa440a80e1031a000c00281fb021a09fc0f1828303ca0e840ac80990322130c26d8741045e127c0508bcf0e2203bc32782c7083d043615182a10c5a01aa05ac0b501da357c19e410b8646038428e8b870af6187434086050c06180400e87890f161d0439b831c81eb0c9c07a81d507c60f944478472814313ec368839d0e5a1474050410987720d3207fc3271105020615c813f0f7501461bd85f7042e01440248459024a0202073cd8d111e0d0200dc01b0fa1038e146836e81bb110c2964019860617bc00c40c188ee) (ReplayFast.packedGroup 6 0x22fc00583330c9a006425b400591da082446b8627000a23c2004c50f00110066066804a8013235c023800911e1005629386f2801321ac47680090bd2235c00880530c46005429386f310a2212c3cf87e1003211dc3e78033117d005600a801985d6239a00ac37b002a006401488ce802b188c64688510f3e03b43e18b6315720bf4050400991da014c00888d70046002443586230a4e1bcc425880b10a21f0c5ea884f0ffe1dcc3cf8357060e0bdc17781ab02e207f410581f5092e00541a3803307e2164402a80670ab216c40be858308922d1c05b841c802b01fc45f400990d623b446b80530c4605c40fe820b0022008c24b8009068e0dcc00c80148013004446b88ed00a6008c311817103fa082c24b8009002b0054467400987de23b4311801101ce23b417584f106f616440048d6d0912044c02481048047188c473851f191a2144425884d0f3e1dcc3f0880b103228d401181ab01860fac24c89bf0416015c3a580ed05f9008e4738023004e233a014c8bf006611fc2548591047d009e3118c8d109a206451a88510f3e1f0c0b880ed00ee0bf4102401981fe011445f864d06660064005808f096d008e31188e7191a213440c8a3510a21e7c3e1817101da0c5407f80450046193419980190016023c1ca402385fa028445f4011931a004200cc64d00310046008804711ad006603c839a8023004444b401581c20c94364892b108a21443d687c30f3e05d45b1833f018e027c04d8bfe8023235c00a80fb11da014c0088347040621dc24b85ef0606008c0148627003203643de882b19822d64202802703461ac2011c3030bde080c011817e80530c0c47685ef06e613c410183ef005213fc3cd87370e721ef46218264805303cc07f83af0051004646589550e6e1ef43cd8819126a080c43b84f1188e330408585ef06060ae42b78bb9166e1ccc1db80dd080a0fbc0688825008a06743318027023a03fc0678063002209ea00ac897007600540ce88ed11ae03ec4658a8712a9005644b80150077235c473805311da0384101830d00760dcc2f7830300ba233c27f87950f361cdc3da8739126a1ef412f8b5916c62f2c03b821f076e1d3c1b285af01be12742a980f080bb17bc1b9820301c203cc199800b01d20d7c48380df043e136c658877b0efa1ed449489c3044e1c1c19e8b23107e154c30c401580a6239c46b88ed002a228c417889301c6147c3798323108a21444a087c30f3e06a45b18b37188e2ae409880ed15290056476805311ce235c08580f9010e0114476808701c60c3418188cb06460054632805c81c723b4451882f112632341e083c310a21f0c3cf8b6304b9017606780ff061a080c18188cb00ba2ae40358737001e1ef40088cc10239021e46780dd077a13f202ec3b701ba038c043805c82170c341818dd5119504262308c2e8207001c4354101840617bc31183ea81f70c3447640f9892e0c3401d40e7808a033a062cddd112d023e07f80450666193402580e70a35017607f80c50736017c4f6405b81fe017402d80c5011e04f409984ed1689016e02e8075018a01e4035852d07aa016c07c4099811a089420a842900de0e5c14782ad018a021e04c8087001d03e6147800e81ef0c441b4841481eb020c04b800e81ab01bc06a40cf8672033a031c08100c601d2077c09100e503a6326836081cf03fc037839a81c7232c1db80dd078a011423340dd8422235202dc05b08ca116c15782c481b70d9c30583748013002408d40d98e6e202c59140d581720ab41cb40d3885a0fa40cc40d180ca2702025c64d0096083c1cc404f8cae21144268813130e20641168bbb009e2df2067c0ff051e004c03c839e819b08bc1cd404b808a19340254039930e1ed407080eb0aae137c01c84c70c9e1d5a065c48908c2135a01cc7b5128203ac2ab801700720562064c4df0aae03ac134875f03c10146269819700a103160b48882817305bc44140b582da220a057c355110502b60dd888280bb017444140ab82ca220a02fc05f110502660678882812f035444140918392220a046c1c51105022e1d28882810f03244414083819a220a031c063110502062a3888280f3053c441406f8292220a036c15d110501ae0a5888280b31be437240518df214a2026c6f90cdd012e38888f2808b1b7c479404389ba020a020c28103a100e61a58382806b148c03640318bd203da016c33903dd00ae21681ce804f17bc127401f8d56088a00ec6e30a71004e19c8150801b0094187400b84a600b2003c7170059001655c87370f7a2cdc425879b0f1a0c8c02382ff123e0a9c5d683c300f201040db40038072024403580031106001c00285f706f614944ce84d911ce148406188bf05a223c2002c003110601ac0028081112d001e0358003110606ac01c8091008e001c47983f906e6072c00588cf002613c4152899d0bce0034090842701a61594281852f04ae207c19582ff003a076c327802b1a5603641db8026801b0244023800706e600e4035800311e6072c1fc800b119e004c27882a51106007c007800d066a0d7c1db803104fe23c419286c915aa259c1c04031807201ac0018047000e02441b988f303960fe400588cf002613c4152801f001e0cd4006835f076e168444181ab03e6062c17f802788021eec4a3816111e1003601c806b0006011c003809106e6))) (q (q (ReplayFast.packedGroup 6 0xe0018000805700ac000405d8436000202dc2170001015e243800080ab0b9c000405383160002028c1990001013e0fc80008097098c000404986c60002023c3510001011621f8000808711540004041885a000201fc38f000100f603d800080732b740004035814e0002014c2350001009e08b8000804b07ac000402386fa0002010c5c50001006610c800080270d14000400b88420002004c427000100162fb80018096239c00285410e3600142a0800710d623b400280190002080c005802700d223c2000c009000a0384000800b004e23b400986570bd200a447886c30a4e287c24d81570c462114426884f059215d44c388190ffe13740424013800a15040098896803322fc01180050016009c50f88510f3e02ec00281030a81002e00285410e36002a009c36d00a9002e47888ed061a009c00286c311da004c1fc800900160db40708623004a1ba4422884d109e204c4c388190ffe00642c885e90cae15d45be8a110cfe137407e401991da188c01380050d861ba442787ff109a2064425880b108a261c0818009044a0fe4010803509ba006401e846f0072225c5dc831103ea0fc201ec0270012161c0d88685035e0c2200cc019112d00e6013803511da188c00286c30dd2213c3ff8845130e1f4c01c8042804b0094002865711da17a4361803d1776215c4a38c90804b23b400986230012009c00580e106da001401080250ca600f46ba8857128e225c4958015119d00f6002802711da188c3618573183900960818025002500d626c84a10d7d009601385170a462a5c476802501660bf401a402591da188c01283ed125500e62ab84a11a3223a201ac02700160db401088ed0c4605c2012c8cf0536225a010c0050bce03140c1800d0476014a00cc027001200142aa826f0b020edc0ce80f6802b0da411283d70049004e47888bf002a0fe4009800511da17a431185910d8600240278c908027040c0048045002a001447686230026233c495884510a225043d689870f3e0082009c009044a004c056809107b601cc146839700da01ac44b83c70031004e0818009006a02c404b8083007e004c01c889b078e003a01cc009044a13940a1817b0196003c05c828f00de10a41604013801208940138005002e0edc02384150d721aec007803900260a3c3ca82b1007900fe05888ed0c4600143618009044a144c0408065096a02ac37488510f3e2ad40fa84a10d7e104c14c8293088900d647686230206009c00286c30012089402d85130dd22114250803911d2128468c8377112d00660eb800e802b23c408180450206009c00286c300120894476820d119e005407280f500a2230c26f85570032144c02d80ad012210a403983db051a0e5c036806b01ae0a6200cc8ed0bde188c1018027000a1b0c025804905aa1ba405980bd006a212c20e880b17b90056013800511da188c2f7801905e2080c361832307a2005428b852300ae2adc058805111da1b141008027002a148c00286c306460f4407080410f461df45a8832d069200fa02bc0050d86015a02dc009016a01d4035805f02f6003c00984be808b012c013800511da230447e800b0d5e1b0c31182030bde0c8c00c83d105e2005428b852300ae01041008ab70d8a1e8c3be8857008a2d441968221021e1dd202bc027000a23b43ca879b130e24d46a28bb90fa5005600286c306460f4447685ef0406188c35780490dd2005405980bd10961e8c3be880b16a20cb45ee83ca80ab08ec4dd800d0306014e1b883d906a60132028c4e50912343c25e8513082e0b52025c0050002235c38d88f1004e23b4025828111da012c080886b000a125c00088d7011a0de4476804b0012080c013851f0dce02744678099076a0f6c02d80b10091012e24b800b004d012600286c311da188c374885110961e7c0aa4047844a03542144045800a23b4496872504e22ecc1828be080271a7c2458012807b002425c810902f60b0a01dcc4b04d631ea019c3e100630144267400b801600bc47380e111da188c00286c310d60f4c27080bf108a2144425884d050a30342ed89870e7a202c40c85ad08321204241809500fa328415b80a90e0100be28788f0804b36244fb80f7031203ba00dc073051a0e5a005c897000a008c00088d706f2002c47388ed0c460014361851f07a62114425884f130e1f843ff801b01820e4200dc00906220014112842312a60e42005c02311da188c002800111ae002436185910bd2006c005804f1461006e47685e90b22188c46b80250012001436183d3009e22fa004c02311da0c34476800500461b0c1048d690036000446b8897117e0a6c00440298a7a0012013c0890009008e00280010e75006e002803d11d9006631185ef040620c4414879f002a148c0204015928e270c5344011815a03ba005c899004a2302004c11f119d001613388d7008e21ac00280090022014c47681950c4e002c47382eb1b0223c4405884b0029002e00488ed00a6001417f82090356030c4f140058a1e235c004801100a623b4023800510d6082417f862705d617a46c0803111e2204440586511ad20fd43c7882b0d8e0a9c00d8684800b002400582cd0022001446b88e7005e0dec47688bf0666193425b85e904da23c2005c01100a6002400288e711da235c01782090016233c1bf811f047e232a005c37b008a) (ReplayFast.packedGroup 4 0x104004804706f21afc0248dd706ea00ac2208001003210aa009c01311e2340c43540138012239a007c091015a0f6c00d40098012001c001400b9aaa02bc027400980061c6c001800b001221aa005c041008e0db40c186bf04ce00ac1b3837500be110c3058001006a00dc19780388013000c13380030026007430b802311e21b0c375884510a21e7c0058009119d002e0208047066e299444940098082000c023800b0c160d9c0c18411081605e4307832106762e7c00781f500120082005c0410006008c02383a7053e002c0a1803f086a12ca011c041008e0ddc0c180db0d7d00760098041008e010c0288037003a087425981e703d2060c21a804b0d76122462b803d0c22016402685050a1627040388c8509a100760218051006e07d402080030f8e011c1bb80451a32060c35f81131a720d9c1ba84430c2200e4190833b173e233c4658c11120d004e00180530026008c0168d37003900b602988f1119e185c02a88be803b015c02383a3005a003c00e844480af002402e803e80ab0104023892b066e2112029c04100061f1c023804300aa015c02881f500a612cc69c8113030610d435d806318ae00f446788f100d202740418cbc80c7029419d8c4b119e144c04e88f08007000c46b405f808e0dc41b382430c220132000c0d30001)) (q (ReplayFast.packedGroup 3 0xf5c049400d929a33546518b4b0fb10016112836d000a0054188805b155a00344678029053a0d64495400b987a12242728d19006200cc285803b004900260008009069e004445f83f910d623a42ab80eb09be09a43ca884501461cea004c001069e004445f8009000221ac06488e8801300041a78011117e002c47886c30002089432b886b11d2005c0758c11183e0edc467885f0f56067c44b8009001d004624484e50066285a004c05b0022002403683f6801f0ddc03040098116003a000c0030e3600040208009008e000c1b686bf0026375c1b383750882182c01340138026000a000c0030002004e00987c68003) (ReplayFast.packedGroup 2 0x6099c00387c7000221ac473871b052900060008005069e00241b6800b11d2155c01780010cae03846ba89f9020d0016000834f00120db4005871b11e21b0c32b886b11d204b460f822510be215c42d879f128e1fc42068005112e124c00f800d119e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h56 h58 h64 h90 h100 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z878 26),(R (R Z1630 u30 30) u64 64),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z342 7),Z3965,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1025,(R u57 Z2070 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z535,Z4140,Z535,Z535⟩,Z1199,(R u101 Z2304 101),(R Z3233 u64 64)⟩,⟨(R u7 Z722 7),(R Z1469 u30 30),(R Z2458 u64 64),Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,Z1755,Z2762⟩,⟨⟨(R u1 Z398 1),Z3994,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1097 u30 30),(R Z2140 u58 58),(R u121 Z2941 121)⟩,⟨Z575,Z1235,Z2342,Z3317⟩,⟨Z764,Z1499,(R u121 Z2523 121),Z3572⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3868,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z958,(R u101 Z1892 101),Z2798⟩,⟨⟨(R u26 Z457 26),Z4041,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1126,(R Z2169 u122 122),Z3105⟩,⟨Z615,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2370,Z3351⟩,⟨Z791,Z1558,(R Z2588 u122 122),Z3618⟩⟩,⟨⟨⟨Z291,Z3939,Z291,Z291⟩,(R Z994 u28 28),(R u101 Z1937 101),Z2824⟩,⟨⟨Z494,Z4074,Z494,Z494⟩,(R u71 Z1167 71),Z2236,(R u121 Z3149 121)⟩,⟨Z685,(R Z1390 u123 123),(R Z2404 u39 39),Z3433⟩,⟨(R u1 Z821 1),Z1585,(R Z2644 u123 123),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z882 26),Z1638,Z2722⟩,⟨⟨(R u71 Z362 71),Z3973,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1046 u5 5),(R u121 Z2093 121),(R u57 Z2920 57)⟩,⟨⟨(R Z545 u67 67),Z4146,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1203,(R u101 Z2313 101),(R u128 Z3239 128)⟩,⟨(R u71 Z736 71),Z1477,(R u128 Z2464 128),Z3527⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R (R Z1759 u97 97) u100 100),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z427 65),Z4002,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1103,Z2144,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z579,(R u57 (R u26 Z1245 26) 57),Z2346,Z3322⟩,⟨Z772,Z1535,(R Z2537 u97 97),Z3578⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,(R Z967 u67 67),(R u37 Z1906 37),(R Z2802 u120 120)⟩,⟨⟨Z467,Z4045,Z467,Z467⟩,(R u7 Z1135 7),Z2195,(R u57 Z3112 57)⟩,⟨Z628,Z1358,Z2374,Z3373⟩,⟨Z798,Z1563,(R Z2593 u122 122),Z3635⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3945,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1001,(R u101 Z1941 101),Z2850⟩,⟨⟨Z500,(R (R Z4106 u36 36) u100 100),Z500,Z500⟩,(R u71 Z1174 71),(R u124 Z2255 124),(R (R Z3179 u58 58) u64 64)⟩,⟨Z699,Z1425,Z2427,Z3445⟩,⟨(R u65 Z845 65),Z1594,(R u56 Z2648 56),Z3718⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,Z894,(R u128 Z1645 128),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z367 71),Z3980,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1056,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z550,Z4152,Z550,Z550⟩,Z1219,Z2325,(R Z3263 u123 123)⟩,⟨(R u71 Z745 71),Z1489,(R u57 Z2490 57),Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2771⟩,⟨⟨Z440,Z4010,Z440,Z440⟩,Z1109,Z2152,(R u57 Z3013 57)⟩,⟨Z591,(R u57 Z1254 57),Z2354,Z3327⟩,⟨Z777,(R Z1548 u90 90),(R Z2562 u58 58),Z3593⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3879,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z971,(R u37 Z1910 37),(R u56 Z2807 56)⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,(R u7 Z1145 7),(R Z2219 u123 123),Z3129⟩,⟨(R Z647 u69 69),(R Z1365 u28 28),Z2382,Z3385⟩,⟨Z802,Z1571,Z2615,Z3661⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3953,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1012,Z2026,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R Z515 u3 3),(R (R Z4112 u36 36) u100 100),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1184,(R u124 Z2265 124),(R (R Z3183 u30 30) u58 58)⟩,⟨Z703,(R u124 Z1429 124),Z2435,Z3456⟩,⟨(R u65 Z853 65),Z1601,(R u124 Z2675 124),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1729,(R u56 Z2754 56)⟩,⟨⟨(R u1 Z389 1),Z3990,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1067,Z2124,(R u57 Z2928 57)⟩,⟨⟨(R Z569 u28 28),Z4160,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1230 u120 120),Z2335,(R u128 (R u124 Z3302 124) 128)⟩,⟨(R u71 Z751 71),Z1495,(R u57 Z2503 57),Z3566⟩⟩,⟨⟨⟨Z87,Z3841,Z87,Z87⟩,Z950,(R u37 Z1875 37),Z2784⟩,⟨⟨(R u26 Z450 26),Z4016,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1121,(R Z2164 u122 122),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z596,(R u121 Z1279 121),Z2365,Z3335⟩,⟨Z785,Z1554,Z2570,Z3614⟩⟩,⟨⟨⟨Z284,Z3883,Z284,Z284⟩,Z982,(R u37 Z1915 37),(R u56 Z2813 56)⟩,⟨⟨(R Z490 u90 90),Z4070,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1151,Z2223,(R u121 Z3138 121)⟩,⟨(R Z678 u30 30),Z1379,Z2389,Z3424⟩,⟨Z810,Z1581,Z2630,Z3670⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3959,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1020,(R (R (R Z2058 u100 100) u103 103) u120 120),(R u56 Z2869 56)⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,Z1193,(R u37 Z2285 37),Z3211⟩,⟨(R u7 Z713 7),(R u124 Z1439 124),Z2448,Z3501⟩,⟨Z868,Z1606,(R (R Z2696 u100 100) u120 120),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z879 26),(R (R Z1631 u28 28) u64 64),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z343 7),(R (R Z3968 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1030,(R u57 Z2074 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,(R u56 Z1200 56),(R u101 Z2307 101),(R Z3234 u64 64)⟩,⟨(R u7 Z723 7),(R Z1470 u30 30),(R Z2459 u64 64),Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,Z1756,(R u56 Z2764 56)⟩,⟨⟨(R u65 Z415 65),Z3997,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1098 u30 30),(R Z2141 u58 58),(R u121 Z2942 121)⟩,⟨Z576,(R u57 (R u26 Z1239 26) 57),Z2343,Z3318⟩,⟨Z768,Z1528,(R u121 Z2525 121),Z3574⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3870,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z961,(R u101 Z1901 101),Z2799⟩,⟨⟨(R u26 Z459 26),Z4042,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1127,Z2170,(R u57 Z3106 57)⟩,⟨(R Z621 u5 5),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2371,Z3352⟩,⟨Z795,Z1559,(R Z2589 u122 122),Z3619⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,(R Z995 u28 28),(R u101 Z1938 101),(R Z2832 u39 39)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R u71 Z1169 71),Z2250,(R u121 Z3150 121)⟩,⟨Z694,(R Z1391 u123 123),Z2409,Z3434⟩,⟨(R u1 Z823 1),Z1590,(R Z2645 u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z884 26),(R u128 Z1639 128),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z363 71),Z3974,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1049 u5 5),(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1209,(R u101 Z2316 101),(R u128 Z3245 128)⟩,⟨(R u71 Z739 71),Z1479,(R u128 Z2471 128),Z3530⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,Z928,(R (R Z1760 u97 97) u100 100),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z428 65),(R (R Z4005 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1104,Z2145,(R u57 Z3010 57)⟩,⟨Z581,(R u57 Z1248 57),Z2348,Z3323⟩,⟨Z774,Z1536,Z2541,Z3579⟩⟩,⟨⟨⟨Z184,Z3876,Z184,Z184⟩,(R Z968 u67 67),(R u37 Z1907 37),(R Z2803 u120 120)⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,(R u7 Z1137 7),Z2205,(R u57 Z3116 57)⟩,⟨Z631,Z1359,Z2375,Z3375⟩,⟨Z799,Z1566,Z2594,Z3641⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z3948 u36 36) u100 100),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1003,Z1957,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z503,(R (R Z4107 u36 36) u100 100),Z503,Z503⟩,(R u71 Z1175 71),Z2256,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z700,Z1426,(R Z2430 u103 103),Z3446⟩,⟨(R u65 Z847 65),Z1595,Z2651,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,(R u128 Z1650 128),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z3982,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1058,(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z551,Z4153,Z551,Z551⟩,Z1220,Z2329,(R u128 (R u124 Z3291 124) 128)⟩,⟨(R u71 Z746 71),Z1490,(R u57 Z2493 57),Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2772⟩,⟨⟨(R u26 Z443 26),Z4011,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1110,Z2154,(R u57 Z3014 57)⟩,⟨Z593,(R u121 Z1274 121),Z2356,Z3328⟩,⟨Z778,(R Z1549 u90 90),(R Z2563 u58 58),Z3596⟩⟩,⟨⟨⟨Z266,Z3880,Z266,Z266⟩,Z973,(R u37 Z1911 37),(R u56 Z2808 56)⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,(R u7 Z1146 7),(R Z2220 u123 123),(R u121 Z3132 121)⟩,⟨(R Z651 u69 69),Z1372,Z2383,Z3386⟩,⟨Z807,Z1572,Z2616,Z3663⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3954,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1017,(R u56 Z2027 56),(R u56 Z2860 56)⟩,⟨⟨(R Z519 u3 3),(R (R Z4113 u36 36) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1187,(R u124 Z2268 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z704,(R u124 Z1430 124),Z2437,Z3458⟩,⟨Z859,Z1602,Z2677,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3791,(R u1 Z40 1),(R u1 Z40 1)⟩,Z909,Z1732,(R u56 Z2755 56)⟩,⟨⟨(R u1 Z392 1),Z3991,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1072 u69 69),Z2132,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z571 u28 28),Z4161,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1232 u120 120),Z2339,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z754,Z1496,(R Z2511 u33 33),Z3568⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,Z952,(R u37 Z1876 37),Z2786⟩,⟨⟨(R u26 Z452 26),Z4034,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1123,(R Z2166 u122 122),(R u128 (R u124 Z3097 124) 128)⟩,⟨Z597,(R u121 Z1280 121),Z2366,Z3337⟩,⟨Z787,Z1555,Z2573,Z3615⟩⟩,⟨⟨⟨Z285,Z3884,Z285,Z285⟩,Z986,(R u101 Z1933 101),(R u56 Z2815 56)⟩,⟨⟨(R Z491 u90 90),Z4071,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1161 71),Z2224,(R u121 Z3142 121)⟩,⟨Z679,Z1381,Z2392,Z3425⟩,⟨Z811,Z1582,Z2639,Z3689⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3960,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1021,(R (R (R Z2062 u100 100) u103 103) u120 120),(R u56 Z2875 56)⟩,⟨⟨Z526,Z4135,Z526,Z526⟩,(R u56 Z1195 56),(R u37 Z2290 37),Z3225⟩,⟨(R u7 Z714 7),(R u124 Z1440 124),Z2450,Z3508⟩,⟨(R u26 Z869 26),Z1614,Z2700,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3769,(R u1 Z15 1),(R u1 Z15 1)⟩,Z880,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z344 7),Z3971,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1032,(R u57 Z2076 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z540 u67 67),Z4142,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u56 Z1201 56),(R u101 Z2310 101),(R Z3235 u64 64)⟩,⟨(R u7 Z725 7),(R Z1472 u30 30),(R Z2460 u64 64),Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,Z1757,(R u56 Z2765 56)⟩,⟨⟨(R u65 Z421 65),Z3998,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1100 u30 30),(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨Z577,(R u57 (R u26 Z1242 26) 57),Z2344,Z3319⟩,⟨Z770,Z1529,(R u121 Z2529 121),Z3575⟩⟩,⟨⟨⟨Z178,Z3873,Z178,Z178⟩,(R Z964 u67 67),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2800 u120 120)⟩,⟨⟨(R u26 Z460 26),Z4043,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1128,Z2191,(R u57 Z3110 57)⟩,⟨(R Z625 u5 5),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2372,Z3353⟩,⟨Z796,Z1560,(R Z2591 u122 122),Z3620⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3941,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z996 u28 28),(R u101 Z1939 101),Z2843⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,(R u71 Z1171 71),(R u124 Z2252 124),Z3155⟩,⟨Z696,(R Z1392 u123 123),Z2415,Z3439⟩,⟨(R u1 Z830 1),Z1591,(R Z2646 u123 123),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,Z887,(R u128 Z1641 128),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z365 71),Z3975,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,Z1210,(R u101 Z2317 101),(R u128 Z3246 128)⟩,⟨(R u71 Z740 71),Z1485,Z2483,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R (R Z1761 u97 97) u100 100),(R u56 Z2769 56)⟩,⟨⟨(R u65 Z431 65),Z4008,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1105,Z2147,(R u57 Z3011 57)⟩,⟨Z583,(R u57 Z1250 57),Z2349,Z3324⟩,⟨Z775,Z1540,Z2557,Z3589⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3877,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R Z969 u67 67),(R u37 Z1908 37),(R Z2805 u120 120)⟩,⟨⟨Z473,Z4049,Z473,Z473⟩,(R u7 Z1139 7),Z2214,(R u57 Z3117 57)⟩,⟨Z632,(R Z1363 u28 28),Z2376,Z3382⟩,⟨Z800,Z1568,Z2607,Z3645⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3951,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1004,Z2011,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z509,(R (R Z4108 u36 36) u100 100),Z509,Z509⟩,Z1177,(R u124 Z2259 124),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z701,(R u124 Z1427 124),(R Z2432 u103 103),Z3449⟩,⟨(R u65 Z849 65),Z1597,(R u56 Z2654 56),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,Z1653,Z2748⟩,⟨⟨(R u71 Z370 71),Z3984,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1060,(R Z2112 u97 97),(R u57 Z2926 57)⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,Z1222,Z2330,(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u71 Z748 71),Z1493,(R u57 Z2497 57),Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2773⟩,⟨⟨Z444,Z4012,Z444,Z444⟩,Z1115,Z2156,(R u57 Z3015 57)⟩,⟨Z594,(R u121 Z1276 121),Z2361,Z3331⟩,⟨Z779,(R Z1552 u90 90),(R Z2565 u58 58),Z3610⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3881,(R Z269 u5 5),(R Z269 u5 5)⟩,Z974,(R u37 Z1912 37),(R u56 Z2810 56)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,(R u7 Z1148 7),(R Z2221 u123 123),(R u121 Z3136 121)⟩,⟨Z652,Z1373,Z2385,Z3390⟩,⟨Z808,Z1579,Z2618,Z3665⟩⟩,⟨⟨⟨Z334,Z3955,Z334,Z334⟩,Z1018,(R u56 Z2031 56),(R u56 Z2862 56)⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,(R u56 Z1189 56),(R Z2271 u100 100),(R u128 Z3198 128)⟩,⟨(R u7 Z707 7),Z1437,Z2440,Z3469⟩,⟨Z864,Z1603,(R u124 Z2682 124),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z911 u90 90),(R (R Z1734 u33 33) u36 36),(R u56 Z2757 56)⟩,⟨⟨(R u1 Z395 1),Z3992,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1075 u69 69),Z2135,(R u121 Z2939 121)⟩,⟨⟨(R Z572 u28 28),Z4167,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1233 u120 120),Z2340,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z758,Z1497,(R u121 Z2516 121),Z3569⟩⟩,⟨⟨⟨Z155,Z3861,Z155,Z155⟩,Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2788⟩,⟨⟨(R u26 Z454 26),Z4035,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1124,(R Z2167 u122 122),(R u124 Z3098 124)⟩,⟨Z598,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2367,Z3339⟩,⟨Z788,Z1556,Z2579,Z3616⟩⟩,⟨⟨⟨Z287,Z3885,Z287,Z287⟩,(R Z991 u28 28),(R u101 Z1934 101),Z2817⟩,⟨⟨(R Z492 u90 90),Z4072,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1163 71),Z2227,(R u121 Z3143 121)⟩,⟨Z680,Z1384,Z2394,Z3427⟩,⟨(R u1 Z814 1),Z1583,(R Z2641 u123 123),Z3696⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3961,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1022,Z2064,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z529,Z4138,Z529,Z529⟩,Z1196,(R u37 Z2291 37),Z3230⟩,⟨(R u7 Z719 7),(R Z1441 u90 90),Z2453,Z3509⟩,⟨(R u26 Z873 26),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2703 37),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3775,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z881 26),(R u128 Z1636 128),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z361 71),Z3972,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1044 u5 5),(R u57 Z2080 57),(R u57 Z2919 57)⟩,⟨⟨(R Z541 u67 67),Z4145,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u56 Z1202 56),(R u101 Z2311 101),(R Z3236 u64 64)⟩,⟨(R u71 Z733 71),Z1474,(R Z2461 u64 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,Z1758,(R u56 Z2766 56)⟩,⟨⟨(R u65 Z424 65),Z4000,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1102 u30 30),(R Z2143 u58 58),(R u121 Z2944 121)⟩,⟨Z578,(R u57 (R u26 Z1244 26) 57),Z2345,Z3321⟩,⟨Z771,Z1534,(R u121 Z2532 121),Z3577⟩⟩,⟨⟨⟨Z179,Z3874,Z179,Z179⟩,(R Z966 u67 67),Z1905,(R Z2801 u120 120)⟩,⟨⟨Z462,Z4044,Z462,Z462⟩,(R u7 Z1132 7),Z2193,(R u57 Z3111 57)⟩,⟨Z626,Z1341,Z2373,Z3372⟩,⟨Z797,Z1562,(R Z2592 u122 122),Z3632⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3943,(R u7 Z304 7),(R u7 Z304 7)⟩,Z999,(R u101 Z1940 101),Z2847⟩,⟨⟨Z499,(R (R Z4105 u36 36) u100 100),Z499,Z499⟩,(R u71 Z1172 71),Z2253,Z3158⟩,⟨Z698,(R Z1393 u123 123),Z2420,Z3443⟩,⟨(R u65 Z840 65),Z1592,Z2647,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3782,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z891,(R u128 Z1642 128),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z3979,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,Z1213,(R u101 Z2320 101),(R u128 Z3247 128)⟩,⟨(R u71 Z742 71),Z1487,Z2488,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z938 u3 3),Z1765,Z2770⟩,⟨⟨Z436,Z4009,Z436,Z436⟩,Z1107,Z2148,(R u57 Z3012 57)⟩,⟨Z586,(R u57 Z1251 57),Z2351,Z3325⟩,⟨Z776,Z1546,Z2560,Z3591⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3878,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z970,(R u37 Z1909 37),Z2806⟩,⟨⟨Z477,(R (R Z4053 u36 36) u100 100),Z477,Z477⟩,(R u7 Z1143 7),(R Z2217 u123 123),(R u57 Z3118 57)⟩,⟨Z635,(R Z1364 u28 28),Z2379,Z3384⟩,⟨Z801,Z1569,Z2613,Z3651⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3952,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1006,(R u56 Z2025 56),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z512,(R (R Z4109 u36 36) u100 100),Z512,Z512⟩,Z1182,(R u124 Z2261 124),(R (R Z3182 u30 30) u64 64)⟩,⟨Z702,Z1428,(R Z2434 u103 103),Z3452⟩,⟨(R u65 Z851 65),Z1598,(R u56 Z2660 56),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,Z1712,Z2753⟩,⟨⟨Z386,(R (R Z3987 u36 36) u100 100),Z386,Z386⟩,Z1064,Z2117,(R u57 Z2927 57)⟩,⟨⟨(R Z567 u28 28),Z4157,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1225,Z2332,(R u128 (R u124 Z3297 124) 128)⟩,⟨(R u71 Z749 71),Z1494,(R u57 Z2499 57),Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2778⟩,⟨⟨(R u26 Z446 26),Z4015,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1117,Z2161,(R u128 (R u124 Z3095 124) 128)⟩,⟨Z595,(R u121 Z1277 121),Z2362,Z3333⟩,⟨Z780,Z1553,(R Z2567 u58 58),Z3613⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3882,(R Z270 u5 5),(R Z270 u5 5)⟩,Z977,(R u37 Z1913 37),(R u56 Z2811 56)⟩,⟨⟨(R Z489 u90 90),(R (R Z4067 u36 36) u100 100),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1149 7),(R Z2222 u123 123),(R u121 Z3137 121)⟩,⟨(R Z675 u30 30),Z1378,Z2388,Z3412⟩,⟨Z809,Z1580,Z2619,Z3666⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3958,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1019,(R (R Z2033 u36 36) u39 39),(R u56 Z2863 56)⟩,⟨⟨Z523,Z4133,Z523,Z523⟩,(R u56 Z1191 56),(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨(R u7 Z710 7),(R u124 Z1438 124),Z2444,Z3488⟩,⟨(R u26 Z866 26),Z1604,(R u124 Z2688 124),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3803,(R u1 Z42 1),(R u1 Z42 1)⟩,Z917,(R (R Z1735 u33 33) u36 36),Z2758⟩,⟨⟨(R u1 Z396 1),Z3993,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1076,(R Z2138 u58 58),(R u121 Z2940 121)⟩,⟨Z574,(R Z1234 u120 120),Z2341,(R u128 (R Z3314 u120 120) 128)⟩,⟨Z761,Z1498,(R u121 Z2519 121),Z3570⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,Z956,(R u101 Z1891 101),Z2797⟩,⟨⟨(R u26 Z456 26),(R (R Z4038 u36 36) u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1125,(R Z2168 u122 122),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z599,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2368,Z3341⟩,⟨Z790,Z1557,Z2580,Z3617⟩⟩,⟨⟨⟨Z290,Z3886,Z290,Z290⟩,(R Z992 u28 28),(R u101 Z1936 101),Z2821⟩,⟨⟨Z493,Z4073,Z493,Z493⟩,(R u71 Z1165 71),Z2230,(R u121 Z3144 121)⟩,⟨Z682,(R Z1389 u123 123),Z2401,Z3432⟩,⟨(R u1 Z817 1),Z1584,(R Z2642 u123 123),Z3708⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3963,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1023,(R u57 Z2067 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z531,Z4139,Z531,Z531⟩,(R u56 Z1197 56),Z2299,(R Z3232 u64 64)⟩,⟨(R u7 Z720 7),Z1447,(R Z2456 u64 64),Z3510⟩,⟨(R u26 Z875 26),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2710 37),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
