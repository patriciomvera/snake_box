import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737416605737) (lf 1013430876934635680) (lf 3416479)) (node (lf 14027202705) (lf 103916399665325) (lf 8389501005) (lf 17046929436)) (node (lf 12550660251) (lf 12101460469257547055112) (lf 3227907) (lf 17047224384)) (node (lf 125905424130211) (lf 999917328870719638) (lf 3522881) (lf 125905424130211))) (node (node (lf 4630683653) (lf 12148170915) (lf 1603340847750348836) (lf 12886007872)) (node (lf 46731190542357) (lf 1432179320012783646) (lf 17047609518) (lf 98967589650476)) (node (lf 4228112407) (lf 7315628109) (lf 3211535) (lf 16644636744)) (node (lf 56628003282983) (lf 136904298930389) (lf 3260747) (lf 56628003282983))) (node (node (lf 22541666164741) (lf 1564851) (lf 13208364209366475784230) (lf 16912539772)) (node (lf 117110136283269) (lf 175926222913568) (lf 679987) (lf 109963242962996)) (node (lf 10625473221738958618640) (lf 5839151123) (lf 3490077) (lf 138552693194836)) (node (lf 32438747504683) (lf 1810525) (lf 3195229) (lf 32438747504683))) (node (node (lf 385041) (lf 16711688373) (lf 128108608430249) (lf 126454038577176)) (node (lf 48930482233353) (lf 125907571875973) (lf 1711436586065690716) (lf 15033909306)) (node (lf 12013887651) (lf 119311307530437) (lf 3522861) (lf 17047519332)) (node (lf 7449485359) (lf 139103053717661) (lf 3342703) (lf 7449485359)))) (node (node (node (lf 1204359) (lf 35737416572945) (lf 6778806307) (lf 3539325)) (node (lf 10134659219) (lf 139100906021021) (lf 59930162339885) (lf 105564391079976)) (node (lf 10478164982626875818004) (lf 119310502125765) (lf 3350935) (lf 1835075)) (node (lf 125905692598437) (lf 48934106505241) (lf 3227973) (lf 125905692598437))) (node (node (lf 13221666949) (lf 12550824099) (lf 125909316706469) (lf 1105999)) (node (lf 29139004465157) (lf 12819325087) (lf 1657385143260282928) (lf 109962706092076)) (node (lf 14966595743) (lf 647239) (lf 3490067) (lf 14362001487)) (node (lf 15503581351) (lf 136904298930377) (lf 3244369) (lf 15503581351))) (node (node (lf 79791760605864921497911300) (lf 1564823) (lf 131407277777095) (lf 92369177608216)) (node (lf 47830433718291) (lf 811075) (lf 15168323762) (lf 15033860148)) (node (lf 123705863938201) (lf 1761491) (lf 3178789) (lf 126458199326806)) (node (lf 102816082665643) (lf 68725718491165) (lf 3514795) (lf 102816082665643))) (node (node (lf 1302663) (lf 16711491737) (lf 136904835670185) (lf 92369446043676)) (node (lf 10330573015638421454856) (lf 1630279) (lf 16980476092) (lf 138550948364346)) (node (lf 55528088969251) (lf 990909030104334484) (lf 3473717) (lf 16913465468)) (node (lf 7449468967) (lf 17114603743) (lf 3457393) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 864788446912544936) (lf 15369789603) (lf 11274616839)) (node (lf 10403111059) (lf 103915996946589) (lf 16913375404) (lf 116559507521576)) (node (lf 103914654638229) (lf 8560262142083443753096) (lf 3547567) (lf 16912449603)) (node (lf 125905692565637) (lf 119311441764553) (lf 3408201) (lf 125905692565637))) (node (node (lf 188423) (lf 169328347856932) (lf 1044961022799544484) (lf 1835015)) (node (lf 117108525670547) (lf 17114325167) (lf 974947) (lf 125355869110316)) (node (lf 8191210140627843104918) (lf 5436448841) (lf 3408153) (lf 2031695)) (node (lf 1333091880732508196) (lf 9150593986187843141784) (lf 3490133) (lf 1333091880732508196))) (node (node (lf 24740957921293) (lf 1482905) (lf 1071984270166999238) (lf 105563317338136)) (node (lf 10671562903) (lf 46734143692805) (lf 16712007896) (lf 138550545711156)) (node (lf 2617548835) (lf 48933972369477) (lf 3408169) (lf 15302656100)) (node (lf 11068532859376786292772) (lf 16980386013) (lf 3506533) (lf 11068532859376786292772))) (node (node (lf 1140957193) (lf 11585104751532957909034) (lf 7181459499) (lf 105563585773596)) (node (lf 32437673631771) (lf 117661167575174) (lf 140203773386943) (lf 12885549120)) (node (lf 55528357437477) (lf 103367511432038939215151174) (lf 3277119) (lf 55528357437477)) (node (lf 16040452267) (lf 17114587351) (lf 3228023) (lf 16040452267)))) (node (node (node (lf 1409392645) (lf 3557187619) (lf 59930162274341) (lf 12080701492)) (node (lf 46730922074131) (lf 7084401006900703232156) (lf 7449927727) (lf 126455112319016)) (node (lf 2214846491) (lf 7315529805) (lf 3195149) (lf 117661166649416)) (node (lf 8412526037914533249156) (lf 123709622509721) (lf 3539273) (lf 8412526037914533249156))) (node (node (lf 1237127) (lf 169328347742228) (lf 65428391780391) (lf 15435874311)) (node (lf 117110136316053) (lf 1441187619047604256) (lf 1007699) (lf 17047060524)) (node (lf 35736342749209) (lf 14027391120) (lf 3522841) (lf 15034122324)) (node (lf 15637749927) (lf 1827027) (lf 3473751) (lf 15637749927))) (node (node (lf 9887797121270329483268) (lf 2040001) (lf 128108608659657) (lf 116558433779736)) (node (lf 1253401) (lf 97926090784102505085681668) (lf 2072701) (lf 109963645616186)) (node (lf 12013838499) (lf 12544200349672429731860) (lf 3522857) (lf 2080992)) (node (lf 130304812884133) (lf 16980353181) (lf 3424615) (lf 130304812884133))) (node (node (lf 5436088337) (lf 855787295844155546) (lf 68726792478765) (lf 117658213859356)) (node (lf 102815008792731) (lf 40136939708425) (lf 140203706269886) (lf 125357211287616)) (node (lf 29140078338053) (lf 999917878962176198) (lf 3408193) (lf 29140078338053)) (node (lf 1450033) (lf 8302034753247350751392) (lf 3187075) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 26941055115281) (lf 1859683) (lf 3441021)) (node (lf 7674638256168252833928) (lf 103916399665309) (lf 8389500973) (lf 94569274638376)) (node (lf 837756402579759250) (lf 12101460473106039095304) (lf 3252619) (lf 13422362691)) (node (lf 99517413499043) (lf 1777753) (lf 3547567) (lf 99517413499043))) (node (node (lf 4630814725) (lf 1532083) (lf 128108474425541) (lf 1105987)) (node (lf 29138736029701) (lf 140200686117051) (lf 202317522370640) (lf 102266124582956)) (node (lf 6375858207) (lf 6241755149) (lf 3244303) (lf 138551887888456)) (node (lf 10847144907794593103878) (lf 123709622493337) (lf 3342667) (lf 10847144907794593103878))) (node (node (lf 22541666230281) (lf 1466535) (lf 13208400238163494748198) (lf 2080775)) (node (lf 6641530511650192507012) (lf 565315) (lf 13651140118577370775602) (lf 12080242740)) (node (lf 123705863954589) (lf 14430150867) (lf 3522845) (lf 17047388244)) (node (lf 32438613270563) (lf 68725718556749) (lf 3244381) (lf 32438613270563))) (node (node (lf 9961593105864873607174) (lf 16711590057) (lf 136904835899593) (lf 16644243480)) (node (lf 10330320810210796666888) (lf 125908377182341) (lf 208915598770268) (lf 125356808634426)) (node (lf 8338730055520019054755) (lf 990910679573217476) (lf 3375413) (lf 16644882534)) (node (lf 3154468903) (lf 1826911) (lf 3375473) (lf 3154468903)))) (node (node (node (lf 1335431) (lf 4362477609) (lf 7181492323) (lf 3383707)) (node (lf 10403094675) (lf 139101174472885) (lf 68726792233005) (lf 11274838056)) (node (lf 10478164982626875768844) (lf 128107132035271) (lf 3449251) (lf 15301640259)) (node (lf 125905424130181) (lf 48933972287513) (lf 3342661) (lf 125905424130181))) (node (node (lf 13221798021) (lf 12550824083) (lf 130307766132933) (lf 14227767303)) (node (lf 46732801187861) (lf 17114325179) (lf 202317522141232) (lf 116559775957036)) (node (lf 10671579287) (lf 778319) (lf 3211543) (lf 1835087)) (node (lf 8486285992611741450374) (lf 123709622395033) (lf 3342673) (lf 8486285992611741450374))) (node (node (lf 110511187435657) (lf 104465551376534) (lf 131407277777063) (lf 94568200896536)) (node (lf 47830836387863) (lf 1613893) (lf 7986798679) (lf 125356405981236)) (node (lf 123705863938193) (lf 14430134419) (lf 3211559) (lf 16644751446)) (node (lf 102815948431523) (lf 1567303803253391388) (lf 3391845) (lf 102815948431523))) (node (node (lf 1433735) (lf 1116998272785121432) (lf 1117020816129425576) (lf 94568469331996)) (node (lf 10330573015638421438472) (lf 56630687899719) (lf 16980345020) (lf 17047175226)) (node (lf 29140078338083) (lf 990910679573102740) (lf 3506485) (lf 2081016)) (node (lf 7449600047) (lf 15101321375) (lf 3482023) (lf 7449600047)))) (node (node (node (lf 872488965) (lf 864788446778294416) (lf 15504007331) (lf 11275395112)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 1957999) (lf 117659019165736)) (node (lf 8117288054694580748428) (lf 1486246156383649858) (lf 3178761) (lf 2080835)) (node (lf 125906229436549) (lf 136903762043093) (lf 3424585) (lf 125906229436549))) (node (node (lf 319495) (lf 169328347856916) (lf 1062975421309026468) (lf 1835143)) (node (lf 117110136283283) (lf 17114325151) (lf 974931) (lf 126455380754476)) (node (lf 1318945) (lf 5436416017) (lf 3424537) (lf 16912449615)) (node (lf 1333088032240467976) (lf 1827037) (lf 3539285) (lf 1333088032240467976))) (node (node (lf 24740957888517) (lf 2039989) (lf 1071984270166999206) (lf 10201096216)) (node (lf 14429659287) (lf 55530236715013) (lf 8389615723) (lf 17047126068)) (node (lf 2885984291) (lf 51133264076869) (lf 3424553) (lf 15436873830)) (node (lf 11068532859376786292748) (lf 15101304989) (lf 3539301) (lf 11068532859376786292748))) (node (node (lf 3288473613) (lf 11585104751532957909018) (lf 1941613) (lf 109961632350236)) (node (lf 32437539397651) (lf 126457260597382) (lf 17114710238) (lf 116561118134336)) (node (lf 29139809902597) (lf 103367511432038939215151126) (lf 3326271) (lf 29139809902597)) (node (lf 12819226791) (lf 123710025212113) (lf 3252619) (lf 12819226791)))) (node (node (node (lf 2483134469) (lf 3557187603) (lf 1603340847750594628) (lf 12482723847)) (node (lf 29139004465171) (lf 1564735) (lf 13503516619794991923246) (lf 16644374568)) (node (lf 2214846487) (lf 6241755205) (lf 3244301) (lf 15034024008)) (node (lf 8412526040113757855876) (lf 136903762043081) (lf 3162443) (lf 8412526040113757855876))) (node (node (lf 1368199) (lf 12685058197) (lf 61029808136231) (lf 2031623)) (node (lf 99516339626117) (lf 175926223028272) (lf 1007667) (lf 102266661453876)) (node (lf 35736342732825) (lf 1728595) (lf 3277083) (lf 125358553464916)) (node (lf 15637749925) (lf 1826971) (lf 3490135) (lf 15637749925))) (node (node (lf 95118293082253) (lf 1384601) (lf 128108608659625) (lf 117657945423896)) (node (lf 18143619768341) (lf 97926681079912863791333380) (lf 1711436586065690716) (lf 12482895930)) (node (lf 15235063971) (lf 12544182333624451366932) (lf 3391789) (lf 126459138850916)) (node (lf 8707709976289488437388) (lf 139103322218709) (lf 3457383) (lf 8707709976289488437388))) (node (node (lf 14026940557) (lf 846779546229620890) (lf 8389501029) (lf 15033663516)) (node (lf 102814874558611) (lf 48933166948361) (lf 3162371) (lf 126456722931776)) (node (lf 55528894341157) (lf 999917878962176150) (lf 3440961) (lf 55528894341157)) (node (lf 35737416622121) (lf 1013431976714764448) (lf 3219847) (lf 35737416622121))))) (node (node (node (node (lf 1204357) (lf 3288703017) (lf 6913040483) (lf 3473789)) (node (lf 1812111379) (lf 103916399599773) (lf 68726792429645) (lf 98967321215016)) (node (lf 1286173) (lf 12101460473106039078920) (lf 3285391) (lf 14227767363)) (node (lf 125905692565667) (lf 48934106603593) (lf 3178821) (lf 125905692565667))) (node (node (lf 11074117765) (lf 1466531) (lf 128108474425509) (lf 13422362631)) (node (lf 46730922074117) (lf 17114341567) (lf 202317522370608) (lf 105564659515436)) (node (lf 10805829783) (lf 7315496973) (lf 3260687) (lf 17047289928)) (node (lf 15503532199) (lf 136903762026697) (lf 3178833) (lf 15503532199))) (node (node (lf 40134926016521) (lf 1466519) (lf 13208400242012120989734) (lf 2080903)) (node (lf 1237015) (lf 581699) (lf 1859795) (lf 116560312827956)) (node (lf 123705863954585) (lf 1745107) (lf 3178785) (lf 15034138710)) (node (lf 58827831877675) (lf 51132995575837) (lf 3277149) (lf 58827831877675))) (node (node (lf 1187975) (lf 16711590041) (lf 136904835899561) (lf 138548666662936)) (node (lf 10330573015638421454868) (lf 116561655931012) (lf 139104127525053) (lf 126456320278586)) (node (lf 1351717) (lf 990910679573217428) (lf 3391797) (lf 138553901154406)) (node (lf 4228243499) (lf 192420910841886) (lf 3408241) (lf 4228243499)))) (node (node (node (lf 1335443) (lf 3288670225) (lf 6913024035) (lf 10200743943)) (node (lf 12013707411) (lf 139101174472877) (lf 139104127590573) (lf 109962437656616)) (node (lf 103914654638235) (lf 7969930299079227113608) (lf 3482023) (lf 15435874371)) (node (lf 99517413499013) (lf 1549287205854937160) (lf 3211591) (lf 99517413499013))) (node (node (lf 1105927) (lf 1482805) (lf 1062977070778040516) (lf 14228185172)) (node (lf 46732801122309) (lf 140200551866543) (lf 202317387923504) (lf 117659287601196)) (node (lf 12819095707) (lf 909391) (lf 3277079) (lf 15301640271)) (node (lf 1384489) (lf 136904298930329) (lf 3391829) (lf 1384489))) (node (node (lf 110512261177481) (lf 1581237) (lf 131407143526599) (lf 98966247473176)) (node (lf 10256777031044682629126) (lf 46734412161093) (lf 205616661184598) (lf 126455917625396)) (node (lf 123705863905425) (lf 1728659) (lf 3227943) (lf 138552827412566)) (node (lf 95669055742114) (lf 1567320846287601692) (lf 3424613) (lf 95669055742114))) (node (node (lf 95668115996806) (lf 1531963) (lf 1049465172316979368) (lf 98966515908636)) (node (lf 10805780629) (lf 98531217785703672605851654) (lf 139104060407996) (lf 12885450816)) (node (lf 55528894275619) (lf 1761367) (lf 3522869) (lf 17047715964)) (node (lf 12819243183) (lf 140202833862871) (lf 3539313) (lf 12819243183)))) (node (node (node (lf 2483101701) (lf 1466419) (lf 126459139874978) (lf 11543085063)) (node (lf 1220629) (lf 139100905971869) (lf 7449960551) (lf 15033761832)) (node (lf 8117414157133615939732) (lf 5436448837) (lf 3227913) (lf 13422420040)) (node (lf 8412526040113757855906) (lf 123709622509769) (lf 3457353) (lf 8412526040113757855906))) (node (node (lf 581639) (lf 1387137825643986964) (lf 1892455) (lf 15301640199)) (node (lf 117108525703317) (lf 1581121) (lf 974899) (lf 16644407340)) (node (lf 18144022470681) (lf 12396576851988690042896) (lf 3473689) (lf 2080847)) (node (lf 1333091880732508168) (lf 1810643) (lf 3359063) (lf 1333091880732508168))) (node (node (lf 42334217805837) (lf 1581225) (lf 1044962122311188646) (lf 109961363914776)) (node (lf 14429642899) (lf 55531042086981) (lf 8389615675) (lf 105565599039546)) (node (lf 3422855203) (lf 51132995510293) (lf 3457321) (lf 2031840)) (node (lf 11068532859376786243596) (lf 16980353237) (lf 3359079) (lf 11068532859376786243596))) (node (node (lf 2214731785) (lf 855787295844221098) (lf 7315742821) (lf 10469629980)) (node (lf 1270031589472165906) (lf 126458200121478) (lf 17114710206) (lf 117660629778496)) (node (lf 55528894308389) (lf 103367511405016791359471638) (lf 3350935) (lf 55528894308389)) (node (lf 16040452263) (lf 123710025179297) (lf 3342711) (lf 16040452263)))) (node (node (node (lf 4630618117) (lf 1482931) (lf 1603340847750594596) (lf 12483354682)) (node (lf 46732801122323) (lf 35738356244527) (lf 140203773452463) (lf 138549740404776)) (node (lf 4228128799) (lf 7315497029) (lf 3326221) (lf 125357748158536)) (node (lf 1368103) (lf 119311441666201) (lf 3195211) (lf 1368103))) (node (node (lf 1630343) (lf 12148056213) (lf 13208400242012121219142) (lf 2031751)) (node (lf 117108525670533) (lf 175926223028256) (lf 811091) (lf 105565196386356)) (node (lf 35736342732817) (lf 5839167571) (lf 3391773) (lf 126458065109076)) (node (lf 8560081976655523119240) (lf 1728667) (lf 3539287) (lf 8560081976655523119240))) (node (node (lf 95118293049477) (lf 2039977) (lf 136904835915977) (lf 15033630744)) (node (lf 18143619768329) (lf 97926681115943859833552900) (lf 208915598884972) (lf 116560715481146)) (node (lf 11476983971) (lf 12544200348022960848916) (lf 3440941) (lf 16644866148)) (node (lf 1433647) (lf 123709890928797) (lf 3539303) (lf 1433647))) (node (node (lf 11879587985) (lf 855786745484361882) (lf 7315693645) (lf 125354795368476)) (node (lf 10537361555) (lf 48933703852041) (lf 3187075) (lf 16644571200)) (node (lf 55528894275589) (lf 972895731106496662) (lf 3473729) (lf 55528894275589)) (node (lf 3288719401) (lf 1013431976714698912) (lf 3375485) (lf 3288719401))))) (node (node (node (node (lf 1335429) (lf 4362477613) (lf 7181475939) (lf 3506557)) (node (lf 82814444134824463330082835) (lf 139100906021037) (lf 68726792429613) (lf 102265856147496)) (node (lf 10477894764999764770828) (lf 114912455614661) (lf 3326211) (lf 14362001475)) (node (lf 125906229436579) (lf 48934106603545) (lf 3195205) (lf 125906229436579))) (node (node (lf 11074183301) (lf 1466515) (lf 130307497681093) (lf 13422878792)) (node (lf 46732801155093) (lf 12819325103) (lf 1657385143260282928) (lf 11543273516)) (node (lf 12819112095) (lf 663631) (lf 3326223) (lf 14227767375)) (node (lf 15503515811) (lf 136903762026649) (lf 3211601) (lf 15503515811))) (node (node (lf 40134926082057) (lf 1564839) (lf 131407277777123) (lf 85772107743256)) (node (lf 17044108140563) (lf 680003) (lf 1728691) (lf 117659824472116)) (node (lf 88521223381137) (lf 14295916691) (lf 3326241) (lf 125358687682646)) (node (lf 58827831894059) (lf 68725718556701) (lf 3211615) (lf 58827831894059))) (node (node (lf 1433745) (lf 16711688361) (lf 128108474212521) (lf 17046896664)) (node (lf 10330573011789929414664) (lf 125357748953220) (lf 16980476124) (lf 16644522042)) (node (lf 29139809902627) (lf 972894631594852500) (lf 3424565) (lf 17047535718)) (node (lf 4228243495) (lf 15101321431) (lf 3441009) (lf 4228243495)))) (node (node (node (lf 89070240841860) (lf 4362477585) (lf 15504023779) (lf 10201653272)) (node (lf 14161191059) (lf 139101174472861) (lf 15906668716) (lf 11274936360)) (node (lf 103914386186389) (lf 8560262138234951729288) (lf 3514795) (lf 2031683)) (node (lf 125906229502117) (lf 123709622509781) (lf 3227975) (lf 125906229502117))) (node (node (lf 73735) (lf 1387137825643986964) (lf 1062977070778040484) (lf 14362001415)) (node (lf 99516339626131) (lf 140200551866527) (lf 1007735) (lf 15033794604)) (node (lf 14966579351) (lf 1712209) (lf 3375385) (lf 15435874383)) (node (lf 10920688686960707141640) (lf 136903761928345) (lf 3424597) (lf 10920688686960707141640))) (node (node (lf 1155085) (lf 1482921) (lf 131407143526567) (lf 102264782405656)) (node (lf 10268893331) (lf 55531042054213) (lf 16712016089) (lf 16644472884)) (node (lf 1335331) (lf 1744981) (lf 3326247) (lf 17047404630)) (node (lf 1417261) (lf 15101305045) (lf 3457381) (lf 1417261))) (node (node (lf 1187857) (lf 67624193450027) (lf 7315742763) (lf 102265050841116)) (node (lf 1269787) (lf 127008023060679) (lf 139104060407996) (lf 109964048269376)) (node (lf 29140078370853) (lf 65426780905495) (lf 3359035) (lf 29140078370853)) (node (lf 11745452199) (lf 140202833862815) (lf 3359091) (lf 11745452199)))) (node (node (node (lf 4630585349) (lf 3959857203) (lf 1876069) (lf 12080021511)) (node (lf 29138736029715) (lf 139100905906333) (lf 7449960495) (lf 125355600674856)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 3178765) (lf 116561655005256)) (node (lf 8412490009117514285188) (lf 136904298930391) (lf 3490121) (lf 8412490009117514285188))) (node (node (lf 1122439) (lf 1387137825643986964) (lf 61029808365607) (lf 15301927012)) (node (lf 117108257235077) (lf 35738356162593) (lf 1007715) (lf 138550008840236)) (node (lf 35736342749213) (lf 123709085524113) (lf 3490073) (lf 117661971955796)) (node (lf 1333091880732491784) (lf 1810587) (lf 3408215) (lf 1333091880732491784))) (node (node (lf 9887797112474236461060) (lf 1581209) (lf 136904835916005) (lf 10201194520)) (node (lf 7895918115861830975622) (lf 55531042021381) (lf 8255266875) (lf 12482797626)) (node (lf 11476967587) (lf 12544200349672429731908) (lf 3506473) (lf 16913268860)) (node (lf 130304812916909) (lf 14832803997) (lf 3408231) (lf 130304812916909))) (node (node (lf 3288473609) (lf 855787295844221082) (lf 8389501035) (lf 116558702215196)) (node (lf 1270046982769172498) (lf 1646665) (lf 17114579134) (lf 15033958464)) (node (lf 55528088969221) (lf 103367511432038939215052822) (lf 3375425) (lf 55528088969221)) (node (lf 16040583343) (lf 1013431976714764496) (lf 3449251) (lf 16040583343)))) (node (node (node (lf 2483200005) (lf 12550840499) (lf 1603336999258325028) (lf 12885426183)) (node (lf 29139004497941) (lf 35738356244511) (lf 16040902830) (lf 17047027752)) (node (lf 4228112411) (lf 5167947789) (lf 3162383) (lf 126457259802696)) (node (lf 56627600613411) (lf 123709622493385) (lf 3244363) (lf 56627600613411))) (node (node (lf 1122313) (lf 846776247694688404) (lf 13208400242012121219110) (lf 16912449543)) (node (lf 117110136348821) (lf 1441187619047604256) (lf 811059) (lf 12080144436)) (node (lf 35736342700049) (lf 5704933395) (lf 3440925) (lf 16644735060)) (node (lf 1400875) (lf 122060556353690) (lf 3211609) (lf 1400875))) (node (node (lf 253969) (lf 2039961) (lf 136904835915945) (lf 125354526933016)) (node (lf 18143619751945) (lf 125908377215173) (lf 208915598884956) (lf 117660227125306)) (node (lf 15235080355) (lf 12544200349672429617172) (lf 3457325) (lf 138553766936676)) (node (lf 4228259887) (lf 139103322218653) (lf 3285391) (lf 4228259887))) (node (node (lf 14027071633) (lf 139101174472891) (lf 7315693613) (lf 16644276252)) (node (lf 12550643867) (lf 12101424440460528091144) (lf 3195139) (lf 138551351017536)) (node (lf 88255274378863047984037892) (lf 999917878962077846) (lf 3506497) (lf 88255274378863047984037892)) (node (lf 4362477615) (lf 1013431976446263456) (lf 3391869) (lf 4362477615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a3b7c2070575 0x50c036477185be 0x18042b247738296 0x1dde26a84dc8eeb) (w 0x139a3bcc50b0acd 0x17cc2cf477b87b6 0x1df600083130a02 0xa623bfc6010b59)) (q (w 0x16023c0c2a50556 0x1e0e15c85818a22 0x15a43c2c5eb0b9d 0x14023c4c41d0f0f) (w 0x1482280c0010a06 0x403184ff0bf6 0x1e2e2fb857a8a07 0x65e002800d032d))) (q (q (w 0x13223c6c60b0ba9 0x18042ff478f869a 0x8ca3c8c5790bff 0x143c2d84793842e) (w 0x1e5e3bc86028f2b 0x8c23ccc17b0461 0x1424293479b82de 0x2fc11f452780c6)) (q (w 0x147c2fc85128f3b 0x130a289c0630092 0x53403644c38bde 0x1e7e1e384de8bdf) (w 0x13723d0c7950ad5 0x180429847a388e6 0xde22b2c5650f4b 0x14442b647a78686)))) (q (q (q (w 0x13223d4c2330adb 0x89c00747ab868a 0x2cc060800e8f5b 0x30609d82c08167) (w 0x9ca3d7c3470991 0x17dc2ec47b181de 0x1ece2ff85e48bb3 0xb023dac34306f9)) (q (w 0xf6c1b247b78f22 0x1eee1f084ea8f73 0x13aa3dec3a10f71 0xf741b247bf87aa) (w 0x13141b084308f83 0x14842fd859c8f87 0x178a3e2c0630626 0x104426447c78c16))) (q (q (w 0x1f2e22b84d08f93 0x1d843a383ed09e5 0xfa427947cd8ea2 0x17362fb85cc8f9f) (w 0xd1c04947d18aba 0x18b6316806c8127 0x15e2277c48d09dd 0xae411787d38eea)) (q (w 0x1f5624684e8845f 0x1f5e2b385f70ab9 0xd6a2adc6010ab5 0xd141b247d9867a) (w 0x7543e884208fb7 0x18042e547d1890e 0x157e2f5855e8b97 0x14442a147dd8c0a))))) (q (q (q (q (w 0x1f7e28685688a87 0x7b60f6812700d9 0x8e2303c5c90c0d 0xd6c2d8850f0ad6) (w 0x8d43c3841e8fc3 0x1f962f586048fc7 0x1f760ea87dd09b9 0x137a3f3c28d0f7d)) (q (w 0x137a3f4c35d0972 0x1fb61e387eb89aa 0x1efa1bec2ef06f9 0xf0427347ef850e) (w 0x1fce3e982388fe3 0x180429e47f58582 0x1fde246842e8a7b 0x10b23fcc183047d))) (q (q (w 0x15a411c47fb881e 0x107c3fec5cf0a1a 0x20063e982c08fff 0x200e1158229001d) (w 0x1342402c3e907f5 0x1e841ad4807874a 0x17563e385d49013 0x13aa15fc29b057d)) (q (w 0x202e1ef87c7852a 0x13aa406c3df09d5 0x14242d1480f8512 0x72e0e5827a8a13) (w 0x1eb213dc3ed07f5 0xfb427b47ad844a 0x204e10b82369023 0x4a409384f70eb1)))) (q (q (q (w 0x143c2a04127828a 0x15061f784f68253 0x9da153c2a704e9 0x167418948158502) (w 0x205e16f842c8b3b 0x9da153c1c9054d 0xa9c03680f90552 0xaa625d84de854f)) (q (w 0x143c30185b10fd1 0x143e2b3856b0a16 0x180c2d7c5f70b5d 0x1b3c0ba875c8b63) (w 0x20663c382308fd3 0x13041ad481b883e 0x2076053838b0466 0x40a40fc33d06e5))) (q (q (w 0x17dc301412d825a 0x208e2fd84fe9043 0x8c2412c4050839 0x34c1be4827842e) (w 0x13f42cd831286fb 0x20a615284f68b37 0xd8a05bc0b706cd 0xd241bc482b868a)) (q (w 0x10c2417c3e7105b 0x10c2418c18b05c6 0x20ce20782df08b2 0xf5441ac34506d1) (w 0x14942ef8570906f 0xcd241cc0630542 0x15142d28141008e 0x79c031851f09fa)))))) (q (q (q (q (q (w 0x13f603c81b1036e 0x6560ca80070335 0x8e20cdc60b0b69 0xe841b545b5814e) (w 0x12dc26e483b87b6 0x1e4415d483d883a 0x117c341483f89ba 0x10140bd81750d66)) (q (w 0x1152420c41b0842 0x210e20782ef08b2 0x1e6a2f7c1450bdd 0x12dc20e4845842e) (w 0x143430185cf09c2 0x142e2b385690a16 0x139a423c78b0a65 0x172429b484987a2))) (q (q (w 0xc4c28285a09097 0xd6a2d0c5c50a0b 0x11c075484d814e 0x118c268484f8716) (w 0x214e16787d890a3 0x215620f84bd06b5 0x215e202847f0839 0x108242cc4050ecd)) (q (w 0x216420e485b859e 0x172c2a8485988ba 0x1e963d285ac90bb 0xc4a42fc13b0579) (w 0x1e2c2a9459f8b3e 0x21860c7823e8f17 0x6da2a9c5f70aa5 0x17e428f478b8f16)))) (q (q (q (w 0x1552431c0630b4a 0x1174268450d8a1a 0x219e2b280ea90cb 0x14e2290c52100c5) (w 0x17dc29945118a22 0x14e623d84dc8a67 0x173a29bc6070a6d 0x1ecc25645cf8fca)) (q (w 0x16c41ac460789ba 0x15563ef85548b63 0x13041ac47df8b6a 0xc0430085908fcb) (w 0x12e41ac45ad8b5a 0x21a6177882e8c03 0x1036205840d0ef9 0x1384435c5cf0839))) (q (q (w 0xefa270c4bb097e 0x1594119486d87aa 0x211c160486f81d6 0x92a439c0e910e3) (w 0x5d40db4875833a 0x87c140823e90ef 0x8cc2b280e28503 0x168e2d183128acb)) (q (w 0xd6243cc09f10dd 0x21f6119887b8f42 0x159243fc39706f5 0x90427a4565813e) (w 0x14562f985149103 0x22c4c5f30b11 0x45a27dc5f909f6 0x137a0a3c05b028e))))) (q (q (q (q (w 0x1b22b3c5671042 0x159c11948218c3a 0x12d4259887c8acf 0x22161d984f69107) (w 0x1b2443c33d06e9 0x191a444c2b10566 0x5bc34b488b8156 0xecc1bc488d82f6)) (q (w 0xcf41ac43b5876a 0x8d42aa81b0911f 0xede1db82769123 0x1492449c1750d61) (w 0xbbc1bf45258bbe 0x159e05585668bbf 0x18c28f85f90a89 0x225624984a28a8b))) (q (q (w 0x225e18985090a8d 0xa9e1428223054d 0x226632481750cbd 0x137a44dc0d306fd) (w 0x1f9411945b18b62 0x130e30584c28fcb 0x88c44ec0ff04ed 0x12fc20e489f850a)) (q (w 0x1f603e81ec9143 0x153a0f6c60b0add 0x1082189c3130a12 0x13fc00045098f0a) (w 0x8640b9850089ff 0xf1c2b3456f8436 0x4411852a8acf 0x149629280628a57)))) (q (q (q (w 0x73221fc405087d 0xec0d5460b83e2 0x35e01c80d68357 0xcd2066c0310199) (w 0xd41764335864e 0x126017804885db 0xb7216cc2c305b1 0xcac1f242dd8586)) (q (w 0x126e196849a87cb 0x68a16dc2c305b5 0xd1443641a38066 0x150615985409047) (w 0x1032289c02f0a25 0xc9c27e440d8592 0x6283800089fb 0x18a283c52300c5))) (q (q (w 0x14a404340638a3e 0x147e2fa84cc810f 0x1652266c5f10999 0x17ac2ed45238bd6) (w 0x16562f585e88a53 0x16ea2cbc5c90b2d 0x172404345bb8b92 0x164e2fb8592810f)) (q (w 0x15622b0c5830ac1 0x17e403145598b06 0x14662fd851880c7 0x17022c1c5fb0b0d) (w 0x17ec27f45878bf6 0x16762fd859c89ff 0x15322c7c5f30b1d 0x17cc266454d8be6))))))) (q (q (q (q (q (q (w 0x14762ba851c899b 0x153a2a3c5750a8d 0x15d42b9454f8aea 0x62ba80008ae7) (w 0xbb619482c505d9 0x3a2bac03d001d 0x188400745c18c8a 0x176e31e800e8b93)) (q (w 0x3a2f4c60f001d 0x47427e45eb8c66 0x167c242817e89fb 0x5fe27d85010a92) (w 0x121633481750cf9 0x167a2a4c4c706d1 0x138c26e83c909a6 0x17ce23d86968be3))) (q (q (w 0x17d611182ab04e9 0x17de10c821b0a01 0x9f611182ab04f9 0x7fc2fcc4770f89) (w 0x1cdc1cb87388bf7 0x18ce42380ea8c1f 0x1b42436c4730839 0x2092451c6ff04c2)) (q (w 0x80415d48a582e2 0x100419784ac914f 0xa5c27548a988e6 0x22b61f6876c9157) (w 0x22be3a683970ead 0x1174458c39b09a1 0x22d610582ba9167 0x1e6a45bc0a70465)))) (q (q (q (w 0x229c2bc88b98eea 0x2bc2ed48bb8c96 0xe5c13d40af8176 0x80c02881d4917b) (w 0x1ab440886ae80a3 0x22fe02381b68407 0x1b62460c47309cd 0xe0c1c584d108ba)) (q (w 0x231616788549187 0x179a463c39b10a1 0x163c17648c98b26 0x94c326458f8a0e) (w 0x233619783fc9197 0x124c25248cf87c6 0x15b427a85ed11a3 0x192c45d88450536))) (q (q (w 0x199c2738473091a 0x234245dc20b042e 0x139c27a88d388e6 0x15e415d829b0cce) (w 0x209c2b487750b2a 0x22ee10588bb1132 0x194246ac2cf083d 0x193c46588bb04b2)) (q (w 0x12860fa84a09177 0x115246bc2cb083d 0x10ba250c4510942 0x14ba46cc40f08ae) (w 0x4ec33d48db8336 0x237e1cb88a891bb 0x1072470c08901ad 0xfa427b48e382e2))))) (q (q (q (q (w 0xa6c36986c911cb 0x12b2473c20b0576 0x23a6200832f1182 0x11cc25284930f9d) (w 0x165436486d309ce 0x82c12988e70afa 0x23ae1cb86e091cf 0x1af2476c3a90dc1)) (q (w 0x239e473825304b2 0x1a8c477c16f0fe9 0x10f4294856891e3 0x23d6400879291e7) (w 0x23c447bc48d09cd 0x5bc45f48f191ea 0xe5c357871b11f3 0x15a463c8c709a2))) (q (q (w 0x23ee426801d063e 0xcf40b781d50a32 0x1c6438a86a90a42 0x32428046258c4a) (w 0x141c35686a711fb 0xc9c0b7816702e6 0x39c25681b70066 0x29c3128047036a)) (q (w 0xe2c1c387188c4b 0xea445446258c4a 0xe1c47d48a98e8a 0x14840b781d50a32) (w 0xea4318872b0d5e 0x1894454833d09a2 0x11cc24688c711ff 0x15e415d829d09ce)))) (q (q (q (w 0x1e54286855f0b2a 0x15ac2b487751096 0x231e10580a70f26 0x16d4480c555036d) (w 0x22ac481c6a302de 0x13441d486d9008e 0x4ec46386e10cde 0x29c4788139027e)) (q (w 0x5d43fa48c78416 0x13d2478c8f50dc6 0x21da468c68111a2 0xe6c3a8871b008e) (w 0xa5c47f84d1072e 0x13ac273847311a2 0x15e415d829b053a 0x1e54286855f0b2a))) (q (q (w 0x15ac2b487751096 0x23fe10580a70f26 0x1b642b4878510b5 0x1a8c1d485b508fe) (w 0x19bc0ba88ab09a2 0x4ec47f86e10dc6 0x231c4788139027e 0x1d62463c20b014e)) (q (w 0x124c46fc4f511be 0x11cc24684a50c4a 0xaec14d829d09ce 0x14342af85950af2) (w 0x4fc09d884b0f2a 0x15ac2b487750272 0x82c053879311ea 0x21c442748ff88c6)))))) (q (q (q (q (q (w 0x240c455866f0276 0x118c47f86d9008e 0x1892438c20b014e 0x15ac3ca884b11be) (w 0xa7414d855f0a1a 0x124c3ba85790576 0x16541058473094a 0x189605387930ad2)) (q (w 0x1f3427a817510b1 0xbc07347cd86da 0x169403188598062 0xcf44268315066a) (w 0xbdc3e688a9070e 0xa5c19384930c4a 0x11cc46884ad094a 0xa6c14e84eb09ce))) (q (q (w 0x1e142ca85790576 0x15a43ba884b0f2a 0x82c05387930ad6 0xaec18f84fc8b4b) (w 0x15e40ea8841095a 0x14342af87850b2a 0x16d423f85690eea 0x19bc0ba88ab0d46)) (q (w 0x4ec2d2861b0dc6 0x21c44788139027e 0x1696053820b118e 0x18962b587951099) (w 0x23123e6c16f1125 0xe5c37a48718716 0xea437b48938dee 0x2314463c6ef1153)))) (q (q (q (w 0x15ac2b487950f0a 0x5d426888b70706 0xa3436a86f9042e 0x231605388f709d6) (w 0x1014468c8c10839 0x11c377845d0df6 0x1bea46fc17510ee 0x216c20286ef08ba)) (q (w 0x15a43c288c1083a 0x1be410b8175116e 0x23dc275828d0daa 0x96437748c5918a) (w 0x23fe12c86a491e3 0x22a647888a909a1 0xcfc07980c7010d 0x167c2d185010a4e))) (q (q (w 0x85c0e181c1038a 0x9644544087814e 0x16d42b4850d117e 0x3ce47f820502de) (w 0x674454c0c50495 0x74402a808691e3 0x19cc460803303aa 0x10402184eb051e)) (q (w 0x1aa437787150e06 0x14342af88bf036e 0x22dc448856b0ad2 0x8e2381c0a7042e) (w 0x240e45f85510eea 0x118c05387030db2 0x5bc47f470381e6 0x81447f47038e06))))) (q (q (q (q (w 0x1c0e462870311ff 0x237e12c88df0df1 0x241622e84050dc9 0x1e1428688df01e5) (w 0x1c0c3e682390ad2 0x22ec05385a5118a 0x22ec2d288c511fe 0x7142cd851681e7)) (q (w 0x16960ea81d100ae 0x74402a8053010d 0x157c2b5805103aa 0x1460b785b50ad2) (w 0x1e5411a84c11099 0x107c2e985d10ada 0x15607988e680a7 0x1c5c043c3a90e71))) (q (q (w 0x27c09d88f481e7 0x1c0e27582970cee 0x22ee2a887751089 0x5bc45d88bf01e5) (w 0x3ce10587030d56 0xa6c45dc49309e9 0x11cc462c2bb094a 0x154c273857d0bce)) (q (w 0x1c5c45f87430a1a 0x1aac0b780f310a2 0x13f2079c20b0e06 0xb0415d831f0276) (w 0x15e40ea8421095a 0x14342af87850b2a 0x11fc3cd85690eea 0x1aac0b780f30e76)))) (q (q (q (w 0x85c315820b0e06 0x1f4c11840f38d8a 0x1b74079865889fb 0x3cc12c86f281e7) (w 0x1d5202ac05504a6 0x1dac24984f307d2 0x16542738473094a 0x82c09d82c10afa)) (q (w 0xc4c0d140f38dfa 0xa54079867e8627 0x3ce33184eb0516 0x392063c0c701c9) (w 0x101c20e428b818a 0x11cc028470388ea 0x139c398863b0e1e 0xa3c35a867f040a))) (q (q (w 0x198c39f84eb051a 0x23040ea48df8d9e 0x1d2c1c3833d11f6 0x14840b788110a32) (w 0xa6c14e86b50ed6 0x13ac33f82bb052e 0x1e542af85790eaa 0x1dd409c813f0276)) (q (w 0x1e4c47a856b0ad2 0x18ec46f86fd0416 0x1cfc36780a70e62 0xa5c33f48c18cc6) (w 0x1b9c07988c091bf 0x85c45b405580aa 0x126c21c881e81e7 0xf8c1f684ab0e9a)))))))) (q (q (q (q (q (q (q (w 0xea416a83fb066a 0x374070872310aa 0x21dc45f87031122 0x1db43ab80a702ea) (w 0x21561d48850903f 0x13fc06488110e99 0x22fc073816702e6 0x215439180470716)) (q (w 0x16ac2f0881f0ebe 0xa743b685270a42 0x15e43ab82bb0536 0x1e5428687850b2a) (w 0x4e409f819b1096 0x158c2b585690eea 0x1bfc105879311ea 0x1b44053821704b2))) (q (q (w 0x1ccc388863f0e82 0x1da412986e90cca 0xea434a405580aa 0x13d423988948b57) (w 0xcdc34f888909ce 0x16ac34a8401065e 0x1e4c2b485950c26 0x81c462481f814e)) (q (w 0x139c239848d0d06 0xd6c16786970d3e 0x1a341cb8693067a 0x1a0c24686969123) (w 0x23a41ad8207059e 0xfb42738693067a 0x1a5444883fb0d3e 0x1e5440f868d0716)))) (q (q (q (w 0x15e42b485950ad6 0x96434487930eea 0x207e3488649014e 0x207c448c2530d09) (w 0x15434e869b0d0e 0x108416a859c80ab 0xc6c16d481f8e06 0x13fc19f835906b6)) (q (w 0x225603185210b0a 0xcf419f852b0199 0x7ec14e82ba8a57 0x4e414f82bc9183) (w 0xb1c161835a918b 0x14142e283cc91cf 0xd6418d835a91d3 0x10401181b691ff))) (q (q (w 0xc5c18a835e920f 0xc9c19684aa9213 0x243610e823e9217 0x140429084970b3d) (w 0x540da490f89fe 0x23fc47449118362 0x24560b281b09227 0x245e021813f01d5)) (q (w 0x107243ac29b10e9 0x17dc2cf491982d2 0x81410586a49237 0x9ee1ca827a923b) (w 0xcd2219c2cb0865 0x2641ad486390c6 0x10642d18001067e 0x167220cc47d08ea))))) (q (q (q (q (w 0x11d6381881f08fa 0x129240fc8f10369 0x68c0da4497892e 0x6dc0a881b491e3) (w 0x1040bb81b682a3 0x248609f8506923f 0x1f12491c3490991 0x2496396870b0c6a)) (q (w 0x249e42c88e70f89 0x24a62078459085d 0x136a48cc4091231 0xf2a26dc3c30902) (w 0x4fc16045a18b42 0x13fa496c2091257 0x25c051892f82ce 0x24b43c982310a42))) (q (q (w 0x16042b688c1118a 0x11c16d4931842e 0x4e40f587c49267 0xb0415d84d30786) (w 0x24d649684dd09c6 0x10262cf84090a01 0x1dda24bc1fd092d 0x46413949378bfe)) (q (w 0xc5e18b85a08233 0x46614f81190579 0x24d610589350949 0x42249cc39510d1) (w 0x223a09ac0f1026a 0x82c060488f870e 0x1afc2d6884c8183 0xe2c16282c70586)))) (q (q (q (w 0x242c46483028b5b 0x1f6249dc3270652 0xf8c1b847d9870e 0x17f41fe819b127b) (w 0x213a49fc4dd065e 0x39a4a0c0a10276 0xe5c26849438f4a 0x251e24388e2928b)) (q (w 0x252626e87970461 0x243a4a5c47b02ea 0xccc06480cb033e 0x110c21e82d1059a) (w 0x17741808303110e 0xe2c02385990b7a 0x180c49a42cd85d6 0x1dd43bc85950af2))) (q (q (w 0x11ec0ba85b50ad2 0x24d649f86068887 0x39c0b980c90001 0x156428888bf02a2) (w 0x32c1f2493f808e 0x24fc2de888706e2 0x29c2ce85a30b8e 0x120423b833d0716)) (q (w 0xcf426582eb126a 0x1b5c30d88bd0dbe 0x24d61c586e10db6 0x1baa49fc7b30949) (w 0x1b7a49ac20b126a 0x1bac2b688bd059a 0x12ec25784b7116e 0x115c36c86e5126a)))))) (q (q (q (q (q (w 0x1aec22186e308c6 0x1b5c30d86e104a6 0x138a49ac6dd0db6 0xfb43d3494d8f6e) (w 0x32c0648502929f 0x25461e788048a07 0xd8c1b2802905cd 0x14e0ba805292a7)) (q (w 0x5a620d81690831 0x16d220cc2530da1 0x5d420f89558f0e 0x14824abc4050832) (w 0x42c08f80590a32 0x48449349598212 0x11fc4ac835301ca 0x107415c80430342))) (q (q (w 0x15ec43b81b10e06 0x4a43ca850d0f0a 0x15ac2b487791096 0x5d409d820b0b6a) (w 0x94c12c86d10dfe 0x101405087330c7e 0x255e4ab82d505ae 0x12f4404c8090469)) (q (w 0x14e0ba8053097e 0x228e42589411145 0x21c425e817702d1 0xb3c1c580a106b6) (w 0x250413086fe82d3 0x17440b485b30a22 0xb3c02986d11146 0x1d9422e87230716)))) (q (q (q (w 0x1ccc388863f12ae 0xb343a641698142 0x12fc14d876d1022 0x144411982b9096a) (w 0x18fc09d820b1282 0x5de05087330e22 0xb44064840d0599 0xbac3ec88ff110e)) (q (w 0xe2c05084cb067a 0x1dfc297819b0a22 0x22b41bf42cd8a62 0x96437f440d872e) (w 0x15fc2b5841902ee 0x1c8c22b87650eae 0x5de0b4875f08c6 0xc0c1b883c1119d))) (q (q (w 0x132c19e82eb111e 0x10343a644198716 0x39c09980c50832 0x11c1c580a1109e) (w 0x212c2cb87950b76 0x1d9439182f302ee 0x5a43af845708c6 0x20720b4c7570c82)) (q (w 0x1a720bbc7750efe 0x7320b4c16904ba 0x5c40441cd82ba 0x8c426440d802a) (w 0x14c43ba877f046a 0x1036051840d01d6 0x18ca0e6c1ef0399 0x28c3fa82c1002a))))) (q (q (q (q (w 0x7cc0fa84f48833 0x7d61c987a683e7 0xd922bfc3d506c9 0x1e2c16045bb898e) (w 0x18ce20784548ba3 0x13aa3c5c20b117d 0x234264480987a2 0x236c1ba4871811e)) (q (w 0x22b61a287709147 0xdce1b988db01c9 0x16d2467c3d509cd 0x1aec351817b0c4a) (w 0x1a1a312c295052e 0x14444a0895784ba 0x19bc05087d90b66 0xe14167833d0c4a))) (q (q (w 0x256e26185628c4b 0x4ec1ac87a501c9 0x25761d484d08f4b 0xae414d88110dd5) (w 0x1a8c14b866f0276 0x1e142bd841d08fe 0x29c11c85690ef2 0x193a4afc20b02ea)) (q (w 0x10144af896184be 0x29c029495792ae 0x1ef2461c8c300a7 0x156445f47bd868a) (w 0x123c424495f8ba6 0xb2c284856892c7 0xd1404f83630472 0x11cc4b182970cde)))) (q (q (q (w 0x5d41ed84cf1092 0x142634386e30d76 0x13ac284823b0f79 0x142612e896107b6) (w 0x5c435d82630d0d 0x1ef635184211082 0x117434388a50dc9 0x1ef416786d908d2)) (q (w 0x16d44b047bd8d46 0x1aea4b2c17b12c7 0x15b44b2896784a6 0x11cc35187bd0ba6) (w 0x142436e86e31092 0x107448286d88f7b 0x255c36f490590b6 0x193c36c86e50c4a))) (q (q (w 0x1896134846908be 0x5d411c87871209 0x19bc05586250d0e 0x1ef414982970d76) (w 0x1b8c28486dd1012 0x142642484730daa 0x2582312c16f12c5 0x18942b4850d117e)) (q (w 0xb344a047bd82de 0xa54132866f0c9e 0x1b5c36d87bd0d76 0x1b72166c2070c36) (w 0x20bc36f82cd1056 0x1b9417986d90d0e 0x10ac23284e50d46 0x2024246845708c6))))))) (q (q (q (q (q (q (w 0x1b5430e84cf0a12 0x155445f42cd9092 0x13cc0fb849e8a13 0xfa4417c4f70f7b) (w 0x255e21a86eb120b 0x1422461c2cf1185 0x1a8c103862502de 0x193c42486d5091a)) (q (w 0x13441d486d9075a 0x94c35d825d0d0e 0x230c3714509859a 0x94c34386bb0a12) (w 0xea432786d904ba 0x255c37284d1075a 0xe842684509859a 0xb3428486dd0c4b))) (q (q (w 0x81445f42cd84b2 0xdc43bf85b68a13 0x230e19e83590d77 0x10f24abc3d909d5) (w 0xe9443245d58baa 0x258e3e9823292c3 0x259616d80010b15 0x12aa4b4c3e309e5)) (q (w 0xac17245d58baa 0x25ae0ba882485cb 0x32c4b6c1e51071 0x25c625e843c92df) (w 0xd0c1b1497386e2 0x25de19e837092eb 0x25e6031851700ad 0x1b82172c2e50859)))) (q (q (q (w 0x4cc15f42cd859a 0x138c1e0840109ea 0x12b4249832f0dd6 0x15ec30185e7094a) (w 0x10740ba8966857f 0x101410582bf0b9a 0xc0a15fc47b0752 0xaa445b497b85d6)) (q (w 0x25fe3ef878a92fb 0x15be11c856f0465 0x83c0ff80cb1071 0x260e26984dc9303) (w 0x26160ff85fb0f8a 0x12aa4c1c4771305 0xb2c3f049878932 0x103c494842d02ca))) (q (q (w 0x262e0ba81b09313 0x1b8c36c817512fd 0x10724c6c45708ba 0x16d42b4878508f6) (w 0xb343748175080a 0x14ac1e08358931f 0x39c0998139126a 0xd3c30d86d7109e)) (q (w 0x11c1c582cd0dd2 0x79c09c88388a57 0x6d449682c10576 0x14cc286857b1323) (w 0x25f229ac20b0a6a 0x24d42b686030782 0x14ac09985b30b5e 0x59c0b98535109e))))) (q (q (q (q (w 0x214436c804712fe 0x2634372898f0dc6 0x1a1c1a7861b0db6 0x1ba412c86d504ba) (w 0x97c32780a7059a 0xb3c029452b89a2 0x22dc25c887a80a7 0x21ee05382a909be)) (q (w 0x180c2b685af0fc9 0x21ee053887b0c12 0x23f2476c8ed0a55 0x14d4073816702e6) (w 0x23f6053804712fe 0x11dc4c187b3092d 0x5cc2cf89170a06 0x23f429a80e702ce))) (q (q (w 0x29c43d83c312fe 0x148c4bd4497808e 0x125c12c86d48a47 0x1ba430d86d70db6) (w 0x1b6436f8383059a 0x193c12e868711da 0x23ac29586e1075a 0xafc37144978a56)) (q (w 0x1ba44b088510dca 0x1a1c12c86d5059a 0x1b7437083a104ba 0x228411842bf892e) (w 0x15443ba85cb0a57 0x14d623d817510ee 0x1ece2c085591321 0x17dc15d809712c5)))) (q (q (q (w 0x1484283883909fe 0x8ca450c13f0272 0x141c27f85f7012e 0x35c12548eb8a42) (w 0x1f0445e84c7068e 0x25404f866f07ba 0x1b841d0825f0c9e 0x22a2476c4970dba)) (q (w 0x22a611980e3042a 0x19bc1f783dd07f5 0x14cc454809f11da 0xb042bc857b0eea) (w 0x5cc0ce81a11142 0x1b6c3c58151036a 0x1f2c372861b0dae 0x1b6402385350dc6))) (q (q (w 0x82c12f864f057e 0x97434382590daa 0x1b841d082cd0dd2 0x261a1f7c4970dba) (w 0xf7441c8401065e 0xb04496866f0272 0x154c2bd80c10576 0x1b943d985ed07de)) (q (w 0x11c29a86e30f96 0x1b841d082bf0db2 0x97c343864f0416 0x1ba430d86db04ba) (w 0x1b5424b86dd059a 0x28c2fb43ef84b2 0xd923d9c2390462 0x8e2454c0950782)))))) (q (q (q (q (q (w 0xe24074486790ce 0x23ac45086df0196 0x1b9417981a10f6a 0x5440da87cb02e6) (w 0x14cc2a986e3036e 0x15e42bd85350eea 0xaec1d0804700de 0x1b6414d88890492)) (q (w 0xafc1f7820b0dc2 0x1b5c36d825d0d0e 0xb34374861d0c36 0x125c36e825f0c9e) (w 0x23aa1f7c2590daa 0x1b944bd81a10666 0x3a40da87cb0196 0x154c2c986e302ce))) (q (q (w 0x174420c87750a66 0xe242bc857b0a6a 0x1b6416083a1008e 0x1b6c15f820b0dc2) (w 0xb34374861b0dae 0x125c36e825f0c9e 0x97434382590daa 0x1b8a1f7c3ef0266)) (q (w 0x7d429a82f308ae 0x1b8436c83ed008e 0x1ba430e82bf0416 0x1b5412f864f059a) (w 0x134412e868704b2 0x1b741f786df0726 0xafe4b386eb092e 0x6c2166c47b0841)))) (q (q (q (w 0x17fc2a843ef8416 0x125e05a836a8833 0xc1229ac4bb09b9 0x13fa30dc4ad1192) (w 0x39c30ec099014a 0x1b5e05f87c08d0f 0x1b6611988a909bd 0x13421f2c5c707c9)) (q (w 0x12042fd45c788d2 0x11e426e45fb841e 0xe4c1b2447989a6 0x5ac47546db8686) (w 0x1b7e0ba84208dbb 0x13fc04dc09b0465 0x13fe0b6817d0bee 0xde2371c1ff0a41))) (q (q (w 0x3dc08346e587da 0x15362a6850681ef 0xd8c04a82cb0ffd 0x1ffe1ed86e986ca) (w 0x107c20e831d05b1 0x228610782c0863b 0xafc37348a9827a 0x13ec2c282d88dcf)) (q (w 0x23b6239877a9193 0x5ec24385350461 0x101e203840891fb 0xd6c204c4bd0835) (w 0x1e76148879c86b7 0x24d61a6808b077d 0x20524b3c3db12a5 0x15d422a4815843e))))) (q (q (q (q (w 0x25f6207818b0302 0x261e055809f0cb1 0x15d2029c38b00a5 0xe3c3dc4575844a) (w 0x167c0e385068f73 0x4ae09580d6838f 0x1ce44c6c3870e89 0x81c355498f8cba)) (q (w 0x81c35649918de6 0xf1c2d849938dea 0x265641287508b63 0x4aa4cbc4930951) (w 0x4ae13e80918122 0xf0420d85cf09c5 0xd9e1b383650596 0x13d22e7c3d3077d))) (q (q (w 0x124c4b44999893e 0xfc4417496986ee 0x266e15584f4905f 0x26761a580d50701) (w 0xbc242bc17b10ad 0x103c25042f1807a 0x18ce22d86328943 0x18ca4cfc0bd0bb5)) (q (w 0x89c2ed49a1834a 0x1e344b883749347 0x269617589718336 0x269e39f83430e95) (w 0x26a6169817d083d 0x8c24d5c4b909b9 0xf1c3d249ad8aaa 0x26be0ae81aa8f4b)))) (q (q (q (w 0xbd2179c03d05e5 0x116c4be42f5807a 0xdf61ce837c92fb 0x25c21cec2c31191) (w 0xc428148c98996 0xcb6196890e8a07 0x2252487c4591311 0x83c4c2489591ce)) (q (w 0x844033821292e3 0x8461a187b880cf 0x92a109c0a10f49 0xa1413b47a583e6) (w 0x217642e885a8f73 0x5024c2c2851139 0x59c28045458a8a 0x14b4066498982e6))) (q (q (w 0x70c28040cd8a4a 0x26c605383588a5b 0xa1407f88030395 0x2a605485f68397) (w 0x1dd42ff82a90465 0x139c24682989007 0x12bc26e49b389d6 0x27c09d87f4936b)) (q (w 0x14d629a8232936f 0x72a0c1c1830f39 0x1a52003c00b000e 0x82c34241cb8416) (w 0xc3422e82f49373 0x11ec3b449bb8622 0x180c41e49bd8eba 0x26fe2b487790f0a))))))))) (q (q (q (q (q (q (q (q (w 0x197a4e0c5590369 0x3924e1c73b014e 0xe5c17849c58242 0x20644b549c78752) (w 0x1e1c41349c982ea 0x27360ba896b1397 0x273e100816f03a1 0x8e2140c18f0501)) (q (w 0x12043be49d182de 0x260c0a98173010a 0x9c4413823309ba 0x7b43ba85ff04e6) (w 0x274e45a85770af2 0x8e22a6c54d0345 0xf2427140a98152 0x69c0b149d58902))) (q (q (w 0x275e24084e282c7 0xdc24ecc5fb0575 0xa2c1bf49db85d6 0x2776167884c8517) (w 0x1ab218ec4b10639 0x1d724efc747091a 0x1d8c3a587211086 0x12bc25a894a9087)) (q (w 0x12d427e82c093c3 0xe2c4a189b089fb 0x15924a1c4b3014e 0x1ce41f0867b11ba) (w 0x15961e084b51286 0x12d404f89630181 0x12d44d681b69287 0x22be457876892c7)))) (q (q (q (w 0x12d411a85550f15 0x1d441cd87ca8aab 0x21e24d6c7450e36 0x11fc47148798276) (w 0x14c3a349e38962 0x1c6a4f2c7190e6e 0x1e2411a49e780a6 0x12c425a817508f6)) (q (w 0x15a428681b293d3 0xe443b849eb833a 0x25416587e28723 0x12c425a86db06c6) (w 0x1a3236dc3930686 0x1a623f1c45f08ba 0x115c34b49ed84ba 0xe2c4d849ef88be))) (q (q (w 0x200445b49f18966 0x1e544ee4801840e 0xd8c014836493e7 0x27de14487ba93eb) (w 0x25404f87c10cfd 0xf441ec867a93f3 0x27f6155889c93f7 0x1d5a4ffc3f109ed)) (q (w 0x1e241184a019022 0x11cc3b081751407 0x12c425a84e90faa 0x1c941d48758940b) (w 0x27c1c1886f008e 0x5d42aa4a07896a 0x1f2c22e87610e4a 0x27c09d8a0709a2))))) (q (q (q (q (w 0x281e50282970d02 0x1c941e089f10e85 0x123442a89b30ef6 0x11cc42449f1845a) (w 0x1d644f887611392 0x27c119856b0f2a 0x281414382970d02 0x1a7c25a8a070ece)) (q (w 0xd0c1c848498e02 0x260c493439187ba 0x1f2c4f0876093e3 0x14c2508760940b) (w 0x271c1d487430e4a 0x128650284cf0742 0x108c3b081750db5 0x25d44fa87ad0992))) (q (q (w 0xe5c32283dd0686 0x6d40d08926940b 0x82c4c184db0272 0x11c1c5884f125a) (w 0x1cd425788550e4a 0x1e5442580a70e02 0x15ec2b4850d0ad6 0x12d445b87790c06)) (q (w 0x281c2218760940f 0x1d3c4a28a050e86 0x1d6425087670996 0x1c0439a87130c86) (w 0x1a044a187008887 0x1a7c424876d0886 0x11cc2ff89b48887 0x97412c84428943)))) (q (q (q (w 0x215428487248887 0x1dec23988e30ec2 0x155439245098962 0x1c02424c0a710aa) (w 0x1d8442488e384b2 0x1e14284874313c6 0x5bc3cd85690a1a 0x1d6422186b9096a)) (q (w 0x11c42a87248a13 0x12c44a381b70ec2 0x1e1412c87010402 0x14242b4876d0a1a) (w 0x97434f816f0f36 0x12d422186b90eb2 0x260c24085a08887 0x180c284c4dd09be))) (q (q (w 0x1c241a784af0ef2 0x227c37348498e56 0x120c3e286af1182 0x260c26d829b023a) (w 0x24b445a82c109ba 0x1de433d857b0c06 0x1d5c0e588b70ace 0x18c4384872b0e72)) (q (w 0x251e34a84af096a 0x1322502c9e10ea1 0x10c422a83610486 0xe941c982f1081e) (w 0x1eb4035849e8487 0xb8c21384c91102 0x90c1ea84e706d2 0x139a1b0c4d10f86)))))) (q (q (q (q (q (w 0xf54213c36b0856 0x22343e686828f5b 0x1eee14b87ba8f87 0x22fc3a981650485) (w 0x1a540e5871b0996 0xe4c1d083a50e8a 0xf8446e424389a2 0x1e2a440c4e70ef6)) (q (w 0x1c6c3a8888d82ea 0x281e1d083a50d2a 0x1eb2504c29b11c9 0x12121b0c361099e) (w 0x5941b087c30f76 0x1eb6265876486c3 0x1ace35684cb0d65 0x1dea3d6c7ad0e99))) (q (q (w 0x5bc359486d90da 0x1c7c3bd878b091a 0x1f2c428875313da 0x1e2c0b789de93db) (w 0x1a4c3a287190ef6 0x214420b89ed0996 0x25404f836093db 0x110c25a82330462)) (q (w 0x108c2b2897486c3 0x1a5438d84c9008e 0x1ed41f680c5048a 0xbcc4f6834306f2) (w 0x110c26888510f96 0x9161b085690a1a 0x12c438d886d0e39 0x1a5443686968847)))) (q (q (q (w 0x108e25884230f16 0x1c741c4804710dd 0x159625a81750e8e 0xf6c3dac34512a5) (w 0x27c09d85650d2a 0x108c3e187bb090a 0x1d1c265875a890b 0x1d4c26587448eb7)) (q (w 0x1a64265869293db 0x11cc20e81751417 0x25843ad89ed0ef6 0x1e1428684b1090a) (w 0x121612283610ad2 0xf6c34a81750ea1 0x21fa211c42312a6 0x28361f688110492))) (q (q (w 0xe7433d809712b1 0x107c02183c107c2 0x6c40cf81a10db6 0x18c41a784b112c6) (w 0xae40ba891f0e56 0x2724239847d1102 0x72c3a9875110ae 0xbdc4b08a0d0d2a)) (q (w 0x91424283430846 0x4a428687850af6 0xd842b585690ef2 0x1d32122c443096a) (w 0xbcc3b284cb129e 0x31a1cec8510f96 0x13ec03180970272 0x132c0cf81a1071a))))) (q (q (q (q (w 0x16142c187650b7e 0x1c8c18e81b112c2 0x104425850d0f0a 0x15ac2b480470086) (w 0x1d7c0ba823112c6 0x1a743ab820b073a 0x91431f87110e66 0x18e1a78443096a)) (q (w 0x15a42868243140d 0x133c1d0875706c2 0x1b62031c25d00c6 0x15e43ba85ff068a) (w 0x31e25784b50582 0x67e099895113d9 0x90e38f83890e91 0x282c105819f018d))) (q (q (w 0x1dd42ff86d8818f 0x17e20cfc4af096a 0x10e425584a50632 0x24b40da813903ce) (w 0x1d4c02382c10576 0x18c4384872b0e36 0x15442f286950416 0xde41f6819f0af2)) (q (w 0x1f2c17980c70686 0x31e031844310a2 0xc04240858b05b9 0x25c1b784dd0002) (w 0x159443985ff0b26 0x15e42bd817302ce 0xb0427e80470712 0x18d4385871d0e8e)))) (q (q (q (w 0x91625789e10416 0x8cc04a834506cd 0x17cc4da86090ada 0x12c425a824513de) (w 0x11740638063069e 0x25443a8424589a2 0x784475431993c2 0x26a4251860702da)) (q (w 0x17342ca832f0462 0x180c30284010ada 0x19a44da83dd0c12 0x27bc34685f30d2a) (w 0xc64347868b0c22 0x4cc09f813b0272 0x12c425784b5048a 0x117406380630886))) (q (q (w 0x2543d441e189a2 0x17cc4da83670c12 0x12c425a89ef048b 0x1d441ee88bc8633) (w 0x250c33e82c10266 0x15e418c89e10416 0x110c0f08343033e 0x78606384d100c6)) (q (w 0xc6650589e10eb5 0x4cc3a883dd04f5 0x82c4a1867d0582 0x91434b436193c2) (w 0xd0c0cf857906c2 0x31c0f0846d0632 0x110c25884b509a2 0x12842a840c780c6))))))) (q (q (q (q (q (q (w 0x11c0b281b511b2 0x250c424871b0462 0xe8403184b50416 0xbc42078455033a) (w 0x1a5426783a50726 0x1a520cfc0c70742 0xe84031819f140a 0xe4c1d089ed018e)) (q (w 0x1c62031c25d018e 0x2832063c71f0996 0x964344419f8686 0x91612c86f683c3) (w 0x91437c886d0dfd 0x15a43c284b104b2 0x1be21b0c4b50462 0x5d41b0436784b2))) (q (q (w 0x12d40f083671296 0x134422b8063095e 0x1bd426586fa86c3 0xfc41bc436784b2) (w 0xd0c221885105e6 0x9121b7c06306ce 0x1be437f81750ffe 0xd9c1a184b104b2)) (q (w 0xe361b0836f00c6 0x1be437d847b1391 0xe3412c839d896a 0x784031836106de) (w 0xe8412241e180c6 0x18e12e806303c2 0x21f43c283c111a1 0x22dc1c381750ad2)))) (q (q (q (w 0x1c5c38e8723014e 0x78625984b1096a 0x4ec1e088ab0cf9 0x270c39d886f10fa) (w 0x12d40ba87c30ebe 0x258a1b0c0d90966 0x11c1c483610416 0x38408541e183c2)) (q (w 0xf0414b89b10ce6 0x1aa402c84e709d2 0x10744f182d508e6 0x1e140218041083e) (w 0x15a44b181290f2a 0x29c45b81750ad6 0x12d438b871d0e46 0x1cea1b7c4b30962))) (q (q (w 0x258c0ba83610716 0xd86105836f008e 0x7841b0851d0a3d 0x260c0f3892483c3) (w 0x4fc09c81b50576 0x14342bd86030786 0x15a43bc887d10de 0x1c74119838b008e)) (q (w 0x7844a589c30e76 0x10d422b845d0416 0x36425984af096a 0x9241bf436180c6) (w 0x1c6c1b7c3ed1022 0x21441798443018e 0x108e3f8887c871b 0x1d9412180a7091a))))) (q (q (q (q (w 0x90e25984b50e7a 0x29c1c589df0845 0x90c26587370e9a 0x105c25984b50d66) (w 0x108e25a88788487 0x19dc21cc2970fa9 0x1aba242c7410d56 0x4cc45e875711ee)) (q (w 0x29c43e886f0782 0x12cc25a8423090a 0x128602380630886 0x12841c5836f0e71) (w 0x11c4b1816f0486 0x18c221820b071a 0x141a1c6c85105e6 0x6842c4809f026a))) (q (q (w 0x262c18e86770dce 0x1e141e08297050e 0x13a435581290a1a 0x11fc2b5856909ce) (w 0x5d44e4823108e6 0x1d04393873b0e7a 0x104021802f096a 0x11cc27387ac863b)) (q (w 0x12c43ad8175083a 0x4cc185828a8947 0xa2e1f688bd07ee 0x11cc3a989c90ea1) (w 0x1d5c28fc4b509ce 0x21f41e084a30516 0x134423684430966 0x1e142b5884b014e)))) (q (q (q (w 0xa2e25a88b70ad2 0x107c1f982cb1375 0x1d6c251898f02ea 0x256433d43f38962) (w 0x1abc0f384e9052e 0x215c4c5847308fa 0x1d4439583c11392 0xfcc408851f0ea6)) (q (w 0x15ac09484b509ee 0xa6c2b487850a1a 0x1de42bd820b0572 0xfcc500874c87e7) (w 0xe1c07082b90536 0x22dc3bc857b0516 0x10c020831d014e 0x36425a802f007e))) (q (q (w 0xbdc10580630886 0xffa145c4d108da 0xae41bf81330616 0xfb4408829b0492) (w 0x8cc3bc87510af6 0x258c0ba89c30eb6 0x12d4105846d0516 0xe34031844301b2)) (q (w 0x2042145c4d106c2 0x1cda18ec3ed0f7a 0x1cf439c84cb06de 0x161449981b4871b) (w 0x249c483859b03ce 0x29c259884d11ce 0x1c6445e871a87e7 0xf041f983870716)))))) (q (q (q (q (q (w 0x260c26d811d0266 0x24b415d82c109be 0x16542bd86031216 0x1de442587950a1a) (w 0xe3445b856b0ad2 0x105c25784b50416 0x9ea1c6c85105e6 0xb0426f81330782)) (q (w 0x8cc3bc857b0c06 0x11b44a587511386 0x12bc25a83190416 0x14c3ad427b81b2) (w 0x279c3a84319818e 0xa2c1c6827a88db 0x1344031844306c2 0x282c1b7869484f7))) (q (q (w 0xa2e42887cb05e6 0x282a1b0c38b13b9 0xd843f18695063a 0x15ac3ca828b0d2e) (w 0x12d413d8691116e 0x134403184430966 0xd9c1b7824484f7 0x110c42887cb05e6)) (q (w 0x11040f187c48517 0x2224249827100de 0x13cc174803d0536 0x1bdc1f6836f1022) (w 0xa1c33886e7026a 0x139c27483c1052e 0x278c38186ff0d4a 0xb541b386fb073a)))) (q (q (q (w 0x107420f845d08e6 0x1be402981750dde 0x1e3409487850516 0x158c2b5856903da) (w 0x187c34480a7116e 0x9ec37986f10dda 0x12c425784b504b2 0x4d626880630886)) (q (w 0x258a0f1c063010d 0x108c242816f0402 0x18c0f18717008e 0x91c47241e38706) (w 0xa2e4e3827b88aa 0x136420784cf128e 0x4d412c86f303c6 0x25ba0f1c0630886))) (q (q (w 0x4ec11780e500a2 0xb6c2c5851d11f6 0x157c0e881d5003a 0x213447388590ad2) (w 0x245c259879511fe 0x12d445b856b1096 0x1234357401d814e 0x1cac4d6801d0eae)) (q (w 0x14623984170416 0xb6e1c182f70752 0x123438c801d0d51 0x1443918715072e) (w 0x105c1c1820b0aaa 0x59416d8473014e 0x2134165842d0862 0x12d445b856b0f2a))))) (q (q (q (q (w 0x103c26784b30706 0x247445f88c6803b 0x96400e86ff091a 0x10c40b285690a1a) (w 0x1e5442682cb085a 0xe0c25a88b70ad6 0x7620784cf0966 0x1de430184731369)) (q (w 0x10b400e84b5116e 0x15ac3ca884d0596 0x12cc25a81e3116e 0x103c09a84cf0706) (w 0x1461238454803b 0x103c267828b0d29 0x7609a8443003a 0x78e39e84cb0c1d))) (q (q (w 0xb6e1cd83a913d9 0x12841c6c16f12fd 0x90a1cdc9ed0e36 0xe6c1cb80c7071a) (w 0xe0c03181e305b6 0xd9c4a286f683c7 0x78e26781e30487 0xd9e39e84cb0e6d)) (q (w 0x180c15d898307e5 0x212c3ca850d0af6 0x1de41e1813f0272 0x21f4437856b0ad2) (w 0x24ec1b380a7116e 0xb6c1cb80c7008e 0x12cc25a820b128e 0x136420b838300c6)))) (q (q (q (w 0x4d412c801d03c6 0x96409a84cf0486 0x251434a40c7803a 0x133c00e80c71416) (w 0x21c0f0401d826a 0x18c12c86f3026a 0x1cec4f08435003a 0x2342043c01d00c6)) (q (w 0x12c43a8875702ea 0x31c1d481e0818f 0x1e1400e813500c6 0x21f41e088b70ad2) (w 0x21c05381350706 0x31e21a84b3096a 0xaec4c1813907e5 0x27a4105872d0582))) (q (q (w 0x180c2bd85690a1a 0x245c3ca88ff0ef2 0xe0c45b856b1096 0x31c25984b5014e) (w 0x31e0438135003a 0x31c37c8053118d 0x7412c8135010e 0xd842d5868c810f)) (q (w 0x1a5c45b856b0f2a 0x12cc25a80870d22 0x21e00e813500c6 0x18c1b389450e71) (w 0xc644a2846c818f 0x4d426780c705b6 0x1a32063c087003a 0x22dc458856b13e6)))))))) (q (q (q (q (q (q (q (w 0x31c3488a0b0d2e 0x12cc25a801d010e 0x4d4267838300c6 0x484074401d84ba) (w 0x21e14b895680c7 0x31e3ac83df0d01 0x4d639c83df0ced 0x1d0a0f0c7a106c1)) (q (w 0x78e34f876100a6 0x90e39284690d3d 0xb6e3af80530e81 0x239218cc2ab11c9) (w 0xe3619b83679112 0x1c921cdc4af0a71 0xe5c37241e383c6 0xfce4088694873b))) (q (q (w 0x74216c22d04d5 0x743aa444181b2 0x11b611289a28887 0x1e22242c2230991) (w 0x12d43bd823108e6 0xe3c4fc44a18962 0x128e39f874b134e 0x30a267c32f0605)) (q (w 0x13ac1fd80890222 0xf6c108837b13ea 0x2261f68343071e 0x176a088c9bf0461) (w 0xa944724211800e 0x147e00e876a854b 0x110c22082a5854a 0xa9615284428883)))) (q (q (q (w 0x15d22aac8e50885 0xd2c2644565844e 0x25f423687ae8aeb 0x69420788331062) (w 0xa2413b458388c2 0x20c423684c88b0b 0x18ca2c5c45b081e 0x92a2b2c1a50aca)) (q (w 0x16122d5c2ab0446 0x3fe155822301fe 0x103c41885650991 0x132c3b1458588b6) (w 0xfa41fb45bf8e96 0x22241ed839f066e 0x2c44cf45f98c7a 0x18d614b848e8c1f))) (q (q (w 0xd1412084470991 0x75c0ec803f037a 0x18d433f87810846 0xbc41c486330f9e) (w 0x13ac47285f90e42 0x69411683db0ef6 0x743a584430882 0x9062aa851e83af)) (q (w 0x1f43c081d90379 0x1f3c27883fd0296 0x694230804d066e 0x13ac273863d1112) (w 0xd84319875c809b 0x74259872105e2 0x1e54120804d00fb 0x22dc441856b0782))))) (q (q (q (q (w 0x75c39f80a7070e 0x69411684b50e96 0x1bf4221851f0882 0x3c41e6404d803a) (w 0x9c413988ff038e 0x15ac44181ed0f2a 0x1b9c037838b0ac6 0x1c842e180a7116e)) (q (w 0x1cfc14d82ab1112 0x2244088939099a 0x18ec31e804d06da 0x12bc25a87310e1e) (w 0x7406c822d0966 0x110c28f84d9086a 0x25f42b28574809b 0x116c20784310316))) (q (q (w 0xd144fc40f1834a 0xe6c3ae418b873e 0x1de43018583038f 0x7425a818b0466) (w 0x20d20c5c4410886 0x27c165867f07ba 0x1734119841b012a 0xe6c30486030ada)) (q (w 0x110c25884b5137a 0x62c17886330eba 0x7422081a50ed2 0x71c1a1858a8317) (w 0x128c11987790c06 0x110c220801d096a 0x1da40c5836d069e 0x1e8c487418b803a)))) (q (q (q (w 0xe1c0e384b3095e 0x110400e874b00fa 0x180c2b58795014e 0x1f625a88b70ef2) (w 0x21343ae82cb01e1 0x24e4390838b06c2 0x110c00e84b300fa 0x15ac3ca8441034a)) (q (w 0x62c39f84b5116e 0x136026801d0ed2 0x110c3b5831d0b7d 0x1dc200ec01d009a) (w 0xa9400e404d879e 0x1f60a382a6803b 0x199a078c25f0cb9 0x62e00e814784be))) (q (q (w 0x6ba0e3c4b111a9 0x1daa0d7c2bb10ea 0x74078418b8316 0x19944f0865e83af) (w 0x1372120c01d0c92 0x12c03642a5927e 0x12c425a881a8097 0x7c04e892e854f)) (q (w 0xc7625a82330462 0xd8632d84cb0cc1 0x115c20782f104f5 0x11744ae439b90aa) (w 0x107447686588847 0x1e142118655038e 0x12c425a82310ad2 0xe6c32f8899003a)))))) (q (q (q (q (q (w 0x9020e3c25f003a 0x75c12f81c70736 0x97c1b041c78316 0xdba0e3c01d038e) (w 0xfb44a284f30892 0x1f4c15c4241872e 0x2264099823106c3 0xc2c42a83ff0416)) (q (w 0x19441b7829b05e6 0x251412f88110c92 0xe5c1f6801d096a 0x62c0eb81c70482) (w 0x1d40d741c784ba 0x11b40078141019e 0xb840b281850a8e 0x1fec49486b50b46))) (q (q (w 0x260c08e84730906 0x22d416084dd09b6 0x1de4286857b0c06 0x18f438787310ad2) (w 0x12d42b3801d0cc6 0x1152067c20b095e 0xc1c00781a7834e 0xf4c26483f9069a)) (q (w 0x10c4170846d07d2 0xeac067823102ca 0x1d540a4840f0c7a 0x12bc25a85670cfe) (w 0x167a067c01d0cc6 0x5020d7c4db1306 0x260c022811d112e 0x6d445a82c109b6)))) (q (q (q (w 0x1de4286857b0c06 0x12d42b3801d0ad2 0x1f2022c20b095e 0x11b43d5407d850a) (w 0x20aa0ebc40f05c6 0x79c1894307879e 0x180c45a898309b6 0x12bc3bc80450af6)) (q (w 0x6be25781ae808b 0x68c29080750369 0x12bc25a88c10232 0x15642fe81ed0a96) (w 0x68e30485810582 0x68c1e0807d0dcd 0x6bc30185af06ae 0xc1a03ec20b0966))) (q (q (w 0x7433183a303ae 0x265a0d7c7550b7e 0x13cc23981d7865e 0xf441f484e707fa) (w 0x2022183c5690b2a 0x1e4c35a80ab11be 0x1b9c2f78307108a 0x82c47282ab0562)) (q (w 0x1d5400e86630c7a 0x50403a8962860f 0x260c08e85a30a8e 0x15ec30188b509b6) (w 0x1cc411884fd0ef2 0x159c105801d0e1e 0x33a0a0c4af096a 0xc6437340cf88b2))))) (q (q (q (q (w 0x1f41aa84df0346 0xc7404a809d0a02 0x1c841c280450466 0x5cc0b386b5019e) (w 0x159c33f814102de 0x1cc425784b50416 0x198c31e863b0e1e 0x1da43aa8435003a)) (q (w 0x1a6c0d7873f060e 0xe32022c74b0b7e 0x11243e7407d8c7a 0xeac03e830d0622) (w 0xb2c167803f0e42 0x1cfc10582a712c6 0x1d5400e86630942 0x1143f4875d0b7e))) (q (q (w 0x1da203ec22d0d36 0x1143ae807d13c2 0x71c37e869b0316 0xe641a4837a808b) (w 0x34c0c5875507da 0x740e38663008a 0x1f61f08496808b 0x198a067c3d50f69)) (q (w 0x71c022801d04b6 0x50623988ce808b 0x1fda0c5c28709d1 0xeb43ac41898312) (w 0x6be19783048347 0xffc0e3c30b05e5 0xc1612c8044854f 0x1d2a183c86b09b9)))) (q (q (q (w 0x95c022430d93fe 0x76182801d0cc6 0x1ae2022c8e50ea9 0x2da182c6810872) (w 0xcc2a640b785c6 0xc4e1a4837c8067 0x1b4a18ec3f11059 0x104c0d3437d803a)) (q (w 0xe3610088ee834f 0xe6e0ba82cf0fc1 0x18ba054c0a90461 0xfe60188035110e) (w 0x2a2209c3290b1d 0x4f428344399312 0x8041604441826e 0x9d40f781aa8887))) (q (q (w 0x57413a44478496 0xdc025415d8496 0x12e0ae8446806f 0x26ba03ac0750a89) (w 0x1dfc3f2415d83de 0x88c02541ef8eea 0x82610485068097 0x26a223c7930da9)) (q (w 0x280a04dc4390436 0x1ae221cc4bb096e 0x1e4c375800713a2 0x1ac416786a8892f) (w 0x128e246818a8943 0x8fa03cc0790a89 0x64c2ed44b1831a 0xcfc43e4187830e))))))) (q (q (q (q (q (w 0xa5414b86a08327 0x8ae115878e8967 0x64a114c2290991 0x13fc0544193813a) (w 0x15fa054c5210a0e 0xa1c27544b5868a 0xbb62c682ec899b 0x15b4160809b0411)) (q (w 0xbb444342098b02 0x1c14426865285db 0x8c2163c2c70586 0x86c0c944db8bee) (w 0x11c0b388948327 0x5405381750086 0xf3647f83cc89e3 0xae207ac33f01e9))) (q (q (w 0xcfe100816f0fe6 0x13f63ba891b0465 0x25e2020c04101d5 0x1dfc30044ff8026) (w 0x151e48986008a3f 0x152e44388db01cd 0xdea2a6c1bf03a1 0x1021a5c34b01aa)) (q (w 0xc40664041814a 0xdee09f8520819b 0x155619e838513b5 0x1e7a204c40906b9) (w 0x260c27e45658f22 0x14dc07244fd8bfe 0x5dc16884fc8a6f 0xe2c43d83c3014e)))) (q (q (q (w 0x10c023886285a3 0x159e01185f68087 0x3ee07d83d30229 0x38406f89090085) (w 0x21743c54043805e 0xb0c164841a822b 0x236446984528aeb 0x160e0a888f08aff)) (q (w 0x162e45a87d30b69 0x1e7a2c6c1391241 0x14de09d80a10a6e 0x54429085030d0d) (w 0x16042888559125a 0x16fe1ef880e8b1f 0xafc3e182871011 0x214a2f7c0f30b6a))) (q (q (w 0x18ce04a85f9870a 0x17dc475858d1141 0xdee09c837a8c6b 0x106c04c80a5080d) (w 0x19861c582cf06b6 0x1d202ec05d0bb5 0x87c44e4075805e 0x12e42a346878506)) (q (w 0x18d610c86348a8f 0x8c40e87d91085 0x22dc2da863502fa 0x180c2c0856d0b5e) (w 0x1cc431d870f0c12 0x2840724635814e 0x4f416046d98276 0x1b6e0778276827b))))) (q (q (q (w 0x27604e821b0465 0x60a0c4c40f0311 0xd420941838442 0x104e2658554806b) (w 0x269207dc28501f5 0xb2420345558996 0x101e03884fe8593 0x13c203cc32700f1)) (q (w 0xbc20344f1805e 0xa24143866a805f 0x62622d8188880f 0x102616a847d0811) (w 0x45227fc0790959 0xf04447411582e2 0x1bee0d2824a8dcb 0x229a2a7c54f0bc1))) (q (q (w 0xcbc1fb470b8536 0x1c7e27184ad0782 0x3a0d3c1a70bb5 0x2c4007402b8056) (w 0x15ba39ec36513ea 0x1d6e3d98989012e 0x15fa2aac3890aa9 0x1e2c0da8165033a)) (q (w 0x82c2078457008e 0x102e205843c8aff 0x1e2635a89850cfd 0x14442ac881f01cd) (w 0x45c07d805c8f1f 0x202ec007050a 0xe2c42780410132 0x3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67962460569664718479803338910710571014),(3,102815948365981),(14,974901),(21,887299847174111366),(23,23576857594766550171230217),(25,30830486299435568262791184),(26,3763460089245669244944),(27,905319193217540233),(32,84628054382809525573066757),(33,56493914026245097105397045890795118601),(34,17114792126),(36,9740205152083120300036),(37,8486358061202237882518),(38,8449622214436684710089),(40,1044962122311188671),(41,3726625148993387438105),(42,66498742336053757865033852),(46,614086269680311599922058338452),(49,84628054283725385901481992),(51,105564995944616),(58,23575750731575332442406921),(60,24482445096286304323436550),(62,9335025395927688126617),(67,16979959965),(68,77078356066362034874646680),(72,117658147291287),(73,7859114700806403817619),(77,119997251088368065889673222),(78,169330495365139),(84,51177326554227825285614408649511403526),(87,1116992224263118997),(89,959366237305086086),(91,8449581680390569140357),(96,1441187617638162457),(99,139654957080604),(102,25994783020972103023345680),(103,1139536064547561672),(107,963857191877664914),(120,16711942168),(121,1387155418434150425),(122,10404346509172259651611),(123,5760902543149836466032835997876236),(127,140204712616093),(136,4612172462716038299684),(138,267425576998862699805442121753),(140,96725650673923516201844767),(147,10805829785),(148,3514653),(149,9408803350727875559575),(150,860289793879400594),(154,1139532215987372060),(158,1441187618107924497),(160,16980287597),(163,17047691288),(168,1333091880732483592),(174,126455314186407),(177,8523413673437543301283),(180,76171514163677233965932569),(187,15384967403578830790681),(191,1393944955633994611036657415230009262867529732),(193,959366238043398301),(195,1117018613817319570),(196,1139537714687090857),(197,139104060137645),(201,414379549934395411),(202,1026919682631073957),(203,1026915284316102803),(205,3383639),(207,1148554809278390485),(209,139654688612505),(211,9150630022680369315972),(213,1035923583082487970),(215,12102005413058997420040),(227,128108541386951),(229,123156577132593),(230,11544125607),(235,1657456068538499120),(240,93393246190384046278090777),(241,76775202215699647589425177),(246,3383611),(247,15384998937023700443156),(249,17114194087),(250,1121518367436087494),(257,1148522370127544364),(260,589382020818824303714407374620712511971334),(264,9150427328808548974724),(265,309511609325692414002767011862),(276,124258908332195),(277,15168135315),(279,160950945412883540674370338836),(288,1148554809681125591),(289,1144051210186719272),(290,16711942208),(317,9408884439714182734022),(318,140200283291802),(320,1031427131153162388),(325,77078208523943439555633369),(338,563017031013466160),(339,70428415508258032266567840),(340,208915598639155),(351,16711630906),(355,12544740816812287483957),(356,30529029751918534737313796),(358,1603350193599184932),(360,8458074315425119599540157458620422),(364,11953868503918762827780),(365,623990696393527666154492207129),(366,11953940565911115702276),(370,71335183677961896250114213),(374,7951551351285401217082552576704534),(376,14362935495),(377,15436677319),(378,15436792007),(386,1144053408941309980),(387,4612235516962333802532),(390,140204377096278),(393,127008023060633),(395,32039965692532287261392924),(396,17114603707),(398,140202229817542),(406,2251535652839837332216208691347460),(410,1513254010118275088),(415,19647332203718386087362580),(421,122060287959187),(429,881516070650809631075870474260),(432,1391648023146528800),(435,140202833215622),(439,1148541614534877382),(441,2393557092557860895820887300947988),(445,118477608307068424572575750),(446,17047126135),(454,2398315445104255696916),(456,8449622213886928822429),(461,250090487439994165207266304020),(462,9408960997608574828742),(474,121510532145350),(475,995399983871516850),(486,7059120378777627264935291200438292),(498,26307452958),(503,1333101226581344292),(505,1148536115231522856),(508,12618536781614682906631),(515,1139514622123278364),(516,107606942186586264648130580),(517,13208400242012389695558),(518,217903139613398485610763853829),(521,12618036868861838139465),(524,3121449),(529,136904701649097),(531,76473155304808919395377300),(534,1116998271979683893),(537,1062975421308764229),(540,554002134572900388),(543,13208400242012121243686),(544,119686534126683053747314694),(545,1441187617906696224),(547,11364059142792415715348),(566,16644464772),(570,118790096313828094459265060),(572,208915598762029),(578,15168323771),(587,93096659790488945385873428),(589,1648378493627318318),(592,8412616112100734443564),(593,139103590375597),(600,6936791021115491385477),(601,1139514620110077996),(602,139102718173332),(609,15237560108916392214578),(614,139102986395821),(615,12102005413058997436424),(621,119997251088368065553940484),(624,4612172462718655553572),(631,1139536614571606189),(632,462798642244627895361276308359814018441225),(637,14351864145614343290884),(638,8458074313309425596705915132755972),(639,7464194143701107442617580316196870),(640,14647012050793696116740),(641,1764762774112797123438590556241924),(642,1806001729926955074),(643,14610172612439680614406),(644,114852565098893538247589916),(645,11400650846886330859556),(646,3481897),(647,11400650838089163898900),(648,3547417),(649,193140408490553001469529890820),(650,3252489),(652,3219725),(654,3350797),(655,15385138550811373772820),(656,14462598659850004201478),(657,128452168759698135313883144),(658,14794640053176776130566),(659,15089787958356128956422),(660,3481959),(661,13135468948546837192740),(662,982944340645534065972954054660),(665,3449113),(666,14020912673431214268436),(667,309521885305853113591891435542),(668,208915598884965),(670,3416349),(672,17114603679),(673,3547421),(674,193132549993065123368197554182),(675,56494705144215066850977510645978857492),(676,990909029164671124),(677,2393542236975084175330592359088136),(678,11068816619138860818468),(679,3006759),(681,3449129),(682,124825649622825273663889430),(684,3547433),(685,3416365),(687,3481901),(688,3547437),(690,1445724208050642973),(691,119988433544700833395154950),(694,3547445),(695,119997251088368065889599494),(697,3350847),(698,195720318328899),(703,7464659669911227359272499897770009),(704,3547457),(705,89471357796391453502808072),(706,1040457422299873449),(707,3219805),(708,3252549),(709,25692072022792768911081497),(710,119686534126683053747281926),(711,2654348134145354124675327734237716458610767945995382734852),(713,3449161),(714,3481969),(715,3514697),(717,1751958534398509122),(718,1769972932907991106),(719,1783483731790102594),(720,32039965692530637859733532),(721,1837526927318548546),(722,3345258794723617902105299819091628498043928580),(725,140200283259030),(726,6641210712640435986440),(727,3449173),(728,37783433264874648796110868),(730,1387155418031357977),(733,990910679572963476),(735,139103321940125),(736,139648849559684),(739,136903694819497),(740,864780198695960640),(741,3416421),(742,3449189),(743,1013431976043192474),(744,2398292924906760044552),(746,35667370426252419813392432),(748,3449191),(749,136350314676356),(751,8523395679932774949014),(756,729666712316706840),(757,123156175143044),(759,6247608630848637892705410873729049),(760,119697676230353639839383581),(761,1026913082406707240),(762,140200350539946),(763,14647012061241271173124),(764,12544240881519320178708),(765,309517955927918916181304786950),(767,3416445),(768,12544339963460102823956),(771,563017030879019056),(773,131403183644834),(775,1117009816449163413),(781,32644244116880067526000648),(782,118780098020886115820675078),(786,136904768757973),(790,954858789118541908),(793,12544457061998149673033),(794,63309513747865247848694630121182838809),(816,484618584875987557671311606584809546260486),(835,104466155479197),(857,1035945573583085612),(861,103065279977135281921474630),(875,8302007727800892956829),(876,84628054382822719511273494),(877,855787295844220955),(878,3434420939639401343435736071774076892465905668),(879,13134568224770857803817),(881,118477608307070073638617094),(882,12544781313474604245012),(883,1523770),(884,544758907139085297784979890212),(893,1040435979473985686),(897,195720251220004),(901,1441256888481456169),(911,940945659334328305849627148336),(926,66498890031626627358892166),(941,119997251088368065889640454),(951,175926223028269),(952,8449599696438547857609),(953,1013405584475791494),(954,3416373),(955,208915598770235),(956,3449141),(957,139104060448981),(958,262466865186185459019685085188),(959,3416405),(960,9408699769036628918428),(961,1950094376940470304),(962,3481957),(963,2924853),(964,9150440847305420931100),(965,10920801290145732263961),(966,3383655),(967,8782753829396547554076916409597960),(969,169328750534676),(970,3514709),(971,3121461),(972,1387164214124494893),(973,1387137825644060713),(974,7859128224800969097373),(975,1711436586065502237),(978,1148522370530926742),(979,999917878962200774),(981,15168348338),(984,11585253403306211369010),(985,119997251088368065554096134),(987,209461327560736),(988,7010605019008093888666),(989,139102516519069),(990,140203169398975),(991,16980287676),(992,8302007727800892760212),(993,1026915284315185189),(994,262466865186185465617560240134),(995,139102986346653),(996,125908175700131),(997,136904701681880),(998,1026915276597567525),(1000,37782658411531216999448588),(1001,2629941),(1003,2531629),(1004,12544177830023884120084),(1005,120960776315028),(1006,37783433354926297895436300),(1007,1337615822130282521),(1009,1121524415822626856),(1011,139102516682925),(1013,208915598639163),(1014,1711436583582261277),(1015,139102516633773),(1018,2398315446753187594260),(1020,6936791021115491508372),(1022,196266382622740),(1024,25692071982258723265708057),(1025,1878069770264682516),(1026,1148541614803320992),(1027,136904768659657),(1029,139103321890973),(1030,139103321948317),(1031,139102986395805),(1032,140202833797310),(1033,1387141124380196884),(1034,855786745685713050),(1035,8707908163813708046537),(1036,196266382737444),(1040,837765198806908986),(1041,139103120826522),(1042,1603340847884836900),(1043,169328750534692),(1044,17114579137),(1045,120960776315076),(1047,17114644695),(1050,120960574849172),(1051,139102516707476),(1052,23576378033472625478598662),(1053,9335174021313602289812),(1054,14021128846213328445476),(1055,4612235516959917588528),(1056,881488572200419183259267137589),(1058,1387141124380270633),(1059,2629913),(1061,3514649),(1062,102761941677051505598177305),(1064,136904567357641),(1066,136904567431369),(1067,1603338098971156525),(1068,1261056275853246471),(1069,13134568224771998818340),(1071,1441187619047448601),(1072,8449455562006669402260),(1074,136904701575369),(1075,26598323548540835505274888),(1076,1040455223477985481),(1079,26598323611591230288461832),(1080,15167824019),(1083,10920927384338698674184),(1085,4612100397977322299417),(1086,27808540860944495759736852),(1087,9187491980683735875734),(1090,17114570942),(1092,140200551514246),(1093,5756068744873541566485),(1094,89464237222583958740738073),(1095,12544200349122673451028),(1096,136900472373288),(1097,1121515617112473664),(1101,999917878962077849),(1102,855787295844221085),(1103,104466155413661),(1105,84931392655893696445202454),(1106,13134568225872583958569),(1107,1441187619047579689),(1108,175926222757905),(1110,1031445275444158665),(1111,138553028739158),(1113,136904701567177),(1114,175926223028265),(1115,1387155418031472665),(1116,1878030185027444777),(1117,17114316911),(1118,9408960997608910413984),(1119,10920801280799883427865),(1120,1441187618846269481),(1121,292182262422707962826025648148),(1122,1441187618846138393),(1124,124825649622825824359596054),(1125,136899398631448),(1126,1013431976714305617),(1127,16980476117),(1131,1603389776018030628),(1132,1121526065091354788),(1133,2810137),(1134,1008892082800304153),(1136,963857191877664917),(1137,17047691328),(1138,17114603710),(1139,1531272257522393108),(1140,37480611536674782240587804),(1141,419240837358325359305714266051415610802180),(1145,11400619322788585160774),(1146,2398342471100536193044),(1148,89463204114834492072730649),(1150,14020912673430744506413),(1151,12544182333624451440660),(1152,1391638675888308232),(1153,22064851779034120169136148),(1154,17114644705),(1158,103366241058964),(1160,1333091880732508165),(1162,1333156202632519718),(1163,84628054292737532555853841),(1164,1603340847750127651),(1166,105564659392553),(1167,10920927381589449711621),(1169,15168364722),(1171,3791507817615213391808791284992709226062315536),(1173,1441187618107891729),(1174,1441187617638129681),(1176,8782476496976976179004525519249414),(1178,122060555853971),(1179,229256563884091),(1182,103371385356380809277882438),(1183,209464347951152),(1184,84627943648315082530856985),(1186,136904768757975),(1188,4612235516959112183844),(1190,4612172457769041264672),(1191,9408852906269715636422),(1192,1148541614534860960),(1193,8412706208291128754376),(1194,1607831799772512281),(1195,16980082845),(1196,25942680003083386629978382538154258800297690316804),(1197,11400637341584805478450),(1198,136904768757961),(1199,13171304057792448725017),(1200,136904701550793),(1202,2028429149014349121198275170451460),(1203,76472970819351584565772488),(1204,846828060246132089979331461142),(1205,13134568225872584024105),(1206,23576378033470976211156998),(1208,7707625157974313791026465851293702),(1209,7261949424761539638131368288510022),(1210,990910679707459780),(1211,103367511432038939215175750),(1212,1582216129874555527191914881269764),(1213,99135717634043377827258376),(1215,25692367184208747146018841),(1216,1764762773811192965933024718020614),(1217,25502392427),(1218,855786745484386461),(1219,954846687443263509),(1220,119988322805682997972582406),(1221,10920927384338698674214),(1222,1008923970248548377),(1224,954868685662224433),(1225,963875884916981809),(1226,13135108724348792135716),(1228,140203169136814),(1229,17114710203),(1230,122060220711059),(1232,127008962560169),(1237,208915598770259),(1240,102762089264516544363667481),(1241,76473007690308537896304796),(1243,2398315446753187569689),(1244,810740296265924657),(1245,75263602228335191608819848),(1246,138555109965933),(1247,1391681011582804004),(1248,1950085029682266120),(1250,84628054283725385901482004),(1252,3984960646211776692265),(1253,196266785415204),(1254,3984960646212179370025),(1255,90673421260580225223573545),(1256,1387137825308483604),(1257,170161455769596328516097280782108167839750),(1258,208915598516253),(1259,208915598639181),(1260,6490680591124462454579302588727302),(1261,846786653983331405525146026057),(1263,9335119972063175688236),(1266,564565343267803042475728511001),(1269,1391704096830160904),(1272,34714455394429716437219312743494860967822626029584),(1274,990910679573217413),(1275,139102516633757),(1277,16980353052),(1278,1148521271623303325),(1279,17114521790),(1284,17114603583),(1285,1035945573314650152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209a04cc1cd0495 0x5d448080fb82ea 0x117e22f84d0839b 0x3ca02ec60f00b9) (w 0xc3a0f0c33d03c2 0x5d411c460f91ae 0x2ce20880b28f23 0x1f623c4c21d0f11)) (q (w 0x1323d0c5b50046 0x1a6a026c39f098a 0x1ea610587a3849e 0x1eb61ed839f1159) (w 0x17a600480030bd1 0x8c23d7c0ab0471 0x5ae28085f702d6 0x5ac05681790471))) (q (q (w 0x85c4ad87928f6b 0xb96172842e8f9f 0x275a217c5670b69 0x94c3ae45678786) (w 0x18ba3f0c8610fab 0x1f9632186311022 0x1e223f4c2530c75 0x1fc614d878984a6)) (q (w 0x24b23f9c56712e1 0x1f123fbc917108e 0x80c35c47fb91fe 0x14dc25c82128fff) (w 0x4c19289588427 0x150c075810b00ee 0x138c30085b30a22 0xc41e380a10f3e)))) (q (q (q (w 0xc7c4ac43258426 0x42c1af80770026 0x14442a185af01d6 0x28419286090c06) (w 0xc61098031078e 0x1dfc2ff86010f3d 0x28401882c10af2 0x98c3414031878e)) (q (w 0x20543ff42138d6a 0xf1c29e810901de 0x38c00b8048864b 0x1454150805f0242) (w 0xb0c282859f0ae2 0x42429f85af06ba 0x84c40a856701de 0xf1c050826d0536))) (q (q (w 0x1e7c25c84d30416 0x15e416085310716 0x2840188387064a 0x20e2024c29b0fe2) (w 0x424085811f00e6 0xb0402486090a86 0xe1c3f283250af2 0xf1c050829b0062)) (q (w 0xc92018c26d0fe2 0xf1c050877f111e 0xc40ef82c08093 0xa6c3f880490af2) (w 0x138a024c2070063 0x94c3b540738916 0x84e408874a83bf 0xa82161c2530e1d))))) (q (q (q (q (w 0x253202fc06100be 0x15a030c3c30916 0x6c28e857300be 0xb0c0e981d10b46) (w 0x9b414d8275037e 0x94c33f405f843e 0x17c192c2830543 0x17fc23c80610906)) (q (w 0x12416085790ab6 0x120c4a6405f8062 0x17c1e380310092 0x1260f584a48063) (w 0x15a02fc3bb09ed 0x1860e981d10036 0x1842ad85e50091 0x24fa024c59b0a2e))) (q (q (w 0x1221afc1eb0906 0x11e42b382c303ca 0x120c3f4883906be 0x4fc09c813b04da) (w 0xd5a024c031056e 0x1e22161c3c3063e 0xc409d829b0092 0x1261e180728063)) (q (w 0x1322039c0bb0961 0x5c43e840bb8772 0x16c425788c286af 0x1a1c33a80a1078e) (w 0x2044394833d070e 0x1cac39a832b0652 0x1fea018c29b0062 0xd7e0e281c30c3a)))) (q (q (q (w 0xd7c0e982c300c1 0x158409f837b0a32 0x137430185af0c12 0x81c26e87b709aa) (w 0x1d2c19e83870906 0x1c3c26a86b51022 0x18608287310c76 0x218404a87f70f89)) (q (w 0x13644de848108ee 0xb0e398863b0e1e 0x10c3c780a50b1d 0x180c2d783870c0e) (w 0x137430485810582 0xe1c3d182c30416 0x18414888110e96 0x18ec38786e709aa))) (q (q (w 0x10e3aa821d0e62 0x180c2d7888f0619 0x19fc05087ed078e 0xa6c12986e70086) (w 0xc4373829f053a 0x25c4495403183be 0x10e4c185670f8a 0x18619489770e51)) (q (w 0x29636389e50d25 0x48608e812106e5 0x16bc45b842f0fb1 0x29c30486030ada) (w 0x180c09c89f08587 0x15ac3bc80e50f2a 0x13041c088b7018a 0x21ec1e180a70676)))))) (q (q (q (q (q (w 0xc3608e89c481cb 0x10a1afc60312e1 0x15e2021c57b0c06 0xef424243819006) (w 0x48c090448584fa 0xfe446d88588247 0xb1a1fcc38706da 0xb1600e82c50d76)) (q (w 0x13e41fb8449038d 0xfb41cb8945073a 0xcae1958060838f 0xe7631d87310085) (w 0xc4224ca090d91 0x273c3eb85b48917 0x4fc4b644af82de 0xe3425784b18272))) (q (q (w 0x1a52257c483014e 0x159c27e44c184ba 0x13e62bc81730bfe 0x145610582c10fea) (w 0x1abc28a898511b9 0x1b9c11184c1095e 0x1c2439580a70536 0x282424587550c62)) (q (w 0x3cc3bc80428a33 0x1464021c29d053e 0x122c39587090c62 0x2614340448b9412) (w 0x12bc28a86b90276 0x190c111825d0d3e 0x1dac05387130e6a 0xa6c01886d30dd6)))) (q (q (q (w 0x1b4c38980430916 0xc424586430e6a 0x1d1414d89fe8063 0x122e12987548087) (w 0x1b22257c1710361 0xf643e345158916 0x2ee0af80ba8a33 0x1120afc1f30356)) (q (w 0x127a0d5c29b04a6 0x2214275453783e2 0x6ae0d584488a7f 0x57e27b815f0495) (w 0x262224c4230d81 0xcdc20040998122 0x23943ab45718752 0x9aa2b9c29b0062))) (q (q (w 0x1120dcc24b0372 0x2824021424b8536 0x9ae0b784c08087 0x57c305844f0909) (w 0x14fc12e80bb050e 0x13dc27a82230b56 0x1dc10085128177 0x70c0bd896480ef)) (q (w 0xbc03b81d303aa 0xad40e78299020a 0x265401a402f845a 0x1abc2788917091a) (w 0xbc472825d0d2a 0x13ac27382f908e6 0xdc403087d911fe 0x1e542af87850782))))) (q (q (q (q (w 0x1034437819b1096 0x158c2b5856910fa 0x1b9c14e80f3042e 0xdcc06280c90176) (w 0x7409083f906da 0xf8c19e82c5014e 0x92c14d857309ee 0xd3c0d58043070e)) (q (w 0x34305402f81b2 0x4bc143827d01ae 0x13d405d853f0122 0x97402a403589ee) (w 0x85c43e83c100ab 0xbc09980350dce 0x29c018834f01b2 0x92c14d85730356))) (q (q (w 0x10c1c3833d06da 0x1daa021c1df005f 0x10fc3b34061805e 0x22cc0f581e70ec2) (w 0x245c39280cd10aa 0x14c418686d91282 0x1cd40c981ef0bae 0x97434f80a7003a)) (q (w 0x1d3c02186d300c2 0x79c4ac4077805e 0x262c42b840900e2 0x1e140858877123e) (w 0x15a409487950a1a 0x1d843b387910ad6 0xe2c39288551166 0xf04063813b00ee)))) (q (q (q (w 0x82c05387350c86 0x1843ac825d0d3e 0x1db43a780430da6 0x1d9a03bc02f0062) (w 0x1d840f189cd1166 0xd3c143848d0dd6 0xbc34f80310eda 0x215c3b340bb88e6)) (q (w 0x1e1442a88b30ec2 0x16d44bf85690e4a 0x139c05d86b902de 0x97434f807709d6) (w 0x10c36980610eb2 0xbc018876d0e9e 0x4ec050810880ef 0x31e10b887c8177))) (q (q (w 0xf0436986eb014e 0x13a427382950512 0xcf4018802f0eda 0x152066c077070e) (w 0xd3c06c88010266 0xbc37582170062 0xa2414b84e50d72 0x1db428c86d312ae)) (q (w 0x1a0406680610062 0x5bc34f4055805e 0x16d40c586b904ba 0x16cc10b856d0dd6) (w 0x10c36989b110fa 0xbc3b684e70782 0x1dc1c3833d0062 0x33602a80a100c2))))))) (q (q (q (q (q (q (w 0x150c37586db0175 0x21f42d98215042e 0xa6c27583c11362 0xe1c19e80310eda) (w 0x1b4c02a80a100ee 0x1a7a05dc02f0086 0x4ec1c6812184ba 0x1db437582870d72)) (q (w 0x1b4c05080610062 0x2ec01780550086 0x1a7c278841c825f 0x1b6406482c904ba) (w 0x1e543c283c50ec2 0x1034437848d1096 0xa642b5856910fa 0x9b414e80f3042e))) (q (q (w 0xdf409180bb025e 0x33423980430da6 0x1db439a8643056a 0xe1c19e8031005e) (w 0x4ec082806100ee 0x173a017c0550142 0x87c4c240318692 0x16c04081da8087)) (q (w 0xf0435a818f07fa 0x137c2398483137a 0xaec2bc85ff09ba 0x222426a87730416) (w 0x27f410986e70562 0x19fc3d1863d043a 0x156017874b07da 0xaac021809904ed)))) (q (q (q (w 0x10ca021c21d0bea 0x25405787d90822 0x26f435a818f0fc2 0x137429c84730906) (w 0xaec2bc877f0bfe 0x135433f802f0416 0x1541b680430dce 0x1e8c10e80d90eaa)) (q (w 0x20fa021c7690cfe 0xa4435a82070906 0x19fc14186e709aa 0x10e0218769005e) (w 0xcbc44783c107f9 0xdd418183e301b6 0xcf426582eb0826 0x11fc08a40558266))) (q (q (w 0x10e129804280c3 0x16bc426842f116d 0x14c4072858d0ada 0xb440ff86090c06) (w 0x18ec3a587f307da 0x4fc09c82bb0e62 0x1de1c5802f057a 0x1fcc040c2c30b19)) (q (w 0xfe409c873103fe 0x1dc04cc01d014e 0xbc15e82bb0e42 0x13f203bc70f05e6) (w 0x5dc42c80230e62 0x16d42bd85330716 0x15e440183c30eea 0x1dc39080af814e))))) (q (q (q (q (w 0x222203bc6cf0e1e 0x4410840bb8296 0x3cc0aa85010dce 0x1de43d9809d116e) (w 0x7fc35a839d0b1a 0xaf415d876f0272 0x18ec3878731005e 0x5e41088202819b)) (q (w 0x1b9c27e82ab0022 0x17fc2da80f30ace 0xd2c06685790eea 0x29c3a583ed072a) (w 0x4631d870f0e62 0xbc15e80990575 0x1e8427e40998e1e 0x2642bc87750efe))) (q (q (w 0x441c3887b0786 0x1cc4387863b0cfe 0x1dc3678011814e 0x25c40d2863480ef) (w 0xf0c09c81ff0d36 0x21ec15e82bb116a 0x44390838b015e 0xbc398870f0c76)) (q (w 0x4603b86cf086a 0x16b203bc39706dd 0x57a04cc68b008e 0x26e2057c8b7042a) (w 0x33601782bb04ba 0x6d400081a106f5 0xcd2000c04702a2 0x12b41aa8353122e)))) (q (q (q (w 0x11ec20284e30836 0x436088550d96 0x169c12e86851372 0x159c4c1859d0b46) (w 0x17fc29985530b2a 0x15e42bd857d0b96 0x1afc30b86c3019a 0x1b2c23d86608003)) (q (w 0x1afc30b86c30afe 0x154c2ca85670892 0x15f43bf85cb0bfe 0x1a1445a85790af6) (w 0xbc00086cd04ba 0x37426783fc8003 0x1644209837507c6 0xbac19e81330b6e))) (q (q (w 0x2060408970819b 0x1cbc31c874903fe 0x1a4a06ec1390e1a 0xb4406640e5916a) (w 0x3941fc88b50d1e 0x1dc1e083c301ba 0xe2c04c82f310f6 0x974053801d05ee)) (q (w 0xbc15d82bd0002 0xfb415380768133 0x1a32066c397128a 0xea440240dd916a) (w 0xe1c43d83c101ba 0x4cc04c80cd01ca 0x412e802f057a 0x4aa04cc0430022)))))) (q (q (q (q (q (w 0x97424f80af03e2 0xafc155881109ea 0x2642bc877501e6 0x10c008800101b2) (w 0x115c207827a8133 0x1a3c3458080815f 0x3941fc88b503fe 0x21ec1e083c3117a)) (q (w 0x974053801d0716 0xaf409c81330576 0xa2c3e54081805e 0x372072c457081e) (w 0x974000802f0102 0xafa040c0110846 0x15e43ba80f30632 0x4400080990102))) (q (q (w 0x13543e740118086 0xbc45a84c08103 0x13f40b984c08133 0x1dd42ff85b50ace) (w 0x1cac31880990af2 0x1d5436480a70e12 0x16aa008c0430022 0x6d415f80c5033a)) (q (w 0x14cc2a980f301ce 0x29c2bc857b0eea 0x77415589988133 0x37607988eb057e) (w 0x66c2cb879500a9 0x1d3406e85630ad6 0x1ccc31f8765019a 0x25fc0b981670e22)))) (q (q (q (w 0xae409f81390266 0x1a7410580470132 0x394017876904ba 0x97434e834f05b6) (w 0x5d42c540558ed2 0x1c8c42a875f0133 0x97434e802f00aa 0xd843c840558ed2)) (q (w 0x118c066875f0266 0x1344391874d08ba 0x1541c1838b070e 0x1da412e869d0416) (w 0x1d5c36880a7005e 0xa82008c0430022 0x42021c0111016 0x10e021867b0a32))) (q (q (w 0x124c3b988cd094d 0xfa447284f30562 0x18642be859507be 0x81c1ef84e708e6) (w 0x14202ac80d0966 0x14624f8457081e 0x18436583e909e6 0x1b04178825d0d0a)) (q (w 0x239415888890ae2 0x15415c8133117a 0x81c1ef8619005e 0x44367880d0966) (w 0x10c36480430cda 0x1560bd885a8087 0x23a2030c4d70a8d 0x184261827108e2))))) (q (q (q (q (w 0x22f401e80ba819b 0x2ee1ef80771022 0xc2066c32b0199 0xfec1c180610f62) (w 0x1cc41ef84d907da 0x70449340318e1e 0x23fc0308271038a 0xc43a5833d070e)) (q (w 0xae40998139027e 0x1ad4398870f040e 0x21f2018c4d9005e 0x14ec2e280f5079a) (w 0x9c413981c10a4a 0x6da030c21700c2 0x97442a86930f86 0x1841c580e10e32))) (q (q (w 0x264c15c8139027e 0x18bc39487070d5a 0x4426c802f056a 0x1e542b181ed014e) (w 0x15ec2b4850d0ad6 0x37602180f30ef2 0x223c47f82c70199 0x2ec06e833d070e)) (q (w 0x212c3ca857b0062 0x15ac3bc81ed0336 0x1b9c07982170ac6 0x36440685bf052e) (w 0x4426c802f069e 0xc602180a7003a 0x2ee444807f07ed 0xfb41cb88bd007a)))) (q (q (q (w 0xd201ec0771022 0x108c24f40358556 0x239433984f30562 0x19f43ca85f907d2) (w 0xa64079848d0ad6 0xf433c80350cde 0xad406c84eb09ce 0x19fc1e880a7045a)) (q (w 0xc602180110062 0x38412e81b70d29 0xae409c813f00c2 0x7b4053826b040e) (w 0x14342b587950ac6 0x18c439587090ad2 0xbc07987790af6 0xf404386ae807b))) (q (q (w 0x136407f8755057e 0x19ec01880430022 0x159415e40118062 0xae442389408063) (w 0x26742268922807b 0xd241df8103044e 0x16ac10e82988087 0x1e02030c1a50df6)) (q (w 0x84a030c061049e 0x1dfc373888f0556 0xaf4018857909aa 0x4ec0178769078e) (w 0xacc02140cd8142 0xfb427988110556 0x1184390404387a2 0xfc3ae81bd03c2)))))))) (q (q (q (q (q (q (q (w 0x21bc0ec8189034a 0x1b3c14c869b042e 0xad40fc87a90416 0x1b9c050813b020a) (w 0xb8418481a681bb 0xcdc0c3843107ee 0x1324390834d08b2 0x123c34d840f1282)) (q (w 0x31410e829300c2 0x14cc07986d90d9e 0xae42bc857b0eea 0xaac44486e701ba) (w 0x13ac27383e909ee 0x10c3a5863d056a 0x41409d80cd120a 0x3341e8802f0022))) (q (q (w 0x21a43a540438022 0xe0c1c583870e42 0x10e3aa89050086 0xaf4018851f0af1) (w 0x1860b48031878e 0xc2066c0310d39 0xbc008813b0142 0xbc105803c81bb)) (q (w 0x94c021403d8276 0x39612e804281c3 0x1dc38c803d0d25 0x3d6021801105e6) (w 0x31c2d989b90f05 0x1b9c43f833b06b2 0xf0440882ab0492 0x1dc1f6830b07ee)))) (q (q (q (w 0x44050813b005e 0x39407a83a909a2 0xd8208ac0e10086 0x1a4c3a387910416) (w 0x215408a81238d8e 0x4ec01780e501ea 0x38402180110142 0x1a140f08696822b)) (q (w 0x3cc2fc86ca8257 0x250429887750efe 0x1b8a095c0a10256 0xae42ce80cb041e) (w 0x212c2bd84d70db2 0x158c2b587790986 0xc4391412f878a 0x4ec01780cd007a))) (q (q (w 0xf044d940cd8142 0x3ca0aac685018e 0x1b04105815f86c2 0xd43738155007a) (w 0xad406c8855019a 0x28409d8105005e 0xdb407080430022 0x5560728115067a)) (q (w 0x44066816912b9 0x37606e80e50086 0x31c10b8405025d 0x1a5c50586990bde) (w 0x1844347868b0d0a 0xdb4050813b005e 0xcb4253412f867a 0x26ec239832f1232))))) (q (q (q (q (w 0x32401f83a909ce 0x1b2c1e082cb0196 0x3ac48b80410d82 0x1f6447f88590db2) (w 0x165407988e7111e 0x1dd43bf85cb0a66 0xae42bc857b0afa 0x1b9c095812f0416)) (q (w 0x3940aa80dd006a 0x36408a836d067a 0x44050813b005e 0x22ba020c0e10086) (w 0x18426840dd8062 0x28409d802f01ba 0x277a030c0430022 0xb943638693067e))) (q (q (w 0x103c3e58457072e 0x108c017834f082e 0x37412080a481bb 0x28409d834f00c2) (w 0x108c12e80e10022 0x8ba030c0430082 0x1b041058175042e 0x2bc095868d0e3a)) (q (w 0x33417880350dce 0x974211806106da 0xbc06c80e10082 0x10c00880a10276) (w 0x41c082bc8083 0x44050813b005e 0xc2c1fb83c104a6 0xe1c12e80f500ee)))) (q (q (q (w 0xfb4020838309a2 0xf440b440018086 0xfb418583f70002 0x3d4268801100ee) (w 0x1041c1838704ba 0x3d442a81230086 0x4ec017825304ba 0x1041c380110142)) (q (w 0x94c36040018086 0xae42bc87750f22 0x1f2c3f1871d0416 0xe2c26880010846) (w 0x4ec01780410706 0x602180110142 0x22cc38d803d0d29 0x10c008882f04ba))) (q (q (w 0x72c0af40418002 0xd4373802f0d92 0xc4070875704ba 0x3640008041131a) (w 0x44050813b005e 0x68428140018086 0x127a008c151036a 0x40ef4031886a)) (q (w 0x412e876a8083 0x22d427c858a8087 0x1c4c39a8643005e 0xc12030c0a70002) (w 0x78c4bf803d02de 0x434f834f0e4a 0x215404c8760807b 0x1a7c030876d007a)))))) (q (q (q (q (q (w 0xbc02086d30086 0x43ac80010ed6 0xbe155889e8003 0xf60268491102d) (w 0x5aa020c38f129d 0x1a42021c233012e 0x1363e383e104c6 0x189441d82cb1081)) (q (w 0x26630184dc80c3 0x16544c183170951 0xb042bc857d0bfe 0x15542f140a5929a) (w 0x129406287210ec6 0x3640dc846708b6 0x12dc2ec843c815f 0xbac25282a50bce))) (q (q (w 0x1c8417889a10ec6 0x120c10380af007a 0x204427a874b0926 0x1cfc15a82230556) (w 0x93c367801d0002 0xf63aa86b50ed2 0xe442c282f30f4d 0x2be1a1838f07da)) (q (w 0x4fc14e80a30db9 0xb043b78793104e 0x7b42c0856d0232 0x81c26e85fd0c12) (w 0x1b9c26a82170906 0x1c3c398863b007a 0x1ad43b4824f0d9e 0x10e2fb8042807b)))) (q (q (q (w 0x1ad201ec03d0d35 0x7942c640cd840e 0xb0415d81d101bb 0x1ecc30485810ac2) (w 0x3860bd848711fa 0x74416084b10575 0x15a43bc855f0af6 0x1cc431d80cd01c2)) (q (w 0x1b3c0bd84870e1e 0x1da413686b5049e 0x209c3bc8098819b 0x121c06686e709aa) (w 0x1da412786cf02f6 0x1a6c01e875d0d6a 0x23944d087bc807b 0x2bc3d682f107d2))) (q (q (w 0x266000873f0eaa 0x25e2057ca090571 0x1084253831505a6 0x1c841cf8950819b) (w 0x149c2f0849b019a 0x2bc0998139027e 0x7540e881c50382 0x16542bd8207104a)) (q (w 0x15a43bc855f0f0a 0x3fc23986e7104e 0x1cc431d81050ef6 0x1d540bd80010e7e) (w 0x93c36780990eba 0x26634d86b5007a 0x26fc07040af84ba 0xa9425b85d4819b))))) (q (q (q (q (w 0x13d42008493065e 0xaec160829b0266 0x12e449e40e1840e 0x17fc2ca84dd0e3e) (w 0x15dc2bc857d0336 0x1a4c1c482eb01c2 0x1a64179801d00ee 0x94c3e5868d0d0a)) (q (w 0x1a441d0885507ba 0x120c34a82070002 0x1a3c10380cc80ef 0x1a5c24386110d16) (w 0x1f0c129868500ee 0x1a7403b82530d0a 0x15e203bc099015e 0xaac15e86e7126e))) (q (q (w 0x97434140af8536 0x215a03bc0770132 0xd8a066c17b1396 0x1a541d086250856) (w 0x139c0008691068a 0x131c0b1800e81c3 0x259c05880bd098a 0x6fc4b083a100c2)) (q (w 0x215c0e886990d2a 0x15a42af8785040e 0x1a5c0ca87c30462 0x85c273847301c2) (w 0x184c341868507c2 0x134373825d0d22 0x404c807701fe 0x1fac3cb8792809b)))) (q (q (q (w 0xdc417c842080c3 0x66c00e838910ce 0x8e42b487850ac6 0x2661cf82e680ef) (w 0xf6c275878111c9 0x439f824f0eaa 0xf6026869b007a 0xf4072c25d0d21)) (q (w 0xf040e340f38002 0x120c057894d0d2a 0x4ec3418343040e 0xf4079825d0cd2) (w 0x22434a40af809a 0x97412980af0d3a 0x22601e80f301b2 0x14d2057c25d0079))) (q (q (w 0x17fc1298685013e 0x120c16085790eea 0x19a409d803d040e 0x3d60578683009a) (w 0x1da070c3d501c1 0x13dc4a983e30676 0xf6c1d088650fc6 0x1a5434c829b0c4a)) (q (w 0x81c23f88250572 0x15a43bc87850af6 0x38434b87c30472 0x1a741298685013e) (w 0x1a0c349813b01ea 0x13404480af0cd2 0x17201ec03d01e6 0x1372026c3dd000e))))))) (q (q (q (q (q (q (w 0x28c0bf405d93b2 0x13740a9846f010a 0x9c41398793104e 0x15e40f687750bfe) (w 0x85c26a82bd0aee 0x180c2fd84dc80ef 0x13543c988f50ef2 0x14ec00d80f6810b)) (q (w 0x21200dc5050efa 0xaac0224085853e 0x18ec0e780770dce 0x93c367870f0e62) (w 0xf434d824b0ed2 0x15ec301805c808b 0x22626a87930ef2 0x7b42bb85fd00b9))) (q (q (w 0x16c1b3405d89aa 0x17413980ef0226 0x135410b8089012a 0x1d541ee804d0dce) (w 0x4cc09d81390cfe 0x93c367824b008a 0x18f431d803d0ed2 0x1cfc34d870f0e62)) (q (w 0x26441b40458002 0x4b4002808b06ca 0xd141f488e51046 0x1eec1ed877b091a) (w 0x1143aa87bf050e 0x16000873f007a 0x42408383c900b1 0x20e427d811f0a2e)))) (q (q (q (w 0x83c10c821b002a 0x8e411980e303fe 0x15b428885430582 0x16200ac09f0b02) (w 0x20e408f81070026 0xd7a009c1ff041e 0x18447a87790792 0x20e2022c793053e)) (q (w 0xb02026c1ff041e 0x1142c080151302 0x86400d4015813e 0x1dd440182330792) (w 0xb044db85790a7a 0x11406480cb009a 0x4072401b813e 0x21403b404d800a))) (q (q (w 0x117c232841480b3 0x1da02ec6250742 0x9740024045808a 0x1eac0598280810b) (w 0xedc39e408b843e 0x1e1118007050a 0x266155808507e5 0x2be2de85dd12e5)) (q (w 0x4ec2c080150579 0xe2417580ae802b 0x1a3434c83e30926 0x21543e584f709ea) (w 0x5434a80af8742 0x1a1400e802f0cd2 0x1401e81cf0116 0x1a2c3478613009a))))) (q (q (q (q (w 0x1a4c155869d0c22 0x38a045c0850132 0xaf4160801b0026 0x147442581290af6) (w 0x8cc2d1856b0ef2 0x260c27184bb0792 0x27c00a86090a72 0x17cc01786690276)) (q (w 0x22c34b82530d0a 0x73c13680990d26 0x1a2c3478005007a 0x4e042869d0c22) (w 0x10442a87cb05e5 0x1404286950726 0x1f0434a4015809a 0x94c3428793012a))) (q (q (w 0x135429c86090ada 0x83c05488908037 0x4ec42f82c1053a 0x15b4462801b0cd2) (w 0x1a5c29c86090b02 0x1341c98343002a 0x1844345868f000a 0x1a7400986e709aa)) (q (w 0x94c0024015810a 0xb0410788ea8037 0x3c2c0856d029e 0xdac1a380af05c6) (w 0x16404a80a30f82 0x1a3c309803d039e 0x1a1400e86110d16 0x5434983dd0036)))) (q (q (q (w 0x1a74002804d0742 0xa7c14e829b010a 0x16e2017c0130dce 0x11dc2d140418a46) (w 0x149c19786070902 0x4cc09f82b70802 0x1a3c14e829f005e 0x1b9c26a86110d16)) (q (w 0x1341d083dd0026 0xbe042869d000a 0x36c06f804106ed 0xfec044832f07c6) (w 0x1dc09981390802 0x1a641c482eb005e 0x73c42a87cb0d1a 0x1844345868f007a))) (q (q (w 0x1a4c00986e70d3a 0x6c342801d002a 0xf7400283a1010a 0x83c0524015809a) (w 0x13d44758493027e 0x18240be816d0ada 0x423d85390222 0x1354308868b0d1e)) (q (w 0x6c34282170d3a 0x21400a8697020a 0x1b9c14f829d0536 0x4cc4a840158026) (w 0x1a3c01e81cf00ee 0x1a1434e86110d16 0xe8400986e70036 0x540428005009a)))))) (q (q (q (q (q (w 0x11200ac0850d2a 0x54334813b013e 0x4c373801b0d0a 0x1a3c34586110d3a) (w 0x4e01e81cf010a 0xfa447280bb12a1 0x1a5430983db0742 0x1400980850d22)) (q (w 0x5e43d940058002 0xe3c36b40158086 0x474031401b8686 0x94c12883b0805f) (w 0xb9c21484c88083 0x11609280d68087 0xda2026c2530bb5 0x87405f83450086))) (q (q (w 0xfa4020404387ae 0x3f404983bf01aa 0xd9416f82e3001e 0x87405f834506d2) (w 0x10443d5404187ae 0x18e1eb87c680b3 0x52c3b988890f49 0x18f410e80450eaa)) (q (w 0x13da022c25304a2 0x122c1fa814b1112 0x2fc022834706ca 0x116129863d07ae) (w 0x94c022801b0ea9 0x14e413786e68037 0x180c14188a703a2 0x173408b85810ac2)))) (q (q (q (w 0xd5c166804f0ba6 0xd92022c20b02e2 0xac0218347073e 0x60c3ce829100e6) (w 0x122c4de80450d6a 0x87405f82cb0036 0x18f4127869b07ae 0x1d7412686fd0ed2)) (q (w 0x2fc41a806304a6 0x164020401b87ae 0x87400d82530c7a 0xae243883c8037) (w 0x25d2020c205095d 0x5643d540438726 0x9c022c19902b6 0x9740224059847a))) (q (q (w 0x1bda022c23d004e 0x23c04684c900ba 0x17601381810b92 0x2472031c6250ded) (w 0x19442e488bf030a 0x9c0b280b50162 0x3412f80c280e7 0x21c42e4400d804e)) (q (w 0x1cc0318425001a 0x15a4286805d0d12 0x2540b280450472 0x1bf411e86bd004e) (w 0x1bbc40386fc801b 0x1640dd8027801a 0x1661d28850808b 0x11401384630df9))))) (q (q (q (q (w 0x19c2006c00d0dde 0x29c04f86f307c2 0x1d0c0008666804f 0x1a9448e88f8808b) (w 0x9f40ae85aa80bb 0x1ce10b879880c7 0x16a203bc4950815 0x8843fc40858b12)) (q (w 0x22e25186a48113 0x20aa046c16f0361 0x23e3df842b09ca 0x134437b83db09ce) (w 0x12640d084448127 0x10e425f83068133 0x11c0e640a38222 0x75418f8420814b))) (q (q (w 0x27343b340a98912 0xbdc31289610486 0x1d8436986eb0ed6 0x30c0a28102815f) (w 0xfa44a88823126a 0xa4c14387bb015e 0x1dec2758473091e 0xe7c1a2877113ea)) (q (w 0x2be1cf84b507b6 0x27543e289710279 0x32417640b39306 0x11e4024859e8177) (w 0x172c0b8802a8093 0x24143a9402b8bfe 0x17fc28440c38ece 0x35e04d859e81ab)))) (q (q (q (w 0x182a06dc3c703dd 0xeec13c827702c2 0x35a06fc4f509ee 0x35e4c189d50eea) (w 0x1912070c54f0935 0xec01c88210b56 0xe6035806900ca 0x18f201dc2590c79)) (q (w 0xb449840e384be 0xf2a072c6230c52 0x230429085870182 0x18a401688c5125a) (w 0x137426f83210002 0x2c2f480e50c12 0xf2a079c03909aa 0x1e4c3ad809f0b86))) (q (q (w 0xc8407985790eea 0x39430484dd09be 0xb412980130c32 0x190401c84d50c46) (w 0x170407185e90002 0x18f400580030012 0x4c01d86208027 0x18dc3e589048027)) (q (w 0x189c023820b039a 0x242e083a1015e 0x4316800b0006 0x17ac032806b00d2) (w 0x97c12e85e90c26 0xe431e804d0c32 0x2c00180090b92 0xbca001c03b0026))))))))) (q (q (q (q (q (q (q (q (w 0x10d42354009886a 0x4e21a82f48017 0x30a016c40f0185 0x1154061403988a2) (w 0x13622980c28077 0x30a032c4590185 0x115c061406988ba 0x2be24e80c280d7)) (q (w 0x30a071c44b0185 0x6a406140e585de 0x3d63e580c281e7 0x30a07bc8d90185) (w 0x177c061410792c2 0x44621a86b28213 0x12a089c3130185 0x2194061404b886a))) (q (q (w 0x30e22f80c2822b 0x14da031c43500c5 0x10d4482411f886a 0x3e001800e8247) (w 0x496016806b0861 0x2222036c00300d9 0xc003412b8006 0x157c19181d48007)) (q (w 0x1e6c4db85690b42 0x1e384872b02de 0x1d6a001c3450005 0x19ec2f880c10fa6) (w 0xaac00386af0006 0x1cac32e80050416 0x260c39c86310e12 0x135437384e30976)))) (q (q (q (w 0x26c220400789ba 0x233a096c56d0412 0x22e42a8412f891a 0x214442b87508277) (w 0x1e2c38d83a5020e 0x27442b4850d0f0a 0x1bdc01e809f02de 0x27dc33d825f0cba)) (q (w 0x4f63ac87ef0d5e 0x4f4151827f01bd 0xea06fc7590fde 0x4ec45f413d848e) (w 0x5bc10082170e36 0x16406687508277 0x1bdc01e813b020e 0xafc32e86af04b2))) (q (q (w 0x1d643ab825f01be 0x6840388958807b 0x42c15c81b7123e 0x1bdc46e81cb07de) (w 0x14342bd83c1051a 0x1de427384e90252 0x11cc23e856b0ad2 0x1a544e481750466)) (q (w 0x134442884690ea2 0x18c439583a5020e 0x197404f81cf042e 0xafc3dd867b04be) (w 0x72c05240cd81be 0x1d42052c71b035a 0x1bdc00280a5025e 0xafc01e80cd0fce))))) (q (q (q (q (w 0x1d6412f865d01be 0x8140db403d8eae 0x274402385690a1a 0x407840a582de) (w 0x37e1d78114819b 0x33639c80cd0489 0x814046403d807a 0xf601e8754811b)) (q (w 0x1512085c25b0cb9 0x18c4384872b11d6 0xa7c09b82bc8253 0x4de174843c825f) (w 0x1209dc2550ded 0x94c3644145835a 0x7d201ec755007a 0x5143ac414f87e2))) (q (q (w 0x556285823682a7 0x273c3d980dd0edd 0x154c2ad87750af6 0x11c3c585d10aa2) (w 0x96434a8245123a 0x18c438d826b04ba 0x120c32e872b0e12 0x3763aa803d0d5e)) (q (w 0xe9439c80010489 0x3763aa865d01ba 0x5ec01e84830145 0x564428875082b3) (w 0x106400341598eaa 0x1bdc000878b0eb2 0x9ac12e82590d2a 0x1d5401e84830cba)))) (q (q (q (w 0x1abc06e81590e36 0x28a003c75504be 0x145206ec48702f6 0x6c3ac4007800e) (w 0xb6404283348037 0x54c0854085862a 0x13840aa410b8276 0x54e19e839a8277)) (q (w 0x136a066c0cd0ea9 0x2b62b78989015a 0x180c27184810b45 0x1634293875b0ef2) (w 0x17fc06b4155925a 0x1c02f87b881af 0x3c2003c2ab0446 0x19ec06b85790182))) (q (q (w 0x94c3648759000e 0x1cac38486310eaa 0x1e0858695007a 0x4bc09686090165) (w 0x17e06b85791182 0x1c24318867b0a2a 0x1b8408586950e56 0x332059c03d000e)) (q (w 0x13544e9401b8036 0x3542bc40d7842e 0x135408280cd069e 0x1c24395803d0166) (w 0x142206ac0070dc2 0x135408280cd069e 0x1b8405987090e56 0x3c2066c03d000e)))))) (q (q (q (q (q (w 0x7c0b38129125a 0x18242b68793104e 0x3541608755019a 0x1b2406b829d053e) (w 0x1b8405981050036 0x1c2431881cb000e 0x42c34a803d0e56 0x25ea003c755048a)) (q (w 0x5d4051401b8712 0x28e3b6803d88f6 0x1cd2059c541000d 0x1a066c0070246) (w 0x1439a40d5875a 0x195c0d682670de2 0xea400340d784d2 0x1ac446872c81e3))) (q (q (w 0x1a3c2ac80070c4a 0x1c9c083871501ae 0x195c12c86f10002 0x1a085c0cd04be) (w 0x67c00341238c4a 0x166418183890e52 0x1cd419483270216 0x1c9c0838715008e)) (q (w 0x33412c86f10002 0x97c32b80d70d1e 0x35e1e88006819b 0x1a085c39f000d) (w 0xe5c00341298742 0x4be1ed8006825b 0x1a0acc3a3000d 0x52c003415b87be)))) (q (q (q (w 0x5260a480068297 0x1a0aec3dd000d 0xfa4003415f87da 0x58e1f5800682c3) (w 0x1a0b4c337000d 0xe64003416b8756 0x5de1e7800682db 0x1a0bcc3d3000d)) (q (w 0x50c003417d87ce 0x5360a680068287 0x1a0bfc401000d 0xfec003418187ee) (w 0x6161fe80068307 0x4d2003c3ff000d 0x11fc02a4135825e 0x61e26589da80ab))) (q (q (w 0x13aa040c01d0101 0x7dc018418981ae 0x60c03f8180831f 0x65612986c280ff) (w 0x6661d983b906c5 0x33639880cd0329 0x65632580010d49 0x141a0cfc0cd1071)) (q (w 0x3342cf41a5819a 0x6a6066859c834f 0x11d20d5c0cd0b49 0x3342d041b9819a) (w 0x6f606687c48377 0x15120dfc0cd0a05 0x33416441c1819a 0x1d606680748387))))) (q (q (q (q (w 0x1df20e2c0cd0b19 0x33400841c7819a 0x12606680488023 0x552019c0cd0065) (w 0x33402f4155819a 0x33609684d080bf 0x22e4e8808b088d 0x1e541ac833d1125)) (q (w 0x19c4055808b0ad6 0x974344838307b2 0x233c27383c10de6 0xcf41c283588397) (w 0x7341da86f4839b 0x134423186ef0012 0x1a24045856b0f2a 0x139c1e086f304ba))) (q (q (w 0x22e46781cb01ea 0x9c0e5c25f0ca1 0x72a013c4e70116 0x3c4428408b814e) (w 0x1a220e9c6ef039b 0x22c0e980a504ba 0x1af4013848d0d4a 0x4a404940278396)) (q (w 0x9e01386f30117 0x82c10380050d71 0x1a7c232812283b3 0x76e00080050e86) (w 0x109c39280951205 0x48c02c812f0252 0x43a186b902de 0x1c5a0eec1db03b2)))) (q (q (q (w 0x58427941e1839a 0x7740ec84a70926 0x5bc45f81e083c7 0x7860ec80010d56) (w 0x4a404a842709a1 0x7be0b78239025e 0x11c00d814f0d59 0x16400481ef0d52)) (q (w 0x15b42ac859303c2 0x7740f185ed0bce 0x6620edc02703b6 0x60427384d10856) (w 0x606197812f0252 0x203c28d852d057d 0x25c09a867700ae 0x75411c8019013e))) (q (q (w 0x15442ad8775139e 0x1c5c1988333117e 0x1aac002816f039a 0x6043a1862b0e0a) (w 0x9c0ec800103b6 0x16240d340198282 0x27c052405785b2 0xd140bb8770814b)) (q (w 0x3c409682f08283 0x5c03881aa8303 0x21dc0ea86df0152 0x15a4286855f0f0a) (w 0x62200bc17501f6 0x94c39f40718526 0x66606b84e68153 0x1e1421080850959))))))) (q (q (q (q (q (q (w 0x4b41bc40858b2a 0x76604e87b48357 0x8601180210471 0x1a011c129019d) (w 0x13da003c14d02d2 0x73c14c412b8256 0x17fc0ec804883b7 0x7661a3800e8093)) (q (w 0x5360a6812700d9 0x123a0a0c10b0281 0x12dc13941dd839e 0x35c0c241e1897e) (w 0x96c34d41e382c2 0x7c6002876a83df 0x15a43ca878506b5 0x95434d41f58ad6))) (q (q (w 0x7e40f886fc83f3 0x4520f7c1ef0cc6 0x97c325411581e2 0x1f3435a8239013e) (w 0x101c4e686a283e3 0x25ac2e9856d03e2 0x1aa20fcc6b108e6 0x65435581070f16)) (q (w 0x1f20ffc6a50c96 0xb2c25086ab074e 0x1e140ff80df0dbe 0xa3c07d85690a1a) (w 0x11cc203866b0d46 0x7e43e686b10d6a 0xbec49e818280fb 0x3b448e887705f2)))) (q (q (q (w 0xe9c021836b0d5a 0xb2c25084bd0d56 0x37c35486df083a 0x1ac400e847303fe) (w 0x1e1412c86b50f9a 0x158c2b4819b0a1a 0x13940fc807d03e2 0x51435c40438d6a)) (q (w 0x192c12f86b480fb 0x3b61ea882a81bf 0x1d6a0f8c03d0d41 0x266c0d3849311e6) (w 0x1fac26f86e7096e 0xb04017815483f3 0x16042888099116a 0x7e42fe86090f1a))) (q (q (w 0xbac1c482530d42 0x1a9c30a86ad0222 0x1a0c02386b90d6a 0x11dc24080df00fa) (w 0x15b43ad81a6805f 0x32c1f241f98c12 0xbac1ba81870352 0x2640e241878712)) (q (w 0x15b429482c10eb6 0x6a62de85b90b02 0x6ec1a08989136d 0x11dc0178187034e) (w 0x94c35081a90902 0x44435486ad05d6 0x247402c8009029e 0x1aac09486b101ea))))) (q (q (q (q (w 0x1ae435a80d9032a 0x37c352807d0d06 0x61a017c6150d4e 0xa920e2c1f91356) (w 0x186a0fcc4d3092a 0x11c0e283310636 0x7e417581a90712 0x160404c81548353)) (q (w 0x17f430481390f1a 0x7e40d484e3129a 0x24743538615005e 0x94c35082eb0222) (w 0x3d4004814f0d5a 0x1a0c35880590d52 0x1aac35c812900fa 0x1a9406f80d9032a))) (q (q (w 0x6435b402f8d6a 0x3d412986a1005e 0x65435581290d62 0xbe35a80df01b2) (w 0x10c350823b0fb5 0x1a0c09787bf119e 0x654355812900fa 0x1ad435280df01b2)) (q (w 0x1ada021c02f082e 0x1f4341825303e2 0x10c35a86a501be 0xbe35a8259005e) (w 0x1eaa021c17706c9 0x58427b4059843a 0x37e0f3819e80fb 0x275404d8983034d)))) (q (q (q (w 0x4460b088288137 0x60a0a7c2250f91 0x1044114415582ee 0x6a60ae817e832b) (w 0x6620e2c3330959 0x62c01741f1891a 0x139a0c5c47308fe 0x1fc09541f983ba)) (q (w 0x4ae0b0817700ff 0x32c0d281fb0021 0x2322008c0c90a02 0x3a4297819b12d2) (w 0x4ac36240c98996 0x42065c6bd0002 0x5444bd801f0666 0x14cc2a9859301d6))) (q (q (w 0x3242e882c10af6 0x461758389008e 0x436281290195 0x1ac01c401f8d7a) (w 0x44400f4039805a 0x7c12f864c803f 0x326367801f8da6 0x152a065c0050c91)) (q (w 0x60407a40e9870e 0x606241894881d7 0x130a0fdc4ef005d 0xd414c41ff86a2) (w 0x73c12c86670312 0xd61b68105045a 0x1ce02a878700e5 0x13dc27981f700a1)))))) (q (q (q (q (q (w 0x193c039865f02c2 0xd4323815b101e 0x199c17b836d05e2 0x7dc01880f4806b) (w 0x1cc15586e680a3 0x27fc27980510cbe 0xd432d812d02be 0x191a01ac8cb0cce)) (q (w 0x3ec3d786e701fe 0x174c129856d0c9a 0x11fc32488a502e2 0x2144268865f08d2) (w 0xd432a80f1022a 0x77446740358cce 0x23c01a865900a3 0x196409488cf09a2))) (q (q (w 0x7c40174035806a 0x622047c03500e7 0x3fe01a802f050e 0xf040ad888b018d) (w 0x261c0fa8792818f 0x13ac23982970c8e 0xd401780c709ce 0xb3c1c180ff0c9e)) (q (w 0x196c19e80f10caa 0x197c0948659025a 0x1c4017408f811e 0x58403f4035806a) (w 0xd4326808f01ae 0xba01ac6630cce 0x11fc00b40718526 0x23e01a866480ff)))) (q (q (q (w 0x1b1204dc5ff0135 0x72401740a98152 0x3fe148802e818f 0xba0adc285005d) (w 0x634017415f8322 0x646246802e831b 0xba0e4c297005d 0x73c033405b80b6)) (q (w 0x7c63dd802e80cf 0xba043c087005d 0x73c02e40898112 0x65e0e7819680bb) (w 0x26420fac4cd005d 0xc0174203839e 0xbe3f7802e8007 0x1efa00cc1cf0031))) (q (q (w 0x6340ec407180e2 0xda4044c089047e 0x43a0418d8a92 0xb2c0d741cf8cca) (w 0x1b4c24b85c0835f 0x25405e80bf0162 0x6844e085dc8163 0x8416e40998132)) (q (w 0x165c4bd8301062a 0x862a885570eea 0x25c1a088a301cd 0x5440b98989037e) (w 0x6942c480210f16 0xe24000813f0272 0x82c00e80470132 0x25e094812a8043))))) (q (q (q (q (w 0x19c400086770d02 0x53204cc64704b2 0x97c04c40bd83ee 0x260c05681a68133) (w 0x19fa04ec09d0ace 0x540d240998132 0x146404c40158382 0x26e3ba809a815b)) (q (w 0x26c2bc80c1028d 0x1c4c32182590e02 0x4ae3b581df0da6 0x3d40c880190ccd) (w 0x77c36988cf04be 0x5d44db81468033 0x4fe10581df0da6 0x1120a3c25f0ed5))) (q (q (w 0xad43b681470032 0x4fe3b5813f0ec2 0x4fc0d181290089 0x1dac09588e30ed6) (w 0x4ae471876a808b 0x27209fc1f10145 0xf840fd41518bfe 0xf5c3a141738392)) (q (w 0x12040de41a18002 0xc37587771182 0xa6c08e876b0252 0x24b445a82c11306) (w 0x82c3bc857b0c06 0x43a181730eda 0x1f6a001c6430e26 0x684058876b0252)))) (q (q (q (w 0x262058c0010e86 0xe04c80b10006 0x264001813f0ec1 0x43a181df0da6) (w 0x5c40786ea8007 0x1c4c051847f07c2 0x82c00087430132 0x1140a386670006)) (q (w 0x28e0ef86d30256 0x1d0c15a81290031 0x66333876b0002 0x2c610b84d50301) (w 0x75427183230375 0x1de4269855f0c06 0x120c11881810ad2 0x4e40f28014827f))) (q (q (w 0x1dbc221892d139e 0x18242c0856d0ac2 0x120c09f84bb09ba 0x28c3b080190eda) (w 0x4105800302de 0x11409581470cce 0x77c36987130c86 0x57404c40038242)) (q (w 0xe001876a802b 0x26200cc9f70131 0x17f404e4045816a 0x52404c409d8ac6) (w 0x2d64ab80988147 0x48634480cb0005 0x4e6132812b84c2 0xa05fc0bf0131)))))))) (q (q (q (q (q (q (w 0x584001413f80fa 0x52627b8002828f 0x1b12024c7750091 0x6a204fc0a1013e) (w 0x73c37f40a18252 0x136079804c82e7 0x262079c1790131 0xaac0014117822e)) (q (w 0x6063f6876882f3 0x10a0d0c89d0131 0x10e05c834502b2 0x2261b285bb0111) (w 0x80401585790575 0x1fe105807e8173 0x27e116809f0471 0x25ac20f847d00ad))) (q (q (w 0x1c0c38b8115080a 0x14343c2891f0f16 0x21c04c809f0ad2 0x82c0ba803d0e82) (w 0x514129801f0196 0xc38280d90e7e 0x97c39f40578e76 0x15e02b8659010f)) (q (w 0x1a440a282690cb1 0xc3a080a9007a 0x1b9a0a2c73b0e7e 0x26400b8135101e) (w 0x196400280a5002f 0x2a408a8717010e 0x80c0018705028a 0x1cec39f847f056a)))) (q (q (q (w 0x3743a0408780ae 0x5a06ec73b00ae 0x97432c8691013e 0x80c38280dd04be) (w 0x15b40bd82b508fe 0x21c39d88570ba6 0x5e05480570e7e 0x16aa02bc09b0af1)) (q (w 0x9f4018809103e6 0xaac4cd89ff023e 0x8410580108063 0x18ac0e6871705d6) (w 0x2a40028017082e 0x1cdc12f86590006 0x4b418e40118e0a 0xc0e680110012))) (q (q (w 0x91c03e4011802e 0x3ac035802d0076 0xc00b80110043 0x26200bc73f0023) (w 0x444001407d82b6 0x76c0c48180810f 0x204c3bc8603010e 0x7bc0b7822d0dce)) (q (w 0x212048c0ab020a 0x1434105878b123e 0x25c3ae4085925a 0x107204dc1910006) (w 0x13dc077829b03c2 0x1e141a28161077e 0x5d42b1856903da 0x141ea809b01f6))))) (q (q (q (q (w 0x26e23980350006 0xf5404d81f50dcd 0x400b80d9119e 0x41a280168137) (w 0x2a604b8002813f 0x1da406ec001002e 0xcbc45d84aa81df 0xa6c04c81330142)) (q (w 0x15ec45a80c10582 0x82c2b487790b2a 0x38a050c001002e 0x23842d583bb00c6) (w 0xaac27b80b313fe 0x2843c986e71336 0x140d680d909a2 0x5c09480950006))) (q (q (w 0x15c06040638002 0x10b202bc003000a 0x3640018005035a 0xda2031c063056a) (w 0x15c04c815d013e 0x5c054870f0c76 0x3a031c0630002 0x5841df80fd029e)) (q (w 0x264171815d068a 0x18ec01e80570eba 0x1400080170e1e 0x5c04b80630006) (w 0x15e07780030002 0x5c46781dd0135 0x6ba031c0570002 0x60c0f183690706)))) (q (q (q (w 0x155c086810f0b2e 0x11c05288bf0132 0x1efc097816f0e42 0x5844118141068a) (w 0x26c1008063012e 0x5c001800500ae 0x97c01a40058002 0x1dd40a84057800a)) (q (w 0x84018800280c7 0x7fc18140218006 0x12ac21d843705fe 0xb0403a8079036a) (w 0x16442f281191182 0x18c0f685790aa2 0x7404b8011013a 0x13540e6820b0caa))) (q (q (w 0x84373805f042e 0x194c02b86650c1a 0x14001825d0196 0x154448a80f68063) (w 0x44152806308e6 0xe4094819d0926 0x1ac01680f50076 0x1b9c26a803101d6)) (q (w 0x974065820b0042 0xc30686530cca 0x4612f8057000a 0xce200bc0170de5) (w 0x98c095402180f6 0x1e0b580068063 0x17201cc0ab01b5 0x132c0c34057800a)))))) (q (q (q (w 0x17e057800280bb 0xa03dc2b30005 0xab40014097855e 0x27627a80028137) (w 0x262001c4f30005 0xa3c04c409f81f2 0x29614a80988143 0x262054c2890131)) (q (w 0x52c04c405b80b6 0x2ce0a18098815f 0x262065c1c90131 0x414081409981fe) (w 0x15c0b787de81b7 0x5f420986f480af 0x5f40d540e387c6 0xc0c7814881d7))) (q (q (w 0x29c3fe86de81df 0x97434486bd02ea 0x5d44aa40f784a6 0x94c12e86890d7a) (w 0x8d401f89ea81f3 0x100c25f830f0076 0x25ac20e806901ca 0x3c4053817501f2)) (w 0x1af434480530dde 0x3dc165825304ba 0x77 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,1949918),(2,4362510361),(3,122059280818321),(4,13423403111),(5,1117020815994716263),(6,959372284820365376),(7,10872832132),(8,136904566120501),(9,14362927207),(10,14832803868),(11,14228652116),(12,139102516633628),(13,99135717629535929439035400),(14,974901),(15,16711581748),(16,14027391117),(17,1139547610224959688),(19,9335174023511216128064),(21,1878069770868596777),(22,15369789542),(23,139102516633644),(24,136901345607720),(25,3763342978062366261264),(26,16979787800),(27,905319193217540233),(28,15385147555811403669533),(29,616559126410959831813170135065),(30,68726255165481),(32,1333121018059104294),(33,14295670937),(34,117108257234972),(36,126035128763685774618370054),(37,7010609527555187982439),(38,1071984269831037030),(40,139103523479597),(41,3726625148993387438105),(42,13134536690777708732461),(43,58031575616786643886088217),(44,15168348341),(45,79724055724060),(46,6936846558870249743490721050542105),(47,16040452198),(48,563000534916046868),(49,126035128763685774618337286),(50,128108474212454),(51,105564995911725),(53,136904835899494),(54,11678236816),(56,139102516584492),(57,16980418604),(58,1697249090063535636489),(59,1612353544966168646),(60,24482445096286304323436550),(61,1564831),(62,103916398542876),(63,250083837610012928011340685340),(64,4612127416274806808596),(66,8620816395821826323789499861336089),(67,193),(68,66498890031614534005981228),(69,9335174023512625512512),(70,1333094629780037670),(71,10201563160),(72,9150422776823429832733),(73,76473745600617078876274752),(75,12819325087),(76,103915995889692),(77,12819325103),(78,1949886),(79,102815008776220),(80,139101174472732),(81,10805780508),(82,139100905971740),(84,139100906020892),(86,16980025372),(87,10805714972),(88,562982392571469860),(89,10805829660),(90,16980082716),(91,8449581680390569140357),(92,4612140917728041345065),(93,65139108669730006770340270708363567123),(94,131404458631321),(95,117110136283164),(96,1441187617638162457),(97,136903694557286),(99,102816082649132),(100,1474612),(101,139100904849436),(102,16712007895),(103,1139536064547561672),(106,16711884953),(107,2072797),(109,837756402512576541),(110,16710639641),(111,2324550983508281131014),(112,1328622920084013102),(113,103371385689655427906216000),(116,292180146544188121310654791688),(117,136903627784390),(118,139102718173380),(119,1818727),(120,16711885001),(121,1810460),(122,136904567357542),(123,616552171988412509317585436697),(131,136903493492838),(132,8191327264457543041126),(133,14564368585),(137,118210990121062),(138,16711753830),(139,8117414157133011845148),(144,105564391800872),(145,16712007893),(146,1121522214451314790),(147,10805829785),(148,16711885013),(150,16711885015),(155,13208765037980454543458),(156,136901345738792),(157,37782916814591226429079572),(158,1044959371653013606),(159,190),(163,223),(164,1818814),(166,11678261401),(169,250090487513794652300986621972),(170,122060287942816),(172,14564368537),(175,125905155432492),(177,1826975),(180,14027399313),(181,14564270233),(182,14564384921),(185,1135023667216056444),(187,1810645),(188,1564859),(190,1827031),(191,120960776274080),(193,122060556402848),(194,122060556337312),(197,139100771164261),(198,66498779274588898083373100),(200,139104127590444),(201,414379549934395411),(202,125908175773859),(203,1026913085091373101),(204,2072812),(205,3383639),(207,2324550987356571828230),(208,855787295844220956),(220,14500744178934093463588),(224,13903864545800483934175238),(225,3726688201035088969732),(226,1657384041399582737),(227,32039338422143145293692932),(229,136902083084312),(230,16711983305),(233,1121522214182125632),(235,1657456068538499120),(238,15906668589),(247,2031656),(252,139103523536941),(277,15168135315),(340,208915598639155),(376,14362935495),(402,103916399665180),(545,1441187617906696224),(566,16644464772),(639,7464194143701107442617580316196870),(646,3481897),(647,11400650838089163898900),(661,13135468948546837192740),(678,11068816619138860818468),(685,3416365),(694,3547445),(698,195720318328899),(704,3547457),(705,89471357796391453502808072),(714,3481969),(727,3449173),(739,136903694819497),(742,3449189),(764,12544240881519320178708),(767,3416445),(775,7221112288367633829467881114189860),(793,12544457061998149673033),(879,13134568224770857803817),(882,12544781313474604245012),(883,1523770),(884,544758907139085297784979890212),(901,1441256888481456169),(954,3416373),(955,208915598770235),(956,3449141),(962,3481957),(966,3383655),(969,169328750534676),(970,3514709),(973,1387137825644060713),(983,1387155418031357981),(1002,15302303844),(1005,120960776315028),(1006,37783433354926297895436300),(1036,196266382737444),(1043,169328750534692),(1058,1387141124380270633),(1061,3514649),(1064,136904567357641),(1069,13134568224771998818340),(1079,26598323611591230288461832),(1083,10920927384338698674184),(1101,999917878962077849),(1107,1441187619047579689),(1108,175926222757905),(1114,175926223028265),(1119,10920801280799883427865),(1120,1441187618846269481),(1121,292182262422707962826025648148),(1127,16980476117),(1158,103366241058964),(1160,1333091880732508165),(1164,1603340847750127651),(1178,122060555853971),(1199,13171304057792448725017),(1205,13134568225872584024105),(1210,990910679707459780),(1246,138555109965933),(1277,16980353052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x10740dc80bb0385 0x15a40cd878512d6 0x14c0ba801d0ac6 0xec37a8239070e) (w 0x187c07b82d705aa 0x1af405381750dda 0xee12e868904a6 0x924249813706fd)) (q (w 0x1a60be81490006 0x1a427386e50de9 0x1e540788115080a 0x8d42b1856b0f1a) (w 0x1bfc0c586d5042e 0x1bbc01d847308f6 0x5d400e80a700a6 0x97434482530d7a))) (q (q (w 0xef413b403b8396 0x1a6264807d00a7 0x51c178813d0291 0x1ac01681cd019a) (w 0x132205dc03b0df2 0x73437c405380a6 0x5e402940cd8076 0x1e4c36a822300fa)) (q (w 0x1af405387750072 0x97c328838b04a6 0x17201cc0cd0dde 0xbac00d80770662) (w 0x7437686f5067a 0x6c096837e8037 0x164407180e7018a 0xe42eb85b70a62)))) (q (q (q (w 0x29c02380570716 0x94c35e825f0ca2 0x24377825d0d12 0x9c37f80bb019a) (w 0x6e01d86f904a6 0x9e01d80730df1 0x2041e3807d0da9 0xf8c19e82eb1186)) (q (w 0x7407580ef0dea 0x2400d84c50806 0x9c37f80bb05ee 0xe2c12986bd014e) (w 0x3140bc804a8073 0xbac04080e90daa 0x7407586f5067a 0x2400d84c50806))) (q (q (w 0x1af405380bb05ee 0x974344804704a6 0x72c01386ff0072 0x97c02b86508013) (w 0x1a2412986bd0012 0xec37c81d304ba 0xf541a286e88013 0x5c0948009002e)) (q (w 0x6e0ba84050012 0x33a013c3a50b8d 0x2400b80270126 0x9e00480170252) (w 0xe60048129002d 0x94c37c801b0d79 0x5c08383a510a2 0x8c01386890012))))) (q (q (q (q (w 0x5c0458009002e 0xb2c076401b8012 0x11400a836a8047 0x124c0bc809c804f) (w 0x12e0bb87da8077 0x5a029c14701dd 0x15e01c80090096 0x176029803901e9)) (q (w 0x1ce0ba88190dbd 0x1f6a02ec05d05cd 0x2400b805d0052 0x2400b81770072) (w 0xa402981068053 0x5a014c009002e 0x1760298009020e 0x4ec0ba80c30d11))) (q (q (w 0x25412986bd0072 0x1be400d86ff08f6 0x5c02b800d024a 0x1de01480530012) (w 0x7f4106811b0065 0xe240d9886f01ce 0x1bd43288047117e 0x15ac42583c112ea)) (q (w 0x17437789190a1a 0x15a43c2841d097e 0x25401c80770472 0x5d400d86ff08f6) (w 0x94c35e825d0d12 0x15c00681250df2 0xa40298009002e 0x3637e800984be)))) (q (q (q (w 0x14aa00dc17d0005 0x13aa014c7790b9a 0x31c13a40338152 0x11e094804a8073) (w 0x87402bc0050191 0x1f404f827680bb 0xe604d803880ef 0x60a03bc09700ed)) (q (w 0x32c05a4081828e 0x1412f865e8117 0x24e37c87d50d96 0x11a04bc179027d) (w 0x9640494045808a 0x124c00d40478eba 0x97c01e869a8127 0x7a403a409d808e))) (q (q (w 0x1040db84a5023a 0x15e42a885e50582 0x5c4243802b0172 0x944064402b8402) (w 0x13aa04ec09d0083 0x97c390409f8196 0x16c0798116814f 0x1dc04a805b80da)) (q (w 0x1b9c11c807d0072 0x174c10a82170ada 0x5d4167885b00e6 0x2e60458722816b) (w 0x85401c807700b5 0x209c11880950dce 0x1d3201cc1750472 0x840be81170c66)))))) (q (q (q (q (q (w 0x1da406a817f0306 0x15ac3ca80f309da 0x2e405a84730072 0x8605182510192) (w 0x35401cc0f30101 0x28c01080cb0ed2 0x5ac01c4021808e 0x1da2010c0a30042)) (q (w 0x5c00a8045013e 0x1a72010c09d0042 0x8604e80210116 0x2a401cc25f0ed1) (w 0x209c04a86e7022e 0x1160b8856d0472 0x1c8c03f80330dcd 0x1142e980550aea))) (q (q (w 0xa42ae81d5009e 0x3cc100817108fe 0x29427540298146 0x9940568768808b) (w 0x28c04040558192 0x154014816b01e6 0x85c0394029808e 0x233c00c84730dce)) (q (w 0x56401382cb0072 0x11c0108029002e 0x66006809d00aa 0x6434e89fb03f1) (w 0x32200cc09d0042 0x198c1298021807a 0x341a7800102e6 0x10844af8720804f)))) (q (q (q (w 0x42c0b282cb0416 0x24340c68663137a 0x2fc04c82530112 0x9c00b8015001a) (w 0xf43324029808e 0x11c01480c9000a 0x11402b4029801a 0xa4022c9fb006a)) (q (w 0xaa014c019001a 0x11a02ac0470002 0x1c2c13a402b8056 0x13540ab85790dce) (w 0x7543ee800f0ab6 0x8fc0278197004a 0x121c1008171022e 0x212012c05d008e))) (q (q (w 0x1ddc30486050b02 0x9d202dc48702e2 0x15e404d855b0a9a 0x2cc05782c100da) (w 0x1b9c19280250266 0x121c100817100b6 0x17405f8015008e 0xa402a80170056)) (q (w 0x11c006803d0192 0x1da406e808e802b 0x640068045002a 0x52200ac0190242) (w 0x5f400d8183017a 0x54a00dc0d70033 0x3243a587210156 0xa612f874a804b))))) (q (q (q (q (w 0x1c02f807b00d9 0x1e0a380030292 0x1014009800b0c1d 0x82c43b803f000e) (w 0xa42fc80a704be 0x2ac2b4850d0f0a 0x5d43d7856b0f2a 0x3400a80c9008e)) (q (w 0x3540b58024800f 0x5402380070706 0x2e0ba87ae800f 0x11a003c007002d) (w 0xf0400c40138042 0xb3c20f84bd06ba 0x15ac3ca80ab02da 0x2c2b4878502ea))) (q (q (w 0x6400d87228033 0x10f200cc0c902da 0x42417484050126 0x5b40be80d31136) (w 0x2c2b1878d0032 0x5402380c9003a 0x94400b80070026 0x401a8026800f)) (q (w 0x340238017000e 0x11c01e8040800f 0x85c01180728017 0x11cc0ac802f0dce) (w 0xe446781dd119e 0x11c003800b0192 0x23a005c0070086 0x1b9a009c02100ae)))) (q (q (q (w 0x16543bb84a50076 0x3042bc857d0bfe 0x11ec129820b0cc6 0x34023800b0026) (w 0x1c43b44015802a 0x1443b4401784a6 0x11c009801704a6 0x340058015000e)) (q (w 0x1412f8648800f 0x1c3448139003e 0x96c003c0070d36 0x4e12e86628017) (w 0x14064803103dd 0x1c0d6800b0026 0x58c0984007801a 0x360a381548017))) (q (q (w 0xefa003c087000d 0xd14025893501b6 0x24439f401382ee 0xdc04140158192) (w 0x5e40d0401780da 0x6e10681c48033 0x1a00ec2e1000d 0x2dc00340218862)) (q (w 0x9603580068047 0x1a013c065000d 0x6540034029805a 0xb60c880068057) (w 0x1a017c15f000d 0xa402c40078022 0x1437e40118192 0x1c00f40058cc6))))))) (q (q (q (q (q (w 0x21c00240078012 0x48a008c0110013 0x3a008c011004a 0xd14115802b0046) (w 0x49c00980a2801f 0x5640068147001e 0x13aa006c0110052 0xca007c9fb0142)) (q (w 0xb40cc401193f6 0xa402f804c8027 0x88c03e8018803f 0x7401780208033) (w 0x2600480c8803b 0x2a010c02900d1 0x2304373400b81a2 0x7bc31d80210382))) (q (q (w 0x16bc30182a88043 0xf1c287835d0466 0xc4416580210156 0xdc036806f02d2) (w 0xb0414d811d0016 0x82c0318579116a 0x95c37e801f029a 0x7423684c9077a)) (q (w 0x7bc387863b0052 0x36401387690192 0x44c3a5833d02d6 0x76006873f0012) (w 0x1e6a005c1010015 0x1f742ae84bb0ef2 0x5c0f2804f03a2 0x1b40378169033e)))) (q (q (q (w 0x2c0a6820102de 0xaec2218179023a 0x2c424185790dce 0x804033814d0092) (w 0x5bc04386fd003e 0x18ec0138009003a 0x7bc0d6873f0e1e 0x263b4800d0192)) (q (w 0x160c255847701c1 0x230403a807909fe 0x431d80190dce 0x82c160800d0e7e) (w 0x64c0e3400b83de 0x11dc24082fd02ce 0x12ac48881b50362 0x67c0f581e7094a))) (q (q (w 0x2ac1e388a900c2 0xb0445a811d0016 0x18c2bc85510bca 0x18ec04386fd0416) (w 0x7bc006873f0e1e 0x2439087690192 0x6c08e80de8017 0x179422188a7011a)) (q (w 0x2c402485790aa2 0x5bc04386fd0906 0x1da400487210016 0x3439f870f0c76) (w 0x4c004c0c903de 0x6142ca81d68017 0x21140a385690006 0x4427386e708e6))))) (q (q (w 0x3c4fd80050146 0x52001c2050192 0x240058003012e 0x198a001c1ef001a) (w 0x21c37e800104a2 0x6001800d0e7e 0x94c0008259000d 0x530002)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h48 h52 h56 h58 h60 h63 h64 h91 h92 h109 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1193,(R Z2487 u128 128),Z3875⟩,⟨(R u71 Z370 71),Z1531,(R u56 Z2767 56),(R Z3979 u63 63)⟩,⟨(R u109 Z641 109),(R Z1842 u52 52),Z3321,(R Z4078 u63 63)⟩,⟨Z894,(R Z2222 u123 123),Z3619,Z894⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1270 121),(R (R Z2567 u52 52) u58 58),Z3910⟩,⟨Z453,(R (R Z1579 u27 27) u63 63),(R (R (R Z2856 u103 103) u117 117) u120 120),Z3999⟩,⟨(R u7 Z722 7),(R u37 Z1913 37),Z3384,(R Z4111 u60 60)⟩,⟨Z924,Z2261,Z3666,Z924⟩⟩,⟨⟨Z155,(R u92 (R u91 Z1368 91) 92),(R Z2617 u52 52),Z3936⟩,⟨Z486,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2928 57),Z4022⟩,⟨(R Z780 u48 48),(R u57 Z2080 57),Z3456,Z4138⟩,⟨Z1025,Z2329,Z3743,Z1025⟩⟩,⟨⟨(R u7 Z305 7),(R u92 Z1433 92),Z2683,Z3955⟩,⟨Z564,Z1754,(R (R Z3183 u30 30) u58 58),(R Z4058 u48 48)⟩,⟨(R u65 Z854 65),Z2145,Z3534,(R Z4157 u63 63)⟩,⟨(R u7 Z1139 7),Z2374,Z3825,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1199,(R u57 Z2497 57),Z3879⟩,⟨(R u65 Z415 65),Z1536,Z2772,Z3984⟩,⟨(R Z675 u30 30),Z1846,Z3328,(R Z4089 u48 48)⟩,⟨Z903,Z2232,Z3635,Z903⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1279 121),Z2577,Z3919⟩,⟨Z457,(R u91 Z1591 91),(R (R u56 Z2883 56) u64 64),Z4005⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1971 7) 37),Z3408,Z4116⟩,⟨(R u91 Z961 91),Z2266,Z3691,(R u91 Z961 91)⟩⟩,⟨⟨Z164,(R u92 (R u91 Z1373 91) 92),Z2626,Z3940⟩,⟨Z497,(R u37 (R u1 Z1678 1) 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4027 u48 48)⟩,⟨Z797,(R u121 (R u109 Z2102 109) 121),Z3488,Z4142⟩,⟨Z1051,Z2349,Z3763,Z1051⟩⟩,⟨⟨(R u71 Z327 71),(R u92 Z1440 92),Z2693,Z3960⟩,⟨(R Z571 u28 28),Z1765,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4063⟩,⟨Z868,(R Z2168 u122 122),Z3568,(R Z4165 u60 60)⟩,⟨(R u7 Z1148 7),(R u109 Z2411 109),Z3829,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨Z35,(R Z1230 u120 120),(R u121 Z2523 121),Z3899⟩,⟨(R u65 Z424 65),Z1543,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3990⟩,⟨Z690,Z1870,Z3339,Z4099⟩,⟨Z909,Z2251,Z3653,Z909⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2591 u122 122),(R Z3925 u48 48)⟩,⟨Z473,(R u91 Z1597 91),(R u57 Z2920 57),Z4011⟩,⟨Z754,(R u56 Z2023 56),Z3433,(R Z4126 u60 60)⟩,⟨(R (R Z992 u28 28) u52 52),Z2274,Z3713,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z261,(R u92 (R u91 Z1423 91) 92),(R Z2641 u123 123),Z3945⟩,⟨(R u91 Z525 91),Z1727,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4032⟩,⟨(R u1 Z814 1),Z2119,Z3509,(R Z4147 u48 48)⟩,⟨(R Z1098 u30 30),(R u109 Z2358 109),Z3782,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1469 u30 30),(R u37 Z2719 37),Z3965⟩,⟨Z602,(R (R Z1813 u97 97) u103 103),Z3257,Z4068⟩,⟨Z877,Z2191,Z3610,Z877⟩,⟨(R u71 Z1171 71),(R u109 Z2420 109),Z3853,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 Z1244 57),Z2560,Z3904⟩,⟨Z444,Z1547,(R u56 Z2813 56),Z3994⟩,⟨(R u7 Z707 7),(R u37 Z1908 37),Z3373,Z4106⟩,⟨Z914,Z2256,Z3660,Z914⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2612,Z3929⟩,⟨Z482,(R (R Z1627 u28 28) u30 30),(R u57 Z2924 57),(R Z4016 u63 63)⟩,⟨Z764,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3439,(R Z4133 u48 48)⟩,⟨(R u92 Z1005 92),(R u109 (R u101 Z2313 101) 109),Z3721,(R u92 Z1005 92)⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R u91 Z1427 91) 92),Z2676,Z3951⟩,⟨Z546,Z1734,Z3158,Z4053⟩,⟨(R u65 Z845 65),(R Z2140 u58 58),Z3515,(R (R Z4152 u48 48) u63 63)⟩,⟨Z1120,(R u109 Z2365 109),Z3787,Z1120⟩⟩,⟨⟨(R u7 Z343 7),(R Z1497 u125 125),Z2762,Z3972⟩,⟨Z628,Z1822,(R (R Z3262 u123 123) u128 128),Z4073⟩,⟨Z881,(R Z2217 u123 123),Z3615,Z881⟩,⟨Z1182,Z2483,Z3866,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1194,Z2488,Z3876⟩,⟨Z386,Z1532,(R u56 Z2768 56),Z3980⟩,⟨(R Z646 u69 69),(R Z1843 u52 52),Z3322,Z4079⟩,⟨Z895,Z2223,Z3620,Z895⟩⟩,⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1274 91) 121),Z2570,Z3913⟩,⟨Z454,Z1583,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4001⟩,⟨(R u7 Z725 7),(R u37 Z1914 37),Z3385,Z4112⟩,⟨(R Z943 u27 27),Z2262,Z3670,(R Z943 u27 27)⟩⟩,⟨⟨Z158,(R u92 (R u91 Z1369 91) 92),(R Z2618 u52 52),(R Z3937 u63 63)⟩,⟨Z487,(R u37 (R u1 Z1666 1) 37),(R (R u57 Z2929 57) u58 58),Z4023⟩,⟨Z788,(R u121 Z2093 121),Z3458,(R Z4139 u63 63)⟩,⟨Z1028,Z2346,Z3745,Z1028⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u92 Z1435 92),Z2687,(R Z3957 u60 60)⟩,⟨(R Z567 u28 28),Z1758,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4059⟩,⟨Z859,(R Z2164 u122 122),Z3563,(R Z4159 u60 60)⟩,⟨(R u7 Z1141 7),Z2382,Z3826,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1200 56),(R u57 Z2499 57),Z3881⟩,⟨(R u65 Z418 65),Z1539,Z2773,Z3985⟩,⟨(R Z678 u30 30),Z1850,Z3333,Z4091⟩,⟨Z906,Z2238,Z3641,Z906⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1280 121),Z2579,Z3921⟩,⟨Z459,(R u91 Z1592 91),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4008⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1973 7) 37),Z3424,(R Z4118 u48 48)⟩,⟨Z966,Z2267,Z3696,Z966⟩⟩,⟨⟨Z185,(R (R u91 Z1393 91) u123 123),Z2627,Z3941⟩,⟨Z500,Z1712,(R u57 Z3013 57),Z4028⟩,⟨Z799,(R u121 Z2106 121),Z3500,(R Z4144 u60 60)⟩,⟨Z1054,(R (R Z2351 u45 45) u48 48),Z3776,Z1054⟩⟩,⟨⟨(R u71 Z328 71),(R u92 Z1446 92),(R Z2695 u120 120),Z3961⟩,⟨(R Z572 u28 28),Z1773,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4064 u63 63)⟩,⟨Z869,(R Z2169 u122 122),Z3569,(R (R Z4166 u60 60) u63 63)⟩,⟨(R u7 Z1149 7),(R u109 Z2412 109),Z3830,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1234 u120 120),(R u121 Z2529 121),Z3900⟩,⟨Z436,Z1544,Z2806,Z3991⟩,⟨Z700,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3351,(R Z4101 u63 63)⟩,⟨Z910,Z2252,Z3654,Z910⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2592 u122 122),(R Z3926 u48 48)⟩,⟨Z476,(R u91 Z1598 91),(R u57 Z2921 57),Z4012⟩,⟨Z758,(R u56 Z2030 56),Z3434,Z4128⟩,⟨(R (R Z994 u28 28) u52 52),(R u109 (R u101 Z2304 101) 109),Z3715,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z264,(R u92 (R u91 Z1424 91) 92),(R Z2642 u123 123),Z3946⟩,⟨(R u91 Z529 91),Z1728,(R u57 Z3110 57),(R Z4033 u63 63)⟩,⟨(R u1 Z817 1),Z2128,Z3510,(R Z4148 u48 48)⟩,⟨(R Z1100 u30 30),(R u109 Z2359 109),Z3783,(R Z1100 u30 30)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1470 u30 30),Z2753,Z3968⟩,⟨Z605,(R (R Z1814 u97 97) u103 103),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4070⟩,⟨Z878,Z2193,Z3612,Z878⟩,⟨(R u71 Z1172 71),Z2463,Z3854,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u57 Z1245 57),(R (R Z2562 u52 52) u58 58),Z3907⟩,⟨Z446,Z1553,(R Z2832 u63 63),(R Z3996 u60 60)⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),Z3375,(R Z4107 u48 48)⟩,⟨Z916,Z2257,Z3661,Z916⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1326 92),Z2613,(R Z3933 u60 60)⟩,⟨Z483,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2925 57),Z4018⟩,⟨Z770,Z2064,Z3446,Z4134⟩,⟨(R u92 Z1011 92),(R u109 (R u101 Z2317 101) 109),Z3722,(R u92 Z1011 92)⟩⟩,⟨⟨Z287,(R u92 (R u91 Z1428 91) 92),Z2677,Z3952⟩,⟨Z547,Z1735,(R (R Z3179 u58 58) u64 64),Z4054⟩,⟨(R u65 Z847 65),(R Z2141 u58 58),Z3528,Z4153⟩,⟨Z1128,Z2367,Z3789,Z1128⟩⟩,⟨⟨(R u71 Z364 71),(R Z1498 u125 125),(R u56 Z2764 56),(R Z3973 u48 48)⟩,⟨Z631,Z1833,Z3317,Z4074⟩,⟨Z882,(R Z2219 u123 123),Z3616,Z882⟩,⟨Z1187,(R Z2484 u128 128),Z3868,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1195 56),(R u57 Z2490 57),Z3877⟩,⟨(R u1 Z392 1),Z1534,Z2770,Z3981⟩,⟨Z652,(R Z1844 u52 52),Z3324,Z4085⟩,⟨Z897,Z2225,Z3632,Z897⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1276 91) 121),Z2571,Z3915⟩,⟨Z455,(R u91 Z1586 91),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4002⟩,⟨(R u71 Z736 71),(R u37 Z1915 37),Z3386,(R Z4113 u63 63)⟩,⟨(R u91 Z952 91),Z2263,Z3689,(R u91 Z952 91)⟩⟩,⟨⟨Z160,(R u92 (R u91 Z1370 91) 92),(R Z2619 u52 52),(R Z3938 u63 63)⟩,⟨Z493,(R u37 (R u1 Z1672 1) 37),(R u121 Z2942 121),Z4025⟩,⟨Z791,(R u121 (R u109 Z2096 109) 121),Z3469,(R Z4140 u48 48)⟩,⟨Z1032,Z2347,Z3746,Z1032⟩⟩,⟨⟨(R u71 Z319 71),(R u92 Z1436 92),Z2688,Z3958⟩,⟨(R Z569 u28 28),(R (R Z1760 u97 97) u102 102),Z3204,Z4060⟩,⟨Z864,(R Z2166 u122 122),Z3564,Z4160⟩,⟨(R u7 Z1143 7),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3827,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1201 56),(R u57 Z2503 57),Z3895⟩,⟨(R u65 Z421 65),Z1541,Z2797,Z3987⟩,⟨Z681,Z1866,Z3335,Z4093⟩,⟨Z907,(R (R Z2244 u48 48) u60 60),Z3644,Z907⟩⟩,⟨⟨Z88,Z1288,(R Z2588 u122 122),Z3922⟩,⟨Z460,Z1594,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4009⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1974 7) 37),Z3427,Z4120⟩,⟨Z970,Z2268,Z3708,Z970⟩⟩,⟨⟨Z186,(R u92 (R u91 Z1421 91) 92),Z2632,Z3942⟩,⟨(R Z519 u27 27),Z1723,(R (R (R Z3024 u27 27) u60 60) u63 63),Z4029⟩,⟨Z802,(R u121 (R u109 Z2109 109) 121),Z3501,Z4145⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z2353 u45 45) u48 48),Z3778,(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1447,(R Z2696 u120 120),Z3962⟩,⟨(R u92 Z584 92),Z1788,(R (R Z3208 u125 125) u128 128),Z4065⟩,⟨Z873,Z2170,Z3570,(R Z4167 u63 63)⟩,⟨(R u71 Z1163 71),Z2414,Z3832,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1235,(R (R Z2537 u97 97) u117 117),Z3901⟩,⟨Z440,Z1545,(R u56 Z2807 56),(R Z3992 u48 48)⟩,⟨Z701,(R u37 Z1906 37),Z3353,Z4103⟩,⟨Z912,Z2254,Z3656,Z912⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1312 u28 28) u58 58),Z2594,Z3927⟩,⟨Z479,Z1606,(R u57 Z2922 57),(R Z4014 u60 60)⟩,⟨Z759,(R Z2033 u48 48),Z3436,(R Z4130 u63 63)⟩,⟨(R (R Z995 u28 28) u52 52),(R u109 (R u101 Z2307 101) 109),Z3716,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z267,(R u92 (R u91 Z1425 91) 92),(R Z2644 u123 123),Z3948⟩,⟨(R u91 Z535 91),Z1729,(R u57 Z3112 57),Z4050⟩,⟨(R u1 Z819 1),Z2135,Z3512,(R (R Z4150 u48 48) u60 60)⟩,⟨(R Z1102 u30 30),(R u109 Z2361 109),Z3784,(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1495 u125 125),(R u56 Z2754 56),Z3969⟩,⟨(R (R Z621 u5 5) u45 45),(R (R Z1817 u97 97) u103 103),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4071⟩,⟨Z879,Z2194,Z3613,Z879⟩,⟨(R u71 Z1174 71),Z2468,Z3857,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 (R u91 Z1265 91) 121),(R (R Z2563 u52 52) u58 58),Z3908⟩,⟨Z450,Z1555,Z2850,Z3997⟩,⟨(R u7 Z713 7),(R u37 Z1911 37),Z3380,Z4108⟩,⟨Z917,Z2258,Z3663,Z917⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1328 92),(R Z2615 u52 52),(R Z3934 u60 60)⟩,⟨Z484,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2926 57),Z4019⟩,⟨Z772,(R u57 Z2067 57),Z3452,Z4135⟩,⟨Z1019,(R u109 (R u101 Z2320 101) 109),Z3724,Z1019⟩⟩,⟨⟨Z290,(R u92 (R u91 Z1429 91) 92),Z2681,(R Z3953 u48 48)⟩,⟨Z551,Z1737,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4056⟩,⟨(R u65 Z849 65),(R Z2142 u58 58),Z3530,(R Z4155 u60 60)⟩,⟨Z1129,Z2368,Z3792,Z1129⟩⟩,⟨⟨(R u71 Z368 71),(R Z1499 u125 125),(R u56 Z2765 56),Z3974⟩,⟨(R u109 Z632 109),Z1836,Z3318,(R Z4076 u60 60)⟩,⟨Z884,(R Z2220 u123 123),Z3617,Z884⟩,⟨(R u56 Z1189 56),(R Z2485 u128 128),Z3873,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1197 56),(R u57 Z2493 57),Z3878⟩,⟨Z410,Z1535,Z2771,Z3983⟩,⟨(R Z673 u30 30),Z1845,Z3327,Z4087⟩,⟨Z899,Z2227,Z3633,Z899⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u91 Z1277 91) 121),Z2573,Z3916⟩,⟨Z456,(R u91 Z1590 91),(R u56 (R Z2882 u52 52) 56),Z4003⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1962 7) 37),Z3390,Z4114⟩,⟨(R u91 Z958 91),Z2265,Z3690,(R u91 Z958 91)⟩⟩,⟨⟨Z161,(R u92 (R u91 Z1372 91) 92),Z2621,Z3939⟩,⟨Z494,(R u37 (R u1 Z1677 1) 37),(R u121 Z2944 121),Z4026⟩,⟨Z795,(R u121 Z2100 121),Z3475,Z4141⟩,⟨Z1038,Z2348,Z3752,Z1038⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1438 92),Z2689,(R Z3959 u63 63)⟩,⟨(R Z570 u28 28),(R (R Z1761 u97 97) u102 102),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4062 u60 60)⟩,⟨Z866,(R Z2167 u122 122),Z3566,(R Z4161 u63 63)⟩,⟨(R u7 Z1146 7),(R u109 Z2409 109),Z3828,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u56 Z1202 56),(R u121 Z2516 121),Z3896⟩,⟨(R u65 Z422 65),Z1542,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3988⟩,⟨Z684,Z1868,Z3337,(R Z4097 u60 60)⟩,⟨Z908,Z2250,Z3645,Z908⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1309 u28 28) u30 30),(R Z2589 u122 122),Z3923⟩,⟨Z472,Z1595,(R u57 Z2919 57),(R Z4010 u48 48)⟩,⟨(R u71 Z749 71),Z2011,Z3432,Z4122⟩,⟨(R Z991 u28 28),Z2269,Z3710,(R Z991 u28 28)⟩⟩,⟨⟨Z247,(R u92 (R u91 Z1422 91) 92),Z2633,Z3944⟩,⟨(R u91 Z522 91),Z1726,(R u92 Z3098 92),(R Z4031 u60 60)⟩,⟨Z811,Z2117,Z3506,(R Z4146 u63 63)⟩,⟨Z1076,(R u109 Z2356 109),Z3780,Z1076⟩⟩,⟨⟨Z334,Z1462,(R u37 Z2710 37),Z3964⟩,⟨Z599,Z1799,(R (R Z3209 u122 122) u125 125),Z4067⟩,⟨Z875,Z2190,Z3589,Z875⟩,⟨(R u71 Z1167 71),Z2418,Z3833,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1242 57),Z2541,Z3903⟩,⟨Z443,Z1546,(R u56 Z2810 56),Z3993⟩,⟨Z704,(R u37 Z1907 37),Z3372,Z4105⟩,⟨Z913,Z2255,Z3658,Z913⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1313 u30 30) u58 58),Z2607,Z3928⟩,⟨Z481,Z1614,(R u57 Z2923 57),Z4015⟩,⟨Z761,Z2055,Z3437,Z4132⟩,⟨(R (R Z996 u28 28) u52 52),(R u109 (R u101 Z2311 101) 109),Z3718,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R Z269 u5 5),(R u92 (R u91 Z1426 91) 92),Z2675,Z3949⟩,⟨Z541,Z1732,(R u57 Z3123 57),Z4051⟩,⟨(R u65 Z843 65),(R Z2138 u58 58),Z3514,(R Z4151 u48 48)⟩,⟨Z1117,(R u109 Z2362 109),Z3786,Z1117⟩⟩,⟨⟨(R u7 Z340 7),(R Z1496 u125 125),(R u56 Z2755 56),Z3971⟩,⟨(R (R Z625 u5 5) u45 45),Z1818,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4072 u48 48)⟩,⟨Z880,Z2195,Z3614,Z880⟩,⟨(R u71 Z1175 71),(R Z2482 u128 128),Z3861,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1268 121),(R (R Z2565 u52 52) u58 58),Z3909⟩,⟨Z452,Z1556,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z3998 u63 63)⟩,⟨(R u7 Z719 7),(R u37 Z1912 37),Z3382,Z4109⟩,⟨Z921,Z2260,Z3665,Z921⟩⟩,⟨⟨Z141,(R Z1339 u122 122),(R Z2616 u52 52),Z3935⟩,⟨Z485,(R (R Z1630 u30 30) u64 64),(R u57 Z2927 57),Z4020⟩,⟨Z775,(R u57 Z2074 57),Z3454,(R Z4137 u60 60)⟩,⟨Z1023,(R (R u109 Z2325 109) u125 125),Z3726,Z1023⟩⟩,⟨⟨(R u7 Z304 7),(R u92 (R u91 Z1430 91) 92),Z2682,Z3954⟩,⟨Z557,Z1752,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4057⟩,⟨(R u65 Z853 65),(R Z2143 u58 58),Z3531,Z4156⟩,⟨(R u7 Z1137 7),Z2371,Z3823,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1530,(R u56 Z2766 56),(R Z3977 u60 60)⟩,⟨(R u109 Z635 109),(R Z1841 u52 52),Z3319,Z4077⟩,⟨Z887,(R Z2221 u123 123),Z3618,Z887⟩,⟨(R u56 Z1191 56),(R Z2486 u128 128),Z3874,(R u56 Z1191 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
